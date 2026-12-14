import OMAReductions.R_mo_295408_R2

-- Credit: @Aranduil
/-! Encode ordinary labels by ranks zero and two, and the distinguished singleton by one.
Sorting by the sum of ranks in each block produces exactly the tableaux weakly decreasing
in both directions with the prescribed entries. Their transposes give the inverse bijection. -/
namespace OMA.MarkedBlocks

open Finset OMA.S_mo_295408

private def sortedLens (k : ℕ) (L : Multiset ℕ) (i : Fin k) : ℕ :=
  ((L.sort (· ≥ ·))[i.val]?).getD 0

private theorem sortedLens_list {k : ℕ} (L : Multiset ℕ) (h : L.card = k) :
    List.ofFn (sortedLens k L) = L.sort (· ≥ ·) := by
  apply List.ext_getElem
  · simp [h]
  · intro i hi hj
    simp [sortedLens, List.getElem?_eq_getElem hj]

private def bag {α β : Type} [Fintype α] (f : α → β) : Multiset β := univ.val.map f

private theorem bag_sorted {k : ℕ} (L : Multiset ℕ) (h : L.card = k) :
    bag (sortedLens k L) = L := by
  rw [bag, Fin.univ_val_map, sortedLens_list L h, Multiset.sort_eq]

private theorem sorted_antitone {k : ℕ} (L : Multiset ℕ) (h : L.card = k) :
    Antitone (sortedLens k L) := by
  rw [← List.sortedGE_ofFn_iff, sortedLens_list L h]
  exact (Multiset.pairwise_sort _ _).sortedGE

private theorem sorted_bag {k : ℕ} {l : Fin k → ℕ} (hl : Antitone l) :
    sortedLens k (bag l) = l := by
  apply List.ofFn_injective
  rw [sortedLens_list _ (by simp [bag])]
  apply List.Perm.eq_of_sortedGE
  · exact (Multiset.pairwise_sort _ _).sortedGE
  · exact List.sortedGE_ofFn_iff.mpr hl
  · apply Multiset.coe_eq_coe.mp
    rw [Multiset.sort_eq, bag, Fin.univ_val_map]

private theorem bag_map {α β γ : Type} [Fintype α] (f : α → β) (g : β → γ) :
    (bag f).map g = bag (fun i => g (f i)) := by simp [bag, Multiset.map_map]

private theorem count_positions (xs : List ℕ) (u : ℕ) :
    (∑ i : Fin xs.length, if xs.get i = u then 1 else 0) = xs.count u := by
  have h := Multiset.count_map xs.get (univ : Finset (Fin xs.length)).val u
  rw [Fin.univ_val_map, List.ofFn_get, ← Finset.filter_val] at h
  rw [Multiset.coe_count, Finset.card_val] at h
  rw [Finset.sum_boole]
  simpa only [Nat.cast_id,eq_comm] using h.symm

private theorem count_row (xs : List ℕ) {k : ℕ} (f : Fin xs.length → Fin k) (j : Fin k) (u : ℕ) :
    (partAt xs f j).count u = ∑ i ∈ univ.filter (fun i => f i = j), if xs.get i = u then 1 else 0 := by
  rw [partAt, Multiset.count_map, Finset.sum_boole]
  simp only [Nat.cast_id]
  rw [← Finset.filter_val]
  congr 1
  ext i
  simp [eq_comm]

private theorem partition_data {k b u : ℕ} {xs : List ℕ} {P : Multiset (Multiset ℕ)}
    (hp : P ∈ equalPartitions xs k b) :
    P.card = k ∧ (∀ s ∈ P, s.card = b ∧ ∀ w ∈ s, w ∈ xs) ∧
      (P.map (Multiset.count u)).sum = xs.count u := by
  classical
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hp
  have blocks := (Finset.mem_filter.mp hf).2
  refine ⟨by simp, ?_, ?_⟩
  · intro s hs
    obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hs
    refine ⟨blocks j, ?_⟩
    intro w hw
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hw
    exact List.get_mem xs i
  · change ((bag (partAt xs f)).map (Multiset.count u)).sum = _
    rw [bag_map]
    change (∑ j, (partAt xs f j).count u) = _
    simp_rw [count_row]
    rw [Finset.sum_fiberwise, count_positions]

private theorem bag_count {α : Type} [Fintype α] (f : α → ℕ) (u : ℕ) :
    (bag f).count u = Fintype.card {i // f i = u} := by
  classical
  rw [bag, Multiset.count_map, ← Finset.filter_val, Finset.card_val, Fintype.card_subtype]
  congr 1
  ext i
  simp [eq_comm]

private theorem realize {k b : ℕ} (xs : List ℕ) (A : Fin k × Fin b → ℕ)
    (colors : bag A = (xs : Multiset ℕ)) :
    bag (fun i => bag (fun j => A (i,j))) ∈ equalPartitions xs k b := by
  classical
  have source : bag xs.get = (xs : Multiset ℕ) := by rw [bag, Fin.univ_val_map, List.ofFn_get]
  have same (u : ℕ) : Fintype.card {z // xs.get z = u} = Fintype.card {z // A z = u} := by
    rw [← bag_count, ← bag_count, colors, source]
  let fibers (u : ℕ) := Fintype.equivOfCardEq (same u)
  let e := Equiv.ofFiberEquiv fibers
  have compat (i : Fin xs.length) : A (e i) = xs.get i := Equiv.ofFiberEquiv_map fibers _
  let f (z : Fin xs.length) := (e z).1
  have roweq (i : Fin k) : partAt xs f i = bag (fun j => A (i,j)) := by
    let emb : Fin b ↪ Fin xs.length :=
      ⟨fun j => e.symm (i,j), fun _ _ he => (Prod.mk.inj (e.symm.injective he)).2⟩
    have fiber : univ.map emb = univ.filter (fun z => f z = i) := by
      ext z
      simp only [mem_map, mem_univ, true_and, mem_filter]
      constructor
      · rintro ⟨j,rfl⟩
        change (e (e.symm (i,j))).1 = i
        rw [Equiv.apply_symm_apply]
      · intro hz
        refine ⟨(e z).2, ?_⟩
        apply e.injective
        change e (e.symm (i,(e z).2)) = e z
        rw [Equiv.apply_symm_apply]
        exact Prod.ext hz.symm rfl
    rw [partAt, ← fiber, Finset.map_val, Multiset.map_map]
    apply Multiset.map_congr rfl
    intro j _
    change xs.get (e.symm (i,j)) = A (i,j)
    simpa using (compat (e.symm (i,j))).symm
  apply mem_image.mpr
  refine ⟨f, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
  · intro j
    rw [roweq]
    simp [bag]
  · change bag (partAt xs f) = _
    rw [funext roweq]


private def score (u w : ℕ) (s : Multiset ℕ) : ℕ := 2 * s.count u + s.count w

private def cell (c j : ℕ) : ℕ := min 2 (c - 2*j)

private def color (u v w r : ℕ) : ℕ := if r = 2 then u else if r = 1 then w else v

private def rank (u w x : ℕ) : ℕ := if x = u then 2 else if x = w then 1 else 0

private theorem color_rank {u v w x : ℕ} (h : x = u ∨ x = v ∨ x = w)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) : color u v w (rank u w x) = x := by
  rcases h with rfl | rfl | rfl <;> simp_all [color,rank]

private theorem rank_color {u v w r : ℕ} (hr : r ≤ 2)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) : rank u w (color u v w r) = r := by
  interval_cases r <;> simp_all [rank,color,Ne.symm huv,Ne.symm huw,Ne.symm hvw]

private theorem cell_counts (c b : ℕ) (hc : c ≤ 2*b) :
    (bag (fun j : Fin b ↦ cell c j)).count 2 = c/2 ∧
      (bag (fun j : Fin b ↦ cell c j)).count 1 = c%2 := by
  have two (j : Fin b) : cell c j = 2 ↔ j.val < c/2 := by simp only [cell]; omega
  have one (j : Fin b) : cell c j = 1 ↔ c%2 = 1 ∧ j.val = c/2 := by simp only [cell]; omega
  simp only [bag, Multiset.count_map, ← Finset.filter_val]
  simp_rw [@eq_comm _ 2 (cell c _), @eq_comm _ 1 (cell c _)]
  change ((univ : Finset (Fin b)).filter _).card = _ ∧ ((univ : Finset (Fin b)).filter _).card = _
  constructor
  · simpa only [two, Fin.card_filter_val_lt, min_eq_right (by omega : c/2 ≤ b)]
  · by_cases odd : c%2 = 1
    · have hlt : c/2 < b := by omega
      let pos : Fin b := ⟨c/2,hlt⟩
      have eq : (univ.filter fun j : Fin b ↦ cell c j = 1) = {pos} := by
        ext j
        simp [one,odd,pos,Fin.ext_iff]
      simpa only [eq,card_singleton,odd]
    · simp [one,odd,show c%2=0 by omega]

private theorem colored_score {u v w : ℕ} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (s : Multiset ℕ) : (s.map (rank u w)).count 2 = s.count u ∧
          (s.map (rank u w)).count 1 = s.count w := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    by_cases h : x = u
    · subst x; simp_all [rank,Ne.symm huw,Multiset.count_cons]
    by_cases h' : x = w
    · subst x; simp_all [rank,Ne.symm huw,Multiset.count_cons]
    simp_all [rank,Ne.symm h,Ne.symm h']

private theorem rank_bag_eq {s t : Multiset ℕ} (hc : s.card = t.card)
    (hs : ∀ a ∈ s, a ≤ 2) (ht : ∀ a ∈ t, a ≤ 2)
    (h2 : s.count 2 = t.count 2) (h1 : s.count 1 = t.count 1) : s = t := by
  have split (p : Multiset ℕ) (hp : ∀ a ∈ p, a ≤ 2) :
      p.count 0 + p.count 1 + p.count 2 = p.card := by
    induction p using Multiset.induction_on with
    | empty => simp
    | cons x p ih =>
      have hx := hp x (by simp)
      have hr := ih fun a ha ↦ hp a (by simp [ha])
      interval_cases x <;> simp_all [Multiset.count_cons] <;> omega
  apply Multiset.ext.mpr
  intro i
  by_cases hi : i ≤ 2
  · have ssum := split s hs
    have tsum := split t ht
    interval_cases i <;> omega
  · rw [Multiset.count_eq_zero.mpr (fun h ↦ hi (hs _ h)),
        Multiset.count_eq_zero.mpr (fun h ↦ hi (ht _ h))]

private theorem recovers_row {u v w b : ℕ} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    {s : Multiset ℕ} (hs : s.card = b) (hcolor : ∀ x ∈ s, x = u ∨ x = v ∨ x = w)
    (hmark : s.count w ≤ 1) :
    score u w s ≤ 2*b ∧
      bag (fun j : Fin b ↦ color u v w (cell (score u w s) j)) = s := by
  let c := score u w s
  have hcounts := colored_score huv huw hvw s
  have hdiff : s.count u + s.count w ≤ b := by
    rw [← hs]
    clear hs hcolor hcounts hmark c
    induction s using Multiset.induction_on with
    | empty => simp
    | cons x s ih =>
      by_cases h : x = u
      · subst x; simp_all [Multiset.count_cons,Ne.symm huw]; omega
      by_cases h' : x = w
      · subst x; simp_all [Multiset.count_cons,Ne.symm huw]; omega
      simp_all [Multiset.count_cons,Ne.symm h,Ne.symm h']; omega
  have cle : c ≤ 2*b := by dsimp [c,score]; omega
  refine ⟨cle, ?_⟩
  have cells := cell_counts c b cle
  have eq : bag (fun j : Fin b ↦ cell c j) = s.map (rank u w) := by
    apply rank_bag_eq
    · simp [bag,hs]
    · intro a ha
      obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp ha
      exact min_le_left _ _
    · intro a ha
      obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp ha
      simp only [rank]; split <;> simp_all
      split <;> decide
    · rw [cells.1,hcounts.1]; dsimp [c,score]; omega
    · rw [cells.2,hcounts.2]; dsimp [c,score]; omega
  rw [← bag_map,eq,Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id s]
  apply Multiset.map_congr rfl
  exact fun x hx ↦ color_rank (hcolor x hx) huv huw hvw
private def rowBag {k b : ℕ} (A : Fin k × Fin b → ℕ) (i : Fin k) := bag (fun j => A (i,j))
private def partitionRows {k b : ℕ} (A : Fin k × Fin b → ℕ) := bag (rowBag A)

private theorem bagcount_sum {α : Type} [Fintype α] (f : α → ℕ) (x : ℕ) :
    (bag f).count x = ∑ i, if f i = x then 1 else 0 := by
  classical
  rw [bag, Multiset.count_map, ← Finset.filter_val, Finset.card_val, Finset.sum_boole]
  congr 1
  ext i
  simp [eq_comm]

private theorem total_count {k b : ℕ} (A : Fin k × Fin b → ℕ) (x : ℕ) :
    ((partitionRows A).map (Multiset.count x)).sum = (bag A).count x := by
  rw [partitionRows,bag_map]
  change ∑ i, (rowBag A i).count x = _
  simp only [rowBag,bagcount_sum,Fintype.sum_prod_type]

private def tableau (k b u v w : ℕ) (xs : List ℕ) :=
  {M : Fin k × Fin b → ℕ //
    (∀ z, M z ≤ 2) ∧ (∀ i, Antitone (fun j ↦ M (i,j))) ∧
    (∀ j, Antitone (fun i ↦ M (i,j))) ∧ bag (fun z ↦ color u v w (M z)) = (xs : Multiset ℕ)}

private def matrixOf (k b u w : ℕ) (P : Multiset (Multiset ℕ)) (ij : Fin k × Fin b) :=
  cell (sortedLens k (P.map (score u w)) ij.1) ij.2

private theorem each_mark {k b w : ℕ} {xs : List ℕ} (hw : xs.count w = 1)
    {P : Multiset (Multiset ℕ)} (hp : P ∈ equalPartitions xs k b) :
    ∀ s ∈ P, s.count w ≤ 1 := by
  have ht := (partition_data (u:=w) hp).2.2
  intro s hs
  have mem : s.count w ∈ P.map (Multiset.count w) := Multiset.mem_map.mpr ⟨s,hs,rfl⟩
  have le := Multiset.le_sum_of_mem mem
  omega

private theorem matrix_rows {k b u v w : ℕ} {xs : List ℕ} (huv : u ≠ v) (huw : u ≠ w)
    (hvw : v ≠ w) (hc : ∀ a ∈ xs, a = u ∨ a = v ∨ a = w) (hw : xs.count w = 1)
    {P : Multiset (Multiset ℕ)} (hp : P ∈ equalPartitions xs k b) :
    partitionRows (fun z ↦ color u v w (matrixOf k b u w P z)) = P := by
  let L := P.map (score u w)
  let l := sortedLens k L
  have data := partition_data (u:=w) hp
  have bl : bag l = L := bag_sorted L (by simpa [L] using data.1)
  let block (q : ℕ) := bag (fun j : Fin b ↦ color u v w (cell q j))
  change bag (fun i ↦ block (l i)) = P
  rw [←bag_map,bl]
  change (P.map (score u w)).map block = P
  rw [Multiset.map_map]
  conv_rhs => rw [←Multiset.map_id P]
  apply Multiset.map_congr rfl
  intro s hs
  exact (recovers_row huv huw hvw (data.2.1 s hs).1 (fun x hx ↦ hc x ((data.2.1 s hs).2 x hx))
    (each_mark hw hp s hs)).2

private theorem make_tableau {k b u v w : ℕ} {xs : List ℕ} (huv : u ≠ v) (huw : u ≠ w)
    (hvw : v ≠ w) (hc : ∀ a ∈ xs, a = u ∨ a = v ∨ a = w) (hw : xs.count w = 1)
    (P : {P // P ∈ equalPartitions xs k b}) :
    (∀ z, matrixOf k b u w P.val z ≤ 2) ∧
      (∀ i, Antitone (fun j ↦ matrixOf k b u w P.val (i,j))) ∧
      (∀ j, Antitone (fun i ↦ matrixOf k b u w P.val (i,j))) ∧
      bag (fun z ↦ color u v w (matrixOf k b u w P.val z)) = (xs : Multiset ℕ) := by
  have hcard := (partition_data (u:=w) P.property).1
  have sorted := sorted_antitone (P.val.map (score u w)) (by simpa using hcard)
  refine ⟨fun _ ↦ min_le_left _ _, ?_, ?_, ?_⟩
  · intro i j j' h
    change min 2 (_ - 2*j'.val) ≤ min 2 (_ - 2*j.val)
    exact min_le_min_left _ (Nat.sub_le_sub_left (by omega) _)
  · intro j i i' h
    have hi := sorted h
    change min 2 (_ - _) ≤ min 2 (_ - _)
    exact min_le_min_left _ (Nat.sub_le_sub_right hi _)
  · apply Multiset.ext.mpr
    intro x
    rw [←total_count, matrix_rows huv huw hvw hc hw P.property]
    simpa only [Multiset.coe_count] using (partition_data (u:=x) P.property).2.2

private theorem sum_rank {k b u v w : ℕ} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    {M : Fin k × Fin b → ℕ} (hm : ∀ z, M z ≤ 2) (i : Fin k) :
    score u w (rowBag (fun z ↦ color u v w (M z)) i) = ∑ j, M (i,j) := by
  simp only [score,rowBag,bagcount_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have bound := hm (i,j)
  generalize M (i,j) = v' at *
  interval_cases v' <;> simp [color,huv,huw,hvw,Ne.symm huv, Ne.symm huw,Ne.symm hvw]

private theorem reconstruct_matrix {k b u v w : ℕ} {xs : List ℕ} (huv : u ≠ v) (huw : u ≠ w)
    (hvw : v ≠ w) (hc : ∀ a ∈ xs, a = u ∨ a = v ∨ a = w) (hw : xs.count w = 1)
    (M : tableau k b u v w xs) :
    matrixOf k b u w (partitionRows (fun z ↦ color u v w (M.val z))) = M.val := by
  let A (z : Fin k × Fin b) := color u v w (M.val z)
  let P := partitionRows A
  have hp : P ∈ equalPartitions xs k b := realize xs A M.property.2.2.2
  let l (i : Fin k) := score u w (rowBag A i)
  have hl : Antitone l := by
    intro i i' h
    change score u w (rowBag A i') ≤ score u w (rowBag A i)
    simp only [A,sum_rank huv huw hvw M.property.1]
    exact sum_le_sum fun j _ ↦ M.property.2.2.1 j h
  have bagl : P.map (score u w) = bag l := bag_map _ _
  have lens : sortedLens k (P.map (score u w)) = l := by rw [bagl,sorted_bag hl]
  funext z
  obtain ⟨i,j⟩ := z
  change cell (sortedLens k (P.map (score u w)) i) j = M.val (i,j)
  rw [lens]
  let s := rowBag A i
  have hmem : s ∈ P := by
    change s ∈ (univ : Finset (Fin k)).val.map (rowBag A)
    exact Multiset.mem_map.mpr ⟨i,by simp,rfl⟩
  have data := (partition_data (u:=w) hp).2.1 s hmem
  have hr := (recovers_row huv huw hvw data.1 (fun x hx ↦ hc _ (data.2 x hx))
    (each_mark hw hp s hmem)).2
  have hb : bag (fun y : Fin b ↦ cell (l i) y) = bag (fun y ↦ M.val (i,y)) := by
    have mapped := congrArg (Multiset.map (rank u w)) hr
    change _ = (bag (fun y : Fin b ↦ color u v w (M.val (i,y)))).map (rank u w) at mapped
    simp only [bag_map] at mapped
    have left (y : Fin b) : rank u w (color u v w (cell (score u w s) y)) = cell (score u w s) y :=
      rank_color (show cell (score u w s) y ≤ 2 from min_le_left _ _) huv huw hvw
    simpa only [left, rank_color (M.property.1 _) huv huw hvw] using mapped
  have ha : Antitone (fun y : Fin b ↦ cell (l i) y) := by
    intro y y' hy
    exact min_le_min_left _ (Nat.sub_le_sub_left (by omega) _)
  have equality := congrArg (sortedLens b) hb
  rw [sorted_bag ha, sorted_bag (M.property.2.1 i)] at equality
  exact congrFun equality j
private noncomputable def partitionEquiv {k b u v w : ℕ} {xs : List ℕ}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hc : ∀ a ∈ xs, a = u ∨ a = v ∨ a = w) (hw : xs.count w = 1) :
    {P // P ∈ equalPartitions xs k b} ≃ tableau k b u v w xs where
  toFun P := ⟨matrixOf k b u w P.val, make_tableau huv huw hvw hc hw P⟩
  invFun M := ⟨partitionRows (fun z ↦ color u v w (M.val z)),realize xs _ M.property.2.2.2⟩
  left_inv P := Subtype.ext (matrix_rows huv huw hvw hc hw P.property)
  right_inv M := Subtype.ext (reconstruct_matrix huv huw hvw hc hw M)

private def transpose {k b u v w : ℕ} {xs : List ℕ} (M : tableau k b u v w xs) :
    tableau b k u v w xs := by
  refine ⟨fun z ↦ M.val z.swap, fun z ↦ M.property.1 _, M.property.2.2.1, M.property.2.1, ?_⟩
  refine Eq.trans ?_ M.property.2.2.2
  apply Multiset.ext.mpr
  intro x
  simp only [bagcount_sum]
  exact (Equiv.prodComm (Fin b) (Fin k)).sum_comp (fun z ↦ if color u v w (M.val z) = x then 1 else 0)

private def transposeEquiv {k b u v w : ℕ} {xs : List ℕ} :
    tableau k b u v w xs ≃ tableau b k u v w xs where
  toFun := transpose
  invFun := transpose
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

theorem marked_equality (k b u v w : ℕ) (xs : List ℕ)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hc : ∀ a ∈ xs, a = u ∨ a = v ∨ a = w) (hw : xs.count w = 1) :
    countPartitions xs k b = countPartitions xs b k := by
  classical
  unfold countPartitions
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  apply Fintype.card_congr
  exact ((partitionEquiv huv huw hvw hc hw).trans transposeEquiv).trans
    (partitionEquiv huv huw hvw hc hw).symm

end OMA.MarkedBlocks

theorem OMA.solution : OMA.R_mo_295408_R2.H3 := OMA.MarkedBlocks.marked_equality
