import OMAReductions.R_mo_295408_R2

-- Credit: @Aranduil
namespace OMA.BinaryBlocks

open Finset OMA.S_mo_295408

private def diagram {k b : ℕ} (l : Fin k → ℕ) : Finset (Fin k × Fin b) :=
  univ.filter fun ij => ij.2.val < l ij.1

private def rowSize {k b : ℕ} (D : Finset (Fin k × Fin b)) (i : Fin k) : ℕ :=
  (univ.filter fun j => (i,j) ∈ D).card

private theorem diagram_rowSize {k b : ℕ} {l : Fin k → ℕ} (hl : ∀ i, l i ≤ b) (i : Fin k) :
    rowSize (diagram (b:=b) l) i = l i := by
  simp [rowSize, diagram, Fin.card_filter_val_lt, min_eq_right (hl i)]

private theorem rowSize_le {k b : ℕ} (D : Finset (Fin k × Fin b)) (i : Fin k) :
    rowSize D i ≤ b := by
  exact (card_filter_le _ _).trans (by simp)

private theorem rowSize_antitone {k b : ℕ} {D : Finset (Fin k × Fin b)}
    (hd : IsLowerSet (D : Set (Fin k × Fin b))) : Antitone (rowSize D) := by
  intro i i' hii
  apply card_le_card
  intro j hj
  simpa only [mem_filter, mem_univ, true_and] using
    (show (i,j) ∈ D from hd (show (i,j) ≤ (i',j) from ⟨hii,le_rfl⟩) (mem_filter.mp hj).2)

private theorem recover_diagram {k b : ℕ} {D : Finset (Fin k × Fin b)}
    (hd : IsLowerSet (D : Set (Fin k × Fin b))) : diagram (rowSize D) = D := by
  apply Finset.ext
  rintro ⟨i,j⟩
  rw [diagram, mem_filter]
  simp only [mem_univ, true_and, rowSize]
  constructor
  · intro hj
    by_contra absent
    have sub : (univ.filter fun v => (i,v) ∈ D) ⊆ Iio j := by
      intro v hv
      apply mem_Iio.mpr
      by_contra! h
      exact absent (hd (show (i,j) ≤ (i,v) from ⟨le_rfl,h⟩) (mem_filter.mp hv).2)
    have h := card_le_card sub
    simp at h
    omega
  · intro hj
    have sub : Iic j ⊆ (univ.filter fun v => (i,v) ∈ D) := by
      intro v hv
      exact mem_filter.mpr ⟨mem_univ _, hd (show (i,v) ≤ (i,j) from ⟨le_rfl,mem_Iic.mp hv⟩) hj⟩
    have h := card_le_card sub
    simpa using h

private theorem diagram_lower {k b : ℕ} {l : Fin k → ℕ} (h : Antitone l) :
    IsLowerSet ((diagram l : Finset (Fin k × Fin b)) : Set (Fin k × Fin b)) := by
  intro x y hyx hx
  exact mem_filter.mpr ⟨mem_univ _, ((show y.2.val ≤ x.2.val from hyx.2).trans_lt (mem_filter.mp hx).2).trans_le (h hyx.1)⟩

private theorem sum_rows {k b : ℕ} (D : Finset (Fin k × Fin b)) :
    ∑ i, rowSize D i = D.card := by
  have he : D = univ.filter fun ij => ij ∈ D := by ext; simp
  conv_rhs => rw [he, card_filter, Fintype.sum_prod_type]
  simp only [rowSize, Finset.card_filter]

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

private def pack (u v b l : ℕ) : Multiset ℕ := Multiset.replicate l u + Multiset.replicate (b-l) v

private theorem pack_count {u v b l : ℕ} (huv : u ≠ v) : (pack u v b l).count u = l := by
  simp [pack, Multiset.mem_replicate, huv]

private theorem pack_normal {u v b : ℕ} (s : Multiset ℕ) (hcard : s.card = b)
    (huv : u ≠ v) (hs : ∀ a ∈ s, a = u ∨ a = v) : pack u v b (s.count u) = s := by
  have restore : Multiset.replicate (s.count u) u + Multiset.replicate (s.count v) v = s := by
    apply Multiset.ext.mpr
    intro w
    by_cases hw : w = u
    · subst w; simp [Multiset.mem_replicate, huv]
    by_cases hv : w = v
    · subst w; simp [Multiset.mem_replicate, Ne.symm huv]
    have hz : s.count w = 0 := Multiset.count_eq_zero.mpr (fun hm => (hs w hm).elim hw hv)
    simp [Multiset.mem_replicate, hw, hv, hz]
  have sumc := congrArg Multiset.card restore
  simp only [Multiset.card_add, Multiset.card_replicate, hcard] at sumc
  simpa [pack, show b-s.count u=s.count v by omega] using restore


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

private theorem canonical {k b u v : ℕ} {xs : List ℕ}
    (huv : u ≠ v) (hs : ∀ a ∈ xs, a = u ∨ a = v)
    {P : Multiset (Multiset ℕ)} (hp : P ∈ equalPartitions xs k b) :
    let l := sortedLens k (P.map (Multiset.count u))
    Antitone l ∧ (∀ i, l i ≤ b) ∧ (∑ i, l i) = xs.count u ∧
      bag (fun i => pack u v b (l i)) = P := by
  classical
  obtain ⟨hcard,hrows,htotal⟩ := partition_data (u:=u) hp
  let L := P.map (Multiset.count u)
  have hc : L.card = k := by simpa [L] using hcard
  let l := sortedLens k L
  have bl : bag l = L := bag_sorted L hc
  change Antitone l ∧ _ ∧ _ ∧ _
  refine ⟨sorted_antitone L hc, ?_, ?_, ?_⟩
  · intro i
    change l i ≤ b
    have mem : l i ∈ bag l := Multiset.mem_map.mpr ⟨i,by simp,rfl⟩
    rw [bl] at mem
    obtain ⟨s,hP,heq⟩ := Multiset.mem_map.mp mem
    rw [← heq, ← (hrows s hP).1]
    exact Multiset.count_le_card _ _
  · change (bag l).sum = _
    rw [bl]
    exact htotal
  · rw [← bag_map l (pack u v b), bl]
    change (P.map (Multiset.count u)).map (pack u v b) = P
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id P]
    apply Multiset.map_congr rfl
    intro s hP
    exact pack_normal s (hrows s hP).1 huv fun a ha => hs a ((hrows s hP).2 a ha)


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

private def tab {k b : ℕ} (u v : ℕ) (l : Fin k → ℕ) (ij : Fin k × Fin b) :=
  if ij.2.val < l ij.1 then u else v

private theorem tab_support {k b : ℕ} {u v : ℕ} {l : Fin k → ℕ} {a : ℕ}
    (h : a ∈ bag (tab (b:=b) u v l)) : a = u ∨ a = v := by
  obtain ⟨ij,_,rfl⟩ := Multiset.mem_map.mp h
  simp only [tab]
  split <;> simp

private theorem tab_rows {k b u v : ℕ} {l : Fin k → ℕ} (huv : u ≠ v) (hl : ∀ i, l i ≤ b) (i : Fin k) :
    bag (fun j : Fin b => tab u v l (i,j)) = pack u v b (l i) := by
  let row := bag (fun j : Fin b => tab u v l (i,j))
  have hc : row.card = b := by simp [row,bag]
  have supp : ∀ a ∈ row, a = u ∨ a = v := by
    intro a ha
    obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp ha
    simp only [tab]
    split <;> simp
  have hcnt : row.count u = l i := by
    rw [show row = bag (fun j : Fin b => tab u v l (i,j)) from rfl, bag_count, Fintype.card_subtype]
    have same : (univ.filter fun j : Fin b => tab u v l (i,j) = u) =
        univ.filter fun j : Fin b => j.val < l i := by
      ext j; simp [tab, Ne.symm huv]
    rw [same, Fin.card_filter_val_lt, min_eq_right (hl i)]
  simpa only [hcnt] using (pack_normal row hc huv supp).symm


private theorem build {k b u v : ℕ} (xs : List ℕ) {l : Fin k → ℕ} (huv : u ≠ v)
    (hs : ∀ a ∈ xs, a = u ∨ a = v) (hlen : xs.length = k*b)
    (hl : ∀ i, l i ≤ b) (harea : ∑ i, l i = xs.count u) :
    bag (fun i => pack u v b (l i)) ∈ equalPartitions xs k b := by
  classical
  let A := tab (b:=b) u v l
  have hc : (bag A).card = xs.length := by simp [bag,hlen]
  have hcnt : (bag A).count u = xs.count u := by
    rw [bag_count,Fintype.card_subtype]
    have he : (univ.filter fun ij => A ij = u) = diagram (b:=b) l := by
      ext ij; simp [A, tab, diagram, Ne.symm huv]
    rw [he, ← sum_rows]
    simpa only [diagram_rowSize hl] using harea
  have original := pack_normal (xs : Multiset ℕ) (b:=xs.length) (by simp) huv hs
  have grid := pack_normal (bag A) hc huv (fun _ hm => tab_support hm)
  have he : bag A = (xs : Multiset ℕ) := by
    rw [← grid, ← original, hcnt, Multiset.coe_count]
  have h := realize xs A he
  simpa only [A, tab_rows huv hl] using h

end OMA.BinaryBlocks

open OMA.S_mo_295408 Finset OMA.BinaryBlocks in
theorem OMA.solution : OMA.R_mo_295408_R2.H1 := by
  classical
  intro k b u v xs _ _ huv hs hlen
  let toD (P : Multiset (Multiset ℕ)) :=
    diagram (b:=b) (sortedLens k (P.map (Multiset.count u)))
  let toP (D : Finset (Fin k × Fin b)) :=
    bag (fun i => pack u v b (rowSize D i))
  have fromId (P : Multiset (Multiset ℕ)) (hp : P ∈ equalPartitions xs k b) :
      toP (toD P) = P := by
    obtain ⟨_,hbound,_,he⟩ := canonical huv hs hp
    simpa only [toP,toD,diagram_rowSize hbound] using he
  have toId (D : Finset (Fin k × Fin b)) (hd : IsLowerSet (D : Set (Fin k × Fin b))) :
      toD (toP D) = D := by
    have mapped : (toP D).map (Multiset.count u) = bag (rowSize D) := by
      dsimp only [toP]
      rw [bag_map]
      simp only [pack_count huv]
    simp only [toD, mapped, sorted_bag (rowSize_antitone hd), recover_diagram hd]
  change (equalPartitions xs k b).card = _
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  refine
    { toFun := fun P => ⟨toD P.val, ?_⟩
      invFun := fun D => ⟨toP D.val, ?_⟩
      left_inv := fun P => Subtype.ext (fromId P.val P.property)
      right_inv := fun D => Subtype.ext (toId D.val D.property.2) }
  · obtain ⟨hmono,hbound,harea,_⟩ := canonical huv hs P.property
    exact ⟨by simpa only [toD, ← sum_rows, diagram_rowSize hbound] using harea, diagram_lower hmono⟩
  · exact build xs huv hs hlen (rowSize_le D.val) ((sum_rows D.val).trans D.property.1)
