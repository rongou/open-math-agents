import OMAStatements.S_mo_407089

/-!
# Extending critical multicolor Ramsey colorings

Credit: @gearashi

A coloring on the last admissible number of vertices cannot be extended by
one vertex. The colors on the new edges can be any vertex labeling of the old
graph. This yields a monochromatic clique of size one below its color's target,
all of whose vertices have that label. In particular, duplicating a vertex
forces it to lie in such a clique in every color. The argument below proves
the requisite finite multicolor Ramsey bound directly for the stated Sym2
coloring convention. This proves the full two-color case and every case where
the first target is two. A degree bound also settles the three-color target
(3,3,3), using a sixteen-vertex coloring with no monochromatic triangle.
-/

namespace OMA.R_mo_407089_R1
open Finset OMA.S_mo_407089
open scoped BigOperators

private theorem finite_bound {k : ℕ} (hk : 0 < k) (a : Fin k → ℕ) {V : Type}
    [DecidableEq V] (c : Sym2 V → Fin k) (S : Finset V)
    (large : (k+1) ^ (∑ i, a i) ≤ S.card) :
    ∃ i T, T ⊆ S ∧ T.card = a i ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → c s(x,y) = i := by
  classical
  let _ : NeZero k := ⟨by omega⟩
  induction hn : ∑ i, a i using Nat.strong_induction_on generalizing a S with
  | h n ih =>
    by_cases z : ∃ i, a i = 0
    · obtain ⟨i, hi⟩ := z
      exact ⟨i, ∅, empty_subset _, by simp [hi], by simp⟩
    push Not at z
    have hnpos : 0 < n := by
      have one := single_le_sum (f := a) (fun i _ => Nat.zero_le (a i)) (mem_univ (0 : Fin k))
      have := z (0 : Fin k)
      omega
    have hS : S.Nonempty := card_pos.mp (lt_of_lt_of_le (by positivity) large)
    obtain ⟨v, hv⟩ := hS
    let D := (k+1)^(n-1)
    have Dpos : 0 < D := by dsimp [D]; positivity
    have hsize : k * D ≤ (S.erase v).card := by
      rw [card_erase_of_mem hv]
      have poweq : (k+1)^n = (k+1)*D := by
        conv_lhs => rw [← Nat.sub_add_cancel hnpos, pow_succ']
      rw [hn, poweq, Nat.add_mul, one_mul] at large
      omega
    obtain ⟨j, _, bucket⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
      (s := S.erase v) (t := univ) (f := fun x => c s(v,x))
      (fun _ _ => mem_univ _) univ_nonempty (by simpa using hsize)
    let b := Function.update a j (a j-1)
    have same : ∑ i ∈ univ.erase j, b i = ∑ i ∈ univ.erase j, a i := by
      apply sum_congr rfl
      intro i hi
      exact Function.update_of_ne (ne_of_mem_erase hi) _ _
    have bj : b j = a j-1 := Function.update_self ..
    have dec : (∑ i, b i) + 1 = n := by
      have ha := sum_erase_add univ a (mem_univ j)
      have hb := sum_erase_add univ b (mem_univ j)
      have := z j
      omega
    have lower : (k+1)^(∑ i, b i) ≤ ((S.erase v).filter (fun x => c s(v,x) = j)).card := by
      simpa only [show (∑ i, b i) = n-1 by omega] using bucket
    obtain ⟨i, T, sub, size, clique⟩ := ih _ (show (∑ i, b i) < n by omega) b _ lower rfl
    have inS (x) (hx : x ∈ T) : x ∈ S := mem_of_mem_erase (mem_filter.mp (sub hx)).1
    by_cases eq : i = j
    · subst i
      have out : v ∉ T := fun h => (ne_of_mem_erase (mem_filter.mp (sub h)).1) rfl
      refine ⟨j, insert v T, insert_subset hv inS, ?_, ?_⟩
      · rw [card_insert_of_notMem out, size, bj]
        have := z j
        omega
      · intro x hx y hy ne
        rcases mem_insert.mp hx with rfl|hxt <;> rcases mem_insert.mp hy with rfl|hyt
        · exact (ne rfl).elim
        · exact (mem_filter.mp (sub hyt)).2
        · rw [Sym2.eq_swap]; exact (mem_filter.mp (sub hxt)).2
        · exact clique _ hxt _ hyt ne
    · exact ⟨i, T, fun x hx => inS x hx, size.trans (Function.update_of_ne eq _ _), clique⟩

private theorem arrows {k : ℕ} (hk : 0 < k) (a : Fin k → ℕ) :
    ∀ c : Sym2 (Fin (ramsey a)) → Fin k, ∃ (i : Fin k) (S : Finset (Fin (ramsey a))), S.card = a i ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c s(x,y) = i := by
  let P (n : ℕ) := ∀ c : Sym2 (Fin n) → Fin k, ∃ (i : Fin k) (S : Finset (Fin n)),
    S.card = a i ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c s(x,y) = i
  change sInf {n | P n} ∈ {n | P n}
  apply Nat.sInf_mem
  refine ⟨(k+1)^(∑ i, a i), ?_⟩
  intro c
  obtain ⟨i, T, _, size, clique⟩ := finite_bound hk a c univ (by simp)
  exact ⟨i, T, size, clique⟩

private theorem ramsey_ge_two {k : ℕ} (hk : 0 < k) (a : Fin k → ℕ) (ha : ∀ i, 2 ≤ a i) :
    2 ≤ ramsey a := by
  obtain ⟨i, S, size, _⟩ := arrows hk a (fun _ => ⟨0, hk⟩)
  have bound := card_le_univ S
  rw [size, Fintype.card_fin] at bound
  exact (ha i).trans bound

private theorem arrow_on_type {k : ℕ} (hk : 0 < k) (a : Fin k → ℕ) {V : Type}
    [Fintype V] (hV : Fintype.card V = ramsey a) (c : Sym2 V → Fin k) :
    ∃ (i : Fin k) (T : Finset V), T.card = a i ∧
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y → c s(x,y) = i := by
  classical
  let e : Fin (ramsey a) ≃ V := (Fintype.equivFinOfCardEq hV).symm
  obtain ⟨i, S, size, clique⟩ := arrows hk a (fun q => c (q.map e))
  refine ⟨i, S.map e.toEmbedding, (card_map _).trans size, ?_⟩
  intro x hx y hy ne
  obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
  obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
  exact clique _ hu _ hv (fun eq => ne (congrArg e eq))

private theorem partition_obstruction {k : ℕ} (hk : 0 < k) (a : Fin k → ℕ) (ha : ∀ i, 2 ≤ a i)
    (c : Sym2 (Fin (ramsey a-1)) → Fin k)
    (avoids : ∀ i (S : Finset (Fin (ramsey a-1))), S.card = a i →
      ¬ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → c s(x,y) = i))
    (f : Fin (ramsey a-1) → Fin k) :
    ∃ (i : Fin k) (T : Finset (Fin (ramsey a-1))), T.card = a i-1 ∧
      (∀ x ∈ T, f x = i) ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → c s(x,y) = i := by
  classical
  let edge : Option (Fin (ramsey a-1)) → Option (Fin (ramsey a-1)) → Fin k
    | none, none => ⟨0,hk⟩
    | some x, none => f x
    | none, some y => f y
    | some x, some y => c s(x,y)
  let ext : Sym2 (Option (Fin (ramsey a-1))) → Fin k := Sym2.lift
    ⟨edge, by intro x y; cases x <;> cases y <;> simp [edge, Sym2.eq_swap]⟩
  have cardV : Fintype.card (Option (Fin (ramsey a-1))) = ramsey a := by
    have := ramsey_ge_two hk a ha
    simp only [Fintype.card_option, Fintype.card_fin]
    omega
  obtain ⟨i, U, size, clique⟩ := arrow_on_type hk a cardV ext
  have old : ∀ x ∈ eraseNone U, ∀ y ∈ eraseNone U, x ≠ y → c s(x,y) = i := by
    intro x hx y hy ne
    exact clique _ (mem_eraseNone.mp hx) _ (mem_eraseNone.mp hy) (by simpa using ne)
  have newVertex : none ∈ U := by
    by_contra hn
    exact avoids i _ ((card_eraseNone_of_not_mem hn).trans size) old
  refine ⟨i, eraseNone U, (card_eraseNone_of_mem newVertex).trans (by rw [size]), ?_, old⟩
  intro x hx
  exact clique none newVertex _ (mem_eraseNone.mp hx) (by simp)

private theorem rooted_cliques {k : ℕ} (hk : 0 < k) (a : Fin k → ℕ) (ha : ∀ i, 2 ≤ a i)
    (c : Sym2 (Fin (ramsey a-1)) → Fin k)
    (avoids : ∀ i (S : Finset (Fin (ramsey a-1))), S.card = a i →
      ¬ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → c s(x,y) = i)) (color : Fin k) (v : Fin (ramsey a-1)) :
    ∃ T : Finset (Fin (ramsey a-1)), v ∈ T ∧ T.card = a color-1 ∧
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y → c s(x,y) = color := by
  classical
  let f (x : Fin (ramsey a-1)) := if x = v then color else c s(v,x)
  obtain ⟨i, T, size, labels, clique⟩ := partition_obstruction hk a ha c avoids f
  by_cases hv : v ∈ T
  · have eq : color = i := by simpa [f] using labels v hv
    subst i
    exact ⟨T, hv, size, clique⟩
  · exfalso
    apply avoids i (insert v T) (by rw [card_insert_of_notMem hv, size]; have := ha i; omega)
    intro x hx y hy ne
    rcases mem_insert.mp hx with rfl|hxt <;> rcases mem_insert.mp hy with rfl|hyt
    · exact (ne rfl).elim
    · simpa [f, ne.symm] using labels y hyt
    · rw [Sym2.eq_swap]; simpa [f, ne] using labels x hxt
    · exact clique _ hxt _ hyt ne

private theorem ramsey_one (a : Fin 1 → ℕ) : ramsey a = a 0 := by
  apply le_antisymm
  · apply Nat.sInf_le
    intro c
    exact ⟨0, univ, by simp, fun _ _ _ _ _ => Subsingleton.elim _ _⟩
  · obtain ⟨i, S, size, _⟩ := arrows (by decide) a (fun _ => 0)
    have hi : i = 0 := Subsingleton.elim _ _
    simpa [size, hi] using card_le_univ S


private theorem trailing_le (m : ℕ) (a : Fin (m+2) → ℕ) (ha : 2 ≤ a 0) :
    ramsey (fun i : Fin (m+1) => a i.succ) ≤ ramsey a := by
  apply Nat.sInf_le
  intro c
  obtain ⟨i, S, size, clique⟩ := arrows (by omega) a (fun e => (c e).succ)
  cases i using Fin.cases with
  | zero =>
    have big : 1 < S.card := by omega
    obtain ⟨x, hx, y, hy, ne⟩ := one_lt_card.mp big
    exact ((Fin.succ_ne_zero _) (clique x hx y hy ne)).elim
  | succ j =>
    exact ⟨j, S, size, fun x hx y hy ne => Fin.succ_injective _ (clique x hx y hy ne)⟩

private theorem first_two (m : ℕ) (a : Fin (m+2) → ℕ) (ha : a 0 = 2)
    (c : Sym2 (Fin (ramsey a-1)) → Fin (m+2))
    (avoids : ∀ i (S : Finset (Fin (ramsey a-1))), S.card = a i →
      ¬ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → c s(x,y) = i)) :
    ∃ S : Finset (Fin (ramsey a-1)), S.card = ramsey (fun i : Fin (m+1) => a i.succ)-1 ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c s(x,y) ≠ 0 := by
  classical
  have le := trailing_le m a ha.ge
  have room : ramsey (fun i : Fin (m+1) => a i.succ)-1 ≤
      (univ : Finset (Fin (ramsey a-1))).card := by simpa using Nat.sub_le_sub_right le 1
  obtain ⟨S, _, size⟩ := exists_subset_card_eq room
  refine ⟨S, size, ?_⟩
  intro x _ y _ ne red
  apply avoids 0 {x,y} (by simp [ne, ha])
  intro u hu v hv huv
  simp only [mem_insert, mem_singleton] at hu hv
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> simp_all [Sym2.eq_swap]


private theorem add_vertex {V : Type} [DecidableEq V] {k : ℕ} (c : Sym2 V → Fin k)
    {i : Fin k} {v : V} {T : Finset V}
    (clique : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → c s(x,y) = i)
    (joined : ∀ x ∈ T, c s(v,x) = i) :
    ∀ x ∈ insert v T, ∀ y ∈ insert v T, x ≠ y → c s(x,y) = i := by
  intro x hx y hy ne
  rcases mem_insert.mp hx with rfl|hxt <;> rcases mem_insert.mp hy with rfl|hyt
  · exact (ne rfl).elim
  · exact joined _ hyt
  · rw [Sym2.eq_swap]; exact joined _ hxt
  · exact clique _ hxt _ hyt ne

private theorem common_independent {m : ℕ} (a : Fin (m+2) → ℕ)
    (c : Sym2 (Fin (ramsey a-1)) → Fin (m+2))
    (avoids : ∀ i (T : Finset (Fin (ramsey a-1))), T.card = a i →
      ¬ (∀ x ∈ T, ∀ y ∈ T, x ≠ y → c s(x,y) = i))
    (A S : Finset (Fin (ramsey a-1))) (size : A.card+2 = a 0)
    (clique : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → c s(x,y) = 0) (apart : Disjoint A S)
    (joined : ∀ x ∈ A, ∀ y ∈ S, c s(x,y) = 0) :
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c s(x,y) ≠ 0 := by
  classical
  intro x hx y hy ne red
  have xa : x ∉ A := fun h => Finset.disjoint_left.mp apart h hx
  have ya : y ∉ A := fun h => Finset.disjoint_left.mp apart h hy
  apply avoids 0 (insert x (insert y A)) (by simp [xa, ya, ne, size])
  apply add_vertex c (add_vertex c clique (fun z hz => Sym2.eq_swap ▸ joined z hz y hy))
  intro z hz
  rcases mem_insert.mp hz with rfl|hza
  · exact red
  · rw [Sym2.eq_swap]; exact joined _ hza _ hx

private theorem two_colors (a : Fin 2 → ℕ) (ha : ∀ i, 2 ≤ a i)
    (c : Sym2 (Fin (ramsey a-1)) → Fin 2)
    (avoids : ∀ i (S : Finset (Fin (ramsey a-1))), S.card = a i →
      ¬ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → c s(x,y) = i)) :
    ∃ S : Finset (Fin (ramsey a-1)), S.card = ramsey (fun i : Fin 1 => a i.succ)-1 ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c s(x,y) ≠ 0 := by
  let v : Fin (ramsey a-1) := ⟨0, by have := ramsey_ge_two (by decide) a ha; omega⟩
  obtain ⟨T, _, size, blue⟩ := rooted_cliques (by decide) a ha c avoids (1 : Fin 2) v
  refine ⟨T, ?_, ?_⟩
  · rw [ramsey_one]
    exact size
  · intro x hx y hy ne
    rw [blue _ hx _ hy ne]
    decide

private theorem arrow_in_set {k : ℕ} (hk : 0 < k) (a : Fin k → ℕ) {V : Type} [DecidableEq V]
    (c : Sym2 V → Fin k) (S : Finset V) (enough : ramsey a ≤ S.card) :
    ∃ (i : Fin k) (T : Finset V), T ⊆ S ∧ T.card = a i ∧
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y → c s(x,y) = i := by
  classical
  obtain ⟨U, sub, size⟩ := exists_subset_card_eq enough
  have hu : Fintype.card ↥U = ramsey a := by simpa using size
  obtain ⟨i, Q, card, mono⟩ := arrow_on_type hk a hu (fun e => c (e.map Subtype.val))
  refine ⟨i, Q.map (Function.Embedding.subtype _), ?_, (card_map _).trans card, ?_⟩
  · intro x hx
    obtain ⟨u, _, rfl⟩ := mem_map.mp hx
    exact sub u.2
  · intro x hx y hy ne
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
    obtain ⟨w, hw, rfl⟩ := mem_map.mp hy
    exact mono _ hu _ hw (fun eq => ne (congrArg Subtype.val eq))

private theorem neighbor_bound {k : ℕ} (hk : 0 < k) (a : Fin k → ℕ) (ha : ∀ i, 2 ≤ a i)
    (c : Sym2 (Fin (ramsey a-1)) → Fin k)
    (avoids : ∀ i (T : Finset (Fin (ramsey a-1))), T.card = a i →
      ¬ (∀ x ∈ T, ∀ y ∈ T, x ≠ y → c s(x,y) = i)) (v : Fin (ramsey a-1)) (i : Fin k) :
    ((univ.erase v).filter (fun x => c s(v,x) = i)).card <
      ramsey (Function.update a i (a i-1)) := by
  classical
  by_contra! enough
  obtain ⟨j,T,sub,size,clique⟩ := arrow_in_set hk (Function.update a i (a i-1)) c _ enough
  by_cases h : j = i
  · subst j
    have out : v ∉ T := fun h => (ne_of_mem_erase (mem_filter.mp (sub h)).1) rfl
    apply avoids i (insert v T) (by
      rw [card_insert_of_notMem out, size, Function.update_self]
      have := ha i
      omega)
    exact add_vertex c clique (fun x hx => (mem_filter.mp (sub hx)).2)
  · exact avoids j T (size.trans (Function.update_of_ne h _ _)) clique

private theorem triangle_budget (m : ℕ) (a : Fin (m+2) → ℕ) (ha : ∀ i, 2 ≤ a i) (h3 : a 0 = 3)
    (c : Sym2 (Fin (ramsey a-1)) → Fin (m+2))
    (avoids : ∀ i (T : Finset (Fin (ramsey a-1))), T.card = a i →
      ¬ (∀ x ∈ T, ∀ y ∈ T, x ≠ y → c s(x,y) = i))
    (short : ∀ A S : Finset (Fin (ramsey a-1)), A.card+2 = a 0 →
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → c s(x,y) = 0) → Disjoint A S →
      (∀ x ∈ A, ∀ y ∈ S, c s(x,y) = 0) → S.card < ramsey (fun i : Fin (m+1) => a i.succ)-1) :
    ramsey a-2 < ramsey (fun i : Fin (m+1) => a i.succ)-1 +
      ∑ j : Fin (m+1), (ramsey (Function.update a j.succ (a j.succ-1))-1) := by
  classical
  let v : Fin (ramsey a-1) := ⟨0, by have := ramsey_ge_two (by omega) a ha; omega⟩
  let star (i : Fin (m+2)) := (univ.erase v).filter (fun x => c s(v,x) = i)
  have partition : ramsey a-2 = ∑ i, (star i).card := by
    have h := card_eq_sum_card_fiberwise (s := univ.erase v) (t := univ) (f := fun x => c s(v,x))
      (by simp [Set.MapsTo])
    simpa [star, card_erase_of_mem (mem_univ v), Nat.sub_sub] using h
  have red : (star 0).card < ramsey (fun i : Fin (m+1) => a i.succ)-1 := by
    apply short {v} (star 0) (by simp [h3])
    · simp
    · simp [star]
    · intro x hx y hy
      obtain rfl := mem_singleton.mp hx
      exact (mem_filter.mp hy).2
  rw [partition, Fin.sum_univ_succ]
  apply Nat.add_lt_add_of_lt_of_le red
  apply sum_le_sum
  intro j _
  have hj := neighbor_bound (by omega) a ha c avoids v j.succ
  dsimp [star]
  omega


private theorem pair_clique {V : Type} [DecidableEq V] {k : ℕ} (c : Sym2 V → Fin k)
    {x y : V} {i : Fin k} (edge : c s(x,y) = i) :
    ∀ u ∈ ({x,y} : Finset V), ∀ v ∈ ({x,y} : Finset V), u ≠ v → c s(u,v) = i := by
  intro u hu v hv ne
  simp only [mem_insert, mem_singleton] at hu hv
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> simp_all [Sym2.eq_swap]

-- Two colors able to appear on distinct edges force a triangle on six vertices.
private theorem six_bound {k : ℕ} (a : Fin k → ℕ) (u v : Fin k)
    (hu : a u = 3) (hv : a v = 3) (other : ∀ j, j ≠ u → j ≠ v → a j = 2) : ramsey a ≤ 6 := by
  classical
  apply Nat.sInf_le
  intro c
  by_contra no
  have dich {x y : Fin 6} (ne : x ≠ y) : c s(x,y) = u ∨ c s(x,y) = v := by
    by_contra! h
    apply no
    refine ⟨c s(x,y), {x,y}, ?_, pair_clique c rfl⟩
    simp [ne, other _ h.1 h.2]
  have side (i j : Fin k) (ai : a i = 3) (aj : a j = 3) (S : Finset (Fin 6)) (hs : 3 ≤ S.card)
      (old : (0 : Fin 6) ∉ S) (joined : ∀ x ∈ S, c s(0,x) = i)
      (choices : ∀ x y : Fin 6, x ≠ y → c s(x,y) = i ∨ c s(x,y) = j) : False := by
    obtain ⟨T, sub, size⟩ := exists_subset_card_eq hs
    by_cases mono : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → c s(x,y) = j
    · exact no ⟨j, T, size.trans aj.symm, mono⟩
    push Not at mono
    obtain ⟨x, hx, y, hy, ne, notj⟩ := mono
    have edge := (choices x y ne).resolve_right notj
    have nx : (0 : Fin 6) ≠ x := fun eq => old (eq ▸ sub hx)
    have ny : (0 : Fin 6) ≠ y := fun eq => old (eq ▸ sub hy)
    apply no
    refine ⟨i, insert 0 ({x,y} : Finset (Fin 6)), by simp [nx, ny, ne, ai], add_vertex c (pair_clique c edge) ?_⟩
    intro w hw
    rcases mem_insert.mp hw with rfl|hw
    · exact joined _ (sub hx)
    · obtain rfl := mem_singleton.mp hw
      exact joined _ (sub hy)
  let S := (univ : Finset (Fin 6)).erase 0
  let test (x : Fin 6) := c s(0,x) = u
  have total := card_filter_add_card_filter_not (s := S) test
  have card : S.card = 5 := by decide
  by_cases many : 3 ≤ (S.filter test).card
  · exact side u v hu hv _ many (by simp [S]) (fun _ h => (mem_filter.mp h).2)
      (fun _ _ ne => dich ne)
  · apply side v u hv hu (S.filter fun x => ¬ test x) (by omega) (by simp [S])
    · intro x hx
      have h0 : (0 : Fin 6) ≠ x := (ne_of_mem_erase (mem_filter.mp hx).1).symm
      exact (dich h0).resolve_left (mem_filter.mp hx).2
    · exact fun _ _ ne => (dich ne).symm

set_option maxRecDepth 30000 in
private theorem sixteen_lower : 17 ≤ ramsey (fun _ : Fin 3 => 3) := by
  let hue (t : ℕ) : Fin 3 :=
    if t ∈ ({1,8,10,12,15} : Finset ℕ) then 0
    else if t ∈ ({2,3,7,11,13} : Finset ℕ) then 1 else 2
  let c : Sym2 (Fin 16) → Fin 3 := Sym2.lift
    ⟨fun x y => hue (Nat.xor x.val y.val), fun x y => congrArg hue (Nat.xor_comm _ _)⟩
  have cert : ∀ x y z : Fin 16, x ≠ y → y ≠ z → x ≠ z →
      ¬ (c s(x,y) = c s(y,z) ∧ c s(x,y) = c s(x,z)) := by
    decide +kernel
  by_contra! lower
  have enough : ramsey (fun _ : Fin 3 => 3) ≤ (univ : Finset (Fin 16)).card := by
    simpa using (show ramsey (fun _ : Fin 3 => 3) ≤ 16 by omega)
  obtain ⟨i, T, _, size, mono⟩ := arrow_in_set (by decide) (fun _ : Fin 3 => 3) c _ enough
  obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := card_eq_three.mp size
  have hxy := mono x (by simp) y (by simp) xy
  have hxz := mono x (by simp) z (by simp) xz
  have hyz := mono y (by simp) z (by simp) yz
  exact cert x y z xy yz xz ⟨hxy.trans hyz.symm, hxy.trans hxz.symm⟩

private theorem three_budget :
    ¬ (ramsey (fun _ : Fin 3 => 3)-2 < ramsey (fun _ : Fin 2 => 3)-1 +
      ∑ j : Fin 2, (ramsey (Function.update (fun _ : Fin 3 => 3) j.succ 2)-1)) := by
  have h₃ := sixteen_lower
  have h₂ := six_bound (fun _ : Fin 2 => 3) 0 1 rfl rfl (by decide)
  have h₀ := six_bound (Function.update (fun _ : Fin 3 => 3) (1 : Fin 3) 2) 0 2
    (by decide) (by decide) (by decide)
  have h₁ := six_bound (Function.update (fun _ : Fin 3 => 3) (2 : Fin 3) 2) 0 1
    (by decide) (by decide) (by decide)
  rw [Fin.sum_univ_two]
  change ¬ (ramsey (fun _ : Fin 3 => 3)-2 < _ +
    ((ramsey (Function.update (fun _ : Fin 3 => 3) 1 2)-1) +
    (ramsey (Function.update (fun _ : Fin 3 => 3) 2 2)-1)))
  omega


/-- The first color is triangle-free. The neighborhood Ramsey bounds leave room for a counterexample. -/
def H1 : Prop := ∀ (m : ℕ), 1 ≤ m → ∀ (a : Fin (m+2) → ℕ), (∀ i, 2 ≤ a i) →
  a 0 = 3 → (m ≠ 1 ∨ ∃ i, a i ≠ 3) →
  ramsey a-2 < ramsey (fun i : Fin (m+1) => a i.succ)-1 +
    ∑ j : Fin (m+1), (ramsey (Function.update a j.succ (a j.succ-1))-1) →
  ∀ c : Sym2 (Fin (ramsey a-1)) → Fin (m+2),
    (∀ i (T : Finset (Fin (ramsey a-1))), T.card = a i →
      ¬ (∀ x ∈ T, ∀ y ∈ T, x ≠ y → c s(x,y) = i)) →
    (∀ f : Fin (ramsey a-1) → Fin (m+2), ∃ (i : Fin (m+2)) (T : Finset (Fin (ramsey a-1))),
      T.card = a i-1 ∧ (∀ x ∈ T, f x = i) ∧
        ∀ x ∈ T, ∀ y ∈ T, x ≠ y → c s(x,y) = i) →
    (∀ i v, ∃ T : Finset (Fin (ramsey a-1)), v ∈ T ∧ T.card = a i-1 ∧
        ∀ x ∈ T, ∀ y ∈ T, x ≠ y → c s(x,y) = i) →
    (∀ A S : Finset (Fin (ramsey a-1)), A.card+2 = a 0 →
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → c s(x,y) = 0) → Disjoint A S →
      (∀ x ∈ A, ∀ y ∈ S, c s(x,y) = 0) → S.card < ramsey (fun i : Fin (m+1) => a i.succ)-1) →
    ∃ S : Finset (Fin (ramsey a-1)), S.card = ramsey (fun i : Fin (m+1) => a i.succ)-1 ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c s(x,y) ≠ 0

/-- The first target is four or larger. Every first-color clique two below the target has too few common neighbors. -/
def H2 : Prop := ∀ (m : ℕ), 1 ≤ m → ∀ (a : Fin (m+2) → ℕ), (∀ i, 2 ≤ a i) →
  4 ≤ a 0 →
  ∀ c : Sym2 (Fin (ramsey a-1)) → Fin (m+2),
    (∀ i (T : Finset (Fin (ramsey a-1))), T.card = a i →
      ¬ (∀ x ∈ T, ∀ y ∈ T, x ≠ y → c s(x,y) = i)) →
    (∀ f : Fin (ramsey a-1) → Fin (m+2), ∃ (i : Fin (m+2)) (T : Finset (Fin (ramsey a-1))),
      T.card = a i-1 ∧ (∀ x ∈ T, f x = i) ∧
        ∀ x ∈ T, ∀ y ∈ T, x ≠ y → c s(x,y) = i) →
    (∀ i v, ∃ T : Finset (Fin (ramsey a-1)), v ∈ T ∧ T.card = a i-1 ∧
        ∀ x ∈ T, ∀ y ∈ T, x ≠ y → c s(x,y) = i) →
    (∀ A S : Finset (Fin (ramsey a-1)), A.card+2 = a 0 →
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → c s(x,y) = 0) → Disjoint A S →
      (∀ x ∈ A, ∀ y ∈ S, c s(x,y) = 0) → S.card < ramsey (fun i : Fin (m+1) => a i.succ)-1) →
    ∃ S : Finset (Fin (ramsey a-1)), S.card = ramsey (fun i : Fin (m+1) => a i.succ)-1 ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c s(x,y) ≠ 0

theorem main : H1 → H2 → type_of% @OMA.S_mo_407089.main := by
  intro triangle larger m a ha c avoids
  by_cases hm : m = 0
  · subst m
    exact two_colors a ha c avoids
  by_cases ht : a 0 = 2
  · exact first_two m a ht c avoids
  by_contra noSet
  have short (A S : Finset (Fin (ramsey a-1))) (size : A.card+2 = a 0)
      (clique : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → c s(x,y) = 0) (apart : Disjoint A S)
      (joined : ∀ x ∈ A, ∀ y ∈ S, c s(x,y) = 0) :
      S.card < ramsey (fun i : Fin (m+1) => a i.succ)-1 := by
    by_contra! large
    obtain ⟨T, sub, hcard⟩ := exists_subset_card_eq large
    have independent := common_independent a c avoids A S size clique apart joined
    exact noSet ⟨T, hcard, fun x hx y hy ne => independent _ (sub hx) _ (sub hy) ne⟩
  have part := partition_obstruction (by omega) a ha c avoids
  have rooted := rooted_cliques (by omega) a ha c avoids
  apply noSet
  by_cases h3 : a 0 = 3
  · have budget := triangle_budget m a ha h3 c avoids short
    have remaining : m ≠ 1 ∨ ∃ i, a i ≠ 3 := by
      by_contra! equal
      obtain ⟨rfl, all⟩ := equal
      have eq : a = fun _ => 3 := funext all
      subst a
      exact three_budget budget
    exact triangle m (by omega) a ha h3 remaining budget c avoids part rooted short
  · exact larger m (by omega) a ha (by have := ha 0; omega) c avoids part rooted short

end OMA.R_mo_407089_R1

