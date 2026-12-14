import OMAStatements.S_oeis_a354568

/-!
# Hamiltonian Kneser graphs in the dense range

Source: https://oeis.org/A354568

The full result is due to Arturo Merino, Torsten Mütze and Namrata
(https://arxiv.org/abs/2212.03918).
This reduction proves every case with n ≥ 2k², including the full k = 1 range,
and checks explicit cycles for (n,k) = (6,2), (7,2). It uses Dirac's longest-path
argument and a bound on the number of k-sets that meet a given k-set.
-/

namespace OMA.R_oeis_a354568_R1

open OMA.S_oeis_a354568
open SimpleGraph Finset

private theorem path_card {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {a b : V} {p : G.Walk a b} (hp : p.IsPath) : p.support.toFinset.card = p.length + 1 := by
  rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support]

private theorem longest_path {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsPath ∧
      ∀ c d : V, ∀ q : G.Walk c d, q.IsPath → q.length ≤ p.length := by
  classical
  let HasLength (n : ℕ) : Prop := ∃ a b : V, ∃ p : G.Walk a b, p.IsPath ∧ p.length = n
  let lengths := (range (Fintype.card V + 1)).filter HasLength
  let a : V := Classical.choice ‹Nonempty V›
  have hzero : 0 ∈ lengths :=
    mem_filter.mpr ⟨mem_range.mpr (by omega), a, a, .nil, Walk.IsPath.nil, rfl⟩
  have hne : lengths.Nonempty := ⟨0, hzero⟩
  obtain ⟨u, v, p, pp, plen⟩ := (mem_filter.mp (lengths.max'_mem hne)).2
  refine ⟨u, v, p, pp, ?_⟩
  intro c d q hq
  have hbound : q.length + 1 ≤ Fintype.card V := by
    rw [← path_card hq]
    exact card_le_univ _
  rw [plen]
  exact lengths.le_max' _ (mem_filter.mpr ⟨mem_range.mpr (by omega), c, d, q, hq, rfl⟩)

private theorem support_drop {V : Type} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (i : ℕ) (hi : i ≤ p.length) :
    (p.drop i).support = p.support.drop i := by
  induction p generalizing i with
  | nil =>
    have h : i = 0 := by simpa using hi
    subst i
    rfl
  | cons h p ih =>
    cases i with
    | zero => simp [Walk.drop]
    | succ i =>
      simpa [Walk.drop] using ih i (by simpa using hi)

private theorem close_path {V : Type} {G : SimpleGraph V} {a b : V}
    {p : G.Walk a b} (hp : p.IsPath) (hlen : 2 ≤ p.length)
    (i : ℕ) (hi : i < p.length)
    (ha : G.Adj a (p.getVert (i+1))) (hb : G.Adj b (p.getVert i)) :
    ∃ c : G.Walk a a, c.IsCycle ∧ c.length = p.length + 1 ∧
      ∀ v : V, v ∈ c.support ↔ v ∈ p.support := by
  let mid := (p.take i).append ((p.drop (i+1)).reverse.cons hb.symm)
  have hm : mid.support.Perm p.support := by
    dsimp [mid]
    rw [Walk.support_append, Walk.support_cons, List.tail_cons, Walk.support_take, Walk.support_reverse,
      support_drop _ _ (by omega : i+1 ≤ p.length)]
    exact ((List.reverse_perm _).append_left _).trans (List.Perm.of_eq (List.take_append_drop _ _))
  have hmLen : mid.length = p.length := by
    have h := hm.length_eq
    simpa only [Walk.length_support, Nat.add_right_cancel_iff] using h
  let c := mid.concat ha.symm
  have hcLen : c.length = p.length + 1 := by simp [c, hmLen]
  have hcNe : ¬c.Nil := by
    intro h
    have hz : c.length = 0 := h.length_eq_zero
    omega
  have htail : c.support.tail.Perm mid.support := by
    rw [show c.support = mid.support ++ [a] by simp [c, Walk.support_concat],
      List.tail_append_of_ne_nil mid.support_ne_nil]
    exact List.perm_append_comm.trans (List.Perm.of_eq mid.cons_tail_support)
  have hpath : c.tail.IsPath := Walk.IsPath.mk' (by
    rw [Walk.support_tail_of_not_nil c hcNe]
    exact (htail.trans hm).nodup_iff.mpr hp.support_nodup)
  refine ⟨c, Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨hpath, by omega⟩, hcLen, ?_⟩
  intro v
  rw [show c.support = mid.support ++ [a] by simp [c, Walk.support_concat],
    List.mem_append, List.mem_singleton, hm.mem_iff]
  constructor
  · rintro (h | rfl)
    · exact h
    · exact p.start_mem_support
  · exact Or.inl

private theorem path_close_index {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : V} (p : G.Walk a b)
    (ha : ∀ v : V, G.Adj a v → v ∈ p.support)
    (hb : ∀ v : V, G.Adj b v → v ∈ p.support)
    (hdegree : p.length < G.degree a + G.degree b) :
    ∃ i < p.length, G.Adj a (p.getVert (i+1)) ∧ G.Adj b (p.getVert i) := by
  classical
  let A := (range p.length).filter (fun i => G.Adj a (p.getVert (i+1)))
  let B := (range p.length).filter (fun i => G.Adj b (p.getVert i))
  have hA : G.neighborFinset a ⊆ A.image (fun i => p.getVert (i+1)) := by
    intro v hv
    have h := (G.mem_neighborFinset a v).mp hv
    have hm := ha v h
    let j := p.support.idxOf v
    have hj : j ≤ p.length := by
      have le := List.idxOf_lt_length_iff.mpr hm
      rw [Walk.length_support] at le
      exact Nat.lt_succ_iff.mp le
    have he : p.getVert j = v := p.getVert_support_idxOf hm
    have hj0 : j ≠ 0 := by
      intro hz
      rw [hz, p.getVert_zero] at he
      exact h.ne he
    let i := j-1
    have hi : i+1 = j := by dsimp [i]; omega
    have hiL : i < p.length := by omega
    exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_range.mpr hiL, by rwa [hi,he]⟩, by rw [hi,he]⟩
  have hB : G.neighborFinset b ⊆ B.image p.getVert := by
    intro v hv
    have h := (G.mem_neighborFinset b v).mp hv
    have hm := hb v h
    let i := p.support.idxOf v
    have hi : i ≤ p.length := by
      have le := List.idxOf_lt_length_iff.mpr hm
      rw [Walk.length_support] at le
      exact Nat.lt_succ_iff.mp le
    have he : p.getVert i = v := p.getVert_support_idxOf hm
    have hiL : i < p.length := lt_of_le_of_ne hi (by
      intro heq
      rw [heq, p.getVert_length] at he
      exact h.ne he)
    exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_range.mpr hiL, by simpa only [he] using h⟩, he⟩
  have hAc : G.degree a ≤ A.card := (card_le_card hA).trans card_image_le
  have hBc : G.degree b ≤ B.card := (card_le_card hB).trans card_image_le
  have hUnion : (A ∪ B).card ≤ p.length := by
    rw [← card_range p.length]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have hi : (A ∩ B).Nonempty := by
    by_contra hz
    have he := not_nonempty_iff_eq_empty.mp hz
    have hc := card_union_add_card_inter A B
    rw [he, card_empty, add_zero] at hc
    omega
  obtain ⟨i, hi⟩ := hi
  obtain ⟨hai, hbi⟩ := mem_inter.mp hi
  exact ⟨i, mem_range.mp (mem_filter.mp hai).1, (mem_filter.mp hai).2, (mem_filter.mp hbi).2⟩

private theorem dense_hamiltonian {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcard : 3 ≤ Fintype.card V)
    (hdegree : ∀ v : V, Fintype.card V ≤ 2 * G.degree v) : G.IsHamiltonian := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨a, b, p, hp, longest⟩ := longest_path G
  have ha (v : V) (hav : G.Adj a v) : v ∈ p.support := by
    by_contra h
    have hbound := longest v b (.cons hav.symm p) (hp.cons h)
    simp at hbound
  have hb (v : V) (hbv : G.Adj b v) : v ∈ p.support := by
    by_contra h
    have hbound := longest a v (p.concat hbv) (hp.concat h hbv)
    simp at hbound
  let S := p.support.toFinset
  have hS : S.card = p.length + 1 := path_card hp
  have hplen : p.length + 1 ≤ Fintype.card V := by rw [← hS]; exact card_le_univ S
  have hsub : G.neighborFinset a ⊆ S.erase a := by
    intro v hv
    have hav := (G.mem_neighborFinset a v).mp hv
    exact mem_erase.mpr ⟨hav.ne.symm, List.mem_toFinset.mpr (ha v hav)⟩
  have hda : G.degree a ≤ p.length := by
    have h := card_le_card hsub
    rw [card_erase_of_mem (List.mem_toFinset.mpr p.start_mem_support), hS] at h
    simpa using h
  have hA := hdegree a
  have hB := hdegree b
  obtain ⟨i, hi, hai, hbi⟩ := path_close_index p ha hb (by omega)
  obtain ⟨c, hc, hclen, hsupport⟩ := close_path hp (by omega) i hi hai hbi
  have all : S = univ := by
    by_contra h
    have hex : ∃ v : V, v ∉ S := by
      by_contra no
      apply h
      ext v
      simp only [mem_univ, iff_true]
      by_contra hv
      exact no ⟨v, hv⟩
    obtain ⟨v, hv⟩ := hex
    have none (x : V) (hx : x ∈ S) : ¬G.Adj x v := by
      intro hxv
      have hxc : x ∈ c.support := (hsupport x).mpr (List.mem_toFinset.mp hx)
      let q := c.rotate x hxc
      have hq : q.IsCycle := (Walk.isCycle_rotate hxc).mpr hc
      have hqNo : v ∉ q.tail.support := by
        intro hvt
        have hvs : v ∈ q.support :=
          List.mem_of_mem_tail (Walk.support_tail_of_not_nil q hq.not_nil ▸ hvt)
        have hvc : v ∈ c.support := (Walk.mem_support_rotate_iff c x hxc).mp hvs
        exact hv (List.mem_toFinset.mpr ((hsupport v).mp hvc))
      have hbound := longest _ _ (q.tail.concat hxv) (hq.isPath_tail.concat hqNo hxv)
      have hqLen : q.length = c.length := Walk.length_rotate c x hxc
      have hqTail := Walk.length_tail_add_one hq.not_nil
      rw [Walk.length_concat] at hbound
      omega
    have hvsub : G.neighborFinset v ⊆ univ \ S := by
      intro x hx
      refine mem_sdiff.mpr ⟨mem_univ _, fun hxs => ?_⟩
      exact none x hxs ((G.mem_neighborFinset v x).mp hx).symm
    have hvBound := card_le_card hvsub
    rw [card_sdiff_of_subset (subset_univ S), card_univ, hS] at hvBound
    have hvdegree := hdegree v
    change G.degree v ≤ _ at hvBound
    omega
  have hcardeq : c.length = Fintype.card V := by
    rw [hclen, ← hS, all, card_univ]
  exact fun _ => ⟨a, c, Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hc,hcardeq⟩⟩

private abbrev Vertex (n k : ℕ) := {s : Finset (Fin n) // s.card = k}

private instance (n k : ℕ) : DecidableRel (kneser n k).Adj :=
  fun v w => inferInstanceAs (Decidable (v ≠ w ∧
    (Disjoint v.val w.val ∨ Disjoint w.val v.val)))

private def through {n k : ℕ} (x : Fin n) : Finset (Vertex n k) :=
  univ.filter (fun v => x ∈ v.val)

private theorem through_card {n k : ℕ} (hk : 1 ≤ k) (x : Fin n) :
    (through (k := k) x).card = (n-1).choose (k-1) := by
  let T := (univ.erase x).powersetCard (k-1)
  have hT : T.card = (n-1).choose (k-1) := by simp [T, card_powersetCard]
  rw [← hT]
  refine card_bij (fun v _ => v.val.erase x) ?_ ?_ ?_
  · intro v hv
    have hx : x ∈ v.val := (mem_filter.mp hv).2
    refine mem_powersetCard.mpr ⟨?_, by rw [card_erase_of_mem hx, v.property]⟩
    intro z hz
    exact mem_erase.mpr ⟨(mem_erase.mp hz).1, mem_univ _⟩
  · intro u hu v hv he
    have hx : x ∈ u.val := (mem_filter.mp hu).2
    have hy : x ∈ v.val := (mem_filter.mp hv).2
    apply Subtype.ext
    calc
      u.val = insert x (u.val.erase x) := (insert_erase hx).symm
      _ = insert x (v.val.erase x) := congrArg (insert x) he
      _ = v.val := insert_erase hy
  · intro s hs
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hs
    have hx : x ∉ s := fun h => (mem_erase.mp (hsub h)).1 rfl
    let v : Vertex n k := ⟨insert x s, by rw [card_insert_of_notMem hx, hcard,
      Nat.sub_add_cancel hk]⟩
    refine ⟨v, mem_filter.mpr ⟨mem_univ _, mem_insert_self _ _⟩, ?_⟩
    exact erase_insert hx

private theorem kneser_dense {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k < n)
    (hlarge : 2 * k ^ 2 ≤ n) : (kneser n k).IsHamiltonian := by
  classical
  let T := (n-1).choose (k-1)
  let N := Fintype.card (Vertex n k)
  have hN : N = n.choose k := by simp [N, Fintype.card_finset_len]
  have hrel : n * T = k * N := by
    have e := Nat.add_one_mul_choose_eq (n-1) (k-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.sub_add_cancel hk] at e
    simpa [T, hN, mul_comm] using e
  have hT : 0 < T := Nat.choose_pos (by omega)
  have hnBound : n ≤ k * N := by
    calc
      n = n * 1 := by simp
      _ ≤ n * T := Nat.mul_le_mul_left n (show 1 ≤ T from hT)
      _ = k * N := hrel
  have hn3 : 3 ≤ N := by
    by_contra! h
    have hle := Nat.mul_le_mul_left k (show N ≤ 2 by omega)
    omega
  have hhalf : 2 * (k * T) ≤ N := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < k by omega)
    calc
      k * (2 * (k * T)) = (2 * k ^ 2) * T := by ring
      _ ≤ n * T := Nat.mul_le_mul_right T hlarge
      _ = k * N := hrel
  apply dense_hamiltonian (kneser n k) hn3
  intro a
  change N ≤ 2 * (kneser n k).degree a
  let bad : Finset (Vertex n k) := a.val.biUnion (fun x => through x)
  have hbad : bad.card ≤ k * T := calc
    _ ≤ ∑ x ∈ a.val, (through (k := k) x).card := card_biUnion_le
    _ = k * T := by simp [through_card hk, T, a.property]
  have hsub : univ \ bad ⊆ (kneser n k).neighborFinset a := by
    intro v hv
    have hb := (mem_sdiff.mp hv).2
    have hd : Disjoint a.val v.val := by
      apply Finset.disjoint_left.mpr
      intro x ha hx
      exact hb (mem_biUnion.mpr ⟨x, ha, mem_filter.mpr ⟨mem_univ _, hx⟩⟩)
    have hne : a ≠ v := by
      rintro rfl
      obtain ⟨x, hx⟩ := card_pos.mp (by rw [a.property]; omega : 0 < a.val.card)
      exact Finset.disjoint_left.mp hd hx hx
    apply ((kneser n k).mem_neighborFinset a v).mpr
    exact ⟨hne, Or.inl hd⟩
  have hdeg := card_le_card hsub
  rw [card_sdiff_of_subset (subset_univ bad), card_univ] at hdeg
  change N - bad.card ≤ (kneser n k).degree a at hdeg
  omega

private theorem from_cycle_list {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (L : List V) (hne : L ≠ []) (hchain : L.IsChain G.Adj)
    (hclose : L.getLast hne = L.head hne) (htail : L.tail.Nodup)
    (hlen : L.length = Fintype.card V + 1) (hthree : 3 ≤ Fintype.card V) :
    G.IsHamiltonian := by
  let p := Walk.ofSupport L hne hchain
  let c := p.copy rfl hclose
  have hsup : c.support = L := by simp [c,p,Walk.support_ofSupport]
  have hclen : c.length = Fintype.card V := by
    have h := congrArg List.length hsup
    rw [Walk.length_support, hlen] at h
    omega
  have hn : ¬c.Nil := by intro h; have := h.length_eq_zero; omega
  have hpath : c.tail.IsPath := Walk.IsPath.mk' (by rwa [Walk.support_tail_of_not_nil _ hn, hsup])
  exact fun _ => ⟨L.head hne, c, Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr
    ⟨Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨hpath, by omega⟩, hclen⟩⟩

private def pairVertex {n : ℕ} (a b : Fin n) (h : a ≠ b) : Vertex n 2 :=
  ⟨{a,b}, Finset.card_pair h⟩
private def cycle6 : List (Vertex 6 2) := [
    pairVertex (n := 6) 0 1 (by decide), pairVertex (n := 6) 2 3 (by decide),
    pairVertex (n := 6) 4 5 (by decide), pairVertex (n := 6) 0 2 (by decide),
    pairVertex (n := 6) 1 3 (by decide), pairVertex (n := 6) 0 4 (by decide),
    pairVertex (n := 6) 1 5 (by decide), pairVertex (n := 6) 2 4 (by decide),
    pairVertex (n := 6) 3 5 (by decide), pairVertex (n := 6) 1 2 (by decide),
    pairVertex (n := 6) 0 3 (by decide), pairVertex (n := 6) 1 4 (by decide),
    pairVertex (n := 6) 0 5 (by decide), pairVertex (n := 6) 3 4 (by decide),
    pairVertex (n := 6) 2 5 (by decide), pairVertex (n := 6) 0 1 (by decide)]

private theorem kneser6 : (kneser 6 2).IsHamiltonian :=
  from_cycle_list (kneser 6 2) cycle6 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

private def cycle7 : List (Vertex 7 2) := [
    pairVertex (n := 7) 0 1 (by decide), pairVertex (n := 7) 2 3 (by decide),
    pairVertex (n := 7) 4 5 (by decide), pairVertex (n := 7) 0 6 (by decide),
    pairVertex (n := 7) 1 2 (by decide), pairVertex (n := 7) 3 4 (by decide),
    pairVertex (n := 7) 5 6 (by decide), pairVertex (n := 7) 0 2 (by decide),
    pairVertex (n := 7) 1 3 (by decide), pairVertex (n := 7) 4 6 (by decide),
    pairVertex (n := 7) 0 5 (by decide), pairVertex (n := 7) 1 4 (by decide),
    pairVertex (n := 7) 2 5 (by decide), pairVertex (n := 7) 3 6 (by decide),
    pairVertex (n := 7) 0 4 (by decide), pairVertex (n := 7) 1 5 (by decide),
    pairVertex (n := 7) 2 6 (by decide), pairVertex (n := 7) 0 3 (by decide),
    pairVertex (n := 7) 1 6 (by decide), pairVertex (n := 7) 2 4 (by decide),
    pairVertex (n := 7) 3 5 (by decide), pairVertex (n := 7) 0 1 (by decide)]

private theorem kneser7 : (kneser 7 2).IsHamiltonian :=
  from_cycle_list (kneser 7 2) cycle7 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- The remaining even-n cases. -/
def H1 : Prop :=
  ∀ n k : ℕ, 3 ≤ k → 2 * k < n → n < 2 * k ^ 2 → Even n → (kneser n k).IsHamiltonian

/-- The remaining odd-n cases. -/
def H2 : Prop :=
  ∀ n k : ℕ, 3 ≤ k → 2 * k < n → n < 2 * k ^ 2 → Odd n → (kneser n k).IsHamiltonian

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a354568.main := by
  intro h1 h2 n k hk hn hexcept
  by_cases hdense : 2 * k ^ 2 ≤ n
  · exact kneser_dense hk hn hdense
  by_cases hsmall : k < 3
  · have htwo : k = 2 := by
      by_contra he
      have : k = 1 := by omega
      subst k
      norm_num at hdense hn
      omega
    subst k
    norm_num at hdense hn
    have hN : n = 6 ∨ n = 7 := by
      by_contra! h
      have e : n = 5 := by omega
      exact hexcept (by rw [e])
    rcases hN with rfl | rfl
    · exact kneser6
    · exact kneser7
  rcases Nat.even_or_odd n with he | ho
  · exact h1 n k (by omega) hn (by omega) he
  · exact h2 n k (by omega) hn (by omega) ho

end OMA.R_oeis_a354568_R1