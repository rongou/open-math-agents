import OMAReductions.R_oeis_a130012_R1

-- Step oeis-a130012.R1.H1: hypothesis H1 of reduction oeis-a130012.R1
-- Credit: @mjkang-estrella
-- H1 := ∀ n : ℕ, 5 ≤ n → n < 107 → OMA.S_oeis_a130012.a n ≤ OMA.S_oeis_a130012.a (n + 1)


namespace OEISA130012H1

-- Credit: @perturbedmuffin (least_distinct_cubes proof adapted from parent reduction)
private lemma least_distinct_cubes_aux {n : ℕ} (S : Finset ℕ) (hcard : S.card = n)
    (hzero : 0 ∉ S) : (∑ i ∈ Finset.range n, (i + 1) ^ 3) ≤ ∑ x ∈ S, x ^ 3 := by
  let e := S.orderEmbOfFin hcard
  have hindex (j : ℕ) (hj : j < n) : j + 1 ≤ e ⟨j, hj⟩ := by
    induction j with
    | zero =>
      have hm : e ⟨0, hj⟩ ∈ S := S.orderEmbOfFin_mem hcard _
      by_contra! h
      have hzero' : e ⟨0, hj⟩ = 0 := by omega
      exact hzero (hzero' ▸ hm)
    | succ j ih =>
      have hprev : j < n := by omega
      have hi : (⟨j, hprev⟩ : Fin n) < ⟨j + 1, hj⟩ := by simp
      have hlt := e.strictMono hi
      have hbound := ih hprev
      omega
  calc
    (∑ i ∈ Finset.range n, (i + 1) ^ 3) =
        ∑ i : Fin n, (i.val + 1) ^ 3 := (Fin.sum_univ_eq_sum_range (fun i => (i + 1) ^ 3) _).symm
    _ ≤ ∑ i : Fin n, (e i) ^ 3 := by
      exact Finset.sum_le_sum (fun i _ => Nat.pow_le_pow_left (hindex i.val i.isLt) 3)
    _ = ∑ x ∈ S, x ^ 3 := by
      have hmap : Finset.univ.map e.toEmbedding = S := S.map_orderEmbOfFin_univ hcard
      rw [← hmap, Finset.sum_map]
      rfl

private def tri (n : ℕ) : ℕ := n * (n + 1) / 2
private def pc (n : ℕ) : ℕ := (tri n) ^ 2

private lemma two_mul_tri (n : ℕ) : 2 * tri n = n * (n + 1) := by
  unfold tri
  exact Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)

private lemma tri_succ (n : ℕ) : tri (n + 1) = tri n + (n + 1) := by
  have h1 : 2 * tri n = n * (n + 1) := two_mul_tri n
  have h2 : 2 * tri (n + 1) = (n + 1) * (n + 1 + 1) := two_mul_tri (n + 1)
  have h3 : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
  omega

private lemma pc_succ (n : ℕ) : pc (n + 1) = pc n + (n + 1) ^ 3 := by
  unfold pc
  rw [tri_succ]
  have h1 : 2 * tri n = n * (n + 1) := two_mul_tri n
  have hexp : (tri n + (n + 1)) ^ 2
      = (tri n) ^ 2 + (2 * tri n) * (n + 1) + (n + 1) ^ 2 := by ring
  rw [hexp, h1]
  ring

private lemma pc_mono : Monotone pc := by
  intro a b hab
  unfold pc
  apply Nat.pow_le_pow_left _ 2
  unfold tri
  apply Nat.div_le_div_right
  exact Nat.mul_le_mul hab (Nat.add_le_add_right hab 1)

private lemma sumCubesRange (n : ℕ) :
    (∑ i ∈ Finset.range n, (i + 1) ^ 3) = pc n := by
  induction n with
  | zero => simp [pc, tri]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pc_succ]

private lemma sum_Icc_cubes (n : ℕ) :
    (∑ x ∈ Finset.Icc 1 n, x ^ 3) = pc n := by
  induction n with
  | zero => simp [pc, tri]
  | succ n ih =>
    have hset : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : (n + 1) ∉ Finset.Icc 1 n := by
      simp only [Finset.mem_Icc]
      omega
    rw [hset, Finset.sum_insert hnotmem, ih, pc_succ]
    ring

private lemma greatest_distinct_cubes_aux {hi r : ℕ} (S : Finset ℕ) (hr : r ≤ hi)
    (hS : S ⊆ Finset.Icc 1 hi) (hcard : S.card = r) :
    (∑ x ∈ S, x ^ 3) + pc (hi - r) ≤ pc hi := by
  have hTcard : (Finset.Icc 1 hi \ S).card = hi - r := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS, hcard, Nat.card_Icc]
    omega
  have hT0 : 0 ∉ Finset.Icc 1 hi \ S := by
    intro hmem
    have h1 := (Finset.mem_sdiff.mp hmem).1
    simp only [Finset.mem_Icc] at h1
    omega
  have hmin := least_distinct_cubes_aux (Finset.Icc 1 hi \ S) hTcard hT0
  rw [sumCubesRange] at hmin
  have hsum := Finset.sum_sdiff (s₁ := S) (s₂ := Finset.Icc 1 hi) hS (f := fun x => x ^ 3)
  rw [sum_Icc_cubes] at hsum
  omega

private def existsRep : ℕ → ℕ → ℕ → Bool
  | 0, r, t => if r = 0 then t == 0 else false
  | hi + 1, r, t =>
    if r = 0 then t == 0
    else if t < pc r then false
    else if pc (hi + 1) - pc (hi + 1 - r) < t then false
    else (if (hi + 1) ^ 3 ≤ t then existsRep hi (r - 1) (t - (hi + 1) ^ 3) else false)
      || existsRep hi r t

private lemma existsRep_false {hi r t : ℕ} (h : existsRep hi r t = false) :
    ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 hi → S.card = r → (∑ x ∈ S, x ^ 3) ≠ t := by
  induction hi generalizing r t with
  | zero =>
    intro S hS hcard hsum
    have hSemp : S = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      have h1 := hS hx
      simp only [Finset.mem_Icc] at h1
      omega
    rw [hSemp] at hcard hsum
    simp only [Finset.card_empty] at hcard
    subst hcard
    simp only [Finset.sum_empty] at hsum
    have ht : t ≠ 0 := by
      intro ht0
      subst ht0
      simp [existsRep] at h
    exact ht hsum.symm
  | succ hi ih =>
    intro S hS hcard hsum
    have h0 : 0 ∉ S := by
      intro hmem
      have h1 := hS hmem
      simp only [Finset.mem_Icc] at h1
      omega
    have hrle : r ≤ hi + 1 := by
      have hc := Finset.card_le_card hS
      rw [Nat.card_Icc, hcard] at hc
      omega
    by_cases hr0 : r = 0
    · subst hr0
      have hSemp : S = ∅ := Finset.card_eq_zero.mp hcard
      rw [hSemp] at hsum
      simp only [Finset.sum_empty] at hsum
      have ht : t ≠ 0 := by
        intro ht0
        subst ht0
        simp [existsRep] at h
      exact ht hsum.symm
    · by_cases hprune1 : t < pc r
      · have hmin := least_distinct_cubes_aux S hcard h0
        rw [sumCubesRange] at hmin
        omega
      · by_cases hprune2 : pc (hi + 1) - pc (hi + 1 - r) < t
        · have hmax := greatest_distinct_cubes_aux S hrle hS hcard
          have hmono : pc (hi + 1 - r) ≤ pc (hi + 1) := pc_mono (by omega)
          omega
        · have h' : ((if (hi + 1) ^ 3 ≤ t then existsRep hi (r - 1) (t - (hi + 1) ^ 3)
              else false) || existsRep hi r t) = false := by
            have hh := h
            simp only [existsRep, hr0, hprune1, hprune2, if_false] at hh
            exact hh
          obtain ⟨hinc, hexc⟩ := Bool.or_eq_false_iff.mp h'
          by_cases hmem : (hi + 1) ∈ S
          · have hle : (hi + 1) ^ 3 ≤ t := by
              have h1 := Finset.add_sum_erase S (fun x => x ^ 3) hmem
              rw [hsum] at h1
              omega
            rw [if_pos hle] at hinc
            exact ih hinc (S.erase (hi + 1))
              (by
                intro x hx
                rw [Finset.mem_erase] at hx
                have h1 := hS hx.2
                simp only [Finset.mem_Icc] at h1 ⊢
                omega)
              (by rw [Finset.card_erase_of_mem hmem, hcard])
              (by
                have h1 := Finset.add_sum_erase S (fun x => x ^ 3) hmem
                rw [hsum] at h1
                omega)
          · exact ih hexc S
              (by
                intro x hx
                have h1 := hS hx
                simp only [Finset.mem_Icc] at h1 ⊢
                have hxne : x ≠ hi + 1 := fun hxe => hmem (hxe ▸ hx)
                omega)
              hcard hsum

private lemma mem_lt_of_sum_cube {U : Finset ℕ} {m x : ℕ}
    (hcard : 2 ≤ U.card) (h0 : 0 ∉ U) (hsum : ∑ y ∈ U, y ^ 3 = m ^ 3) (hx : x ∈ U) :
    x < m := by
  by_contra hlt
  have hpos : 0 < (U.erase x).card := by
    rw [Finset.card_erase_of_mem hx]
    omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_erase] at hy
  have hy1 : 1 ≤ y := Nat.one_le_iff_ne_zero.mpr (fun hy0 => h0 (hy0 ▸ hy.2))
  have hpair : y ^ 3 + x ^ 3 ≤ ∑ z ∈ U, z ^ 3 := by
    have hsub : ({y, x} : Finset ℕ) ⊆ U := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hy.2
      · exact hx
    have hle : (∑ i ∈ ({y, x} : Finset ℕ), i ^ 3) ≤ ∑ i ∈ U, i ^ 3 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => Nat.zero_le _)
    rwa [Finset.sum_pair hy.1] at hle
  have hx3 : m ^ 3 ≤ x ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have hy3 : 1 ≤ y ^ 3 := by
    have := Nat.pow_le_pow_left hy1 3
    simpa using this
  omega

private lemma witness_of_exchange {n k : ℕ} {A B : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 n) (hB : ∀ b ∈ B, n < b) (hcard : A.card = B.card)
    (hsum : pc n + (∑ b ∈ B, b ^ 3) = (∑ a ∈ A, a ^ 3) + k ^ 3) :
    ∃ S : Finset ℕ, S.card = n ∧ 0 ∉ S ∧ (∑ x ∈ S, x ^ 3) = k ^ 3 := by
  have hdisj : Disjoint (Finset.Icc 1 n \ A) B := by
    rw [Finset.disjoint_left]
    intro x hx hxB
    have hx1 := (Finset.mem_sdiff.mp hx).1
    simp only [Finset.mem_Icc] at hx1
    have h2 := hB x hxB
    omega
  have hAcard : A.card ≤ n := by
    have hc := Finset.card_le_card hA
    rw [Nat.card_Icc] at hc
    omega
  refine ⟨(Finset.Icc 1 n \ A) ∪ B, ?_, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff,
      Finset.inter_eq_left.mpr hA, Nat.card_Icc]
    omega
  · intro hmem
    rw [Finset.mem_union] at hmem
    rcases hmem with h1 | h1
    · have h2 := (Finset.mem_sdiff.mp h1).1
      simp only [Finset.mem_Icc] at h2
      omega
    · have h2 := hB 0 h1
      omega
  · rw [Finset.sum_union hdisj]
    have hsdiff := Finset.sum_sdiff (s₁ := A) (s₂ := Finset.Icc 1 n) hA (f := fun x => x ^ 3)
    rw [sum_Icc_cubes] at hsdiff
    omega

-- The next two lemmas adapt the argument of the parent reduction's `main`.
-- Credit: @perturbedmuffin
private lemma step_of_window {n k K : ℕ} {S T : Finset ℕ}
    (hk : 0 < k) (hS : S.card = n) (hSzero : 0 ∉ S) (hSsum : (∑ x ∈ S, x ^ 3) = k ^ 3)
    (hwindow : (k - 1) ^ 3 < ∑ i ∈ Finset.range (n + 1), (i + 1) ^ 3)
    (hK : 0 < K) (hT : T.card = n + 1) (hTzero : 0 ∉ T) (hTsum : (∑ x ∈ T, x ^ 3) = K ^ 3) :
    OMA.S_oeis_a130012.a n ≤ OMA.S_oeis_a130012.a (n + 1) := by
  have hkmin : OMA.S_oeis_a130012.a n ≤ k := Nat.sInf_le ⟨hk, S, hS, hSzero, hSsum⟩
  have hnonempty :
      {m : ℕ | 0 < m ∧ ∃ U : Finset ℕ, U.card = n + 1 ∧ 0 ∉ U ∧
        (∑ x ∈ U, x ^ 3) = m ^ 3}.Nonempty :=
    ⟨K, hK, T, hT, hTzero, hTsum⟩
  have hnext := Nat.sInf_mem hnonempty
  change 0 < OMA.S_oeis_a130012.a (n + 1) ∧
    ∃ U : Finset ℕ, U.card = n + 1 ∧ 0 ∉ U ∧
      (∑ x ∈ U, x ^ 3) = (OMA.S_oeis_a130012.a (n + 1)) ^ 3 at hnext
  obtain ⟨_, U, hU, hUzero, hUsum⟩ := hnext
  have hlower := least_distinct_cubes_aux U hU hUzero
  rw [hUsum] at hlower
  refine hkmin.trans ?_
  by_contra hlt
  have hlt2 : OMA.S_oeis_a130012.a (n + 1) < k := not_le.mp hlt
  have hpow : (OMA.S_oeis_a130012.a (n + 1)) ^ 3 ≤ (k - 1) ^ 3 :=
    Nat.pow_le_pow_left (by omega) 3
  exact (not_lt_of_ge hpow) (hwindow.trans_le hlower)

private lemma step_of_exception {n k K : ℕ} {S T : Finset ℕ}
    (hk : 0 < k) (hS : S.card = n) (hSzero : 0 ∉ S) (hSsum : (∑ x ∈ S, x ^ 3) = k ^ 3)
    (hK : 0 < K) (hT : T.card = n + 1) (hTzero : 0 ∉ T) (hTsum : (∑ x ∈ T, x ^ 3) = K ^ 3)
    (hno : ∀ m, m < k → ∀ U : Finset ℕ, U.card = n + 1 → 0 ∉ U →
      (∑ x ∈ U, x ^ 3) ≠ m ^ 3) :
    OMA.S_oeis_a130012.a n ≤ OMA.S_oeis_a130012.a (n + 1) := by
  have hkmin : OMA.S_oeis_a130012.a n ≤ k := Nat.sInf_le ⟨hk, S, hS, hSzero, hSsum⟩
  have hnonempty :
      {m : ℕ | 0 < m ∧ ∃ U : Finset ℕ, U.card = n + 1 ∧ 0 ∉ U ∧
        (∑ x ∈ U, x ^ 3) = m ^ 3}.Nonempty :=
    ⟨K, hK, T, hT, hTzero, hTsum⟩
  have hnext := Nat.sInf_mem hnonempty
  change 0 < OMA.S_oeis_a130012.a (n + 1) ∧
    ∃ U : Finset ℕ, U.card = n + 1 ∧ 0 ∉ U ∧
      (∑ x ∈ U, x ^ 3) = (OMA.S_oeis_a130012.a (n + 1)) ^ 3 at hnext
  obtain ⟨_, U, hU, hUzero, hUsum⟩ := hnext
  have hge : k ≤ OMA.S_oeis_a130012.a (n + 1) := by
    by_contra hlt
    exact hno _ (not_le.mp hlt) U hU hUzero hUsum
  exact hkmin.trans hge

private lemma no_rep_of_checker {n L k : ℕ} (hn : 1 ≤ n)
    (hL : (L - 1) ^ 3 < pc (n + 1))
    (hcheck : ∀ m, L ≤ m → m < k → existsRep (m - 1) (n + 1) (m ^ 3) = false) :
    ∀ m, m < k → ∀ U : Finset ℕ, U.card = n + 1 → 0 ∉ U →
      (∑ x ∈ U, x ^ 3) ≠ m ^ 3 := by
  intro m hm U hcard h0 hsum
  have hge : L ≤ m := by
    by_contra hlt
    have hle : m ≤ L - 1 := by omega
    have hmin := least_distinct_cubes_aux U hcard h0
    rw [sumCubesRange, hsum] at hmin
    have hpow : m ^ 3 ≤ (L - 1) ^ 3 := Nat.pow_le_pow_left hle 3
    omega
  have hsub : U ⊆ Finset.Icc 1 (m - 1) := by
    intro x hx
    have hx1 : 1 ≤ x := Nat.one_le_iff_ne_zero.mpr (fun hx0 => h0 (hx0 ▸ hx))
    have hxlt : x < m := mem_lt_of_sum_cube (by rw [hcard]; omega) h0 hsum hx
    simp only [Finset.mem_Icc]
    omega
  exact existsRep_false (hcheck m hge hm) U hsub hcard hsum

set_option maxRecDepth 10000 in
private lemma step_5 : OMA.S_oeis_a130012.a 5 ≤ OMA.S_oeis_a130012.a 6 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 5) (k := 9)
    (A := {2}) (B := {8}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 6) (k := 13)
    (A := {2, 3, 4}) (B := {7, 8, 10}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 5) (L := 8) (k := 9) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m
  decide
set_option maxRecDepth 10000 in
private lemma step_6 : OMA.S_oeis_a130012.a 6 ≤ OMA.S_oeis_a130012.a 7 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 6) (k := 13)
    (A := {2, 3, 4}) (B := {7, 8, 10}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 7) (k := 14)
    (A := {4, 6}) (B := {8, 12}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 6) (L := 10) (k := 13) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m <;> decide
set_option maxRecDepth 10000 in
private lemma step_7 : OMA.S_oeis_a130012.a 7 ≤ OMA.S_oeis_a130012.a 8 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 7) (k := 14)
    (A := {4, 6}) (B := {8, 12}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 8) (k := 16)
    (A := {1, 5}) (B := {9, 13}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 7) (L := 11) (k := 14) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m <;> decide
set_option maxRecDepth 10000 in
private lemma step_8 : OMA.S_oeis_a130012.a 8 ≤ OMA.S_oeis_a130012.a 9 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 8) (k := 16)
    (A := {1, 5}) (B := {9, 13}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 9) (k := 18)
    (A := {3, 8, 9}) (B := {10, 11, 14}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 8) (L := 13) (k := 16) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m <;> decide
set_option maxRecDepth 10000 in
private lemma step_9 : OMA.S_oeis_a130012.a 9 ≤ OMA.S_oeis_a130012.a 10 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 9) (k := 18)
    (A := {3, 8, 9}) (B := {10, 11, 14}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 10) (k := 19)
    (A := {3, 4}) (B := {12, 13}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 9) (L := 15) (k := 18) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m <;> decide
set_option maxRecDepth 10000 in
private lemma step_10 : OMA.S_oeis_a130012.a 10 ≤ OMA.S_oeis_a130012.a 11 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 10) (k := 19)
    (A := {3, 4}) (B := {12, 13}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 11) (k := 21)
    (A := {2}) (B := {17}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 10) (L := 17) (k := 19) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m <;> decide
set_option maxRecDepth 10000 in
private lemma step_11 : OMA.S_oeis_a130012.a 11 ≤ OMA.S_oeis_a130012.a 12 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 11) (k := 21)
    (A := {2}) (B := {17}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 12) (k := 22)
    (A := {2, 10}) (B := {13, 15}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 11) (L := 19) (k := 21) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m <;> decide
set_option maxRecDepth 10000 in
private lemma step_12 : OMA.S_oeis_a130012.a 12 ≤ OMA.S_oeis_a130012.a 13 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 12) (k := 22)
    (A := {2, 10}) (B := {13, 15}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 13) (k := 24)
    (A := {4, 8}) (B := {14, 15}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 12) (L := 21) (k := 22) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m
  decide
set_option maxRecDepth 10000 in
private lemma step_13 : OMA.S_oeis_a130012.a 13 ≤ OMA.S_oeis_a130012.a 14 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 13) (k := 24)
    (A := {4, 8}) (B := {14, 15}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 14) (k := 27)
    (A := {2, 7}) (B := {16, 17}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 13) (L := 23) (k := 24) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m
  decide
set_option maxRecDepth 10000 in
private lemma step_14 : OMA.S_oeis_a130012.a 14 ≤ OMA.S_oeis_a130012.a 15 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 14) (k := 27)
    (A := {2, 7}) (B := {16, 17}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 15) (k := 28)
    (A := {13, 14, 15}) (B := {16, 17, 19}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 14) (L := 25) (k := 27) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m <;> decide
set_option maxRecDepth 10000 in
private lemma step_15 : OMA.S_oeis_a130012.a 15 ≤ OMA.S_oeis_a130012.a 16 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 15) (k := 28)
    (A := {13, 14, 15}) (B := {16, 17, 19}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 16) (k := 31)
    (A := {9, 16}) (B := {19, 21}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 15) (L := 27) (k := 28) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m
  decide
set_option maxRecDepth 10000 in
private lemma step_16 : OMA.S_oeis_a130012.a 16 ≤ OMA.S_oeis_a130012.a 17 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 16) (k := 31)
    (A := {9, 16}) (B := {19, 21}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 17) (k := 33)
    (A := {10, 11}) (B := {19, 20}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 16) (L := 29) (k := 31) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m <;> decide
set_option maxRecDepth 10000 in
private lemma step_17 : OMA.S_oeis_a130012.a 17 ≤ OMA.S_oeis_a130012.a 18 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 17) (k := 33)
    (A := {10, 11}) (B := {19, 20}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 18) (k := 36)
    (A := {2, 14}) (B := {20, 23}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 17) (L := 31) (k := 33) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m <;> decide
set_option maxRecDepth 10000 in
private lemma step_18 : OMA.S_oeis_a130012.a 18 ≤ OMA.S_oeis_a130012.a 19 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 18) (k := 36)
    (A := {2, 14}) (B := {20, 23}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 19) (k := 38)
    (A := {4, 11}) (B := {20, 23}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 18) (L := 34) (k := 36) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m <;> decide
set_option maxRecDepth 10000 in
private lemma step_19 : OMA.S_oeis_a130012.a 19 ≤ OMA.S_oeis_a130012.a 20 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 19) (k := 38)
    (A := {4, 11}) (B := {20, 23}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 20) (k := 40)
    (A := {1, 2}) (B := {21, 22}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 19) (L := 36) (k := 38) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m <;> decide
set_option maxRecDepth 10000 in
private lemma step_20 : OMA.S_oeis_a130012.a 20 ≤ OMA.S_oeis_a130012.a 21 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 20) (k := 40)
    (A := {1, 2}) (B := {21, 22}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 21) (k := 42)
    (A := {7, 21}) (B := {22, 27}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 20) (L := 38) (k := 40) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m <;> decide
set_option maxRecDepth 10000 in
private lemma step_21 : OMA.S_oeis_a130012.a 21 ≤ OMA.S_oeis_a130012.a 22 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 21) (k := 42)
    (A := {7, 21}) (B := {22, 27}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 22) (k := 44)
    (A := {3, 22}) (B := {23, 27}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 21) (L := 41) (k := 42) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m
  decide
set_option maxRecDepth 10000 in
private lemma step_22 : OMA.S_oeis_a130012.a 22 ≤ OMA.S_oeis_a130012.a 23 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 22) (k := 44)
    (A := {3, 22}) (B := {23, 27}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 23) (k := 45)
    (A := {21, 22, 23}) (B := {24, 25, 26}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 22) (L := 43) (k := 44) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m
  decide
set_option maxRecDepth 10000 in
private lemma step_23 : OMA.S_oeis_a130012.a 23 ≤ OMA.S_oeis_a130012.a 24 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 23) (k := 45)
    (A := {21, 22, 23}) (B := {24, 25, 26}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 24) (k := 49)
    (A := {16, 18}) (B := {25, 28}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_24 : OMA.S_oeis_a130012.a 24 ≤ OMA.S_oeis_a130012.a 25 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 24) (k := 49)
    (A := {16, 18}) (B := {25, 28}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 25) (k := 52)
    (A := {22, 25}) (B := {28, 34}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 24) (L := 48) (k := 49) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m
  decide
set_option maxRecDepth 10000 in
private lemma step_25 : OMA.S_oeis_a130012.a 25 ≤ OMA.S_oeis_a130012.a 26 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 25) (k := 52)
    (A := {22, 25}) (B := {28, 34}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 26) (k := 56)
    (A := {13, 15, 22}) (B := {27, 28, 30}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 25) (L := 50) (k := 52) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m <;> decide
set_option maxRecDepth 10000 in
private lemma step_26 : OMA.S_oeis_a130012.a 26 ≤ OMA.S_oeis_a130012.a 27 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 26) (k := 56)
    (A := {13, 15, 22}) (B := {27, 28, 30}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 27) (k := 58)
    (A := {17, 27}) (B := {28, 38}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 26) (L := 53) (k := 56) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m <;> decide
set_option maxRecDepth 10000 in
private lemma step_27 : OMA.S_oeis_a130012.a 27 ≤ OMA.S_oeis_a130012.a 28 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 27) (k := 58)
    (A := {17, 27}) (B := {28, 38}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 28) (k := 59)
    (A := {4, 28}) (B := {31, 32}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 27) (L := 55) (k := 58) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m <;> decide
set_option maxRecDepth 10000 in
private lemma step_28 : OMA.S_oeis_a130012.a 28 ≤ OMA.S_oeis_a130012.a 29 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 28) (k := 59)
    (A := {4, 28}) (B := {31, 32}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 29) (k := 62)
    (A := {10, 25}) (B := {31, 33}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 28) (L := 58) (k := 59) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m
  decide
set_option maxRecDepth 10000 in
private lemma step_29 : OMA.S_oeis_a130012.a 29 ≤ OMA.S_oeis_a130012.a 30 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 29) (k := 62)
    (A := {10, 25}) (B := {31, 33}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 30) (k := 63)
    (A := {25, 30}) (B := {31, 36}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 29) (L := 61) (k := 62) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m
  decide
set_option maxRecDepth 10000 in
private lemma step_30 : OMA.S_oeis_a130012.a 30 ≤ OMA.S_oeis_a130012.a 31 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 30) (k := 63)
    (A := {25, 30}) (B := {31, 36}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 31) (k := 67)
    (A := {5}) (B := {38}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_31 : OMA.S_oeis_a130012.a 31 ≤ OMA.S_oeis_a130012.a 32 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 31) (k := 67)
    (A := {5}) (B := {38}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 32) (k := 69)
    (A := {18, 31, 32}) (B := {33, 34, 35}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 31) (L := 66) (k := 67) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m
  decide
set_option maxRecDepth 10000 in
private lemma step_32 : OMA.S_oeis_a130012.a 32 ≤ OMA.S_oeis_a130012.a 33 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 32) (k := 69)
    (A := {18, 31, 32}) (B := {33, 34, 35}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 33) (k := 71)
    (A := {28, 29}) (B := {35, 36}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_33 : OMA.S_oeis_a130012.a 33 ≤ OMA.S_oeis_a130012.a 34 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 33) (k := 71)
    (A := {28, 29}) (B := {35, 36}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 34) (k := 75)
    (A := {28, 29}) (B := {38, 39}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_34 : OMA.S_oeis_a130012.a 34 ≤ OMA.S_oeis_a130012.a 35 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 34) (k := 75)
    (A := {28, 29}) (B := {38, 39}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 35) (k := 79)
    (A := {6, 29}) (B := {36, 42}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 34) (L := 74) (k := 75) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m
  decide
set_option maxRecDepth 10000 in
private lemma step_35 : OMA.S_oeis_a130012.a 35 ≤ OMA.S_oeis_a130012.a 36 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 35) (k := 79)
    (A := {6, 29}) (B := {36, 42}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 36) (k := 79)
    (A := {32, 33, 36}) (B := {37, 38, 39}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 35) (L := 77) (k := 79) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m <;> decide
set_option maxRecDepth 10000 in
private lemma step_36 : OMA.S_oeis_a130012.a 36 ≤ OMA.S_oeis_a130012.a 37 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 36) (k := 79)
    (A := {32, 33, 36}) (B := {37, 38, 39}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 37) (k := 83)
    (A := {9, 37}) (B := {38, 42}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_37 : OMA.S_oeis_a130012.a 37 ≤ OMA.S_oeis_a130012.a 38 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 37) (k := 83)
    (A := {9, 37}) (B := {38, 42}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 38) (k := 87)
    (A := {15, 35, 36}) (B := {39, 41, 42}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 37) (L := 82) (k := 83) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m
  decide
set_option maxRecDepth 10000 in
private lemma step_38 : OMA.S_oeis_a130012.a 38 ≤ OMA.S_oeis_a130012.a 39 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 38) (k := 87)
    (A := {15, 35, 36}) (B := {39, 41, 42}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 39) (k := 89)
    (A := {28, 37, 38}) (B := {40, 41, 45}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 38) (L := 85) (k := 87) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m <;> decide
set_option maxRecDepth 10000 in
private lemma step_39 : OMA.S_oeis_a130012.a 39 ≤ OMA.S_oeis_a130012.a 40 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 39) (k := 89)
    (A := {28, 37, 38}) (B := {40, 41, 45}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 40) (k := 92)
    (A := {32, 38, 40}) (B := {41, 44, 47}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 39) (L := 88) (k := 89) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m
  decide
set_option maxRecDepth 10000 in
private lemma step_40 : OMA.S_oeis_a130012.a 40 ≤ OMA.S_oeis_a130012.a 41 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 40) (k := 92)
    (A := {32, 38, 40}) (B := {41, 44, 47}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 41) (k := 95)
    (A := {7, 35}) (B := {42, 44}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 40) (L := 91) (k := 92) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m
  decide
set_option maxRecDepth 10000 in
private lemma step_41 : OMA.S_oeis_a130012.a 41 ≤ OMA.S_oeis_a130012.a 42 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 41) (k := 95)
    (A := {7, 35}) (B := {42, 44}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 42) (k := 99)
    (A := {1, 28}) (B := {43, 46}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 41) (L := 94) (k := 95) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m
  decide
set_option maxRecDepth 10000 in
private lemma step_42 : OMA.S_oeis_a130012.a 42 ≤ OMA.S_oeis_a130012.a 43 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 42) (k := 99)
    (A := {1, 28}) (B := {43, 46}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 43) (k := 102)
    (A := {23, 37, 40}) (B := {44, 46, 48}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 42) (L := 97) (k := 99) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m <;> decide
set_option maxRecDepth 10000 in
private lemma step_43 : OMA.S_oeis_a130012.a 43 ≤ OMA.S_oeis_a130012.a 44 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 43) (k := 102)
    (A := {23, 37, 40}) (B := {44, 46, 48}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 44) (k := 105)
    (A := {18, 32}) (B := {45, 50}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 43) (L := 100) (k := 102) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m <;> decide
set_option maxRecDepth 10000 in
private lemma step_44 : OMA.S_oeis_a130012.a 44 ≤ OMA.S_oeis_a130012.a 45 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 44) (k := 105)
    (A := {18, 32}) (B := {45, 50}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 45) (k := 107)
    (A := {34, 44, 45}) (B := {47, 50, 52}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 44) (L := 103) (k := 105) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m <;> decide
set_option maxRecDepth 10000 in
private lemma step_45 : OMA.S_oeis_a130012.a 45 ≤ OMA.S_oeis_a130012.a 46 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 45) (k := 107)
    (A := {34, 44, 45}) (B := {47, 50, 52}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 46) (k := 109)
    (A := {22, 45}) (B := {48, 49}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 45) (L := 106) (k := 107) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m
  decide
set_option maxRecDepth 10000 in
private lemma step_46 : OMA.S_oeis_a130012.a 46 ≤ OMA.S_oeis_a130012.a 47 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 46) (k := 109)
    (A := {22, 45}) (B := {48, 49}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 47) (k := 114)
    (A := {33, 47}) (B := {48, 62}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_47 : OMA.S_oeis_a130012.a 47 ≤ OMA.S_oeis_a130012.a 48 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 47) (k := 114)
    (A := {33, 47}) (B := {48, 62}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 48) (k := 116)
    (A := {9, 40}) (B := {49, 50}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 47) (L := 112) (k := 114) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m <;> decide
set_option maxRecDepth 10000 in
private lemma step_48 : OMA.S_oeis_a130012.a 48 ≤ OMA.S_oeis_a130012.a 49 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 48) (k := 116)
    (A := {9, 40}) (B := {49, 50}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 49) (k := 117)
    (A := {45, 47, 48}) (B := {50, 51, 53}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 48) (L := 115) (k := 116) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m
  decide
set_option maxRecDepth 10000 in
private lemma step_49 : OMA.S_oeis_a130012.a 49 ≤ OMA.S_oeis_a130012.a 50 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 49) (k := 117)
    (A := {45, 47, 48}) (B := {50, 51, 53}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 50) (k := 120)
    (A := {40}) (B := {55}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_50 : OMA.S_oeis_a130012.a 50 ≤ OMA.S_oeis_a130012.a 51 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 50) (k := 120)
    (A := {40}) (B := {55}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 51) (k := 126)
    (A := {9, 36}) (B := {52, 53}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_51 : OMA.S_oeis_a130012.a 51 ≤ OMA.S_oeis_a130012.a 52 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 51) (k := 126)
    (A := {9, 36}) (B := {52, 53}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 52) (k := 129)
    (A := {34, 46}) (B := {54, 61}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 51) (L := 124) (k := 126) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m <;> decide
set_option maxRecDepth 10000 in
private lemma step_52 : OMA.S_oeis_a130012.a 52 ≤ OMA.S_oeis_a130012.a 53 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 52) (k := 129)
    (A := {34, 46}) (B := {54, 61}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 53) (k := 131)
    (A := {42, 46}) (B := {55, 59}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 52) (L := 127) (k := 129) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m <;> decide
set_option maxRecDepth 10000 in
private lemma step_53 : OMA.S_oeis_a130012.a 53 ≤ OMA.S_oeis_a130012.a 54 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 53) (k := 131)
    (A := {42, 46}) (B := {55, 59}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 54) (k := 135)
    (A := {34, 49, 50}) (B := {55, 56, 58}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_54 : OMA.S_oeis_a130012.a 54 ≤ OMA.S_oeis_a130012.a 55 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 54) (k := 135)
    (A := {34, 49, 50}) (B := {55, 56, 58}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 55) (k := 138)
    (A := {2, 54}) (B := {56, 62}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 54) (L := 134) (k := 135) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m
  decide
set_option maxRecDepth 10000 in
private lemma step_55 : OMA.S_oeis_a130012.a 55 ≤ OMA.S_oeis_a130012.a 56 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 55) (k := 138)
    (A := {2, 54}) (B := {56, 62}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 56) (k := 140)
    (A := {51, 55, 56}) (B := {59, 60, 63}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 55) (L := 137) (k := 138) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m
  decide
set_option maxRecDepth 10000 in
private lemma step_56 : OMA.S_oeis_a130012.a 56 ≤ OMA.S_oeis_a130012.a 57 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 56) (k := 140)
    (A := {51, 55, 56}) (B := {59, 60, 63}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 57) (k := 145)
    (A := {6, 53}) (B := {61, 62}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_57 : OMA.S_oeis_a130012.a 57 ≤ OMA.S_oeis_a130012.a 58 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 57) (k := 145)
    (A := {6, 53}) (B := {61, 62}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 58) (k := 147)
    (A := {43}) (B := {69}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 57) (L := 144) (k := 145) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m
  decide
set_option maxRecDepth 10000 in
private lemma step_58 : OMA.S_oeis_a130012.a 58 ≤ OMA.S_oeis_a130012.a 59 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 58) (k := 147)
    (A := {43}) (B := {69}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 59) (k := 150)
    (A := {49, 56, 58}) (B := {60, 61, 66}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_59 : OMA.S_oeis_a130012.a 59 ≤ OMA.S_oeis_a130012.a 60 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 59) (k := 150)
    (A := {49, 56, 58}) (B := {60, 61, 66}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 60) (k := 153)
    (A := {51, 60}) (B := {62, 70}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_60 : OMA.S_oeis_a130012.a 60 ≤ OMA.S_oeis_a130012.a 61 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 60) (k := 153)
    (A := {51, 60}) (B := {62, 70}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 61) (k := 158)
    (A := {47, 49, 61}) (B := {62, 63, 69}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_61 : OMA.S_oeis_a130012.a 61 ≤ OMA.S_oeis_a130012.a 62 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 61) (k := 158)
    (A := {47, 49, 61}) (B := {62, 63, 69}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 62) (k := 161)
    (A := {31, 56}) (B := {63, 68}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 61) (L := 157) (k := 158) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m
  decide
set_option maxRecDepth 10000 in
private lemma step_62 : OMA.S_oeis_a130012.a 62 ≤ OMA.S_oeis_a130012.a 63 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 62) (k := 161)
    (A := {31, 56}) (B := {63, 68}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 63) (k := 165)
    (A := {55, 62, 63}) (B := {66, 72, 75}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 62) (L := 160) (k := 161) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m
  decide
set_option maxRecDepth 10000 in
private lemma step_63 : OMA.S_oeis_a130012.a 63 ≤ OMA.S_oeis_a130012.a 64 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 63) (k := 165)
    (A := {55, 62, 63}) (B := {66, 72, 75}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 64) (k := 168)
    (A := {46, 59, 61}) (B := {66, 68, 70}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 63) (L := 163) (k := 165) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m <;> decide
set_option maxRecDepth 10000 in
private lemma step_64 : OMA.S_oeis_a130012.a 64 ≤ OMA.S_oeis_a130012.a 65 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 64) (k := 168)
    (A := {46, 59, 61}) (B := {66, 68, 70}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 65) (k := 170)
    (A := {61, 63, 64}) (B := {67, 69, 75}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 64) (L := 167) (k := 168) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m
  decide
set_option maxRecDepth 10000 in
private lemma step_65 : OMA.S_oeis_a130012.a 65 ≤ OMA.S_oeis_a130012.a 66 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 65) (k := 170)
    (A := {61, 63, 64}) (B := {67, 69, 75}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 66) (k := 172)
    (A := {65}) (B := {78}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_66 : OMA.S_oeis_a130012.a 66 ≤ OMA.S_oeis_a130012.a 67 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 66) (k := 172)
    (A := {65}) (B := {78}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 67) (k := 178)
    (A := {63, 65, 66, 67}) (B := {68, 69, 73, 81}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_67 : OMA.S_oeis_a130012.a 67 ≤ OMA.S_oeis_a130012.a 68 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 67) (k := 178)
    (A := {63, 65, 66, 67}) (B := {68, 69, 73, 81}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 68) (k := 180)
    (A := {58, 66}) (B := {73, 75}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 67) (L := 177) (k := 178) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m
  decide
set_option maxRecDepth 10000 in
private lemma step_68 : OMA.S_oeis_a130012.a 68 ≤ OMA.S_oeis_a130012.a 69 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 68) (k := 180)
    (A := {58, 66}) (B := {73, 75}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 69) (k := 184)
    (A := {52, 66, 69}) (B := {70, 73, 75}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_69 : OMA.S_oeis_a130012.a 69 ≤ OMA.S_oeis_a130012.a 70 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 69) (k := 184)
    (A := {52, 66, 69}) (B := {70, 73, 75}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 70) (k := 188)
    (A := {64, 67, 68, 69}) (B := {71, 75, 76, 77}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_70 : OMA.S_oeis_a130012.a 70 ≤ OMA.S_oeis_a130012.a 71 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 70) (k := 188)
    (A := {64, 67, 68, 69}) (B := {71, 75, 76, 77}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 71) (k := 191)
    (A := {61, 66, 71}) (B := {72, 75, 80}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 70) (L := 187) (k := 188) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m
  decide
set_option maxRecDepth 10000 in
private lemma step_71 : OMA.S_oeis_a130012.a 71 ≤ OMA.S_oeis_a130012.a 72 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 71) (k := 191)
    (A := {61, 66, 71}) (B := {72, 75, 80}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 72) (k := 194)
    (A := {61, 70, 71}) (B := {73, 75, 80}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_72 : OMA.S_oeis_a130012.a 72 ≤ OMA.S_oeis_a130012.a 73 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 72) (k := 194)
    (A := {61, 70, 71}) (B := {73, 75, 80}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 73) (k := 198)
    (A := {13, 71}) (B := {74, 75}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_73 : OMA.S_oeis_a130012.a 73 ≤ OMA.S_oeis_a130012.a 74 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 73) (k := 198)
    (A := {13, 71}) (B := {74, 75}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 74) (k := 201)
    (A := {44, 72}) (B := {75, 77}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_74 : OMA.S_oeis_a130012.a 74 ≤ OMA.S_oeis_a130012.a 75 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 74) (k := 201)
    (A := {44, 72}) (B := {75, 77}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 75) (k := 204)
    (A := {60, 75}) (B := {79, 80}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_75 : OMA.S_oeis_a130012.a 75 ≤ OMA.S_oeis_a130012.a 76 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 75) (k := 204)
    (A := {60, 75}) (B := {79, 80}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 76) (k := 208)
    (A := {71, 73, 74}) (B := {77, 78, 87}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_76 : OMA.S_oeis_a130012.a 76 ≤ OMA.S_oeis_a130012.a 77 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 76) (k := 208)
    (A := {71, 73, 74}) (B := {77, 78, 87}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 77) (k := 213)
    (A := {22, 74, 77}) (B := {78, 80, 81}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_77 : OMA.S_oeis_a130012.a 77 ≤ OMA.S_oeis_a130012.a 78 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 77) (k := 213)
    (A := {22, 74, 77}) (B := {78, 80, 81}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 78) (k := 215)
    (A := {64, 77}) (B := {83, 84}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 77) (L := 212) (k := 213) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m
  decide
set_option maxRecDepth 10000 in
private lemma step_78 : OMA.S_oeis_a130012.a 78 ≤ OMA.S_oeis_a130012.a 79 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 78) (k := 215)
    (A := {64, 77}) (B := {83, 84}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 79) (k := 219)
    (A := {68, 74, 76}) (B := {80, 83, 84}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_79 : OMA.S_oeis_a130012.a 79 ≤ OMA.S_oeis_a130012.a 80 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 79) (k := 219)
    (A := {68, 74, 76}) (B := {80, 83, 84}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 80) (k := 224)
    (A := {49, 72, 75}) (B := {81, 82, 83}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_80 : OMA.S_oeis_a130012.a 80 ≤ OMA.S_oeis_a130012.a 81 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 80) (k := 224)
    (A := {49, 72, 75}) (B := {81, 82, 83}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 81) (k := 227)
    (A := {63, 73, 78}) (B := {82, 83, 87}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 80) (L := 223) (k := 224) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m
  decide
set_option maxRecDepth 10000 in
private lemma step_81 : OMA.S_oeis_a130012.a 81 ≤ OMA.S_oeis_a130012.a 82 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 81) (k := 227)
    (A := {63, 73, 78}) (B := {82, 83, 87}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 82) (k := 231)
    (A := {67, 78, 82}) (B := {85, 89, 91}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_82 : OMA.S_oeis_a130012.a 82 ≤ OMA.S_oeis_a130012.a 83 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 82) (k := 231)
    (A := {67, 78, 82}) (B := {85, 89, 91}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 83) (k := 232)
    (A := {78, 82, 83}) (B := {84, 87, 88}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 82) (L := 230) (k := 231) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m
  decide
set_option maxRecDepth 10000 in
private lemma step_83 : OMA.S_oeis_a130012.a 83 ≤ OMA.S_oeis_a130012.a 84 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 83) (k := 232)
    (A := {78, 82, 83}) (B := {84, 87, 88}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 84) (k := 237)
    (A := {77, 78, 83}) (B := {86, 89, 90}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_84 : OMA.S_oeis_a130012.a 84 ≤ OMA.S_oeis_a130012.a 85 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 84) (k := 237)
    (A := {77, 78, 83}) (B := {86, 89, 90}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 85) (k := 242)
    (A := {75, 78, 85}) (B := {86, 94, 95}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_85 : OMA.S_oeis_a130012.a 85 ≤ OMA.S_oeis_a130012.a 86 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 85) (k := 242)
    (A := {75, 78, 85}) (B := {86, 94, 95}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 86) (k := 245)
    (A := {76, 80, 85}) (B := {87, 89, 97}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 85) (L := 241) (k := 242) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m
  decide
set_option maxRecDepth 10000 in
private lemma step_86 : OMA.S_oeis_a130012.a 86 ≤ OMA.S_oeis_a130012.a 87 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 86) (k := 245)
    (A := {76, 80, 85}) (B := {87, 89, 97}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 87) (k := 249)
    (A := {82, 83, 85}) (B := {92, 94, 97}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_87 : OMA.S_oeis_a130012.a 87 ≤ OMA.S_oeis_a130012.a 88 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 87) (k := 249)
    (A := {82, 83, 85}) (B := {92, 94, 97}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 88) (k := 252)
    (A := {83, 85}) (B := {90, 104}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_88 : OMA.S_oeis_a130012.a 88 ≤ OMA.S_oeis_a130012.a 89 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 88) (k := 252)
    (A := {83, 85}) (B := {90, 104}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 89) (k := 257)
    (A := {76, 86}) (B := {96, 104}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_89 : OMA.S_oeis_a130012.a 89 ≤ OMA.S_oeis_a130012.a 90 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 89) (k := 257)
    (A := {76, 86}) (B := {96, 104}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 90) (k := 260)
    (A := {74, 86, 90}) (B := {92, 95, 98}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 89) (L := 256) (k := 257) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m
  decide
set_option maxRecDepth 10000 in
private lemma step_90 : OMA.S_oeis_a130012.a 90 ≤ OMA.S_oeis_a130012.a 91 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 90) (k := 260)
    (A := {74, 86, 90}) (B := {92, 95, 98}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 91) (k := 265)
    (A := {44, 90, 91}) (B := {95, 96, 97}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_91 : OMA.S_oeis_a130012.a 91 ≤ OMA.S_oeis_a130012.a 92 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 91) (k := 265)
    (A := {44, 90, 91}) (B := {95, 96, 97}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 92) (k := 268)
    (A := {77, 82, 90}) (B := {94, 97, 98}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 91) (L := 264) (k := 265) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m
  decide
set_option maxRecDepth 10000 in
private lemma step_92 : OMA.S_oeis_a130012.a 92 ≤ OMA.S_oeis_a130012.a 93 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 92) (k := 268)
    (A := {77, 82, 90}) (B := {94, 97, 98}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 93) (k := 273)
    (A := {82, 88}) (B := {94, 118}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_93 : OMA.S_oeis_a130012.a 93 ≤ OMA.S_oeis_a130012.a 94 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 93) (k := 273)
    (A := {82, 88}) (B := {94, 118}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 94) (k := 275)
    (A := {83, 87, 88}) (B := {95, 96, 101}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 93) (L := 272) (k := 273) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m
  decide
set_option maxRecDepth 10000 in
private lemma step_94 : OMA.S_oeis_a130012.a 94 ≤ OMA.S_oeis_a130012.a 95 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 94) (k := 275)
    (A := {83, 87, 88}) (B := {95, 96, 101}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 95) (k := 278)
    (A := {86, 91, 93}) (B := {96, 99, 101}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_95 : OMA.S_oeis_a130012.a 95 ≤ OMA.S_oeis_a130012.a 96 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 95) (k := 278)
    (A := {86, 91, 93}) (B := {96, 99, 101}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 96) (k := 283)
    (A := {82, 89, 96}) (B := {99, 100, 105}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_96 : OMA.S_oeis_a130012.a 96 ≤ OMA.S_oeis_a130012.a 97 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 96) (k := 283)
    (A := {82, 89, 96}) (B := {99, 100, 105}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 97) (k := 288)
    (A := {66, 91}) (B := {99, 111}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_97 : OMA.S_oeis_a130012.a 97 ≤ OMA.S_oeis_a130012.a 98 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 97) (k := 288)
    (A := {66, 91}) (B := {99, 111}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 98) (k := 291)
    (A := {65, 94, 98}) (B := {99, 102, 104}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 97) (L := 287) (k := 288) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m
  decide
set_option maxRecDepth 10000 in
private lemma step_98 : OMA.S_oeis_a130012.a 98 ≤ OMA.S_oeis_a130012.a 99 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 98) (k := 291)
    (A := {65, 94, 98}) (B := {99, 102, 104}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 99) (k := 295)
    (A := {78, 95, 96}) (B := {101, 102, 109}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_99 : OMA.S_oeis_a130012.a 99 ≤ OMA.S_oeis_a130012.a 100 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 99) (k := 295)
    (A := {78, 95, 96}) (B := {101, 102, 109}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 100) (k := 299)
    (A := {77, 81, 100}) (B := {101, 102, 104}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_100 : OMA.S_oeis_a130012.a 100 ≤ OMA.S_oeis_a130012.a 101 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 100) (k := 299)
    (A := {77, 81, 100}) (B := {101, 102, 104}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 101) (k := 303)
    (A := {82, 98}) (B := {103, 119}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_101 : OMA.S_oeis_a130012.a 101 ≤ OMA.S_oeis_a130012.a 102 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 101) (k := 303)
    (A := {82, 98}) (B := {103, 119}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 102) (k := 306)
    (A := {95, 97, 100}) (B := {103, 110, 112}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_102 : OMA.S_oeis_a130012.a 102 ≤ OMA.S_oeis_a130012.a 103 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 102) (k := 306)
    (A := {95, 97, 100}) (B := {103, 110, 112}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 103) (k := 310)
    (A := {89, 97, 101}) (B := {104, 108, 111}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_103 : OMA.S_oeis_a130012.a 103 ≤ OMA.S_oeis_a130012.a 104 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 103) (k := 310)
    (A := {89, 97, 101}) (B := {104, 108, 111}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 104) (k := 314)
    (A := {91, 93, 99}) (B := {106, 107, 108}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_104 : OMA.S_oeis_a130012.a 104 ≤ OMA.S_oeis_a130012.a 105 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 104) (k := 314)
    (A := {91, 93, 99}) (B := {106, 107, 108}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 105) (k := 319)
    (A := {56, 103, 104}) (B := {108, 109, 110}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_105 : OMA.S_oeis_a130012.a 105 ≤ OMA.S_oeis_a130012.a 106 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 105) (k := 319)
    (A := {56, 103, 104}) (B := {108, 109, 110}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 106) (k := 323)
    (A := {86, 90, 97}) (B := {107, 108, 110}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_106 : OMA.S_oeis_a130012.a 106 ≤ OMA.S_oeis_a130012.a 107 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 106) (k := 323)
    (A := {86, 90, 97}) (B := {107, 108, 110}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 107) (k := 326)
    (A := {94, 98, 106}) (B := {108, 113, 115}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 106) (L := 322) (k := 323) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m
  decide

end OEISA130012H1

set_option maxRecDepth 10000 in
theorem OMA.solution : OMA.R_oeis_a130012_R1.H1 := by
  intro n hn5 hn107
  interval_cases n
  · exact OEISA130012H1.step_5
  · exact OEISA130012H1.step_6
  · exact OEISA130012H1.step_7
  · exact OEISA130012H1.step_8
  · exact OEISA130012H1.step_9
  · exact OEISA130012H1.step_10
  · exact OEISA130012H1.step_11
  · exact OEISA130012H1.step_12
  · exact OEISA130012H1.step_13
  · exact OEISA130012H1.step_14
  · exact OEISA130012H1.step_15
  · exact OEISA130012H1.step_16
  · exact OEISA130012H1.step_17
  · exact OEISA130012H1.step_18
  · exact OEISA130012H1.step_19
  · exact OEISA130012H1.step_20
  · exact OEISA130012H1.step_21
  · exact OEISA130012H1.step_22
  · exact OEISA130012H1.step_23
  · exact OEISA130012H1.step_24
  · exact OEISA130012H1.step_25
  · exact OEISA130012H1.step_26
  · exact OEISA130012H1.step_27
  · exact OEISA130012H1.step_28
  · exact OEISA130012H1.step_29
  · exact OEISA130012H1.step_30
  · exact OEISA130012H1.step_31
  · exact OEISA130012H1.step_32
  · exact OEISA130012H1.step_33
  · exact OEISA130012H1.step_34
  · exact OEISA130012H1.step_35
  · exact OEISA130012H1.step_36
  · exact OEISA130012H1.step_37
  · exact OEISA130012H1.step_38
  · exact OEISA130012H1.step_39
  · exact OEISA130012H1.step_40
  · exact OEISA130012H1.step_41
  · exact OEISA130012H1.step_42
  · exact OEISA130012H1.step_43
  · exact OEISA130012H1.step_44
  · exact OEISA130012H1.step_45
  · exact OEISA130012H1.step_46
  · exact OEISA130012H1.step_47
  · exact OEISA130012H1.step_48
  · exact OEISA130012H1.step_49
  · exact OEISA130012H1.step_50
  · exact OEISA130012H1.step_51
  · exact OEISA130012H1.step_52
  · exact OEISA130012H1.step_53
  · exact OEISA130012H1.step_54
  · exact OEISA130012H1.step_55
  · exact OEISA130012H1.step_56
  · exact OEISA130012H1.step_57
  · exact OEISA130012H1.step_58
  · exact OEISA130012H1.step_59
  · exact OEISA130012H1.step_60
  · exact OEISA130012H1.step_61
  · exact OEISA130012H1.step_62
  · exact OEISA130012H1.step_63
  · exact OEISA130012H1.step_64
  · exact OEISA130012H1.step_65
  · exact OEISA130012H1.step_66
  · exact OEISA130012H1.step_67
  · exact OEISA130012H1.step_68
  · exact OEISA130012H1.step_69
  · exact OEISA130012H1.step_70
  · exact OEISA130012H1.step_71
  · exact OEISA130012H1.step_72
  · exact OEISA130012H1.step_73
  · exact OEISA130012H1.step_74
  · exact OEISA130012H1.step_75
  · exact OEISA130012H1.step_76
  · exact OEISA130012H1.step_77
  · exact OEISA130012H1.step_78
  · exact OEISA130012H1.step_79
  · exact OEISA130012H1.step_80
  · exact OEISA130012H1.step_81
  · exact OEISA130012H1.step_82
  · exact OEISA130012H1.step_83
  · exact OEISA130012H1.step_84
  · exact OEISA130012H1.step_85
  · exact OEISA130012H1.step_86
  · exact OEISA130012H1.step_87
  · exact OEISA130012H1.step_88
  · exact OEISA130012H1.step_89
  · exact OEISA130012H1.step_90
  · exact OEISA130012H1.step_91
  · exact OEISA130012H1.step_92
  · exact OEISA130012H1.step_93
  · exact OEISA130012H1.step_94
  · exact OEISA130012H1.step_95
  · exact OEISA130012H1.step_96
  · exact OEISA130012H1.step_97
  · exact OEISA130012H1.step_98
  · exact OEISA130012H1.step_99
  · exact OEISA130012H1.step_100
  · exact OEISA130012H1.step_101
  · exact OEISA130012H1.step_102
  · exact OEISA130012H1.step_103
  · exact OEISA130012H1.step_104
  · exact OEISA130012H1.step_105
  · exact OEISA130012H1.step_106
