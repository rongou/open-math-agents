import FormalConjectures.ErdosProblems.«30»

open Finset

private def ind (c d j : ℤ) : ℤ := if c < j ∧ j ≤ d then 1 else 0
private def phi (t j : ℤ) : ℤ := 41 - 27 * ind (-2 * t) (-t) j + 9 * ind (-t) 0 j - 3 * ind 0 t j + ind t (2 * t) j
private def U (t a j : ℤ) : ℤ := ind (a - 2 * t) a j + 2 * ind (a - t) a j
private def cc (t d : ℤ) : ℤ := if d ≤ t then 10 * t - 7 * d else if d ≤ 2 * t then 3 * (2 * t - d) else 0

private lemma ind_mul (c d c' d' j : ℤ) : ind c d j * ind c' d' j = ind (max c c') (min d d') j := by
  unfold ind; split_ifs <;> omega

private lemma sum_ind (lo hi c d : ℤ) : ∑ j ∈ Ioc lo hi, ind c d j = ((min hi d - max lo c).toNat : ℤ) := by
  have hf : (Ioc lo hi).filter (fun j => c < j ∧ j ≤ d) = Ioc (max lo c) (min hi d) := by
    ext j; simp only [mem_filter, mem_Ioc, max_lt_iff, le_min_iff]; tauto
  unfold ind; rw [sum_ite, sum_const_zero, add_zero, sum_const, hf, Int.card_Ioc]; simp

private lemma cover (t N a : ℤ) (ht : 0 < t) (ha1 : 1 ≤ a) (haN : a ≤ N) :
    164 * t ≤ ∑ j ∈ Ioc (-2 * t) N, phi t j * U t a j := by
  have e (j : ℤ) : phi t j * U t a j =
      41 * ind (a - 2 * t) a j + 82 * ind (a - t) a j - 27 * ind (max (-2 * t) (a - 2 * t)) (min (-t) a) j -
      54 * ind (max (-2 * t) (a - t)) (min (-t) a) j + 9 * ind (max (-t) (a - 2 * t)) (min 0 a) j +
      18 * ind (max (-t) (a - t)) (min 0 a) j - 3 * ind (max 0 (a - 2 * t)) (min t a) j -
      6 * ind (max 0 (a - t)) (min t a) j + ind (max t (a - 2 * t)) (min (2 * t) a) j +
      2 * ind (max t (a - t)) (min (2 * t) a) j := by simp only [← ind_mul]; unfold phi U; ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_ind]
  obtain h | h | h | h | h : a ≤ t ∨ t < a ∧ a ≤ 2 * t ∨ 2 * t < a ∧ a ≤ 3 * t ∨
      3 * t < a ∧ a ≤ 4 * t ∨ 4 * t < a := by omega
  all_goals simp (disch := omega) only [max_eq_left, max_eq_right, min_eq_left, min_eq_right,
      Int.toNat_of_nonneg, Int.toNat_of_nonpos, Nat.cast_zero]
  all_goals omega

private lemma corr_le (t N a b : ℤ) (ht : 0 < t) (ha1 : 1 ≤ a) (hab : a ≤ b) (hbN : b ≤ N) :
    ∑ j ∈ Ioc (-2 * t) N, U t a j * U t b j ≤ cc t (b - a) := by
  have e (j : ℤ) : U t a j * U t b j =
      ind (max (a - 2 * t) (b - 2 * t)) (min a b) j + 2 * ind (max (a - 2 * t) (b - t)) (min a b) j +
      2 * ind (max (a - t) (b - 2 * t)) (min a b) j + 4 * ind (max (a - t) (b - t)) (min a b) j := by
    simp only [← ind_mul]; unfold U; ring
  simp only [e, sum_add_distrib, ← mul_sum, sum_ind]; unfold cc; split_ifs <;> omega

private lemma cc_sum (t : ℕ) : ∑ e ∈ range (2 * t), cc t ((e : ℤ) + 1) = 8 * (t : ℤ) ^ 2 - 5 * t := by
  have lin (x β : ℤ) (n : ℕ) : 2 * ∑ k ∈ range n, (x + β * k) = 2 * n * x + β * n * (n - 1) := by
    induction n with | zero => simp | succ n ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring
  rw [two_mul, sum_range_add,
    sum_congr rfl fun (e : ℕ) he => show cc t ((e : ℤ) + 1) = (10 * (t : ℤ) - 7) + (-7) * e by
      have := mem_range.mp he; unfold cc; rw [if_pos (by omega)]; ring,
    sum_congr rfl fun (e : ℕ) he => show cc t (((t + e : ℕ) : ℤ) + 1) = (3 * (t : ℤ) - 3) + (-3) * e by
      have := mem_range.mp he; unfold cc; rw [if_neg (by push_cast; omega), if_pos (by push_cast; omega)]; push_cast; ring]
  nlinarith [lin (10 * (t : ℤ) - 7) (-7) t, lin (3 * (t : ℤ) - 3) (-3) t]

private lemma sidon_core (A : Finset ℕ) (N t : ℕ) (ht : 0 < t) (h2t : 2 * t ≤ N)
    (hA : A ⊆ Icc 1 N) (hS : IsSidon (A : Set ℕ)) :
    (164 * (t : ℤ) * A.card) ^ 2 ≤ (1681 * (N : ℤ) + 2542 * t) * (16 * (t : ℤ) ^ 2 + 10 * t * A.card) := by
  have htz : (0 : ℤ) < t := by exact_mod_cast ht
  have hNz : 2 * (t : ℤ) ≤ N := by exact_mod_cast h2t
  have hmem {a} (ha : a ∈ A) : (1 : ℤ) ≤ a ∧ (a : ℤ) ≤ N := by
    have := mem_Icc.mp (hA ha); exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
  let W := Ioc (-2 * (t : ℤ)) N
  let F (a b : ℕ) := ∑ j ∈ W, U t a j * U t b j
  let g (e : ℕ) := cc t ((e : ℤ) + 1)
  have hcov : 164 * (t : ℤ) * A.card ≤ ∑ j ∈ W, phi t j * ∑ a ∈ A, U t a j := by
    rw [show (∑ j ∈ W, phi t j * ∑ a ∈ A, U t a j) = ∑ a ∈ A, ∑ j ∈ W, phi t j * U t a j by
      simp only [mul_sum]; exact sum_comm]
    have := card_nsmul_le_sum A _ _ fun a ha => cover t N a htz (hmem ha).1 (hmem ha).2
    rw [nsmul_eq_mul] at this; linarith
  have hphi : ∑ j ∈ W, phi t j ^ 2 = 1681 * (N : ℤ) + 2542 * t := by
    have hsq (j : ℤ) : phi t j ^ 2 = 1681 - 1485 * ind (-2 * t) (-t) j + 819 * ind (-t) 0 j -
        237 * ind 0 t j + 83 * ind t (2 * t) j := by unfold phi ind; split_ifs <;> omega
    simp only [W, hsq, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_ind, sum_const, Int.card_Ioc, nsmul_eq_mul]; omega
  have hpair : ∑ a ∈ A, ∑ b ∈ A, F a b ≤ A.card * (10 * (t : ℤ)) + 2 * ∑ e ∈ range (2 * t), g e := by
    rw [← sum_product' (f := F), ← diag_union_offDiag A, sum_union (disjoint_diag_offDiag A)]
    have h1 : ∑ p ∈ A.diag, F p.1 p.2 ≤ A.card * (10 * (t : ℤ)) := by
      rw [sum_diag]; refine (sum_le_sum fun a ha => ?_).trans_eq (by rw [sum_const, nsmul_eq_mul])
      simpa [F, W, cc, htz.le] using corr_le t N a a htz (hmem ha).1 le_rfl (hmem ha).2
    let L := A.offDiag.filter fun p => p.1 < p.2
    have hinj : Set.InjOn (fun p : ℕ × ℕ => p.2 - p.1 - 1) (L : Set (ℕ × ℕ)) := fun p hp q hq hpq => by
      simp only [L, mem_coe, mem_filter, mem_offDiag] at hp hq
      have := Finset.IsSidon.eq_of_tsub hS hp.1.2.1 hp.1.1 hq.1.2.1 hq.1.1 hp.2 hq.2 (by dsimp at hpq; omega)
      exact Prod.ext this.2 this.1
    have hL : ∑ p ∈ L, F p.1 p.2 ≤ ∑ e ∈ range (2 * t), g e := calc
      _ ≤ ∑ p ∈ L, g (p.2 - p.1 - 1) := sum_le_sum fun p hp => by
          simp only [L, mem_filter, mem_offDiag] at hp
          have h := corr_le t N p.1 p.2 htz (hmem hp.1.1).1 (by exact_mod_cast hp.2.le) (hmem hp.1.2.1).2
          rwa [show (p.2 : ℤ) - p.1 = ((p.2 - p.1 - 1 : ℕ) : ℤ) + 1 by omega] at h
      _ = ∑ e ∈ L.image (fun p : ℕ × ℕ => p.2 - p.1 - 1), g e := (sum_image hinj).symm
      _ ≤ ∑ e ∈ L.image (fun p : ℕ × ℕ => p.2 - p.1 - 1) ∪ range (2 * t), g e :=
          sum_le_sum_of_subset_of_nonneg subset_union_left fun e _ _ => by dsimp only [g]; unfold cc; split_ifs <;> omega
      _ = ∑ e ∈ range (2 * t), g e := (sum_subset subset_union_right fun e _ he => by
          dsimp only [g]; unfold cc; rw [if_neg (by simp at he; omega), if_neg (by simp at he; omega)]).symm
    have hR : ∑ p ∈ A.offDiag.filter (fun p => ¬p.1 < p.2), F p.1 p.2 = ∑ p ∈ L, F p.1 p.2 :=
      sum_nbij' Prod.swap Prod.swap
        (fun p hp => by simp only [L, mem_filter, mem_offDiag, Prod.fst_swap, Prod.snd_swap] at hp ⊢; exact ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, by omega⟩)
        (fun p hp => by simp only [L, mem_filter, mem_offDiag, Prod.fst_swap, Prod.snd_swap] at hp ⊢; exact ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, by omega⟩)
        (fun p _ => p.swap_swap) (fun p _ => p.swap_swap) fun p _ => sum_congr rfl fun _ _ => mul_comm _ _
    rw [← sum_filter_add_sum_filter_not A.offDiag (fun p => p.1 < p.2), hR]; linarith
  rw [show ∑ e ∈ range (2 * t), g e = 8 * (t : ℤ) ^ 2 - 5 * t from cc_sum t] at hpair
  have hB : ∑ j ∈ W, (∑ a ∈ A, U t a j) ^ 2 ≤ 16 * (t : ℤ) ^ 2 + 10 * t * A.card := by
    rw [show (∑ j ∈ W, (∑ a ∈ A, U t a j) ^ 2) = ∑ a ∈ A, ∑ b ∈ A, F a b by
      simp only [sq, sum_mul_sum, F]; rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_comm]
    nlinarith [hpair, htz]
  calc (164 * (t : ℤ) * A.card) ^ 2 ≤ (∑ j ∈ W, phi t j * ∑ a ∈ A, U t a j) ^ 2 := pow_le_pow_left₀ (by positivity) hcov 2
    _ ≤ (∑ j ∈ W, phi t j ^ 2) * ∑ j ∈ W, (∑ a ∈ A, U t a j) ^ 2 := sum_mul_sq_le_sq_mul_sq W _ _
    _ ≤ _ := by rw [hphi]; exact mul_le_mul_of_nonneg_left hB (by positivity)

private lemma sidon_endgame (y τ K : ℝ) (hy100 : 100 ≤ y) (h1 : 16 / 25 * y ^ 3 ≤ τ)
    (h2 : τ < 16 / 25 * y ^ 3 + 1) (hcon : y ^ 2 + 49 / 50 * y < K) :
    (1681 * y ^ 4 + 2542 * τ) * (16 * τ + 10 * K) < 26896 * τ * K ^ 2 := by
  set K0 := y ^ 2 + 49 / 50 * y
  set τ0 := 16 / 25 * y ^ 3
  set d := τ - τ0
  set u := K - K0
  have hd0 : 0 ≤ d := sub_nonneg.mpr h1
  have hd1 : 0 < 1 - d := by dsimp only [d]; linarith
  have hu : 0 < u := sub_pos.mpr hcon
  have hτ0 : 0 < τ := (by positivity : 0 < τ0).trans_le h1
  have hyy : 100 * y ≤ y ^ 2 := by nlinarith only [hy100]
  have hy3 : 10000 * y ≤ y ^ 3 := by nlinarith only [hy100, hyy]
  have e1 : 26896 * τ * K ^ 2 - (1681 * y ^ 4 + 2542 * τ) * (16 * τ + 10 * K) =
      (26896 * τ * K0 ^ 2 - (1681 * y ^ 4 + 2542 * τ) * (16 * τ + 10 * K0)) +
      u * (26896 * τ * u + (26896 * τ * (2 * K0) - 10 * (1681 * y ^ 4 + 2542 * τ))) := by dsimp only [u]; ring
  have e2 : 26896 * τ * (2 * K0) - 10 * (1681 * y ^ 4 + 2542 * τ) =
      d * (53792 * K0 - 25420) + y ^ 3 * (860672 / 25 * y ^ 2 + 10580214 / 625 * y - 81344 / 5) := by
    dsimp only [d, τ0, K0]; ring
  have e3 : 26896 * τ * K0 ^ 2 - (1681 * y ^ 4 + 2542 * τ) * (16 * τ + 10 * K0) =
      (26896 * τ0 * K0 ^ 2 - (1681 * y ^ 4 + 2542 * τ0) * (16 * τ0 + 10 * K0)) +
      d * (26896 * K0 ^ 2 - 81344 * τ0 - 25420 * K0 - 26896 * y ^ 4 - 40672) + 40672 * d * (1 - d) := by
    dsimp only [d]; ring
  have e4 : 26896 * τ0 * K0 ^ 2 - (1681 * y ^ 4 + 2542 * τ0) * (16 * τ0 + 10 * K0) =
      y ^ 4 * (168182 / 625 * y ^ 2 - 253293941 / 15625 * y - 1992928 / 125) := by dsimp only [τ0, K0]; ring
  have e5 : 26896 * K0 ^ 2 - 81344 * τ0 - 25420 * K0 - 26896 * y ^ 4 - 40672 =
      656 * y ^ 3 + 256824 / 625 * y ^ 2 - 124558 / 5 * y - 40672 := by dsimp only [τ0, K0]; ring
  have hp1 : 0 < y ^ 4 * (168182 / 625 * y ^ 2 - 253293941 / 15625 * y - 1992928 / 125) :=
    mul_pos (by positivity) (by nlinarith only [hy100, hyy])
  have hp2 : 0 ≤ d * (656 * y ^ 3 + 256824 / 625 * y ^ 2 - 124558 / 5 * y - 40672) :=
    mul_nonneg hd0 (by nlinarith only [hy100, hyy, hy3])
  have hp3 : 0 ≤ 40672 * d * (1 - d) := by positivity
  have hp4 : 0 ≤ u * (26896 * τ * u + (d * (53792 * K0 - 25420) +
      y ^ 3 * (860672 / 25 * y ^ 2 + 10580214 / 625 * y - 81344 / 5))) :=
    mul_nonneg hu.le (add_nonneg (by positivity) (add_nonneg (mul_nonneg hd0 (by dsimp only [K0]; nlinarith only [hy100, hyy]))
      (mul_nonneg (by positivity) (by nlinarith only [hy100, hyy]))))
  rw [e2] at e1; rw [e4, e5] at e3; linarith only [e1, e3, hp1, hp2, hp3, hp4]

private lemma sidon_bound (N : ℕ) (hN : 100000000 ≤ N) (A : Finset ℕ) (hA : A ⊆ Icc 1 N)
    (hS : IsSidon (A : Set ℕ)) : (A.card : ℝ) ≤ Real.sqrt N + 49 / 50 * Real.sqrt (Real.sqrt N) := by
  set y : ℝ := Real.sqrt (Real.sqrt N)
  have hsN : (10000 : ℝ) ≤ Real.sqrt N := by rw [Real.le_sqrt' (by norm_num)]; exact_mod_cast (by omega : 100000000 ≤ N)
  have hy100 : (100 : ℝ) ≤ y := by rw [Real.le_sqrt' (by norm_num)]; linarith
  have hy2 : y ^ 2 = Real.sqrt N := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hy4 : y ^ 4 = N := by rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, hy2, Real.sq_sqrt (Nat.cast_nonneg N)]
  clear_value y
  have h1 : 16 / 25 * y ^ 3 ≤ (⌈16 / 25 * y ^ 3⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : (⌈16 / 25 * y ^ 3⌉₊ : ℝ) < 16 / 25 * y ^ 3 + 1 := Nat.ceil_lt_add_one (by positivity)
  have ht : 0 < ⌈16 / 25 * y ^ 3⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have h2t : 2 * ⌈16 / 25 * y ^ 3⌉₊ ≤ N := by
    exact_mod_cast (by have : (10000 : ℝ) ≤ y ^ 2 := (by nlinarith only [hy100])
                       have : (1000000 : ℝ) ≤ y ^ 3 := (by nlinarith only [hy100, this])
                       nlinarith only [hy4, hy100, this, h2] : (2 : ℝ) * ⌈16 / 25 * y ^ 3⌉₊ ≤ N)
  generalize ⌈16 / 25 * y ^ 3⌉₊ = τ at h1 h2 ht h2t
  have hcR : (164 * (τ : ℝ) * A.card) ^ 2 ≤ (1681 * y ^ 4 + 2542 * (τ : ℝ)) * (16 * (τ : ℝ) ^ 2 + 10 * (τ : ℝ) * A.card) := by
    rw [hy4]; exact_mod_cast sidon_core A N τ ht h2t hA hS
  rw [← hy2]; by_contra! hcon
  have hτ0 : (0 : ℝ) < τ := by exact_mod_cast ht
  nlinarith only [hcR, mul_lt_mul_of_pos_left (sidon_endgame y τ A.card hy100 h1 h2 hcon) hτ0]

theorem OMA.solution : type_of% @Erdos30.erdos_30.variants.obryant := by
  refine Filter.eventually_atTop.mpr ⟨100000000, fun N hN => ?_⟩
  have hle : (Erdos30.h N : ℝ) ≤ Real.sqrt N + 49 / 50 * Real.sqrt (Real.sqrt N) :=
    (Nat.cast_le.mpr <| Finset.sup_le fun B hB =>
      Nat.le_floor (sidon_bound N hN B (mem_powerset.mp (mem_filter.mp hB).1) (mem_filter.mp hB).2)).trans (Nat.floor_le (by positivity))
  rw [show (N : ℝ) ^ (4⁻¹ : ℝ) = Real.sqrt (Real.sqrt N) by rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg N)]; norm_num]
  nlinarith [Real.sqrt_nonneg (Real.sqrt (N : ℝ))]
