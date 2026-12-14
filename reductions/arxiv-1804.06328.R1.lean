import OMAStatements.S_arxiv_1804_06328

-- Credit: @dynamicwebpaige

/-!
# Reduction of the Formal Duality Conjecture in cyclic groups `ℤ_N`

Reduction of `OMA.S_arxiv_1804_06328.main` (Cohn-Kumar-Schurmann / Li-Pott-Schuler,
arXiv:1804.06328).

Unconditional Fourier-analytic results established here on `ZMod N`:
* Character algebra, conjugation, norm-1 property, and character orthogonality.
* Weight enumerator identities (`nu T 0 = T.card`, `∑ y, nu T y = T.card ^ 2`, `nu T y ≤ T.card`).
* Parseval's identity: `∑ y, ‖∑ s ∈ S, chi N y s‖ ^ 2 = N * S.card`.
* Fundamental order identity: `IsFormallyDual S T → S.card * T.card = N`.
* Discrete Fourier duality symmetry: `IsFormallyDual S T → IsFormallyDual T S`.
* Primitivity lower bound: `2 ≤ N → IsPrimitive S → 2 ≤ S.card`.
* Complete unconditional resolution of `N = 1`, `N = 4`, and all prime orders `N.Prime`.

The remaining hypotheses split the problem into:
* `H1`: non-existence of primitive formally dual pairs in `ℤ_{p * q}` for all distinct primes
  `p ≠ q`.
* `H2`: non-existence for all remaining composite orders (`N ≠ 1`, `N ≠ 4`, `¬ N.Prime`, and not
  a product of two distinct primes).
-/

namespace OMA.R_arxiv_1804_06328_R1

open OMA.S_arxiv_1804_06328

/-- Non-existence of primitive formally dual pairs in `ℤ_{p * q}` for distinct primes `p ≠ q`. -/
def H1 : Prop :=
  ∀ (p q : ℕ) [NeZero (p * q)], p.Prime → q.Prime → p ≠ q →
    ∀ (S T : Finset (ZMod (p * q))),
      OMA.S_arxiv_1804_06328.IsFormallyDual S T →
      OMA.S_arxiv_1804_06328.IsPrimitive S →
      OMA.S_arxiv_1804_06328.IsPrimitive T → False

/-- Non-existence of primitive formally dual pairs for the remaining composite orders. -/
def H2 : Prop :=
  ∀ (N : ℕ) [NeZero N], N ≠ 1 → N ≠ 4 → ¬ N.Prime →
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ N = p * q) →
    ∀ (S T : Finset (ZMod N)),
      OMA.S_arxiv_1804_06328.IsFormallyDual S T →
      OMA.S_arxiv_1804_06328.IsPrimitive S →
      OMA.S_arxiv_1804_06328.IsPrimitive T → False

section CharacterTheory

lemma chi_eq_exp_of_intCast {N : ℕ} [NeZero N] (y x : ZMod N) (k : ℤ)
    (hk : (k : ZMod N) = x * y) :
    chi N y x = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ)) := by
  unfold chi
  have hzero : ((((x.val * y.val : ℕ) : ℤ) - k : ℤ) : ZMod N) = 0 := by
    rw [Int.cast_sub, Int.cast_natCast, hk, Nat.cast_mul, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, sub_self]
  obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp hzero
  have hmZ : ((x.val * y.val : ℕ) : ℤ) = k + (N : ℤ) * m := by omega
  have hmC : ((x.val * y.val : ℕ) : ℂ) = (k : ℂ) + (N : ℂ) * (m : ℂ) := by
    exact_mod_cast hmZ
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hexp :
      2 * Real.pi * Complex.I * ((x.val * y.val : ℕ) : ℂ) / (N : ℂ) =
        2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ) + (m : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hmC]
    field_simp [hN]
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma chi_symm {N : ℕ} (y x : ZMod N) : chi N y x = chi N x y := by
  unfold chi
  rw [mul_comm x.val y.val]

lemma chi_zero_right {N : ℕ} (y : ZMod N) : chi N y 0 = 1 := by
  unfold chi
  simp

lemma chi_zero_left {N : ℕ} (x : ZMod N) : chi N 0 x = 1 := by
  rw [chi_symm, chi_zero_right]

lemma chi_add_right {N : ℕ} [NeZero N] (y x₁ x₂ : ZMod N) :
    chi N y (x₁ + x₂) = chi N y x₁ * chi N y x₂ := by
  have hk : (((x₁.val * y.val + x₂.val * y.val : ℕ) : ℤ) : ZMod N) = (x₁ + x₂) * y := by
    rw [Int.cast_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_mul]
  rw [chi_eq_exp_of_intCast y (x₁ + x₂) _ hk]
  unfold chi
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma chi_add_left {N : ℕ} [NeZero N] (y₁ y₂ x : ZMod N) :
    chi N (y₁ + y₂) x = chi N y₁ x * chi N y₂ x := by
  rw [chi_symm, chi_add_right, chi_symm x y₁, chi_symm x y₂]

lemma chi_nsmul_right {N : ℕ} [NeZero N] (y x : ZMod N) (n : ℕ) :
    chi N y (n • x) = (chi N y x) ^ n := by
  induction n with
  | zero => simp [chi_zero_right]
  | succ n ih =>
    rw [succ_nsmul, chi_add_right, ih, pow_succ]

lemma chi_nsmul_left {N : ℕ} [NeZero N] (y x : ZMod N) (n : ℕ) :
    chi N (n • y) x = (chi N y x) ^ n := by
  rw [chi_symm, chi_nsmul_right, chi_symm]

lemma star_chi {N : ℕ} [NeZero N] (y x : ZMod N) : star (chi N y x) = chi N y (-x) := by
  have hk : ((-((x.val * y.val : ℕ) : ℤ) : ℤ) : ZMod N) = (-x) * y := by
    rw [Int.cast_neg, Int.cast_natCast, Nat.cast_mul, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, neg_mul]
  rw [chi_eq_exp_of_intCast y (-x) _ hk]
  unfold chi
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast, map_ofNat,
    Int.cast_neg, Int.cast_natCast]
  ring

lemma chi_sub_right {N : ℕ} [NeZero N] (y x₁ x₂ : ZMod N) :
    chi N y (x₁ - x₂) = chi N y x₁ * star (chi N y x₂) := by
  rw [sub_eq_add_neg, chi_add_right, star_chi]

lemma norm_chi {N : ℕ} [NeZero N] (y x : ZMod N) : ‖chi N y x‖ = 1 := by
  have h1 : chi N y x * star (chi N y x) = 1 := by
    rw [star_chi, ← chi_add_right, add_neg_cancel, chi_zero_right]
  have h2 : (‖chi N y x‖ ^ 2 : ℝ) = 1 := by
    have hmul := Complex.mul_conj (chi N y x)
    rw [← Complex.star_def, h1, Complex.normSq_eq_norm_sq] at hmul
    exact Complex.ofReal_injective (by simpa using hmul.symm)
  nlinarith [norm_nonneg (chi N y x)]

lemma chi_one_ne_one {N : ℕ} [NeZero N] {x : ZMod N} (hx : x ≠ 0) : chi N 1 x ≠ 1 := by
  have hN2 : 2 ≤ N := by
    have hpos := NeZero.pos N
    by_contra hlt
    have hN1 : N = 1 := by omega
    subst hN1
    exact hx (Subsingleton.elim x 0)
  have h1val : (1 : ZMod N).val = 1 := by
    simpa using ZMod.val_natCast_of_lt (a := 1) (n := N) (by omega)
  have hxpos : 0 < x.val := Nat.pos_of_ne_zero (fun h => hx ((ZMod.val_eq_zero x).mp h))
  have hxlt : x.val < N := ZMod.val_lt x
  intro heq
  unfold chi at heq
  rw [h1val, mul_one] at heq
  rw [Complex.exp_eq_one_iff] at heq
  obtain ⟨k, hk⟩ := heq
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hdiv : ((x.val : ℂ) / (N : ℂ)) = (k : ℂ) := by
    apply mul_left_cancel₀ hpi
    calc
      2 * Real.pi * Complex.I * ((x.val : ℂ) / (N : ℂ))
          = 2 * Real.pi * Complex.I * (x.val : ℂ) / (N : ℂ) := by ring
      _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
      _ = 2 * Real.pi * Complex.I * (k : ℂ) := by ring
  have hmulC : (x.val : ℂ) = (k : ℂ) * (N : ℂ) := (div_eq_iff hN0).mp hdiv
  have hmulZ : (x.val : ℤ) = k * (N : ℤ) := by exact_mod_cast hmulC
  have hkpos : 0 < k := by nlinarith
  have hkle : 1 ≤ k := by omega
  nlinarith

lemma sum_chi_eq {N : ℕ} [NeZero N] (x : ZMod N) :
    ∑ y : ZMod N, chi N y x = if x = 0 then (N : ℂ) else 0 := by
  split_ifs with hx
  · subst hx
    simp [chi_zero_right, ZMod.card]
  · have hshift : chi N 1 x * ∑ y : ZMod N, chi N y x = ∑ y : ZMod N, chi N y x := by
      rw [Finset.mul_sum]
      simp_rw [← chi_add_left]
      exact Equiv.sum_comp (Equiv.addLeft (1 : ZMod N)) (fun y => chi N y x)
    have hmul : (chi N 1 x - 1) * ∑ y : ZMod N, chi N y x = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (chi_one_ne_one hx))

lemma nu_zero_eq {N : ℕ} [NeZero N] (T : Finset (ZMod N)) : nu T 0 = T.card := by
  unfold nu
  symm
  refine Finset.card_bij (fun t _ => (t, t)) ?_ ?_ ?_
  · intro t ht
    simp [ht]
  · intro t₁ _ t₂ _ h
    exact (Prod.mk.inj h).1
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    refine ⟨p.1, hp.1.1, ?_⟩
    have hpeq : p.1 = p.2 := sub_eq_zero.mp hp.2.symm
    exact Prod.ext rfl hpeq

lemma sum_nu_eq {N : ℕ} [NeZero N] (T : Finset (ZMod N)) :
    ∑ y : ZMod N, nu T y = T.card ^ 2 := by
  have h := Finset.card_eq_sum_card_fiberwise
    (f := fun p : ZMod N × ZMod N => p.1 - p.2)
    (s := T ×ˢ T) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_product, ← sq] at h
  rw [h]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  unfold nu
  congr 1
  ext p
  simp [eq_comm]

lemma nu_le_card {N : ℕ} [NeZero N] (T : Finset (ZMod N)) (y : ZMod N) :
    nu T y ≤ T.card := by
  unfold nu
  refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
  · intro p hp
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
  · intro p₁ hp₁ p₂ hp₂ hEq
    have h1 : y = p₁.1 - p₁.2 := (Finset.mem_filter.mp hp₁).2
    have h2 : y = p₂.1 - p₂.2 := (Finset.mem_filter.mp hp₂).2
    have hfst : p₁.1 = p₂.1 := by
      have hsub : p₁.1 - p₁.2 = p₂.1 - p₂.2 := h1.symm.trans h2
      rw [hEq] at hsub
      exact sub_left_inj.mp hsub
    exact Prod.ext hfst hEq

lemma norm_sq_sum_chi_eq {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (y : ZMod N) :
    ((‖∑ s ∈ S, chi N y s‖ : ℝ) : ℂ) ^ 2 = ∑ x : ZMod N, (nu S x : ℂ) * chi N y x := by
  have hmul :
      ((‖∑ s ∈ S, chi N y s‖ : ℝ) : ℂ) ^ 2 =
        (∑ s ∈ S, chi N y s) * star (∑ s ∈ S, chi N y s) := by
    rw [← Complex.ofReal_pow, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hmul, star_sum, Finset.sum_mul_sum, ← Finset.sum_product']
  simp_rw [← chi_sub_right]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ZMod N × ZMod N => p.1 - p.2)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have hcongr :
      ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 - p.2 = x), chi N y (p.1 - p.2) =
        ∑ _p ∈ (S ×ˢ S).filter (fun p => p.1 - p.2 = x), chi N y x := by
    refine Finset.sum_congr rfl (fun p hp => ?_)
    rw [(Finset.mem_filter.mp hp).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  congr 2
  unfold nu
  congr 1
  ext p
  simp [eq_comm]

lemma sum_norm_sq_chi_eq {N : ℕ} [NeZero N] (S : Finset (ZMod N)) :
    ∑ y : ZMod N, ‖∑ s ∈ S, chi N y s‖ ^ 2 = (N : ℝ) * S.card := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [norm_sq_sum_chi_eq]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_chi_eq]
  simp [nu_zero_eq, mul_comm]

lemma card_mul_card_eq {N : ℕ} [NeZero N] {S T : Finset (ZMod N)}
    (h : IsFormallyDual S T) : S.card * T.card = N := by
  rcases h with ⟨hS, hT, hfd⟩
  have hsum :
      ∑ y : ZMod N, (T.card : ℝ) * ‖∑ s ∈ S, chi N y s‖ ^ 2 =
        ∑ y : ZMod N, (S.card : ℝ) ^ 2 * (nu T y : ℝ) :=
    Finset.sum_congr rfl (fun y _ => hfd y)
  rw [← Finset.mul_sum, sum_norm_sq_chi_eq, ← Finset.mul_sum] at hsum
  have hnu : (∑ y : ZMod N, (nu T y : ℝ)) = (T.card : ℝ) ^ 2 := by
    exact_mod_cast sum_nu_eq T
  rw [hnu] at hsum
  have hS0 : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  have hT0 : (T.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.card_pos.ne'
  have hST : (S.card : ℝ) * (T.card : ℝ) ≠ 0 := mul_ne_zero hS0 hT0
  have heqR : (S.card : ℝ) * (T.card : ℝ) = (N : ℝ) := by
    apply mul_left_cancel₀ hST
    nlinarith
  exact_mod_cast heqR

lemma isFormallyDual_symm {N : ℕ} [NeZero N] {S T : Finset (ZMod N)}
    (h : IsFormallyDual S T) : IsFormallyDual T S := by
  have hcard : S.card * T.card = N := card_mul_card_eq h
  rcases h with ⟨hS, hT, hfd⟩
  refine ⟨hT, hS, fun z => ?_⟩
  apply Complex.ofReal_injective
  have hfdC : ∀ y : ZMod N,
      (T.card : ℂ) * (∑ x : ZMod N, (nu S x : ℂ) * chi N y x) =
        (S.card : ℂ) ^ 2 * (nu T y : ℂ) := by
    intro y
    have h1 := congrArg Complex.ofReal (hfd y)
    push_cast at h1
    rw [norm_sq_sum_chi_eq] at h1
    exact h1
  have hsum :
      ∑ y : ZMod N, (T.card : ℂ) * (∑ x : ZMod N, (nu S x : ℂ) * chi N y x) * chi N y (-z) =
        ∑ y : ZMod N, (S.card : ℂ) ^ 2 * (nu T y : ℂ) * chi N y (-z) :=
    Finset.sum_congr rfl (fun y _ => congrArg (· * chi N y (-z)) (hfdC y))
  have hLHS :
      ∑ y : ZMod N, (T.card : ℂ) * (∑ x : ZMod N, (nu S x : ℂ) * chi N y x) * chi N y (-z) =
        (T.card : ℂ) * (nu S z : ℂ) * (N : ℂ) := by
    calc
      ∑ y : ZMod N, (T.card : ℂ) * (∑ x : ZMod N, (nu S x : ℂ) * chi N y x) * chi N y (-z)
          = (T.card : ℂ) * ∑ y : ZMod N, ∑ x : ZMod N,
              (nu S x : ℂ) * (chi N y x * chi N y (-z)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun y _ => ?_)
            rw [mul_assoc, Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl (fun x _ => by ring)
      _ = (T.card : ℂ) * ∑ x : ZMod N, (nu S x : ℂ) * ∑ y : ZMod N, chi N y (x - z) := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun x _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun y _ => ?_)
            rw [← chi_add_right, ← sub_eq_add_neg]
      _ = (T.card : ℂ) * ∑ x : ZMod N,
              (nu S x : ℂ) * (if x - z = 0 then (N : ℂ) else 0) := by
            congr 1
            refine Finset.sum_congr rfl (fun x _ => by rw [sum_chi_eq])
      _ = (T.card : ℂ) * ((nu S z : ℂ) * (N : ℂ)) := by
            congr 1
            rw [Finset.sum_eq_single z]
            · simp
            · intro x _ hxz
              simp [sub_eq_zero.not.mpr hxz]
            · intro hz; exact (hz (Finset.mem_univ z)).elim
      _ = (T.card : ℂ) * (nu S z : ℂ) * (N : ℂ) := by ring
  have hRHS :
      ∑ y : ZMod N, (S.card : ℂ) ^ 2 * (nu T y : ℂ) * chi N y (-z) =
        (S.card : ℂ) ^ 2 * ((‖∑ t ∈ T, chi N z t‖ : ℝ) : ℂ) ^ 2 := by
    have hnorm : ‖∑ t ∈ T, chi N (-z) t‖ = ‖∑ t ∈ T, chi N z t‖ := by
      have hconj : ∑ t ∈ T, chi N (-z) t = star (∑ t ∈ T, chi N z t) := by
        rw [star_sum]
        refine Finset.sum_congr rfl (fun t _ => ?_)
        rw [chi_symm (-z) t, ← star_chi, chi_symm t z]
      rw [hconj, norm_star]
    calc
      ∑ y : ZMod N, (S.card : ℂ) ^ 2 * (nu T y : ℂ) * chi N y (-z)
          = (S.card : ℂ) ^ 2 * ∑ y : ZMod N, (nu T y : ℂ) * chi N (-z) y := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun y _ => ?_)
            rw [chi_symm y (-z), mul_assoc]
      _ = (S.card : ℂ) ^ 2 * ((‖∑ t ∈ T, chi N (-z) t‖ : ℝ) : ℂ) ^ 2 := by
            rw [← norm_sq_sum_chi_eq]
      _ = (S.card : ℂ) ^ 2 * ((‖∑ t ∈ T, chi N z t‖ : ℝ) : ℂ) ^ 2 := by
            rw [hnorm]
  rw [hLHS, hRHS] at hsum
  have hcardC : (N : ℂ) = (S.card : ℂ) * (T.card : ℂ) := by exact_mod_cast hcard.symm
  rw [hcardC] at hsum
  have hS0 : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  push_cast
  apply mul_left_cancel₀ hS0
  linear_combination -hsum

lemma two_le_card_of_isPrimitive {N : ℕ} (hN : 2 ≤ N) {S : Finset (ZMod N)}
    (hS : IsPrimitive S) : 2 ≤ S.card := by
  have hbot_ne_top : (⊥ : AddSubgroup (ZMod N)) ≠ ⊤ := by
    intro hEq
    have hmem : (1 : ZMod N) ∈ (⊥ : AddSubgroup (ZMod N)) := by
      rw [hEq]
      trivial
    have h10 : (1 : ZMod N) = 0 := AddSubgroup.mem_bot.mp hmem
    have hN1 : N = 1 := ZMod.one_eq_zero_iff.mp h10
    omega
  by_contra hlt
  have hle : S.card = 0 ∨ S.card = 1 := by omega
  rcases hle with h0 | h1
  · rw [Finset.card_eq_zero] at h0
    subst h0
    exact hS.1 ⊥ hbot_ne_top 0 (fun _ hs => (Finset.notMem_empty _ hs).elim)
  · obtain ⟨g, rfl⟩ := Finset.card_eq_one.mp h1
    refine hS.1 ⊥ hbot_ne_top g (fun s hs => ?_)
    rw [Finset.mem_singleton.mp hs, sub_self]
    exact AddSubgroup.zero_mem _

end CharacterTheory

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1804_06328.main := by
  intro h1 h2 N _ S T hdual hS hT
  by_cases hN1 : N = 1
  · exact Or.inl hN1
  have hN2 : 2 ≤ N := by
    have hpos := NeZero.pos N
    omega
  have hSc : 2 ≤ S.card := two_le_card_of_isPrimitive hN2 hS
  have hTc : 2 ≤ T.card := two_le_card_of_isPrimitive hN2 hT
  have hmul : S.card * T.card = N := card_mul_card_eq hdual
  by_cases hN4 : N = 4
  · refine Or.inr ⟨hN4, ?_, ?_⟩ <;> nlinarith
  by_cases hPrime : N.Prime
  · exfalso
    rcases hPrime.eq_one_or_self_of_dvd S.card ⟨T.card, hmul.symm⟩ with hS1 | hSN
    · omega
    · have hT1 : T.card = 1 := by nlinarith
      omega
  by_cases hSemi : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ N = p * q
  · exfalso
    obtain ⟨p, q, hp, hq, hpq, rfl⟩ := hSemi
    exact h1 p q hp hq hpq S T hdual hS hT
  · exact False.elim (h2 N hN1 hN4 hPrime hSemi S T hdual hS hT)

end OMA.R_arxiv_1804_06328_R1
