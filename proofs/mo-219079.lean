import OMAStatements.S_mo_219079
open Polynomial

/-!
# Proof of mo-219079

1. **Positive part**: Direct application of Nakayama's lemma
   (`Submodule.le_of_le_smul_of_le_jacobson_bot`) to `N' = m ^ N` and `N = J`.
2. **Counterexample**: Let `A := AddMonoidAlgebra ℚ NNRat` (`ℚ[x^q : q ∈ ℚ_{≥ 0}]`),
   `B := Polynomial A` (`A[t]`), `P := RingHom.ker evB` where `evB` evaluates at `t = 0` and
   `x^q = 0` for `q > 0`, and `R := Localization.AtPrime P`.
   - Every `x^q` (`q > 0`) satisfies `x^q = (x^{q/k})^k ∈ m^k` for all `k ≥ 1`, so
     `x^1 ∈ ⨅ k, m^k` (`m^∞ ≠ ⊥`).
   - Modulo `m^∞`, every element of `P` is divisible by `t`, giving
     `m^N ≤ Ideal.span {t^N} ⊔ m^∞`.
   - Taking `J := Ideal.span {t^N}` (`N ≥ 1`), we have `m^N ≤ J ⊔ m^k` for all `k`, while
     evaluating at `t = 0` shows `x^1 ∉ J`.
   - Evaluating `x^q ↦ 0` (`q > 0`) maps `B →+* ℚ[t]` sending `P` into `(t)`, proving
     `t^k ∉ m^(k+1)` and hence `m^(k+1) < m^k`.
-/

namespace MO219079

noncomputable section

abbrev A := AddMonoidAlgebra ℚ NNRat
abbrev B := Polynomial A

private def evA : A →+* ℚ where
  toFun f := f.coeff 0
  map_one' := by simp
  map_mul' f g := by
    classical
    rw [AddMonoidAlgebra.coeff_mul]
    rw [Finsupp.sum_eq_single (0 : NNRat)]
    · rw [Finsupp.sum_eq_single (0 : NNRat)]
      · simp
      · intro m₂ _ hm₂
        simp [hm₂]
      · simp
    · intro m₁ _ hm₁
      rw [Finsupp.sum, Finset.sum_eq_zero]
      intro m₂ _
      have hne : m₁ + m₂ ≠ 0 := fun h => hm₁ (add_eq_zero.mp h).1
      simp [hne]
    · simp
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma evA_apply (a : A) : evA a = a.coeff 0 := rfl

private def evB : B →+* ℚ := evA.comp constantCoeff

private lemma evB_apply (b : B) : evB b = (b.coeff 0).coeff 0 := rfl

private def P : Ideal B := RingHom.ker evB

private instance : P.IsPrime := RingHom.ker_isPrime evB

abbrev R := Localization.AtPrime P

private lemma t_mem_max : algebraMap B R X ∈ IsLocalRing.maximalIdeal R := by
  rw [← Localization.AtPrime.map_eq_maximalIdeal]
  refine Ideal.mem_map_of_mem _ ?_
  simp [P, evB_apply]

private lemma x_mem_max {q : NNRat} (hq : 0 < q) :
    algebraMap B R (C (AddMonoidAlgebra.single q 1)) ∈ IsLocalRing.maximalIdeal R := by
  rw [← Localization.AtPrime.map_eq_maximalIdeal]
  refine Ideal.mem_map_of_mem _ ?_
  simp [P, evB_apply, hq.ne']

private lemma x_mem_pow {q : NNRat} (hq : 0 < q) (k : ℕ) :
    algebraMap B R (C (AddMonoidAlgebra.single q 1)) ∈
      IsLocalRing.maximalIdeal R ^ k := by
  cases k with
  | zero => simp
  | succ k =>
    have hq' : 0 < q / ((k + 1 : ℕ) : NNRat) := div_pos hq (Nat.cast_pos.mpr (Nat.succ_pos k))
    have hpow : (algebraMap B R (C (AddMonoidAlgebra.single (q / ((k + 1 : ℕ) : NNRat)) 1))) ^ (k + 1) =
        algebraMap B R (C (AddMonoidAlgebra.single q 1)) := by
      rw [← map_pow, ← C_pow]
      congr 2
      rw [AddMonoidAlgebra.single_pow, one_pow, nsmul_eq_mul, mul_div_cancel₀]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    rw [← hpow]
    exact Ideal.pow_mem_pow (x_mem_max hq') (k + 1)

private lemma x_one_mem_inf :
    algebraMap B R (C (AddMonoidAlgebra.single 1 1)) ∈
      ⨅ k : ℕ, IsLocalRing.maximalIdeal R ^ k :=
  Ideal.mem_iInf.mpr fun k => x_mem_pow zero_lt_one k

private lemma max_le_span_t_sup_inf :
    IsLocalRing.maximalIdeal R ≤
      Ideal.span {algebraMap B R X} ⊔ ⨅ k : ℕ, IsLocalRing.maximalIdeal R ^ k := by
  rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap]
  intro b hb
  rw [Ideal.mem_comap]
  have hdecomp : b = X * b.divX + C (b.coeff 0) :=
    (X_mul_divX_add b).symm
  rw [hdecomp, map_add, map_mul]
  refine Ideal.add_mem _ (Ideal.mem_sup_left ?_) (Ideal.mem_sup_right ?_)
  · exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  · have hb0 : (b.coeff 0).coeff 0 = 0 := by simpa [P, evB_apply] using hb
    have hcoeff : b.coeff 0 = ∑ q ∈ (b.coeff 0).coeff.support,
        AddMonoidAlgebra.single q ((b.coeff 0).coeff q) := by
      have hs := (Finsupp.sum_single (b.coeff 0).coeff).symm
      rw [Finsupp.sum] at hs
      apply AddMonoidAlgebra.coeff_injective
      rw [AddMonoidAlgebra.coeff_sum]
      simpa only [AddMonoidAlgebra.coeff_single] using hs
    have hc : C (b.coeff 0) = ∑ q ∈ (b.coeff 0).coeff.support,
        C (AddMonoidAlgebra.single q 1) *
          C (AddMonoidAlgebra.single 0 ((b.coeff 0).coeff q)) := by
      nth_rw 1 [hcoeff]
      rw [map_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← C_mul, AddMonoidAlgebra.single_mul_single, add_zero, one_mul]
    rw [hc, map_sum]
    refine Ideal.sum_mem _ fun q hq => ?_
    rw [map_mul]
    refine Ideal.mul_mem_right _ _ (Ideal.mem_iInf.mpr fun k => ?_)
    rw [Localization.AtPrime.map_eq_maximalIdeal]
    have hq0 : q ≠ 0 := by
      intro h0
      subst h0
      exact Finsupp.mem_support_iff.mp hq hb0
    exact x_mem_pow (pos_iff_ne_zero.mpr hq0) k

private lemma max_pow_le_span_t_pow_sup_inf (N : ℕ) :
    IsLocalRing.maximalIdeal R ^ N ≤
      Ideal.span {algebraMap B R X ^ N} ⊔ ⨅ k : ℕ, IsLocalRing.maximalIdeal R ^ k := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ, pow_succ]
    refine (Ideal.mul_mono ih max_le_span_t_sup_inf).trans ?_
    rw [Ideal.mul_le]
    intro a ha b hb
    rcases Submodule.mem_sup.mp ha with ⟨a1, ha1, a2, ha2, rfl⟩
    rcases Submodule.mem_sup.mp hb with ⟨b1, hb1, b2, hb2, rfl⟩
    rw [add_mul, mul_add, mul_add]
    refine Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) (Ideal.add_mem _ ?_ ?_)
    · refine Ideal.mem_sup_left ?_
      rw [Ideal.mem_span_singleton] at ha1 hb1 ⊢
      rcases ha1 with ⟨r1, rfl⟩
      rcases hb1 with ⟨r2, rfl⟩
      exact ⟨r1 * r2, by ring⟩
    · exact Ideal.mem_sup_right (Ideal.mul_mem_left _ _ hb2)
    · exact Ideal.mem_sup_right (Ideal.mul_mem_right _ _ ha2)
    · exact Ideal.mem_sup_right (Ideal.mul_mem_left _ _ hb2)

end

end MO219079

open MO219079 in
theorem OMA.solution : type_of% @OMA.S_mo_219079.main := by
  refine ⟨?_, ?_⟩
  · intro R _ _ N J hFG hle
    refine Submodule.le_of_le_smul_of_le_jacobson_bot hFG (IsLocalRing.maximalIdeal_le_jacobson _) ?_
    rwa [smul_eq_mul, ← pow_succ']
  · refine ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_, ?_⟩
    · intro hbot
      have hx := x_one_mem_inf
      rw [hbot, Submodule.mem_bot] at hx
      have hinj : Function.Injective (algebraMap B R) :=
        IsLocalization.injective R P.primeCompl_le_nonZeroDivisors
      have hx0 : C (AddMonoidAlgebra.single (1 : NNRat) (1 : ℚ)) = 0 := by
        apply hinj
        rw [hx, map_zero]
      have h1 : (AddMonoidAlgebra.single (1 : NNRat) (1 : ℚ)).coeff 1 = 0 := by
        have := congrArg (fun p => (coeff p 0).coeff 1) hx0
        simp at this
      simp at h1
    · intro k
      refine lt_of_le_of_ne (Ideal.pow_le_pow_right (Nat.le_succ k)) ?_
      intro heq
      have hmem : algebraMap B R (X ^ k) ∈ IsLocalRing.maximalIdeal R ^ (k + 1) := by
        rw [heq, map_pow]
        exact Ideal.pow_mem_pow t_mem_max k
      rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow,
        IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl R] at hmem
      rcases hmem with ⟨s, hs, hsx⟩
      let ψ : B →+* Polynomial ℚ := mapRingHom evA
      have hψP : P ≤ Ideal.comap ψ (Ideal.span {X}) := by
        intro u hu
        rw [Ideal.mem_comap, Ideal.mem_span_singleton, X_dvd_iff]
        simpa [ψ, P, evB_apply, evA_apply] using hu
      have hψpow : P ^ (k + 1) ≤ Ideal.comap ψ (Ideal.span {X ^ (k + 1)}) := by
        have h1 : (P.map ψ) ^ (k + 1) ≤ (Ideal.span {X}) ^ (k + 1) :=
          Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr hψP) (k + 1)
        rw [← Ideal.map_pow, Ideal.span_singleton_pow, Ideal.map_le_iff_le_comap] at h1
        exact h1
      have hdiv : X ^ (k + 1) ∣ ψ (s * (X : B) ^ k) := by
        simpa [Ideal.mem_comap, Ideal.mem_span_singleton] using hψpow hsx
      rw [map_mul, map_pow, show ψ X = X from map_X evA] at hdiv
      have hdiv1 : X ∣ ψ s := by
        rw [pow_succ'] at hdiv
        exact (mul_dvd_mul_iff_right (pow_ne_zero k X_ne_zero)).mp hdiv
      rw [X_dvd_iff] at hdiv1
      apply hs
      change evB s = 0
      rw [evB_apply]
      simpa [ψ, evA_apply] using hdiv1
    · intro N hN
      refine ⟨Ideal.span {algebraMap B R X ^ N}, ?_, ?_⟩
      · intro k
        refine (max_pow_le_span_t_pow_sup_inf N).trans ?_
        exact sup_le_sup_left (iInf_le _ k) _
      · intro hle
        have hx := hle x_one_mem_inf
        rw [Ideal.mem_span_singleton] at hx
        rcases hx with ⟨r, hr⟩
        rcases IsLocalization.surj P.primeCompl r with ⟨⟨a, s⟩, has⟩
        have heqR : algebraMap B R (C (AddMonoidAlgebra.single 1 1) * s.1) =
            algebraMap B R (a * X ^ N) := by
          calc algebraMap B R (C (AddMonoidAlgebra.single 1 1) * s.1)
              = algebraMap B R (C (AddMonoidAlgebra.single 1 1)) * algebraMap B R s.1 := map_mul _ _ _
            _ = (algebraMap B R X ^ N * r) * algebraMap B R s.1 := by rw [hr]
            _ = algebraMap B R X ^ N * (r * algebraMap B R s.1) := by ring
            _ = algebraMap B R X ^ N * algebraMap B R a := by rw [has]
            _ = algebraMap B R (a * X ^ N) := by rw [map_mul, map_pow]; ring
        have hinj : Function.Injective (algebraMap B R) :=
          IsLocalization.injective R P.primeCompl_le_nonZeroDivisors
        have heqB := hinj heqR
        have hev := congrArg constantCoeff heqB
        have hN0 : N ≠ 0 := by omega
        simp only [map_mul, map_pow, constantCoeff_apply,
          coeff_C_zero, coeff_X_zero, zero_pow hN0, mul_zero] at hev
        rcases mul_eq_zero.mp hev with h1 | hs0
        · have hc : (AddMonoidAlgebra.single (1 : NNRat) (1 : ℚ)).coeff 1 = 0 := by rw [h1]; rfl
          simp at hc
        · apply s.2
          change evB s.1 = 0
          rw [evB, RingHom.comp_apply, constantCoeff_apply, hs0, map_zero]
