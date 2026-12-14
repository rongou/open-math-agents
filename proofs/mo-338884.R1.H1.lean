import OMAReductions.R_mo_338884_R1
import Mathlib

-- Credit: @longvvy
-- The Lindemann argument below is adapted from the merged proof mo-344265.R1.H1.
-- It uses Galois-invariant subset sums and Mathlib's exponential approximation.

open Polynomial

namespace PiTr

section Galois

variable (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] [IsGalois ℚ K]

lemma rat_of_fixed (x : K) (h : ∀ σ : K ≃ₐ[ℚ] K, σ x = x) : ∃ q : ℚ, (x : ℂ) = q := by
  have hb := (IsGalois.mem_bot_iff_fixed x).mpr h
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.1 hb
  refine ⟨q, ?_⟩
  rw [← hq]
  rfl

variable (R : Finset K) (hR : ∀ σ : K ≃ₐ[ℚ] K, ∀ x ∈ R, σ x ∈ R)
include hR

lemma image_eq (σ : K ≃ₐ[ℚ] K) : R.image σ = R := by
  classical
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    exact hR σ x hx
  · rw [Finset.card_image_of_injective _ σ.injective]

/-- multiset of nonzero subset sums -/
noncomputable def MK : Multiset K :=
  ((R.powerset.filter (fun S => ∑ x ∈ S, x ≠ 0)).val.map (fun S => ∑ x ∈ S, x))

lemma MK_inv (σ : K ≃ₐ[ℚ] K) : (MK K R).map σ = MK K R := by
  classical
  set F := R.powerset.filter (fun S => ∑ x ∈ S, x ≠ 0) with hF
  have hinj : Function.Injective (fun S : Finset K => S.image σ) :=
    Finset.image_injective σ.injective
  have hFF : F.image (fun S : Finset K => S.image σ) = F := by
    apply Finset.eq_of_subset_of_card_le
    · intro T hT
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hT
      rw [hF, Finset.mem_filter, Finset.mem_powerset] at hS ⊢
      refine ⟨?_, ?_⟩
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        exact hR σ x (hS.1 hx)
      · rw [Finset.sum_image (fun a _ b _ h => σ.injective h), ← map_sum]
        intro h0
        apply hS.2
        exact σ.injective (by rw [h0, map_zero])
    · rw [Finset.card_image_of_injective _ hinj]
  unfold MK
  rw [← hF, Multiset.map_map]
  conv_rhs => rw [← hFF]
  rw [Finset.image_val_of_injOn (fun a _ b _ h => hinj h), Multiset.map_map]
  apply Multiset.map_congr rfl
  intro S _
  simp only [Function.comp_apply]
  rw [Finset.sum_image (fun a _ b _ h => σ.injective h), map_sum]

lemma coeff_rat (n : ℕ) :
    ∃ q : ℚ, (((MK K R).map (fun s => X - C s)).prod.coeff n : ℂ) = q := by
  apply rat_of_fixed
  intro σ
  have h1 : (((MK K R).map (fun s => X - C s)).prod).map (σ : K →+* K) =
      ((MK K R).map (fun s => X - C s)).prod := by
    rw [Polynomial.map_multiset_prod, Multiset.map_map]
    conv_rhs => rw [← MK_inv K R hR σ, Multiset.map_map]
    apply congrArg
    apply Multiset.map_congr rfl
    intro s _
    simp
  have h2 := congrArg (fun P => P.coeff n) h1
  simpa [Polynomial.coeff_map] using h2

lemma sum_rat (h : ℤ[X]) :
    ∃ q : ℚ, (((MK K R).map (fun s => aeval s h)).sum : ℂ) = q := by
  apply rat_of_fixed
  intro σ
  rw [map_multiset_sum, Multiset.map_map]
  conv_rhs => rw [← MK_inv K R hR σ, Multiset.map_map]
  apply congrArg
  apply Multiset.map_congr rfl
  intro s _
  simp only [Function.comp_apply]
  exact (Polynomial.aeval_algHom_apply ((σ : K →ₐ[ℚ] K).restrictScalars ℤ) s h).symm

end Galois

lemma int_of_rat_integral (c : ℂ) (q : ℚ) (hq : c = q) (hi : IsIntegral ℤ c) :
    ∃ z : ℤ, c = z := by
  subst hq
  have h1 : IsIntegral ℤ q := by
    have := (isIntegral_algebraMap_iff (R := ℤ) (A := ℚ) (B := ℂ)
      (algebraMap ℚ ℂ).injective (x := q)).1
    exact this hi
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 h1
  exact ⟨y, by rw [← hy]; simp⟩

lemma norm_sum_le (M : Multiset ℂ) (g : ℂ → ℂ) (b : ℝ) (h : ∀ r ∈ M, ‖g r‖ ≤ b) :
    ‖(M.map g).sum‖ ≤ M.card * b := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    have h1 := h a (Multiset.mem_cons_self a M)
    have h2 := ih (fun r hr => h r (Multiset.mem_cons_of_mem hr))
    calc ‖g a + (M.map g).sum‖ ≤ ‖g a‖ + ‖(M.map g).sum‖ := norm_add_le _ _
      _ ≤ b + M.card * b := add_le_add h1 h2
      _ = ((M.card + 1 : ℕ) : ℝ) * b := by push_cast; ring

lemma prod_integral (N : ℂ) (hN : IsIntegral ℤ N) (M : Multiset ℂ)
    (h : ∀ r ∈ M, IsIntegral ℤ (N * r)) :
    (M.map (fun r => C N * X - C (N * r))).prod ∈
      Polynomial.liftsRing (algebraMap (integralClosure ℤ ℂ) ℂ) := by
  apply Subring.multiset_prod_mem
  intro P hP
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hP
  apply Subring.sub_mem
  · apply Subring.mul_mem
    · rw [← Polynomial.lifts_iff_liftsRing]
      exact (Polynomial.lifts_iff_coeff_lifts _).2 (fun n => by
          rw [Polynomial.coeff_C]
          split_ifs
          · exact ⟨⟨N, hN⟩, rfl⟩
          · exact ⟨0, by simp⟩)
    · rw [← Polynomial.lifts_iff_liftsRing]
      exact Polynomial.X_mem_lifts _
  · rw [← Polynomial.lifts_iff_liftsRing]
    exact (Polynomial.lifts_iff_coeff_lifts _).2 (fun n => by
      rw [Polynomial.coeff_C]
      split_ifs
      · exact ⟨⟨N * r, h r hr⟩, rfl⟩
      · exact ⟨0, by simp⟩)

theorem key (M : Multiset ℂ) (k : ℕ) (hk : 0 < k) (N : ℤ) (hN : N ≠ 0)
    (hM0 : ∀ r ∈ M, r ≠ 0)
    (hint : ∀ r ∈ M, IsIntegral ℤ ((N : ℂ) * r))
    (hcoeff : ∀ n, ∃ q : ℚ, ((M.map (fun r => X - C r)).prod.coeff n) = (q : ℂ))
    (hsum : ∀ h : ℤ[X], ∃ q : ℚ, (M.map (fun r => aeval r h)).sum = q)
    (hexp : (M.map Complex.exp).sum = -k) : False := by
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  set Fp : ℂ[X] := (M.map (fun r => C (N : ℂ) * X - C ((N : ℂ) * r))).prod with hFp
  have hFp2 : Fp = C ((N : ℂ) ^ M.card) * (M.map (fun r => X - C r)).prod := by
    rw [hFp]
    have : (M.map (fun r => C (N : ℂ) * X - C ((N : ℂ) * r))) =
        M.map (fun r => C (N : ℂ) * (X - C r)) := by
      apply Multiset.map_congr rfl
      intro r _
      rw [mul_sub, C_mul]
    rw [this, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, C_pow]
  have hlift : Fp ∈ Polynomial.lifts (Int.castRingHom ℂ) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    have hI : IsIntegral ℤ (Fp.coeff n) := by
      have := prod_integral (N : ℂ) (by
        have : IsIntegral ℤ (algebraMap ℤ ℂ N) := isIntegral_algebraMap
        simpa using this) M hint
      rw [← Polynomial.lifts_iff_liftsRing, Polynomial.lifts_iff_coeff_lifts] at this
      obtain ⟨y, hy⟩ := this n
      rw [← hFp] at hy
      rw [← hy]
      exact y.2
    obtain ⟨q, hq⟩ := hcoeff n
    have hQ : Fp.coeff n = ((N ^ M.card : ℤ) * q : ℚ) := by
      rw [hFp2, coeff_C_mul, hq]
      push_cast
      ring
    obtain ⟨z, hz⟩ := int_of_rat_integral _ _ hQ hI
    exact ⟨z, by rw [hz]; simp⟩
  obtain ⟨f, hf⟩ := hlift
  change f.map (Int.castRingHom ℂ) = Fp at hf
  have hroots : f.aroots ℂ = M := by
    rw [Polynomial.aroots_def, algebraMap_int_eq, hf, hFp2, roots_C_mul _ (pow_ne_zero _ hNc),
      roots_multiset_prod_X_sub_C]
  have hf0 : f.eval 0 ≠ 0 := by
    intro h0
    have h1 : (Fp).eval 0 = 0 := by
      rw [← hf, eval_zero_map, h0, map_zero]
    rw [hFp, eval_multiset_prod, Multiset.prod_eq_zero_iff] at h1
    obtain ⟨P, hP, hP0⟩ := Multiset.mem_map.1 h1
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hP
    simp at hP0
    rcases hP0 with h | h
    · exact hN h
    · exact hM0 r hr h
  obtain ⟨c, hc⟩ := LindemannWeierstrass.exp_polynomial_approx f hf0
  set d := f.natDegree with hd
  set m := M.card with hm
  set C0 : ℝ := |(N : ℝ)| ^ d * |c| with hC0
  have hC0nn : 0 ≤ C0 := by positivity
  have hlim := FloorSemiring.tendsto_pow_div_factorial_atTop C0
  have hev : ∀ᶠ j in Filter.atTop, C0 ^ j / (j.factorial : ℝ) < 1 / (m * C0 + 1) :=
    hlim.eventually (gt_mem_nhds (by positivity))
  obtain ⟨L, hL⟩ := Filter.eventually_atTop.1 hev
  obtain ⟨p, hpge, hpp⟩ := Nat.exists_infinite_primes (L + k + N.natAbs + (eval 0 f).natAbs + 2)
  obtain ⟨n, hn, gp, hgp, hbound⟩ := hc p (by omega) hpp
  set D := p * d - 1 with hD
  obtain ⟨q, hq⟩ := hsum gp
  have hTint : IsIntegral ℤ ((N : ℂ) ^ D * (M.map (fun r => aeval r gp)).sum) := by
    rw [← Multiset.sum_map_mul_left]
    apply IsIntegral.multiset_sum
    intro x hx
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
    rw [aeval_eq_sum_range' (n := D + 1) (by omega) r, Finset.mul_sum]
    apply IsIntegral.sum
    intro j hj
    have hjD : j ≤ D := by simp at hj; omega
    have h1 : (N : ℂ) ^ D * (gp.coeff j • r ^ j) =
        ((gp.coeff j * N ^ (D - j) : ℤ) : ℂ) * ((N : ℂ) * r) ^ j := by
      rw [zsmul_eq_mul, mul_pow]
      push_cast
      rw [show (N : ℂ) ^ D = N ^ (D - j) * N ^ j by rw [← pow_add]; congr 1; omega]
      ring
    rw [h1]
    have h2 : IsIntegral ℤ (((gp.coeff j * N ^ (D - j) : ℤ) : ℂ)) := by
      have := isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (gp.coeff j * N ^ (D - j) : ℤ))
      simpa using this
    exact h2.mul ((hint r hr).pow j)
  obtain ⟨t, ht⟩ := int_of_rat_integral _ (((N ^ D : ℤ) : ℚ) * q)
    (by rw [hq]; push_cast; ring) hTint
  have herr : ‖(M.map (fun r => n • Complex.exp r - p • aeval r gp)).sum‖ ≤
      m * (c ^ p / ((p - 1).factorial : ℝ)) :=
    norm_sum_le M _ _ (fun r hr => hbound (by rw [hroots]; exact hr))
  have hident : (M.map (fun r => n • Complex.exp r - p • aeval r gp)).sum =
      -((n : ℂ) * k) - p * (M.map (fun r => aeval r gp)).sum := by
    simp_rw [zsmul_eq_mul, nsmul_eq_mul]
    rw [Multiset.sum_map_sub, Multiset.sum_map_mul_left, Multiset.sum_map_mul_left, hexp]
    ring
  set Z : ℤ := n * k * N ^ D + p * t with hZ
  have hZc : (Z : ℂ) = -((N : ℂ) ^ D *
      (M.map (fun r => n • Complex.exp r - p • aeval r gp)).sum) := by
    rw [hident, hZ]
    push_cast
    rw [← ht]
    ring
  have hZ0 : Z ≠ 0 := by
    intro hZ0
    have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpp
    have hdvd : (p : ℤ) ∣ n * k * N ^ D := by
      have : n * k * N ^ D = -(p * t) := by omega
      rw [this]
      exact (dvd_neg).2 (dvd_mul_right _ _)
    rcases hp'.dvd_or_dvd hdvd with h | h
    · rcases hp'.dvd_or_dvd h with h | h
      · exact hn h
      · have := Nat.le_of_dvd hk (Int.natCast_dvd_natCast.1 h)
        omega
    · have h3 := hp'.dvd_of_dvd_pow h
      have h4 := Int.natAbs_dvd_natAbs.2 h3
      simp at h4
      have := Nat.le_of_dvd (Int.natAbs_pos.2 hN) h4
      omega
  have hZ1 : (1 : ℝ) ≤ ‖(Z : ℂ)‖ := by
    rw [Complex.norm_intCast]
    have : (1 : ℤ) ≤ |Z| := Int.one_le_abs hZ0
    exact_mod_cast this
  rw [hZc, norm_neg, norm_mul, norm_pow, Complex.norm_intCast] at hZ1
  have hN1 : (1 : ℝ) ≤ |(N : ℝ)| := by
    have : (1 : ℤ) ≤ |N| := Int.one_le_abs hN
    exact_mod_cast this
  have hfac : (0 : ℝ) < ((p - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hcp : c ^ p ≤ |c| ^ p := by
    rw [← abs_pow]; exact le_abs_self _
  have hND : |(N : ℝ)| ^ D ≤ |(N : ℝ)| ^ (p * d) := pow_le_pow_right₀ hN1 (by omega)
  have hmain : (1 : ℝ) ≤ m * (C0 * (C0 ^ (p - 1) / ((p - 1).factorial : ℝ))) := by
    have hp1 : p = (p - 1) + 1 := by omega
    have e1 : m * (C0 * (C0 ^ (p - 1) / ((p - 1).factorial : ℝ))) =
        |(N : ℝ)| ^ (p * d) * (m * (|c| ^ p / ((p - 1).factorial : ℝ))) := by
      obtain ⟨j, hj⟩ : ∃ j, p = j + 1 := ⟨p - 1, by omega⟩
      rw [hC0, hj, Nat.add_sub_cancel, mul_comm (j + 1) d, pow_mul]
      ring
    rw [e1]
    calc (1 : ℝ) ≤ _ := hZ1
      _ ≤ |(N : ℝ)| ^ D * (m * (|c| ^ p / ((p - 1).factorial : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine herr.trans ?_
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact div_le_div_of_nonneg_right hcp hfac.le
      _ ≤ |(N : ℝ)| ^ (p * d) * (m * (|c| ^ p / ((p - 1).factorial : ℝ))) := by
          apply mul_le_mul_of_nonneg_right hND
          positivity
  have hLp := hL (p - 1) (by omega)
  have hlt : m * (C0 * (C0 ^ (p - 1) / ((p - 1).factorial : ℝ))) < 1 := by
    have hpos : (0 : ℝ) < m * C0 + 1 := by positivity
    calc m * (C0 * (C0 ^ (p - 1) / ((p - 1).factorial : ℝ)))
        = (m * C0) * (C0 ^ (p - 1) / ((p - 1).factorial : ℝ)) := by ring
      _ ≤ (m * C0) * (1 / (m * C0 + 1)) :=
          mul_le_mul_of_nonneg_left hLp.le (by positivity)
      _ < 1 := by
          rw [mul_one_div, div_lt_one hpos]
          linarith
  linarith


theorem pi_transcendental : Transcendental ℚ ((Real.pi : ℝ) : ℂ) := by
  intro hpi
  classical
  set α : ℂ := (Real.pi : ℂ) * Complex.I with hα
  have hIalg : IsAlgebraic ℚ Complex.I :=
    (Complex.isIntegral_int_I.tower_top (A := ℚ)).isAlgebraic
  have hαalg : IsAlgebraic ℚ α := hpi.mul hIalg
  have hαint : IsIntegral ℚ α := hαalg.isIntegral
  set P := minpoly ℚ α with hPdef
  have hP0 : P ≠ 0 := minpoly.ne_zero hαint
  have hsep : P.Separable := (minpoly.irreducible hαint).separable
  set K := IntermediateField.adjoin ℚ (P.rootSet ℂ) with hK
  have hspl : P.IsSplittingField ℚ K :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have : FiniteDimensional ℚ K := IsSplittingField.finiteDimensional K P
  have : IsGalois ℚ K := IsGalois.of_separable_splitting_field hsep
  set R : Finset K := (P.aroots K).toFinset with hRdef
  have hR : ∀ σ : K ≃ₐ[ℚ] K, ∀ x ∈ R, σ x ∈ R := by
    intro σ x hx
    rw [Multiset.mem_toFinset, mem_aroots] at hx ⊢
    refine ⟨hx.1, ?_⟩
    rw [show σ x = (σ : K →ₐ[ℚ] K) x from rfl, Polynomial.aeval_algHom_apply, hx.2, map_zero]
  have hαK : α ∈ K := IntermediateField.subset_adjoin _ _ (by
    rw [mem_rootSet]; exact ⟨hP0, minpoly.aeval ℚ α⟩)
  set α' : K := ⟨α, hαK⟩ with hα'
  have hcoe : ∀ (x : K) (Q : ℚ[X]), ((aeval x Q : K) : ℂ) = aeval (x : ℂ) Q := by
    intro x Q
    exact (aeval_algebraMap_apply ℂ x Q).symm
  have hα'R : α' ∈ R := by
    rw [Multiset.mem_toFinset, mem_aroots]
    refine ⟨hP0, ?_⟩
    apply Subtype.val_injective
    rw [hcoe]
    exact minpoly.aeval ℚ α
  have hxalg : ∀ x : K, x ∈ R → IsAlgebraic ℤ (x : ℂ) := by
    intro x hx
    apply (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).mpr
    refine ⟨P, hP0, ?_⟩
    rw [← hcoe]
    rw [Multiset.mem_toFinset, mem_aroots] at hx
    rw [hx.2]
    rfl
  have hy : ∀ x : K, ∃ y : ℤ, y ≠ 0 ∧ (x ∈ R → IsIntegral ℤ ((y : ℂ) * x)) := by
    intro x
    by_cases hx : x ∈ R
    · obtain ⟨y, hy0, hyi⟩ := (hxalg x hx).exists_integral_multiple
      exact ⟨y, hy0, fun _ => by simpa [zsmul_eq_mul] using hyi⟩
    · exact ⟨1, one_ne_zero, fun h => absurd h hx⟩
  choose y hy0 hyi using hy
  set N : ℤ := ∏ x ∈ R, y x with hN
  have hN0 : N ≠ 0 := Finset.prod_ne_zero_iff.2 (fun x _ => hy0 x)
  have hintN : IsIntegral ℤ (N : ℂ) := by
    have := isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := N)
    simpa using this
  have hNx : ∀ x ∈ R, IsIntegral ℤ ((N : ℂ) * x) := by
    intro x hx
    rw [hN, ← Finset.mul_prod_erase R y hx]
    push_cast
    rw [mul_comm (y x : ℂ), mul_assoc]
    have h1 : IsIntegral ℤ ((∏ i ∈ R.erase x, y i : ℤ) : ℂ) := by
      have := isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := ∏ i ∈ R.erase x, y i)
      simpa using this
    push_cast at h1
    exact h1.mul (hyi x hx)
  set F := R.powerset.filter (fun S => ∑ x ∈ S, x ≠ 0) with hF
  set M : Multiset ℂ := (MK K R).map (fun s : K => (s : ℂ)) with hM
  set k := (R.powerset.filter (fun S => ¬ (∑ x ∈ S, x ≠ 0))).card with hk
  have hkpos : 0 < k := by
    rw [hk]
    apply Finset.card_pos.2
    refine ⟨∅, ?_⟩
    simp
  have hM0 : ∀ r ∈ M, r ≠ 0 := by
    intro r hr
    rw [hM, MK, Multiset.map_map] at hr
    obtain ⟨S, hS, rfl⟩ := Multiset.mem_map.1 hr
    have hS' := (Finset.mem_filter.1 hS).2
    intro h0
    apply hS'
    exact Subtype.val_injective (by simpa using h0)
  have hint : ∀ r ∈ M, IsIntegral ℤ ((N : ℂ) * r) := by
    intro r hr
    rw [hM, MK, Multiset.map_map] at hr
    obtain ⟨S, hS, rfl⟩ := Multiset.mem_map.1 hr
    have hS' := Finset.mem_powerset.1 (Finset.mem_filter.1 hS).1
    simp only [Function.comp_apply]
    rw [AddSubmonoidClass.coe_finsetSum, Finset.mul_sum]
    apply IsIntegral.sum
    intro x hx
    exact hNx x (hS' hx)
  have hcoeff : ∀ n, ∃ q : ℚ, ((M.map (fun r => X - C r)).prod.coeff n) = (q : ℂ) := by
    intro n
    obtain ⟨q, hq⟩ := coeff_rat K R hR n
    refine ⟨q, ?_⟩
    rw [← hq]
    have : (M.map (fun r => X - C r)).prod =
        ((MK K R).map (fun s => X - C s)).prod.map (algebraMap K ℂ) := by
      rw [Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
      apply congrArg
      apply Multiset.map_congr rfl
      intro s _
      simp
    rw [this, coeff_map]
    rfl
  have hsum : ∀ h : ℤ[X], ∃ q : ℚ, (M.map (fun r => aeval r h)).sum = q := by
    intro h
    obtain ⟨q, hq⟩ := sum_rat K R hR h
    refine ⟨q, ?_⟩
    rw [← hq]
    have : ((((MK K R).map (fun s => aeval s h)).sum : K) : ℂ) =
        algebraMap K ℂ (((MK K R).map (fun s => aeval s h)).sum) := rfl
    rw [this, map_multiset_sum, Multiset.map_map, Multiset.map_map]
    apply congrArg
    apply Multiset.map_congr rfl
    intro s _
    simp only [Function.comp_apply]
    exact (aeval_algebraMap_apply ℂ s h)
  have hexp : (M.map Complex.exp).sum = -k := by
    have h0 : ∏ x ∈ R, (1 + Complex.exp (x : ℂ)) = 0 := by
      apply Finset.prod_eq_zero hα'R
      rw [hα']
      simp only
      rw [hα, Complex.exp_pi_mul_I]
      ring
    rw [Finset.prod_one_add] at h0
    have h1 : ∀ S ∈ R.powerset, ∏ x ∈ S, Complex.exp (x : ℂ) =
        Complex.exp ((∑ x ∈ S, x : K) : ℂ) := by
      intro S _
      rw [← Complex.exp_sum, AddSubmonoidClass.coe_finsetSum]
    rw [Finset.sum_congr rfl h1,
      ← Finset.sum_filter_add_sum_filter_not R.powerset (fun S => ∑ x ∈ S, x ≠ 0)] at h0
    have h2 : ∑ S ∈ R.powerset.filter (fun S => ¬ (∑ x ∈ S, x ≠ 0)),
        Complex.exp ((∑ x ∈ S, x : K) : ℂ) = k := by
      rw [hk, Finset.card_eq_sum_ones, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro S hS
      have := (Finset.mem_filter.1 hS).2
      push Not at this
      rw [this]
      simp
    have h3 : (M.map Complex.exp).sum = ∑ S ∈ F, Complex.exp ((∑ x ∈ S, x : K) : ℂ) := by
      rw [hM, MK, Multiset.map_map, Multiset.map_map]
      rfl
    rw [h2] at h0
    rw [h3]
    linear_combination h0
  exact key M k hkpos N hN0 hM0 hint hcoeff hsum hexp

end PiTr

theorem OMA.solution : OMA.R_mo_338884_R1.H1 := by
  intro h
  exact PiTr.pi_transcendental (h.algHom (IsScalarTower.toAlgHom ℚ ℝ ℂ))
