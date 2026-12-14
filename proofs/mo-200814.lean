import OMAStatements.S_mo_200814
import Mathlib

namespace OMA.W205_200814

open Polynomial

lemma zmod8 : ∀ a b d : ZMod 8, a ^ 2 + 3 * b ^ 2 = 2 * d ^ 2 → 4 * a = 0 ∧ 4 * b = 0 ∧ 4 * d = 0 := by
  decide

lemma descent : ∀ n : ℕ, ∀ A B D : ℤ, D.natAbs = n → A ^ 2 + 3 * B ^ 2 = 2 * D ^ 2 → D = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A B D hn h
  have h8 := zmod8 A B D (by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 8) h)
  obtain ⟨ha, hb, hd⟩ := h8
  have ha' : ((8 : ℕ) : ℤ) ∣ 4 * A := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp (by push_cast; exact ha)
  have hb' : ((8 : ℕ) : ℤ) ∣ 4 * B := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp (by push_cast; exact hb)
  have hd' : ((8 : ℕ) : ℤ) ∣ 4 * D := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp (by push_cast; exact hd)
  obtain ⟨a, rfl⟩ : (2 : ℤ) ∣ A := by omega
  obtain ⟨b, rfl⟩ : (2 : ℤ) ∣ B := by omega
  obtain ⟨d, rfl⟩ : (2 : ℤ) ∣ D := by omega
  have h' : a ^ 2 + 3 * b ^ 2 = 2 * d ^ 2 := by nlinarith
  by_contra hD
  have hlt : d.natAbs < n := by
    rw [← hn, Int.natAbs_mul]; have : d ≠ 0 := by rintro rfl; simp at hD
    have := Int.natAbs_pos.mpr this; simp; omega
  exact hD (by rw [ih _ hlt a b d rfl h']; simp)

lemma no_rat (P Q R : ℚ) (hR : R ≠ 0) (h : P ^ 2 + 3 * Q ^ 2 = 2 * R ^ 2) : False := by
  have hP : (P.num : ℚ) = P * P.den := (Rat.mul_den_eq_num P).symm
  have hQ : (Q.num : ℚ) = Q * Q.den := (Rat.mul_den_eq_num Q).symm
  have hR' : (R.num : ℚ) = R * R.den := (Rat.mul_den_eq_num R).symm
  have key : (P.num * Q.den * R.den) ^ 2 + 3 * (Q.num * P.den * R.den) ^ 2
      = 2 * (R.num * P.den * Q.den) ^ 2 := by
    have : ((P.num * Q.den * R.den : ℤ) : ℚ) ^ 2 + 3 * ((Q.num * P.den * R.den : ℤ) : ℚ) ^ 2
        = 2 * ((R.num * P.den * Q.den : ℤ) : ℚ) ^ 2 := by
      push_cast
      rw [hP, hQ, hR']
      linear_combination ((P.den : ℚ) * Q.den * R.den) ^ 2 * h
    exact_mod_cast this
  have := descent _ _ _ _ rfl key
  have h1 : R.num ≠ 0 := Rat.num_ne_zero.mpr hR
  have h2 : (P.den : ℤ) ≠ 0 := by exact_mod_cast P.den_nz
  have h3 : (Q.den : ℤ) ≠ 0 := by exact_mod_cast Q.den_nz
  exact mul_ne_zero (mul_ne_zero h1 h2) h3 this

lemma hint : IsIntegral ℚ (Real.sqrt 2) :=
  ⟨X ^ 2 - C 2, monic_X_pow_sub_C _ (by norm_num), by simp⟩

noncomputable abbrev K : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ {Real.sqrt 2}

instance : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hint

instance : NumberField K := {}

lemma rep (x : ℝ) (hx : x ∈ K) : ∃ a b : ℚ, x = a + b * Real.sqrt 2 := by
  rw [← IntermediateField.mem_toSubalgebra,
    IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic] at hx
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    exact ⟨0, 1, by simp [hx]⟩
  | algebraMap r => exact ⟨r, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨c, d, rfl⟩ := hy
    exact ⟨a + c, b + d, by push_cast; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨c, d, rfl⟩ := hy
    exact ⟨a * c + 2 * b * d, a * d + b * c, by push_cast; linear_combination ((b : ℝ) * d) * h2⟩

noncomputable def s : K := ⟨Real.sqrt 2, IntermediateField.mem_adjoin_simple_self ℚ _⟩

lemma s_sq : s * s = 2 := by
  apply Subtype.ext
  rw [IntermediateField.coe_mul]
  show Real.sqrt 2 * Real.sqrt 2 = ((2 : K) : ℝ)
  rw [Real.mul_self_sqrt (by norm_num)]
  exact_mod_cast rfl

lemma repK (x : K) : ∃ a b : ℚ, x = (a : K) + (b : K) * s := by
  obtain ⟨a, b, h⟩ := rep x.1 x.2
  refine ⟨a, b, Subtype.ext ?_⟩
  rw [h, IntermediateField.coe_add, IntermediateField.coe_mul]
  rfl

instance : NumberField.IsTotallyReal K := by
  refine ⟨fun v => ?_⟩
  obtain ⟨φ, hφ⟩ := v.2
  refine ⟨φ, ?_, Subtype.ext hφ⟩
  rw [NumberField.ComplexEmbedding.isReal_iff]
  ext x
  rw [NumberField.ComplexEmbedding.conjugate_coe_eq, Complex.conj_eq_iff_im]
  have hs : (φ s) ^ 2 = 2 := by rw [sq, ← map_mul, s_sq]; exact map_ofNat φ 2
  have him : (φ s).im = 0 := by
    have h1 := congrArg Complex.re hs
    have h2 := congrArg Complex.im hs
    simp [sq] at h1 h2
    have h3 : (φ s).re * (φ s).im = 0 := by linarith
    rcases mul_eq_zero.mp h3 with h3 | h3
    · rw [h3] at h1; nlinarith [sq_nonneg (φ s).im]
    · exact h3
  obtain ⟨a, b, rfl⟩ := repK x
  simp [map_add, map_mul, map_ratCast, him]

lemma not_range (α : K) (hα : IntermediateField.adjoin ℚ {α} = ⊤) :
    α ∉ (algebraMap ℚ K).range := by
  rintro ⟨r, rfl⟩
  have h1 : IntermediateField.adjoin ℚ {(algebraMap ℚ K r)} = ⊥ :=
    IntermediateField.adjoin_simple_eq_bot_iff.mpr (IntermediateField.algebraMap_mem _ r)
  have hs : s ∈ (⊥ : IntermediateField ℚ K) := by rw [← h1, hα]; trivial
  rw [IntermediateField.mem_bot] at hs
  obtain ⟨q, hq⟩ := hs
  have : ((q : ℝ)) = Real.sqrt 2 := by
    have := congrArg Subtype.val hq
    simpa [s] using this
  exact irrational_sqrt_two ⟨q, this⟩

end OMA.W205_200814

open Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_200814.main) := by
  intro h
  obtain ⟨α, hα, F, hF, hsplit⟩ := h OMA.W205_200814.K
  have hnr := OMA.W205_200814.not_range α hα
  obtain ⟨a, b, hab⟩ := OMA.W205_200814.repK α
  have hb : b ≠ 0 := by
    rintro rfl
    apply hnr
    exact ⟨a, by rw [hab]; simp⟩
  set q : ℚ[X] := X ^ 2 + C (-2 * a) * X + C (a ^ 2 - 2 * b ^ 2) with hq
  have hqdeg : q.natDegree = 2 := by rw [hq]; compute_degree!
  have hqm : q.Monic := by rw [hq]; monicity!
  have hqa : aeval α q = 0 := by
    have := OMA.W205_200814.s_sq
    rw [hq]
    simp only [map_add, map_mul, aeval_X, aeval_C, map_pow, Polynomial.aeval_X_pow]
    rw [hab]
    simp only [eq_ratCast, Rat.cast_add, Rat.cast_mul, Rat.cast_sub, Rat.cast_pow, Rat.cast_neg,
      Rat.cast_ofNat]
    linear_combination (b : OMA.W205_200814.K) ^ 2 * this
  have hint : IsIntegral ℚ α := Algebra.IsIntegral.isIntegral α
  have hdvd : minpoly ℚ α ∣ q := minpoly.dvd ℚ α hqa
  have hm1 : (minpoly ℚ α).natDegree ≠ 1 := fun h1 => hnr (minpoly.natDegree_eq_one_iff.mp h1)
  have hm0 := minpoly.natDegree_pos hint
  have hqeq : q = minpoly ℚ α :=
    eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hqm hdvd (by omega)
  rw [← hqeq] at hF
  have hF3 : F.natDegree = 3 := by
    have := congrArg natDegree hF
    rw [natDegree_derivative, hqdeg] at this
    omega
  have hcard : F.roots.card = 3 := by rw [← hsplit.natDegree_eq_card_roots, hF3]
  obtain ⟨r1, r2, r3, hr⟩ := Multiset.card_eq_three.mp hcard
  have hFe := hsplit.eq_prod_roots
  rw [hr] at hFe
  set c := F.leadingCoeff
  have hF' : F = C c * X ^ 3 - C (c * (r1 + r2 + r3)) * X ^ 2
      + C (c * (r1 * r2 + r1 * r3 + r2 * r3)) * X - C (c * r1 * r2 * r3) := by
    rw [hFe]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons,
      Multiset.map_singleton, Multiset.prod_singleton, C_mul, C_add]
    ring
  have e2 := congrArg (fun p => coeff p 2) hF
  have e1 := congrArg (fun p => coeff p 1) hF
  have e0 := congrArg (fun p => coeff p 0) hF
  simp only [coeff_derivative] at e2 e1 e0
  rw [hF'] at e2 e1 e0
  rw [hq] at e2 e1 e0
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at e2 e1 e0
  norm_num at e2 e1 e0
  have hc : c = 1 / 3 := by linarith
  rw [hc] at e1 e0
  have hs1 : r1 + r2 + r3 = 3 * a := by linarith
  have hs2 : r1 * r2 + r1 * r3 + r2 * r3 = 3 * a ^ 2 - 6 * b ^ 2 := by linarith
  apply OMA.W205_200814.no_rat (2 * r1 - r2 - r3) (r2 - r3) (6 * b) (by positivity)
  linear_combination 4 * (r1 + r2 + r3 + 3 * a) * hs1 - 12 * hs2
