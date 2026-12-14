import OMAStatements.S_arxiv_2609_02409

namespace OMA.S_arxiv_2609_02409.Aux
open PowerSeries OMA.S_arxiv_2609_02409

noncomputable abbrev E (a : PowerSeries Coeff) : PowerSeries Coeff := (exp Coeff).subst a

lemma cE (a : PowerSeries Coeff) (ha : constantCoeff a = 0) : constantCoeff (E a) = 1 := by
  have hs := HasSubst.of_constantCoeff_zero' ha
  have := constantCoeff_subst (R := Coeff) hs (exp Coeff)
  show MvPowerSeries.constantCoeff _ = 1
  rw [this, finsum_eq_single _ 0]
  · simp
  · intro d hd
    have : MvPowerSeries.constantCoeff (a ^ d) = 0 := by
      rw [map_pow, show MvPowerSeries.constantCoeff a = 0 from ha, zero_pow hd]
    rw [this, smul_zero]

lemma dmul (f g : PowerSeries Coeff) :
    d⁄dX Coeff (f * g) = f * d⁄dX Coeff g + g * d⁄dX Coeff f := by
  have := derivativeFun_mul f g
  exact this

lemma dE (a : PowerSeries Coeff) (ha : constantCoeff a = 0) :
    d⁄dX Coeff (E a) = E a * d⁄dX Coeff a := by
  rw [derivative_subst (HasSubst.of_constantCoeff_zero' ha), derivative_exp]

lemma invE (c : PowerSeries Coeff) (hc : constantCoeff c = 0) : E c * E (-c) = 1 := by
  have hc' : constantCoeff (-c) = 0 := by simp [hc]
  apply derivative.ext
  · rw [dmul, dE c hc, dE _ hc', derivative_one]
    simp only [map_neg]; ring
  · rw [map_mul, cE c hc, cE _ hc']; simp

lemma mulE (a b : PowerSeries Coeff) (ha : constantCoeff a = 0) (hb : constantCoeff b = 0) :
    E a * E b = E (a + b) := by
  have hc : constantCoeff (a + b) = 0 := by simp [ha, hb]
  have hc' : constantCoeff (-(a + b)) = 0 := by simp [ha, hb]
  have h1 : E a * E b * E (-(a+b)) = 1 := by
    apply derivative.ext
    · rw [dmul, dmul, dE a ha, dE b hb, dE _ hc', derivative_one]
      simp only [map_neg, map_add]; ring
    · rw [map_mul, map_mul, cE a ha, cE b hb, cE _ hc']; simp
  calc E a * E b = E a * E b * (E (-(a+b)) * E (a+b)) := by
        rw [mul_comm (E (-(a+b))), invE _ hc, mul_one]
    _ = E (a+b) := by rw [← mul_assoc, h1, one_mul]

lemma E0 : E 0 = 1 := by
  have h1 := mulE 0 0 (by simp) (by simp)
  have h2 := invE 0 (by simp)
  simp only [add_zero, neg_zero] at h1 h2
  rw [h1] at h2; exact h2

lemma eq_inv (f g : PowerSeries Coeff) (hf : constantCoeff f = 1) (h : f * g = 1) :
    g = f.invOfUnit 1 := by
  have := invOfUnit_mul f 1 (by simp [hf])
  calc g = (f.invOfUnit 1 * f) * g := by rw [this, one_mul]
    _ = _ := by rw [mul_assoc, h, mul_one]

lemma cgL (x : Coeff) : constantCoeff (gammaLog x) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]; simp [gammaLog]

lemma csL (x : Coeff) : constantCoeff (sLog x) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]; simp [sLog]

lemma reflect (y : Coeff) : gammaLog (-y) = -gammaLog (y + 1) := by
  ext n
  rw [LinearMap.map_neg]
  simp only [gammaLog, coeff_mk]
  split_ifs with h
  · have : Polynomial.aeval (-y) (Polynomial.bernoulli (n+1))
        = - Polynomial.aeval (y+1) (Polynomial.bernoulli (n+1)) := by
      have e : -y = Polynomial.aeval (y+1) (1 - Polynomial.X : Polynomial ℚ) := by simp
      rw [e, ← Polynomial.aeval_comp, Polynomial.bernoulli_comp_one_sub_X]
      obtain ⟨k, hk⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
      subst hk
      simp [pow_succ, pow_mul]
    rw [this, smul_neg]
  · simp

lemma step (y : Coeff) : gammaLog (y + 1) = gammaLog y + sLog y := by
  ext n
  rw [LinearMap.map_add]
  simp only [gammaLog, sLog, coeff_mk]
  split_ifs with h
  · have : Polynomial.aeval (y+1) (Polynomial.bernoulli (n+1))
        = Polynomial.aeval y (Polynomial.bernoulli (n+1)) + ((n:ℚ)+1) • y ^ n := by
      have e : y + 1 = Polynomial.aeval y (1 + Polynomial.X : Polynomial ℚ) := by simp [add_comm]
      rw [e, ← Polynomial.aeval_comp, Polynomial.bernoulli_comp_one_add_X]
      simp [Algebra.smul_def]
    rw [this, smul_add, smul_smul]
    congr 2
    have hn : (n:ℚ) ≠ 0 := by exact_mod_cast h.1.ne'
    rw [Nat.factorial_succ]; push_cast
    field_simp
  · simp

end OMA.S_arxiv_2609_02409.Aux

open OMA.S_arxiv_2609_02409 OMA.S_arxiv_2609_02409.Aux PowerSeries in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_02409.main := by
  intro x d hd
  have shift : ∀ m : ℕ, gammaLog (x + m) = gammaLog x + ∑ k ∈ Finset.range m, sLog (x + k) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ← ih, ← step]; push_cast; ring_nf
  have prodE : ∀ m : ℕ, E (∑ k ∈ Finset.range m, -sLog (x + k))
      = ∏ k ∈ Finset.range m, E (-sLog (x + k)) := by
    intro m
    induction m with
    | zero => simp [E0]
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.prod_range_succ, ← ih, mulE]
      · simp [csL]
      · simp [csL]
  constructor
  · show E _ = (E _).invOfUnit 1
    apply eq_inv _ _ (cE _ (cgL _))
    rw [reflect, mulE _ _ (cgL _) (by simp [cgL])]; simp [E0]
  · show E _ * E _ = _
    rw [mulE _ _ (cgL _) (cgL _)]
    have : gammaLog x + gammaLog (-x - d) = ∑ k ∈ Finset.range (d+1), -sLog (x + k) := by
      rw [show -x - (d:Coeff) = -(x + d) by ring, reflect, show x + (d:Coeff) + 1 = x + ((d+1 : ℕ) : Coeff) by push_cast; ring, shift, Finset.sum_neg_distrib]
      ring
    rw [this, prodE]
    refine Finset.prod_congr rfl fun k _ => ?_
    apply eq_inv _ _ (cE _ (csL _))
    show E _ * E _ = 1
    rw [mulE _ _ (csL _) (by simp [csL])]; simp [E0]
