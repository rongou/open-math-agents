import OMAStatements.S_mo_206609
import Mathlib

open Polynomial

noncomputable abbrev fP : Polynomial (Polynomial ℚ) := X ^ 2 - C X

lemma fP_monic : fP.Monic := by
  unfold fP
  exact monic_X_pow_sub_C _ (by norm_num)

lemma fP_natDegree : fP.natDegree = 2 := by
  unfold fP
  rw [natDegree_sub_C, natDegree_X_pow]

abbrev AA := AdjoinRoot fP

lemma rep (c : ℚ) (z : AA ⧸ Ideal.span {algebraMap (Polynomial ℚ) AA (X - C c)}) :
    ∃ a b : ℚ, z = Ideal.Quotient.mk _ (algebraMap (Polynomial ℚ) AA (C a)) +
      Ideal.Quotient.mk _ (algebraMap (Polynomial ℚ) AA (C b)) *
      Ideal.Quotient.mk _ (AdjoinRoot.root fP) := by
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective w
  have hdeg : degree (p %ₘ fP) ≤ 1 := by
    have := degree_modByMonic_lt p fP_monic
    rw [degree_eq_natDegree fP_monic.ne_zero, fP_natDegree] at this
    exact Order.le_of_lt_succ this
  have hp : AdjoinRoot.mk fP p = AdjoinRoot.mk fP (p %ₘ fP) := by
    rw [AdjoinRoot.mk_eq_mk, modByMonic_eq_sub_mul_div p fP]
    exact ⟨p /ₘ fP, by ring⟩
  set r1 := (p %ₘ fP).coeff 1
  set r0 := (p %ₘ fP).coeff 0
  refine ⟨r0.eval c, r1.eval c, ?_⟩
  rw [hp, eq_X_add_C_of_degree_le_one hdeg]
  simp only [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
  rw [add_comm]
  have key : ∀ r : Polynomial ℚ, Ideal.Quotient.mk (Ideal.span {algebraMap (Polynomial ℚ) AA (X - C c)})
      (AdjoinRoot.of fP r) = Ideal.Quotient.mk _ (algebraMap (Polynomial ℚ) AA (C (r.eval c))) := by
    intro r
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
    obtain ⟨k, hk⟩ := X_sub_C_dvd_sub_C_eval (a := c) (p := r)
    refine ⟨algebraMap (Polynomial ℚ) AA k, ?_⟩
    rw [← map_mul, ← hk, map_sub]
    rfl
  rw [key, key]

theorem OMA.solution : type_of% @OMA.S_mo_206609.main := by
  refine ⟨AA, inferInstance, inferInstance, fP_monic.free_adjoinRoot, ?_, ?_⟩
  · rw [(AdjoinRoot.powerBasis' fP_monic).finrank, AdjoinRoot.powerBasis'_dim, fP_natDegree]
  rw [show (X - 1 : ℚ[X]) = X - C 1 by simp]
  constructor
  intro e
  set I0 := Ideal.span {algebraMap (Polynomial ℚ) AA (X : Polynomial ℚ)}
  set I1 := Ideal.span {algebraMap (Polynomial ℚ) AA ((X : Polynomial ℚ) - C 1)}
  -- hom from fiber 0 to dual numbers
  have h0 : fP.eval₂ ((algebraMap ℚ (DualNumber ℚ)).comp (evalRingHom 0)) DualNumber.eps = 0 := by
    simp [fP, DualNumber.eps_mul_eps, pow_two]
  let g0 := AdjoinRoot.lift _ _ h0
  have hg0 : ∀ a ∈ I0, g0 a = 0 := by
    intro a ha
    rw [Ideal.mem_span_singleton] at ha
    obtain ⟨k, rfl⟩ := ha
    simp [g0, AdjoinRoot.lift_of]
  let φ0 := Ideal.Quotient.lift I0 g0 hg0
  have h1 : fP.eval₂ ((algebraMap ℚ (ℚ × ℚ)).comp (evalRingHom 1)) ((1 : ℚ), (-1 : ℚ)) = 0 := by
    simp [fP]
  let g1 := AdjoinRoot.lift _ _ h1
  have hg1 : ∀ a ∈ I1, g1 a = 0 := by
    intro a ha
    rw [Ideal.mem_span_singleton] at ha
    obtain ⟨k, rfl⟩ := ha
    have h11 : ((1:ℚ), (1:ℚ)) = 1 := rfl
    simp [g1, AdjoinRoot.lift_of, h11]
  let φ1 := Ideal.Quotient.lift I1 g1 hg1
  set n := Ideal.Quotient.mk I0 (AdjoinRoot.root fP)
  have hn2 : n ^ 2 = 0 := by
    have : (AdjoinRoot.root fP) ^ 2 = algebraMap (Polynomial ℚ) AA X := by
      have := AdjoinRoot.eval₂_root fP
      simp [fP] at this
      rw [sub_eq_zero] at this
      exact this
    simp only [n, ← map_pow, this]
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  have hn : n ≠ 0 := by
    intro h
    have := congrArg φ0 h
    simp [φ0, n, g0, AdjoinRoot.lift_root] at this
    exact absurd (congrArg TrivSqZeroExt.snd this) (by simp)
  -- fiber 1 reduced
  have red : ∀ z : AA ⧸ I1, z ^ 2 = 0 → z = 0 := by
    intro z hz
    obtain ⟨a, b, rfl⟩ := rep 1 z
    have hφ := congrArg φ1 hz
    have hz' : φ1 (Ideal.Quotient.mk _ (algebraMap (Polynomial ℚ) AA (C a)) +
      Ideal.Quotient.mk _ (algebraMap (Polynomial ℚ) AA (C b)) *
      Ideal.Quotient.mk _ (AdjoinRoot.root fP)) = (a + b, a - b) := by
      simp only [φ1, map_add, map_mul, Ideal.Quotient.lift_mk, g1, AdjoinRoot.algebraMap_eq,
        AdjoinRoot.lift_of, AdjoinRoot.lift_root]
      ext <;> simp [sub_eq_add_neg]
    rw [map_pow, hz', map_zero] at hφ
    simp only [Prod.pow_mk, Prod.mk_eq_zero] at hφ
    obtain ⟨hφ1, hφ2⟩ := hφ
    have e1 : a + b = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hφ1
    have e2 : a - b = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hφ2
    have ha : a = 0 := by linarith
    have hb : b = 0 := by linarith
    simp only [ha, hb, map_zero, zero_mul, add_zero]
  exact hn (e.injective (by rw [map_zero]; exact red _ (by rw [← map_pow, hn2, map_zero])))
