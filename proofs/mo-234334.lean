import OMAStatements.S_mo_234334

open OMA.S_mo_234334

namespace OMA.P_mo_234334

open Polynomial

theorem pd {R : Type*} [CommRing R] [IsDomain R] (p : R[X]) (hp : p ≠ 0) :
    ∀ (d : ℕ) (f : R[X]), f.degree < (d : WithBot ℕ) →
      ∃ (n : ℕ) (q r : R[X]), C (p.leadingCoeff ^ n) * f = p * q + r ∧ r.degree < p.degree := by
  have hlc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  intro d
  induction d with
  | zero =>
    intro f hf
    have hf0 : f = 0 := by
      rw [← degree_eq_bot]
      by_contra h
      rw [degree_eq_natDegree (fun h' => h (by rw [h', degree_zero]))] at hf
      exact absurd hf (by exact_mod_cast Nat.not_lt_zero _)
    refine ⟨0, 0, 0, by simp [hf0], ?_⟩
    rw [degree_zero]
    exact bot_lt_iff_ne_bot.mpr (mt degree_eq_bot.mp hp)
  | succ d ih =>
    intro f hf
    by_cases hfp : f.degree < p.degree
    · exact ⟨0, 0, f, by simp, hfp⟩
    push_neg at hfp
    have hf0 : f ≠ 0 := by
      intro h
      rw [h, degree_zero, le_bot_iff, degree_eq_bot] at hfp
      exact hp hfp
    have hNM : p.natDegree ≤ f.natDegree := natDegree_le_natDegree hfp
    have hflc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf0
    set k := f.natDegree - p.natDegree with hk
    have hA : (C p.leadingCoeff * f).degree = f.degree := degree_C_mul hlc
    have hB : (C f.leadingCoeff * X ^ k * p).degree = f.degree := by
      rw [degree_mul, degree_C_mul_X_pow k hflc, degree_eq_natDegree hp,
        degree_eq_natDegree hf0, ← Nat.cast_add, hk, Nat.sub_add_cancel hNM]
    have hA0 : C p.leadingCoeff * f ≠ 0 := mul_ne_zero (by simpa using hlc) hf0
    have hlcs : (C p.leadingCoeff * f).leadingCoeff = (C f.leadingCoeff * X ^ k * p).leadingCoeff := by
      rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_C_mul_X_pow, mul_comm]
    have hlt := degree_sub_lt_left (hA.trans hB.symm) hA0 hlcs
    rw [hA] at hlt
    have hfd : f.natDegree < d + 1 := by
      rw [degree_eq_natDegree hf0] at hf
      exact_mod_cast hf
    have hf' : (C p.leadingCoeff * f - C f.leadingCoeff * X ^ k * p).degree < (d : WithBot ℕ) := by
      refine lt_of_lt_of_le hlt ?_
      rw [degree_eq_natDegree hf0]
      exact_mod_cast (by omega : f.natDegree ≤ d)
    obtain ⟨n, q, r, h, hr⟩ := ih _ hf'
    refine ⟨n + 1, q + C (p.leadingCoeff ^ n) * C f.leadingCoeff * X ^ k, r, ?_, hr⟩
    rw [pow_succ, map_mul]
    linear_combination h

end OMA.P_mo_234334

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_234334.main := by
  intro f g hg
  set p : Polynomial (Polynomial ℤ) := g.map (C : ℤ →+* Polynomial ℤ) with hpdef
  have hinj : Function.Injective (C : ℤ →+* Polynomial ℤ) := C_injective
  have hp : p ≠ 0 := by
    rw [hpdef, Ne, Polynomial.map_eq_zero_iff hinj]
    exact hg
  have hplc : p.leadingCoeff = C g.leadingCoeff := leadingCoeff_map_of_injective hinj g
  have hpdeg : p.degree = g.degree := degree_map_eq_of_injective hinj g
  have hglc : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hg
  have hfd : f.degree < ((f.natDegree + 1 : ℕ) : WithBot ℕ) :=
    lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast Nat.lt_succ_self _)
  obtain ⟨n, q, r, h, hr⟩ := OMA.P_mo_234334.pd p hp _ f hfd
  have hc0 : C (p.leadingCoeff ^ n) ≠ 0 := by
    rw [hplc, Ne, C_eq_zero]
    exact pow_ne_zero _ (by simpa using hglc)
  have hid : C (C (g.leadingCoeff ^ (2 * n))) * f =
      p * (C (p.leadingCoeff ^ n) * q) + C (p.leadingCoeff ^ n) * r := by
    have e : C (C (g.leadingCoeff ^ (2 * n))) = C (p.leadingCoeff ^ n) * C (p.leadingCoeff ^ n) := by
      rw [hplc, two_mul, pow_add, map_mul, map_mul, ← map_pow, ← map_mul]
    rw [e]
    linear_combination C (p.leadingCoeff ^ n) * h
  refine ⟨n, C (p.leadingCoeff ^ n) * q, C (p.leadingCoeff ^ n) * r, hid, ?_, ?_⟩
  · rw [degree_C_mul (by simpa using hc0), ← hpdeg]
    exact hr
  · intro a b ha
    set φ := eval₂RingHom (Int.castRingHom ℝ) b with hφ
    have hcomp : φ.comp (C : ℤ →+* Polynomial ℤ) = Int.castRingHom ℝ := RingHom.ext_int _ _
    have key := congrArg (fun t => t.eval₂ φ a) hid
    simp only [eval₂_mul, eval₂_add, eval₂_C] at key
    have hpa : p.eval₂ φ a = 0 := by rw [hpdef, eval₂_map, hcomp, ha]
    rw [hpa, zero_mul, zero_add] at key
    have hφC : ∀ x : ℤ, φ (C x) = (x : ℝ) := fun x => by
      rw [← RingHom.comp_apply, hcomp]
      rfl
    rw [eval₂_mul, eval₂_C, ← key, hφC, Int.cast_pow]
