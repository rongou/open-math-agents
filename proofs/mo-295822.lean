import OMAStatements.S_mo_295822
import Mathlib

open OMA.S_mo_295822

private lemma not_rat {K : Type*} [Field K] [Algebra ℚ K] (s : K ≃ₐ[ℚ] K)
    (v : Fin 3 → K) (h0 : v 0 = 1) (h1 : s (v 1) ≠ v 1) : ¬ ProportionalToRational v := by
  rintro ⟨c,r,hr⟩
  have e := hr 0
  rw [h0] at e
  have hn : algebraMap ℚ K (r 0) ≠ 0 := by
    intro hz
    simp [hz] at e
  have f := congrArg s e
  simp only [map_one, map_mul, AlgEquiv.commutes] at f
  have hc : s c = c := mul_right_cancel₀ hn (f.symm.trans e)
  apply h1
  rw [hr 1, map_mul, hc, AlgEquiv.commutes]

theorem OMA.solution : type_of% @OMA.S_mo_295822.main := by
  classical
  intro K _ _ _ _ hd
  letI := Fintype.ofFinite (K ≃ₐ[ℚ] K)
  have hc : Fintype.card (K ≃ₐ[ℚ] K) = 3 := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hd]
  haveI : Nontrivial (K ≃ₐ[ℚ] K) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨s,hs⟩ := exists_ne (1 : K ≃ₐ[ℚ] K)
  have hp : s ^ 3 = 1 := hc ▸ (pow_card_eq_one (x := s))
  have h3 (t : K) : s (s (s t)) = t := by
    have h := congrArg (fun g : K ≃ₐ[ℚ] K => g t) hp
    simpa [pow_succ, AlgEquiv.mul_apply] using h
  obtain ⟨a,ha⟩ : ∃ a : K, s a ≠ a := by
    by_contra! h
    exact hs (AlgEquiv.ext h)
  let t := s a * a
  let b := (t - s t + s (s t)) / 4
  let y : Fin 3 → K := ![1,a,b]
  refine ⟨s, hs, fun i => s (y i), y, fun _ => rfl, ?_, ?_, ?_⟩
  · change 2 * s b * 1 - s a * a + 2 * s 1 * b = 0
    change 2 * s b * 1 - t + 2 * s 1 * b = 0
    simp only [b, map_div₀, map_add, map_sub, map_ofNat, h3, map_one]
    have hq : (4 : K) ≠ 0 := by
      simpa using (map_ne_zero (algebraMap ℚ K)).mpr (by norm_num : (4 : ℚ) ≠ 0)
    field_simp [hq] <;> ring
  · exact not_rat s _ (map_one s) (fun h => ha (s.injective h))
  · exact not_rat s y rfl ha
