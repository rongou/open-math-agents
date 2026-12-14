import OMAStatements.S_mo_360141
import Mathlib

open OMA.S_mo_360141
open Polynomial

lemma pdiv_aux {R : Type} [CommRing R] [IsDomain R] (f : R[X]) (hf : f ≠ 0) :
    ∀ (g : R[X]),
      ∃ (m : ℕ) (q r : R[X]), C f.leadingCoeff ^ m * g = q * f + r ∧ r.degree < f.degree := by
  intro g
  induction hd : g.degree using WellFoundedLT.induction generalizing g with
  | _ d ih =>
    by_cases hlt : g.degree < f.degree
    · exact ⟨0, 0, g, by simp, hlt⟩
    · push Not at hlt
      have hg0 : g ≠ 0 := by
        intro h
        subst h
        have hb : f.degree ≠ ⊥ := by simpa using hf
        simp only [degree_zero] at hlt
        exact hb (le_bot_iff.mp hlt)
      have ha : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
      have hb : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hg0
      have hfd : f.natDegree ≤ g.natDegree := natDegree_le_natDegree hlt
      have hp0 : (C f.leadingCoeff * g) ≠ 0 := mul_ne_zero (by simpa using ha) hg0
      have hp : (C f.leadingCoeff * g).degree = g.degree := degree_C_mul ha
      have hq : (C g.leadingCoeff * X ^ (g.natDegree - f.natDegree) * f).degree = g.degree := by
        rw [degree_mul, degree_mul, degree_C hb, degree_X_pow, zero_add, degree_eq_natDegree hf,
          degree_eq_natDegree hg0, ← Nat.cast_add]
        congr 1
        omega
      have hlc : (C f.leadingCoeff * g).leadingCoeff
          = (C g.leadingCoeff * X ^ (g.natDegree - f.natDegree) * f).leadingCoeff := by
        rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_C,
          leadingCoeff_X_pow]
        ring
      have hlt2 := degree_sub_lt_left (hp.trans hq.symm) hp0 hlc
      rw [hp] at hlt2
      obtain ⟨m, q, r, h1, h2⟩ := ih _ (hd ▸ hlt2) _ rfl
      refine ⟨m + 1, q + C f.leadingCoeff ^ m * (C g.leadingCoeff * X ^ (g.natDegree - f.natDegree)),
        r, ?_, h2⟩
      linear_combination h1

lemma exists_clear {R : Type} [CommRing R] [IsDomain R] (P : Ideal R[X]) (z : (FractionRing R)[X])
    (hz : z ∈ Ideal.map (Polynomial.mapRingHom (algebraMap R (FractionRing R))) P) :
    ∃ b : R, b ≠ 0 ∧ ∃ g ∈ P, g.map (algebraMap R (FractionRing R))
      = C (algebraMap R (FractionRing R) b) * z := by
  unfold Ideal.map at hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    exact ⟨1, one_ne_zero, g, hg, by simp⟩
  | zero => exact ⟨1, one_ne_zero, 0, P.zero_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨b1, hb1, g1, hg1, h1⟩ := hx
    obtain ⟨b2, hb2, g2, hg2, h2⟩ := hy
    refine ⟨b1 * b2, mul_ne_zero hb1 hb2, C b2 * g1 + C b1 * g2,
      P.add_mem (P.mul_mem_left _ hg1) (P.mul_mem_left _ hg2), ?_⟩
    simp only [Polynomial.map_add, Polynomial.map_mul, map_C, h1, h2, map_mul]
    ring
  | smul w x _ hx =>
    obtain ⟨b1, hb1, g1, hg1, h1⟩ := hx
    obtain ⟨b0, hb0, hb0'⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) w
    refine ⟨b0 * b1, mul_ne_zero (nonZeroDivisors.ne_zero hb0) hb1,
      IsLocalization.integerNormalization (nonZeroDivisors R) w * g1, P.mul_mem_left _ hg1, ?_⟩
    rw [Polynomial.map_mul, hb0', h1]
    rw [Algebra.smul_def, Polynomial.algebraMap_apply]
    simp only [map_mul]
    ring



lemma key_lem {R : Type} [CommRing R] [IsDomain R] (P : Ideal R[X]) (f : R[X]) (hf : f ≠ 0)
    (hmap : Ideal.map (mapRingHom (algebraMap R (FractionRing R))) P =
        Ideal.span {f.map (algebraMap R (FractionRing R))}) :
    ∀ g ∈ P, ∃ (m : ℕ) (q : R[X]), C f.leadingCoeff ^ m * g = q * f := by
  have hinj : Function.Injective (algebraMap R (FractionRing R)) :=
    IsFractionRing.injective R (FractionRing R)
  intro g hg
  have hg' : g.map (algebraMap R (FractionRing R)) ∈ Ideal.span {f.map (algebraMap R (FractionRing R))} := by
    rw [← hmap]; exact Ideal.mem_map_of_mem _ hg
  rw [Ideal.mem_span_singleton'] at hg'
  obtain ⟨w, hw⟩ := hg'
  obtain ⟨m, q, r, h1, h2⟩ := pdiv_aux f hf g
  refine ⟨m, q, ?_⟩
  have hr : r = 0 := by
    by_contra hr0
    have hrm : r.map (algebraMap R (FractionRing R))
        = (C (algebraMap R (FractionRing R) f.leadingCoeff) ^ m * w - q.map (algebraMap R (FractionRing R)))
          * f.map (algebraMap R (FractionRing R)) := by
      have := congrArg (Polynomial.map (algebraMap R (FractionRing R))) h1
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_C] at this
      rw [← hw] at this
      linear_combination (-1 : (FractionRing R)[X]) * this
    have hrm0 : r.map (algebraMap R (FractionRing R)) ≠ 0 :=
      (Polynomial.map_ne_zero_iff hinj).mpr hr0
    have hdvd : f.map (algebraMap R (FractionRing R)) ∣ r.map (algebraMap R (FractionRing R)) :=
      Dvd.intro_left _ hrm.symm
    have := Polynomial.degree_le_of_dvd hdvd hrm0
    rw [Polynomial.degree_map_eq_of_injective hinj, Polynomial.degree_map_eq_of_injective hinj] at this
    exact absurd h2 (not_lt.mpr this)
  subst hr
  simpa using h1

lemma sf_lem {R : Type} [CommRing R] [IsDomain R] (P : Ideal R[X]) (f : R[X])
    (hmap : Ideal.map (mapRingHom (algebraMap R (FractionRing R))) P =
        Ideal.span {f.map (algebraMap R (FractionRing R))}) :
    ∃ a : R, a ≠ 0 ∧ C a * f ∈ P := by
  have hinj : Function.Injective (algebraMap R (FractionRing R)) :=
    IsFractionRing.injective R (FractionRing R)
  obtain ⟨s, hs, g0, hg0, hg0'⟩ := exists_clear P (f.map (algebraMap R (FractionRing R)))
    (by rw [hmap]; exact Ideal.mem_span_singleton_self _)
  refine ⟨s, hs, ?_⟩
  have : g0 = C s * f := by
    apply Polynomial.map_injective _ hinj
    rw [hg0']
    simp
  rw [← this]; exact hg0

theorem OMA.solution : type_of% @OMA.S_mo_360141.main := by
  intro R _ _ P f hP hmap
  have hinj : Function.Injective (algebraMap R (FractionRing R)) :=
    IsFractionRing.injective R (FractionRing R)
  obtain ⟨s, hs, hsf⟩ := sf_lem P f hmap
  refine ⟨?_, ⟨s, hs, hsf⟩, ?_⟩
  · intro g
    constructor
    · rintro ⟨a, ha, hag⟩
      by_cases hf : f = 0
      · subst hf
        have h0 : (C a * g).map (algebraMap R (FractionRing R)) ∈ Ideal.map
            (mapRingHom (algebraMap R (FractionRing R))) P := Ideal.mem_map_of_mem _ hag
        rw [hmap] at h0
        simp only [Polynomial.map_zero, Ideal.span_singleton_zero, Ideal.mem_bot] at h0
        have h1 : C a * g = 0 := Polynomial.map_injective _ hinj (by simpa using h0)
        have h2 : g = 0 := by
          rcases mul_eq_zero.mp h1 with h | h
          · exact absurd (C_eq_zero.mp h) ha
          · exact h
        exact ⟨1, one_ne_zero, by simp [h2]⟩
      · obtain ⟨m, q, hq⟩ := key_lem P f hf hmap _ hag
        refine ⟨f.leadingCoeff ^ m * a, mul_ne_zero (pow_ne_zero _ (by simpa using hf)) ha, ?_⟩
        rw [Ideal.mem_span_singleton]
        refine ⟨q, ?_⟩
        rw [mul_comm q f] at hq
        simp only [map_mul, map_pow]
        linear_combination hq
    · rintro ⟨b, hb, hbg⟩
      rw [Ideal.mem_span_singleton] at hbg
      obtain ⟨w, hw⟩ := hbg
      refine ⟨s * b, mul_ne_zero hs hb, ?_⟩
      have : C (s * b) * g = w * (C s * f) := by
        simp only [map_mul]
        linear_combination (C s) * hw
      rw [this]
      exact P.mul_mem_left _ hsf
  · intro hprime
    apply le_antisymm
    · intro g hg
      rw [Ideal.mem_comap, ← hmap]
      exact Ideal.mem_map_of_mem _ hg
    · intro g hg
      rw [Ideal.mem_comap, ← hmap] at hg
      obtain ⟨b, hb, g', hg', hgg⟩ := exists_clear P _ hg
      have : g' = C b * g := by
        apply Polynomial.map_injective _ hinj
        rw [hgg]
        simp
      rw [this] at hg'
      rcases hprime.mem_or_mem hg' with h | h
      · exfalso
        have : b ∈ Ideal.comap C P := h
        rw [hP] at this
        exact hb (Ideal.mem_bot.mp this)
      · exact h
