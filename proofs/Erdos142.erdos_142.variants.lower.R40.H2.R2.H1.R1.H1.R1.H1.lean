import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H2_R2_H1_R1_H1_R1

-- Step Erdos142.erdos_142.variants.lower.R40.H2.R2.H1.R1.H1.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R40.H2.R2.H1.R1.H1.R1
-- Credit: @MatEE404
-- H1 := an extremal 4-AP-free S in [1, N] maps injectively into Z/4N without a 4-AP (d != 0).
-- Proof: N < 4N gives injectivity. If x0..x3 in S lie on a progression mod 4N, the consecutive
-- differences are congruent mod 4N and lie in (-N, N), so they are equal integers e;
-- e != 0 since d != 0, and x0, x0+e, ... (or x3, x3-e, ... if e < 0) is a 4-AP in S.

open Erdos142 OMA.R_Erdos142_erdos_142_variants_lower_R40

lemma int_eq_of_cast_eq {N : ℕ} (hN : 0 < N) {u v : ℤ} (h1 : u - v < 4 * N)
    (h2 : v - u < 4 * N) (h : ((u : ℤ) : ZMod (4 * N)) = ((v : ℤ) : ZMod (4 * N))) : u = v := by
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  obtain ⟨c, hc⟩ := h
  push_cast at hc
  rcases lt_trichotomy c 0 with hc0 | hc0 | hc0
  · have : c ≤ -1 := by omega
    nlinarith
  · subst hc0
    linarith
  · have : 1 ≤ c := by omega
    nlinarith

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R40_H2_R2_H1_R1_H1_R1.H1 := by
  intro N hN
  obtain ⟨S, hS, hf, hcard⟩ := exists_maximizer (by decide : 1 < 4) N
  rw [apFree_iff (by decide : 1 < 4)] at hf
  have hmem : ∀ x ∈ S, 1 ≤ x ∧ x ≤ N := fun x hx => Finset.mem_Icc.mp (hS hx)
  refine ⟨S.image (fun x : ℕ => (x : ZMod (4 * N))), ?_, ?_⟩
  · rw [hcard]
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have hx' := hmem x hx
    have hy' := hmem y hy
    have h := int_eq_of_cast_eq hN (u := (x : ℤ)) (v := (y : ℤ)) (by omega) (by omega)
      (by push_cast; exact hxy)
    exact_mod_cast h
  · rintro ⟨a, d, hd, h⟩
    have hex : ∀ i : ℕ, i < 4 → ∃ y ∈ S, (y : ZMod (4 * N)) = a + i • d :=
      fun i hi => Finset.mem_image.mp (h i hi)
    choose! x hx hxe using hex
    have hdiff : ∀ i : ℕ, i < 3 → (((x (i + 1) : ℤ) - (x i : ℤ) : ℤ) : ZMod (4 * N)) = d := by
      intro i hi
      push_cast
      rw [hxe (i + 1) (by omega), hxe i (by omega)]
      simp only [nsmul_eq_mul]
      push_cast
      ring
    have b0 := hmem _ (hx 0 (by norm_num))
    have b1 := hmem _ (hx 1 (by norm_num))
    have b2 := hmem _ (hx 2 (by norm_num))
    have b3 := hmem _ (hx 3 (by norm_num))
    have e01 : ((x 1 : ℤ) - x 0) = ((x 2 : ℤ) - x 1) :=
      int_eq_of_cast_eq hN (by omega) (by omega)
        ((hdiff 0 (by norm_num)).trans (hdiff 1 (by norm_num)).symm)
    have e12 : ((x 2 : ℤ) - x 1) = ((x 3 : ℤ) - x 2) :=
      int_eq_of_cast_eq hN (by omega) (by omega)
        ((hdiff 1 (by norm_num)).trans (hdiff 2 (by norm_num)).symm)
    have hne : x 1 ≠ x 0 := by
      intro he
      exact hd (by simpa [he] using (hdiff 0 (by norm_num)).symm)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · apply hf
      refine ⟨x 3, x 0 - x 1, by omega, fun i hi => ?_⟩
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
      · have e : x 3 + 0 * (x 0 - x 1) = x 3 := by omega
        rw [e]
        simpa using hx 3 (by norm_num)
      · have e : x 3 + 1 * (x 0 - x 1) = x 2 := by omega
        rw [e]
        simpa using hx 2 (by norm_num)
      · have e : x 3 + 2 * (x 0 - x 1) = x 1 := by omega
        rw [e]
        simpa using hx 1 (by norm_num)
      · have e : x 3 + 3 * (x 0 - x 1) = x 0 := by omega
        rw [e]
        simpa using hx 0 (by norm_num)
    · apply hf
      refine ⟨x 0, x 1 - x 0, by omega, fun i hi => ?_⟩
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
      · have e : x 0 + 0 * (x 1 - x 0) = x 0 := by omega
        rw [e]
        simpa using hx 0 (by norm_num)
      · have e : x 0 + 1 * (x 1 - x 0) = x 1 := by omega
        rw [e]
        simpa using hx 1 (by norm_num)
      · have e : x 0 + 2 * (x 1 - x 0) = x 2 := by omega
        rw [e]
        simpa using hx 2 (by norm_num)
      · have e : x 0 + 3 * (x 1 - x 0) = x 3 := by omega
        rw [e]
        simpa using hx 3 (by norm_num)
