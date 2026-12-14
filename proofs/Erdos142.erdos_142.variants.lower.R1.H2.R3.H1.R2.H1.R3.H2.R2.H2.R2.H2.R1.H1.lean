import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2_H2_R2_H2_R1

-- Reduce `S` modulo `p`. For a progression `a + i d` in the image with lifts `f i ∈ S`, induction gives
-- `f i = f 0 + i (f 1 - f 0)` in `ℤ`, since both sides are congruent and less than `2 N < p` apart.
-- Read forwards or backwards this is a progression in `S` (the argument of the first merged proof).
open Finset in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2_H2_R2_H2_R1.H1 := by
  classical
  intro k N p hk hp S hS hS'
  have b x (h : x ∈ S) := mem_Icc.1 (hS h)
  refine ⟨S.image Nat.cast, card_image_of_injOn fun x hx y hy h => ?_, ?_⟩
  · have := b x hx
    have := b y hy
    have h := (ZMod.natCast_eq_natCast_iff' x y p).1 h
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  · rintro ⟨a, d, hd, h⟩
    choose! f m e using fun i j => mem_image.1 (h i j)
    have e0 := e 0 (by omega)
    have e1 := e 1 (by omega)
    have b0 := b _ (m 0 (by omega))
    have b1 := b _ (m 1 (by omega))
    have key i : i < k → (f i : ℤ) = f 0 + i * (f 1 - f 0) := by
      induction i with
      | zero => simp
      | succ i ih =>
        intro j
        have c := ih (by omega)
        have := b _ (m i (by omega))
        have := b _ (m _ j)
        have z : (p : ℤ) ∣ f (i + 1) - f i - (f 1 - f 0) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          rw [e _ j, e i (by omega), e1, e0]
          push_cast
          ring
        have := Int.eq_zero_of_abs_lt_dvd z (by rw [abs_lt]; omega)
        push_cast
        linarith
    rcases lt_trichotomy (f 0) (f 1) with l | l | l
    · refine hS' ⟨f 0, f 1 - f 0, by omega, fun i j => ?_⟩
      convert m i j
      zify [l.le]
      rw [key i j]
    · exact hd (by simpa [← l, e0] using e1)
    · refine hS' ⟨f (k - 1), f 0 - f 1, by omega, fun i j => ?_⟩
      convert m (k - 1 - i) (by omega)
      zify [l.le]
      rw [key _ (by omega), key (k - 1 - i) (by omega), (by omega : ((k - 1 - i : ℕ) : ℤ) = (k - 1 : ℕ) - i)]
      ring
