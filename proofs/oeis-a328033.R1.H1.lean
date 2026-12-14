-- Credit: @longvvy
import OMAReductions.R_oeis_a328033_R1
import Mathlib.NumberTheory.Multiplicity

-- Two fixed points of the p-th power map agreeing modulo p agree modulo every p-power.
private lemma liftFixed {R : Type*} [CommRing R] {x y : R} {p : ℕ}
    (hx : x ^ p = x) (hy : y ^ p = y) (h : (p : R) ∣ x - y) (a : ℕ) :
    (p : R) ^ a ∣ x - y := by
  induction a with
  | zero => simp
  | succ i ih =>
    rw [pow_succ]
    have hh := mul_dvd_mul ih (dvd_geom_sum₂_self h)
    rwa [mul_comm (x - y), geom_sum₂_mul, hx, hy] at hh

theorem OMA.solution : OMA.R_oeis_a328033_R1.H1 := by
  intro k m p a hk hm hp hp2 ha hd h0 h1
  have hc : k.Coprime p := by
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    have h' := (Nat.dvd_add_right (dvd_pow h hm.ne')).mp h0
    have hu := (Nat.dvd_add_right h').mp (show p ∣ k - 1 + 1 by
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)])
    exact hp.not_dvd_one hu
  let R := ZMod (p ^ a)
  let x : R := ↑(k ^ m)
  let z : R := ↑(k - 1 : ℕ)
  have hx : x ^ p = x := by
    have ht : (p ^ a).totient ∣ m * (p - 1) := by
      rw [Nat.totient_prime_pow hp ha]
      exact mul_dvd_mul ((pow_dvd_pow p (Nat.sub_le a 1)).trans hd) dvd_rfl
    obtain ⟨t, ht⟩ := ht
    have he := (ZMod.natCast_eq_natCast_iff _ _ _).mpr
      (Nat.ModEq.pow_totient (hc.pow_right a))
    rw [Nat.cast_pow, Nat.cast_one] at he
    have hx1 : x ^ (p - 1) = 1 := by
      dsimp only [x, R]
      rw [Nat.cast_pow, ← pow_mul, ht, pow_mul, he, one_pow]
    calc
      _ = x ^ (p - 1) * x := by rw [← pow_succ, Nat.sub_add_cancel hp.pos]
      _ = x := by rw [hx1, one_mul]
  have hz : z ^ (p - 1) = 1 := by
    have he := (ZMod.natCast_eq_zero_iff _ _).mpr h1
    rw [Nat.cast_sub (by exact Nat.one_le_pow _ _ (by omega)), Nat.cast_pow,
      Nat.cast_one, sub_eq_zero] at he
    exact he
  have hy : (-z) ^ p = -z := by
    rw [(hp.odd_of_ne_two (by omega)).neg_pow]
    congr 1
    calc
      _ = z ^ (p - 1) * z := by rw [← pow_succ, Nat.sub_add_cancel hp.pos]
      _ = z := by rw [hz, one_mul]
  have h : (p : R) ∣ x - -z := by
    rw [sub_neg_eq_add]
    dsimp only [x, z, R]
    rw [← Nat.cast_add]
    exact map_dvd (Nat.castRingHom (ZMod (p ^ a))) h0
  have ht := liftFixed hx hy h a
  have hv : (p : R) ^ a = 0 := by
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr dvd_rfl
  rw [hv, zero_dvd_iff, sub_neg_eq_add] at ht
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_add]
  exact ht
