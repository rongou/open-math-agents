import OMAReductions.R_Erdos364_erdos_364_variants_strong_R3_H1_R1

/-! A lower bound for the distance from `s^3 * v^2` to a square. -/

namespace OMA.SquareMemberGap

private theorem cast_dist (n m : ℕ) : (Nat.dist n m : ℤ) = |(n : ℤ) - (m : ℤ)| := by
  rcases le_total n m with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
    ring
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]

/-- If `L^2 + E` is in the lower half of the interval between successive
squares, then every integer square is at least `E` away. -/
private theorem between_squares (L E M q : ℤ) (hL : 0 ≤ L) (hq : 0 ≤ q)
    (hE : 0 ≤ E) (hsmall : E ≤ L) (hidentity : 4*M = L^2 + E) :
    E ≤ 4 * |M-q^2| := by
  by_cases h : 2*q ≤ L
  · have hs := pow_le_pow_left₀ (by omega : 0 ≤ 2*q) h 2
    rw [abs_of_nonneg (by nlinarith : 0 ≤ M-q^2)]
    nlinarith
  · have hs := pow_le_pow_left₀ (by omega : 0 ≤ L+1) (by omega : L+1 ≤ 2*q) 2
    rw [abs_of_nonpos (by nlinarith : M-q^2 ≤ 0)]
    nlinarith

private theorem cubic_gap (T v r q : ℤ) (hT : 0 ≤ T) (hv : 0 < v) (hr : 0 ≤ r) (hq : 0 ≤ q)
    (hrange : r^2 ≤ 2*T) (hsmall : 4*v*(T-r^2)^2 ≤ r) :
    v^2*T*(T-r^2)^2 ≤ 2*|T^3*v^2-q^2| := by
  let L := v*r*(3*T-r^2)
  let E := v^2*(T-r^2)^2*(4*T-r^2)
  have hthree : 0 ≤ 3*T-r^2 := by omega
  have hfour : 0 ≤ 4*T-r^2 := by omega
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hbound : E ≤ L := calc
    E ≤ v^2*(T-r^2)^2*(4*T) := by dsimp [E]; gcongr; nlinarith [sq_nonneg r]
    _ = (4*v*(T-r^2)^2)*(v*T) := by ring
    _ ≤ r*(v*T) := by gcongr
    _ = v*r*T := by ring
    _ ≤ L := by dsimp [L]; gcongr; omega
  have hsep := between_squares L E (T^3*v^2) q hL hq hE hbound (by dsimp [L,E]; ring)
  have hlow : 2*(v^2*T*(T-r^2)^2) ≤ E := calc
    2*(v^2*T*(T-r^2)^2) = v^2*(T-r^2)^2*(2*T) := by ring
    _ ≤ E := by dsimp [E]; gcongr; omega
  omega

theorem scaled_cubic_gap (s v q d r : ℕ) (hv : 0 < v) (hd : 0 < d)
    (hr : r^2 ≤ 2*(d^2*s)) (hsmall : 4*v*(Nat.dist (d^2*s) (r^2))^2 ≤ r) :
    v^2*s*(Nat.dist (d^2*s) (r^2))^2 ≤ 2*d^4*Nat.dist (s^3*v^2) (q^2) := by
  have hsm : 4*(v : ℤ)*(Nat.dist (d^2*s) (r^2) : ℤ)^2 ≤ (r : ℤ) := by exact_mod_cast hsmall
  rw [cast_dist, sq_abs] at hsm
  push_cast at hsm
  have hz := cubic_gap ((d : ℤ)^2*s) (v : ℤ) (r : ℤ) ((d : ℤ)^3*q)
    (by positivity) (by exact_mod_cast hv) (by positivity) (by positivity) (by exact_mod_cast hr) hsm
  have split : ((d : ℤ)^2*s)^3*v^2-(d^3*q)^2 = (d : ℤ)^6*((s : ℤ)^3*v^2-q^2) := by ring
  rw [split,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (d : ℤ)^6)] at hz
  have hd2 : 0 < (d : ℤ)^2 := by exact_mod_cast (pow_pos hd 2)
  have result : (v : ℤ)^2*s*((d : ℤ)^2*s-r^2)^2 ≤ 2*(d : ℤ)^4*|(s : ℤ)^3*v^2-q^2| := by
    apply le_of_mul_le_mul_left (a := (d : ℤ)^2) _ hd2
    nlinarith only [hz]
  have cast_goal : (v : ℤ)^2*s*(Nat.dist (d^2*s) (r^2) : ℤ)^2 ≤
      2*(d : ℤ)^4*(Nat.dist (s^3*v^2) (q^2) : ℤ) := by
    rw [cast_dist, sq_abs, cast_dist]
    push_cast
    exact result
  exact_mod_cast cast_goal

end OMA.SquareMemberGap

theorem OMA.solution : OMA.R_Erdos364_erdos_364_variants_strong_R3_H1_R1.H1 := by
  intro s v q d r hv hd hr hne hsmall
  have hdist : 0 < Nat.dist (d^2*s) (r^2) := by
    by_contra! hz
    exact hne (Nat.eq_of_dist_eq_zero (by omega)).symm
  have hone : 1 ≤ (Nat.dist (d^2*s) (r^2))^2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero 2 hdist.ne')
  calc
    v^2*s = v^2*s*1 := (mul_one _).symm
    _ ≤ v^2*s*(Nat.dist (d^2*s) (r^2))^2 := Nat.mul_le_mul_left _ hone
    _ ≤ 2*d^4*Nat.dist (s^3*v^2) (q^2) := OMA.SquareMemberGap.scaled_cubic_gap s v q d r hv hd hr hsmall
