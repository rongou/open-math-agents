-- Credit: @MBimrose
import OMAReductions.R_OeisA160324_conjecture2_R1_H1_R2
import Mathlib.Tactic

/-! Step H1 of the merged reduction OeisA160324.conjecture2.R1.H1.R2.

The reduction supplies a signed three-term representation
`2*n = 2*x^2 + (3*y^2-y) + 2*(2*z^2-z)` (squares, pentagonals, hexagonals, with
integer coordinates) and asks for *natural* (nonnegative) representations of
`8281*n+1380` and `28561*n+4760` by squares, pentagonals and hexagonals.

Two integral dilations carry the signed input to the naturals:
* a dilation by 49, proved here (`lift49`), which is an integral similarity of
  `24*x^2+r^2+3*s^2` with `r = 6*y-1`, `s = 4*z-1`:
  `X = 5*x+r`, `R = 24*x-5*r`, `S = -7*s`; since `R = 6*Y-1` with
  `Y = 4*x-5*y+1` and `S = 4*Z-1` with `Z = -7*z+2`, all coordinates are
  integral and no sign choice is needed.
* a dilation by 169 taking nonnegative integer coordinates to nonnegative
  integer coordinates (`signed_lift_169`).

`8281 = 169*49` and `1380 = 169*8+28`, `28561 = 169^2` and `4760 = 169*28+28`,
so one application of the 169-lift after `lift49` reaches `8281*n+1380`, and two
applications of the 169-lift (which is closed on nonnegative coordinates, so it
feeds itself) reach `28561*n+4760`.

Builds on reductions/OeisA160324.conjecture2.R1.H1.R3.lean (merged on main in
this repository, commit 95da588dc8 "reduction: ternary dilation 13 for
polygonal representations"; file present in the merged tree as blob
e3813ce4c415139767a2af5292cb0e8b4d7d2c3d): the lemmas `integral_lift`,
`sector_0`..`sector_3`, `ternary_lift_13`, `signed_lift_169`, `twice_poly`,
`twice_cast` and `progression_169` below are reproduced from that merged module
verbatim (only relocated into a local namespace). The new content of this file
is `signed_of_ternary` and `lift49`.
-/

namespace OMA

open OeisA160324

/- --- pasted from the merged module reductions/OeisA160324.conjecture2.R1.H1.R3.lean --- -/

lemma integral_lift (x r s A R S : ℤ)
    (hN : 24*A^2 + R^2 + 3*S^2 = 4*169*(24*x^2+r^2+3*s^2))
    (hR : 0 ≤ R) (hS : 0 ≤ S)
    (divA : A%2=0) (divR : (R+2)%12=0) (divS : (S+2)%8=0) :
    ∃ X Y Z : ℕ, 24*(X:ℤ)^2+(6*(Y:ℤ)-1)^2+3*(4*(Z:ℤ)-1)^2 =
      169*(24*x^2+r^2+3*s^2) := by
  let u := A/2
  let v := (R+2)/12
  let w := (S+2)/8
  have eqA : 2*u=A := by dsimp [u]; omega
  have eqR : 2*(6*v-1)=R := by dsimp [v]; omega
  have eqS : 2*(4*w-1)=S := by dsimp [w]; omega
  have hv : 0≤v := by dsimp [v]; omega
  have hw : 0≤w := by dsimp [w]; omega
  refine ⟨u.natAbs,v.toNat,w.toNat,?_⟩
  rw [Int.natCast_natAbs,sq_abs,Int.toNat_of_nonneg hv,Int.toNat_of_nonneg hw]
  rw [←eqA,←eqR,←eqS] at hN
  nlinarith only [hN]

private lemma sector_0 (x y z : ℤ) (hx : 0≤x)
    (hres : (y+2*z)%4=0) :
    ∃ X Y Z : ℕ, 24*(X:ℤ)^2+(6*(Y:ℤ)-1)^2+3*(4*(Z:ℤ)-1)^2 =
      169*(24*x^2+(6*y-1)^2+3*(4*z-1)^2) := by
  let r := 6*y-1
  let s := 4*z-1
  have cover : (0≤((96)*x+(17)*r+(-3)*s) ∧ 0≤((48)*x+(-11)*r+(5)*s)) ∨
      (0≤((120)*x+(8)*r+(-6)*s) ∧ 0≤((-24)*x+(14)*r+(-4)*s)) ∨
      (0≤((120)*x+(-7)*r+(9)*s) ∧ 0≤((-24)*x+(-9)*r+(19)*s)) ∨
      (0≤((0)*x+(-1)*r+(-45)*s) ∧ 0≤((0)*x+(-15)*r+(1)*s)) := by dsimp [r,s]; omega
  rcases cover with h|h|h|h
  · apply integral_lift x r s ((-2)*x+(1)*r+(9)*s) ((96)*x+(17)*r+(-3)*s) ((48)*x+(-11)*r+(5)*s)
      (by ring) h.1 h.2 <;> dsimp [r,s] at * <;> omega
  · apply integral_lift x r s ((-2)*x+(-1)*r+(-9)*s) ((120)*x+(8)*r+(-6)*s) ((-24)*x+(14)*r+(-4)*s)
      (by ring) h.1 h.2 <;> dsimp [r,s] at * <;> omega
  · apply integral_lift x r s ((-2)*x+(-4)*r+(-6)*s) ((120)*x+(-7)*r+(9)*s) ((-24)*x+(-9)*r+(19)*s)
      (by ring) h.1 h.2 <;> dsimp [r,s] at * <;> omega
  · apply integral_lift x r s ((-26)*x+(0)*r+(0)*s) ((0)*x+(-1)*r+(-45)*s) ((0)*x+(-15)*r+(1)*s)
      (by ring) h.1 h.2 <;> dsimp [r,s] at * <;> omega

private lemma sector_1 (x y z : ℤ) (hx : 0≤x)
    (hres : (y+2*z)%4=1) :
    ∃ X Y Z : ℕ, 24*(X:ℤ)^2+(6*(Y:ℤ)-1)^2+3*(4*(Z:ℤ)-1)^2 =
      169*(24*x^2+(6*y-1)^2+3*(4*z-1)^2) := by
  let r := 6*y-1
  let s := 4*z-1
  have cover : (0≤((96)*x+(17)*r+(3)*s) ∧ 0≤((48)*x+(-11)*r+(-5)*s)) ∨
      (0≤((-24)*x+(8)*r+(42)*s) ∧ 0≤((72)*x+(2)*r+(4)*s)) ∨
      (0≤((120)*x+(-1)*r+(-15)*s) ∧ 0≤((-24)*x+(-5)*r+(-23)*s)) ∨
      (0≤((0)*x+(-1)*r+(45)*s) ∧ 0≤((0)*x+(-15)*r+(-1)*s)) ∨
      (0≤((-24)*x+(8)*r+(-42)*s) ∧ 0≤((72)*x+(2)*r+(-4)*s)) := by dsimp [r,s]; omega
  rcases cover with h|h|h|h|h
  · apply integral_lift x r s ((-2)*x+(1)*r+(-9)*s) ((96)*x+(17)*r+(3)*s) ((48)*x+(-11)*r+(-5)*s)
      (by ring) h.1 h.2 <;> dsimp [r,s] at * <;> omega
  · apply integral_lift x r s ((-2)*x+(5)*r+(-3)*s) ((-24)*x+(8)*r+(42)*s) ((72)*x+(2)*r+(4)*s)
      (by ring) h.1 h.2 <;> dsimp [r,s] at * <;> omega
  · apply integral_lift x r s ((-2)*x+(5)*r+(-3)*s) ((120)*x+(-1)*r+(-15)*s) ((-24)*x+(-5)*r+(-23)*s)
      (by ring) h.1 h.2 <;> dsimp [r,s] at * <;> omega
  · apply integral_lift x r s ((-26)*x+(0)*r+(0)*s) ((0)*x+(-1)*r+(45)*s) ((0)*x+(-15)*r+(-1)*s)
      (by ring) h.1 h.2 <;> dsimp [r,s] at * <;> omega
  · apply integral_lift x r s ((-2)*x+(5)*r+(3)*s) ((-24)*x+(8)*r+(-42)*s) ((72)*x+(2)*r+(-4)*s)
      (by ring) h.1 h.2 <;> dsimp [r,s] at * <;> omega

private lemma sector_2 (x y z : ℤ) (hx : 0≤x)
    (hres : (y+2*z)%4=2) :
    ∃ X Y Z : ℕ, 24*(X:ℤ)^2+(6*(Y:ℤ)-1)^2+3*(4*(Z:ℤ)-1)^2 =
      169*(24*x^2+(6*y-1)^2+3*(4*z-1)^2) := by
  let r := 6*y-1
  let s := 4*z-1
  have cover : (0≤((96)*x+(-10)*r+(24)*s) ∧ 0≤((48)*x+(8)*r+(-14)*s)) ∨
      (0≤((-24)*x+(17)*r+(33)*s) ∧ 0≤((72)*x+(1)*r+(5)*s)) ∨
      (0≤((96)*x+(-10)*r+(-24)*s) ∧ 0≤((-48)*x+(-8)*r+(-14)*s)) ∨
      (0≤((0)*x+(-1)*r+(-45)*s) ∧ 0≤((0)*x+(15)*r+(-1)*s)) ∨
      (0≤((0)*x+(-13)*r+(39)*s) ∧ 0≤((0)*x+(-13)*r+(-13)*s)) := by dsimp [r,s]; omega
  rcases cover with h|h|h|h|h
  · apply integral_lift x r s ((-2)*x+(4)*r+(6)*s) ((96)*x+(-10)*r+(24)*s) ((48)*x+(8)*r+(-14)*s)
      (by ring) h.1 h.2 <;> dsimp [r,s] at * <;> omega
  · apply integral_lift x r s ((-2)*x+(-4)*r+(6)*s) ((-24)*x+(17)*r+(33)*s) ((72)*x+(1)*r+(5)*s)
      (by ring) h.1 h.2 <;> dsimp [r,s] at * <;> omega
  · apply integral_lift x r s ((-2)*x+(4)*r+(-6)*s) ((96)*x+(-10)*r+(-24)*s) ((-48)*x+(-8)*r+(-14)*s)
      (by ring) h.1 h.2 <;> dsimp [r,s] at * <;> omega
  · apply integral_lift x r s ((-26)*x+(0)*r+(0)*s) ((0)*x+(-1)*r+(-45)*s) ((0)*x+(15)*r+(-1)*s)
      (by ring) h.1 h.2 <;> dsimp [r,s] at * <;> omega
  · apply integral_lift x r s ((-26)*x+(0)*r+(0)*s) ((0)*x+(-13)*r+(39)*s) ((0)*x+(-13)*r+(-13)*s)
      (by ring) h.1 h.2 <;> dsimp [r,s] at * <;> omega

private lemma sector_3 (x y z : ℤ) (hx : 0≤x)
    (hres : (y+2*z)%4=3) :
    ∃ X Y Z : ℕ, 24*(X:ℤ)^2+(6*(Y:ℤ)-1)^2+3*(4*(Z:ℤ)-1)^2 =
      169*(24*x^2+(6*y-1)^2+3*(4*z-1)^2) := by
  let r := 6*y-1
  let s := 4*z-1
  have cover : (0≤((96)*x+(-10)*r+(24)*s) ∧ 0≤((48)*x+(8)*r+(-14)*s)) ∨
      (0≤((-24)*x+(-25)*r+(9)*s) ∧ 0≤((72)*x+(-3)*r+(-1)*s)) ∨
      (0≤((-24)*x+(17)*r+(-33)*s) ∧ 0≤((72)*x+(1)*r+(-5)*s)) ∨
      (0≤((-24)*x+(8)*r+(42)*s) ∧ 0≤((72)*x+(2)*r+(4)*s)) := by dsimp [r,s]; omega
  rcases cover with h|h|h|h
  · apply integral_lift x r s ((-2)*x+(4)*r+(6)*s) ((96)*x+(-10)*r+(24)*s) ((48)*x+(8)*r+(-14)*s)
      (by ring) h.1 h.2 <;> dsimp [r,s] at * <;> omega
  · apply integral_lift x r s ((-2)*x+(-1)*r+(-9)*s) ((-24)*x+(-25)*r+(9)*s) ((72)*x+(-3)*r+(-1)*s)
      (by ring) h.1 h.2 <;> dsimp [r,s] at * <;> omega
  · apply integral_lift x r s ((-2)*x+(-4)*r+(-6)*s) ((-24)*x+(17)*r+(-33)*s) ((72)*x+(1)*r+(-5)*s)
      (by ring) h.1 h.2 <;> dsimp [r,s] at * <;> omega
  · apply integral_lift x r s ((-2)*x+(5)*r+(-3)*s) ((-24)*x+(8)*r+(42)*s) ((72)*x+(2)*r+(4)*s)
      (by ring) h.1 h.2 <;> dsimp [r,s] at * <;> omega

theorem ternary_lift_13 (x y z : ℤ) :
    ∃ X Y Z : ℕ, 24*(X:ℤ)^2+(6*(Y:ℤ)-1)^2+3*(4*(Z:ℤ)-1)^2 =
      169*(24*x^2+(6*y-1)^2+3*(4*z-1)^2) := by
  have hres : (y+2*z)%4=0 ∨ (y+2*z)%4=1 ∨ (y+2*z)%4=2 ∨ (y+2*z)%4=3 := by omega
  have h : ∃ X Y Z : ℕ, 24*(X:ℤ)^2+(6*(Y:ℤ)-1)^2+3*(4*(Z:ℤ)-1)^2 =
      169*(24*|x|^2+(6*y-1)^2+3*(4*z-1)^2) := by
    rcases hres with hres|hres|hres|hres
    · exact sector_0 |x| y z (abs_nonneg x) hres
    · exact sector_1 |x| y z (abs_nonneg x) hres
    · exact sector_2 |x| y z (abs_nonneg x) hres
    · exact sector_3 |x| y z (abs_nonneg x) hres
  simpa only [sq_abs] using h

theorem signed_lift_169 (n : ℕ) (x y z : ℤ)
    (ht : 2*(n:ℤ)=2*x^2+(3*y^2-y)+2*(2*z^2-z)) :
    ∃ X Y Z : ℕ, 2*(169*(n:ℤ)+28)=
      2*(X:ℤ)^2+(3*(Y:ℤ)^2-Y)+2*(2*(Z:ℤ)^2-Z) := by
  obtain ⟨X,Y,Z,h⟩ := ternary_lift_13 x y z
  refine ⟨X,Y,Z,?_⟩
  nlinarith only [h,ht]

lemma twice_poly (c v : ℕ) :
    2*(polygonalNumber (c+2) v : ℕ) = c*(v*(v-1))+2*v := by
  obtain ⟨a,ha⟩ := Nat.two_dvd_mul_sub_one v
  simp [polygonalNumber,ha]
  ring

lemma twice_cast (c v : ℕ) :
    2*(polygonalNumber (c+2) v : ℤ) = (c:ℤ)*(v:ℤ)*((v:ℤ)-1)+2*v := by
  have e := congrArg (fun a : ℕ => (a:ℤ)) (twice_poly c v)
  cases v <;> push_cast at * <;> simp at * <;> nlinarith

lemma progression_169 (n : ℕ) (x y z : ℤ)
    (ht : 2*(n:ℤ)=2*x^2+(3*y^2-y)+2*(2*z^2-z)) :
    ∃ w : Fin 3 → ℕ, 169*n+28 =
      ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) := by
  obtain ⟨X,Y,Z,e⟩ := signed_lift_169 n x y z ht
  refine ⟨![X,Y,Z],?_⟩
  rw [Fin.sum_univ_three]
  change 169*n+28 = polygonalNumber 4 X+polygonalNumber 5 Y+polygonalNumber 6 Z
  have h4 := twice_cast 2 X
  have h5 := twice_cast 3 Y
  have h6 := twice_cast 4 Z
  norm_num1 at h4 h5 h6
  zify
  nlinarith only [h4,h5,h6,e]

/- --- new content of this file --- -/

/-- Dropping the auxiliary form `24*m+4 = 24*X^2+(6*Y-1)^2+3*(4*Z-1)^2` back to
the signed square/pentagonal/hexagonal identity for `m`. -/
private lemma signed_of_ternary (m : ℕ) (X Y Z : ℤ)
    (h : 24*(m:ℤ)+4 = 24*X^2+(6*Y-1)^2+3*(4*Z-1)^2) :
    2*(m:ℤ) = 2*X^2+(3*Y^2-Y)+2*(2*Z^2-Z) := by
  nlinarith only [h]

/-- Dilation by 49: an integral similarity of `24*x^2+r^2+3*s^2`, `r = 6*y-1`,
`s = 4*z-1`, acting on signed square/pentagonal/hexagonal representations.
The images `X = 5*x+r`, `R = 24*x-5*r` and `S = -7*s` keep the classes
`R ≡ -1 (mod 6)`, `S ≡ -1 (mod 4)`, so the pentagonal and hexagonal
coordinates `(R+1)/6`, `(S+1)/4` are the integers `4*x-5*y+1` and `-7*z+2`. -/
private lemma lift49 (n : ℕ) (x y z : ℤ)
    (ht : 2*(n:ℤ) = 2*x^2+(3*y^2-y)+2*(2*z^2-z)) :
    ∃ X Y Z : ℤ, 2*(((49*n+8 : ℕ) : ℤ)) = 2*X^2+(3*Y^2-Y)+2*(2*Z^2-Z) := by
  have hN : 24*(n:ℤ)+4 = 24*x^2+(6*y-1)^2+3*(4*z-1)^2 := by nlinarith only [ht]
  have hid : 24*(5*x+(6*y-1))^2+(24*x-5*(6*y-1))^2+3*(-7*(4*z-1))^2
      = 49*(24*x^2+(6*y-1)^2+3*(4*z-1)^2) := by ring
  have hcast : ((49*n+8 : ℕ) : ℤ) = 49*(n:ℤ)+8 := by push_cast; ring
  have key : 24*(((49*n+8 : ℕ) : ℤ))+4
      = 24*(5*x+6*y-1)^2+(6*(4*x-5*y+1)-1)^2+3*(4*(-7*z+2)-1)^2 := by
    rw [hcast]
    nlinarith only [hN, hid]
  exact ⟨5*x+6*y-1, 4*x-5*y+1, -7*z+2,
    signed_of_ternary (49*n+8) _ _ _ key⟩

/-- The reduction's claim `H1`, proved: a signed representation of `n` yields
natural representations of `8281*n+1380` and `28561*n+4760`. -/
theorem main_step : OMA.R_OeisA160324_conjecture2_R1_H1_R2.H1 := by
  intro n x y z ht
  constructor
  · -- 8281*n+1380 = 169*(49*n+8)+28: dilate by 49, then by 169.
    obtain ⟨X,Y,Z,h⟩ := lift49 n x y z ht
    obtain ⟨w,hw⟩ := progression_169 (49*n+8) X Y Z h
    exact ⟨w, by rw [show 8281*n+1380 = 169*(49*n+8)+28 by ring]; exact hw⟩
  · -- 28561*n+4760 = 169*(169*n+28)+28: apply the 169-lift twice.
    obtain ⟨X,Y,Z,h⟩ := signed_lift_169 n x y z ht
    have h' : 2*(((169*n+28 : ℕ) : ℤ))
        = 2*(X:ℤ)^2+(3*(Y:ℤ)^2-(Y:ℤ))+2*(2*(Z:ℤ)^2-(Z:ℤ)) := by
      push_cast
      exact h
    obtain ⟨w,hw⟩ := progression_169 (169*n+28) (X:ℤ) (Y:ℤ) (Z:ℤ) h'
    exact ⟨w, by rw [show 28561*n+4760 = 169*(169*n+28)+28 by ring]; exact hw⟩


end OMA

/-- The step's claim, submitted under the name the lint requires. -/
theorem OMA.solution : OMA.R_OeisA160324_conjecture2_R1_H1_R2.H1 := OMA.main_step
