import Mathlib

/-!
# Is it within reach of current mathematics to decide whether Lagarias and Bernstein's conjugacy map fixes no end in P^1(Q_2)?

Source: https://mathoverflow.net/questions/498525
Credit: @pankajarm

What is stated: the first ask (I have that if a 2-adic isometry of the Bruhat-Tits tree fixes no
end in P^1(Q_2) then it must act bijectively on the Drinfeld upper half plane. Is that
correct?), answered yes, and the no-fixed-end hypothesis is not needed. For every invertible
matrix (a b; c d) over Q_2 and every field K containing Q_2 (for example C_2), the Moebius map
z ↦ (a z + b) / (c z + d) sends K minus Q_2 bijectively onto K minus Q_2.
Reading choices: the isometries are the elements of PGL_2(Q_2), which act on the tree and on
P^1 by Moebius maps. The Drinfeld upper half plane P^1(C_2) minus P^1(Q_2) is the same as
C_2 minus Q_2, because the point at infinity lies in P^1(Q_2). Here C_2 is replaced by any
field extension K of Q_2, and Q_2 inside K is the image of the algebra map.
Asks left out: whether it is within reach of current mathematics to decide if the conjugacy
map fixes no end. Tree automorphisms that do not come from PGL_2(Q_2) are also left out,
because they have no action on the Drinfeld upper half plane.
How it is settled: proved in the proof file. A point outside Q_2 does not make the denominator
zero, the inverse matrix gives the inverse map, and a Moebius image of a point outside Q_2
stays outside Q_2.
-/

namespace OMA.S_mo_498525

theorem main : ∀ (K : Type) [Field K] [Algebra ℚ_[2] K] (a b c d : ℚ_[2]), a * d - b * c ≠ 0 →
    Set.BijOn
      (fun z : K => (algebraMap ℚ_[2] K a * z + algebraMap ℚ_[2] K b) /
        (algebraMap ℚ_[2] K c * z + algebraMap ℚ_[2] K d))
      {z : K | z ∉ Set.range (algebraMap ℚ_[2] K)} {z : K | z ∉ Set.range (algebraMap ℚ_[2] K)} := by
  sorry

end OMA.S_mo_498525
