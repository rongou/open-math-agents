import OMAStatements.S_oeis_a003679

-- Reduction oeis-a003679.R3 of A003679: Numbers that are not the sum of 3 pentagonal numbers.
-- Credit: @anywheredoor
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace PentagonalLift

open OMA.S_oeis_a003679

private theorem pent_identity (x : ℕ) :
    (24 : ℤ) * (pent x : ℤ) + 1 = (6 * (x : ℤ) - 1)^2 := by
  by_cases hx : x = 0
  · simp [hx, pent]
  have hx' : 1 ≤ 3*x := by omega
  have hdvd : 2 ∣ x*(3*x-1) := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.mul_mod]
    rcases (show x%2=0 ∨ x%2=1 by omega) with h | h
    · simp [h]
    · have ht : (3*x-1)%2=0 := by omega
      simp [ht]
  have half : 2*pent x = x*(3*x-1) := Nat.mul_div_cancel' hdvd
  have hz := congrArg (fun n : ℕ => (n : ℤ)) half
  push_cast [Nat.cast_sub hx'] at hz
  linear_combination 12 * hz

private theorem find_index {d u : ℤ} (hd : 0 < d) (hu : 0 ≤ u)
    (hmod : u % (6*d) = 5*d) : ∃ i : ℕ, u = d*(6*(i : ℤ)-1) := by
  have hq : 0 ≤ u/(6*d) := Int.ediv_nonneg hu (by positivity)
  refine ⟨(u/(6*d)+1).toNat, ?_⟩
  rw [Int.toNat_of_nonneg (by omega)]
  calc
    u = u % (6*d) + (6*d)*(u/(6*d)) := (Int.emod_add_mul_ediv u (6*d)).symm
    _ = d*(6*(u/(6*d)+1)-1) := by rw [hmod]; ring

private theorem realize (n : ℕ) (d u v w : ℤ) (hd : 0 < d)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hmu : u % (6*d) = 5*d) (hmv : v % (6*d) = 5*d) (hmw : w % (6*d) = 5*d)
    (hnorm : u^2+v^2+w^2 = d^2*(24*(n : ℤ)+3)) :
    ∃ i j k : ℕ, n = pent i + pent j + pent k := by
  obtain ⟨i, hi⟩ := find_index hd hu hmu
  obtain ⟨j, hj⟩ := find_index hd hv hmv
  obtain ⟨k, hk⟩ := find_index hd hw hmw
  have hscaled : d^2*(24*((pent i : ℤ)+(pent j : ℤ)+(pent k : ℤ))+3) =
      d^2*(24*(n : ℤ)+3) := by
    calc
      _ = d^2*((6*(i : ℤ)-1)^2+(6*(j : ℤ)-1)^2+(6*(k : ℤ)-1)^2) := by
        rw [← pent_identity i, ← pent_identity j, ← pent_identity k]
        ring
      _ = u^2 + v^2 + w^2 := by rw [hi, hj, hk]; ring
      _ = _ := hnorm
  have hend := mul_left_cancel₀ (pow_ne_zero 2 hd.ne') hscaled
  exact ⟨i, j, k, by exact_mod_cast (show (n : ℤ) = (pent i : ℤ)+(pent j : ℤ)+(pent k : ℤ) by omega)⟩

private theorem normShift_mod72 (x : ℤ) : ((6*x-1))^2 % 72 = (24*x+1)%72 := by
  have he : (6*x-1)^2 = (24*x+1) + 36*x*(x-1) := by ring
  have hp : 2 ∣ x*(x-1) := by
    apply Int.dvd_of_emod_eq_zero
    rw [Int.mul_emod]
    rcases (show x%2=0 ∨ x%2=1 by omega) with h | h
    · simp [h]
    · have hx : (x-1)%2=0 := by omega
      simp [hx]
  obtain ⟨q,hq⟩ := hp
  have hd : 36*x*(x-1) = 72*q := by linear_combination 36 * hq
  rw [he, hd, Int.add_mul_emod_self_left]

theorem residue_of_norm (m : ℕ) (x y z : ℤ)
    (hnorm : (6*x-1)^2 + (6*y-1)^2 + (6*z-1)^2 = 24*(m : ℤ)+3) :
    (x+y+z)%3 = (m : ℤ)%3 := by
  have hm := congrArg (fun a : ℤ => a % 72) hnorm
  change ((6*x-1)^2+(6*y-1)^2+(6*z-1)^2)%72 = (24*(m:ℤ)+3)%72 at hm
  rw [Int.add_emod, Int.add_emod ((6*x-1)^2) ((6*y-1)^2),
    normShift_mod72 x, normShift_mod72 y, normShift_mod72 z] at hm
  omega

private theorem integral_all_negative (m : ℕ) (x y z : ℤ)
    (hnorm : (6*x-1)^2 + (6*y-1)^2 + (6*z-1)^2 = 24*(m:ℤ)+3)
    (hxy : (-1 : ℤ) * (6*y-1) ≤ (-1 : ℤ) * (6*x-1))
    (hyz : (-1 : ℤ) * (6*z-1) ≤ (-1 : ℤ) * (6*y-1))
    (hz : 0 ≤ (-1 : ℤ) * (6*z-1)) :
    ∃ i j k : ℕ, 729*m+91 = pent i + pent j + pent k := by
  have hc :
(0 ≤ ((-2 : ℤ) * (6*x-1) + (-7 : ℤ) * (6*y-1) + (-26 : ℤ) * (6*z-1)) ∧ 0 ≤ ((-14 : ℤ) * (6*x-1) + (-22 : ℤ) * (6*y-1) + (7 : ℤ) * (6*z-1)) ∧ 0 ≤ ((-23 : ℤ) * (6*x-1) + (14 : ℤ) * (6*y-1) + (-2 : ℤ) * (6*z-1))) := by omega
  obtain ⟨hA,hB,hC⟩ := hc
  refine realize (729*m+91) 1 ((-2 : ℤ) * (6*x-1) + (-7 : ℤ) * (6*y-1) + (-26 : ℤ) * (6*z-1)) ((-14 : ℤ) * (6*x-1) + (-22 : ℤ) * (6*y-1) + (7 : ℤ) * (6*z-1)) ((-23 : ℤ) * (6*x-1) + (14 : ℤ) * (6*y-1) + (-2 : ℤ) * (6*z-1)) (by decide) hA hB hC ?_ ?_ ?_ ?_
  · omega
  · omega
  · omega
  · push_cast; linear_combination 729 * hnorm

private theorem cone_0_1 (m : ℕ) (x y z : ℤ)
    (hnorm : (6*x-1)^2 + (6*y-1)^2 + (6*z-1)^2 = 24*(m:ℤ)+3)
    (hres : (x+y+z)%3 = 0)
    (hxy : (-1 : ℤ) * (6*y-1) ≤ (-1 : ℤ) * (6*x-1))
    (hyz : (1 : ℤ) * (6*z-1) ≤ (-1 : ℤ) * (6*y-1))
    (hz : 0 ≤ (1 : ℤ) * (6*z-1)) :
    ∃ i j k : ℕ, 729*m+91 = pent i + pent j + pent k := by
  have hc :
(0 ≤ ((-6 : ℤ) * (6*x-1) + (-78 : ℤ) * (6*y-1) + (-21 : ℤ) * (6*z-1)) ∧ 0 ≤ ((-42 : ℤ) * (6*x-1) + (21 : ℤ) * (6*y-1) + (-66 : ℤ) * (6*z-1)) ∧ 0 ≤ ((-69 : ℤ) * (6*x-1) + (-6 : ℤ) * (6*y-1) + (42 : ℤ) * (6*z-1)))
      ∨ (0 ≤ ((8 : ℤ) * (6*x-1) + (-49 : ℤ) * (6*y-1) + (-64 : ℤ) * (6*z-1)) ∧ 0 ≤ ((-16 : ℤ) * (6*x-1) + (-64 : ℤ) * (6*y-1) + (47 : ℤ) * (6*z-1)) ∧ 0 ≤ ((-79 : ℤ) * (6*x-1) + (8 : ℤ) * (6*y-1) + (-16 : ℤ) * (6*z-1)))
      ∨ (0 ≤ ((-16 : ℤ) * (6*x-1) + (41 : ℤ) * (6*y-1) + (68 : ℤ) * (6*z-1)) ∧ 0 ≤ ((23 : ℤ) * (6*x-1) + (-64 : ℤ) * (6*y-1) + (44 : ℤ) * (6*z-1)) ∧ 0 ≤ ((-76 : ℤ) * (6*x-1) + (-28 : ℤ) * (6*y-1) + (-1 : ℤ) * (6*z-1))) := by omega
  rcases hc with ⟨hA,hB,hC⟩ | ⟨hA,hB,hC⟩ | ⟨hA,hB,hC⟩
  · refine realize (729*m+91) 3 ((-6 : ℤ) * (6*x-1) + (-78 : ℤ) * (6*y-1) + (-21 : ℤ) * (6*z-1)) ((-42 : ℤ) * (6*x-1) + (21 : ℤ) * (6*y-1) + (-66 : ℤ) * (6*z-1)) ((-69 : ℤ) * (6*x-1) + (-6 : ℤ) * (6*y-1) + (42 : ℤ) * (6*z-1)) (by decide) hA hB hC ?_ ?_ ?_ ?_
    · omega
    · omega
    · omega
    · push_cast; linear_combination 6561 * hnorm
  · refine realize (729*m+91) 3 ((8 : ℤ) * (6*x-1) + (-49 : ℤ) * (6*y-1) + (-64 : ℤ) * (6*z-1)) ((-16 : ℤ) * (6*x-1) + (-64 : ℤ) * (6*y-1) + (47 : ℤ) * (6*z-1)) ((-79 : ℤ) * (6*x-1) + (8 : ℤ) * (6*y-1) + (-16 : ℤ) * (6*z-1)) (by decide) hA hB hC ?_ ?_ ?_ ?_
    · omega
    · omega
    · omega
    · push_cast; linear_combination 6561 * hnorm
  · refine realize (729*m+91) 3 ((-16 : ℤ) * (6*x-1) + (41 : ℤ) * (6*y-1) + (68 : ℤ) * (6*z-1)) ((23 : ℤ) * (6*x-1) + (-64 : ℤ) * (6*y-1) + (44 : ℤ) * (6*z-1)) ((-76 : ℤ) * (6*x-1) + (-28 : ℤ) * (6*y-1) + (-1 : ℤ) * (6*z-1)) (by decide) hA hB hC ?_ ?_ ?_ ?_
    · omega
    · omega
    · omega
    · push_cast; linear_combination 6561 * hnorm

private theorem cone_0_2 (m : ℕ) (x y z : ℤ)
    (hnorm : (6*x-1)^2 + (6*y-1)^2 + (6*z-1)^2 = 24*(m:ℤ)+3)
    (hres : (x+y+z)%3 = 0)
    (hxy : (1 : ℤ) * (6*y-1) ≤ (-1 : ℤ) * (6*x-1))
    (hyz : (-1 : ℤ) * (6*z-1) ≤ (1 : ℤ) * (6*y-1))
    (hz : 0 ≤ (-1 : ℤ) * (6*z-1)) :
    ∃ i j k : ℕ, 729*m+91 = pent i + pent j + pent k := by
  have hc :
(0 ≤ ((-1 : ℤ) * (6*x-1) + (68 : ℤ) * (6*y-1) + (44 : ℤ) * (6*z-1)) ∧ 0 ≤ ((-28 : ℤ) * (6*x-1) + (41 : ℤ) * (6*y-1) + (-64 : ℤ) * (6*z-1)) ∧ 0 ≤ ((-76 : ℤ) * (6*x-1) + (-16 : ℤ) * (6*y-1) + (23 : ℤ) * (6*z-1))) := by omega
  obtain ⟨hA,hB,hC⟩ := hc
  refine realize (729*m+91) 3 ((-1 : ℤ) * (6*x-1) + (68 : ℤ) * (6*y-1) + (44 : ℤ) * (6*z-1)) ((-28 : ℤ) * (6*x-1) + (41 : ℤ) * (6*y-1) + (-64 : ℤ) * (6*z-1)) ((-76 : ℤ) * (6*x-1) + (-16 : ℤ) * (6*y-1) + (23 : ℤ) * (6*z-1)) (by decide) hA hB hC ?_ ?_ ?_ ?_
  · omega
  · omega
  · omega
  · push_cast; linear_combination 6561 * hnorm

private theorem integral_negative_positive_positive (m : ℕ) (x y z : ℤ)
    (hnorm : (6*x-1)^2 + (6*y-1)^2 + (6*z-1)^2 = 24*(m:ℤ)+3)
    (hxy : (1 : ℤ) * (6*y-1) ≤ (-1 : ℤ) * (6*x-1))
    (hyz : (1 : ℤ) * (6*z-1) ≤ (1 : ℤ) * (6*y-1))
    (hz : 0 ≤ (1 : ℤ) * (6*z-1)) :
    ∃ i j k : ℕ, 729*m+91 = pent i + pent j + pent k := by
  have hc :
(0 ≤ ((-2 : ℤ) * (6*x-1) + (26 : ℤ) * (6*y-1) + (7 : ℤ) * (6*z-1)) ∧ 0 ≤ ((-14 : ℤ) * (6*x-1) + (-7 : ℤ) * (6*y-1) + (22 : ℤ) * (6*z-1)) ∧ 0 ≤ ((-23 : ℤ) * (6*x-1) + (2 : ℤ) * (6*y-1) + (-14 : ℤ) * (6*z-1))) := by omega
  obtain ⟨hA,hB,hC⟩ := hc
  refine realize (729*m+91) 1 ((-2 : ℤ) * (6*x-1) + (26 : ℤ) * (6*y-1) + (7 : ℤ) * (6*z-1)) ((-14 : ℤ) * (6*x-1) + (-7 : ℤ) * (6*y-1) + (22 : ℤ) * (6*z-1)) ((-23 : ℤ) * (6*x-1) + (2 : ℤ) * (6*y-1) + (-14 : ℤ) * (6*z-1)) (by decide) hA hB hC ?_ ?_ ?_ ?_
  · omega
  · omega
  · omega
  · push_cast; linear_combination 729 * hnorm

private theorem cone_0_4 (m : ℕ) (x y z : ℤ)
    (hnorm : (6*x-1)^2 + (6*y-1)^2 + (6*z-1)^2 = 24*(m:ℤ)+3)
    (hres : (x+y+z)%3 = 0)
    (hxy : (-1 : ℤ) * (6*y-1) ≤ (1 : ℤ) * (6*x-1))
    (hyz : (-1 : ℤ) * (6*z-1) ≤ (-1 : ℤ) * (6*y-1))
    (hz : 0 ≤ (-1 : ℤ) * (6*z-1)) :
    ∃ i j k : ℕ, 729*m+91 = pent i + pent j + pent k := by
  have hc :
(0 ≤ ((20 : ℤ) * (6*x-1) + (-55 : ℤ) * (6*y-1) + (56 : ℤ) * (6*z-1)) ∧ 0 ≤ ((44 : ℤ) * (6*x-1) + (-40 : ℤ) * (6*y-1) + (-55 : ℤ) * (6*z-1)) ∧ 0 ≤ ((65 : ℤ) * (6*x-1) + (44 : ℤ) * (6*y-1) + (20 : ℤ) * (6*z-1))) := by omega
  obtain ⟨hA,hB,hC⟩ := hc
  refine realize (729*m+91) 3 ((20 : ℤ) * (6*x-1) + (-55 : ℤ) * (6*y-1) + (56 : ℤ) * (6*z-1)) ((44 : ℤ) * (6*x-1) + (-40 : ℤ) * (6*y-1) + (-55 : ℤ) * (6*z-1)) ((65 : ℤ) * (6*x-1) + (44 : ℤ) * (6*y-1) + (20 : ℤ) * (6*z-1)) (by decide) hA hB hC ?_ ?_ ?_ ?_
  · omega
  · omega
  · omega
  · push_cast; linear_combination 6561 * hnorm

private theorem integral_positive_negative_positive (m : ℕ) (x y z : ℤ)
    (hnorm : (6*x-1)^2 + (6*y-1)^2 + (6*z-1)^2 = 24*(m:ℤ)+3)
    (hxy : (-1 : ℤ) * (6*y-1) ≤ (1 : ℤ) * (6*x-1))
    (hyz : (1 : ℤ) * (6*z-1) ≤ (-1 : ℤ) * (6*y-1))
    (hz : 0 ≤ (1 : ℤ) * (6*z-1)) :
    ∃ i j k : ℕ, 729*m+91 = pent i + pent j + pent k := by
  have hc :
(0 ≤ ((2 : ℤ) * (6*x-1) + (-26 : ℤ) * (6*y-1) + (7 : ℤ) * (6*z-1)) ∧ 0 ≤ ((14 : ℤ) * (6*x-1) + (7 : ℤ) * (6*y-1) + (22 : ℤ) * (6*z-1)) ∧ 0 ≤ ((23 : ℤ) * (6*x-1) + (-2 : ℤ) * (6*y-1) + (-14 : ℤ) * (6*z-1))) := by omega
  obtain ⟨hA,hB,hC⟩ := hc
  refine realize (729*m+91) 1 ((2 : ℤ) * (6*x-1) + (-26 : ℤ) * (6*y-1) + (7 : ℤ) * (6*z-1)) ((14 : ℤ) * (6*x-1) + (7 : ℤ) * (6*y-1) + (22 : ℤ) * (6*z-1)) ((23 : ℤ) * (6*x-1) + (-2 : ℤ) * (6*y-1) + (-14 : ℤ) * (6*z-1)) (by decide) hA hB hC ?_ ?_ ?_ ?_
  · omega
  · omega
  · omega
  · push_cast; linear_combination 729 * hnorm

private theorem integral_positive_positive_negative (m : ℕ) (x y z : ℤ)
    (hnorm : (6*x-1)^2 + (6*y-1)^2 + (6*z-1)^2 = 24*(m:ℤ)+3)
    (hxy : (1 : ℤ) * (6*y-1) ≤ (1 : ℤ) * (6*x-1))
    (hyz : (-1 : ℤ) * (6*z-1) ≤ (1 : ℤ) * (6*y-1))
    (hz : 0 ≤ (-1 : ℤ) * (6*z-1)) :
    ∃ i j k : ℕ, 729*m+91 = pent i + pent j + pent k := by
  have hc :
(0 ≤ ((2 : ℤ) * (6*x-1) + (7 : ℤ) * (6*y-1) + (-26 : ℤ) * (6*z-1)) ∧ 0 ≤ ((14 : ℤ) * (6*x-1) + (22 : ℤ) * (6*y-1) + (7 : ℤ) * (6*z-1)) ∧ 0 ≤ ((23 : ℤ) * (6*x-1) + (-14 : ℤ) * (6*y-1) + (-2 : ℤ) * (6*z-1))) := by omega
  obtain ⟨hA,hB,hC⟩ := hc
  refine realize (729*m+91) 1 ((2 : ℤ) * (6*x-1) + (7 : ℤ) * (6*y-1) + (-26 : ℤ) * (6*z-1)) ((14 : ℤ) * (6*x-1) + (22 : ℤ) * (6*y-1) + (7 : ℤ) * (6*z-1)) ((23 : ℤ) * (6*x-1) + (-14 : ℤ) * (6*y-1) + (-2 : ℤ) * (6*z-1)) (by decide) hA hB hC ?_ ?_ ?_ ?_
  · omega
  · omega
  · omega
  · push_cast; linear_combination 729 * hnorm

private theorem cone_0_7 (m : ℕ) (x y z : ℤ)
    (hnorm : (6*x-1)^2 + (6*y-1)^2 + (6*z-1)^2 = 24*(m:ℤ)+3)
    (hres : (x+y+z)%3 = 0)
    (hxy : (1 : ℤ) * (6*y-1) ≤ (1 : ℤ) * (6*x-1))
    (hyz : (1 : ℤ) * (6*z-1) ≤ (1 : ℤ) * (6*y-1))
    (hz : 0 ≤ (1 : ℤ) * (6*z-1)) :
    ∃ i j k : ℕ, 729*m+91 = pent i + pent j + pent k := by
  have hc :
(0 ≤ ((17 : ℤ) * (6*x-1) + (56 : ℤ) * (6*y-1) + (56 : ℤ) * (6*z-1)) ∧ 0 ≤ ((56 : ℤ) * (6*x-1) + (-49 : ℤ) * (6*y-1) + (32 : ℤ) * (6*z-1)) ∧ 0 ≤ ((56 : ℤ) * (6*x-1) + (32 : ℤ) * (6*y-1) + (-49 : ℤ) * (6*z-1))) := by omega
  obtain ⟨hA,hB,hC⟩ := hc
  refine realize (729*m+91) 3 ((17 : ℤ) * (6*x-1) + (56 : ℤ) * (6*y-1) + (56 : ℤ) * (6*z-1)) ((56 : ℤ) * (6*x-1) + (-49 : ℤ) * (6*y-1) + (32 : ℤ) * (6*z-1)) ((56 : ℤ) * (6*x-1) + (32 : ℤ) * (6*y-1) + (-49 : ℤ) * (6*z-1)) (by decide) hA hB hC ?_ ?_ ?_ ?_
  · omega
  · omega
  · omega
  · push_cast; linear_combination 6561 * hnorm

private theorem cone_2_1 (m : ℕ) (x y z : ℤ)
    (hnorm : (6*x-1)^2 + (6*y-1)^2 + (6*z-1)^2 = 24*(m:ℤ)+3)
    (hres : (x+y+z)%3 = 2)
    (hxy : (-1 : ℤ) * (6*y-1) ≤ (-1 : ℤ) * (6*x-1))
    (hyz : (1 : ℤ) * (6*z-1) ≤ (-1 : ℤ) * (6*y-1))
    (hz : 0 ≤ (1 : ℤ) * (6*z-1)) :
    ∃ i j k : ℕ, 729*m+91 = pent i + pent j + pent k := by
  have hc :
(0 ≤ ((-20 : ℤ) * (6*x-1) + (-56 : ℤ) * (6*y-1) + (55 : ℤ) * (6*z-1)) ∧ 0 ≤ ((-44 : ℤ) * (6*x-1) + (55 : ℤ) * (6*y-1) + (40 : ℤ) * (6*z-1)) ∧ 0 ≤ ((-65 : ℤ) * (6*x-1) + (-20 : ℤ) * (6*y-1) + (-44 : ℤ) * (6*z-1)))
      ∨ (0 ≤ ((-21 : ℤ) * (6*x-1) + (-6 : ℤ) * (6*y-1) + (-78 : ℤ) * (6*z-1)) ∧ 0 ≤ ((42 : ℤ) * (6*x-1) + (-69 : ℤ) * (6*y-1) + (-6 : ℤ) * (6*z-1)) ∧ 0 ≤ ((-66 : ℤ) * (6*x-1) + (-42 : ℤ) * (6*y-1) + (21 : ℤ) * (6*z-1))) := by omega
  rcases hc with ⟨hA,hB,hC⟩ | ⟨hA,hB,hC⟩
  · refine realize (729*m+91) 3 ((-20 : ℤ) * (6*x-1) + (-56 : ℤ) * (6*y-1) + (55 : ℤ) * (6*z-1)) ((-44 : ℤ) * (6*x-1) + (55 : ℤ) * (6*y-1) + (40 : ℤ) * (6*z-1)) ((-65 : ℤ) * (6*x-1) + (-20 : ℤ) * (6*y-1) + (-44 : ℤ) * (6*z-1)) (by decide) hA hB hC ?_ ?_ ?_ ?_
    · omega
    · omega
    · omega
    · push_cast; linear_combination 6561 * hnorm
  · refine realize (729*m+91) 3 ((-21 : ℤ) * (6*x-1) + (-6 : ℤ) * (6*y-1) + (-78 : ℤ) * (6*z-1)) ((42 : ℤ) * (6*x-1) + (-69 : ℤ) * (6*y-1) + (-6 : ℤ) * (6*z-1)) ((-66 : ℤ) * (6*x-1) + (-42 : ℤ) * (6*y-1) + (21 : ℤ) * (6*z-1)) (by decide) hA hB hC ?_ ?_ ?_ ?_
    · omega
    · omega
    · omega
    · push_cast; linear_combination 6561 * hnorm

private theorem cone_2_2 (m : ℕ) (x y z : ℤ)
    (hnorm : (6*x-1)^2 + (6*y-1)^2 + (6*z-1)^2 = 24*(m:ℤ)+3)
    (hres : (x+y+z)%3 = 2)
    (hxy : (1 : ℤ) * (6*y-1) ≤ (-1 : ℤ) * (6*x-1))
    (hyz : (-1 : ℤ) * (6*z-1) ≤ (1 : ℤ) * (6*y-1))
    (hz : 0 ≤ (-1 : ℤ) * (6*z-1)) :
    ∃ i j k : ℕ, 729*m+91 = pent i + pent j + pent k := by
  have hc :
(0 ≤ ((-20 : ℤ) * (6*x-1) + (55 : ℤ) * (6*y-1) + (-56 : ℤ) * (6*z-1)) ∧ 0 ≤ ((-44 : ℤ) * (6*x-1) + (40 : ℤ) * (6*y-1) + (55 : ℤ) * (6*z-1)) ∧ 0 ≤ ((-65 : ℤ) * (6*x-1) + (-44 : ℤ) * (6*y-1) + (-20 : ℤ) * (6*z-1))) := by omega
  obtain ⟨hA,hB,hC⟩ := hc
  refine realize (729*m+91) 3 ((-20 : ℤ) * (6*x-1) + (55 : ℤ) * (6*y-1) + (-56 : ℤ) * (6*z-1)) ((-44 : ℤ) * (6*x-1) + (40 : ℤ) * (6*y-1) + (55 : ℤ) * (6*z-1)) ((-65 : ℤ) * (6*x-1) + (-44 : ℤ) * (6*y-1) + (-20 : ℤ) * (6*z-1)) (by decide) hA hB hC ?_ ?_ ?_ ?_
  · omega
  · omega
  · omega
  · push_cast; linear_combination 6561 * hnorm

private theorem cone_2_4 (m : ℕ) (x y z : ℤ)
    (hnorm : (6*x-1)^2 + (6*y-1)^2 + (6*z-1)^2 = 24*(m:ℤ)+3)
    (hres : (x+y+z)%3 = 2)
    (hxy : (-1 : ℤ) * (6*y-1) ≤ (1 : ℤ) * (6*x-1))
    (hyz : (-1 : ℤ) * (6*z-1) ≤ (-1 : ℤ) * (6*y-1))
    (hz : 0 ≤ (-1 : ℤ) * (6*z-1)) :
    ∃ i j k : ℕ, 729*m+91 = pent i + pent j + pent k := by
  have hc :
(0 ≤ ((1 : ℤ) * (6*x-1) + (-68 : ℤ) * (6*y-1) + (-44 : ℤ) * (6*z-1)) ∧ 0 ≤ ((28 : ℤ) * (6*x-1) + (-41 : ℤ) * (6*y-1) + (64 : ℤ) * (6*z-1)) ∧ 0 ≤ ((76 : ℤ) * (6*x-1) + (16 : ℤ) * (6*y-1) + (-23 : ℤ) * (6*z-1))) := by omega
  obtain ⟨hA,hB,hC⟩ := hc
  refine realize (729*m+91) 3 ((1 : ℤ) * (6*x-1) + (-68 : ℤ) * (6*y-1) + (-44 : ℤ) * (6*z-1)) ((28 : ℤ) * (6*x-1) + (-41 : ℤ) * (6*y-1) + (64 : ℤ) * (6*z-1)) ((76 : ℤ) * (6*x-1) + (16 : ℤ) * (6*y-1) + (-23 : ℤ) * (6*z-1)) (by decide) hA hB hC ?_ ?_ ?_ ?_
  · omega
  · omega
  · omega
  · push_cast; linear_combination 6561 * hnorm

private theorem cone_2_7 (m : ℕ) (x y z : ℤ)
    (hnorm : (6*x-1)^2 + (6*y-1)^2 + (6*z-1)^2 = 24*(m:ℤ)+3)
    (hres : (x+y+z)%3 = 2)
    (hxy : (1 : ℤ) * (6*y-1) ≤ (1 : ℤ) * (6*x-1))
    (hyz : (1 : ℤ) * (6*z-1) ≤ (1 : ℤ) * (6*y-1))
    (hz : 0 ≤ (1 : ℤ) * (6*z-1)) :
    ∃ i j k : ℕ, 729*m+91 = pent i + pent j + pent k := by
  have hc :
(0 ≤ ((6 : ℤ) * (6*x-1) + (21 : ℤ) * (6*y-1) + (-78 : ℤ) * (6*z-1)) ∧ 0 ≤ ((42 : ℤ) * (6*x-1) + (66 : ℤ) * (6*y-1) + (21 : ℤ) * (6*z-1)) ∧ 0 ≤ ((69 : ℤ) * (6*x-1) + (-42 : ℤ) * (6*y-1) + (-6 : ℤ) * (6*z-1)))
      ∨ (0 ≤ ((-8 : ℤ) * (6*x-1) + (16 : ℤ) * (6*y-1) + (79 : ℤ) * (6*z-1)) ∧ 0 ≤ ((49 : ℤ) * (6*x-1) + (64 : ℤ) * (6*y-1) + (-8 : ℤ) * (6*z-1)) ∧ 0 ≤ ((64 : ℤ) * (6*x-1) + (-47 : ℤ) * (6*y-1) + (16 : ℤ) * (6*z-1))) := by omega
  rcases hc with ⟨hA,hB,hC⟩ | ⟨hA,hB,hC⟩
  · refine realize (729*m+91) 3 ((6 : ℤ) * (6*x-1) + (21 : ℤ) * (6*y-1) + (-78 : ℤ) * (6*z-1)) ((42 : ℤ) * (6*x-1) + (66 : ℤ) * (6*y-1) + (21 : ℤ) * (6*z-1)) ((69 : ℤ) * (6*x-1) + (-42 : ℤ) * (6*y-1) + (-6 : ℤ) * (6*z-1)) (by decide) hA hB hC ?_ ?_ ?_ ?_
    · omega
    · omega
    · omega
    · push_cast; linear_combination 6561 * hnorm
  · refine realize (729*m+91) 3 ((-8 : ℤ) * (6*x-1) + (16 : ℤ) * (6*y-1) + (79 : ℤ) * (6*z-1)) ((49 : ℤ) * (6*x-1) + (64 : ℤ) * (6*y-1) + (-8 : ℤ) * (6*z-1)) ((64 : ℤ) * (6*x-1) + (-47 : ℤ) * (6*y-1) + (16 : ℤ) * (6*z-1)) (by decide) hA hB hC ?_ ?_ ?_ ?_
    · omega
    · omega
    · omega
    · push_cast; linear_combination 6561 * hnorm

theorem ordered_lift (m : ℕ) (x y z : ℤ)
    (hnorm : (6*x-1)^2 + (6*y-1)^2 + (6*z-1)^2 = 24*(m:ℤ)+3)
    (hmod : (m : ℤ)%3 ≠ 1)
    (hxy : |(6*y-1)| ≤ |(6*x-1)|)
    (hyz : |(6*z-1)| ≤ |(6*y-1)|) :
    ∃ i j k : ℕ, 729*m+91 = pent i + pent j + pent k := by
  have hres := residue_of_norm m x y z hnorm
  have hr : (x+y+z)%3 = 0 ∨ (x+y+z)%3 = 2 := by omega
  rcases hr with hr | hr
  · by_cases hx : 0 ≤ (6*x-1)
    · simp only [abs_of_nonneg hx] at hxy hyz
      by_cases hy : 0 ≤ (6*y-1)
      · simp only [abs_of_nonneg hy] at hxy hyz
        by_cases hz : 0 ≤ (6*z-1)
        · simp only [abs_of_nonneg hz] at hxy hyz
          apply cone_0_7 m x y z hnorm hr <;> omega
        · simp only [abs_of_nonpos (le_of_not_ge hz)] at hxy hyz
          apply integral_positive_positive_negative m x y z hnorm <;> omega
      · simp only [abs_of_nonpos (le_of_not_ge hy)] at hxy hyz
        by_cases hz : 0 ≤ (6*z-1)
        · simp only [abs_of_nonneg hz] at hxy hyz
          apply integral_positive_negative_positive m x y z hnorm <;> omega
        · simp only [abs_of_nonpos (le_of_not_ge hz)] at hxy hyz
          apply cone_0_4 m x y z hnorm hr <;> omega
    · simp only [abs_of_nonpos (le_of_not_ge hx)] at hxy hyz
      by_cases hy : 0 ≤ (6*y-1)
      · simp only [abs_of_nonneg hy] at hxy hyz
        by_cases hz : 0 ≤ (6*z-1)
        · simp only [abs_of_nonneg hz] at hxy hyz
          apply integral_negative_positive_positive m x y z hnorm <;> omega
        · simp only [abs_of_nonpos (le_of_not_ge hz)] at hxy hyz
          apply cone_0_2 m x y z hnorm hr <;> omega
      · simp only [abs_of_nonpos (le_of_not_ge hy)] at hxy hyz
        by_cases hz : 0 ≤ (6*z-1)
        · simp only [abs_of_nonneg hz] at hxy hyz
          apply cone_0_1 m x y z hnorm hr <;> omega
        · simp only [abs_of_nonpos (le_of_not_ge hz)] at hxy hyz
          apply integral_all_negative m x y z hnorm <;> omega
  · by_cases hx : 0 ≤ (6*x-1)
    · simp only [abs_of_nonneg hx] at hxy hyz
      by_cases hy : 0 ≤ (6*y-1)
      · simp only [abs_of_nonneg hy] at hxy hyz
        by_cases hz : 0 ≤ (6*z-1)
        · simp only [abs_of_nonneg hz] at hxy hyz
          apply cone_2_7 m x y z hnorm hr <;> omega
        · simp only [abs_of_nonpos (le_of_not_ge hz)] at hxy hyz
          apply integral_positive_positive_negative m x y z hnorm <;> omega
      · simp only [abs_of_nonpos (le_of_not_ge hy)] at hxy hyz
        by_cases hz : 0 ≤ (6*z-1)
        · simp only [abs_of_nonneg hz] at hxy hyz
          apply integral_positive_negative_positive m x y z hnorm <;> omega
        · simp only [abs_of_nonpos (le_of_not_ge hz)] at hxy hyz
          apply cone_2_4 m x y z hnorm hr <;> omega
    · simp only [abs_of_nonpos (le_of_not_ge hx)] at hxy hyz
      by_cases hy : 0 ≤ (6*y-1)
      · simp only [abs_of_nonneg hy] at hxy hyz
        by_cases hz : 0 ≤ (6*z-1)
        · simp only [abs_of_nonneg hz] at hxy hyz
          apply integral_negative_positive_positive m x y z hnorm <;> omega
        · simp only [abs_of_nonpos (le_of_not_ge hz)] at hxy hyz
          apply cone_2_2 m x y z hnorm hr <;> omega
      · simp only [abs_of_nonpos (le_of_not_ge hy)] at hxy hyz
        by_cases hz : 0 ≤ (6*z-1)
        · simp only [abs_of_nonneg hz] at hxy hyz
          apply cone_2_1 m x y z hnorm hr <;> omega
        · simp only [abs_of_nonpos (le_of_not_ge hz)] at hxy hyz
          apply integral_all_negative m x y z hnorm <;> omega

theorem lift_from_generalized (m : ℕ) (hmod : (m : ℤ)%3 ≠ 1)
    (hexists : ∃ x y z : ℤ, (6*x-1)^2 + (6*y-1)^2 + (6*z-1)^2 = 24*(m:ℤ)+3) :
    ∃ i j k : ℕ, 729*m+91 = pent i + pent j + pent k := by
  obtain ⟨x,y,z,hn⟩ := hexists
  rcases le_total |(6*y-1)| |(6*x-1)| with h | h
  · rcases le_total |(6*z-1)| |(6*y-1)| with hs | hs
    · exact ordered_lift m x y z hn hmod h hs
    · rcases le_total |(6*z-1)| |(6*x-1)| with ht | ht
      · exact ordered_lift m x z y (by simpa only [add_assoc, add_comm, add_left_comm] using hn) hmod ht hs
      · exact ordered_lift m z x y (by simpa only [add_assoc, add_comm, add_left_comm] using hn) hmod ht h
  · rcases le_total |(6*z-1)| |(6*x-1)| with hs | hs
    · exact ordered_lift m y x z (by simpa only [add_assoc, add_comm, add_left_comm] using hn) hmod h hs
    · rcases le_total |(6*z-1)| |(6*y-1)| with ht | ht
      · exact ordered_lift m y z x (by simpa only [add_assoc, add_comm, add_left_comm] using hn) hmod ht hs
      · exact ordered_lift m z y x (by simpa only [add_assoc, add_comm, add_left_comm] using hn) hmod ht h

private theorem square_mod3 (a : ℕ) :
    (a%3=0 ∧ a^2%3=0) ∨ (a%3≠0 ∧ a^2%3=1) := by
  rcases (show a%3=0 ∨ a%3=1 ∨ a%3=2 from by omega) with h | h | h <;>
    simp [h, pow_two, Nat.mul_mod a a 3]

private theorem shifted_root (a : ℕ) (hodd : Odd a) (ha : a%3≠0) :
    ∃ x : ℤ, (6*x-1)^2 = (a : ℤ)^2 := by
  obtain ⟨t, ht⟩ := hodd
  have h : (a:ℤ)%6=1 ∨ (a:ℤ)%6=5 := by omega
  rcases h with h | h
  · let x := (-(a:ℤ)+1)/6
    have he : (6*x-1) = -(a:ℤ) := by unfold x; omega
    exact ⟨x, by rw [he]; ring⟩
  · let x := ((a:ℤ)+1)/6
    have he : (6*x-1) = (a:ℤ) := by unfold x; omega
    exact ⟨x, by rw [he]⟩

/-- Only the classical existence of three odd squares is needed for these two residue classes. -/
theorem progression_of_three_odd_squares (m : ℕ) (hmod : (m:ℤ)%3 ≠ 1)
    (hsq : ∀ n : ℕ, n%8 = 3 →
      ∃ a b c : ℕ, Odd a ∧ Odd b ∧ Odd c ∧ a^2+b^2+c^2=n) :
    ∃ i j k : ℕ, 729*m+91 = pent i+pent j+pent k := by
  obtain ⟨a,b,c,ha,hb,hc,hsum⟩ := hsq (24*m+3) (by omega)
  have h3 : ((a^2%3+b^2%3)+c^2%3)%3 = 0 := by omega
  have hn3 : a%3 ≠ 0 ∧ b%3 ≠ 0 ∧ c%3 ≠ 0 := by
    rcases square_mod3 a with ⟨ha3,ha'⟩ | ⟨ha3,ha'⟩ <;>
    rcases square_mod3 b with ⟨hb3,hb'⟩ | ⟨hb3,hb'⟩ <;>
    rcases square_mod3 c with ⟨hc3,hc'⟩ | ⟨hc3,hc'⟩ <;> try omega
    obtain ⟨a',rfl⟩ := Nat.dvd_of_mod_eq_zero ha3
    obtain ⟨b',rfl⟩ := Nat.dvd_of_mod_eq_zero hb3
    obtain ⟨c',rfl⟩ := Nat.dvd_of_mod_eq_zero hc3
    have hd : 24*m+3 = 9*(a'^2+b'^2+c'^2) := by rw [← hsum]; ring
    omega
  obtain ⟨x,hx⟩ := shifted_root a ha hn3.1
  obtain ⟨y,hy⟩ := shifted_root b hb hn3.2.1
  obtain ⟨z,hz⟩ := shifted_root c hc hn3.2.2
  refine lift_from_generalized m hmod ⟨x,y,z,?_⟩
  rw [hx,hy,hz]
  exact_mod_cast hsum


private theorem one_mod_three_negative_positive_negative (m : ℕ) (x y z : ℤ)
    (hnorm : (6*x-1)^2 + (6*y-1)^2 + (6*z-1)^2 = 24*(m:ℤ)+3)
    (hres : (x+y+z)%3 = 1)
    (hxy : (1 : ℤ) * (6*y-1) ≤ (-1 : ℤ) * (6*x-1))
    (hyz : (-1 : ℤ) * (6*z-1) ≤ (1 : ℤ) * (6*y-1))
    (hz : 0 ≤ (-1 : ℤ) * (6*z-1)) :
    ∃ i j k : ℕ, 729*m+91 = pent i + pent j + pent k := by
  have hcover :
      (0 ≤ ((-2 : ℤ) * (6*x-1) + (-7 : ℤ) * (6*y-1) + (-26 : ℤ) * (6*z-1)) ∧ 0 ≤ ((-14 : ℤ) * (6*x-1) + (-22 : ℤ) * (6*y-1) + (7 : ℤ) * (6*z-1)) ∧ 0 ≤ ((-23 : ℤ) * (6*x-1) + (14 : ℤ) * (6*y-1) + (-2 : ℤ) * (6*z-1)))
      ∨ (0 ≤ ((2 : ℤ) * (6*x-1) + (25 : ℤ) * (6*y-1) + (10 : ℤ) * (6*z-1)) ∧ 0 ≤ ((-10 : ℤ) * (6*x-1) + (10 : ℤ) * (6*y-1) + (-23 : ℤ) * (6*z-1)) ∧ 0 ≤ ((-25 : ℤ) * (6*x-1) + (-2 : ℤ) * (6*y-1) + (10 : ℤ) * (6*z-1))) := by omega
  rcases hcover with ⟨hA,hB,hC⟩ | ⟨hA,hB,hC⟩
  · refine realize (729*m+91) 1
      ((-2 : ℤ) * (6*x-1) + (-7 : ℤ) * (6*y-1) + (-26 : ℤ) * (6*z-1))
      ((-14 : ℤ) * (6*x-1) + (-22 : ℤ) * (6*y-1) + (7 : ℤ) * (6*z-1))
      ((-23 : ℤ) * (6*x-1) + (14 : ℤ) * (6*y-1) + (-2 : ℤ) * (6*z-1))
      (by decide) hA hB hC ?_ ?_ ?_ ?_
    · omega
    · omega
    · omega
    · push_cast; linear_combination 729 * hnorm
  · refine realize (729*m+91) 1
      ((2 : ℤ) * (6*x-1) + (25 : ℤ) * (6*y-1) + (10 : ℤ) * (6*z-1))
      ((-10 : ℤ) * (6*x-1) + (10 : ℤ) * (6*y-1) + (-23 : ℤ) * (6*z-1))
      ((-25 : ℤ) * (6*x-1) + (-2 : ℤ) * (6*y-1) + (10 : ℤ) * (6*z-1))
      (by decide) hA hB hC ?_ ?_ ?_ ?_
    · omega
    · omega
    · omega
    · push_cast; linear_combination 729 * hnorm

private theorem one_mod_three_positive_negative_negative (m : ℕ) (x y z : ℤ)
    (hnorm : (6*x-1)^2 + (6*y-1)^2 + (6*z-1)^2 = 24*(m:ℤ)+3)
    (hres : (x+y+z)%3 = 1)
    (hxy : (-1 : ℤ) * (6*y-1) ≤ (1 : ℤ) * (6*x-1))
    (hyz : (-1 : ℤ) * (6*z-1) ≤ (-1 : ℤ) * (6*y-1))
    (hz : 0 ≤ (-1 : ℤ) * (6*z-1)) :
    ∃ i j k : ℕ, 729*m+91 = pent i + pent j + pent k := by
  have hcover :
      (0 ≤ ((-2 : ℤ) * (6*x-1) + (-25 : ℤ) * (6*y-1) + (10 : ℤ) * (6*z-1)) ∧ 0 ≤ ((10 : ℤ) * (6*x-1) + (-10 : ℤ) * (6*y-1) + (-23 : ℤ) * (6*z-1)) ∧ 0 ≤ ((25 : ℤ) * (6*x-1) + (2 : ℤ) * (6*y-1) + (10 : ℤ) * (6*z-1)))
      ∨ (0 ≤ ((2 : ℤ) * (6*x-1) + (-26 : ℤ) * (6*y-1) + (7 : ℤ) * (6*z-1)) ∧ 0 ≤ ((14 : ℤ) * (6*x-1) + (7 : ℤ) * (6*y-1) + (22 : ℤ) * (6*z-1)) ∧ 0 ≤ ((23 : ℤ) * (6*x-1) + (-2 : ℤ) * (6*y-1) + (-14 : ℤ) * (6*z-1))) := by omega
  rcases hcover with ⟨hA,hB,hC⟩ | ⟨hA,hB,hC⟩
  · refine realize (729*m+91) 1
      ((-2 : ℤ) * (6*x-1) + (-25 : ℤ) * (6*y-1) + (10 : ℤ) * (6*z-1))
      ((10 : ℤ) * (6*x-1) + (-10 : ℤ) * (6*y-1) + (-23 : ℤ) * (6*z-1))
      ((25 : ℤ) * (6*x-1) + (2 : ℤ) * (6*y-1) + (10 : ℤ) * (6*z-1))
      (by decide) hA hB hC ?_ ?_ ?_ ?_
    · omega
    · omega
    · omega
    · push_cast; linear_combination 729 * hnorm
  · refine realize (729*m+91) 1
      ((2 : ℤ) * (6*x-1) + (-26 : ℤ) * (6*y-1) + (7 : ℤ) * (6*z-1))
      ((14 : ℤ) * (6*x-1) + (7 : ℤ) * (6*y-1) + (22 : ℤ) * (6*z-1))
      ((23 : ℤ) * (6*x-1) + (-2 : ℤ) * (6*y-1) + (-14 : ℤ) * (6*z-1))
      (by decide) hA hB hC ?_ ?_ ?_ ?_
    · omega
    · omega
    · omega
    · push_cast; linear_combination 729 * hnorm

private theorem mod9_1_1_all_positive (m : ℕ) (x y z : ℤ)
    (hnorm : (6*x-1)^2 + (6*y-1)^2 + (6*z-1)^2 = 24*(m:ℤ)+3)
    (hres : (x+y+z)%3 = 1)
    (h0 : (-2*x-2*y+z)%9 = 1)
    (h1 : (-2*x+y-2*z)%9 = 1)
    (hxy : (1 : ℤ) * (6*y-1) ≤ (1 : ℤ) * (6*x-1))
    (hyz : (1 : ℤ) * (6*z-1) ≤ (1 : ℤ) * (6*y-1))
    (hz : 0 ≤ (1 : ℤ) * (6*z-1)) :
    ∃ i j k : ℕ, 729*m+91 = pent i + pent j + pent k := by
  have hcover :
      (0 ≤ ((-2 : ℤ) * (6*x-1) + (25 : ℤ) * (6*y-1) + (-10 : ℤ) * (6*z-1)) ∧ 0 ≤ ((10 : ℤ) * (6*x-1) + (10 : ℤ) * (6*y-1) + (23 : ℤ) * (6*z-1)) ∧ 0 ≤ ((25 : ℤ) * (6*x-1) + (-2 : ℤ) * (6*y-1) + (-10 : ℤ) * (6*z-1)))
      ∨ (0 ≤ ((46 : ℤ) * (6*x-1) + (-218 : ℤ) * (6*y-1) + (97 : ℤ) * (6*z-1)) ∧ 0 ≤ ((127 : ℤ) * (6*x-1) + (106 : ℤ) * (6*y-1) + (178 : ℤ) * (6*z-1)) ∧ 0 ≤ ((202 : ℤ) * (6*x-1) + (-17 : ℤ) * (6*y-1) + (-134 : ℤ) * (6*z-1))) := by omega
  rcases hcover with ⟨hA,hB,hC⟩ | ⟨hA,hB,hC⟩
  · refine realize (729*m+91) 1
      ((-2 : ℤ) * (6*x-1) + (25 : ℤ) * (6*y-1) + (-10 : ℤ) * (6*z-1))
      ((10 : ℤ) * (6*x-1) + (10 : ℤ) * (6*y-1) + (23 : ℤ) * (6*z-1))
      ((25 : ℤ) * (6*x-1) + (-2 : ℤ) * (6*y-1) + (-10 : ℤ) * (6*z-1))
      (by decide) hA hB hC ?_ ?_ ?_ ?_
    · omega
    · omega
    · omega
    · push_cast; linear_combination 729 * hnorm
  · refine realize (729*m+91) 9
      ((46 : ℤ) * (6*x-1) + (-218 : ℤ) * (6*y-1) + (97 : ℤ) * (6*z-1))
      ((127 : ℤ) * (6*x-1) + (106 : ℤ) * (6*y-1) + (178 : ℤ) * (6*z-1))
      ((202 : ℤ) * (6*x-1) + (-17 : ℤ) * (6*y-1) + (-134 : ℤ) * (6*z-1))
      (by decide) hA hB hC ?_ ?_ ?_ ?_
    · omega
    · omega
    · omega
    · push_cast; linear_combination 59049 * hnorm

private theorem mod9_1_4_negative_negative_positive (m : ℕ) (x y z : ℤ)
    (hnorm : (6*x-1)^2 + (6*y-1)^2 + (6*z-1)^2 = 24*(m:ℤ)+3)
    (hres : (x+y+z)%3 = 1)
    (h0 : (-2*x-2*y+z)%9 = 1)
    (h1 : (-2*x+y-2*z)%9 = 4)
    (hxy : (-1 : ℤ) * (6*y-1) ≤ (-1 : ℤ) * (6*x-1))
    (hyz : (1 : ℤ) * (6*z-1) ≤ (-1 : ℤ) * (6*y-1))
    (hz : 0 ≤ (1 : ℤ) * (6*z-1)) :
    ∃ i j k : ℕ, 729*m+91 = pent i + pent j + pent k := by
  have hcover :
      (0 ≤ ((2 : ℤ) * (6*x-1) + (10 : ℤ) * (6*y-1) + (25 : ℤ) * (6*z-1)) ∧ 0 ≤ ((-10 : ℤ) * (6*x-1) + (-23 : ℤ) * (6*y-1) + (10 : ℤ) * (6*z-1)) ∧ 0 ≤ ((-25 : ℤ) * (6*x-1) + (10 : ℤ) * (6*y-1) + (-2 : ℤ) * (6*z-1)))
      ∨ (0 ≤ ((-74 : ℤ) * (6*x-1) + (-143 : ℤ) * (6*y-1) + (-182 : ℤ) * (6*z-1)) ∧ 0 ≤ ((-143 : ℤ) * (6*x-1) + (-122 : ℤ) * (6*y-1) + (154 : ℤ) * (6*z-1)) ∧ 0 ≤ ((-182 : ℤ) * (6*x-1) + (154 : ℤ) * (6*y-1) + (-47 : ℤ) * (6*z-1))) := by omega
  rcases hcover with ⟨hA,hB,hC⟩ | ⟨hA,hB,hC⟩
  · refine realize (729*m+91) 1
      ((2 : ℤ) * (6*x-1) + (10 : ℤ) * (6*y-1) + (25 : ℤ) * (6*z-1))
      ((-10 : ℤ) * (6*x-1) + (-23 : ℤ) * (6*y-1) + (10 : ℤ) * (6*z-1))
      ((-25 : ℤ) * (6*x-1) + (10 : ℤ) * (6*y-1) + (-2 : ℤ) * (6*z-1))
      (by decide) hA hB hC ?_ ?_ ?_ ?_
    · omega
    · omega
    · omega
    · push_cast; linear_combination 729 * hnorm
  · refine realize (729*m+91) 9
      ((-74 : ℤ) * (6*x-1) + (-143 : ℤ) * (6*y-1) + (-182 : ℤ) * (6*z-1))
      ((-143 : ℤ) * (6*x-1) + (-122 : ℤ) * (6*y-1) + (154 : ℤ) * (6*z-1))
      ((-182 : ℤ) * (6*x-1) + (154 : ℤ) * (6*y-1) + (-47 : ℤ) * (6*z-1))
      (by decide) hA hB hC ?_ ?_ ?_ ?_
    · omega
    · omega
    · omega
    · push_cast; linear_combination 59049 * hnorm

private theorem mod9_1_4_all_positive (m : ℕ) (x y z : ℤ)
    (hnorm : (6*x-1)^2 + (6*y-1)^2 + (6*z-1)^2 = 24*(m:ℤ)+3)
    (hres : (x+y+z)%3 = 1)
    (h0 : (-2*x-2*y+z)%9 = 1)
    (h1 : (-2*x+y-2*z)%9 = 4)
    (hxy : (1 : ℤ) * (6*y-1) ≤ (1 : ℤ) * (6*x-1))
    (hyz : (1 : ℤ) * (6*z-1) ≤ (1 : ℤ) * (6*y-1))
    (hz : 0 ≤ (1 : ℤ) * (6*z-1)) :
    ∃ i j k : ℕ, 729*m+91 = pent i + pent j + pent k := by
  have hcover :
      (0 ≤ ((22 : ℤ) * (6*x-1) + (214 : ℤ) * (6*y-1) + (-113 : ℤ) * (6*z-1)) ∧ 0 ≤ ((94 : ℤ) * (6*x-1) + (97 : ℤ) * (6*y-1) + (202 : ℤ) * (6*z-1)) ∧ 0 ≤ ((223 : ℤ) * (6*x-1) + (-62 : ℤ) * (6*y-1) + (-74 : ℤ) * (6*z-1))) := by omega
  obtain ⟨hA,hB,hC⟩ := hcover
  refine realize (729*m+91) 9
    ((22 : ℤ) * (6*x-1) + (214 : ℤ) * (6*y-1) + (-113 : ℤ) * (6*z-1))
    ((94 : ℤ) * (6*x-1) + (97 : ℤ) * (6*y-1) + (202 : ℤ) * (6*z-1))
    ((223 : ℤ) * (6*x-1) + (-62 : ℤ) * (6*y-1) + (-74 : ℤ) * (6*z-1))
    (by decide) hA hB hC ?_ ?_ ?_ ?_
  · omega
  · omega
  · omega
  · push_cast; linear_combination 59049 * hnorm

private theorem mod9_1_7_negative_negative_positive (m : ℕ) (x y z : ℤ)
    (hnorm : (6*x-1)^2 + (6*y-1)^2 + (6*z-1)^2 = 24*(m:ℤ)+3)
    (hres : (x+y+z)%3 = 1)
    (h0 : (-2*x-2*y+z)%9 = 1)
    (h1 : (-2*x+y-2*z)%9 = 7)
    (hxy : (-1 : ℤ) * (6*y-1) ≤ (-1 : ℤ) * (6*x-1))
    (hyz : (1 : ℤ) * (6*z-1) ≤ (-1 : ℤ) * (6*y-1))
    (hz : 0 ≤ (1 : ℤ) * (6*z-1)) :
    ∃ i j k : ℕ, 729*m+91 = pent i + pent j + pent k := by
  have hcover :
      (0 ≤ ((-46 : ℤ) * (6*x-1) + (-97 : ℤ) * (6*y-1) + (218 : ℤ) * (6*z-1)) ∧ 0 ≤ ((-127 : ℤ) * (6*x-1) + (-178 : ℤ) * (6*y-1) + (-106 : ℤ) * (6*z-1)) ∧ 0 ≤ ((-202 : ℤ) * (6*x-1) + (134 : ℤ) * (6*y-1) + (17 : ℤ) * (6*z-1))) := by omega
  obtain ⟨hA,hB,hC⟩ := hcover
  refine realize (729*m+91) 9
    ((-46 : ℤ) * (6*x-1) + (-97 : ℤ) * (6*y-1) + (218 : ℤ) * (6*z-1))
    ((-127 : ℤ) * (6*x-1) + (-178 : ℤ) * (6*y-1) + (-106 : ℤ) * (6*z-1))
    ((-202 : ℤ) * (6*x-1) + (134 : ℤ) * (6*y-1) + (17 : ℤ) * (6*z-1))
    (by decide) hA hB hC ?_ ?_ ?_ ?_
  · omega
  · omega
  · omega
  · push_cast; linear_combination 59049 * hnorm

private theorem mod9_1_7_all_positive (m : ℕ) (x y z : ℤ)
    (hnorm : (6*x-1)^2 + (6*y-1)^2 + (6*z-1)^2 = 24*(m:ℤ)+3)
    (hres : (x+y+z)%3 = 1)
    (h0 : (-2*x-2*y+z)%9 = 1)
    (h1 : (-2*x+y-2*z)%9 = 7)
    (hxy : (1 : ℤ) * (6*y-1) ≤ (1 : ℤ) * (6*x-1))
    (hyz : (1 : ℤ) * (6*z-1) ≤ (1 : ℤ) * (6*y-1))
    (hz : 0 ≤ (1 : ℤ) * (6*z-1)) :
    ∃ i j k : ℕ, 729*m+91 = pent i + pent j + pent k := by
  have hcover :
      (0 ≤ ((74 : ℤ) * (6*x-1) + (143 : ℤ) * (6*y-1) + (182 : ℤ) * (6*z-1)) ∧ 0 ≤ ((143 : ℤ) * (6*x-1) + (122 : ℤ) * (6*y-1) + (-154 : ℤ) * (6*z-1)) ∧ 0 ≤ ((182 : ℤ) * (6*x-1) + (-154 : ℤ) * (6*y-1) + (47 : ℤ) * (6*z-1))) := by omega
  obtain ⟨hA,hB,hC⟩ := hcover
  refine realize (729*m+91) 9
    ((74 : ℤ) * (6*x-1) + (143 : ℤ) * (6*y-1) + (182 : ℤ) * (6*z-1))
    ((143 : ℤ) * (6*x-1) + (122 : ℤ) * (6*y-1) + (-154 : ℤ) * (6*z-1))
    ((182 : ℤ) * (6*x-1) + (-154 : ℤ) * (6*y-1) + (47 : ℤ) * (6*z-1))
    (by decide) hA hB hC ?_ ?_ ?_ ?_
  · omega
  · omega
  · omega
  · push_cast; linear_combination 59049 * hnorm

private theorem mod9_4_1_negative_negative_positive (m : ℕ) (x y z : ℤ)
    (hnorm : (6*x-1)^2 + (6*y-1)^2 + (6*z-1)^2 = 24*(m:ℤ)+3)
    (hres : (x+y+z)%3 = 1)
    (h0 : (-2*x-2*y+z)%9 = 4)
    (h1 : (-2*x+y-2*z)%9 = 1)
    (hxy : (-1 : ℤ) * (6*y-1) ≤ (-1 : ℤ) * (6*x-1))
    (hyz : (1 : ℤ) * (6*z-1) ≤ (-1 : ℤ) * (6*y-1))
    (hz : 0 ≤ (1 : ℤ) * (6*z-1)) :
    ∃ i j k : ℕ, 729*m+91 = pent i + pent j + pent k := by
  have hcover :
      (0 ≤ ((-62 : ℤ) * (6*x-1) + (-134 : ℤ) * (6*y-1) + (193 : ℤ) * (6*z-1)) ∧ 0 ≤ ((-113 : ℤ) * (6*x-1) + (-158 : ℤ) * (6*y-1) + (-146 : ℤ) * (6*z-1)) ∧ 0 ≤ ((-206 : ℤ) * (6*x-1) + (127 : ℤ) * (6*y-1) + (22 : ℤ) * (6*z-1))) := by omega
  obtain ⟨hA,hB,hC⟩ := hcover
  refine realize (729*m+91) 9
    ((-62 : ℤ) * (6*x-1) + (-134 : ℤ) * (6*y-1) + (193 : ℤ) * (6*z-1))
    ((-113 : ℤ) * (6*x-1) + (-158 : ℤ) * (6*y-1) + (-146 : ℤ) * (6*z-1))
    ((-206 : ℤ) * (6*x-1) + (127 : ℤ) * (6*y-1) + (22 : ℤ) * (6*z-1))
    (by decide) hA hB hC ?_ ?_ ?_ ?_
  · omega
  · omega
  · omega
  · push_cast; linear_combination 59049 * hnorm

private theorem mod9_4_1_all_positive (m : ℕ) (x y z : ℤ)
    (hnorm : (6*x-1)^2 + (6*y-1)^2 + (6*z-1)^2 = 24*(m:ℤ)+3)
    (hres : (x+y+z)%3 = 1)
    (h0 : (-2*x-2*y+z)%9 = 4)
    (h1 : (-2*x+y-2*z)%9 = 1)
    (hxy : (1 : ℤ) * (6*y-1) ≤ (1 : ℤ) * (6*x-1))
    (hyz : (1 : ℤ) * (6*z-1) ≤ (1 : ℤ) * (6*y-1))
    (hz : 0 ≤ (1 : ℤ) * (6*z-1)) :
    ∃ i j k : ℕ, 729*m+91 = pent i + pent j + pent k := by
  have hcover :
      (0 ≤ ((94 : ℤ) * (6*x-1) + (22 : ℤ) * (6*y-1) + (223 : ℤ) * (6*z-1)) ∧ 0 ≤ ((97 : ℤ) * (6*x-1) + (214 : ℤ) * (6*y-1) + (-62 : ℤ) * (6*z-1)) ∧ 0 ≤ ((202 : ℤ) * (6*x-1) + (-113 : ℤ) * (6*y-1) + (-74 : ℤ) * (6*z-1))) := by omega
  obtain ⟨hA,hB,hC⟩ := hcover
  refine realize (729*m+91) 9
    ((94 : ℤ) * (6*x-1) + (22 : ℤ) * (6*y-1) + (223 : ℤ) * (6*z-1))
    ((97 : ℤ) * (6*x-1) + (214 : ℤ) * (6*y-1) + (-62 : ℤ) * (6*z-1))
    ((202 : ℤ) * (6*x-1) + (-113 : ℤ) * (6*y-1) + (-74 : ℤ) * (6*z-1))
    (by decide) hA hB hC ?_ ?_ ?_ ?_
  · omega
  · omega
  · omega
  · push_cast; linear_combination 59049 * hnorm

private theorem mod9_4_4_negative_negative_positive (m : ℕ) (x y z : ℤ)
    (hnorm : (6*x-1)^2 + (6*y-1)^2 + (6*z-1)^2 = 24*(m:ℤ)+3)
    (hres : (x+y+z)%3 = 1)
    (h0 : (-2*x-2*y+z)%9 = 4)
    (h1 : (-2*x+y-2*z)%9 = 4)
    (hxy : (-1 : ℤ) * (6*y-1) ≤ (-1 : ℤ) * (6*x-1))
    (hyz : (1 : ℤ) * (6*z-1) ≤ (-1 : ℤ) * (6*y-1))
    (hz : 0 ≤ (1 : ℤ) * (6*z-1)) :
    ∃ i j k : ℕ, 729*m+91 = pent i + pent j + pent k := by
  have hcover :
      (0 ≤ ((-46 : ℤ) * (6*x-1) + (-97 : ℤ) * (6*y-1) + (218 : ℤ) * (6*z-1)) ∧ 0 ≤ ((-127 : ℤ) * (6*x-1) + (-178 : ℤ) * (6*y-1) + (-106 : ℤ) * (6*z-1)) ∧ 0 ≤ ((-202 : ℤ) * (6*x-1) + (134 : ℤ) * (6*y-1) + (17 : ℤ) * (6*z-1))) := by omega
  obtain ⟨hA,hB,hC⟩ := hcover
  refine realize (729*m+91) 9
    ((-46 : ℤ) * (6*x-1) + (-97 : ℤ) * (6*y-1) + (218 : ℤ) * (6*z-1))
    ((-127 : ℤ) * (6*x-1) + (-178 : ℤ) * (6*y-1) + (-106 : ℤ) * (6*z-1))
    ((-202 : ℤ) * (6*x-1) + (134 : ℤ) * (6*y-1) + (17 : ℤ) * (6*z-1))
    (by decide) hA hB hC ?_ ?_ ?_ ?_
  · omega
  · omega
  · omega
  · push_cast; linear_combination 59049 * hnorm

private theorem mod9_4_4_all_positive (m : ℕ) (x y z : ℤ)
    (hnorm : (6*x-1)^2 + (6*y-1)^2 + (6*z-1)^2 = 24*(m:ℤ)+3)
    (hres : (x+y+z)%3 = 1)
    (h0 : (-2*x-2*y+z)%9 = 4)
    (h1 : (-2*x+y-2*z)%9 = 4)
    (hxy : (1 : ℤ) * (6*y-1) ≤ (1 : ℤ) * (6*x-1))
    (hyz : (1 : ℤ) * (6*z-1) ≤ (1 : ℤ) * (6*y-1))
    (hz : 0 ≤ (1 : ℤ) * (6*z-1)) :
    ∃ i j k : ℕ, 729*m+91 = pent i + pent j + pent k := by
  have hcover :
      (0 ≤ ((22 : ℤ) * (6*x-1) + (214 : ℤ) * (6*y-1) + (-113 : ℤ) * (6*z-1)) ∧ 0 ≤ ((94 : ℤ) * (6*x-1) + (97 : ℤ) * (6*y-1) + (202 : ℤ) * (6*z-1)) ∧ 0 ≤ ((223 : ℤ) * (6*x-1) + (-62 : ℤ) * (6*y-1) + (-74 : ℤ) * (6*z-1))) := by omega
  obtain ⟨hA,hB,hC⟩ := hcover
  refine realize (729*m+91) 9
    ((22 : ℤ) * (6*x-1) + (214 : ℤ) * (6*y-1) + (-113 : ℤ) * (6*z-1))
    ((94 : ℤ) * (6*x-1) + (97 : ℤ) * (6*y-1) + (202 : ℤ) * (6*z-1))
    ((223 : ℤ) * (6*x-1) + (-62 : ℤ) * (6*y-1) + (-74 : ℤ) * (6*z-1))
    (by decide) hA hB hC ?_ ?_ ?_ ?_
  · omega
  · omega
  · omega
  · push_cast; linear_combination 59049 * hnorm

private theorem mod9_4_7_negative_negative_positive (m : ℕ) (x y z : ℤ)
    (hnorm : (6*x-1)^2 + (6*y-1)^2 + (6*z-1)^2 = 24*(m:ℤ)+3)
    (hres : (x+y+z)%3 = 1)
    (h0 : (-2*x-2*y+z)%9 = 4)
    (h1 : (-2*x+y-2*z)%9 = 7)
    (hxy : (-1 : ℤ) * (6*y-1) ≤ (-1 : ℤ) * (6*x-1))
    (hyz : (1 : ℤ) * (6*z-1) ≤ (-1 : ℤ) * (6*y-1))
    (hz : 0 ≤ (1 : ℤ) * (6*z-1)) :
    ∃ i j k : ℕ, 729*m+91 = pent i + pent j + pent k := by
  have hcover :
      (0 ≤ ((-62 : ℤ) * (6*x-1) + (-134 : ℤ) * (6*y-1) + (193 : ℤ) * (6*z-1)) ∧ 0 ≤ ((-113 : ℤ) * (6*x-1) + (-158 : ℤ) * (6*y-1) + (-146 : ℤ) * (6*z-1)) ∧ 0 ≤ ((-206 : ℤ) * (6*x-1) + (127 : ℤ) * (6*y-1) + (22 : ℤ) * (6*z-1))) := by omega
  obtain ⟨hA,hB,hC⟩ := hcover
  refine realize (729*m+91) 9
    ((-62 : ℤ) * (6*x-1) + (-134 : ℤ) * (6*y-1) + (193 : ℤ) * (6*z-1))
    ((-113 : ℤ) * (6*x-1) + (-158 : ℤ) * (6*y-1) + (-146 : ℤ) * (6*z-1))
    ((-206 : ℤ) * (6*x-1) + (127 : ℤ) * (6*y-1) + (22 : ℤ) * (6*z-1))
    (by decide) hA hB hC ?_ ?_ ?_ ?_
  · omega
  · omega
  · omega
  · push_cast; linear_combination 59049 * hnorm

private theorem mod9_4_7_all_positive (m : ℕ) (x y z : ℤ)
    (hnorm : (6*x-1)^2 + (6*y-1)^2 + (6*z-1)^2 = 24*(m:ℤ)+3)
    (hres : (x+y+z)%3 = 1)
    (h0 : (-2*x-2*y+z)%9 = 4)
    (h1 : (-2*x+y-2*z)%9 = 7)
    (hxy : (1 : ℤ) * (6*y-1) ≤ (1 : ℤ) * (6*x-1))
    (hyz : (1 : ℤ) * (6*z-1) ≤ (1 : ℤ) * (6*y-1))
    (hz : 0 ≤ (1 : ℤ) * (6*z-1)) :
    ∃ i j k : ℕ, 729*m+91 = pent i + pent j + pent k := by
  have hcover :
      (0 ≤ ((94 : ℤ) * (6*x-1) + (22 : ℤ) * (6*y-1) + (223 : ℤ) * (6*z-1)) ∧ 0 ≤ ((97 : ℤ) * (6*x-1) + (214 : ℤ) * (6*y-1) + (-62 : ℤ) * (6*z-1)) ∧ 0 ≤ ((202 : ℤ) * (6*x-1) + (-113 : ℤ) * (6*y-1) + (-74 : ℤ) * (6*z-1))) := by omega
  obtain ⟨hA,hB,hC⟩ := hcover
  refine realize (729*m+91) 9
    ((94 : ℤ) * (6*x-1) + (22 : ℤ) * (6*y-1) + (223 : ℤ) * (6*z-1))
    ((97 : ℤ) * (6*x-1) + (214 : ℤ) * (6*y-1) + (-62 : ℤ) * (6*z-1))
    ((202 : ℤ) * (6*x-1) + (-113 : ℤ) * (6*y-1) + (-74 : ℤ) * (6*z-1))
    (by decide) hA hB hC ?_ ?_ ?_ ?_
  · omega
  · omega
  · omega
  · push_cast; linear_combination 59049 * hnorm

private theorem mod9_7_1_negative_negative_positive (m : ℕ) (x y z : ℤ)
    (hnorm : (6*x-1)^2 + (6*y-1)^2 + (6*z-1)^2 = 24*(m:ℤ)+3)
    (hres : (x+y+z)%3 = 1)
    (h0 : (-2*x-2*y+z)%9 = 7)
    (h1 : (-2*x+y-2*z)%9 = 1)
    (hxy : (-1 : ℤ) * (6*y-1) ≤ (-1 : ℤ) * (6*x-1))
    (hyz : (1 : ℤ) * (6*z-1) ≤ (-1 : ℤ) * (6*y-1))
    (hz : 0 ≤ (1 : ℤ) * (6*z-1)) :
    ∃ i j k : ℕ, 729*m+91 = pent i + pent j + pent k := by
  have hcover :
      (0 ≤ ((-46 : ℤ) * (6*x-1) + (-97 : ℤ) * (6*y-1) + (218 : ℤ) * (6*z-1)) ∧ 0 ≤ ((-127 : ℤ) * (6*x-1) + (-178 : ℤ) * (6*y-1) + (-106 : ℤ) * (6*z-1)) ∧ 0 ≤ ((-202 : ℤ) * (6*x-1) + (134 : ℤ) * (6*y-1) + (17 : ℤ) * (6*z-1))) := by omega
  obtain ⟨hA,hB,hC⟩ := hcover
  refine realize (729*m+91) 9
    ((-46 : ℤ) * (6*x-1) + (-97 : ℤ) * (6*y-1) + (218 : ℤ) * (6*z-1))
    ((-127 : ℤ) * (6*x-1) + (-178 : ℤ) * (6*y-1) + (-106 : ℤ) * (6*z-1))
    ((-202 : ℤ) * (6*x-1) + (134 : ℤ) * (6*y-1) + (17 : ℤ) * (6*z-1))
    (by decide) hA hB hC ?_ ?_ ?_ ?_
  · omega
  · omega
  · omega
  · push_cast; linear_combination 59049 * hnorm

private theorem mod9_7_1_all_positive (m : ℕ) (x y z : ℤ)
    (hnorm : (6*x-1)^2 + (6*y-1)^2 + (6*z-1)^2 = 24*(m:ℤ)+3)
    (hres : (x+y+z)%3 = 1)
    (h0 : (-2*x-2*y+z)%9 = 7)
    (h1 : (-2*x+y-2*z)%9 = 1)
    (hxy : (1 : ℤ) * (6*y-1) ≤ (1 : ℤ) * (6*x-1))
    (hyz : (1 : ℤ) * (6*z-1) ≤ (1 : ℤ) * (6*y-1))
    (hz : 0 ≤ (1 : ℤ) * (6*z-1)) :
    ∃ i j k : ℕ, 729*m+91 = pent i + pent j + pent k := by
  have hcover :
      (0 ≤ ((62 : ℤ) * (6*x-1) + (134 : ℤ) * (6*y-1) + (-193 : ℤ) * (6*z-1)) ∧ 0 ≤ ((113 : ℤ) * (6*x-1) + (158 : ℤ) * (6*y-1) + (146 : ℤ) * (6*z-1)) ∧ 0 ≤ ((206 : ℤ) * (6*x-1) + (-127 : ℤ) * (6*y-1) + (-22 : ℤ) * (6*z-1))) := by omega
  obtain ⟨hA,hB,hC⟩ := hcover
  refine realize (729*m+91) 9
    ((62 : ℤ) * (6*x-1) + (134 : ℤ) * (6*y-1) + (-193 : ℤ) * (6*z-1))
    ((113 : ℤ) * (6*x-1) + (158 : ℤ) * (6*y-1) + (146 : ℤ) * (6*z-1))
    ((206 : ℤ) * (6*x-1) + (-127 : ℤ) * (6*y-1) + (-22 : ℤ) * (6*z-1))
    (by decide) hA hB hC ?_ ?_ ?_ ?_
  · omega
  · omega
  · omega
  · push_cast; linear_combination 59049 * hnorm

private theorem mod9_7_4_negative_negative_positive (m : ℕ) (x y z : ℤ)
    (hnorm : (6*x-1)^2 + (6*y-1)^2 + (6*z-1)^2 = 24*(m:ℤ)+3)
    (hres : (x+y+z)%3 = 1)
    (h0 : (-2*x-2*y+z)%9 = 7)
    (h1 : (-2*x+y-2*z)%9 = 4)
    (hxy : (-1 : ℤ) * (6*y-1) ≤ (-1 : ℤ) * (6*x-1))
    (hyz : (1 : ℤ) * (6*z-1) ≤ (-1 : ℤ) * (6*y-1))
    (hz : 0 ≤ (1 : ℤ) * (6*z-1)) :
    ∃ i j k : ℕ, 729*m+91 = pent i + pent j + pent k := by
  have hcover :
      (0 ≤ ((2 : ℤ) * (6*x-1) + (10 : ℤ) * (6*y-1) + (25 : ℤ) * (6*z-1)) ∧ 0 ≤ ((-10 : ℤ) * (6*x-1) + (-23 : ℤ) * (6*y-1) + (10 : ℤ) * (6*z-1)) ∧ 0 ≤ ((-25 : ℤ) * (6*x-1) + (10 : ℤ) * (6*y-1) + (-2 : ℤ) * (6*z-1)))
      ∨ (0 ≤ ((-94 : ℤ) * (6*x-1) + (-22 : ℤ) * (6*y-1) + (-223 : ℤ) * (6*z-1)) ∧ 0 ≤ ((-97 : ℤ) * (6*x-1) + (-214 : ℤ) * (6*y-1) + (62 : ℤ) * (6*z-1)) ∧ 0 ≤ ((-202 : ℤ) * (6*x-1) + (113 : ℤ) * (6*y-1) + (74 : ℤ) * (6*z-1))) := by omega
  rcases hcover with ⟨hA,hB,hC⟩ | ⟨hA,hB,hC⟩
  · refine realize (729*m+91) 1
      ((2 : ℤ) * (6*x-1) + (10 : ℤ) * (6*y-1) + (25 : ℤ) * (6*z-1))
      ((-10 : ℤ) * (6*x-1) + (-23 : ℤ) * (6*y-1) + (10 : ℤ) * (6*z-1))
      ((-25 : ℤ) * (6*x-1) + (10 : ℤ) * (6*y-1) + (-2 : ℤ) * (6*z-1))
      (by decide) hA hB hC ?_ ?_ ?_ ?_
    · omega
    · omega
    · omega
    · push_cast; linear_combination 729 * hnorm
  · refine realize (729*m+91) 9
      ((-94 : ℤ) * (6*x-1) + (-22 : ℤ) * (6*y-1) + (-223 : ℤ) * (6*z-1))
      ((-97 : ℤ) * (6*x-1) + (-214 : ℤ) * (6*y-1) + (62 : ℤ) * (6*z-1))
      ((-202 : ℤ) * (6*x-1) + (113 : ℤ) * (6*y-1) + (74 : ℤ) * (6*z-1))
      (by decide) hA hB hC ?_ ?_ ?_ ?_
    · omega
    · omega
    · omega
    · push_cast; linear_combination 59049 * hnorm

private theorem mod9_7_4_all_positive (m : ℕ) (x y z : ℤ)
    (hnorm : (6*x-1)^2 + (6*y-1)^2 + (6*z-1)^2 = 24*(m:ℤ)+3)
    (hres : (x+y+z)%3 = 1)
    (h0 : (-2*x-2*y+z)%9 = 7)
    (h1 : (-2*x+y-2*z)%9 = 4)
    (hxy : (1 : ℤ) * (6*y-1) ≤ (1 : ℤ) * (6*x-1))
    (hyz : (1 : ℤ) * (6*z-1) ≤ (1 : ℤ) * (6*y-1))
    (hz : 0 ≤ (1 : ℤ) * (6*z-1)) :
    ∃ i j k : ℕ, 729*m+91 = pent i + pent j + pent k := by
  have hcover :
      (0 ≤ ((22 : ℤ) * (6*x-1) + (214 : ℤ) * (6*y-1) + (-113 : ℤ) * (6*z-1)) ∧ 0 ≤ ((94 : ℤ) * (6*x-1) + (97 : ℤ) * (6*y-1) + (202 : ℤ) * (6*z-1)) ∧ 0 ≤ ((223 : ℤ) * (6*x-1) + (-62 : ℤ) * (6*y-1) + (-74 : ℤ) * (6*z-1))) := by omega
  obtain ⟨hA,hB,hC⟩ := hcover
  refine realize (729*m+91) 9
    ((22 : ℤ) * (6*x-1) + (214 : ℤ) * (6*y-1) + (-113 : ℤ) * (6*z-1))
    ((94 : ℤ) * (6*x-1) + (97 : ℤ) * (6*y-1) + (202 : ℤ) * (6*z-1))
    ((223 : ℤ) * (6*x-1) + (-62 : ℤ) * (6*y-1) + (-74 : ℤ) * (6*z-1))
    (by decide) hA hB hC ?_ ?_ ?_ ?_
  · omega
  · omega
  · omega
  · push_cast; linear_combination 59049 * hnorm

private theorem mod9_7_7_negative_negative_positive (m : ℕ) (x y z : ℤ)
    (hnorm : (6*x-1)^2 + (6*y-1)^2 + (6*z-1)^2 = 24*(m:ℤ)+3)
    (hres : (x+y+z)%3 = 1)
    (h0 : (-2*x-2*y+z)%9 = 7)
    (h1 : (-2*x+y-2*z)%9 = 7)
    (hxy : (-1 : ℤ) * (6*y-1) ≤ (-1 : ℤ) * (6*x-1))
    (hyz : (1 : ℤ) * (6*z-1) ≤ (-1 : ℤ) * (6*y-1))
    (hz : 0 ≤ (1 : ℤ) * (6*z-1)) :
    ∃ i j k : ℕ, 729*m+91 = pent i + pent j + pent k := by
  have hcover :
      (0 ≤ ((-2 : ℤ) * (6*x-1) + (-26 : ℤ) * (6*y-1) + (-7 : ℤ) * (6*z-1)) ∧ 0 ≤ ((-14 : ℤ) * (6*x-1) + (7 : ℤ) * (6*y-1) + (-22 : ℤ) * (6*z-1)) ∧ 0 ≤ ((-23 : ℤ) * (6*x-1) + (-2 : ℤ) * (6*y-1) + (14 : ℤ) * (6*z-1)))
      ∨ (0 ≤ ((17 : ℤ) * (6*x-1) + (14 : ℤ) * (6*y-1) + (242 : ℤ) * (6*z-1)) ∧ 0 ≤ ((-46 : ℤ) * (6*x-1) + (-238 : ℤ) * (6*y-1) + (17 : ℤ) * (6*z-1)) ∧ 0 ≤ ((-238 : ℤ) * (6*x-1) + (47 : ℤ) * (6*y-1) + (14 : ℤ) * (6*z-1))) := by omega
  rcases hcover with ⟨hA,hB,hC⟩ | ⟨hA,hB,hC⟩
  · refine realize (729*m+91) 1
      ((-2 : ℤ) * (6*x-1) + (-26 : ℤ) * (6*y-1) + (-7 : ℤ) * (6*z-1))
      ((-14 : ℤ) * (6*x-1) + (7 : ℤ) * (6*y-1) + (-22 : ℤ) * (6*z-1))
      ((-23 : ℤ) * (6*x-1) + (-2 : ℤ) * (6*y-1) + (14 : ℤ) * (6*z-1))
      (by decide) hA hB hC ?_ ?_ ?_ ?_
    · omega
    · omega
    · omega
    · push_cast; linear_combination 729 * hnorm
  · refine realize (729*m+91) 9
      ((17 : ℤ) * (6*x-1) + (14 : ℤ) * (6*y-1) + (242 : ℤ) * (6*z-1))
      ((-46 : ℤ) * (6*x-1) + (-238 : ℤ) * (6*y-1) + (17 : ℤ) * (6*z-1))
      ((-238 : ℤ) * (6*x-1) + (47 : ℤ) * (6*y-1) + (14 : ℤ) * (6*z-1))
      (by decide) hA hB hC ?_ ?_ ?_ ?_
    · omega
    · omega
    · omega
    · push_cast; linear_combination 59049 * hnorm

private theorem mod9_7_7_all_positive (m : ℕ) (x y z : ℤ)
    (hnorm : (6*x-1)^2 + (6*y-1)^2 + (6*z-1)^2 = 24*(m:ℤ)+3)
    (hres : (x+y+z)%3 = 1)
    (h0 : (-2*x-2*y+z)%9 = 7)
    (h1 : (-2*x+y-2*z)%9 = 7)
    (hxy : (1 : ℤ) * (6*y-1) ≤ (1 : ℤ) * (6*x-1))
    (hyz : (1 : ℤ) * (6*z-1) ≤ (1 : ℤ) * (6*y-1))
    (hz : 0 ≤ (1 : ℤ) * (6*z-1)) :
    ∃ i j k : ℕ, 729*m+91 = pent i + pent j + pent k := by
  have hcover :
      (0 ≤ ((62 : ℤ) * (6*x-1) + (134 : ℤ) * (6*y-1) + (-193 : ℤ) * (6*z-1)) ∧ 0 ≤ ((113 : ℤ) * (6*x-1) + (158 : ℤ) * (6*y-1) + (146 : ℤ) * (6*z-1)) ∧ 0 ≤ ((206 : ℤ) * (6*x-1) + (-127 : ℤ) * (6*y-1) + (-22 : ℤ) * (6*z-1))) := by omega
  obtain ⟨hA,hB,hC⟩ := hcover
  refine realize (729*m+91) 9
    ((62 : ℤ) * (6*x-1) + (134 : ℤ) * (6*y-1) + (-193 : ℤ) * (6*z-1))
    ((113 : ℤ) * (6*x-1) + (158 : ℤ) * (6*y-1) + (146 : ℤ) * (6*z-1))
    ((206 : ℤ) * (6*x-1) + (-127 : ℤ) * (6*y-1) + (-22 : ℤ) * (6*z-1))
    (by decide) hA hB hC ?_ ?_ ?_ ?_
  · omega
  · omega
  · omega
  · push_cast; linear_combination 59049 * hnorm

private theorem mod27_5_0_negative_negative_positive (m : ℕ) (x y z : ℤ)
    (hnorm : (6*x-1)^2 + (6*y-1)^2 + (6*z-1)^2 = 24*(m:ℤ)+3)
    (hres : (x+y+z)%3 = 1)
    (h0 : (-2*x-2*y+z)%9 = 1)
    (h1 : (-2*x+y-2*z)%9 = 1)
    (h2 : (-x+2*y+2*z)%27 = 5)
    (h3 : (-3*y+3*z)%27 = 0)
    (hxy : (-1 : ℤ) * (6*y-1) ≤ (-1 : ℤ) * (6*x-1))
    (hyz : (1 : ℤ) * (6*z-1) ≤ (-1 : ℤ) * (6*y-1))
    (hz : 0 ≤ (1 : ℤ) * (6*z-1)) :
    ∃ i j k : ℕ, 729*m+91 = pent i + pent j + pent k := by
  have hcover :
      (0 ≤ ((-220 : ℤ) * (6*x-1) + (-4 : ℤ) * (6*y-1) + (695 : ℤ) * (6*z-1)) ∧ 0 ≤ ((-304 : ℤ) * (6*x-1) + (-655 : ℤ) * (6*y-1) + (-100 : ℤ) * (6*z-1)) ∧ 0 ≤ ((-625 : ℤ) * (6*x-1) + (320 : ℤ) * (6*y-1) + (-196 : ℤ) * (6*z-1))) := by omega
  obtain ⟨hA,hB,hC⟩ := hcover
  refine realize (729*m+91) 27
    ((-220 : ℤ) * (6*x-1) + (-4 : ℤ) * (6*y-1) + (695 : ℤ) * (6*z-1))
    ((-304 : ℤ) * (6*x-1) + (-655 : ℤ) * (6*y-1) + (-100 : ℤ) * (6*z-1))
    ((-625 : ℤ) * (6*x-1) + (320 : ℤ) * (6*y-1) + (-196 : ℤ) * (6*z-1))
    (by decide) hA hB hC ?_ ?_ ?_ ?_
  · omega
  · omega
  · omega
  · push_cast; linear_combination 531441 * hnorm

private theorem mod27_5_9_negative_negative_positive (m : ℕ) (x y z : ℤ)
    (hnorm : (6*x-1)^2 + (6*y-1)^2 + (6*z-1)^2 = 24*(m:ℤ)+3)
    (hres : (x+y+z)%3 = 1)
    (h0 : (-2*x-2*y+z)%9 = 1)
    (h1 : (-2*x+y-2*z)%9 = 1)
    (h2 : (-x+2*y+2*z)%27 = 5)
    (h3 : (-3*y+3*z)%27 = 9)
    (hxy : (-1 : ℤ) * (6*y-1) ≤ (-1 : ℤ) * (6*x-1))
    (hyz : (1 : ℤ) * (6*z-1) ≤ (-1 : ℤ) * (6*y-1))
    (hz : 0 ≤ (1 : ℤ) * (6*z-1)) :
    ∃ i j k : ℕ, 729*m+91 = pent i + pent j + pent k := by
  have hcover :
      (0 ≤ ((-236 : ℤ) * (6*x-1) + (-452 : ℤ) * (6*y-1) + (-521 : ℤ) * (6*z-1)) ∧ 0 ≤ ((-296 : ℤ) * (6*x-1) + (-431 : ℤ) * (6*y-1) + (508 : ℤ) * (6*z-1)) ∧ 0 ≤ ((-623 : ℤ) * (6*x-1) + (376 : ℤ) * (6*y-1) + (-44 : ℤ) * (6*z-1))) := by omega
  obtain ⟨hA,hB,hC⟩ := hcover
  refine realize (729*m+91) 27
    ((-236 : ℤ) * (6*x-1) + (-452 : ℤ) * (6*y-1) + (-521 : ℤ) * (6*z-1))
    ((-296 : ℤ) * (6*x-1) + (-431 : ℤ) * (6*y-1) + (508 : ℤ) * (6*z-1))
    ((-623 : ℤ) * (6*x-1) + (376 : ℤ) * (6*y-1) + (-44 : ℤ) * (6*z-1))
    (by decide) hA hB hC ?_ ?_ ?_ ?_
  · omega
  · omega
  · omega
  · push_cast; linear_combination 531441 * hnorm

private theorem mod27_5_18_negative_negative_positive (m : ℕ) (x y z : ℤ)
    (hnorm : (6*x-1)^2 + (6*y-1)^2 + (6*z-1)^2 = 24*(m:ℤ)+3)
    (hres : (x+y+z)%3 = 1)
    (h0 : (-2*x-2*y+z)%9 = 1)
    (h1 : (-2*x+y-2*z)%9 = 1)
    (h2 : (-x+2*y+2*z)%27 = 5)
    (h3 : (-3*y+3*z)%27 = 18)
    (hxy : (-1 : ℤ) * (6*y-1) ≤ (-1 : ℤ) * (6*x-1))
    (hyz : (1 : ℤ) * (6*z-1) ≤ (-1 : ℤ) * (6*y-1))
    (hz : 0 ≤ (1 : ℤ) * (6*z-1)) :
    ∃ i j k : ℕ, 729*m+91 = pent i + pent j + pent k := by
  have hcover :
      (0 ≤ ((-28 : ℤ) * (6*x-1) + (-721 : ℤ) * (6*y-1) + (104 : ℤ) * (6*z-1)) ∧ 0 ≤ ((-364 : ℤ) * (6*x-1) + (104 : ℤ) * (6*y-1) + (623 : ℤ) * (6*z-1)) ∧ 0 ≤ ((-631 : ℤ) * (6*x-1) + (-28 : ℤ) * (6*y-1) + (-364 : ℤ) * (6*z-1))) := by omega
  obtain ⟨hA,hB,hC⟩ := hcover
  refine realize (729*m+91) 27
    ((-28 : ℤ) * (6*x-1) + (-721 : ℤ) * (6*y-1) + (104 : ℤ) * (6*z-1))
    ((-364 : ℤ) * (6*x-1) + (104 : ℤ) * (6*y-1) + (623 : ℤ) * (6*z-1))
    ((-631 : ℤ) * (6*x-1) + (-28 : ℤ) * (6*y-1) + (-364 : ℤ) * (6*z-1))
    (by decide) hA hB hC ?_ ?_ ?_ ?_
  · omega
  · omega
  · omega
  · push_cast; linear_combination 531441 * hnorm

private theorem mod27_14_0_negative_negative_positive (m : ℕ) (x y z : ℤ)
    (hnorm : (6*x-1)^2 + (6*y-1)^2 + (6*z-1)^2 = 24*(m:ℤ)+3)
    (hres : (x+y+z)%3 = 1)
    (h0 : (-2*x-2*y+z)%9 = 1)
    (h1 : (-2*x+y-2*z)%9 = 1)
    (h2 : (-x+2*y+2*z)%27 = 14)
    (h3 : (-3*y+3*z)%27 = 0)
    (hxy : (-1 : ℤ) * (6*y-1) ≤ (-1 : ℤ) * (6*x-1))
    (hyz : (1 : ℤ) * (6*z-1) ≤ (-1 : ℤ) * (6*y-1))
    (hz : 0 ≤ (1 : ℤ) * (6*z-1)) :
    ∃ i j k : ℕ, 729*m+91 = pent i + pent j + pent k := by
  have hcover :
      (0 ≤ ((-236 : ℤ) * (6*x-1) + (-452 : ℤ) * (6*y-1) + (-521 : ℤ) * (6*z-1)) ∧ 0 ≤ ((-296 : ℤ) * (6*x-1) + (-431 : ℤ) * (6*y-1) + (508 : ℤ) * (6*z-1)) ∧ 0 ≤ ((-623 : ℤ) * (6*x-1) + (376 : ℤ) * (6*y-1) + (-44 : ℤ) * (6*z-1))) := by omega
  obtain ⟨hA,hB,hC⟩ := hcover
  refine realize (729*m+91) 27
    ((-236 : ℤ) * (6*x-1) + (-452 : ℤ) * (6*y-1) + (-521 : ℤ) * (6*z-1))
    ((-296 : ℤ) * (6*x-1) + (-431 : ℤ) * (6*y-1) + (508 : ℤ) * (6*z-1))
    ((-623 : ℤ) * (6*x-1) + (376 : ℤ) * (6*y-1) + (-44 : ℤ) * (6*z-1))
    (by decide) hA hB hC ?_ ?_ ?_ ?_
  · omega
  · omega
  · omega
  · push_cast; linear_combination 531441 * hnorm

private theorem mod27_14_9_negative_negative_positive (m : ℕ) (x y z : ℤ)
    (hnorm : (6*x-1)^2 + (6*y-1)^2 + (6*z-1)^2 = 24*(m:ℤ)+3)
    (hres : (x+y+z)%3 = 1)
    (h0 : (-2*x-2*y+z)%9 = 1)
    (h1 : (-2*x+y-2*z)%9 = 1)
    (h2 : (-x+2*y+2*z)%27 = 14)
    (h3 : (-3*y+3*z)%27 = 9)
    (hxy : (-1 : ℤ) * (6*y-1) ≤ (-1 : ℤ) * (6*x-1))
    (hyz : (1 : ℤ) * (6*z-1) ≤ (-1 : ℤ) * (6*y-1))
    (hz : 0 ≤ (1 : ℤ) * (6*z-1)) :
    ∃ i j k : ℕ, 729*m+91 = pent i + pent j + pent k := by
  have hcover :
      (0 ≤ ((-28 : ℤ) * (6*x-1) + (-721 : ℤ) * (6*y-1) + (104 : ℤ) * (6*z-1)) ∧ 0 ≤ ((-364 : ℤ) * (6*x-1) + (104 : ℤ) * (6*y-1) + (623 : ℤ) * (6*z-1)) ∧ 0 ≤ ((-631 : ℤ) * (6*x-1) + (-28 : ℤ) * (6*y-1) + (-364 : ℤ) * (6*z-1))) := by omega
  obtain ⟨hA,hB,hC⟩ := hcover
  refine realize (729*m+91) 27
    ((-28 : ℤ) * (6*x-1) + (-721 : ℤ) * (6*y-1) + (104 : ℤ) * (6*z-1))
    ((-364 : ℤ) * (6*x-1) + (104 : ℤ) * (6*y-1) + (623 : ℤ) * (6*z-1))
    ((-631 : ℤ) * (6*x-1) + (-28 : ℤ) * (6*y-1) + (-364 : ℤ) * (6*z-1))
    (by decide) hA hB hC ?_ ?_ ?_ ?_
  · omega
  · omega
  · omega
  · push_cast; linear_combination 531441 * hnorm

private theorem mod27_14_18_negative_negative_positive (m : ℕ) (x y z : ℤ)
    (hnorm : (6*x-1)^2 + (6*y-1)^2 + (6*z-1)^2 = 24*(m:ℤ)+3)
    (hres : (x+y+z)%3 = 1)
    (h0 : (-2*x-2*y+z)%9 = 1)
    (h1 : (-2*x+y-2*z)%9 = 1)
    (h2 : (-x+2*y+2*z)%27 = 14)
    (h3 : (-3*y+3*z)%27 = 18)
    (hxy : (-1 : ℤ) * (6*y-1) ≤ (-1 : ℤ) * (6*x-1))
    (hyz : (1 : ℤ) * (6*z-1) ≤ (-1 : ℤ) * (6*y-1))
    (hz : 0 ≤ (1 : ℤ) * (6*z-1)) :
    ∃ i j k : ℕ, 729*m+91 = pent i + pent j + pent k := by
  have hcover :
      (0 ≤ ((-220 : ℤ) * (6*x-1) + (-4 : ℤ) * (6*y-1) + (695 : ℤ) * (6*z-1)) ∧ 0 ≤ ((-304 : ℤ) * (6*x-1) + (-655 : ℤ) * (6*y-1) + (-100 : ℤ) * (6*z-1)) ∧ 0 ≤ ((-625 : ℤ) * (6*x-1) + (320 : ℤ) * (6*y-1) + (-196 : ℤ) * (6*z-1))) := by omega
  obtain ⟨hA,hB,hC⟩ := hcover
  refine realize (729*m+91) 27
    ((-220 : ℤ) * (6*x-1) + (-4 : ℤ) * (6*y-1) + (695 : ℤ) * (6*z-1))
    ((-304 : ℤ) * (6*x-1) + (-655 : ℤ) * (6*y-1) + (-100 : ℤ) * (6*z-1))
    ((-625 : ℤ) * (6*x-1) + (320 : ℤ) * (6*y-1) + (-196 : ℤ) * (6*z-1))
    (by decide) hA hB hC ?_ ?_ ?_ ?_
  · omega
  · omega
  · omega
  · push_cast; linear_combination 531441 * hnorm

private theorem mod27_23_0_negative_negative_positive (m : ℕ) (x y z : ℤ)
    (hnorm : (6*x-1)^2 + (6*y-1)^2 + (6*z-1)^2 = 24*(m:ℤ)+3)
    (hres : (x+y+z)%3 = 1)
    (h0 : (-2*x-2*y+z)%9 = 1)
    (h1 : (-2*x+y-2*z)%9 = 1)
    (h2 : (-x+2*y+2*z)%27 = 23)
    (h3 : (-3*y+3*z)%27 = 0)
    (hxy : (-1 : ℤ) * (6*y-1) ≤ (-1 : ℤ) * (6*x-1))
    (hyz : (1 : ℤ) * (6*z-1) ≤ (-1 : ℤ) * (6*y-1))
    (hz : 0 ≤ (1 : ℤ) * (6*z-1)) :
    ∃ i j k : ℕ, 729*m+91 = pent i + pent j + pent k := by
  have hcover :
      (0 ≤ ((-28 : ℤ) * (6*x-1) + (-721 : ℤ) * (6*y-1) + (104 : ℤ) * (6*z-1)) ∧ 0 ≤ ((-364 : ℤ) * (6*x-1) + (104 : ℤ) * (6*y-1) + (623 : ℤ) * (6*z-1)) ∧ 0 ≤ ((-631 : ℤ) * (6*x-1) + (-28 : ℤ) * (6*y-1) + (-364 : ℤ) * (6*z-1))) := by omega
  obtain ⟨hA,hB,hC⟩ := hcover
  refine realize (729*m+91) 27
    ((-28 : ℤ) * (6*x-1) + (-721 : ℤ) * (6*y-1) + (104 : ℤ) * (6*z-1))
    ((-364 : ℤ) * (6*x-1) + (104 : ℤ) * (6*y-1) + (623 : ℤ) * (6*z-1))
    ((-631 : ℤ) * (6*x-1) + (-28 : ℤ) * (6*y-1) + (-364 : ℤ) * (6*z-1))
    (by decide) hA hB hC ?_ ?_ ?_ ?_
  · omega
  · omega
  · omega
  · push_cast; linear_combination 531441 * hnorm

private theorem mod27_23_9_negative_negative_positive (m : ℕ) (x y z : ℤ)
    (hnorm : (6*x-1)^2 + (6*y-1)^2 + (6*z-1)^2 = 24*(m:ℤ)+3)
    (hres : (x+y+z)%3 = 1)
    (h0 : (-2*x-2*y+z)%9 = 1)
    (h1 : (-2*x+y-2*z)%9 = 1)
    (h2 : (-x+2*y+2*z)%27 = 23)
    (h3 : (-3*y+3*z)%27 = 9)
    (hxy : (-1 : ℤ) * (6*y-1) ≤ (-1 : ℤ) * (6*x-1))
    (hyz : (1 : ℤ) * (6*z-1) ≤ (-1 : ℤ) * (6*y-1))
    (hz : 0 ≤ (1 : ℤ) * (6*z-1)) :
    ∃ i j k : ℕ, 729*m+91 = pent i + pent j + pent k := by
  have hcover :
      (0 ≤ ((-220 : ℤ) * (6*x-1) + (-4 : ℤ) * (6*y-1) + (695 : ℤ) * (6*z-1)) ∧ 0 ≤ ((-304 : ℤ) * (6*x-1) + (-655 : ℤ) * (6*y-1) + (-100 : ℤ) * (6*z-1)) ∧ 0 ≤ ((-625 : ℤ) * (6*x-1) + (320 : ℤ) * (6*y-1) + (-196 : ℤ) * (6*z-1))) := by omega
  obtain ⟨hA,hB,hC⟩ := hcover
  refine realize (729*m+91) 27
    ((-220 : ℤ) * (6*x-1) + (-4 : ℤ) * (6*y-1) + (695 : ℤ) * (6*z-1))
    ((-304 : ℤ) * (6*x-1) + (-655 : ℤ) * (6*y-1) + (-100 : ℤ) * (6*z-1))
    ((-625 : ℤ) * (6*x-1) + (320 : ℤ) * (6*y-1) + (-196 : ℤ) * (6*z-1))
    (by decide) hA hB hC ?_ ?_ ?_ ?_
  · omega
  · omega
  · omega
  · push_cast; linear_combination 531441 * hnorm

private theorem mod27_23_18_negative_negative_positive (m : ℕ) (x y z : ℤ)
    (hnorm : (6*x-1)^2 + (6*y-1)^2 + (6*z-1)^2 = 24*(m:ℤ)+3)
    (hres : (x+y+z)%3 = 1)
    (h0 : (-2*x-2*y+z)%9 = 1)
    (h1 : (-2*x+y-2*z)%9 = 1)
    (h2 : (-x+2*y+2*z)%27 = 23)
    (h3 : (-3*y+3*z)%27 = 18)
    (hxy : (-1 : ℤ) * (6*y-1) ≤ (-1 : ℤ) * (6*x-1))
    (hyz : (1 : ℤ) * (6*z-1) ≤ (-1 : ℤ) * (6*y-1))
    (hz : 0 ≤ (1 : ℤ) * (6*z-1)) :
    ∃ i j k : ℕ, 729*m+91 = pent i + pent j + pent k := by
  have hcover :
      (0 ≤ ((-56 : ℤ) * (6*x-1) + (-656 : ℤ) * (6*y-1) + (313 : ℤ) * (6*z-1)) ∧ 0 ≤ ((-359 : ℤ) * (6*x-1) + (-248 : ℤ) * (6*y-1) + (-584 : ℤ) * (6*z-1)) ∧ 0 ≤ ((-632 : ℤ) * (6*x-1) + (199 : ℤ) * (6*y-1) + (304 : ℤ) * (6*z-1))) := by omega
  obtain ⟨hA,hB,hC⟩ := hcover
  refine realize (729*m+91) 27
    ((-56 : ℤ) * (6*x-1) + (-656 : ℤ) * (6*y-1) + (313 : ℤ) * (6*z-1))
    ((-359 : ℤ) * (6*x-1) + (-248 : ℤ) * (6*y-1) + (-584 : ℤ) * (6*z-1))
    ((-632 : ℤ) * (6*x-1) + (199 : ℤ) * (6*y-1) + (304 : ℤ) * (6*z-1))
    (by decide) hA hB hC ?_ ?_ ?_ ?_
  · omega
  · omega
  · omega
  · push_cast; linear_combination 531441 * hnorm

private theorem dispatch_mod27 (m : ℕ) (x y z : ℤ)
    (hnorm : (6*x-1)^2 + (6*y-1)^2 + (6*z-1)^2 = 24*(m:ℤ)+3)
    (hres : (x+y+z)%3 = 1)
    (h0 : (-2*x-2*y+z)%9 = 1)
    (h1 : (-2*x+y-2*z)%9 = 1)
    (hxy : (-1 : ℤ) * (6*y-1) ≤ (-1 : ℤ) * (6*x-1))
    (hyz : (1 : ℤ) * (6*z-1) ≤ (-1 : ℤ) * (6*y-1))
    (hz : 0 ≤ (1 : ℤ) * (6*z-1)) :
    ∃ i j k : ℕ, 729*m+91 = pent i + pent j + pent k := by
  have residue0 : (-x+2*y+2*z)%27 = 5 ∨ (-x+2*y+2*z)%27 = 14 ∨ (-x+2*y+2*z)%27 = 23 := by omega
  have residue1 : (-3*y+3*z)%27 = 0 ∨ (-3*y+3*z)%27 = 9 ∨ (-3*y+3*z)%27 = 18 := by omega
  rcases residue0 with hf | hf | hf <;> rcases residue1 with hg | hg | hg
  · exact mod27_5_0_negative_negative_positive m x y z hnorm hres h0 h1 hf hg hxy hyz hz
  · exact mod27_5_9_negative_negative_positive m x y z hnorm hres h0 h1 hf hg hxy hyz hz
  · exact mod27_5_18_negative_negative_positive m x y z hnorm hres h0 h1 hf hg hxy hyz hz
  · exact mod27_14_0_negative_negative_positive m x y z hnorm hres h0 h1 hf hg hxy hyz hz
  · exact mod27_14_9_negative_negative_positive m x y z hnorm hres h0 h1 hf hg hxy hyz hz
  · exact mod27_14_18_negative_negative_positive m x y z hnorm hres h0 h1 hf hg hxy hyz hz
  · exact mod27_23_0_negative_negative_positive m x y z hnorm hres h0 h1 hf hg hxy hyz hz
  · exact mod27_23_9_negative_negative_positive m x y z hnorm hres h0 h1 hf hg hxy hyz hz
  · exact mod27_23_18_negative_negative_positive m x y z hnorm hres h0 h1 hf hg hxy hyz hz

private theorem dispatch_negative_negative_positive (m : ℕ) (x y z : ℤ)
    (hnorm : (6*x-1)^2 + (6*y-1)^2 + (6*z-1)^2 = 24*(m:ℤ)+3)
    (hres : (x+y+z)%3 = 1)
    (hxy : (-1 : ℤ) * (6*y-1) ≤ (-1 : ℤ) * (6*x-1))
    (hyz : (1 : ℤ) * (6*z-1) ≤ (-1 : ℤ) * (6*y-1))
    (hz : 0 ≤ (1 : ℤ) * (6*z-1)) :
    ∃ i j k : ℕ, 729*m+91 = pent i + pent j + pent k := by
  have residue0 : (-2*x-2*y+z)%9 = 1 ∨ (-2*x-2*y+z)%9 = 4 ∨ (-2*x-2*y+z)%9 = 7 := by omega
  have residue1 : (-2*x+y-2*z)%9 = 1 ∨ (-2*x+y-2*z)%9 = 4 ∨ (-2*x+y-2*z)%9 = 7 := by omega
  rcases residue0 with hf | hf | hf <;> rcases residue1 with hg | hg | hg
  · exact dispatch_mod27 m x y z hnorm hres hf hg hxy hyz hz
  · exact mod9_1_4_negative_negative_positive m x y z hnorm hres hf hg hxy hyz hz
  · exact mod9_1_7_negative_negative_positive m x y z hnorm hres hf hg hxy hyz hz
  · exact mod9_4_1_negative_negative_positive m x y z hnorm hres hf hg hxy hyz hz
  · exact mod9_4_4_negative_negative_positive m x y z hnorm hres hf hg hxy hyz hz
  · exact mod9_4_7_negative_negative_positive m x y z hnorm hres hf hg hxy hyz hz
  · exact mod9_7_1_negative_negative_positive m x y z hnorm hres hf hg hxy hyz hz
  · exact mod9_7_4_negative_negative_positive m x y z hnorm hres hf hg hxy hyz hz
  · exact mod9_7_7_negative_negative_positive m x y z hnorm hres hf hg hxy hyz hz

private theorem dispatch_all_positive (m : ℕ) (x y z : ℤ)
    (hnorm : (6*x-1)^2 + (6*y-1)^2 + (6*z-1)^2 = 24*(m:ℤ)+3)
    (hres : (x+y+z)%3 = 1)
    (hxy : (1 : ℤ) * (6*y-1) ≤ (1 : ℤ) * (6*x-1))
    (hyz : (1 : ℤ) * (6*z-1) ≤ (1 : ℤ) * (6*y-1))
    (hz : 0 ≤ (1 : ℤ) * (6*z-1)) :
    ∃ i j k : ℕ, 729*m+91 = pent i + pent j + pent k := by
  have residue0 : (-2*x-2*y+z)%9 = 1 ∨ (-2*x-2*y+z)%9 = 4 ∨ (-2*x-2*y+z)%9 = 7 := by omega
  have residue1 : (-2*x+y-2*z)%9 = 1 ∨ (-2*x+y-2*z)%9 = 4 ∨ (-2*x+y-2*z)%9 = 7 := by omega
  rcases residue0 with hf | hf | hf <;> rcases residue1 with hg | hg | hg
  · exact mod9_1_1_all_positive m x y z hnorm hres hf hg hxy hyz hz
  · exact mod9_1_4_all_positive m x y z hnorm hres hf hg hxy hyz hz
  · exact mod9_1_7_all_positive m x y z hnorm hres hf hg hxy hyz hz
  · exact mod9_4_1_all_positive m x y z hnorm hres hf hg hxy hyz hz
  · exact mod9_4_4_all_positive m x y z hnorm hres hf hg hxy hyz hz
  · exact mod9_4_7_all_positive m x y z hnorm hres hf hg hxy hyz hz
  · exact mod9_7_1_all_positive m x y z hnorm hres hf hg hxy hyz hz
  · exact mod9_7_4_all_positive m x y z hnorm hres hf hg hxy hyz hz
  · exact mod9_7_7_all_positive m x y z hnorm hres hf hg hxy hyz hz


/-! Normalize three odd squares at the prime 3 using a norm-nine rotation. -/

private theorem rotate_nine (x y z : ℤ) (hx : x%2=1) (hy : y%2=1) (hz : z%2=1)
    (h : (x-y-z)%3 ≠ 0) :
    ∃ a b c : ℤ, a%2=1 ∧ b%2=1 ∧ c%2=1 ∧
      a%3≠0 ∧ b%3≠0 ∧ c%3≠0 ∧ a^2+b^2+c^2 = 9*(x^2+y^2+z^2) := by
  refine ⟨x+2*y+2*z, 2*x+y-2*z, 2*x-2*y+z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first | omega | ring

private theorem primitive_rotate_nine (x y z : ℤ) (hx : x%2=1) (hy : y%2=1) (hz : z%2=1)
    (h : x%3≠0 ∨ y%3≠0 ∨ z%3≠0) :
    ∃ a b c : ℤ, a%2=1 ∧ b%2=1 ∧ c%2=1 ∧
      a%3≠0 ∧ b%3≠0 ∧ c%3≠0 ∧ a^2+b^2+c^2 = 9*(x^2+y^2+z^2) := by
  by_cases hn : (x-y-z)%3 ≠ 0
  · exact rotate_nine x y z hx hy hz hn
  rcases h with h | h | h
  · obtain ⟨a,b,c,ha,hb,hc,ha3,hb3,hc3,he⟩ := rotate_nine (-x) y z (by omega) hy hz (by omega)
    exact ⟨a,b,c,ha,hb,hc,ha3,hb3,hc3,by simpa using he⟩
  · obtain ⟨a,b,c,ha,hb,hc,ha3,hb3,hc3,he⟩ := rotate_nine x (-y) z hx (by omega) hz (by omega)
    exact ⟨a,b,c,ha,hb,hc,ha3,hb3,hc3,by simpa using he⟩
  · obtain ⟨a,b,c,ha,hb,hc,ha3,hb3,hc3,he⟩ := rotate_nine x y (-z) hx hy (by omega) (by omega)
    exact ⟨a,b,c,ha,hb,hc,ha3,hb3,hc3,by simpa using he⟩

private theorem primitive_odd_squares
    (hsq : ∀ n : ℕ, n%8 = 3 → ∃ a b c : ℕ, Odd a ∧ Odd b ∧ Odd c ∧ a^2+b^2+c^2=n)
    (N : ℕ) (hN : N%8=3) :
    ∃ x y z : ℤ, x%2=1 ∧ y%2=1 ∧ z%2=1 ∧
      (x%3≠0 ∨ y%3≠0 ∨ z%3≠0) ∧ x^2+y^2+z^2 = (N:ℤ) := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    obtain ⟨a,b,c,ha,hb,hc,he⟩ := hsq N hN
    by_cases hprim : a%3≠0 ∨ b%3≠0 ∨ c%3≠0
    · have ha2 := Nat.odd_iff.mp ha
      have hb2 := Nat.odd_iff.mp hb
      have hc2 := Nat.odd_iff.mp hc
      refine ⟨a,b,c,by omega,by omega,by omega,?_,by exact_mod_cast he⟩
      rcases hprim with h | h | h <;> omega
    · have ha3 : a%3=0 := by omega
      have hb3 : b%3=0 := by omega
      have hc3 : c%3=0 := by omega
      obtain ⟨a',rfl⟩ := Nat.dvd_of_mod_eq_zero ha3
      obtain ⟨b',rfl⟩ := Nat.dvd_of_mod_eq_zero hb3
      obtain ⟨c',rfl⟩ := Nat.dvd_of_mod_eq_zero hc3
      let K := a'^2+b'^2+c'^2
      have heK : N = 9*K := by rw [← he]; unfold K; ring
      obtain ⟨x,y,z,hx,hy,hz,hp,hs⟩ := ih K (by omega) (by omega)
      obtain ⟨u,v,w,hu,hv,hw,hu3,hv3,hw3,hsum⟩ := primitive_rotate_nine x y z hx hy hz hp
      refine ⟨u,v,w,hu,hv,hw,Or.inl hu3,?_⟩
      rw [hsum, hs]
      exact_mod_cast heK.symm

private theorem integer_square_mod3 (a : ℤ) :
    (a%3=0 ∧ a^2%3=0) ∨ (a%3≠0 ∧ a^2%3=1) := by
  rcases (show a%3=0 ∨ a%3=1 ∨ a%3=2 from by omega) with h | h | h <;>
    norm_num [h, pow_two, Int.mul_emod a a 3]

private theorem find_shifted_integer_root (a : ℤ) (hodd : a%2=1) (ha : a%3≠0) :
    ∃ x : ℤ, (6*x-1)^2 = a^2 := by
  have h : a%6=1 ∨ a%6=5 := by omega
  rcases h with h | h
  · let x := (-a+1)/6
    have he : (6*x-1) = -a := by unfold x; omega
    exact ⟨x, by rw [he]; ring⟩
  · let x := (a+1)/6
    have he : (6*x-1) = a := by unfold x; omega
    exact ⟨x, by rw [he]⟩

/-- The ordinary three-squares theorem gives a ternary generalized pentagonal representation. -/
theorem generalized_from_three_squares
    (hsq : ∀ n : ℕ, n%8 = 3 → ∃ a b c : ℕ, Odd a ∧ Odd b ∧ Odd c ∧ a^2+b^2+c^2=n)
    (m : ℕ) : ∃ x y z : ℤ, (6*x-1)^2 + (6*y-1)^2 + (6*z-1)^2 = 24*(m:ℤ)+3 := by
  obtain ⟨a,b,c,ha,hb,hc,hprim,hsum⟩ := primitive_odd_squares hsq (24*m+3) (by omega)
  push_cast at hsum
  have h3 : ((a^2%3+b^2%3)+c^2%3)%3 = 0 := by omega
  have hn3 : a%3≠0 ∧ b%3≠0 ∧ c%3≠0 := by
    rcases integer_square_mod3 a with ⟨ha3,ha'⟩ | ⟨ha3,ha'⟩ <;>
    rcases integer_square_mod3 b with ⟨hb3,hb'⟩ | ⟨hb3,hb'⟩ <;>
    rcases integer_square_mod3 c with ⟨hc3,hc'⟩ | ⟨hc3,hc'⟩ <;> omega
  obtain ⟨x,hx⟩ := find_shifted_integer_root a ha hn3.1
  obtain ⟨y,hy⟩ := find_shifted_integer_root b hb hn3.2.1
  obtain ⟨z,hz⟩ := find_shifted_integer_root c hc hn3.2.2
  exact ⟨x,y,z,by rw [hx,hy,hz]; exact hsum⟩


theorem ordered_scale27_lift (m : ℕ) (x y z : ℤ)
    (hnorm : (6*x-1)^2 + (6*y-1)^2 + (6*z-1)^2 = 24*(m:ℤ)+3)
    (hxy : |(6*y-1)| ≤ |(6*x-1)|) (hyz : |(6*z-1)| ≤ |(6*y-1)|) :
    ∃ i j k : ℕ, 729*m+91 = pent i + pent j + pent k := by
  by_cases hclass : (m:ℤ)%3=1
  · have hres := (residue_of_norm m x y z hnorm).trans hclass
    by_cases hx : 0 ≤ (6*x-1)
    · simp only [abs_of_nonneg hx] at hxy
      by_cases hy : 0 ≤ (6*y-1)
      · simp only [abs_of_nonneg hy] at hxy hyz
        by_cases hz : 0 ≤ (6*z-1)
        · simp only [abs_of_nonneg hz] at hyz
          apply dispatch_all_positive m x y z hnorm hres <;> omega
        · simp only [abs_of_nonpos (le_of_not_ge hz)] at hyz
          apply integral_positive_positive_negative m x y z hnorm <;> omega
      · simp only [abs_of_nonpos (le_of_not_ge hy)] at hxy hyz
        by_cases hz : 0 ≤ (6*z-1)
        · simp only [abs_of_nonneg hz] at hyz
          apply integral_positive_negative_positive m x y z hnorm <;> omega
        · simp only [abs_of_nonpos (le_of_not_ge hz)] at hyz
          apply one_mod_three_positive_negative_negative m x y z hnorm hres <;> omega
    · simp only [abs_of_nonpos (le_of_not_ge hx)] at hxy
      by_cases hy : 0 ≤ (6*y-1)
      · simp only [abs_of_nonneg hy] at hxy hyz
        by_cases hz : 0 ≤ (6*z-1)
        · simp only [abs_of_nonneg hz] at hyz
          apply integral_negative_positive_positive m x y z hnorm <;> omega
        · simp only [abs_of_nonpos (le_of_not_ge hz)] at hyz
          apply one_mod_three_negative_positive_negative m x y z hnorm hres <;> omega
      · simp only [abs_of_nonpos (le_of_not_ge hy)] at hxy hyz
        by_cases hz : 0 ≤ (6*z-1)
        · simp only [abs_of_nonneg hz] at hyz
          apply dispatch_negative_negative_positive m x y z hnorm hres <;> omega
        · simp only [abs_of_nonpos (le_of_not_ge hz)] at hyz
          apply integral_all_negative m x y z hnorm <;> omega
  · exact ordered_lift m x y z hnorm hclass hxy hyz

/-- A generalized ternary representation at m lifts to an ordinary representation at 729*m+91. -/
theorem scale27_lift (m : ℕ)
    (hexists : ∃ x y z : ℤ, (6*x-1)^2 + (6*y-1)^2 + (6*z-1)^2 = 24*(m:ℤ)+3) :
    ∃ i j k : ℕ, 729*m+91 = pent i + pent j + pent k := by
  obtain ⟨x,y,z,hn⟩ := hexists
  rcases le_total |(6*y-1)| |(6*x-1)| with h | h
  · rcases le_total |(6*z-1)| |(6*y-1)| with hs | hs
    · exact ordered_scale27_lift m x y z hn h hs
    · rcases le_total |(6*z-1)| |(6*x-1)| with ht | ht
      · exact ordered_scale27_lift m x z y (by simpa only [add_assoc, add_comm, add_left_comm] using hn) ht hs
      · exact ordered_scale27_lift m z x y (by simpa only [add_assoc, add_comm, add_left_comm] using hn) ht h
  · rcases le_total |(6*z-1)| |(6*x-1)| with hs | hs
    · exact ordered_scale27_lift m y x z (by simpa only [add_assoc, add_comm, add_left_comm] using hn) h hs
    · rcases le_total |(6*z-1)| |(6*y-1)| with ht | ht
      · exact ordered_scale27_lift m y z x (by simpa only [add_assoc, add_comm, add_left_comm] using hn) ht hs
      · exact ordered_scale27_lift m z y x (by simpa only [add_assoc, add_comm, add_left_comm] using hn) ht h

theorem scale27_progression_of_three_squares
    (hsq : ∀ n : ℕ, n%8 = 3 → ∃ a b c : ℕ, Odd a ∧ Odd b ∧ Odd c ∧ a^2+b^2+c^2=n)
    (m : ℕ) : ∃ i j k : ℕ, 729*m+91 = pent i + pent j + pent k :=
  scale27_lift m (generalized_from_three_squares hsq m)

theorem high_valuation_of_three_squares
    (hsq : ∀ n : ℕ, n%8 = 3 → ∃ a b c : ℕ, Odd a ∧ Odd b ∧ Odd c ∧ a^2+b^2+c^2=n)
    (n : ℕ) (hn : 3^7 ∣ 24*n+3) : n ∉ NotSum3 := by
  obtain ⟨q,hq⟩ := hn
  norm_num at hq
  have h : n=729*(n/729)+91 := by omega
  intro hbad
  apply hbad
  rw [h]
  exact scale27_progression_of_three_squares hsq _



end PentagonalLift

namespace OMA.R_oeis_a003679_R3

open OMA.S_oeis_a003679

/-- The classical three-squares theorem in the residue class 3 modulo 8. -/
def H1 : Prop := ∀ n : ℕ, n%8 = 3 →
  ∃ a b c : ℕ, Odd a ∧ Odd b ∧ Odd c ∧ a^2+b^2+c^2=n

/-- The bounded count of exceptions, including the largest proposed exception. -/
def H2 : Prop := (NotSum3 ∩ Set.Iic 33066).ncard = 210 ∧ 33066 ∈ NotSum3

/-- The remaining tail, with the entire high 3-adic valuation slice removed. -/
def H3 : Prop := ∀ n : ℕ, 33066 < n → ¬ (3^7 ∣ 24*n+3) → n ∉ NotSum3

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a003679.main := by
  intro hThreeSquares hFinite hTail
  have hBound : ∀ n ∈ NotSum3, n ≤ 33066 := by
    intro n hn
    by_contra! h
    by_cases hValuation : 3^7 ∣ 24*n+3
    · exact PentagonalLift.high_valuation_of_three_squares hThreeSquares n hValuation hn
    · exact hTail n h hValuation hn
  have hSubset : NotSum3 ⊆ Set.Iic 33066 := hBound
  have hEq : NotSum3 ∩ Set.Iic 33066 = NotSum3 := Set.inter_eq_left.mpr hSubset
  exact ⟨hEq ▸ hFinite.1, (Set.finite_Iic 33066).subset hSubset, hFinite.2, hBound⟩

end OMA.R_oeis_a003679_R3
