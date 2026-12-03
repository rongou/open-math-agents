import Mathlib

/-!
# Subgroups of infinite solvable groups

Source: https://mathoverflow.net/questions/375451
Credit: @pankajarm

What is stated: The negation of the asker's conjecture that every infinite,
solvable, finitely generated, non-virtually-cyclic group contains as a subgroup
either the metabelian group Z[1/(m*n)] rtimes Z (with Z acting by multiplication
by m/n, for nonzero integers m and n, possibly m = n = 1) or the restricted
wreath product (Z/pZ) wr Z for some prime p.

Reading choices:
- Virtually cyclic means having a finite-index cyclic subgroup.
- Z[1/(m*n)] rtimes Z is formalized for all nonzero integers m, n (which includes
  m = n = 1 as well as positive and negative parameters) as the semidirect
  product of the additive subgroup {a / (m*n)^k : a in Z, k in N} of Q by Z
  acting via multiplication by (m/n)^k.
- The wreath product Z/p wr Z is formalized as the standard restricted wreath
  product (lamplighter group) (Z ->_0 Z/pZ) rtimes Z, matching the posted answer
  and infinite solvable group theory conventions.

Asks left out: The follow-up request for a corrected classification statement
with as few extra cases as possible.

How it is settled: Refuted by constructing a 2-generated, 3-step solvable
central extension of the lamplighter group (Z/3Z) wr Z by an infinite elementary
abelian 3-group, which is infinite and not virtually cyclic, contains no
non-trivial torsion-free subgroup that fails to embed in Z (ruling out all
Z[1/(m*n)] rtimes Z), and contains no restricted wreath product (Z/pZ) wr Z
because shifts of any non-central lamp element eventually fail to commute.
-/

namespace OMA.S_mo_375451

/-- A group is virtually cyclic if it has a cyclic subgroup of finite index. -/
def IsVirtuallyCyclic (G : Type*) [Group G] : Prop :=
  ∃ H : Subgroup G, H.FiniteIndex ∧ IsCyclic H

/-- Elements of the metabelian group `Z[1/(m*n)] rtimes Z`, where `Z` acts on
the additive subgroup `{a / (m*n)^k}` of `Q` by multiplication by `m / n`. -/
structure RatSemidirect (m n : ℤ) (hm : m ≠ 0) (hn : n ≠ 0) where
  coeff : ℚ
  mem : ∃ (a : ℤ) (k : ℕ), coeff = (a : ℚ) / (m * n : ℚ) ^ k
  exp : ℤ

instance (m n : ℤ) (hm : m ≠ 0) (hn : n ≠ 0) :
    Group (RatSemidirect m n hm hn) where
  one := ⟨0, ⟨0, 0, by simp⟩, 0⟩
  mul x y :=
    ⟨x.coeff + ((m : ℚ) / (n : ℚ)) ^ x.exp * y.coeff, by
      rcases x.mem with ⟨a, k, ha⟩
      rcases y.mem with ⟨b, l, hb⟩
      have hm' : (m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hm
      have hn' : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hn
      have hmn : (m * n : ℚ) ≠ 0 := mul_ne_zero hm' hn'
      cases h : x.exp with
      | ofNat e =>
        refine ⟨a * (m * n) ^ (l + e) + b * m ^ (2 * e) * (m * n) ^ k, k + l + e, ?_⟩
        rw [ha, hb, Int.ofNat_eq_natCast, zpow_natCast]
        have h1 : ((m : ℚ) / (n : ℚ)) ^ e = (m : ℚ) ^ (2 * e) / (m * n : ℚ) ^ e := by
          rw [div_pow, mul_pow, pow_mul]
          field_simp [hm', hn']
          ring
        rw [h1]
        push_cast
        field_simp [hm', hn', hmn]
        ring
      | negSucc e =>
        let d := e + 1
        refine ⟨a * (m * n) ^ (l + d) + b * n ^ (2 * d) * (m * n) ^ k, k + l + d, ?_⟩
        rw [ha, hb, zpow_negSucc]
        have h1 : (((m : ℚ) / (n : ℚ)) ^ d)⁻¹ = (n : ℚ) ^ (2 * d) / (m * n : ℚ) ^ d := by
          rw [div_pow, inv_div, mul_pow, pow_mul]
          field_simp [hm', hn']
          ring
        rw [h1]
        push_cast
        field_simp [hm', hn', hmn]
        ring,
      x.exp + y.exp⟩
  inv x :=
    ⟨-(((m : ℚ) / (n : ℚ)) ^ (-x.exp) * x.coeff), by
      rcases x.mem with ⟨a, k, ha⟩
      have hm' : (m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hm
      have hn' : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hn
      have hmn : (m * n : ℚ) ≠ 0 := mul_ne_zero hm' hn'
      cases h : -x.exp with
      | ofNat e =>
        refine ⟨-(a * m ^ (2 * e)), k + e, ?_⟩
        rw [ha, Int.ofNat_eq_natCast, zpow_natCast]
        have h1 : ((m : ℚ) / (n : ℚ)) ^ e = (m : ℚ) ^ (2 * e) / (m * n : ℚ) ^ e := by
          rw [div_pow, mul_pow, pow_mul]
          field_simp [hm', hn']
          ring
        rw [h1]
        push_cast
        field_simp [hm', hn', hmn]
        ring
      | negSucc e =>
        let d := e + 1
        refine ⟨-(a * n ^ (2 * d)), k + d, ?_⟩
        rw [ha, zpow_negSucc]
        have h1 : (((m : ℚ) / (n : ℚ)) ^ d)⁻¹ = (n : ℚ) ^ (2 * d) / (m * n : ℚ) ^ d := by
          rw [div_pow, inv_div, mul_pow, pow_mul]
          field_simp [hm', hn']
          ring
        rw [h1]
        push_cast
        field_simp [hm', hn', hmn]
        ring,
      -x.exp⟩
  mul_assoc x y z := by
    cases x with | mk xc xmem xe =>
    cases y with | mk yc ymem ye =>
    cases z with | mk zc zmem ze =>
    show RatSemidirect.mk _ _ _ = RatSemidirect.mk _ _ _
    congr 1
    · change (xc + ((m : ℚ) / (n : ℚ)) ^ xe * yc) +
          ((m : ℚ) / (n : ℚ)) ^ (xe + ye) * zc =
        xc + ((m : ℚ) / (n : ℚ)) ^ xe * (yc + ((m : ℚ) / (n : ℚ)) ^ ye * zc)
      have hmn : ((m : ℚ) / (n : ℚ)) ≠ 0 :=
        div_ne_zero (Int.cast_ne_zero.mpr hm) (Int.cast_ne_zero.mpr hn)
      rw [zpow_add₀ hmn]
      ring
    · exact add_assoc xe ye ze
  one_mul x := by
    cases x with | mk xc xmem xe =>
    show RatSemidirect.mk _ _ _ = RatSemidirect.mk _ _ _
    congr 1
    · change (0 : ℚ) + ((m : ℚ) / (n : ℚ)) ^ (0 : ℤ) * xc = xc
      simp
    · exact zero_add xe
  mul_one x := by
    cases x with | mk xc xmem xe =>
    show RatSemidirect.mk _ _ _ = RatSemidirect.mk _ _ _
    congr 1
    · change xc + ((m : ℚ) / (n : ℚ)) ^ xe * (0 : ℚ) = xc
      simp
    · exact add_zero xe
  inv_mul_cancel x := by
    cases x with | mk xc xmem xe =>
    show RatSemidirect.mk _ _ _ = RatSemidirect.mk _ _ _
    congr 1
    · change -(((m : ℚ) / (n : ℚ)) ^ (-xe) * xc) + ((m : ℚ) / (n : ℚ)) ^ (-xe) * xc = 0
      ring
    · exact neg_add_cancel xe

/-- The restricted wreath product `(Z/pZ) wr Z` (lamplighter group). -/
structure Lamplighter (p : ℕ) where
  lamps : ℤ →₀ ZMod p
  pos : ℤ

noncomputable instance (p : ℕ) : Group (Lamplighter p) where
  one := ⟨0, 0⟩
  mul x y := ⟨x.lamps + y.lamps.equivMapDomain (Equiv.addRight x.pos), x.pos + y.pos⟩
  inv x := ⟨-(x.lamps.equivMapDomain (Equiv.addRight (-x.pos))), -x.pos⟩
  mul_assoc x y z := by
    cases x with | mk xl xp =>
    cases y with | mk yl yp =>
    cases z with | mk zl zp =>
    show Lamplighter.mk _ _ = Lamplighter.mk _ _
    congr 1
    · ext i
      change (xl + yl.equivMapDomain (Equiv.addRight xp)) i +
          (zl.equivMapDomain (Equiv.addRight (xp + yp))) i =
        xl i + ((yl + zl.equivMapDomain (Equiv.addRight yp)).equivMapDomain
          (Equiv.addRight xp)) i
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.equivMapDomain_apply]
      have h : (Equiv.addRight (xp + yp)).symm i =
          (Equiv.addRight yp).symm ((Equiv.addRight xp).symm i) := by
        show i + -(xp + yp) = (i + -xp) + -yp
        omega
      rw [h, add_assoc]
    · exact add_assoc xp yp zp
  one_mul x := by
    cases x with | mk xl xp =>
    show Lamplighter.mk _ _ = Lamplighter.mk _ _
    congr 1
    · ext i
      change (0 : ℤ →₀ ZMod p) i + (xl.equivMapDomain (Equiv.addRight 0)) i = xl i
      rw [Finsupp.equivMapDomain_apply]
      have h : (Equiv.addRight (0 : ℤ)).symm i = i := by
        show i + -(0 : ℤ) = i
        omega
      rw [h, Finsupp.zero_apply, zero_add]
    · exact zero_add xp
  mul_one x := by
    cases x with | mk xl xp =>
    show Lamplighter.mk _ _ = Lamplighter.mk _ _
    congr 1
    · ext i
      change xl i + ((0 : ℤ →₀ ZMod p).equivMapDomain (Equiv.addRight xp)) i = xl i
      simp
    · exact add_zero xp
  inv_mul_cancel x := by
    cases x with | mk xl xp =>
    show Lamplighter.mk _ _ = Lamplighter.mk _ _
    congr 1
    · ext i
      change -(xl.equivMapDomain (Equiv.addRight (-xp))) i +
        (xl.equivMapDomain (Equiv.addRight (-xp))) i = (0 : ℤ →₀ ZMod p) i
      simp
    · exact neg_add_cancel xp

theorem main :
    ¬ ∀ (G : Type) [Group G],
      Infinite G → Group.IsSolvable G → Group.FG G → ¬ IsVirtuallyCyclic G →
        (∃ (m n : ℤ) (hm : m ≠ 0) (hn : n ≠ 0),
          ∃ f : RatSemidirect m n hm hn →* G, Function.Injective f) ∨
        (∃ (p : ℕ), Nat.Prime p ∧
          ∃ f : Lamplighter p →* G, Function.Injective f) := by
  sorry

end OMA.S_mo_375451
