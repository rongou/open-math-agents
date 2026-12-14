import OMAStatements.S_mo_217902
import Mathlib

-- Credit: @pankajarm

open OMA.S_mo_217902

namespace OMA.X185w7C

section Gen

variable {R : Type} [CommRing R]

theorem piOne : principalIdeal (1 : R) = ⊤ :=
  (Ideal.eq_top_iff_one _).mpr ⟨1, (one_mul 1).symm⟩

theorem mkEqOne (I : Ideal R) (x : R) : Ideal.Quotient.mk I x = 1 ↔ x - 1 ∈ I := by
  rw [← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq]

theorem isUnitMk (I : Ideal R) (x : R) :
    IsUnit (Ideal.Quotient.mk I x) ↔ ∃ y, x * y - 1 ∈ I := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : R ⧸ I)
    refine ⟨y, ?_⟩
    rw [← mkEqOne, map_mul, hy, ← hu, Units.mul_inv]
  · rintro ⟨y, hy⟩
    rw [← mkEqOne, map_mul] at hy
    exact isUnit_iff_exists_inv.mpr ⟨_, hy⟩

theorem partOne (O : Subring R) :
    (∀ I : Ideal R, I ≤ orderConductor O ↔ ∀ x ∈ I, x ∈ O) ∧
    (orderConductor O = principalIdeal (1 : R) ↔ ∀ r : R, r ∈ O) ∧
    (∀ x y : R,
      Ideal.Quotient.mk (orderConductor O) x = Ideal.Quotient.mk (orderConductor O) y →
      ((∃ u : Rˣ, (u : R) * x ∈ O) ↔ (∃ u : Rˣ, (u : R) * y ∈ O))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro I
    constructor
    · intro h x hx
      have := h hx 1
      rwa [mul_one] at this
    · intro h x hx r
      exact h _ (I.mul_mem_right r hx)
  · rw [piOne]
    constructor
    · intro h r
      have : (1 : R) ∈ orderConductor O := by rw [h]; trivial
      have := this r
      rwa [one_mul] at this
    · intro h
      exact (Ideal.eq_top_iff_one _).mpr (fun r => h _)
  · intro x y hxy
    rw [Ideal.Quotient.eq] at hxy
    have key : ∀ a b : R, a - b ∈ orderConductor O →
        (∃ u : Rˣ, (u : R) * a ∈ O) → (∃ u : Rˣ, (u : R) * b ∈ O) := by
      rintro a b hab ⟨u, hu⟩
      refine ⟨u, ?_⟩
      have h2 := hab u
      have : (u : R) * b = (u : R) * a - (a - b) * u := by ring
      rw [this]
      exact O.sub_mem hu h2
    refine ⟨key x y hxy, key y x ?_⟩
    have := (orderConductor O).neg_mem hxy
    rwa [neg_sub] at this

theorem isDefOne (O : Subring R) :
    IsDefiningModulus O (principalIdeal (1 : R)) ↔
      ∀ x : R, IsUnit (Ideal.Quotient.mk (orderConductor O) x) →
        ∃ u : Rˣ, (u : R) * x ∈ O := by
  constructor
  · intro h x hx
    refine h x hx ?_
    rw [mkEqOne, piOne]; trivial
  · intro h x hx _
    exact h x hx

theorem partTwo (O : Subring R) :
    IsDefiningModulus O (orderConductor O) ∧
    (∀ M₁ M₂ : Ideal R, M₂ ≤ M₁ → IsDefiningModulus O M₁ → IsDefiningModulus O M₂) ∧
    (IsDefiningModulus O (principalIdeal (1 : R)) ↔
      ∀ x : R, IsUnit (Ideal.Quotient.mk (orderConductor O) x) →
        ∃ u : Rˣ, (u : R) * x ∈ O) := by
  refine ⟨?_, ?_, isDefOne O⟩
  · intro x _ hx
    rw [mkEqOne] at hx
    refine ⟨1, ?_⟩
    have := hx 1
    rw [mul_one] at this
    have h2 : (1 : R) * x = (x - 1) + 1 := by ring
    rw [Units.val_one, h2]
    exact O.add_mem this O.one_mem
  · intro M₁ M₂ hle h1 x hx hx2
    refine h1 x hx ?_
    rw [mkEqOne] at hx2 ⊢
    exact hle hx2

end Gen

theorem gMulRe (z w : GaussInt) : (z * w).re = z.re * w.re - z.im * w.im := rfl
theorem gMulIm (z w : GaussInt) : (z * w).im = z.re * w.im + z.im * w.re := rfl
theorem gSubRe (z w : GaussInt) : (z - w).re = z.re - w.re := rfl
theorem gSubIm (z w : GaussInt) : (z - w).im = z.im - w.im := rfl
theorem gAddRe (z w : GaussInt) : (z + w).re = z.re + w.re := rfl
theorem gAddIm (z w : GaussInt) : (z + w).im = z.im + w.im := rfl
theorem gOneRe : (1 : GaussInt).re = 1 := rfl
theorem gOneIm : (1 : GaussInt).im = 0 := rfl

theorem gext {z w : GaussInt} (h1 : z.re = w.re) (h2 : z.im = w.im) : z = w := by
  cases z; cases w
  simp only at h1 h2
  rw [h1, h2]

theorem memO (f : ℕ) (z : GaussInt) : z ∈ gaussOrder f ↔ (f : ℤ) ∣ z.im := Iff.rfl

theorem memPf (n : ℤ) (x : GaussInt) :
    x ∈ principalIdeal (⟨n, 0⟩ : GaussInt) ↔ n ∣ x.re ∧ n ∣ x.im := by
  constructor
  · rintro ⟨r, rfl⟩
    refine ⟨⟨r.re, ?_⟩, ⟨r.im, ?_⟩⟩
    · rw [gMulRe]; ring
    · rw [gMulIm]; ring
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨⟨a, b⟩, gext ?_ ?_⟩
    · rw [gMulRe, ha]; ring
    · rw [gMulIm, hb]; ring

theorem condEq (f : ℕ) :
    orderConductor (gaussOrder f) = principalIdeal (⟨(f : Int), 0⟩ : GaussInt) := by
  ext x
  rw [memPf]
  constructor
  · intro h
    have h1 := h 1
    have h2 := h ⟨0, 1⟩
    rw [memO, gMulIm] at h1 h2
    simp only [gOneIm, gOneRe, mul_zero, mul_one, zero_add, add_zero] at h1 h2
    exact ⟨h2, h1⟩
  · rintro ⟨h1, h2⟩ r
    rw [memO, gMulIm]
    exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)

theorem unitCases (u : GaussIntˣ) :
    ((u : GaussInt).re = 0 ∧ ((u : GaussInt).im = 1 ∨ (u : GaussInt).im = -1)) ∨
    ((u : GaussInt).im = 0 ∧ ((u : GaussInt).re = 1 ∨ (u : GaussInt).re = -1)) := by
  have h := u.mul_inv
  have hre := congrArg GaussInt.re h
  have him := congrArg GaussInt.im h
  rw [gMulRe, gOneRe] at hre
  rw [gMulIm, gOneIm] at him
  set a := (u : GaussInt)
  set b := ((u⁻¹ : GaussIntˣ) : GaussInt)
  have hn : (a.re ^ 2 + a.im ^ 2) * (b.re ^ 2 + b.im ^ 2) = 1 := by
    have : (a.re ^ 2 + a.im ^ 2) * (b.re ^ 2 + b.im ^ 2) =
      (a.re * b.re - a.im * b.im) ^ 2 + (a.re * b.im + a.im * b.re) ^ 2 := by ring
    rw [this, hre, him]; norm_num
  have hn1 : a.re ^ 2 + a.im ^ 2 = 1 :=
    Int.eq_one_of_mul_eq_one_right (by positivity) hn
  have hr : -1 ≤ a.re ∧ a.re ≤ 1 := by constructor <;> nlinarith [sq_nonneg a.im]
  have hi : -1 ≤ a.im ∧ a.im ≤ 1 := by constructor <;> nlinarith [sq_nonneg a.re]
  have hr' : a.re = 0 ∨ a.re = 1 ∨ a.re = -1 := by omega
  have hi' : a.im = 0 ∨ a.im = 1 ∨ a.im = -1 := by omega
  rcases hr' with h0 | h0 | h0 <;> rcases hi' with h1 | h1 | h1 <;> rw [h0, h1] at hn1 <;>
    norm_num at hn1 <;> simp [h0, h1]

def gI : GaussIntˣ where
  val := ⟨0, 1⟩
  inv := ⟨0, -1⟩
  val_inv := rfl
  inv_val := rfl

theorem unitIff (f : ℕ) (z : GaussInt) :
    (∃ u : GaussIntˣ, (u : GaussInt) * z ∈ gaussOrder f) ↔
      ((f : Int) ∣ z.re ∨ (f : Int) ∣ z.im) := by
  constructor
  · rintro ⟨u, hu⟩
    rw [memO, gMulIm] at hu
    rcases unitCases u with ⟨h0, h1 | h1⟩ | ⟨h0, h1 | h1⟩ <;> rw [h0, h1] at hu
    · left; simpa using hu
    · left; simpa using hu
    · right; simpa using hu
    · right; simpa using hu
  · rintro (h | h)
    · refine ⟨gI, ?_⟩
      rw [memO, gMulIm]
      simpa [gI] using h
    · refine ⟨1, ?_⟩
      rw [memO, Units.val_one, one_mul]
      exact h

theorem unitOfCop (f : ℤ) (x : GaussInt) (h : IsCoprime (x.re ^ 2 + x.im ^ 2) f) :
    IsUnit (Ideal.Quotient.mk (principalIdeal (⟨f, 0⟩ : GaussInt)) x) := by
  obtain ⟨a, b, hab⟩ := h
  rw [isUnitMk]
  refine ⟨⟨a * x.re, -(a * x.im)⟩, ?_⟩
  rw [memPf, gSubRe, gSubIm, gMulRe, gMulIm, gOneRe, gOneIm]
  refine ⟨⟨-b, ?_⟩, ⟨0, ?_⟩⟩
  · simp only
    linear_combination hab
  · simp only; ring

theorem notDvd (f n : ℤ) (h0 : 0 < n) (h : n < f) : ¬ f ∣ n :=
  fun hd => absurd (Int.le_of_dvd h0 hd) (by omega)

theorem twoCase (x : GaussInt)
    (hx : IsUnit (Ideal.Quotient.mk (principalIdeal (⟨((2 : ℕ) : ℤ), 0⟩ : GaussInt)) x)) :
    ((2 : ℕ) : ℤ) ∣ x.re ∨ ((2 : ℕ) : ℤ) ∣ x.im := by
  rw [isUnitMk] at hx
  obtain ⟨y, hy⟩ := hx
  rw [memPf, gSubRe, gSubIm, gMulRe, gMulIm, gOneRe, gOneIm] at hy
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd] at hy ⊢
  push_cast at hy
  have key : ∀ a b c d : ZMod 2, a * c - b * d - 1 = 0 → a * d + b * c = 0 → a = 0 ∨ b = 0 := by
    decide
  exact key _ _ _ _ hy.1 (by simpa using hy.2)

theorem oddCop (m : ℕ) (hm : Odd m) : IsCoprime (2 : ℤ) (m : ℤ) := by
  obtain ⟨j, rfl⟩ := hm
  refine ⟨-(j : ℤ), 1, ?_⟩
  push_cast; ring

theorem bigCase (f : ℕ) (hf : 3 ≤ f) :
    ∃ x : GaussInt, IsUnit (Ideal.Quotient.mk (principalIdeal (⟨(f : ℤ), 0⟩ : GaussInt)) x) ∧
      ¬ (f : ℤ) ∣ x.re ∧ ¬ (f : ℤ) ∣ x.im := by
  obtain ⟨k, m, hm, hfm⟩ := Nat.exists_eq_two_pow_mul_odd (n := f) (by omega)
  have hm1 : 1 ≤ m := hm.pos
  rcases Nat.eq_zero_or_pos k with hk | hk
  · -- f odd
    subst hk
    simp only [pow_zero, one_mul] at hfm
    subst hfm
    refine ⟨⟨1, 1⟩, unitOfCop _ _ ?_, ?_, ?_⟩
    · have := oddCop f hm
      simpa using this
    · exact notDvd _ _ (by norm_num) (by simp only; omega)
    · exact notDvd _ _ (by norm_num) (by simp only; omega)
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hpos : (2 : ℤ) ≤ 2 ^ (k' + 1) := by
      calc (2 : ℤ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (k' + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hfz : (f : ℤ) = 2 ^ (k' + 1) * (m : ℤ) := by rw [hfm]; push_cast; ring
    rcases Nat.lt_or_ge m 3 with hm3 | hm3
    · have hm1' : m = 1 := by
        rcases hm with ⟨j, hj⟩
        omega
      subst hm1'
      have hk2 : 1 ≤ k' := by
        by_contra hc
        have : k' = 0 := by omega
        subst this
        omega
      have hpos4 : (4 : ℤ) ≤ 2 ^ (k' + 1) := by
        calc (4 : ℤ) = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (k' + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      refine ⟨⟨1, 2⟩, unitOfCop _ _ ?_, ?_, ?_⟩
      · rw [hfz]
        simp only [Nat.cast_one, mul_one]
        apply IsCoprime.pow_right
        exact ⟨1, -2, by norm_num⟩
      · exact notDvd _ _ (by norm_num) (by simp only; rw [hfz]; push_cast; omega)
      · exact notDvd _ _ (by norm_num) (by simp only; rw [hfz]; push_cast; omega)
    · have hmz : (3 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm3
      refine ⟨⟨(m : ℤ), 2 ^ (k' + 1)⟩, unitOfCop _ _ ?_, ?_, ?_⟩
      · rw [hfz]
        simp only
        apply IsCoprime.mul_right
        · apply IsCoprime.pow_right
          have h2m : IsCoprime ((m : ℤ) * (m : ℤ)) 2 :=
            IsCoprime.mul_left (oddCop m hm).symm (oddCop m hm).symm
          have := h2m.add_mul_left_left (2 * (2 ^ k') ^ 2)
          have e : (m : ℤ) ^ 2 + (2 ^ (k' + 1)) ^ 2 = (m : ℤ) * (m : ℤ) + 2 * (2 * (2 ^ k') ^ 2) := by
            ring
          rw [e]; exact this
        · have h1 : IsCoprime ((2 : ℤ) ^ (2 * (k' + 1))) (m : ℤ) := (oddCop m hm).pow_left
          have := h1.add_mul_left_left (m : ℤ)
          have e : (m : ℤ) ^ 2 + (2 ^ (k' + 1)) ^ 2 = (2 : ℤ) ^ (2 * (k' + 1)) + (m : ℤ) * (m : ℤ) := by
            ring
          rw [e]; exact this
      · refine notDvd _ _ (by simp only; omega) ?_
        simp only; rw [hfz]; nlinarith
      · refine notDvd _ _ (by positivity) ?_
        simp only; rw [hfz]; nlinarith

theorem partThree (f : ℕ) (hf : 1 ≤ f) :
    orderConductor (gaussOrder f) = principalIdeal (⟨(f : Int), 0⟩ : GaussInt) ∧
    (∀ z : GaussInt,
      (∃ u : GaussIntˣ, (u : GaussInt) * z ∈ gaussOrder f) ↔
        ((f : Int) ∣ z.re ∨ (f : Int) ∣ z.im)) ∧
    (IsDefiningModulus (gaussOrder f) (principalIdeal (1 : GaussInt)) ↔ (f = 1 ∨ f = 2)) := by
  refine ⟨condEq f, unitIff f, ?_⟩
  rw [isDefOne, condEq]
  simp only [unitIff]
  constructor
  · intro h
    by_contra hc
    obtain ⟨x, hx1, hx2, hx3⟩ := bigCase f (by omega)
    rcases h x hx1 with h' | h'
    · exact hx2 h'
    · exact hx3 h'
  · rintro (rfl | rfl) x hx
    · left; simp
    · exact twoCase x hx

theorem notTop3 : principalIdeal (⟨3, 0⟩ : GaussInt) ≠ principalIdeal (1 : GaussInt) := by
  intro h
  have : (1 : GaussInt) ∈ principalIdeal (⟨3, 0⟩ : GaussInt) := by
    rw [h]; exact ⟨1, (one_mul 1).symm⟩
  rw [memPf, gOneRe] at this
  omega

theorem maxThree : IsMaximalIdeal (principalIdeal (⟨3, 0⟩ : GaussInt)) := by
  refine ⟨notTop3, ?_⟩
  intro J hJ
  by_cases hle : J ≤ principalIdeal (⟨3, 0⟩ : GaussInt)
  · exact Or.inl (le_antisymm hle hJ)
  · right
    rw [piOne]
    obtain ⟨x, hxJ, hx3⟩ := Set.not_subset.mp hle
    have hx3' : ¬ ((3 : ℤ) ∣ x.re ∧ (3 : ℤ) ∣ x.im) := by
      rw [← memPf]; exact hx3
    have hN : ¬ (3 : ℤ) ∣ x.re ^ 2 + x.im ^ 2 := by
      intro hd
      apply hx3'
      have key : ∀ a b : ZMod 3, a * a + b * b = 0 → a = 0 ∧ b = 0 := by decide
      have hd' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (by exact_mod_cast hd)
      push_cast at hd'
      have := key (x.re : ZMod 3) (x.im : ZMod 3) (by rw [← sq, ← sq]; exact hd')
      exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp this.1,
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp this.2⟩
    obtain ⟨a, b, hab⟩ := (Prime.coprime_iff_not_dvd Int.prime_three).mpr hN
    have h3J : (⟨3, 0⟩ : GaussInt) ∈ J := hJ ⟨1, (one_mul _).symm⟩
    have hNJ : x * ⟨x.re, -x.im⟩ ∈ J := J.mul_mem_right _ hxJ
    have e : (1 : GaussInt) = ⟨a, 0⟩ * ⟨3, 0⟩ + ⟨b, 0⟩ * (x * ⟨x.re, -x.im⟩) := by
      apply gext
      · simp only [gOneRe, gAddRe, gMulRe, gMulIm]
        linear_combination -hab
      · simp only [gOneIm, gAddIm, gMulRe, gMulIm]; ring
    rw [Ideal.eq_top_iff_one, e]
    exact J.add_mem (J.mul_mem_left _ h3J) (J.mul_mem_left _ hNJ)

theorem partFour :
    (orderConductor (gaussOrder 2) ≠ principalIdeal (1 : GaussInt) ∧
      IsDefiningModulus (gaussOrder 2) (principalIdeal (1 : GaussInt))) ∧
    (IsMaximalIdeal (principalIdeal (⟨3, 0⟩ : GaussInt)) ∧
      ∀ M : Ideal GaussInt, orderConductor (gaussOrder 3) ≤ M →
        (IsDefiningModulus (gaussOrder 3) M ↔ M = orderConductor (gaussOrder 3))) := by
  refine ⟨⟨?_, (partThree 2 (by norm_num)).2.2.mpr (Or.inr rfl)⟩, maxThree, ?_⟩
  · rw [ne_eq, (partOne (gaussOrder 2)).2.1]
    intro h
    have := h ⟨0, 1⟩
    rw [memO] at this
    simp only at this
    omega
  · intro M hM
    have hc : orderConductor (gaussOrder 3) = principalIdeal (⟨3, 0⟩ : GaussInt) := by
      rw [condEq]; rfl
    constructor
    · intro hdef
      rw [hc] at hM ⊢
      rcases maxThree.2 M hM with h | h
      · exact h
      · exfalso
        rw [h] at hdef
        have := (partThree 3 (by norm_num)).2.2.mp hdef
        omega
    · rintro rfl
      exact (partTwo _).1

theorem solC : type_of% @OMA.S_mo_217902.main :=
  ⟨fun R _ O => partOne O, fun R _ O => partTwo O, partThree, partFour.1, partFour.2⟩

end OMA.X185w7C

theorem OMA.solution : type_of% @OMA.S_mo_217902.main := OMA.X185w7C.solC
