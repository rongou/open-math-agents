import OMAStatements.S_arxiv_2610_06521
import Mathlib

namespace OMAH2610

open OMA.S_arxiv_2610_06521

lemma p7 : Prime (7 : ℤ) := by norm_num

lemma cop_nat_dvd (g : ℕ) (y R : ℤ) (n : ℕ) (hy : IsCoprime (g : ℤ) y) (h : (g : ℤ) ∣ R * y ^ n) :
    (g : ℤ) ∣ R := (hy.pow_right).dvd_of_dvd_mul_right h

lemma gcd_cop (a b c : ℤ) (h : Int.gcd a b = 1) (hc : c ∣ b) : IsCoprime c a := by
  have : IsCoprime a b := Int.isCoprime_iff_gcd_eq_one.mpr h
  exact (this.symm.of_isCoprime_of_dvd_left hc)

lemma seven_dvd_of_cube (x : ℤ) (h : (7 : ℤ) ∣ x ^ 3) : (7 : ℤ) ∣ x := p7.dvd_of_dvd_pow h

lemma not_both7 (x y : ℤ) (h : Int.gcd x y = 1) (hx : (7 : ℤ) ∣ x) (hy : (7 : ℤ) ∣ y) : False := by
  have h2 : (7 : ℤ) ∣ (x.gcd y : ℤ) := Int.dvd_coe_gcd hx hy
  rw [h] at h2; norm_num at h2

lemma not_both2 (x y : ℤ) (h : Int.gcd x y = 1) (hx : (2 : ℤ) ∣ x) (hy : (2 : ℤ) ∣ y) : False := by
  have h2 : (2 : ℤ) ∣ (x.gcd y : ℤ) := Int.dvd_coe_gcd hx hy
  rw [h] at h2; norm_num at h2

lemma fns7 (x y : ℤ) : (7 : ℤ) ∣ Fns x y ↔ (7 : ℤ) ∣ x := by
  have e : Fns x y = x ^ 3 + 7 * (-x ^ 2 * y + x * y ^ 2 + y ^ 3) := by unfold Fns; ring
  rw [e]
  constructor
  · intro h; apply seven_dvd_of_cube
    have := dvd_sub h (dvd_mul_right (7:ℤ) (-x ^ 2 * y + x * y ^ 2 + y ^ 3)); simpa using this
  · intro h; exact dvd_add (dvd_pow h (by norm_num)) (dvd_mul_right _ _)

lemma fsp7 (x y : ℤ) : (7 : ℤ) ∣ Fsp x y ↔ (7 : ℤ) ∣ x + y := by
  have e : Fsp x y = (x + y) ^ 3 + 7 * (-x ^ 2 * y) := by unfold Fsp; ring
  rw [e]
  constructor
  · intro h; apply seven_dvd_of_cube
    have := dvd_sub h (dvd_mul_right (7:ℤ) (-x ^ 2 * y)); simpa using this
  · intro h; exact dvd_add (dvd_pow h (by norm_num)) (dvd_mul_right _ _)

lemma fns49 (x y : ℤ) (h : Int.gcd x y = 1) : ¬ (49 : ℤ) ∣ Fns x y := by
  intro h49
  have h7 : (7 : ℤ) ∣ x := (fns7 x y).1 (dvd_trans ⟨7, by norm_num⟩ h49)
  obtain ⟨a, rfl⟩ := h7
  have e : Fns (7 * a) y = 49 * (7 * a ^ 3 - 7 * a ^ 2 * y + a * y ^ 2) + 7 * y ^ 3 := by unfold Fns; ring
  rw [e] at h49
  have : (49 : ℤ) ∣ 7 * y ^ 3 := by
    have := dvd_sub h49 (dvd_mul_right (49:ℤ) (7 * a ^ 3 - 7 * a ^ 2 * y + a * y ^ 2)); simpa using this
  have : (7 : ℤ) ∣ y ^ 3 := by
    obtain ⟨c, hc⟩ := this; exact ⟨c, by linarith⟩
  exact not_both7 _ y h ⟨a, rfl⟩ (seven_dvd_of_cube y this)

lemma fsp49 (x y : ℤ) (h : Int.gcd x y = 1) : ¬ (49 : ℤ) ∣ Fsp x y := by
  intro h49
  have h7 : (7 : ℤ) ∣ x + y := (fsp7 x y).1 (dvd_trans ⟨7, by norm_num⟩ h49)
  obtain ⟨t, ht⟩ := h7
  have hx : x = 7 * t - y := by linarith
  subst hx
  have e : Fsp (7 * t - y) y = 49 * (2 * t * y ^ 2 - 7 * t ^ 2 * y + 7 * t ^ 3) - 7 * y ^ 3 := by unfold Fsp; ring
  rw [e] at h49
  have : (49 : ℤ) ∣ 7 * y ^ 3 := by
    have := dvd_sub (dvd_mul_right (49:ℤ) (2 * t * y ^ 2 - 7 * t ^ 2 * y + 7 * t ^ 3)) h49; simpa using this
  have : (7 : ℤ) ∣ y ^ 3 := by
    obtain ⟨c, hc⟩ := this; exact ⟨c, by linarith⟩
  have hy := seven_dvd_of_cube y this
  exact not_both7 _ y h (dvd_sub (dvd_mul_right 7 t) hy) hy

lemma v_le (F : ℤ) (h : ¬ (49 : ℤ) ∣ F) : padicValInt 7 F ≤ 1 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  by_contra hc
  have : ((7 : ℕ) : ℤ) ^ 2 ∣ F := (padicValInt_dvd_iff (p := 7) 2 F).2 (Or.inr (by omega))
  exact h (by norm_num at this; exact this)

lemma mod16 : ∀ A B : ZMod 16,
    (2*A+1) ^ 3 - 7 * (2*A+1) ^ 2 * (2*B+1) + 7 * (2*A+1) * (2*B+1) ^ 2 + 7 * (2*B+1) ^ 3 = 8 := by
  decide

lemma mod2 : ∀ X Y : ZMod 2, ¬ (X = 0 ∧ Y = 0) → ¬ (X = 1 ∧ Y = 1) →
    X ^ 3 - 7 * X ^ 2 * Y + 7 * X * Y ^ 2 + 7 * Y ^ 3 = 1 := by decide

lemma mod2b : ∀ X Y : ZMod 2, ¬ (X = 0 ∧ Y = 0) →
    X ^ 3 - 4 * X ^ 2 * Y + 3 * X * Y ^ 2 + Y ^ 3 = 1 := by decide

lemma z2 (x : ℤ) : (x : ZMod 2) = 0 ↔ (2:ℤ) ∣ x := ZMod.intCast_zmod_eq_zero_iff_dvd x 2

lemma z2one (x : ℤ) : (x : ZMod 2) = 1 ↔ Odd x := by
  rw [← Int.not_even_iff_odd, even_iff_two_dvd, ← z2]
  constructor
  · intro h h0; rw [h0] at h; exact absurd h (by decide)
  · intro h; generalize (x : ZMod 2) = X at h; revert X; decide

lemma odd_of_z (F : ℤ) (h : (F : ZMod 2) = 1) : ¬ (2 : ℤ) ∣ F := by
  rw [← z2, h]; decide

end OMAH2610

open OMA.S_arxiv_2610_06521 OMAH2610 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_06521.main := by
  refine ⟨fun x y hxy => ?_, fun x y => ?_⟩
  swap
  · unfold Fns Fsp; ring
  have hc : IsCoprime x y := Int.isCoprime_iff_gcd_eq_one.mpr hxy
  have hc3 : IsCoprime y (x ^ 3) := (hc.symm).pow_right
  have hF1 : Int.gcd y (Fns x y) = 1 := by
    apply Int.isCoprime_iff_gcd_eq_one.mp
    have : Fns x y = x ^ 3 + y * (-7 * x ^ 2 + 7 * x * y + 7 * y ^ 2) := by unfold Fns; ring
    rw [this]; exact hc3.add_mul_left_right _
  have hF2 : Int.gcd y (Fsp x y) = 1 := by
    apply Int.isCoprime_iff_gcd_eq_one.mp
    have : Fsp x y = x ^ 3 + y * (-4 * x ^ 2 + 3 * x * y + y ^ 2) := by unfold Fsp; ring
    rw [this]; exact hc3.add_mul_left_right _
  have hnb : ¬ ((x : ZMod 2) = 0 ∧ (y : ZMod 2) = 0) := by
    rintro ⟨h1, h2⟩; exact not_both2 x y hxy ((z2 x).1 h1) ((z2 y).1 h2)
  have hodd : Odd (Fsp x y) := by
    rw [← z2one]; unfold Fsp; push_cast; exact mod2b _ _ hnb
  -- gcd part 1
  have g1 : Int.gcd (Fns x y) (Hns x y) ∣ 2 ^ 21 * 7 ^ 7 := by
    set g := Int.gcd (Fns x y) (Hns x y)
    have hgF : (g : ℤ) ∣ Fns x y := Int.gcd_dvd_left _ _
    have hgH : (g : ℤ) ∣ Hns x y := Int.gcd_dvd_right _ _
    have hid : (60*x^6 - 728*y*x^5 + 3584*y^2*x^4 - 10416*y^3*x^3 + 23716*y^4*x^2 - 37240*y^5*x + 12544*y^6) * Fns x y
        + (-3*x^2 + 28*y*x - 63*y^2) * Hns x y = 87808 * y ^ 9 := by unfold Fns Hns; ring
    have h1 : (g : ℤ) ∣ 87808 * y ^ 9 := by
      rw [← hid]; exact dvd_add (dvd_mul_of_dvd_right hgF _) (dvd_mul_of_dvd_right hgH _)
    have hcop : IsCoprime (g : ℤ) y := gcd_cop y (Fns x y) g hF1 hgF
    have h2 : (g : ℤ) ∣ 87808 := cop_nat_dvd g y _ 9 hcop h1
    have h3 : g ∣ 87808 := by exact_mod_cast h2
    exact dvd_trans h3 (by norm_num)
  have g2 : Int.gcd (x * Hsp x y) (y * Fsp x y) ∣ 7 ^ 7 := by
    set g := Int.gcd (x * Hsp x y) (y * Fsp x y)
    have hgA : (g : ℤ) ∣ x * Hsp x y := Int.gcd_dvd_left _ _
    have hgB : (g : ℤ) ∣ y * Fsp x y := Int.gcd_dvd_right _ _
    have hHc : IsCoprime y (Hsp x y) := by
      have c1 : ∀ (p q : ℤ) (n : ℕ), p = x ^ n + y * q → IsCoprime y p := by
        intro p q n hp; rw [hp]; exact ((hc.symm).pow_right).add_mul_left_right _
      unfold Hsp
      refine IsCoprime.mul_right (IsCoprime.mul_right (IsCoprime.mul_right ?_ ?_) ?_) ?_
      · exact c1 _ 1 1 (by ring)
      · exact c1 _ (-5*x+y) 2 (by ring)
      · exact c1 _ (-5*x+8*y) 2 (by ring)
      · exact c1 _ (-5*x^3+8*x^2*y-7*x*y^2+7*y^3) 4 (by ring)
    have hxF : IsCoprime x (Fsp x y) := by
      have : Fsp x y = y ^ 3 + x * (x ^ 2 - 4 * x * y + 3 * y ^ 2) := by unfold Fsp; ring
      rw [this]; exact (hc.pow_right).add_mul_left_right _
    have hgy : IsCoprime (g : ℤ) y :=
      (IsCoprime.mul_right hc.symm hHc).symm.of_isCoprime_of_dvd_left hgA
    have hgF : (g : ℤ) ∣ Fsp x y := hgy.dvd_of_dvd_mul_left hgB
    have hgx : IsCoprime (g : ℤ) x := hxF.symm.of_isCoprime_of_dvd_left hgF
    have hgH : (g : ℤ) ∣ Hsp x y := hgx.dvd_of_dvd_mul_left hgA
    have hid : (-x^8 + 15*y*x^7 - 85*y^2*x^6 + 225*y^3*x^5 - 267*y^4*x^4 + 78*y^5*x^3 + 69*y^6*x^2 - 266*y^7*x + 287*y^8) * Fsp x y
        + (x^2 - 5*y*x + y^2) * Hsp x y = 343 * y ^ 11 := by unfold Fsp Hsp; ring
    have h1 : (g : ℤ) ∣ 343 * y ^ 11 := by
      rw [← hid]; exact dvd_add (dvd_mul_of_dvd_right hgF _) (dvd_mul_of_dvd_right hgH _)
    have h2 : (g : ℤ) ∣ 343 := cop_nat_dvd g y _ 11 hgy h1
    have h3 : g ∣ 343 := by exact_mod_cast h2
    exact dvd_trans h3 (by norm_num)
  have hv1 := v_le _ (fns49 x y hxy)
  have hv2 := v_le _ (fsp49 x y hxy)
  -- v2
  have hv2a : Odd x ∧ Odd y → padicValInt 2 (Fns x y) = 3 := by
    rintro ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
    have hz : ((Fns (2*a+1) (2*b+1) : ℤ) : ZMod 16) = 8 := by
      unfold Fns; push_cast; exact mod16 _ _
    have h8 : (8 : ℤ) ∣ Fns (2*a+1) (2*b+1) - 8 * 1 := by
      have : (16:ℤ) ∣ Fns (2*a+1) (2*b+1) - 8 := by
        have h0 : (((Fns (2*a+1) (2*b+1) - 8 : ℤ)) : ZMod 16) = 0 := by push_cast; rw [hz]; ring
        exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 16).1 h0
      exact dvd_trans ⟨2, by norm_num⟩ this
    have h16 : ¬ (16 : ℤ) ∣ Fns (2*a+1) (2*b+1) := by
      intro hd
      have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (Fns (2*a+1) (2*b+1)) 16).2 (by exact_mod_cast hd)
      rw [hz] at h0; exact absurd h0 (by decide)
    have hne : Fns (2*a+1) (2*b+1) ≠ 0 := by rintro h; rw [h] at h16; exact h16 (dvd_zero _)
    have hd8 : (8:ℤ) ∣ Fns (2*a+1) (2*b+1) := by simpa using dvd_add h8 (dvd_refl (8:ℤ))
    have ge : 3 ≤ padicValInt 2 (Fns (2*a+1) (2*b+1)) := by
      have := (padicValInt_dvd_iff (p := 2) 3 (Fns (2*a+1) (2*b+1))).1 (by norm_num; exact hd8)
      tauto
    have le : padicValInt 2 (Fns (2*a+1) (2*b+1)) < 4 := by
      by_contra hh
      exact h16 (by
        have := (padicValInt_dvd_iff (p := 2) 4 (Fns (2*a+1) (2*b+1))).2 (Or.inr (by omega))
        norm_num at this; exact this)
    omega
  have hv2b : ¬ (Odd x ∧ Odd y) → padicValInt 2 (Fns x y) = 0 := by
    intro hn
    apply padicValInt.eq_zero_of_not_dvd
    apply odd_of_z
    unfold Fns; push_cast
    apply mod2 _ _ hnb
    rwa [z2one, z2one]
  refine ⟨⟨g1, g2, hF1, hF2⟩, ⟨hv1, hv2, fns7 x y, fsp7 x y⟩, ⟨?_, ?_, hodd⟩⟩
  · by_cases h : Odd x ∧ Odd y
    · exact Or.inr (hv2a h)
    · exact Or.inl (hv2b h)
  · constructor
    · intro h3; by_contra hn; rw [hv2b hn] at h3; exact absurd h3 (by norm_num)
    · exact hv2a
