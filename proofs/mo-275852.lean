-- Credit: @dynamicwebpaige
import OMAStatements.S_mo_275852

namespace OMA_mo_275852_proof

open Finset

/-! ### Part 1: Elementary arithmetic and Gaussian-integer character sums -/

lemma p_ge_17 {p a : ℕ} (hp : p.Prime) (hp8 : p % 8 = 1) (hpa : p = a ^ 2 + 1) :
    17 ≤ p ∧ 4 ≤ a ∧ 4 ∣ a := by
  have hp_ne1 : p ≠ 1 := hp.ne_one
  have hp_ne9 : p ≠ 9 := by
    intro h
    subst h
    exact absurd hp (by decide)
  have hp17 : 17 ≤ p := by omega
  have ha4 : 4 ≤ a := by
    by_contra h
    have : a ≤ 3 := by omega
    nlinarith
  have ha_div4 : 4 ∣ a := by
    have h1 : a ^ 2 % 8 = 0 := by omega
    have h2 : a % 4 = 0 := by
      have hsq : (a % 4) ^ 2 % 8 = 0 := by
        rw [← h1]
        have hq : a = 4 * (a / 4) + a % 4 := (Nat.div_add_mod a 4).symm
        conv_rhs => rw [hq]
        have : (4 * (a / 4) + a % 4) ^ 2 =
            8 * (2 * (a / 4) ^ 2 + (a / 4) * (a % 4)) + (a % 4) ^ 2 := by ring
        rw [this, Nat.mul_add_mod]
      set r := a % 4
      have h3 : r < 4 := Nat.mod_lt a (by decide)
      interval_cases r <;> omega
    exact Nat.dvd_of_mod_eq_zero h2
  exact ⟨hp17, ha4, ha_div4⟩

lemma sum_two_squares_unique {p a : ℕ} {x y : ℤ}
    (hp : p.Prime) (hpa : p = a ^ 2 + 1) (hxy : x ^ 2 + y ^ 2 = (p : ℤ)) :
    (x ^ 2 = 1 ∧ y ^ 2 = (a : ℤ) ^ 2) ∨ (x ^ 2 = (a : ℤ) ^ 2 ∧ y ^ 2 = 1) := by
  have hpz : (p : ℤ) = (a : ℤ) ^ 2 + 1 := by exact_mod_cast hpa
  have hprod : (x - y * (a : ℤ)) * (x + y * (a : ℤ)) = (p : ℤ) * (x ^ 2 - (a : ℤ) ^ 2) := by
    linear_combination -x ^ 2 * hpz - (a : ℤ) ^ 2 * hxy
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hdvd : (p : ℤ) ∣ (x - y * (a : ℤ)) * (x + y * (a : ℤ)) := ⟨x ^ 2 - (a : ℤ) ^ 2, hprod⟩
  have hp_pos : (0 : ℤ) < p := Nat.cast_pos.mpr hp.pos
  have hpos : (0 : ℤ) < (a : ℤ) ^ 2 + 1 := by positivity
  have hne : (a : ℤ) ^ 2 + 1 ≠ 0 := hpos.ne'
  rcases hprime.dvd_or_dvd hdvd with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hbf : (x * (a : ℤ) + y) ^ 2 + (x - y * (a : ℤ)) ^ 2 = (p : ℤ) ^ 2 := by
      linear_combination ((a : ℤ) ^ 2 + 1) * hxy - (p : ℤ) * hpz
    rw [hk] at hbf
    have hpk : (p : ℤ) ^ 2 * k ^ 2 ≤ (p : ℤ) ^ 2 := by
      have hsq : 0 ≤ (x * (a : ℤ) + y) ^ 2 := sq_nonneg _
      have hm : ((p : ℤ) * k) ^ 2 = (p : ℤ) ^ 2 * k ^ 2 := by ring
      linarith
    have hk_le : k ^ 2 ≤ 1 :=
      le_of_mul_le_mul_left (by rw [mul_one]; exact hpk) (sq_pos_of_pos hp_pos)
    have hk_p : 0 ≤ k ^ 2 + 2 * k + 1 := by
      rw [show k ^ 2 + 2 * k + 1 = (k + 1) ^ 2 by ring]; exact sq_nonneg _
    have hk_m : 0 ≤ k ^ 2 - 2 * k + 1 := by
      rw [show k ^ 2 - 2 * k + 1 = (k - 1) ^ 2 by ring]; exact sq_nonneg _
    have hk_cases : k = 0 ∨ k = 1 ∨ k = -1 := by omega
    rcases hk_cases with rfl | rfl | rfl
    · have hx : x = y * (a : ℤ) := by linarith
      have hy2 : y ^ 2 * ((a : ℤ) ^ 2 + 1) = 1 * ((a : ℤ) ^ 2 + 1) := by
        rw [hx] at hxy; linear_combination hxy + hpz
      have hy1 : y ^ 2 = 1 := mul_right_cancel₀ hne hy2
      right; exact ⟨by rw [hx, mul_pow, hy1, one_mul], hy1⟩
    · have h0 : x * (a : ℤ) + y = 0 := sq_eq_zero_iff.mp (by linear_combination hbf)
      have hy : y = -(x * (a : ℤ)) := by linarith
      have hx2 : x ^ 2 * ((a : ℤ) ^ 2 + 1) = 1 * ((a : ℤ) ^ 2 + 1) := by
        rw [hy] at hxy; linear_combination hxy + hpz
      have hx1 : x ^ 2 = 1 := mul_right_cancel₀ hne hx2
      left; exact ⟨hx1, by rw [hy, neg_sq, mul_pow, hx1, one_mul]⟩
    · have h0 : x * (a : ℤ) + y = 0 := sq_eq_zero_iff.mp (by linear_combination hbf)
      have hy : y = -(x * (a : ℤ)) := by linarith
      have hx2 : x ^ 2 * ((a : ℤ) ^ 2 + 1) = 1 * ((a : ℤ) ^ 2 + 1) := by
        rw [hy] at hxy; linear_combination hxy + hpz
      have hx1 : x ^ 2 = 1 := mul_right_cancel₀ hne hx2
      left; exact ⟨hx1, by rw [hy, neg_sq, mul_pow, hx1, one_mul]⟩
  · have hbf : (x * (a : ℤ) - y) ^ 2 + (x + y * (a : ℤ)) ^ 2 = (p : ℤ) ^ 2 := by
      linear_combination ((a : ℤ) ^ 2 + 1) * hxy - (p : ℤ) * hpz
    rw [hk] at hbf
    have hpk : (p : ℤ) ^ 2 * k ^ 2 ≤ (p : ℤ) ^ 2 := by
      have hsq : 0 ≤ (x * (a : ℤ) - y) ^ 2 := sq_nonneg _
      have hm : ((p : ℤ) * k) ^ 2 = (p : ℤ) ^ 2 * k ^ 2 := by ring
      linarith
    have hk_le : k ^ 2 ≤ 1 :=
      le_of_mul_le_mul_left (by rw [mul_one]; exact hpk) (sq_pos_of_pos hp_pos)
    have hk_p : 0 ≤ k ^ 2 + 2 * k + 1 := by
      rw [show k ^ 2 + 2 * k + 1 = (k + 1) ^ 2 by ring]; exact sq_nonneg _
    have hk_m : 0 ≤ k ^ 2 - 2 * k + 1 := by
      rw [show k ^ 2 - 2 * k + 1 = (k - 1) ^ 2 by ring]; exact sq_nonneg _
    have hk_cases : k = 0 ∨ k = 1 ∨ k = -1 := by omega
    rcases hk_cases with rfl | rfl | rfl
    · have hx : x = -(y * (a : ℤ)) := by linarith
      have hy2 : y ^ 2 * ((a : ℤ) ^ 2 + 1) = 1 * ((a : ℤ) ^ 2 + 1) := by
        rw [hx] at hxy; linear_combination hxy + hpz
      have hy1 : y ^ 2 = 1 := mul_right_cancel₀ hne hy2
      right; exact ⟨by rw [hx, neg_sq, mul_pow, hy1, one_mul], hy1⟩
    · have h0 : x * (a : ℤ) - y = 0 := sq_eq_zero_iff.mp (by linear_combination hbf)
      have hy : y = x * (a : ℤ) := by linarith
      have hx2 : x ^ 2 * ((a : ℤ) ^ 2 + 1) = 1 * ((a : ℤ) ^ 2 + 1) := by
        rw [hy] at hxy; linear_combination hxy + hpz
      have hx1 : x ^ 2 = 1 := mul_right_cancel₀ hne hx2
      left; exact ⟨hx1, by rw [hy, mul_pow, hx1, one_mul]⟩
    · have h0 : x * (a : ℤ) - y = 0 := sq_eq_zero_iff.mp (by linear_combination hbf)
      have hy : y = x * (a : ℤ) := by linarith
      have hx2 : x ^ 2 * ((a : ℤ) ^ 2 + 1) = 1 * ((a : ℤ) ^ 2 + 1) := by
        rw [hy] at hxy; linear_combination hxy + hpz
      have hx1 : x ^ 2 = 1 := mul_right_cancel₀ hne hx2
      left; exact ⟨hx1, by rw [hy, mul_pow, hx1, one_mul]⟩

section CharSums

variable {p a : ℕ} [Fact p.Prime]

private abbrev GI := Zsqrtd (-1)
private def giI : GI := ⟨0, 1⟩

private lemma gi_star_re (z : GI) : (star z).re = z.re := by
  cases z; rfl

private lemma gi_star_im (z : GI) : (star z).im = -z.im := by
  cases z; rfl

private lemma gi_re_add (x y : GI) : (x + y).re = x.re + y.re := by
  cases x; cases y; rfl

private lemma gi_im_add (x y : GI) : (x + y).im = x.im + y.im := by
  cases x; cases y; rfl

private lemma gi_re_neg (x : GI) : (-x).re = -x.re := by
  cases x; rfl

private lemma gi_im_neg (x : GI) : (-x).im = -x.im := by
  cases x; rfl

private lemma gi_re_mul (x y : GI) : (x * y).re = x.re * y.re - x.im * y.im := by
  cases x; cases y; change _ * _ + (-1) * _ * _ = _; ring

private lemma gi_im_mul (x y : GI) : (x * y).im = x.re * y.im + x.im * y.re := by
  cases x; cases y; rfl

private lemma gi_re_neg_i_mul_sub_star (z : GI) : (-giI * (z - star z)).re = 2 * z.im := by
  simp only [sub_eq_add_neg, gi_re_neg, gi_im_neg, gi_re_mul,
    gi_re_add, gi_im_add, gi_star_re, gi_star_im, giI]
  ring

private lemma gi_re_sum {ι : Type*} (s : Finset ι) (f : ι → GI) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => simp [Finset.sum_insert hx, ih]

private lemma gi_norm_mul (x y : GI) :
    (x * y).re ^ 2 + (x * y).im ^ 2 = (x.re ^ 2 + x.im ^ 2) * (y.re ^ 2 + y.im ^ 2) := by
  simp only [gi_re_mul, gi_im_mul]
  ring

private lemma giI_sq : giI ^ 2 = (-1 : GI) := by
  ext <;> simp [giI, sq]

private lemma giI_pow_four : giI ^ 4 = (1 : GI) := by
  have : giI ^ 4 = (giI ^ 2) ^ 2 := by ring
  rw [this, giI_sq]
  ring

private lemma giI_pow_mod_four (n : ℕ) : giI ^ n = giI ^ (n % 4) := by
  conv_lhs => rw [← Nat.div_add_mod n 4]
  rw [pow_add, pow_mul, giI_pow_four, one_pow, one_mul]

private lemma star_giI : star giI = -giI := by
  ext <;> simp [giI]

private lemma zmod_units_card : Fintype.card (ZMod p)ˣ = p - 1 := by
  let e : (ZMod p)ˣ ≃ {x : ZMod p // x ≠ 0} :=
    { toFun := fun u => ⟨u.1, Units.ne_zero u⟩
      invFun := fun x => Units.mk0 x.1 x.2
      left_inv := fun u => Units.ext rfl
      right_inv := fun x => Subtype.ext rfl }
  rw [Fintype.card_congr e, Fintype.card_subtype_compl, ZMod.card p]
  have h1 : Fintype.card {x : ZMod p // x = 0} = 1 := by simp
  omega

private lemma orderOf_gen (g : (ZMod p)ˣ) (hg : ∀ u : (ZMod p)ˣ, ∃ k : ℕ, g ^ k = u) :
    orderOf g = p - 1 := by
  have hpos : 0 < orderOf g := orderOf_pos_iff.mpr (isOfFinOrder_of_finite g)
  have hle1 : orderOf g ≤ p - 1 := by
    have hd : orderOf g ∣ Fintype.card (ZMod p)ˣ := orderOf_dvd_card
    rw [zmod_units_card] at hd
    have hp : p.Prime := Fact.out
    exact Nat.le_of_dvd (by have := hp.two_le; omega) hd
  have hle2 : p - 1 ≤ orderOf g := by
    rw [← zmod_units_card]
    have hsurj : Function.Surjective (fun i : Fin (orderOf g) => g ^ i.1) := by
      intro u
      rcases hg u with ⟨k, rfl⟩
      refine ⟨⟨k % orderOf g, Nat.mod_lt k hpos⟩, ?_⟩
      conv_rhs => rw [← Nat.div_add_mod k (orderOf g)]
      rw [pow_add, pow_mul, pow_orderOf_eq_one, one_pow, one_mul]
    have := Fintype.card_le_of_surjective _ hsurj
    simpa using this
  omega

lemma exists_nat_gen :
    ∃ g : (ZMod p)ˣ, ∀ u : (ZMod p)ˣ, ∃ k : ℕ, g ^ k = u := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  refine ⟨g, fun u => ?_⟩
  obtain ⟨k, hk⟩ := hg u
  cases k with
  | ofNat n =>
    refine ⟨n, ?_⟩
    simpa using hk
  | negSucc n =>
    have hd_pos : 0 < orderOf g := orderOf_pos_iff.mpr (isOfFinOrder_of_finite g)
    have hle : n + 1 ≤ (n + 1) * orderOf g := Nat.le_mul_of_pos_right (n + 1) hd_pos
    refine ⟨(n + 1) * orderOf g - (n + 1), ?_⟩
    have hmul : g ^ ((n + 1) * orderOf g - (n + 1)) * g ^ (n + 1) = 1 := by
      rw [← pow_add, Nat.sub_add_cancel hle, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
    have hinv : g ^ ((n + 1) * orderOf g - (n + 1)) = (g ^ (n + 1))⁻¹ :=
      eq_inv_of_mul_eq_one_left hmul
    rw [hinv, ← zpow_negSucc]
    exact hk

private lemma pow_eq_pow_mod_orderOf {G : Type*} [Group G] (g : G) {m k : ℕ}
    (h : g ^ m = g ^ k) : m % orderOf g = k % orderOf g := by
  rcases le_total k m with hkm | hmk
  · have hsub : g ^ (m - k) = 1 := by
      have hm : m = (m - k) + k := (Nat.sub_add_cancel hkm).symm
      rw [hm, pow_add] at h
      exact mul_right_cancel (h.trans (one_mul _).symm)
    have hd : orderOf g ∣ (m - k) := orderOf_dvd_of_pow_eq_one hsub
    rcases hd with ⟨q, hq⟩
    have hm : m = k + orderOf g * q := by omega
    rw [hm, Nat.add_mul_mod_self_left]
  · have hsub : g ^ (k - m) = 1 := by
      have hk : k = (k - m) + m := (Nat.sub_add_cancel hmk).symm
      rw [hk, pow_add] at h
      exact mul_right_cancel (h.symm.trans (one_mul _).symm)
    have hd : orderOf g ∣ (k - m) := orderOf_dvd_of_pow_eq_one hsub
    rcases hd with ⟨q, hq⟩
    have hk : k = m + orderOf g * q := by omega
    rw [hk, Nat.add_mul_mod_self_left]

/-- Given a primitive root `g` of `(ZMod p)ˣ` with `4 ∣ p - 1`, construct the quartic character
`χ : ZMod p → ℤ[i]` sending `g ↦ i`. -/
noncomputable def quarticChar (g : (ZMod p)ˣ)
    (hg : ∀ u : (ZMod p)ˣ, ∃ k : ℕ, g ^ k = u) : ZMod p → GI :=
  fun x => if h : x = 0 then 0 else giI ^ (Classical.choose (hg (Units.mk0 x h)))

private lemma quarticChar_zero (g : (ZMod p)ˣ) (hg : ∀ u, ∃ k : ℕ, g ^ k = u) :
    quarticChar g hg 0 = 0 := by
  simp [quarticChar]

private lemma quarticChar_pow_gen (g : (ZMod p)ˣ) (hg : ∀ u, ∃ k : ℕ, g ^ k = u)
    (h4 : 4 ∣ p - 1) (k : ℕ) :
    quarticChar g hg ((g ^ k : (ZMod p)ˣ) : ZMod p) = giI ^ k := by
  have hne : ((g ^ k : (ZMod p)ˣ) : ZMod p) ≠ 0 := Units.ne_zero _
  simp only [quarticChar, dif_neg hne]
  set m := Classical.choose (hg (Units.mk0 ((g ^ k : (ZMod p)ˣ) : ZMod p) hne))
  have hm : g ^ m = g ^ k := by
    have := Classical.choose_spec (hg (Units.mk0 ((g ^ k : (ZMod p)ˣ) : ZMod p) hne))
    exact this.trans (Units.ext rfl)
  have hord : orderOf g = p - 1 := orderOf_gen g hg
  have hmod : m % (p - 1) = k % (p - 1) := by
    rw [← hord]; exact pow_eq_pow_mod_orderOf g hm
  rcases h4 with ⟨r, hr⟩
  have hmod4 : m % 4 = k % 4 := by
    have h1 := Nat.mod_mod_of_dvd m ⟨r, hr⟩
    have h2 := Nat.mod_mod_of_dvd k ⟨r, hr⟩
    omega
  rw [giI_pow_mod_four m, giI_pow_mod_four k, hmod4]

private lemma quarticChar_mul (g : (ZMod p)ˣ) (hg : ∀ u, ∃ k : ℕ, g ^ k = u)
    (h4 : 4 ∣ p - 1) (x y : ZMod p) :
    quarticChar g hg (x * y) = quarticChar g hg x * quarticChar g hg y := by
  by_cases hx : x = 0
  · subst hx; simp [quarticChar_zero]
  by_cases hy : y = 0
  · subst hy; simp [quarticChar_zero]
  obtain ⟨k, hk⟩ := hg (Units.mk0 x hx)
  obtain ⟨m, hm⟩ := hg (Units.mk0 y hy)
  have hxk : x = ((g ^ k : (ZMod p)ˣ) : ZMod p) := by
    simpa using (congr_arg Units.val hk).symm
  have hym : y = ((g ^ m : (ZMod p)ˣ) : ZMod p) := by
    simpa using (congr_arg Units.val hm).symm
  have hxy : x * y = ((g ^ (k + m) : (ZMod p)ˣ) : ZMod p) := by
    rw [hxk, hym, pow_add, Units.val_mul]
  rw [hxy, hxk, hym, quarticChar_pow_gen g hg h4, quarticChar_pow_gen g hg h4,
    quarticChar_pow_gen g hg h4, pow_add]

private lemma quarticChar_one (g : (ZMod p)ˣ) (hg : ∀ u, ∃ k : ℕ, g ^ k = u) (h4 : 4 ∣ p - 1) :
    quarticChar g hg 1 = 1 := by
  have : (1 : ZMod p) = ((g ^ 0 : (ZMod p)ˣ) : ZMod p) := by simp
  rw [this, quarticChar_pow_gen g hg h4 0, pow_zero]

private lemma quarticChar_values (g : (ZMod p)ˣ) (hg : ∀ u, ∃ k : ℕ, g ^ k = u)
    {x : ZMod p} (hx : x ≠ 0) :
    quarticChar g hg x = 1 ∨ quarticChar g hg x = giI ∨
      quarticChar g hg x = -1 ∨ quarticChar g hg x = -giI := by
  simp only [quarticChar, dif_neg hx]
  set m := Classical.choose (hg (Units.mk0 x hx))
  rw [giI_pow_mod_four m]
  have hlt : m % 4 < 4 := Nat.mod_lt m (by decide)
  interval_cases (m % 4)
  · left; simp
  · right; left; simp
  · right; right; left; exact giI_sq
  · right; right; right
    have : giI ^ 3 = giI ^ 2 * giI := by ring
    rw [this, giI_sq]; ring

private lemma quarticChar_star_mul_self (g : (ZMod p)ˣ) (hg : ∀ u, ∃ k : ℕ, g ^ k = u)
    {x : ZMod p} (hx : x ≠ 0) :
    quarticChar g hg x * star (quarticChar g hg x) = 1 := by
  rcases quarticChar_values g hg hx with h | h | h | h <;> rw [h]
  · simp
  · rw [star_giI]; have := giI_sq; linear_combination -this
  · simp
  · rw [star_neg, star_giI]; have := giI_sq; linear_combination -this

lemma quarticChar_sq_eq_pm_one (g : (ZMod p)ˣ) (hg : ∀ u, ∃ k : ℕ, g ^ k = u)
    {x : ZMod p} (hx : x ≠ 0) :
    (quarticChar g hg x) ^ 2 = 1 ∨ (quarticChar g hg x) ^ 2 = -1 := by
  rcases quarticChar_values g hg hx with h | h | h | h <;> rw [h]
  · left; ring
  · right; exact giI_sq
  · left; ring
  · right; have := giI_sq; linear_combination this

private lemma quarticChar_mul_sq_eq_star (g : (ZMod p)ˣ) (hg : ∀ u, ∃ k : ℕ, g ^ k = u)
    (x : ZMod p) :
    quarticChar g hg x * (quarticChar g hg x) ^ 2 = star (quarticChar g hg x) := by
  by_cases hx : x = 0
  · subst hx; simp [quarticChar_zero]
  rcases quarticChar_values g hg hx with h | h | h | h <;> rw [h]
  · simp
  · rw [star_giI]; have := giI_sq; linear_combination giI * this
  · simp
  · rw [star_neg, star_giI]; have := giI_sq; linear_combination -giI * this

private lemma star_quarticChar_sq (g : (ZMod p)ˣ) (hg : ∀ u, ∃ k : ℕ, g ^ k = u) (x : ZMod p) :
    star ((quarticChar g hg x) ^ 2) = (quarticChar g hg x) ^ 2 := by
  by_cases hx : x = 0
  · subst hx; simp [quarticChar_zero]
  rcases quarticChar_sq_eq_pm_one g hg hx with h | h <;> rw [h] <;> simp

lemma zmod_two_ne_zero (hp8 : p % 8 = 1) : (2 : ZMod p) ≠ 0 := by
  have hp : p.Prime := Fact.out
  have hp2 := hp.two_le
  intro h
  have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
  have : p ≤ 2 := Nat.le_of_dvd (by decide) hd
  omega

lemma gen_half_pow_eq_neg_one (g : (ZMod p)ˣ) (hg : ∀ u, ∃ k : ℕ, g ^ k = u)
    (hp8 : p % 8 = 1) :
    ((g ^ ((p - 1) / 2) : (ZMod p)ˣ) : ZMod p) = -1 := by
  have hp : p.Prime := Fact.out
  have hp2 := hp.two_le
  have hsq : ((g ^ ((p - 1) / 2) : (ZMod p)ˣ) : ZMod p) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← pow_mul]
    have hm : (p - 1) / 2 * 2 = p - 1 := by omega
    rw [hm, ← orderOf_gen g hg, pow_orderOf_eq_one, Units.val_one]
  have hne1 : ((g ^ ((p - 1) / 2) : (ZMod p)ˣ) : ZMod p) ≠ 1 := by
    intro h
    have hu : g ^ ((p - 1) / 2) = 1 := Units.ext h
    have hd : orderOf g ∣ (p - 1) / 2 := orderOf_dvd_of_pow_eq_one hu
    rw [orderOf_gen g hg] at hd
    have : p - 1 ≤ (p - 1) / 2 := Nat.le_of_dvd (by omega) hd
    omega
  have hfac : (((g ^ ((p - 1) / 2) : (ZMod p)ˣ) : ZMod p) - 1) *
      (((g ^ ((p - 1) / 2) : (ZMod p)ˣ) : ZMod p) + 1) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp hfac with h | h
  · exact absurd (sub_eq_zero.mp h) hne1
  · linear_combination h

private lemma quarticChar_neg_one (g : (ZMod p)ˣ) (hg : ∀ u, ∃ k : ℕ, g ^ k = u)
    (hp8 : p % 8 = 1) :
    quarticChar g hg (-1 : ZMod p) = 1 := by
  have h4 : 4 ∣ p - 1 := by omega
  rw [← gen_half_pow_eq_neg_one g hg hp8, quarticChar_pow_gen g hg h4, giI_pow_mod_four]
  have : ((p - 1) / 2) % 4 = 0 := by omega
  rw [this, pow_zero]

private lemma sum_quarticChar (g : (ZMod p)ˣ) (hg : ∀ u, ∃ k : ℕ, g ^ k = u) (h4 : 4 ∣ p - 1) :
    ∑ x : ZMod p, quarticChar g hg x = 0 := by
  have hgne : (g : ZMod p) ≠ 0 := Units.ne_zero g
  have hchi_g : quarticChar g hg (g : ZMod p) = giI := by
    have := quarticChar_pow_gen g hg h4 1
    simpa using this
  have hshift : ∑ x : ZMod p, quarticChar g hg ((g : ZMod p) * x) =
      ∑ x : ZMod p, quarticChar g hg x := by
    refine Fintype.sum_equiv (Equiv.mulLeft₀ (g : ZMod p) hgne) _ _ (fun _ => rfl)
  have hmul : ∑ x : ZMod p, quarticChar g hg ((g : ZMod p) * x) =
      giI * ∑ x : ZMod p, quarticChar g hg x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [quarticChar_mul g hg h4, hchi_g]
  have h0 : (giI - 1) * ∑ x : ZMod p, quarticChar g hg x = 0 := by
    linear_combination hmul.symm.trans hshift
  have hgi : (giI - 1 : GI) ≠ 0 := by
    intro h
    have := congr_arg Zsqrtd.im h
    simp [giI] at this
  exact (mul_eq_zero.mp h0).resolve_left hgi

private lemma sum_quarticChar_sq (g : (ZMod p)ˣ) (hg : ∀ u, ∃ k : ℕ, g ^ k = u) (h4 : 4 ∣ p - 1) :
    ∑ x : ZMod p, (quarticChar g hg x) ^ 2 = 0 := by
  have hgne : (g : ZMod p) ≠ 0 := Units.ne_zero g
  have hchi_g : (quarticChar g hg (g : ZMod p)) ^ 2 = -1 := by
    have := quarticChar_pow_gen g hg h4 1
    simp only [pow_one] at this
    rw [this, giI_sq]
  have hshift : ∑ x : ZMod p, (quarticChar g hg ((g : ZMod p) * x)) ^ 2 =
      ∑ x : ZMod p, (quarticChar g hg x) ^ 2 := by
    refine Fintype.sum_equiv (Equiv.mulLeft₀ (g : ZMod p) hgne) _ _ (fun _ => rfl)
  have hmul : ∑ x : ZMod p, (quarticChar g hg ((g : ZMod p) * x)) ^ 2 =
      -(∑ x : ZMod p, (quarticChar g hg x) ^ 2) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [quarticChar_mul g hg h4, mul_pow, hchi_g, neg_one_mul]
  have h0 : (2 : GI) * ∑ x : ZMod p, (quarticChar g hg x) ^ 2 = 0 := by
    linear_combination hshift.symm.trans hmul
  have h2 : (2 : GI) ≠ 0 := by
    intro h
    have := congr_arg Zsqrtd.re h
    simp at this
  exact (mul_eq_zero.mp h0).resolve_left h2

lemma quad_euler (g : (ZMod p)ˣ) (hg : ∀ u, ∃ k : ℕ, g ^ k = u) (hp8 : p % 8 = 1)
    {x : ZMod p} (hx : x ≠ 0) :
    x ^ ((p - 1) / 2) = (((quarticChar g hg x) ^ 2).re : ZMod p) := by
  have h4 : 4 ∣ p - 1 := by omega
  obtain ⟨k, hk⟩ := hg (Units.mk0 x hx)
  have hxk : x = ((g ^ k : (ZMod p)ˣ) : ZMod p) := by
    simpa using (congr_arg Units.val hk).symm
  have hneg1 := gen_half_pow_eq_neg_one g hg hp8
  rw [hxk, quarticChar_pow_gen g hg h4 k, ← pow_mul, mul_comm k 2, pow_mul, giI_sq]
  have hpow : (((g ^ k : (ZMod p)ˣ) : ZMod p)) ^ ((p - 1) / 2) = (-1 : ZMod p) ^ k := by
    rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm k, pow_mul, Units.val_pow_eq_pow_val,
      hneg1]
  rw [hpow]
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm2 : m + m = 2 * m := by ring
    rw [hm2, pow_mul, pow_mul]
    simp
  · rw [pow_add, pow_add, pow_mul, pow_mul]
    simp

private lemma quad_card_sq (g : (ZMod p)ˣ) (hg : ∀ u, ∃ k : ℕ, g ^ k = u) (hp8 : p % 8 = 1)
    (u : ZMod p) :
    ((Finset.univ.filter (fun y : ZMod p => y ^ 2 = u)).card : ℤ) =
      1 + ((quarticChar g hg u) ^ 2).re := by
  have h4 : 4 ∣ p - 1 := by omega
  have h2ne := zmod_two_ne_zero (p := p) hp8
  by_cases hu : u = 0
  · subst hu
    have hfilt : Finset.univ.filter (fun y : ZMod p => y ^ 2 = 0) = {0} := by
      ext y; simp
    rw [hfilt, Finset.card_singleton, quarticChar_zero]
    simp
  obtain ⟨k, hk⟩ := hg (Units.mk0 u hu)
  have huk : u = ((g ^ k : (ZMod p)ˣ) : ZMod p) := by
    simpa using (congr_arg Units.val hk).symm
  rw [huk, quarticChar_pow_gen g hg h4 k, ← pow_mul, mul_comm k 2, pow_mul, giI_sq]
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · set y0 : ZMod p := ((g ^ m : (ZMod p)ˣ) : ZMod p)
    have hy0_ne : y0 ≠ 0 := Units.ne_zero _
    have hy0_sq : y0 ^ 2 = ((g ^ (m + m) : (ZMod p)ˣ) : ZMod p) := by
      simp [y0, sq, ← pow_add]
    have hfilt : Finset.univ.filter
        (fun y : ZMod p => y ^ 2 = ((g ^ (m + m) : (ZMod p)ˣ) : ZMod p)) = {y0, -y0} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      rw [← hy0_sq, sq_eq_sq_iff_eq_or_eq_neg]
    have hpair : y0 ≠ -y0 := by
      intro h
      have : (2 : ZMod p) * y0 = 0 := by linear_combination h
      exact (mul_eq_zero.mp this).elim h2ne hy0_ne
    rw [hfilt, Finset.card_pair hpair]
    have hm2 : m + m = 2 * m := by ring
    rw [hm2, pow_mul]
    simp
  · have hfilt : Finset.univ.filter
        (fun y : ZMod p => y ^ 2 = ((g ^ (2 * m + 1) : (ZMod p)ˣ) : ZMod p)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro y _ hy
      have hyne : y ≠ 0 := by
        intro h0
        subst h0
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hy
        exact Units.ne_zero _ hy.symm
      obtain ⟨r, hr⟩ := hg (Units.mk0 y hyne)
      have hyr : y = ((g ^ r : (ZMod p)ˣ) : ZMod p) := by
        simpa using (congr_arg Units.val hr).symm
      have heq : g ^ (2 * r) = g ^ (2 * m + 1) := by
        apply Units.ext
        rw [mul_comm 2 r, pow_mul, Units.val_pow_eq_pow_val, ← hyr, hy]
      have hmod : (2 * r) % (p - 1) = (2 * m + 1) % (p - 1) := by
        rw [← orderOf_gen g hg]; exact pow_eq_pow_mod_orderOf g heq
      have h2dvd : 2 ∣ p - 1 := by omega
      have hmod2 : (2 * r) % 2 = (2 * m + 1) % 2 := by
        have h1 := Nat.mod_mod_of_dvd (2 * r) h2dvd
        have h2 := Nat.mod_mod_of_dvd (2 * m + 1) h2dvd
        omega
      omega
    rw [hfilt, Finset.card_empty, pow_add, pow_mul]
    simp

private lemma sum_quad_linear_prod (g : (ZMod p)ˣ) (hg : ∀ u, ∃ k : ℕ, g ^ k = u)
    (hp8 : p % 8 = 1) {t : ZMod p} (ht1 : t ≠ 1) :
    ∑ v : ZMod p, (quarticChar g hg ((1 - t * v) * (1 - v))) ^ 2 = -(quarticChar g hg t) ^ 2 := by
  have h4 : 4 ∣ p - 1 := by omega
  let η : ZMod p → GI := fun x => (quarticChar g hg x) ^ 2
  have hη_mul : ∀ x y, η (x * y) = η x * η y := fun x y => by
    simp only [η, quarticChar_mul g hg h4, mul_pow]
  have hη_sq : ∀ x ≠ 0, η (x ^ 2) = 1 := fun x hx => by
    rw [sq, hη_mul]
    simp only [η]
    rcases quarticChar_sq_eq_pm_one g hg hx with h | h <;> rw [h] <;> ring
  have h1t : (1 - t : ZMod p) ≠ 0 := sub_ne_zero.mpr ht1.symm
  have hsum_eq : ∑ v : ZMod p, η ((1 - t * v) * (1 - v)) =
      ∑ v ∈ Finset.univ.erase (1 : ZMod p), η (t + (1 - t) * (1 - v)⁻¹) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : ZMod p))]
    have h1 : η ((1 - t * 1) * (1 - 1)) = 0 := by simp [η, quarticChar_zero]
    rw [h1, zero_add]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hv1 : (1 - v : ZMod p) ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hv).symm
    have hrew : (1 - t * v) * (1 - v) = (t + (1 - t) * (1 - v)⁻¹) * (1 - v) ^ 2 := by
      rw [add_mul, sq, mul_assoc (1 - t), ← mul_assoc (1 - v)⁻¹, inv_mul_cancel₀ hv1, one_mul]; ring
    rw [hrew, hη_mul, hη_sq (1 - v) hv1, mul_one]
  rw [hsum_eq]
  have hbij : ∑ v ∈ Finset.univ.erase (1 : ZMod p), η (t + (1 - t) * (1 - v)⁻¹) =
      ∑ w ∈ Finset.univ.erase t, η w := by
    refine Finset.sum_bij (fun v _ => t + (1 - t) * (1 - v)⁻¹) ?_ ?_ ?_ ?_
    · intro v hv
      have hv1 : (1 - v : ZMod p) ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hv).symm
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      intro heq
      have : (1 - t) * (1 - v)⁻¹ = 0 := by linear_combination heq
      exact (mul_eq_zero.mp this).elim h1t (inv_ne_zero hv1)
    · intro v1 hv1 v2 hv2 heq
      have hinv : (1 - v1)⁻¹ = (1 - v2)⁻¹ := by
        apply mul_left_cancel₀ h1t
        linear_combination heq
      have := inv_injective hinv
      linear_combination -this
    · intro w hw
      have hwt : w - t ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hw)
      refine ⟨1 - (1 - t) * (w - t)⁻¹, ?_, ?_⟩
      · rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ _⟩
        intro heq
        have : (1 - t) * (w - t)⁻¹ = 0 := by linear_combination -heq
        exact (mul_eq_zero.mp this).elim h1t (inv_ne_zero hwt)
      · have hsub : 1 - (1 - (1 - t) * (w - t)⁻¹) = (1 - t) * (w - t)⁻¹ := by ring
        rw [hsub, mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ h1t, one_mul, add_sub_cancel]
    · intro v _; rfl
  rw [hbij]
  have htot : ∑ x : ZMod p, η x = 0 := sum_quarticChar_sq g hg h4
  have hsplit := Finset.add_sum_erase Finset.univ η (Finset.mem_univ t)
  change ∑ w ∈ Finset.univ.erase t, η w = -η t
  linear_combination hsplit + htot

private lemma jacobi_eval (g : (ZMod p)ˣ) (hg : ∀ u, ∃ k : ℕ, g ^ k = u)
    (hp8 : p % 8 = 1) (hpa : p = a ^ 2 + 1) :
    let J : GI := ∑ u : ZMod p, quarticChar g hg u * (quarticChar g hg (1 - u)) ^ 2
    J.re = -1 ∧ (J.im = (a : ℤ) ∨ J.im = -(a : ℤ)) := by
  intro J
  have hp : p.Prime := Fact.out
  have ⟨hp17, _, ha_div4⟩ := p_ge_17 hp hp8 hpa
  have h4 : 4 ∣ p - 1 := by omega
  let χ := quarticChar g hg
  let η : ZMod p → GI := fun x => (χ x) ^ 2
  have hχ_mul : ∀ x y, χ (x * y) = χ x * χ y := quarticChar_mul g hg h4
  have hη_mul : ∀ x y, η (x * y) = η x * η y := fun x y => by
    simp only [η, hχ_mul, mul_pow]
  have hχ_one : χ 1 = 1 := quarticChar_one g hg h4
  have hη_one : η 1 = 1 := by simp [η, hχ_one]
  have hstar_J : star J = ∑ v : ZMod p, star (χ v) * η (1 - v) := by
    change star (∑ v : ZMod p, χ v * η (1 - v)) = _
    rw [star_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [star_mul, mul_comm, show star (η (1 - v)) = η (1 - v) from star_quarticChar_sq g hg (1 - v)]
  have hnorm : J * star J = (p : GI) := by
    rw [hstar_J, Finset.sum_mul_sum]
    have hdrop : ∑ u : ZMod p, ∑ v : ZMod p, (χ u * η (1 - u)) * (star (χ v) * η (1 - v)) =
        ∑ v ∈ Finset.univ.erase (0 : ZMod p),
          ∑ u : ZMod p, (χ u * star (χ v)) * η ((1 - u) * (1 - v)) := by
      rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
      have h0 : ∑ u : ZMod p, (χ u * η (1 - u)) * (star (χ 0) * η (1 - 0)) = 0 := by
        simp [χ, quarticChar_zero]
      rw [h0, zero_add]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
      rw [hη_mul]; ring
    rw [hdrop]
    have hreindex : ∑ v ∈ Finset.univ.erase (0 : ZMod p),
          ∑ u : ZMod p, (χ u * star (χ v)) * η ((1 - u) * (1 - v)) =
        ∑ t : ZMod p, χ t * ∑ v ∈ Finset.univ.erase (0 : ZMod p), η ((1 - t * v) * (1 - v)) := by
      have hinner : ∀ v ∈ Finset.univ.erase (0 : ZMod p),
          ∑ u : ZMod p, (χ u * star (χ v)) * η ((1 - u) * (1 - v)) =
          ∑ t : ZMod p, χ t * η ((1 - t * v) * (1 - v)) := by
        intro v hv
        have hv0 : v ≠ 0 := Finset.ne_of_mem_erase hv
        refine Fintype.sum_equiv (Equiv.mulRight₀ v hv0).symm _ _ fun u => ?_
        simp only [Equiv.mulRight₀_symm_apply]
        have huv : (u * v⁻¹) * v = u := inv_mul_cancel_right₀ hv0 u
        have hchi_eq : χ u * star (χ v) = χ (u * v⁻¹) := by
          have : χ u = χ (u * v⁻¹) * χ v := by rw [← hχ_mul, huv]
          rw [this, mul_assoc, show χ v * star (χ v) = 1 from quarticChar_star_mul_self g hg hv0,
            mul_one]
        rw [hchi_eq, huv]
      rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum]
    rw [hreindex]
    have h1_ne_0 : (1 : ZMod p) ≠ 0 := one_ne_zero
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
    have ht0 : χ 0 * ∑ v ∈ Finset.univ.erase (0 : ZMod p), η ((1 - 0 * v) * (1 - v)) = 0 := by
      simp [χ, quarticChar_zero]
    rw [ht0, zero_add,
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h1_ne_0, Finset.mem_univ 1⟩)]
    have ht1 : χ 1 * ∑ v ∈ Finset.univ.erase (0 : ZMod p), η ((1 - 1 * v) * (1 - v)) =
        ((p : GI) - 2) := by
      rw [hχ_one, one_mul]
      have hmem1 : (1 : ZMod p) ∈ Finset.univ.erase (0 : ZMod p) :=
        Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ 1⟩
      rw [← Finset.add_sum_erase _ _ hmem1]
      have hv1 : η ((1 - 1 * 1) * (1 - 1)) = 0 := by simp [η, χ, quarticChar_zero]
      rw [hv1, zero_add]
      have hconst : ∀ v ∈ (Finset.univ.erase (0 : ZMod p)).erase 1,
          η ((1 - 1 * v) * (1 - v)) = 1 := by
        intro v hv
        have hv1' : (1 - v : ZMod p) ≠ 0 :=
          sub_ne_zero.mpr (Finset.ne_of_mem_erase hv).symm
        rw [one_mul, hη_mul]
        simp only [η, χ]
        rcases quarticChar_sq_eq_pm_one g hg hv1' with h | h <;> rw [h] <;> ring
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : ((Finset.univ.erase (0 : ZMod p)).erase 1).card = p - 2 := by
        rw [Finset.card_erase_of_mem hmem1, Finset.card_erase_of_mem (Finset.mem_univ 0),
          Finset.card_univ, ZMod.card p]
        omega
      rw [hcard, Nat.cast_sub (by omega : 2 ≤ p)]
      simp
    rw [ht1]
    have hrest : ∑ t ∈ (Finset.univ.erase (0 : ZMod p)).erase 1,
          χ t * ∑ v ∈ Finset.univ.erase (0 : ZMod p), η ((1 - t * v) * (1 - v)) = 2 := by
      have hterm : ∀ t ∈ (Finset.univ.erase (0 : ZMod p)).erase 1,
          χ t * ∑ v ∈ Finset.univ.erase (0 : ZMod p), η ((1 - t * v) * (1 - v)) =
          -(star (χ t)) - χ t := by
        intro t ht
        have ht1' : t ≠ 1 := Finset.ne_of_mem_erase ht
        have hfull : ∑ v : ZMod p, η ((1 - t * v) * (1 - v)) = -η t :=
          sum_quad_linear_prod g hg hp8 ht1'
        have hsplit := Finset.add_sum_erase Finset.univ
          (fun v => η ((1 - t * v) * (1 - v))) (Finset.mem_univ (0 : ZMod p))
        have hv0 : η ((1 - t * 0) * (1 - 0)) = 1 := by simp [hη_one]
        have hinner : ∑ v ∈ Finset.univ.erase (0 : ZMod p), η ((1 - t * v) * (1 - v)) =
            -η t - 1 := by
          linear_combination hsplit + hfull - hv0
        rw [hinner]
        have hmul_star : χ t * η t = star (χ t) := quarticChar_mul_sq_eq_star g hg t
        linear_combination -hmul_star
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      have hmem1 : (1 : ZMod p) ∈ Finset.univ.erase (0 : ZMod p) :=
        Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ 1⟩
      have hs1 : ∑ t ∈ (Finset.univ.erase (0 : ZMod p)).erase 1, χ t = -1 := by
        have h0 : ∑ x : ZMod p, χ x = 0 := sum_quarticChar g hg h4
        have ha := Finset.add_sum_erase Finset.univ χ (Finset.mem_univ (0 : ZMod p))
        have hb := Finset.add_sum_erase (Finset.univ.erase (0 : ZMod p)) χ hmem1
        have hc0 : χ 0 = 0 := quarticChar_zero g hg
        linear_combination hb + ha + h0 - hc0 - hχ_one
      have hs2 : ∑ t ∈ (Finset.univ.erase (0 : ZMod p)).erase 1, star (χ t) = -1 := by
        rw [← star_sum, hs1]; simp
      rw [hs1, hs2]; ring
    rw [hrest]; ring
  have hdvd : (2 - 2 * giI) ∣ (J + (p : GI)) := by
    let S := (Finset.univ.erase (0 : ZMod p)).erase 1
    have hmem1 : (1 : ZMod p) ∈ Finset.univ.erase (0 : ZMod p) :=
      Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ 1⟩
    have hsum_dvd : (2 - 2 * giI) ∣ ∑ u ∈ S, (χ u - 1) * (η (1 - u) - 1) := by
      refine Finset.dvd_sum fun u hu => ?_
      have hu1 : u ≠ 1 := Finset.ne_of_mem_erase hu
      have hu0 : u ≠ 0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hu)
      have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr hu1.symm
      have hd1 : (1 - giI) ∣ (χ u - 1) := by
        dsimp only [χ]
        rcases quarticChar_values g hg hu0 with h | h | h | h <;> rw [h]
        · exact ⟨0, by ring⟩
        · exact ⟨-1, by ring⟩
        · exact ⟨-(1 + giI), by have := giI_sq; linear_combination -this⟩
        · exact ⟨-giI, by have := giI_sq; linear_combination -this⟩
      have hd2 : (2 : GI) ∣ (η (1 - u) - 1) := by
        rcases quarticChar_sq_eq_pm_one g hg h1u with h | h
        · rw [show η (1 - u) = 1 from h]; exact ⟨0, by ring⟩
        · rw [show η (1 - u) = -1 from h]; exact ⟨-1, by ring⟩
      rcases hd1 with ⟨q1, hq1⟩
      rcases hd2 with ⟨q2, hq2⟩
      refine ⟨q1 * q2, ?_⟩
      rw [hq1, hq2]; ring
    have hexpand : ∑ u ∈ S, (χ u - 1) * (η (1 - u) - 1) = J + (p : GI) := by
      have hrew : ∀ u ∈ S, (χ u - 1) * (η (1 - u) - 1) =
          χ u * η (1 - u) - χ u - η (1 - u) + 1 := fun _ _ => by ring
      rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib]
      have hJeq : ∑ u ∈ S, χ u * η (1 - u) = J := by
        have ha := Finset.add_sum_erase Finset.univ (fun u => χ u * η (1 - u))
          (Finset.mem_univ (0 : ZMod p))
        have hb := Finset.add_sum_erase (Finset.univ.erase (0 : ZMod p))
          (fun u => χ u * η (1 - u)) hmem1
        have h0 : χ 0 * η (1 - 0) = 0 := by simp [χ, quarticChar_zero]
        have h1 : χ 1 * η (1 - 1) = 0 := by simp [η, χ, quarticChar_zero]
        dsimp only [J]
        linear_combination hb + ha - h0 - h1
      have hsχ : ∑ u ∈ S, χ u = -1 := by
        have h0 : ∑ x : ZMod p, χ x = 0 := sum_quarticChar g hg h4
        have ha := Finset.add_sum_erase Finset.univ χ (Finset.mem_univ (0 : ZMod p))
        have hb := Finset.add_sum_erase (Finset.univ.erase (0 : ZMod p)) χ hmem1
        have hc0 : χ 0 = 0 := quarticChar_zero g hg
        dsimp only [S]
        linear_combination hb + ha + h0 - hc0 - hχ_one
      have hsη : ∑ u ∈ S, η (1 - u) = -1 := by
        have htot : ∑ u : ZMod p, η (1 - u) = 0 := by
          have := Fintype.sum_equiv (Equiv.subLeft (1 : ZMod p))
            (fun u => η (1 - u)) η (fun _ => rfl)
          exact this.trans (sum_quarticChar_sq g hg h4)
        have ha := Finset.add_sum_erase Finset.univ (fun u => η (1 - u))
          (Finset.mem_univ (0 : ZMod p))
        have hb := Finset.add_sum_erase (Finset.univ.erase (0 : ZMod p))
          (fun u => η (1 - u)) hmem1
        have h0 : η (1 - 0) = 1 := by simp [hη_one]
        have h1 : η (1 - 1) = 0 := by simp [η, χ, quarticChar_zero]
        dsimp only [S]
        linear_combination hb + ha + htot - h0 - h1
      have hcard : ∑ _u ∈ S, (1 : GI) = (p : GI) - 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        have hc : S.card = p - 2 := by
          rw [Finset.card_erase_of_mem hmem1, Finset.card_erase_of_mem (Finset.mem_univ 0),
            Finset.card_univ, ZMod.card p]
          omega
        rw [hc, Nat.cast_sub (by omega : 2 ≤ p)]
        simp
      rw [hJeq, hsχ, hsη, hcard]; ring
    rwa [← hexpand]
  have hnorm_int : J.re ^ 2 + J.im ^ 2 = (p : ℤ) := by
    have hre := congr_arg Zsqrtd.re hnorm
    simp at hre
    nlinarith
  have hdvd8 : (8 : ℤ) ∣ (J.re + (p : ℤ)) ^ 2 + J.im ^ 2 := by
    rcases hdvd with ⟨q, hq⟩
    have hnm := gi_norm_mul (2 - 2 * giI) q
    rw [← hq] at hnm
    have hnorm1 : (2 - 2 * giI).re ^ 2 + (2 - 2 * giI).im ^ 2 = 8 := by
      simp [giI]
    have hnorm2 : (J + (p : GI)).re ^ 2 + (J + (p : GI)).im ^ 2 =
        (J.re + (p : ℤ)) ^ 2 + J.im ^ 2 := by
      simp
    rw [hnorm1, hnorm2] at hnm
    exact ⟨q.re ^ 2 + q.im ^ 2, hnm⟩
  have huniq := sum_two_squares_unique hp hpa hnorm_int
  have ha4z : (4 : ℤ) ∣ (a : ℤ) := Int.ofNat_dvd.mpr ha_div4
  rcases ha4z with ⟨b, hb⟩
  have hp8z : ∃ k : ℤ, (p : ℤ) = 8 * k + 1 := ⟨(p / 8 : ℕ), by omega⟩
  rcases hp8z with ⟨k, hk⟩
  rcases huniq with ⟨hre1, hima⟩ | ⟨hrea, him1⟩
  · have hre_cases : J.re = 1 ∨ J.re = -1 := sq_eq_one_iff.mp hre1
    have him_cases : J.im = (a : ℤ) ∨ J.im = -(a : ℤ) := sq_eq_sq_iff_eq_or_eq_neg.mp hima
    rcases hre_cases with hre_pos | hre_neg
    · exfalso
      rw [hre_pos] at hdvd8
      have hmod : ((1 + (p : ℤ)) ^ 2 + J.im ^ 2) % 8 = 0 := Int.emod_eq_zero_of_dvd hdvd8
      have hrew : (1 + (p : ℤ)) ^ 2 + J.im ^ 2 =
          8 * (8 * k ^ 2 + 4 * k + 2 * b ^ 2) + 4 := by
        rw [hima, hb, hk]; ring
      rw [hrew] at hmod
      omega
    · exact ⟨hre_neg, him_cases⟩
  · exfalso
    have hmod : ((J.re + (p : ℤ)) ^ 2 + J.im ^ 2) % 8 = 0 := Int.emod_eq_zero_of_dvd hdvd8
    have hre_cases : J.re = (a : ℤ) ∨ J.re = -(a : ℤ) := sq_eq_sq_iff_eq_or_eq_neg.mp hrea
    rcases hre_cases with h | h
    · have hrew : (J.re + (p : ℤ)) ^ 2 + J.im ^ 2 =
          8 * (2 * b ^ 2 + 8 * b * k + b + 8 * k ^ 2 + 2 * k) + 2 := by
        rw [h, hb, hk, him1]; ring
      rw [hrew] at hmod; omega
    · have hrew : (J.re + (p : ℤ)) ^ 2 + J.im ^ 2 =
          8 * (2 * b ^ 2 - 8 * b * k - b + 8 * k ^ 2 + 2 * k) + 2 := by
        rw [h, hb, hk, him1]; ring
      rw [hrew] at hmod; omega

/-- The character sum `∑ x, η(x^3 - x) = -2`. -/
lemma char_sum_curve (g : (ZMod p)ˣ) (hg : ∀ u, ∃ k : ℕ, g ^ k = u)
    (hp8 : p % 8 = 1) (hpa : p = a ^ 2 + 1) :
    ∑ x : ZMod p, ((quarticChar g hg (x ^ 3 - x)) ^ 2).re = -2 := by
  have h4 : 4 ∣ p - 1 := by omega
  let χ := quarticChar g hg
  let η : ZMod p → GI := fun x => (χ x) ^ 2
  have hχ_mul : ∀ x y, χ (x * y) = χ x * χ y := quarticChar_mul g hg h4
  have hη_mul : ∀ x y, η (x * y) = η x * η y := fun x y => by simp only [η, hχ_mul, mul_pow]
  have hχ_neg1 : χ (-1 : ZMod p) = 1 := quarticChar_neg_one g hg hp8
  have hη_neg1 : η (-1 : ZMod p) = 1 := by simp [η, hχ_neg1]
  have h2ne := zmod_two_ne_zero (p := p) hp8
  have hfiber : ∀ u : ZMod p,
      ∑ x ∈ Finset.univ.filter (fun x : ZMod p => x ^ 2 = u), η x = (1 + η u) * χ u := by
    intro u
    by_cases hu : u = 0
    · subst hu
      have hfilt : Finset.univ.filter (fun x : ZMod p => x ^ 2 = 0) = {0} := by
        ext x; simp
      rw [hfilt, Finset.sum_singleton]
      simp [η, χ, quarticChar_zero]
    obtain ⟨k, hk⟩ := hg (Units.mk0 u hu)
    have huk : u = ((g ^ k : (ZMod p)ˣ) : ZMod p) := by
      simpa using (congr_arg Units.val hk).symm
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · set x0 : ZMod p := ((g ^ m : (ZMod p)ˣ) : ZMod p)
      have hx0_ne : x0 ≠ 0 := Units.ne_zero _
      have hx0_sq : x0 ^ 2 = u := by
        rw [huk]; simp [x0, sq, ← pow_add]
      have hfilt : Finset.univ.filter (fun x : ZMod p => x ^ 2 = u) = {x0, -x0} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        rw [← hx0_sq, sq_eq_sq_iff_eq_or_eq_neg]
      have hpair : x0 ≠ -x0 := by
        intro h
        have : (2 : ZMod p) * x0 = 0 := by linear_combination h
        exact (mul_eq_zero.mp this).elim h2ne hx0_ne
      rw [hfilt, Finset.sum_pair hpair]
      have hη_neg : η (-x0) = η x0 := by
        rw [show -x0 = (-1 : ZMod p) * x0 by ring, hη_mul, hη_neg1, one_mul]
      have hη_u : η u = 1 := by
        rw [huk]
        simp only [η, χ, quarticChar_pow_gen g hg h4, ← pow_mul]
        have : (m + m) * 2 = 4 * m := by ring
        rw [this, pow_mul, giI_pow_four, one_pow]
      have hχ_u : χ u = η x0 := by
        rw [← hx0_sq, sq, hχ_mul, ← sq]
      rw [hη_neg, hη_u, hχ_u]; ring
    · have hfilt : Finset.univ.filter (fun x : ZMod p => x ^ 2 = u) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x _ hx
        have hxne : x ≠ 0 := by
          intro h0; subst h0; simp at hx; exact hu hx.symm
        obtain ⟨r, hr⟩ := hg (Units.mk0 x hxne)
        have hxr : x = ((g ^ r : (ZMod p)ˣ) : ZMod p) := by
          simpa using (congr_arg Units.val hr).symm
        have heq : g ^ (2 * r) = g ^ (2 * m + 1) := by
          apply Units.ext
          rw [mul_comm 2 r, pow_mul, Units.val_pow_eq_pow_val, ← hxr, hx, huk]
        have hmod : (2 * r) % (p - 1) = (2 * m + 1) % (p - 1) := by
          rw [← orderOf_gen g hg]; exact pow_eq_pow_mod_orderOf g heq
        have h2dvd : 2 ∣ p - 1 := by omega
        have hmod2 : (2 * r) % 2 = (2 * m + 1) % 2 := by
          have h1 := Nat.mod_mod_of_dvd (2 * r) h2dvd
          have h2 := Nat.mod_mod_of_dvd (2 * m + 1) h2dvd
          omega
        omega
      have hη_u : η u = -1 := by
        rw [huk]
        simp only [η, χ, quarticChar_pow_gen g hg h4, ← pow_mul]
        rw [show (2 * m + 1) * 2 = 4 * m + 2 by ring, pow_add, pow_mul, giI_pow_four,
          one_pow, one_mul, giI_sq]
      rw [hfilt, Finset.sum_empty, hη_u]; ring
  let J : GI := ∑ u : ZMod p, χ u * η (1 - u)
  have hsum_gi : ∑ x : ZMod p, η (x ^ 3 - x) = J + star J := by
    have hpart : ∑ x : ZMod p, η (x ^ 3 - x) =
        ∑ u : ZMod p, ∑ x ∈ Finset.univ.filter (fun x : ZMod p => x ^ 2 = u), η (x ^ 3 - x) := by
      symm
      exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    rw [hpart]
    have hstep : ∀ u : ZMod p,
        ∑ x ∈ Finset.univ.filter (fun x : ZMod p => x ^ 2 = u), η (x ^ 3 - x) =
        (1 + η u) * χ u * η (1 - u) := by
      intro u
      have hcongr : ∀ x ∈ Finset.univ.filter (fun x : ZMod p => x ^ 2 = u),
          η (x ^ 3 - x) = η x * η (1 - u) := by
        intro x hx
        have hxu : x ^ 2 = u := (Finset.mem_filter.mp hx).2
        have hrew : x ^ 3 - x = x * ((-1 : ZMod p) * (1 - u)) := by rw [← hxu]; ring
        rw [hrew, hη_mul, hη_mul, hη_neg1, one_mul]
      rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul, hfiber u]
    rw [Finset.sum_congr rfl fun u _ => hstep u]
    have hsplit : ∑ u : ZMod p, (1 + η u) * χ u * η (1 - u) =
        (∑ u : ZMod p, χ u * η (1 - u)) + ∑ u : ZMod p, star (χ u) * η (1 - u) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hms : χ u * η u = star (χ u) := quarticChar_mul_sq_eq_star g hg u
      linear_combination hms * η (1 - u)
    rw [hsplit]
    congr 1
    change _ = star (∑ u : ZMod p, χ u * η (1 - u))
    rw [star_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [star_mul, mul_comm, show star (η (1 - u)) = η (1 - u) from star_quarticChar_sq g hg (1 - u)]
  have hre := congr_arg Zsqrtd.re hsum_gi
  rw [gi_re_sum, gi_re_add, gi_star_re] at hre
  have hJ := (jacobi_eval g hg hp8 hpa).1
  dsimp only [J, η, χ] at hre
  linarith

/-- The twisted character sum `∑ c, η(c * (c^2 * g - 1)) = ± 2a`. -/
lemma char_sum_twist (g : (ZMod p)ˣ) (hg : ∀ u, ∃ k : ℕ, g ^ k = u)
    (hp8 : p % 8 = 1) (hpa : p = a ^ 2 + 1) :
    let S := ∑ c : ZMod p, ((quarticChar g hg (c * (c ^ 2 * (g : ZMod p) - 1))) ^ 2).re
    S = 2 * (a : ℤ) ∨ S = -(2 * (a : ℤ)) := by
  intro S
  have h4 : 4 ∣ p - 1 := by omega
  let χ := quarticChar g hg
  let η : ZMod p → GI := fun x => (χ x) ^ 2
  have hχ_mul : ∀ x y, χ (x * y) = χ x * χ y := quarticChar_mul g hg h4
  have hη_mul : ∀ x y, η (x * y) = η x * η y := fun x y => by simp only [η, hχ_mul, mul_pow]
  have hχ_neg1 : χ (-1 : ZMod p) = 1 := quarticChar_neg_one g hg hp8
  have hη_neg1 : η (-1 : ZMod p) = 1 := by simp [η, hχ_neg1]
  have hχ_g : χ (g : ZMod p) = giI := by
    have := quarticChar_pow_gen g hg h4 1
    simpa [χ] using this
  have h2ne := zmod_two_ne_zero (p := p) hp8
  have hfiber : ∀ v : ZMod p,
      ∑ c ∈ Finset.univ.filter (fun c : ZMod p => c ^ 2 * (g : ZMod p) = v), η c =
        (1 - η v) * (-giI * χ v) := by
    intro v
    by_cases hv : v = 0
    · subst hv
      have hfilt : Finset.univ.filter (fun c : ZMod p => c ^ 2 * (g : ZMod p) = 0) = {0} := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          mul_eq_zero, sq_eq_zero_iff, Units.ne_zero, or_false]
      rw [hfilt, Finset.sum_singleton]
      simp [η, χ, quarticChar_zero]
    obtain ⟨k, hk⟩ := hg (Units.mk0 v hv)
    have hvk : v = ((g ^ k : (ZMod p)ˣ) : ZMod p) := by
      simpa using (congr_arg Units.val hk).symm
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hfilt : Finset.univ.filter (fun c : ZMod p => c ^ 2 * (g : ZMod p) = v) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro c _ hc
        have hcne : c ≠ 0 := by
          intro h0; subst h0; simp at hc; exact hv hc.symm
        obtain ⟨r, hr⟩ := hg (Units.mk0 c hcne)
        have hcr : c = ((g ^ r : (ZMod p)ˣ) : ZMod p) := by
          simpa using (congr_arg Units.val hr).symm
        have heq : g ^ (2 * r + 1) = g ^ (m + m) := by
          apply Units.ext
          rw [pow_add, pow_one, Units.val_mul, mul_comm 2 r, pow_mul,
            Units.val_pow_eq_pow_val, ← hcr, hc, hvk]
        have hmod : (2 * r + 1) % (p - 1) = (m + m) % (p - 1) := by
          rw [← orderOf_gen g hg]; exact pow_eq_pow_mod_orderOf g heq
        have h2dvd : 2 ∣ p - 1 := by omega
        have hmod2 : (2 * r + 1) % 2 = (m + m) % 2 := by
          have h1 := Nat.mod_mod_of_dvd (2 * r + 1) h2dvd
          have h2 := Nat.mod_mod_of_dvd (m + m) h2dvd
          omega
        omega
      have hη_v : η v = 1 := by
        rw [hvk]
        simp only [η, χ, quarticChar_pow_gen g hg h4, ← pow_mul]
        rw [show (m + m) * 2 = 4 * m by ring, pow_mul, giI_pow_four, one_pow]
      rw [hfilt, Finset.sum_empty, hη_v]; ring
    · set c0 : ZMod p := ((g ^ m : (ZMod p)ˣ) : ZMod p)
      have hc0_ne : c0 ≠ 0 := Units.ne_zero _
      have hc0_sq : c0 ^ 2 * (g : ZMod p) = v := by
        rw [hvk]
        simp only [c0, sq, ← Units.val_mul, ← pow_add, ← pow_succ]
        congr 2; ring
      have hfilt : Finset.univ.filter (fun c : ZMod p => c ^ 2 * (g : ZMod p) = v) = {c0, -c0} := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hc
          have : c ^ 2 = c0 ^ 2 := mul_right_cancel₀ (Units.ne_zero g) (hc.trans hc0_sq.symm)
          exact sq_eq_sq_iff_eq_or_eq_neg.mp this
        · rintro (rfl | rfl)
          · exact hc0_sq
          · rw [neg_sq]; exact hc0_sq
      have hpair : c0 ≠ -c0 := by
        intro h
        have : (2 : ZMod p) * c0 = 0 := by linear_combination h
        exact (mul_eq_zero.mp this).elim h2ne hc0_ne
      rw [hfilt, Finset.sum_pair hpair]
      have hη_neg : η (-c0) = η c0 := by
        rw [show -c0 = (-1 : ZMod p) * c0 by ring, hη_mul, hη_neg1, one_mul]
      have hη_v : η v = -1 := by
        rw [hvk]
        simp only [η, χ, quarticChar_pow_gen g hg h4, ← pow_mul]
        rw [show (2 * m + 1) * 2 = 4 * m + 2 by ring, pow_add, pow_mul, giI_pow_four,
          one_pow, one_mul, giI_sq]
      have hχ_v : -giI * χ v = η c0 := by
        rw [← hc0_sq, hχ_mul, sq, hχ_mul, hχ_g]
        have hηc : χ c0 * χ c0 = η c0 := by simp [η, sq]
        rw [hηc]
        linear_combination -η c0 * giI_sq
      rw [hη_neg, hη_v, hχ_v]; ring
  let J : GI := ∑ u : ZMod p, χ u * η (1 - u)
  have hsum_gi : ∑ c : ZMod p, η (c * (c ^ 2 * (g : ZMod p) - 1)) = -giI * (J - star J) := by
    have hpart : ∑ c : ZMod p, η (c * (c ^ 2 * (g : ZMod p) - 1)) =
        ∑ v : ZMod p, ∑ c ∈ Finset.univ.filter (fun c : ZMod p => c ^ 2 * (g : ZMod p) = v),
          η (c * (c ^ 2 * (g : ZMod p) - 1)) := by
      symm
      exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    rw [hpart]
    have hstep : ∀ v : ZMod p,
        ∑ c ∈ Finset.univ.filter (fun c : ZMod p => c ^ 2 * (g : ZMod p) = v),
          η (c * (c ^ 2 * (g : ZMod p) - 1)) =
        -giI * ((1 - η v) * χ v * η (1 - v)) := by
      intro v
      have hcongr : ∀ c ∈ Finset.univ.filter (fun c : ZMod p => c ^ 2 * (g : ZMod p) = v),
          η (c * (c ^ 2 * (g : ZMod p) - 1)) = η c * η (1 - v) := by
        intro c hc
        have hcv : c ^ 2 * (g : ZMod p) = v := (Finset.mem_filter.mp hc).2
        have hrew : c * (c ^ 2 * (g : ZMod p) - 1) = c * ((-1 : ZMod p) * (1 - v)) := by
          rw [hcv]; ring
        rw [hrew, hη_mul, hη_mul, hη_neg1, one_mul]
      rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul, hfiber v]; ring
    rw [Finset.sum_congr rfl fun v _ => hstep v, ← Finset.mul_sum]
    congr 1
    have hsplit : ∑ v : ZMod p, (1 - η v) * χ v * η (1 - v) =
        (∑ v : ZMod p, χ v * η (1 - v)) - ∑ v : ZMod p, star (χ v) * η (1 - v) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hms : χ v * η v = star (χ v) := quarticChar_mul_sq_eq_star g hg v
      linear_combination -hms * η (1 - v)
    rw [hsplit]
    congr 1
    change _ = star (∑ u : ZMod p, χ u * η (1 - u))
    rw [star_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [star_mul, mul_comm, show star (η (1 - u)) = η (1 - u) from star_quarticChar_sq g hg (1 - u)]
  have hre := congr_arg Zsqrtd.re hsum_gi
  rw [gi_re_sum, gi_re_neg_i_mul_sub_star] at hre
  have hJim := (jacobi_eval g hg hp8 hpa).2
  dsimp only [J, η, χ] at hre
  dsimp only [S]
  rcases hJim with h | h
  · left; linarith
  · right; linarith

/-- Every affine point `(x, y)` of `E p` is nonsingular when `p % 8 = 1`. -/
lemma nonsingular_of_eq {x y : ZMod p} (hp8 : p % 8 = 1)
    (heq : y ^ 2 = x ^ 3 - x) :
    (OMA.S_mo_275852.E p).toAffine.Nonsingular x y := by
  have heqW : (OMA.S_mo_275852.E p).toAffine.Equation x y := by
    rw [WeierstrassCurve.Affine.equation_iff]
    dsimp [OMA.S_mo_275852.E, WeierstrassCurve.toAffine]
    linear_combination heq
  rw [WeierstrassCurve.Affine.nonsingular_iff]
  refine ⟨heqW, ?_⟩
  dsimp [OMA.S_mo_275852.E, WeierstrassCurve.toAffine]
  by_contra h
  push Not at h
  rcases h with ⟨hdx, hdy⟩
  have h2ne := zmod_two_ne_zero (p := p) hp8
  have hy0 : y = 0 :=
    (mul_eq_zero.mp (by linear_combination hdy : (2 : ZMod p) * y = 0)).resolve_left h2ne
  subst hy0
  have hx3 : x ^ 3 = x := by linear_combination -heq
  have h3x2 : 3 * x ^ 2 = 1 := by linear_combination -hdx
  have h2x : (2 : ZMod p) * x = 0 := by linear_combination x * h3x2 - 3 * hx3
  have hx0 : x = 0 := (mul_eq_zero.mp h2x).resolve_left h2ne
  subst hx0
  simp at h3x2

/-- Point count: `#E(𝔽_p) = a^2`. -/
lemma card_E_eq (hp8 : p % 8 = 1) (hpa : p = a ^ 2 + 1) :
    Nat.card (OMA.S_mo_275852.E p).toAffine.Point = a ^ 2 := by
  obtain ⟨g, hg⟩ := exists_nat_gen (p := p)
  have hsum := char_sum_curve g hg hp8 hpa
  let S := { xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 - xy.1 }
  let e : (OMA.S_mo_275852.E p).toAffine.Point ≃ Option S :=
    { toFun := fun P => match P with
        | .zero => none
        | .some x y h => some ⟨(x, y), by
            have heq := (WeierstrassCurve.Affine.nonsingular_iff ..).mp h |>.1
            rw [WeierstrassCurve.Affine.equation_iff] at heq
            dsimp [OMA.S_mo_275852.E, WeierstrassCurve.toAffine] at heq
            linear_combination heq⟩
      invFun := fun o => match o with
        | none => .zero
        | some ⟨⟨x, y⟩, hxy⟩ => .some x y (nonsingular_of_eq hp8 hxy)
      left_inv := fun P => by cases P <;> rfl
      right_inv := fun o => by cases o <;> rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option]
  have hcardS : (Fintype.card S : ℤ) =
      ∑ x : ZMod p, ((Finset.univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 - x)).card : ℤ) := by
    have h1 : Fintype.card S =
        ∑ x : ZMod p, (Finset.univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 - x)).card := by
      have hfib : (Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1)).card =
          ∑ x : ZMod p, (Finset.univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 - x)).card := by
        rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
          (g := Prod.fst) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.card_eq_sum_ones]
        refine Finset.sum_bij (fun xy _ => xy.2) ?_ ?_ ?_ ?_
        · intro xy hxy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy ⊢
          rcases hxy with ⟨h1, rfl⟩; exact h1
        · intro xy1 h1 xy2 h2 heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact Prod.ext (h1.2.trans h2.2.symm) heq
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
          exact ⟨(x, y), by simp [hy], rfl⟩
        · intro _ _; rfl
      rw [← hfib, Fintype.card_subtype]
    exact_mod_cast h1
  have hcardS2 : (Fintype.card S : ℤ) = (p : ℤ) - 2 := by
    rw [hcardS]
    have hcongr : ∀ x : ZMod p,
        ((Finset.univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 - x)).card : ℤ) =
        1 + ((quarticChar g hg (x ^ 3 - x)) ^ 2).re := fun x => quad_card_sq g hg hp8 (x ^ 3 - x)
    rw [Finset.sum_congr rfl fun x _ => hcongr x, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, ZMod.card p, nsmul_eq_mul, mul_one, hsum]
    ring
  have hpz : (p : ℤ) = (a : ℤ) ^ 2 + 1 := by exact_mod_cast hpa
  have : ((Fintype.card S + 1 : ℕ) : ℤ) = ((a ^ 2 : ℕ) : ℤ) := by
    push_cast; linarith
  exact_mod_cast this

end CharSums

/-! ### Part 2: Twisted curve `E_f` over `RatFunc (ZMod p)`, height, parallelogram law, and `E_0` -/

section HeightAndCurve

open Polynomial
open Classical

variable {p : ℕ} [Fact p.Prime]

/-- The polynomial `t^3 - t` over `ZMod p`. -/
noncomputable def fPoly (p : ℕ) : Polynomial (ZMod p) :=
  Polynomial.X ^ 3 - Polynomial.X

/-- `t^3 - t` viewed in `RatFunc (ZMod p)`. -/
noncomputable def fRat (p : ℕ) [Fact p.Prime] : RatFunc (ZMod p) :=
  algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) (fPoly p)

lemma fPoly_ne_zero : fPoly p ≠ 0 := by
  intro h
  have hc := congr_arg (fun q : Polynomial (ZMod p) => q.coeff 3) h
  simp [fPoly, Polynomial.coeff_X] at hc

lemma fRat_ne_zero : fRat p ≠ 0 := by
  unfold fRat
  intro h
  exact fPoly_ne_zero (IsFractionRing.injective (Polynomial (ZMod p)) (RatFunc (ZMod p))
    (by simpa using h))

/-- Curve equation `Y^2 = X^3 - c^2 X` over any field `K` of characteristic `≠ 2`. -/
def EParam {K : Type*} [Field K] (c : K) : WeierstrassCurve K :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -c ^ 2, a₆ := 0 }

/-- The curve `Y^2 = X^3 - f^2 X` over `RatFunc (ZMod p)`. -/
noncomputable abbrev Ef (p : ℕ) [Fact p.Prime] : WeierstrassCurve (RatFunc (ZMod p)) :=
  EParam (fRat p)

lemma e_eq_eparam : OMA.S_mo_275852.E p = EParam (1 : ZMod p) := by
  simp [OMA.S_mo_275852.E, EParam]

lemma eparam_nonsingular {K : Type*} [Field K] {c x y : K}
    (h2 : (2 : K) ≠ 0) (hc : c ≠ 0) (heq : y ^ 2 = x ^ 3 - c ^ 2 * x) :
    (EParam c).toAffine.Nonsingular x y := by
  have heqW : (EParam c).toAffine.Equation x y := by
    rw [WeierstrassCurve.Affine.equation_iff]
    dsimp [EParam, WeierstrassCurve.toAffine]
    linear_combination heq
  rw [WeierstrassCurve.Affine.nonsingular_iff]
  refine ⟨heqW, ?_⟩
  dsimp [EParam, WeierstrassCurve.toAffine]
  by_contra h
  push Not at h
  rcases h with ⟨hdx, hdy⟩
  have hy0 : y = 0 :=
    (mul_eq_zero.mp (by linear_combination hdy : (2 : K) * y = 0)).resolve_left h2
  subst hy0
  have hx3 : x ^ 3 = c ^ 2 * x := by linear_combination -heq
  have h3x2 : 3 * x ^ 2 = c ^ 2 := by linear_combination -hdx
  have h2cx : (2 : K) * c ^ 2 * x = 0 := by linear_combination -3 * hx3 + x * h3x2
  have h2c : (2 : K) * c ^ 2 ≠ 0 := mul_ne_zero h2 (pow_ne_zero 2 hc)
  have hx0 : x = 0 := (mul_eq_zero.mp h2cx).resolve_left h2c
  subst hx0
  have : c ^ 2 = 0 := by linear_combination -h3x2
  exact hc (sq_eq_zero_iff.mp this)

lemma eparam_eq_of_ns {K : Type*} [Field K] {c x y : K}
    (h : (EParam c).toAffine.Nonsingular x y) :
    y ^ 2 = x ^ 3 - c ^ 2 * x := by
  have heq := (WeierstrassCurve.Affine.nonsingular_iff ..).mp h |>.1
  rw [WeierstrassCurve.Affine.equation_iff] at heq
  dsimp [EParam, WeierstrassCurve.toAffine] at heq
  linear_combination heq

lemma eparam_negY {K : Type*} [Field K] (c x y : K) :
    (EParam c).toAffine.negY x y = -y := by
  simp [WeierstrassCurve.Affine.negY, EParam, WeierstrassCurve.toAffine]

lemma eparam_neg_some {K : Type*} [Field K] {c x y : K}
    (h2 : (2 : K) ≠ 0) (hc : c ≠ 0)
    (h : (EParam c).toAffine.Nonsingular x y) :
    -(WeierstrassCurve.Affine.Point.some x y h) =
      WeierstrassCurve.Affine.Point.some x (-y)
        (eparam_nonsingular h2 hc (by have := eparam_eq_of_ns h; linear_combination this)) := by
  change WeierstrassCurve.Affine.Point.some x ((EParam c).toAffine.negY x y) _ = _
  congr 1
  exact eparam_negY c x y

lemma eparam_addX {K : Type*} [Field K] (c x1 x2 L : K) :
    (EParam c).toAffine.addX x1 x2 L = L ^ 2 - x1 - x2 := by
  simp [WeierstrassCurve.Affine.addX, EParam, WeierstrassCurve.toAffine]

lemma eparam_addY {K : Type*} [Field K] (c x1 x2 y1 L : K) :
    (EParam c).toAffine.addY x1 x2 y1 L = -(L * (L ^ 2 - x1 - x2 - x1) + y1) := by
  dsimp [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
    WeierstrassCurve.Affine.addX, EParam, WeierstrassCurve.toAffine]
  ring

lemma eparam_slope_of_X_ne {K : Type*} [Field K] [DecidableEq K] (c : K) {x1 x2 : K} (y1 y2 : K)
    (hx : x1 ≠ x2) :
    (EParam c).toAffine.slope x1 x2 y1 y2 = (y1 - y2) / (x1 - x2) := by
  unfold WeierstrassCurve.Affine.slope
  simp [hx]

lemma eparam_slope_of_Y_ne {K : Type*} [Field K] [DecidableEq K] (c x1 : K) {y1 : K}
    (hy : y1 ≠ -y1) :
    (EParam c).toAffine.slope x1 x1 y1 y1 = (3 * x1 ^ 2 - c ^ 2) / (y1 + y1) := by
  unfold WeierstrassCurve.Affine.slope
  have hneg : (EParam c).toAffine.negY x1 y1 = -y1 := eparam_negY c x1 y1
  rw [if_pos rfl, hneg, if_neg hy]
  dsimp [EParam, WeierstrassCurve.toAffine]
  congr 1 <;> ring

lemma eparam_add_of_X_ne {K : Type*} [Field K] [DecidableEq K] {c x1 y1 x2 y2 : K}
    (h2K : (2 : K) ≠ 0) (hc : c ≠ 0)
    (h1 : (EParam c).toAffine.Nonsingular x1 y1)
    (h2 : (EParam c).toAffine.Nonsingular x2 y2) (hx : x1 ≠ x2) :
    let L := (y1 - y2) / (x1 - x2)
    let x3 := L ^ 2 - x1 - x2
    let y3 := -(L * (x3 - x1) + y1)
    ∃ h3, WeierstrassCurve.Affine.Point.some x1 y1 h1 +
          WeierstrassCurve.Affine.Point.some x2 y2 h2 =
          WeierstrassCurve.Affine.Point.some x3 y3 h3 := by
  intro L x3 y3
  have heq1 := eparam_eq_of_ns h1
  have heq2 := eparam_eq_of_ns h2
  have hsub : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx
  have hL : L * (x1 - x2) = y1 - y2 := div_mul_cancel₀ _ hsub
  have hA : (2 * L * y1 - 2 * L ^ 2 * x1 + c ^ 2 + (x1 * x2 + x1 * x3 + x2 * x3)) * (x1 - x2) = 0 := by
    have h1' : (L * (x1 - x1) + y1) ^ 2 - (x1 ^ 3 - c ^ 2 * x1) = 0 := by
      simp only [sub_self, mul_zero, zero_add]; linear_combination heq1
    have h2' : (L * (x2 - x1) + y1) ^ 2 - (x2 ^ 3 - c ^ 2 * x2) = 0 := by
      have hLy : L * (x2 - x1) + y1 = y2 := by linear_combination -hL
      rw [hLy]; linear_combination heq2
    dsimp only [x3]
    linear_combination h1' - h2'
  have hA0 : 2 * L * y1 - 2 * L ^ 2 * x1 + c ^ 2 + (x1 * x2 + x1 * x3 + x2 * x3) = 0 :=
    (mul_eq_zero.mp hA).resolve_right hsub
  have hB0 : (y1 - L * x1) ^ 2 - x1 * x2 * x3 = 0 := by
    have h1' : (L * (x1 - x1) + y1) ^ 2 - (x1 ^ 3 - c ^ 2 * x1) = 0 := by
      simp only [sub_self, mul_zero, zero_add]; linear_combination heq1
    dsimp only [x3] at hA0 ⊢
    linear_combination h1' - x1 * hA0
  have heq3 : y3 ^ 2 = x3 ^ 3 - c ^ 2 * x3 := by
    dsimp only [y3, x3] at hA0 hB0 ⊢
    linear_combination (L ^ 2 - x1 - x2) * hA0 + hB0
  have h3 : (EParam c).toAffine.Nonsingular x3 y3 := eparam_nonsingular h2K hc heq3
  refine ⟨h3, ?_⟩
  have hcond : ¬ (x1 = x2 ∧ y1 = (EParam c).toAffine.negY x2 y2) := fun h => hx h.1
  change WeierstrassCurve.Affine.Point.add _ _ = _
  simp only [WeierstrassCurve.Affine.Point.add]
  rw [dif_neg hcond]
  congr 1
  · rw [eparam_addX, eparam_slope_of_X_ne c y1 y2 hx]
  · rw [eparam_addY, eparam_slope_of_X_ne c y1 y2 hx]

lemma eparam_add_self_of_Y_ne {K : Type*} [Field K] [DecidableEq K] {c x1 y1 : K}
    (h2K : (2 : K) ≠ 0) (hc : c ≠ 0)
    (h1 : (EParam c).toAffine.Nonsingular x1 y1) (hy : y1 ≠ -y1) :
    let L := (3 * x1 ^ 2 - c ^ 2) / (2 * y1)
    let x3 := L ^ 2 - 2 * x1
    let y3 := -(L * (x3 - x1) + y1)
    ∃ h3, WeierstrassCurve.Affine.Point.some x1 y1 h1 +
          WeierstrassCurve.Affine.Point.some x1 y1 h1 =
          WeierstrassCurve.Affine.Point.some x3 y3 h3 := by
  intro L x3 y3
  have hy' : y1 ≠ (EParam c).toAffine.negY x1 y1 := by rwa [eparam_negY]
  have hy0 : y1 ≠ 0 := fun h0 => hy (by simp [h0])
  have h2y : 2 * y1 ≠ 0 := mul_ne_zero h2K hy0
  have heq1 := eparam_eq_of_ns h1
  have hL : 2 * L * y1 = 3 * x1 ^ 2 - c ^ 2 := by
    have : L * (2 * y1) = 3 * x1 ^ 2 - c ^ 2 := div_mul_cancel₀ _ h2y
    linear_combination this
  have heq3 : y3 ^ 2 = x3 ^ 3 - c ^ 2 * x3 := by
    dsimp only [y3, x3]
    linear_combination heq1 + (L ^ 2 - 3 * x1) * hL
  have h3 : (EParam c).toAffine.Nonsingular x3 y3 := eparam_nonsingular h2K hc heq3
  refine ⟨h3, ?_⟩
  have hcond : ¬ (True ∧ y1 = (EParam c).toAffine.negY x1 y1) := fun h => hy' h.2
  change WeierstrassCurve.Affine.Point.add _ _ = _
  simp only [WeierstrassCurve.Affine.Point.add]
  rw [dif_neg hcond]
  congr 1
  · rw [eparam_addX, eparam_slope_of_Y_ne c x1 hy, show y1 + y1 = 2 * y1 by ring]; ring
  · rw [eparam_addY, eparam_slope_of_Y_ne c x1 hy, show y1 + y1 = 2 * y1 by ring]
    dsimp only [y3, x3, L]; ring

lemma eparam_add_of_Y_eq {K : Type*} [Field K] [DecidableEq K] {c x1 y1 y2 : K}
    (h1 : (EParam c).toAffine.Nonsingular x1 y1)
    (h2 : (EParam c).toAffine.Nonsingular x1 y2) (hy : y1 = -y2) :
    WeierstrassCurve.Affine.Point.some x1 y1 h1 +
      WeierstrassCurve.Affine.Point.some x1 y2 h2 = 0 := by
  have hy' : y1 = (EParam c).toAffine.negY x1 y2 := by rwa [eparam_negY]
  have hcond : True ∧ y1 = (EParam c).toAffine.negY x1 y2 := ⟨trivial, hy'⟩
  change WeierstrassCurve.Affine.Point.add _ _ = _
  simp only [WeierstrassCurve.Affine.Point.add]
  rw [dif_pos hcond]

/-- Normalized `x`-coordinate on `E : y^2 = x^3 - x` associated to a point on `EParam c`. -/
def xNorm {K : Type*} [Field K] (c : K) : (EParam c).toAffine.Point → K
  | .zero => 0
  | .some x _ _ => x / c

/-- Vieta formulas for `xNorm (P + Q)` and `xNorm (P - Q)` when `x₁ ≠ x₂`. -/
lemma eparam_vieta {K : Type*} [Field K] [DecidableEq K] {c x1 y1 x2 y2 : K}
    (h2K : (2 : K) ≠ 0) (hc : c ≠ 0)
    (h1 : (EParam c).toAffine.Nonsingular x1 y1)
    (h2 : (EParam c).toAffine.Nonsingular x2 y2) (hx : x1 ≠ x2) :
    let P := WeierstrassCurve.Affine.Point.some x1 y1 h1
    let Q := WeierstrassCurve.Affine.Point.some x2 y2 h2
    let X1 := x1 / c
    let X2 := x2 / c
    X1 ≠ X2 ∧
    xNorm c (P + Q) + xNorm c (P - Q) = 2 * (X1 + X2) * (X1 * X2 - 1) / (X1 - X2) ^ 2 ∧
    xNorm c (P + Q) * xNorm c (P - Q) = (X1 * X2 + 1) ^ 2 / (X1 - X2) ^ 2 := by
  intro P Q X1 X2
  have hXne : X1 ≠ X2 := by
    intro h
    apply hx
    have := congr_arg (· * c) h
    simpa [X1, X2, div_mul_cancel₀ _ hc] using this
  have hsub_ne : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx
  have heq1 : y1 ^ 2 = x1 ^ 3 - c ^ 2 * x1 := eparam_eq_of_ns h1
  have heq2 : y2 ^ 2 = x2 ^ 3 - c ^ 2 * x2 := eparam_eq_of_ns h2
  obtain ⟨h3, hadd⟩ := eparam_add_of_X_ne h2K hc h1 h2 hx
  have h2neg : (EParam c).toAffine.Nonsingular x2 (-y2) :=
    eparam_nonsingular h2K hc (by linear_combination heq2)
  obtain ⟨h4, hsub⟩ := eparam_add_of_X_ne h2K hc h1 h2neg hx
  have hPQ : P - Q = WeierstrassCurve.Affine.Point.some x1 y1 h1 +
      WeierstrassCurve.Affine.Point.some x2 (-y2) h2neg := by
    rw [sub_eq_add_neg, eparam_neg_some h2K hc]
  have hx3 : xNorm c (P + Q) = (((y1 - y2) / (x1 - x2)) ^ 2 - x1 - x2) / c := by
    rw [hadd]; rfl
  have hx4 : xNorm c (P - Q) = (((y1 - -y2) / (x1 - x2)) ^ 2 - x1 - x2) / c := by
    rw [hPQ, hsub]; rfl
  refine ⟨hXne, ?_, ?_⟩
  · rw [hx3, hx4]
    have hL : (((y1 - y2) / (x1 - x2)) ^ 2 - x1 - x2) / c +
        (((y1 - -y2) / (x1 - x2)) ^ 2 - x1 - x2) / c =
        (2 * (y1 ^ 2 + y2 ^ 2) - 2 * (x1 + x2) * (x1 - x2) ^ 2) / (c * (x1 - x2) ^ 2) := by
      field_simp [hc, hsub_ne]; ring
    have hR : 2 * (X1 + X2) * (X1 * X2 - 1) / (X1 - X2) ^ 2 =
        (2 * (x1 + x2) * (x1 * x2 - c ^ 2)) / (c * (x1 - x2) ^ 2) := by
      simp only [X1, X2]; field_simp [hc, hsub_ne]
    rw [hL, hR]
    congr 1
    rw [heq1, heq2]; ring
  · rw [hx3, hx4]
    have hL : (((y1 - y2) / (x1 - x2)) ^ 2 - x1 - x2) / c *
        ((((y1 - -y2) / (x1 - x2)) ^ 2 - x1 - x2) / c) =
        ((y1 ^ 2 + y2 ^ 2 - (x1 + x2) * (x1 - x2) ^ 2) ^ 2 - 4 * y1 ^ 2 * y2 ^ 2) /
        (c ^ 2 * (x1 - x2) ^ 4) := by
      field_simp [hc, hsub_ne]; ring
    have hR : (X1 * X2 + 1) ^ 2 / (X1 - X2) ^ 2 =
        ((x1 * x2 + c ^ 2) ^ 2 * (x1 - x2) ^ 2) / (c ^ 2 * (x1 - x2) ^ 4) := by
      simp only [X1, X2]; field_simp [hc, hsub_ne]
    rw [hL, hR]
    congr 1
    rw [heq1, heq2]; ring

/-- Duplication formula for `xNorm (2 • P)` when `y₁ ≠ -y₁`. -/
lemma eparam_dup {K : Type*} [Field K] [DecidableEq K] {c x1 y1 : K} (hc : c ≠ 0) (h2 : (2 : K) ≠ 0)
    (h1 : (EParam c).toAffine.Nonsingular x1 y1) (hy : y1 ≠ 0) :
    let P := WeierstrassCurve.Affine.Point.some x1 y1 h1
    let X1 := x1 / c
    xNorm c (P + P) = (X1 ^ 2 + 1) ^ 2 / (4 * X1 * (X1 ^ 2 - 1)) := by
  intro P X1
  have hy_neg : y1 ≠ -y1 := by
    intro h
    have : (2 : K) * y1 = 0 := by linear_combination h
    exact (mul_eq_zero.mp this).elim h2 hy
  obtain ⟨h3, hdup⟩ := eparam_add_self_of_Y_ne h2 hc h1 hy_neg
  have heq1 : y1 ^ 2 = x1 ^ 3 - c ^ 2 * x1 := eparam_eq_of_ns h1
  have hden_ne : x1 * (x1 ^ 2 - c ^ 2) ≠ 0 := by
    have : x1 * (x1 ^ 2 - c ^ 2) = y1 ^ 2 := by linear_combination -heq1
    rw [this]; exact pow_ne_zero 2 hy
  have hx3 : xNorm c (P + P) = (((3 * x1 ^ 2 - c ^ 2) / (2 * y1)) ^ 2 - 2 * x1) / c := by
    rw [hdup]; rfl
  rw [hx3]
  simp only [X1]
  have hden2 : x1 ^ 2 - c ^ 2 ≠ 0 := fun h0 => hden_ne (by rw [h0, mul_zero])
  have hx1_ne : x1 ≠ 0 := fun h0 => hden_ne (by rw [h0, zero_mul])
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by ring
    rw [this]; exact mul_ne_zero h2 h2
  have h2y_ne : 2 * y1 ≠ 0 := mul_ne_zero h2 hy
  have hXden : 4 * (x1 / c) * ((x1 / c) ^ 2 - 1) ≠ 0 := by
    have hrew : 4 * (x1 / c) * ((x1 / c) ^ 2 - 1) = 4 * (x1 * (x1 ^ 2 - c ^ 2)) / c ^ 3 := by
      field_simp [hc]
    rw [hrew]
    exact div_ne_zero (mul_ne_zero h4 hden_ne) (pow_ne_zero 3 hc)
  have hL : (((3 * x1 ^ 2 - c ^ 2) / (2 * y1)) ^ 2 - 2 * x1) / c =
      ((3 * x1 ^ 2 - c ^ 2) ^ 2 - 8 * x1 * y1 ^ 2) / (4 * c * y1 ^ 2) := by
    field_simp [hc, h2y_ne]; ring
  have hR : ((x1 / c) ^ 2 + 1) ^ 2 / (4 * (x1 / c) * ((x1 / c) ^ 2 - 1)) =
      (x1 ^ 2 + c ^ 2) ^ 2 / (4 * c * (x1 * (x1 ^ 2 - c ^ 2))) := by
    have h1' : (x1 / c) ^ 2 + 1 = (x1 ^ 2 + c ^ 2) / c ^ 2 := by field_simp [hc]
    have h2' : 4 * (x1 / c) * ((x1 / c) ^ 2 - 1) = 4 * (x1 * (x1 ^ 2 - c ^ 2)) / c ^ 3 := by
      field_simp [hc]
    rw [h1', h2']
    field_simp [hc, h4, hden_ne]
  rw [hL, hR]
  have heq_den : x1 * (x1 ^ 2 - c ^ 2) = y1 ^ 2 := by linear_combination -heq1
  rw [heq_den]
  congr 1
  linear_combination -8 * x1 * heq1

/-! #### Naive height on `RatFunc (ZMod p)` and exact parallelogram law -/

noncomputable def hRat {F : Type*} [Field F] (r : RatFunc F) : ℕ :=
  max r.num.natDegree r.denom.natDegree

lemma hRat_div_of_coprime {F : Type*} [Field F] {u v : Polynomial F}
    (hv : v ≠ 0) (hcop : IsCoprime u v) :
    hRat (algebraMap (Polynomial F) (RatFunc F) u / algebraMap (Polynomial F) (RatFunc F) v) =
      max u.natDegree v.natDegree := by
  set r : RatFunc F := algebraMap (Polynomial F) (RatFunc F) u /
    algebraMap (Polynomial F) (RatFunc F) v
  have hnd := RatFunc.num_div_denom r
  have hden_ne : r.denom ≠ 0 := RatFunc.denom_ne_zero r
  have hcop_r : IsCoprime r.num r.denom := RatFunc.isCoprime_num_denom r
  have hinj := IsFractionRing.injective (Polynomial F) (RatFunc F)
  have hv_ne : algebraMap (Polynomial F) (RatFunc F) v ≠ 0 := fun h =>
    hv (hinj (by rw [map_zero]; exact h))
  have hrden_ne : algebraMap (Polynomial F) (RatFunc F) r.denom ≠ 0 := fun h =>
    hden_ne (hinj (by rw [map_zero]; exact h))
  have hcross_rf : algebraMap (Polynomial F) (RatFunc F) (r.num * v) =
      algebraMap (Polynomial F) (RatFunc F) (u * r.denom) := by
    rw [map_mul, map_mul]
    have : algebraMap (Polynomial F) (RatFunc F) r.num /
        algebraMap (Polynomial F) (RatFunc F) r.denom =
        algebraMap (Polynomial F) (RatFunc F) u /
        algebraMap (Polynomial F) (RatFunc F) v := hnd
    rw [div_eq_div_iff hrden_ne hv_ne] at this
    exact this
  have hcross : r.num * v = u * r.denom := hinj hcross_rf
  have hdvd_v : v ∣ r.denom := by
    have : v ∣ u * r.denom := ⟨r.num, by rw [← hcross, mul_comm]⟩
    exact hcop.symm.dvd_of_dvd_mul_left this
  have hdvd_rden : r.denom ∣ v := by
    have : r.denom ∣ r.num * v := ⟨u, by rw [hcross, mul_comm]⟩
    exact hcop_r.symm.dvd_of_dvd_mul_left this
  have hdeg_v : r.denom.natDegree = v.natDegree :=
    le_antisymm (Polynomial.natDegree_le_of_dvd hdvd_rden hv)
      (Polynomial.natDegree_le_of_dvd hdvd_v hden_ne)
  have hdeg_u : r.num.natDegree = u.natDegree := by
    by_cases hu : u = 0
    · subst hu
      have hr0 : r.num = 0 := (mul_eq_zero.mp (by simpa using hcross)).resolve_right hv
      simp [hr0]
    · have hrnum_ne : r.num ≠ 0 := fun h0 => by
        rw [h0, zero_mul] at hcross
        exact (mul_eq_zero.mp hcross.symm).elim hu hden_ne
      have hdvd_u : u ∣ r.num := by
        have : u ∣ r.num * v := ⟨r.denom, hcross⟩
        exact hcop.dvd_of_dvd_mul_right this
      have hdvd_rnum : r.num ∣ u := by
        have : r.num ∣ u * r.denom := ⟨v, hcross.symm⟩
        exact hcop_r.dvd_of_dvd_mul_right this
      exact le_antisymm (Polynomial.natDegree_le_of_dvd hdvd_rnum hu)
        (Polynomial.natDegree_le_of_dvd hdvd_u hrnum_ne)
  simp only [hRat, hdeg_u, hdeg_v]

lemma hRat_zero {F : Type*} [Field F] : hRat (0 : RatFunc F) = 0 := by
  have h0 : (0 : RatFunc F) =
      algebraMap (Polynomial F) (RatFunc F) 0 / algebraMap (Polynomial F) (RatFunc F) 1 := by simp
  rw [h0, hRat_div_of_coprime one_ne_zero (isCoprime_zero_left.mpr isUnit_one)]
  simp

lemma hRat_div_eq_sub_gcd {F : Type*} [Field F] [DecidableEq F] {u v : Polynomial F}
    (hu : u ≠ 0) (hv : v ≠ 0) :
    hRat (algebraMap (Polynomial F) (RatFunc F) u / algebraMap (Polynomial F) (RatFunc F) v) =
      max u.natDegree v.natDegree - (EuclideanDomain.gcd u v).natDegree := by
  set g := EuclideanDomain.gcd u v
  have hg_l : g ∣ u := EuclideanDomain.gcd_dvd_left u v
  have hg_r : g ∣ v := EuclideanDomain.gcd_dvd_right u v
  have hg_ne : g ≠ 0 := fun h0 => hv (by rwa [h0, zero_dvd_iff] at hg_r)
  rcases hg_l with ⟨u', hu'⟩
  rcases hg_r with ⟨v', hv'⟩
  have hu'_ne : u' ≠ 0 := fun h0 => hu (by rw [hu', h0, mul_zero])
  have hv'_ne : v' ≠ 0 := fun h0 => hv (by rw [hv', h0, mul_zero])
  have hcop : IsCoprime u' v' := by
    refine ⟨EuclideanDomain.gcdA u v, EuclideanDomain.gcdB u v, ?_⟩
    have hbez : g = u * EuclideanDomain.gcdA u v + v * EuclideanDomain.gcdB u v :=
      EuclideanDomain.gcd_eq_gcd_ab u v
    apply mul_left_cancel₀ hg_ne
    calc g * (EuclideanDomain.gcdA u v * u' + EuclideanDomain.gcdB u v * v')
        = (g * u') * EuclideanDomain.gcdA u v + (g * v') * EuclideanDomain.gcdB u v := by ring
      _ = u * EuclideanDomain.gcdA u v + v * EuclideanDomain.gcdB u v := by rw [← hu', ← hv']
      _ = g := hbez.symm
      _ = g * 1 := (mul_one g).symm
  have hdiv_eq : algebraMap (Polynomial F) (RatFunc F) u /
      algebraMap (Polynomial F) (RatFunc F) v =
      algebraMap (Polynomial F) (RatFunc F) u' /
      algebraMap (Polynomial F) (RatFunc F) v' := by
    have hg_rf : algebraMap (Polynomial F) (RatFunc F) g ≠ 0 := fun h =>
      hg_ne (IsFractionRing.injective (Polynomial F) (RatFunc F) (by simpa using h))
    calc algebraMap (Polynomial F) (RatFunc F) u / algebraMap (Polynomial F) (RatFunc F) v
        = algebraMap (Polynomial F) (RatFunc F) (g * u') /
          algebraMap (Polynomial F) (RatFunc F) (g * v') := by rw [← hu', ← hv']
      _ = (algebraMap (Polynomial F) (RatFunc F) g * algebraMap (Polynomial F) (RatFunc F) u') /
          (algebraMap (Polynomial F) (RatFunc F) g * algebraMap (Polynomial F) (RatFunc F) v') := by
          rw [map_mul, map_mul]
      _ = algebraMap (Polynomial F) (RatFunc F) u' /
          algebraMap (Polynomial F) (RatFunc F) v' := mul_div_mul_left _ _ hg_rf
  rw [hdiv_eq, hRat_div_of_coprime hv'_ne hcop]
  have hdu : u.natDegree = g.natDegree + u'.natDegree := by
    rw [hu', Polynomial.natDegree_mul hg_ne hu'_ne]
  have hdv : v.natDegree = g.natDegree + v'.natDegree := by
    rw [hv', Polynomial.natDegree_mul hg_ne hv'_ne]
  omega

private lemma poly_C_two {F : Type*} [CommRing F] :
    Polynomial.C (2 : F) = (2 : Polynomial F) := by
  rw [show (2 : F) = 1 + 1 by ring, map_add, map_one]; ring

private lemma poly_C_four {F : Type*} [CommRing F] :
    Polynomial.C (4 : F) = (4 : Polynomial F) := by
  rw [show (4 : F) = 2 * 2 by ring, map_mul, poly_C_two]; ring

/-- No prime polynomial divides all three Vieta polynomials `(u1 v2 - u2 v1)^2`,
`2(u1 v2 + u2 v1)(u1 u2 - v1 v2)`, `(u1 u2 + v1 v2)^2`. -/
private lemma not_prime_dvd_vieta {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {u1 v1 u2 v2 q : Polynomial F}
    (hcop1 : IsCoprime u1 v1) (hcop2 : IsCoprime u2 v2) (hq : Prime q)
    (hD : q ∣ (u1 * v2 - u2 * v1) ^ 2)
    (hN1 : q ∣ 2 * (u1 * v2 + u2 * v1) * (u1 * u2 - v1 * v2))
    (hN0 : q ∣ (u1 * u2 + v1 * v2) ^ 2) : False := by
  have hd1 : q ∣ u1 * v2 - u2 * v1 := hq.dvd_of_dvd_pow hD
  have hd0 : q ∣ u1 * u2 + v1 * v2 := hq.dvd_of_dvd_pow hN0
  have h2u : IsUnit (2 : Polynomial F) := by
    rw [← poly_C_two]
    exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr h2)
  have hq_not_dvd_2 : ¬ q ∣ (2 : Polynomial F) := fun h => hq.not_isUnit (isUnit_of_dvd_unit h h2u)
  have hd_mid : q ∣ (u1 * v2 + u2 * v1) * (u1 * u2 - v1 * v2) := by
    rw [mul_assoc] at hN1
    exact (hq.dvd_or_dvd hN1).resolve_left hq_not_dvd_2
  have hq_not_both1 : ¬ (q ∣ u1 ∧ q ∣ v1) := fun ⟨hu, hv⟩ =>
    hq.not_isUnit (isUnit_of_dvd_one (by
      rcases hcop1 with ⟨a, b, hab⟩
      rw [← hab]
      exact dvd_add (dvd_mul_of_dvd_right hu a) (dvd_mul_of_dvd_right hv b)))
  have hq_not_both2 : ¬ (q ∣ u2 ∧ q ∣ v2) := fun ⟨hu, hv⟩ =>
    hq.not_isUnit (isUnit_of_dvd_one (by
      rcases hcop2 with ⟨a, b, hab⟩
      rw [← hab]
      exact dvd_add (dvd_mul_of_dvd_right hu a) (dvd_mul_of_dvd_right hv b)))
  rcases hq.dvd_or_dvd hd_mid with hsum | hdiff
  · have h2u1v2 : q ∣ 2 * (u1 * v2) := by
      have : 2 * (u1 * v2) = (u1 * v2 + u2 * v1) + (u1 * v2 - u2 * v1) := by ring
      rw [this]; exact dvd_add hsum hd1
    have h2u2v1 : q ∣ 2 * (u2 * v1) := by
      have : 2 * (u2 * v1) = (u1 * v2 + u2 * v1) - (u1 * v2 - u2 * v1) := by ring
      rw [this]; exact dvd_sub hsum hd1
    have hu1v2 : q ∣ u1 * v2 := (hq.dvd_or_dvd h2u1v2).resolve_left hq_not_dvd_2
    have hu2v1 : q ∣ u2 * v1 := (hq.dvd_or_dvd h2u2v1).resolve_left hq_not_dvd_2
    rcases hq.dvd_or_dvd hu1v2 with hu1 | hv2
    · have hv1_not : ¬ q ∣ v1 := fun hv1 => hq_not_both1 ⟨hu1, hv1⟩
      have hu2 : q ∣ u2 := (hq.dvd_or_dvd hu2v1).resolve_right hv1_not
      have hv1v2 : q ∣ v1 * v2 := by
        have : v1 * v2 = (u1 * u2 + v1 * v2) - u1 * u2 := by ring
        rw [this]; exact dvd_sub hd0 (dvd_mul_of_dvd_left hu1 u2)
      have hv2 : q ∣ v2 := (hq.dvd_or_dvd hv1v2).resolve_left hv1_not
      exact hq_not_both2 ⟨hu2, hv2⟩
    · have hu2_not : ¬ q ∣ u2 := fun hu2 => hq_not_both2 ⟨hu2, hv2⟩
      have hv1 : q ∣ v1 := (hq.dvd_or_dvd hu2v1).resolve_left hu2_not
      have hu1u2 : q ∣ u1 * u2 := by
        have : u1 * u2 = (u1 * u2 + v1 * v2) - v1 * v2 := by ring
        rw [this]; exact dvd_sub hd0 (dvd_mul_of_dvd_left hv1 v2)
      have hu1 : q ∣ u1 := (hq.dvd_or_dvd hu1u2).resolve_right hu2_not
      exact hq_not_both1 ⟨hu1, hv1⟩
  · have h2u1u2 : q ∣ 2 * (u1 * u2) := by
      have : 2 * (u1 * u2) = (u1 * u2 + v1 * v2) + (u1 * u2 - v1 * v2) := by ring
      rw [this]; exact dvd_add hd0 hdiff
    have h2v1v2 : q ∣ 2 * (v1 * v2) := by
      have : 2 * (v1 * v2) = (u1 * u2 + v1 * v2) - (u1 * u2 - v1 * v2) := by ring
      rw [this]; exact dvd_sub hd0 hdiff
    have hu1u2 : q ∣ u1 * u2 := (hq.dvd_or_dvd h2u1u2).resolve_left hq_not_dvd_2
    have hv1v2 : q ∣ v1 * v2 := (hq.dvd_or_dvd h2v1v2).resolve_left hq_not_dvd_2
    rcases hq.dvd_or_dvd hu1u2 with hu1 | hu2
    · have hv1_not : ¬ q ∣ v1 := fun hv1 => hq_not_both1 ⟨hu1, hv1⟩
      have hv2 : q ∣ v2 := (hq.dvd_or_dvd hv1v2).resolve_left hv1_not
      have hu2v1 : q ∣ u2 * v1 := by
        have : u2 * v1 = u1 * v2 - (u1 * v2 - u2 * v1) := by ring
        rw [this]; exact dvd_sub (dvd_mul_of_dvd_left hu1 v2) hd1
      have hu2 : q ∣ u2 := (hq.dvd_or_dvd hu2v1).resolve_right hv1_not
      exact hq_not_both2 ⟨hu2, hv2⟩
    · have hv2_not : ¬ q ∣ v2 := fun hv2 => hq_not_both2 ⟨hu2, hv2⟩
      have hv1 : q ∣ v1 := (hq.dvd_or_dvd hv1v2).resolve_right hv2_not
      have hu1v2 : q ∣ u1 * v2 := by
        have : u1 * v2 = (u1 * v2 - u2 * v1) + u2 * v1 := by ring
        rw [this]; exact dvd_add hd1 (dvd_mul_of_dvd_left hu2 v1)
      have hu1 : q ∣ u1 := (hq.dvd_or_dvd hu1v2).resolve_right hv2_not
      exact hq_not_both1 ⟨hu1, hv1⟩

/-- Same non-vanishing for leading coefficients in a field of char `≠ 2`. -/
private lemma vieta_coeffs_not_all_zero {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {a1 b1 a2 b2 : F} (h1 : a1 ≠ 0 ∨ b1 ≠ 0) (h2' : a2 ≠ 0 ∨ b2 ≠ 0)
    (hD : (a1 * b2 - a2 * b1) ^ 2 = 0)
    (hN1 : 2 * (a1 * b2 + a2 * b1) * (a1 * a2 - b1 * b2) = 0)
    (hN0 : (a1 * a2 + b1 * b2) ^ 2 = 0) : False := by
  have hd1 : a1 * b2 = a2 * b1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hD)
  have hd0 : a1 * a2 = -(b1 * b2) := by
    have := sq_eq_zero_iff.mp hN0; linear_combination this
  have hmid : (a1 * b2 + a2 * b1) * (a1 * a2 - b1 * b2) = 0 := by
    rw [mul_assoc] at hN1
    exact (mul_eq_zero.mp hN1).resolve_left h2
  rcases mul_eq_zero.mp hmid with hsum | hdiff
  · have ha1b2 : a1 * b2 = 0 := by
      have : (2 : F) * (a1 * b2) = 0 := by linear_combination hsum + hd1
      exact (mul_eq_zero.mp this).resolve_left h2
    have ha2b1 : a2 * b1 = 0 := by linear_combination ha1b2 - hd1
    rcases mul_eq_zero.mp ha1b2 with ha1 | hb2
    · have hb1 : b1 ≠ 0 := h1.resolve_left (not_not.mpr ha1)
      have ha2 : a2 = 0 := (mul_eq_zero.mp ha2b1).resolve_right hb1
      have hb2 : b2 ≠ 0 := h2'.resolve_left (not_not.mpr ha2)
      have : b1 * b2 = 0 := by rw [ha1, zero_mul] at hd0; exact neg_eq_zero.mp hd0.symm
      exact (mul_eq_zero.mp this).elim hb1 hb2
    · have ha2 : a2 ≠ 0 := h2'.resolve_right (not_not.mpr hb2)
      have hb1 : b1 = 0 := (mul_eq_zero.mp ha2b1).resolve_left ha2
      have ha1 : a1 ≠ 0 := h1.resolve_right (not_not.mpr hb1)
      have : a1 * a2 = 0 := by rw [hb1, zero_mul, neg_zero] at hd0; exact hd0
      exact (mul_eq_zero.mp this).elim ha1 ha2
  · have ha1a2 : a1 * a2 = 0 := by
      have : (2 : F) * (a1 * a2) = 0 := by linear_combination hdiff + hd0
      exact (mul_eq_zero.mp this).resolve_left h2
    have hb1b2 : b1 * b2 = 0 := by linear_combination -ha1a2 + hd0
    rcases mul_eq_zero.mp ha1a2 with ha1 | ha2
    · have hb1 : b1 ≠ 0 := h1.resolve_left (not_not.mpr ha1)
      have hb2 : b2 = 0 := (mul_eq_zero.mp hb1b2).resolve_left hb1
      have ha2 : a2 ≠ 0 := h2'.resolve_right (not_not.mpr hb2)
      have : a2 * b1 = 0 := by rw [ha1, zero_mul] at hd1; exact hd1.symm
      exact (mul_eq_zero.mp this).elim ha2 hb1
    · have hb2 : b2 ≠ 0 := h2'.resolve_left (not_not.mpr ha2)
      have hb1 : b1 = 0 := (mul_eq_zero.mp hb1b2).resolve_right hb2
      have ha1 : a1 ≠ 0 := h1.resolve_right (not_not.mpr hb1)
      have : a1 * b2 = 0 := by rw [ha2, zero_mul] at hd1; exact hd1
      exact (mul_eq_zero.mp this).elim ha1 hb2

private lemma coeff_mul_max_deg {F : Type*} [Field F] {p q : Polynomial F} {d1 d2 : ℕ}
    (hp : p.natDegree ≤ d1) (hq : q.natDegree ≤ d2) :
    (p * q).coeff (d1 + d2) = p.coeff d1 * q.coeff d2 := by
  by_cases hp0 : p = 0
  · subst hp0; simp
  by_cases hq0 : q = 0
  · subst hq0; simp
  rcases lt_or_eq_of_le hp with hlt | heq1
  · have hmul : (p * q).natDegree < d1 + d2 :=
      lt_of_le_of_lt Polynomial.natDegree_mul_le (by omega)
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hmul,
      Polynomial.coeff_eq_zero_of_natDegree_lt hlt, zero_mul]
  rcases lt_or_eq_of_le hq with hlt | heq2
  · have hmul : (p * q).natDegree < d1 + d2 :=
      lt_of_le_of_lt Polynomial.natDegree_mul_le (by omega)
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hmul,
      Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
  have hdeg : (p * q).natDegree = d1 + d2 := by
    rw [Polynomial.natDegree_mul hp0 hq0, heq1, heq2]
  rw [← hdeg, ← heq1, ← heq2]
  exact Polynomial.leadingCoeff_mul p q

private lemma natDegree_mul_le_sum {F : Type*} [Field F] {p q : Polynomial F} {d1 d2 : ℕ}
    (hp : p.natDegree ≤ d1) (hq : q.natDegree ≤ d2) :
    (p * q).natDegree ≤ d1 + d2 :=
  (Polynomial.natDegree_mul_le).trans (Nat.add_le_add hp hq)

private lemma natDegree_vieta_max {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {u1 v1 u2 v2 : Polynomial F} (hv1 : v1 ≠ 0) (hv2 : v2 ≠ 0) :
    let d1 := max u1.natDegree v1.natDegree
    let d2 := max u2.natDegree v2.natDegree
    let D := (u1 * v2 - u2 * v1) ^ 2
    let N1 := 2 * (u1 * v2 + u2 * v1) * (u1 * u2 - v1 * v2)
    let N0 := (u1 * u2 + v1 * v2) ^ 2
    max D.natDegree (max N1.natDegree N0.natDegree) = 2 * (d1 + d2) := by
  intro d1 d2 D N1 N0
  have hu1 : u1.natDegree ≤ d1 := le_max_left _ _
  have hv1d : v1.natDegree ≤ d1 := le_max_right _ _
  have hu2 : u2.natDegree ≤ d2 := le_max_left _ _
  have hv2d : v2.natDegree ≤ d2 := le_max_right _ _
  have hsub_le : (u1 * v2 - u2 * v1).natDegree ≤ d1 + d2 :=
    (Polynomial.natDegree_sub_le _ _).trans
      (max_le (natDegree_mul_le_sum hu1 hv2d)
        (by rw [mul_comm u2 v1]; exact natDegree_mul_le_sum hv1d hu2))
  have hadd_le : (u1 * v2 + u2 * v1).natDegree ≤ d1 + d2 :=
    (Polynomial.natDegree_add_le _ _).trans
      (max_le (natDegree_mul_le_sum hu1 hv2d)
        (by rw [mul_comm u2 v1]; exact natDegree_mul_le_sum hv1d hu2))
  have hm1_le : (u1 * u2 - v1 * v2).natDegree ≤ d1 + d2 :=
    (Polynomial.natDegree_sub_le _ _).trans
      (max_le (natDegree_mul_le_sum hu1 hu2) (natDegree_mul_le_sum hv1d hv2d))
  have hm0_le : (u1 * u2 + v1 * v2).natDegree ≤ d1 + d2 :=
    (Polynomial.natDegree_add_le _ _).trans
      (max_le (natDegree_mul_le_sum hu1 hu2) (natDegree_mul_le_sum hv1d hv2d))
  have hD_le : D.natDegree ≤ 2 * (d1 + d2) := by
    have : D = (u1 * v2 - u2 * v1) * (u1 * v2 - u2 * v1) := sq _
    rw [this, two_mul]
    exact natDegree_mul_le_sum hsub_le hsub_le
  have hN0_le : N0.natDegree ≤ 2 * (d1 + d2) := by
    have : N0 = (u1 * u2 + v1 * v2) * (u1 * u2 + v1 * v2) := sq _
    rw [this, two_mul]
    exact natDegree_mul_le_sum hm0_le hm0_le
  have hN1_le : N1.natDegree ≤ 2 * (d1 + d2) := by
    have h2le : (2 * (u1 * v2 + u2 * v1)).natDegree ≤ d1 + d2 := by
      rw [← poly_C_two]
      exact (Polynomial.natDegree_C_mul_le _ _).trans hadd_le
    rw [two_mul]
    exact natDegree_mul_le_sum h2le hm1_le
  apply le_antisymm (max_le hD_le (max_le hN1_le hN0_le))
  set a1 := u1.coeff d1; set b1 := v1.coeff d1
  set a2 := u2.coeff d2; set b2 := v2.coeff d2
  have h1nz : a1 ≠ 0 ∨ b1 ≠ 0 := by
    rcases max_choice u1.natDegree v1.natDegree with h | h
    · by_cases hu0 : u1 = 0
      · right
        have hd1 : d1 = v1.natDegree := by simp [d1, hu0]
        simp only [b1, hd1]; exact Polynomial.leadingCoeff_ne_zero.mpr hv1
      · left
        have hd1 : d1 = u1.natDegree := h
        simp only [a1, hd1]; exact Polynomial.leadingCoeff_ne_zero.mpr hu0
    · right
      have hd1 : d1 = v1.natDegree := h
      simp only [b1, hd1]; exact Polynomial.leadingCoeff_ne_zero.mpr hv1
  have h2nz : a2 ≠ 0 ∨ b2 ≠ 0 := by
    rcases max_choice u2.natDegree v2.natDegree with h | h
    · by_cases hu0 : u2 = 0
      · right
        have hd2 : d2 = v2.natDegree := by simp [d2, hu0]
        simp only [b2, hd2]; exact Polynomial.leadingCoeff_ne_zero.mpr hv2
      · left
        have hd2 : d2 = u2.natDegree := h
        simp only [a2, hd2]; exact Polynomial.leadingCoeff_ne_zero.mpr hu0
    · right
      have hd2 : d2 = v2.natDegree := h
      simp only [b2, hd2]; exact Polynomial.leadingCoeff_ne_zero.mpr hv2
  have hcD : D.coeff (2 * (d1 + d2)) = (a1 * b2 - a2 * b1) ^ 2 := by
    rw [show D = (u1 * v2 - u2 * v1) * (u1 * v2 - u2 * v1) from sq _, two_mul,
      coeff_mul_max_deg hsub_le hsub_le, Polynomial.coeff_sub,
      coeff_mul_max_deg hu1 hv2d, mul_comm u2 v1, coeff_mul_max_deg hv1d hu2, sq]
    simp only [a1, b1, a2, b2]; ring
  have hcN0 : N0.coeff (2 * (d1 + d2)) = (a1 * a2 + b1 * b2) ^ 2 := by
    rw [show N0 = (u1 * u2 + v1 * v2) * (u1 * u2 + v1 * v2) from sq _, two_mul,
      coeff_mul_max_deg hm0_le hm0_le, Polynomial.coeff_add,
      coeff_mul_max_deg hu1 hu2, coeff_mul_max_deg hv1d hv2d, sq]
  have hcN1 : N1.coeff (2 * (d1 + d2)) = 2 * (a1 * b2 + a2 * b1) * (a1 * a2 - b1 * b2) := by
    have h2le : (2 * (u1 * v2 + u2 * v1)).natDegree ≤ d1 + d2 := by
      rw [← poly_C_two]
      exact (Polynomial.natDegree_C_mul_le _ _).trans hadd_le
    rw [two_mul, coeff_mul_max_deg h2le hm1_le, ← poly_C_two, Polynomial.coeff_C_mul,
      Polynomial.coeff_add, Polynomial.coeff_sub,
      coeff_mul_max_deg hu1 hv2d, mul_comm u2 v1, coeff_mul_max_deg hv1d hu2,
      coeff_mul_max_deg hu1 hu2, coeff_mul_max_deg hv1d hv2d]
    simp only [a1, b1, a2, b2]; ring
  by_contra hlt
  push Not at hlt
  have hDlt : D.natDegree < 2 * (d1 + d2) := lt_of_le_of_lt (le_max_left _ _) hlt
  have hN1lt : N1.natDegree < 2 * (d1 + d2) :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hlt
  have hN0lt : N0.natDegree < 2 * (d1 + d2) :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hlt
  have hD0 : (a1 * b2 - a2 * b1) ^ 2 = 0 := by
    rw [← hcD]; exact Polynomial.coeff_eq_zero_of_natDegree_lt hDlt
  have hN10 : 2 * (a1 * b2 + a2 * b1) * (a1 * a2 - b1 * b2) = 0 := by
    rw [← hcN1]; exact Polynomial.coeff_eq_zero_of_natDegree_lt hN1lt
  have hN00 : (a1 * a2 + b1 * b2) ^ 2 = 0 := by
    rw [← hcN0]; exact Polynomial.coeff_eq_zero_of_natDegree_lt hN0lt
  exact vieta_coeffs_not_all_zero h2 h1nz h2nz hD0 hN10 hN00

private lemma not_prime_dvd_prod_lin {F : Type*} [Field F]
    {u3 v3 u4 v4 q : Polynomial F}
    (hcop3 : IsCoprime u3 v3) (hcop4 : IsCoprime u4 v4) (hq : Prime q)
    (hA : q ∣ v3 * v4) (hB : q ∣ u3 * v4 + u4 * v3) (hC : q ∣ u3 * u4) : False := by
  have hq_not_both3 : ¬ (q ∣ u3 ∧ q ∣ v3) := fun ⟨hu, hv⟩ =>
    hq.not_isUnit (isUnit_of_dvd_one (by
      rcases hcop3 with ⟨a, b, hab⟩; rw [← hab]
      exact dvd_add (dvd_mul_of_dvd_right hu a) (dvd_mul_of_dvd_right hv b)))
  have hq_not_both4 : ¬ (q ∣ u4 ∧ q ∣ v4) := fun ⟨hu, hv⟩ =>
    hq.not_isUnit (isUnit_of_dvd_one (by
      rcases hcop4 with ⟨a, b, hab⟩; rw [← hab]
      exact dvd_add (dvd_mul_of_dvd_right hu a) (dvd_mul_of_dvd_right hv b)))
  rcases hq.dvd_or_dvd hA with hv3 | hv4
  · have hu3_not : ¬ q ∣ u3 := fun hu3 => hq_not_both3 ⟨hu3, hv3⟩
    have hu4 : q ∣ u4 := (hq.dvd_or_dvd hC).resolve_left hu3_not
    have hu3v4 : q ∣ u3 * v4 := by
      have : u3 * v4 = (u3 * v4 + u4 * v3) - u4 * v3 := by ring
      rw [this]; exact dvd_sub hB (dvd_mul_of_dvd_right hv3 u4)
    have hv4 : q ∣ v4 := (hq.dvd_or_dvd hu3v4).resolve_left hu3_not
    exact hq_not_both4 ⟨hu4, hv4⟩
  · have hu4_not : ¬ q ∣ u4 := fun hu4 => hq_not_both4 ⟨hu4, hv4⟩
    have hu3 : q ∣ u3 := (hq.dvd_or_dvd hC).resolve_right hu4_not
    have hu4v3 : q ∣ u4 * v3 := by
      have : u4 * v3 = (u3 * v4 + u4 * v3) - u3 * v4 := by ring
      rw [this]; exact dvd_sub hB (dvd_mul_of_dvd_right hv4 u3)
    have hv3 : q ∣ v3 := (hq.dvd_or_dvd hu4v3).resolve_left hu4_not
    exact hq_not_both3 ⟨hu3, hv3⟩

private lemma natDegree_prod_lin_max {F : Type*} [Field F]
    {u3 v3 u4 v4 : Polynomial F} (hv3 : v3 ≠ 0) (hv4 : v4 ≠ 0) :
    let d3 := max u3.natDegree v3.natDegree
    let d4 := max u4.natDegree v4.natDegree
    max (v3 * v4).natDegree (max (u3 * v4 + u4 * v3).natDegree (u3 * u4).natDegree) = d3 + d4 := by
  intro d3 d4
  have hu3 : u3.natDegree ≤ d3 := le_max_left _ _
  have hv3d : v3.natDegree ≤ d3 := le_max_right _ _
  have hu4 : u4.natDegree ≤ d4 := le_max_left _ _
  have hv4d : v4.natDegree ≤ d4 := le_max_right _ _
  have hAle : (v3 * v4).natDegree ≤ d3 + d4 := natDegree_mul_le_sum hv3d hv4d
  have hBle : (u3 * v4 + u4 * v3).natDegree ≤ d3 + d4 :=
    (Polynomial.natDegree_add_le _ _).trans
      (max_le (natDegree_mul_le_sum hu3 hv4d)
        (by rw [mul_comm u4 v3]; exact natDegree_mul_le_sum hv3d hu4))
  have hCle : (u3 * u4).natDegree ≤ d3 + d4 := natDegree_mul_le_sum hu3 hu4
  apply le_antisymm (max_le hAle (max_le hBle hCle))
  set a3 := u3.coeff d3; set b3 := v3.coeff d3
  set a4 := u4.coeff d4; set b4 := v4.coeff d4
  have h3nz : a3 ≠ 0 ∨ b3 ≠ 0 := by
    rcases max_choice u3.natDegree v3.natDegree with h | h
    · by_cases hu0 : u3 = 0
      · right; have hd3 : d3 = v3.natDegree := by simp [d3, hu0]
        simp only [b3, hd3]; exact Polynomial.leadingCoeff_ne_zero.mpr hv3
      · left; have hd3 : d3 = u3.natDegree := h
        simp only [a3, hd3]; exact Polynomial.leadingCoeff_ne_zero.mpr hu0
    · right; have hd3 : d3 = v3.natDegree := h
      simp only [b3, hd3]; exact Polynomial.leadingCoeff_ne_zero.mpr hv3
  have h4nz : a4 ≠ 0 ∨ b4 ≠ 0 := by
    rcases max_choice u4.natDegree v4.natDegree with h | h
    · by_cases hu0 : u4 = 0
      · right; have hd4 : d4 = v4.natDegree := by simp [d4, hu0]
        simp only [b4, hd4]; exact Polynomial.leadingCoeff_ne_zero.mpr hv4
      · left; have hd4 : d4 = u4.natDegree := h
        simp only [a4, hd4]; exact Polynomial.leadingCoeff_ne_zero.mpr hu0
    · right; have hd4 : d4 = v4.natDegree := h
      simp only [b4, hd4]; exact Polynomial.leadingCoeff_ne_zero.mpr hv4
  by_contra hlt
  push Not at hlt
  have hA0 : b3 * b4 = 0 := by
    rw [← coeff_mul_max_deg hv3d hv4d]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (le_max_left _ _) hlt)
  have hB0 : a3 * b4 + a4 * b3 = 0 := by
    have h1 : (u3 * v4 + u4 * v3).coeff (d3 + d4) = a3 * b4 + a4 * b3 := by
      rw [Polynomial.coeff_add, coeff_mul_max_deg hu3 hv4d, mul_comm u4 v3,
        coeff_mul_max_deg hv3d hu4]
      simp only [a3, b3, a4, b4]; ring
    rw [← h1]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hlt)
  have hC0 : a3 * a4 = 0 := by
    rw [← coeff_mul_max_deg hu3 hu4]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hlt)
  rcases mul_eq_zero.mp hA0 with hb3 | hb4
  · have ha3 : a3 ≠ 0 := h3nz.resolve_right (not_not.mpr hb3)
    have ha4 : a4 = 0 := (mul_eq_zero.mp hC0).resolve_left ha3
    have hb4 : b4 ≠ 0 := h4nz.resolve_left (not_not.mpr ha4)
    rw [hb3, mul_zero, add_zero] at hB0
    exact (mul_eq_zero.mp hB0).elim ha3 hb4
  · have ha4 : a4 ≠ 0 := h4nz.resolve_right (not_not.mpr hb4)
    have ha3 : a3 = 0 := (mul_eq_zero.mp hC0).resolve_right ha4
    have hb3 : b3 ≠ 0 := h3nz.resolve_left (not_not.mpr ha3)
    rw [hb4, mul_zero, zero_add] at hB0
    exact (mul_eq_zero.mp hB0).elim ha4 hb3

/-- If two primitive triples of polynomials `(A1, B1, C1)` and `(A2, B2, C2)` satisfy
`A1 * B2 = B1 * A2` and `A1 * C2 = C1 * A2` with `A1 ≠ 0, A2 ≠ 0`, they have the same max degree. -/
private lemma max_natDegree_eq_of_prim_ratio {F : Type*} [Field F] [DecidableEq F]
    {A1 B1 C1 A2 B2 C2 : Polynomial F}
    (hA1 : A1 ≠ 0) (hA2 : A2 ≠ 0)
    (hprim1 : ∀ q, Prime q → ¬ (q ∣ A1 ∧ q ∣ B1 ∧ q ∣ C1))
    (hprim2 : ∀ q, Prime q → ¬ (q ∣ A2 ∧ q ∣ B2 ∧ q ∣ C2))
    (hB : A1 * B2 = B1 * A2) (hC : A1 * C2 = C1 * A2) :
    max A1.natDegree (max B1.natDegree C1.natDegree) =
      max A2.natDegree (max B2.natDegree C2.natDegree) := by
  set g := EuclideanDomain.gcd A1 A2
  have hg_l : g ∣ A1 := EuclideanDomain.gcd_dvd_left A1 A2
  have hg_r : g ∣ A2 := EuclideanDomain.gcd_dvd_right A1 A2
  have hg_ne : g ≠ 0 := fun h0 => hA1 (by rwa [h0, zero_dvd_iff] at hg_l)
  rcases hg_l with ⟨D1, hD1⟩
  rcases hg_r with ⟨D2, hD2⟩
  have hD1_ne : D1 ≠ 0 := fun h0 => hA1 (by rw [hD1, h0, mul_zero])
  have hD2_ne : D2 ≠ 0 := fun h0 => hA2 (by rw [hD2, h0, mul_zero])
  have hcop : IsCoprime D1 D2 := by
    refine ⟨EuclideanDomain.gcdA A1 A2, EuclideanDomain.gcdB A1 A2, ?_⟩
    apply mul_left_cancel₀ hg_ne
    calc g * (EuclideanDomain.gcdA A1 A2 * D1 + EuclideanDomain.gcdB A1 A2 * D2)
        = (g * D1) * EuclideanDomain.gcdA A1 A2 + (g * D2) * EuclideanDomain.gcdB A1 A2 := by ring
      _ = A1 * EuclideanDomain.gcdA A1 A2 + A2 * EuclideanDomain.gcdB A1 A2 := by rw [← hD1, ← hD2]
      _ = g := (EuclideanDomain.gcd_eq_gcd_ab A1 A2).symm
      _ = g * 1 := (mul_one g).symm
  have hB' : D1 * B2 = B1 * D2 := mul_left_cancel₀ hg_ne (by
    calc g * (D1 * B2) = (g * D1) * B2 := by ring
      _ = A1 * B2 := by rw [← hD1]
      _ = B1 * A2 := hB
      _ = B1 * (g * D2) := by rw [hD2]
      _ = g * (B1 * D2) := by ring)
  have hC' : D1 * C2 = C1 * D2 := mul_left_cancel₀ hg_ne (by
    calc g * (D1 * C2) = (g * D1) * C2 := by ring
      _ = A1 * C2 := by rw [← hD1]
      _ = C1 * A2 := hC
      _ = C1 * (g * D2) := by rw [hD2]
      _ = g * (C1 * D2) := by ring)
  have hD1_unit : IsUnit D1 := by
    by_contra hnu
    obtain ⟨q, hq_irr, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hD1_ne
    have hq : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
    have hqA1 : q ∣ A1 := dvd_trans hq_dvd ⟨g, by rw [hD1, mul_comm]⟩
    have hq_not_D2 : ¬ q ∣ D2 := fun hqD2 =>
      hq.not_isUnit (isUnit_of_dvd_one (by
        rcases hcop with ⟨s, t, hst⟩; rw [← hst]
        exact dvd_add (dvd_mul_of_dvd_right hq_dvd s) (dvd_mul_of_dvd_right hqD2 t)))
    have hqB1 : q ∣ B1 := (hq.dvd_or_dvd (dvd_trans hq_dvd ⟨B2, hB'.symm⟩)).resolve_right hq_not_D2
    have hqC1 : q ∣ C1 := (hq.dvd_or_dvd (dvd_trans hq_dvd ⟨C2, hC'.symm⟩)).resolve_right hq_not_D2
    exact hprim1 q hq ⟨hqA1, hqB1, hqC1⟩
  have hD2_unit : IsUnit D2 := by
    by_contra hnu
    obtain ⟨q, hq_irr, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hD2_ne
    have hq : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
    have hqA2 : q ∣ A2 := dvd_trans hq_dvd ⟨g, by rw [hD2, mul_comm]⟩
    have hq_not_D1 : ¬ q ∣ D1 := fun hqD1 =>
      hq.not_isUnit (isUnit_of_dvd_one (by
        rcases hcop with ⟨s, t, hst⟩; rw [← hst]
        exact dvd_add (dvd_mul_of_dvd_right hqD1 s) (dvd_mul_of_dvd_right hq_dvd t)))
    have hqB2 : q ∣ B2 := (hq.dvd_or_dvd (dvd_trans hq_dvd ⟨B1, by rw [hB', mul_comm]⟩)).resolve_left hq_not_D1
    have hqC2 : q ∣ C2 := (hq.dvd_or_dvd (dvd_trans hq_dvd ⟨C1, by rw [hC', mul_comm]⟩)).resolve_left hq_not_D1
    exact hprim2 q hq ⟨hqA2, hqB2, hqC2⟩
  rcases Polynomial.isUnit_iff.mp hD1_unit with ⟨c1, hc1_ne, hc1⟩
  rcases Polynomial.isUnit_iff.mp hD2_unit with ⟨c2, hc2_ne, hc2⟩
  have hdegA : A1.natDegree = A2.natDegree := by
    rw [hD1, hD2, ← hc1, ← hc2, mul_comm g, mul_comm g,
      Polynomial.natDegree_C_mul hc1_ne.ne_zero, Polynomial.natDegree_C_mul hc2_ne.ne_zero]
  have hdegB : B1.natDegree = B2.natDegree := by
    have h1 := congr_arg Polynomial.natDegree hB'
    rw [← hc1, ← hc2, mul_comm B1, Polynomial.natDegree_C_mul hc1_ne.ne_zero,
      Polynomial.natDegree_C_mul hc2_ne.ne_zero] at h1
    exact h1.symm
  have hdegC : C1.natDegree = C2.natDegree := by
    have h1 := congr_arg Polynomial.natDegree hC'
    rw [← hc1, ← hc2, mul_comm C1, Polynomial.natDegree_C_mul hc1_ne.ne_zero,
      Polynomial.natDegree_C_mul hc2_ne.ne_zero] at h1
    exact h1.symm
  rw [hdegA, hdegB, hdegC]

/-- Naive height on `Ef p`. -/
noncomputable def hPt (p : ℕ) [Fact p.Prime] : (Ef p).toAffine.Point → ℕ
  | .zero => 0
  | .some X _ _ => hRat (X / fRat p)

lemma hPt_zero : hPt p 0 = 0 := rfl

lemma ratFunc_two_ne_zero (hp8 : p % 8 = 1) : (2 : RatFunc (ZMod p)) ≠ 0 := by
  intro h
  have h0 : algebraMap (ZMod p) (RatFunc (ZMod p)) 2 =
      algebraMap (ZMod p) (RatFunc (ZMod p)) 0 := by
    rw [map_zero, map_ofNat, h]
  exact zmod_two_ne_zero hp8 ((algebraMap (ZMod p) (RatFunc (ZMod p))).injective h0)

lemma hPt_neg (hp8 : p % 8 = 1) (P : (Ef p).toAffine.Point) : hPt p (-P) = hPt p P := by
  cases P with
  | zero => rfl
  | some X Y h =>
    rw [eparam_neg_some (ratFunc_two_ne_zero hp8) fRat_ne_zero]
    rfl

private lemma poly_isCoprime_of_no_prime {F : Type*} [Field F] [DecidableEq F] {U V : Polynomial F}
    (hV : V ≠ 0) (hno : ∀ q, Prime q → ¬ (q ∣ U ∧ q ∣ V)) : IsCoprime U V := by
  set g := EuclideanDomain.gcd U V
  have hg_r : g ∣ V := EuclideanDomain.gcd_dvd_right U V
  have hg_ne : g ≠ 0 := fun h0 => hV (by rwa [h0, zero_dvd_iff] at hg_r)
  have hgu : IsUnit g := by
    by_contra hnu
    obtain ⟨q, hq_ir, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hg_ne
    have hq : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_ir
    exact hno q hq ⟨dvd_trans hq_dvd (EuclideanDomain.gcd_dvd_left U V),
      dvd_trans hq_dvd (EuclideanDomain.gcd_dvd_right U V)⟩
  rcases hgu.exists_right_inv with ⟨inv_g, hinv⟩
  refine ⟨inv_g * EuclideanDomain.gcdA U V, inv_g * EuclideanDomain.gcdB U V, ?_⟩
  have hbez := EuclideanDomain.gcd_eq_gcd_ab U V
  calc inv_g * EuclideanDomain.gcdA U V * U + inv_g * EuclideanDomain.gcdB U V * V
      = (U * EuclideanDomain.gcdA U V + V * EuclideanDomain.gcdB U V) * inv_g := by ring
    _ = g * inv_g := by rw [← hbez]
    _ = 1 := hinv

lemma hPt_double (hp8 : p % 8 = 1) (P : (Ef p).toAffine.Point) :
    hPt p (P + P) = 4 * hPt p P := by
  have h2F : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero hp8
  have h2K : (2 : RatFunc (ZMod p)) ≠ 0 := ratFunc_two_ne_zero hp8
  cases P with
  | zero =>
    change hPt p (0 + 0) = 4 * hPt p 0
    rw [add_zero, hPt_zero]
  | some X Y h =>
    by_cases hY : Y = 0
    · subst hY
      have hdup0 : WeierstrassCurve.Affine.Point.some X 0 h +
          WeierstrassCurve.Affine.Point.some X 0 h = 0 :=
        eparam_add_of_Y_eq (c := fRat p) h h (by simp)
      rw [hdup0, hPt_zero]
      have heq : (0 : RatFunc (ZMod p)) ^ 2 = X ^ 3 - (fRat p) ^ 2 * X := eparam_eq_of_ns h
      have hfac : (X / fRat p) * ((X / fRat p) - 1) * ((X / fRat p) + 1) = 0 := by
        have hf := fRat_ne_zero (p := p)
        field_simp [hf]
        linear_combination -heq
      have hcases : X / fRat p = 0 ∨ X / fRat p = 1 ∨ X / fRat p = -1 := by
        rcases mul_eq_zero.mp hfac with h12 | h3
        · rcases mul_eq_zero.mp h12 with h1 | h2
          · left; exact h1
          · right; left; exact sub_eq_zero.mp h2
        · right; right; linear_combination h3
      have hh0 : hRat (X / fRat p) = 0 := by
        rcases hcases with h0 | h1 | hm1
        · rw [h0]; exact hRat_zero
        · rw [h1]
          have : (1 : RatFunc (ZMod p)) =
              algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) 1 /
              algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) 1 := by simp
          rw [this, hRat_div_of_coprime one_ne_zero isCoprime_one_left]; simp
        · rw [hm1]
          have : (-1 : RatFunc (ZMod p)) =
              algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) (-1) /
              algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) 1 := by simp
          rw [this, hRat_div_of_coprime one_ne_zero isCoprime_one_right]; simp
      change 0 = 4 * hRat (X / fRat p)
      rw [hh0]
    · have hdup := eparam_dup (c := fRat p) fRat_ne_zero h2K h hY
      set r := X / fRat p
      set u := r.num
      set v := r.denom
      have hv_ne : v ≠ 0 := RatFunc.denom_ne_zero r
      have hcop : IsCoprime u v := RatFunc.isCoprime_num_denom r
      have hr_eq : r = algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) u /
          algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) v := (RatFunc.num_div_denom r).symm
      set U : Polynomial (ZMod p) := (u ^ 2 + v ^ 2) ^ 2
      set V : Polynomial (ZMod p) := 4 * u * v * (u ^ 2 - v ^ 2)
      have hY_neg : Y ≠ -Y := by
        intro hEq
        have : (2 : RatFunc (ZMod p)) * Y = 0 := by linear_combination hEq
        exact (mul_eq_zero.mp this).elim h2K hY
      obtain ⟨h3, hPP⟩ := eparam_add_self_of_Y_ne (c := fRat p) h2K fRat_ne_zero h hY_neg
      have hPt_eq : hPt p (WeierstrassCurve.Affine.Point.some X Y h +
          WeierstrassCurve.Affine.Point.some X Y h) =
          hRat (xNorm (fRat p) (WeierstrassCurve.Affine.Point.some X Y h +
          WeierstrassCurve.Affine.Point.some X Y h)) := by
        rw [hPP]; rfl
      rw [hPt_eq, hdup]
      have hV_ne : V ≠ 0 := by
        intro hV0
        have heq : Y ^ 2 = X ^ 3 - (fRat p) ^ 2 * X := eparam_eq_of_ns h
        have hval : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) V = 0 := by
          rw [hV0, map_zero]
        have hf := fRat_ne_zero (p := p)
        have hv_rf : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) v ≠ 0 := fun h0 =>
          hv_ne (IsFractionRing.injective (Polynomial (ZMod p)) (RatFunc (ZMod p))
            (by rw [map_zero]; exact h0))
        have hr_prod : 4 * r * (r ^ 2 - 1) = 0 := by
          have h1 : 4 * r * (r ^ 2 - 1) = algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) V /
              (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) v) ^ 4 := by
            rw [hr_eq]; simp only [V, map_mul, map_sub, map_pow, map_ofNat]
            set au := algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) u
            set av := algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) v
            rw [eq_div_iff (pow_ne_zero 4 hv_rf)]
            have hsq : (au / av) ^ 2 - 1 = (au ^ 2 - av ^ 2) / av ^ 2 := by
              rw [eq_div_iff (pow_ne_zero 2 hv_rf), sub_mul, div_pow,
                div_mul_cancel₀ _ (pow_ne_zero 2 hv_rf), one_mul]
            rw [hsq]
            have hrearr : 4 * (au / av) * ((au ^ 2 - av ^ 2) / av ^ 2) * av ^ 4 =
                4 * (au / av * av) * ((au ^ 2 - av ^ 2) / av ^ 2 * av ^ 2) * av := by ring
            rw [hrearr, div_mul_cancel₀ _ hv_rf, div_mul_cancel₀ _ (pow_ne_zero 2 hv_rf)]
            ring
          rw [h1, hval, zero_div]
        have hY0 : 4 * Y ^ 2 / (fRat p) ^ 3 = 0 := by
          have : 4 * Y ^ 2 / (fRat p) ^ 3 = 4 * r * (r ^ 2 - 1) := by
            simp only [r]; field_simp [hf]; linear_combination 4 * heq
          rw [this, hr_prod]
        have h4K : (4 : RatFunc (ZMod p)) ≠ 0 := by
          have : (4 : RatFunc (ZMod p)) = 2 * 2 := by ring
          rw [this]; exact mul_ne_zero h2K h2K
        exact div_ne_zero (mul_ne_zero h4K (pow_ne_zero 2 hY)) (pow_ne_zero 3 hf) hY0
      have hrat_eq : (r ^ 2 + 1) ^ 2 / (4 * r * (r ^ 2 - 1)) =
          algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) U /
          algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) V := by
        have hv_rf : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) v ≠ 0 := fun h0 =>
          hv_ne (IsFractionRing.injective (Polynomial (ZMod p)) (RatFunc (ZMod p))
            (by rw [map_zero]; exact h0))
        have hnum : (r ^ 2 + 1) ^ 2 = algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) U /
            (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) v) ^ 4 := by
          rw [hr_eq]; simp only [U, map_pow, map_add]
          set au := algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) u
          set av := algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) v
          have hsq : (au / av) ^ 2 + 1 = (au ^ 2 + av ^ 2) / av ^ 2 := by
            rw [eq_div_iff (pow_ne_zero 2 hv_rf), add_mul, div_pow,
              div_mul_cancel₀ _ (pow_ne_zero 2 hv_rf), one_mul]
          rw [hsq, div_pow, ← pow_mul]
        have hden : 4 * r * (r ^ 2 - 1) = algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) V /
            (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) v) ^ 4 := by
          rw [hr_eq]; simp only [V, map_mul, map_sub, map_pow, map_ofNat]
          set au := algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) u
          set av := algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) v
          rw [eq_div_iff (pow_ne_zero 4 hv_rf)]
          have hsq : (au / av) ^ 2 - 1 = (au ^ 2 - av ^ 2) / av ^ 2 := by
            rw [eq_div_iff (pow_ne_zero 2 hv_rf), sub_mul, div_pow,
              div_mul_cancel₀ _ (pow_ne_zero 2 hv_rf), one_mul]
          rw [hsq]
          have hrearr : 4 * (au / av) * ((au ^ 2 - av ^ 2) / av ^ 2) * av ^ 4 =
              4 * (au / av * av) * ((au ^ 2 - av ^ 2) / av ^ 2 * av ^ 2) * av := by ring
          rw [hrearr, div_mul_cancel₀ _ hv_rf, div_mul_cancel₀ _ (pow_ne_zero 2 hv_rf)]
          ring
        rw [hnum, hden, div_div_div_cancel_right₀ (pow_ne_zero 4 hv_rf)]
      rw [hrat_eq]
      have hcopUV : IsCoprime U V := by
        refine poly_isCoprime_of_no_prime hV_ne fun q hq ⟨hqU, hqV⟩ => ?_
        have hq_not_both : ¬ (q ∣ u ∧ q ∣ v) := fun ⟨hu, hv⟩ =>
          hq.not_isUnit (isUnit_of_dvd_one (by
            rcases hcop with ⟨s, t, hst⟩; rw [← hst]
            exact dvd_add (dvd_mul_of_dvd_right hu s) (dvd_mul_of_dvd_right hv t)))
        have h2u : IsUnit (2 : Polynomial (ZMod p)) := by
          rw [← poly_C_two]
          exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr h2F)
        have h4u : IsUnit (4 : Polynomial (ZMod p)) := by
          rw [show (4 : Polynomial (ZMod p)) = 2 * 2 by ring]
          exact h2u.mul h2u
        have hq_not_2 : ¬ q ∣ (2 : Polynomial (ZMod p)) := fun h0 =>
          hq.not_isUnit (isUnit_of_dvd_unit h0 h2u)
        have hq_not_4 : ¬ q ∣ (4 : Polynomial (ZMod p)) := fun h0 =>
          hq.not_isUnit (isUnit_of_dvd_unit h0 h4u)
        have hsum : q ∣ u ^ 2 + v ^ 2 := hq.dvd_of_dvd_pow hqU
        have hV' : q ∣ u * v * (u ^ 2 - v ^ 2) := by
          have : V = 4 * (u * v * (u ^ 2 - v ^ 2)) := by simp only [V]; ring
          rw [this] at hqV
          exact (hq.dvd_or_dvd hqV).resolve_left hq_not_4
        rcases hq.dvd_or_dvd hV' with huv | hdiff
        · rcases hq.dvd_or_dvd huv with hu | hv
          · have hv2 : q ∣ v ^ 2 := by
              have : v ^ 2 = (u ^ 2 + v ^ 2) - u ^ 2 := by ring
              rw [this]; exact dvd_sub hsum (dvd_pow hu (by decide))
            exact hq_not_both ⟨hu, hq.dvd_of_dvd_pow hv2⟩
          · have hu2 : q ∣ u ^ 2 := by
              have : u ^ 2 = (u ^ 2 + v ^ 2) - v ^ 2 := by ring
              rw [this]; exact dvd_sub hsum (dvd_pow hv (by decide))
            exact hq_not_both ⟨hq.dvd_of_dvd_pow hu2, hv⟩
        · have h2u2 : q ∣ 2 * u ^ 2 := by
            have : 2 * u ^ 2 = (u ^ 2 + v ^ 2) + (u ^ 2 - v ^ 2) := by ring
            rw [this]; exact dvd_add hsum hdiff
          have hu : q ∣ u := hq.dvd_of_dvd_pow ((hq.dvd_or_dvd h2u2).resolve_left hq_not_2)
          have hv2 : q ∣ v ^ 2 := by
            have : v ^ 2 = (u ^ 2 + v ^ 2) - u ^ 2 := by ring
            rw [this]; exact dvd_sub hsum (dvd_pow hu (by decide))
          exact hq_not_both ⟨hu, hq.dvd_of_dvd_pow hv2⟩
      rw [hRat_div_of_coprime hV_ne hcopUV]
      set d := max u.natDegree v.natDegree
      have hu_le : u.natDegree ≤ d := le_max_left _ _
      have hv_le : v.natDegree ≤ d := le_max_right _ _
      have hsq_add : (u ^ 2 + v ^ 2).natDegree ≤ 2 * d := by
        rw [two_mul]
        exact (Polynomial.natDegree_add_le _ _).trans
          (max_le (by rw [sq]; exact natDegree_mul_le_sum hu_le hu_le)
            (by rw [sq]; exact natDegree_mul_le_sum hv_le hv_le))
      have hsq_sub : (u ^ 2 - v ^ 2).natDegree ≤ 2 * d := by
        rw [two_mul]
        exact (Polynomial.natDegree_sub_le _ _).trans
          (max_le (by rw [sq]; exact natDegree_mul_le_sum hu_le hu_le)
            (by rw [sq]; exact natDegree_mul_le_sum hv_le hv_le))
      have hU_le : U.natDegree ≤ 4 * d := by
        rw [show U = (u ^ 2 + v ^ 2) * (u ^ 2 + v ^ 2) from sq _, show 4 * d = 2 * d + 2 * d by ring]
        exact natDegree_mul_le_sum hsq_add hsq_add
      have hV_le : V.natDegree ≤ 4 * d := by
        have h4uv : (4 * u * v).natDegree ≤ 2 * d := by
          rw [mul_assoc, ← poly_C_four, two_mul]
          exact (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_mul_le_sum hu_le hv_le)
        rw [show 4 * d = 2 * d + 2 * d by ring]
        exact natDegree_mul_le_sum h4uv hsq_sub
      change max U.natDegree V.natDegree = 4 * d
      apply le_antisymm (max_le hU_le hV_le)
      by_contra hlt
      push Not at hlt
      set a0 := u.coeff d; set b0 := v.coeff d
      have hnz : a0 ≠ 0 ∨ b0 ≠ 0 := by
        rcases max_choice u.natDegree v.natDegree with hmax | hmax
        · by_cases hu0 : u = 0
          · right; have hd0 : d = v.natDegree := by simp [d, hu0]
            simp only [b0, hd0]; exact Polynomial.leadingCoeff_ne_zero.mpr hv_ne
          · left; have hd0 : d = u.natDegree := hmax
            simp only [a0, hd0]; exact Polynomial.leadingCoeff_ne_zero.mpr hu0
        · right; have hd0 : d = v.natDegree := hmax
          simp only [b0, hd0]; exact Polynomial.leadingCoeff_ne_zero.mpr hv_ne
      have hcU : U.coeff (4 * d) = (a0 ^ 2 + b0 ^ 2) ^ 2 := by
        rw [show U = (u ^ 2 + v ^ 2) * (u ^ 2 + v ^ 2) from sq _,
          show 4 * d = 2 * d + 2 * d by ring, coeff_mul_max_deg hsq_add hsq_add,
          Polynomial.coeff_add, sq, sq, two_mul, coeff_mul_max_deg hu_le hu_le,
          coeff_mul_max_deg hv_le hv_le, sq]
        simp only [a0, b0]; ring
      have hcV : V.coeff (4 * d) = 4 * a0 * b0 * (a0 ^ 2 - b0 ^ 2) := by
        have h4uv : (4 * u * v).natDegree ≤ 2 * d := by
          rw [mul_assoc, ← poly_C_four, two_mul]
          exact (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_mul_le_sum hu_le hv_le)
        rw [show 4 * d = 2 * d + 2 * d by ring, coeff_mul_max_deg h4uv hsq_sub,
          mul_assoc (4 : Polynomial (ZMod p)), ← poly_C_four,
          Polynomial.coeff_C_mul, Polynomial.coeff_sub, two_mul,
          coeff_mul_max_deg hu_le hv_le, show u ^ 2 = u * u from sq u,
          show v ^ 2 = v * v from sq v,
          coeff_mul_max_deg hu_le hu_le, coeff_mul_max_deg hv_le hv_le]
        simp only [a0, b0]; ring
      have hU0 : (a0 ^ 2 + b0 ^ 2) ^ 2 = 0 := by
        rw [← hcU]; exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (le_max_left _ _) hlt)
      have hV0 : 4 * a0 * b0 * (a0 ^ 2 - b0 ^ 2) = 0 := by
        rw [← hcV]; exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (le_max_right _ _) hlt)
      have hsum0 : a0 ^ 2 + b0 ^ 2 = 0 := sq_eq_zero_iff.mp hU0
      have h4F : (4 : ZMod p) ≠ 0 := by
        have : (4 : ZMod p) = 2 * 2 := by ring
        rw [this]; exact mul_ne_zero h2F h2F
      have hV0' : a0 * b0 * (a0 ^ 2 - b0 ^ 2) = 0 := by
        have : (4 : ZMod p) * (a0 * b0 * (a0 ^ 2 - b0 ^ 2)) = 0 := by linear_combination hV0
        exact (mul_eq_zero.mp this).resolve_left h4F
      rcases mul_eq_zero.mp hV0' with hab | hdiff0
      · rcases mul_eq_zero.mp hab with ha | hb
        · have : b0 ^ 2 = 0 := by rw [ha, zero_pow (by decide), zero_add] at hsum0; exact hsum0
          exact hnz.elim (fun h => h ha) (fun h => h (sq_eq_zero_iff.mp this))
        · have : a0 ^ 2 = 0 := by rw [hb, zero_pow (by decide), add_zero] at hsum0; exact hsum0
          exact hnz.elim (fun h => h (sq_eq_zero_iff.mp this)) (fun h => h hb)
      · have h2a2 : (2 : ZMod p) * a0 ^ 2 = 0 := by linear_combination hsum0 + hdiff0
        have ha : a0 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp h2a2).resolve_left h2F)
        have hb : b0 = 0 := sq_eq_zero_iff.mp (by rw [ha, zero_pow (by decide), zero_add] at hsum0; exact hsum0)
        exact hnz.elim (fun h => h ha) (fun h => h hb)

/-- Exact parallelogram law for the naive height `hPt` on `Ef p`. -/
lemma hPt_parallelogram (hp8 : p % 8 = 1) (P Q : (Ef p).toAffine.Point) :
    hPt p (P + Q) + hPt p (P - Q) = 2 * hPt p P + 2 * hPt p Q := by
  have h2F : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero hp8
  have h2K : (2 : RatFunc (ZMod p)) ≠ 0 := ratFunc_two_ne_zero hp8
  cases P with
  | zero =>
    change hPt p (0 + Q) + hPt p (0 - Q) = 2 * hPt p 0 + 2 * hPt p Q
    rw [zero_add, zero_sub, hPt_neg hp8, hPt_zero]; ring
  | some X1 Y1 h1 =>
    cases Q with
    | zero =>
      change hPt p (WeierstrassCurve.Affine.Point.some X1 Y1 h1 + 0) +
        hPt p (WeierstrassCurve.Affine.Point.some X1 Y1 h1 - 0) =
        2 * hPt p (WeierstrassCurve.Affine.Point.some X1 Y1 h1) + 2 * hPt p 0
      rw [add_zero, sub_zero, hPt_zero]; ring
    | some X2 Y2 h2 =>
      by_cases hX : X1 = X2
      · subst hX
        have heq1 := eparam_eq_of_ns (c := fRat p) h1
        have heq2 := eparam_eq_of_ns (c := fRat p) h2
        have hYsq : Y1 ^ 2 = Y2 ^ 2 := heq1.trans heq2.symm
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hYsq with rfl | hYneg
        · have hsub0 : WeierstrassCurve.Affine.Point.some X1 Y1 h1 -
              WeierstrassCurve.Affine.Point.some X1 Y1 h2 = 0 := by
            have : h1 = h2 := rfl
            subst this; exact sub_self _
          have hEq : h1 = h2 := rfl
          subst hEq
          rw [hsub0, hPt_zero, add_zero, hPt_double hp8]; ring
        · subst hYneg
          have hadd0 : WeierstrassCurve.Affine.Point.some X1 (-Y2) h1 +
              WeierstrassCurve.Affine.Point.some X1 Y2 h2 = 0 :=
            eparam_add_of_Y_eq (c := fRat p) h1 h2 rfl
          have hneg : -(WeierstrassCurve.Affine.Point.some X1 Y2 h2) =
              WeierstrassCurve.Affine.Point.some X1 (-Y2) h1 := by
            rw [eparam_neg_some h2K fRat_ne_zero]
          rw [hadd0, hPt_zero, zero_add, sub_eq_add_neg, hneg, hPt_double hp8]
          have h12 : hPt p (WeierstrassCurve.Affine.Point.some X1 (-Y2) h1) =
              hPt p (WeierstrassCurve.Affine.Point.some X1 Y2 h2) := rfl
          rw [h12]; ring
      · obtain ⟨hXne, hsum, hprod⟩ := eparam_vieta (c := fRat p) h2K fRat_ne_zero h1 h2 hX
        set P := WeierstrassCurve.Affine.Point.some X1 Y1 h1
        set Q := WeierstrassCurve.Affine.Point.some X2 Y2 h2
        obtain ⟨h3, hadd⟩ := eparam_add_of_X_ne (c := fRat p) h2K fRat_ne_zero h1 h2 hX
        have h2neg : (Ef p).toAffine.Nonsingular X2 (-Y2) :=
          eparam_nonsingular h2K fRat_ne_zero (by have := eparam_eq_of_ns h2; linear_combination this)
        obtain ⟨h4, hsub⟩ := eparam_add_of_X_ne (c := fRat p) h2K fRat_ne_zero h1 h2neg hX
        have hPQ : P - Q = WeierstrassCurve.Affine.Point.some X1 Y1 h1 +
            WeierstrassCurve.Affine.Point.some X2 (-Y2) h2neg := by
          rw [sub_eq_add_neg, eparam_neg_some h2K fRat_ne_zero]
        set r1 := X1 / fRat p; set r2 := X2 / fRat p
        set r3 := xNorm (fRat p) (P + Q); set r4 := xNorm (fRat p) (P - Q)
        have hPt3 : hPt p (P + Q) = hRat r3 := by dsimp only [r3]; rw [hadd]; rfl
        have hPt4 : hPt p (P - Q) = hRat r4 := by dsimp only [r4]; rw [hPQ, hsub]; rfl
        change hPt p (P + Q) + hPt p (P - Q) = 2 * hRat r1 + 2 * hRat r2
        rw [hPt3, hPt4]
        set u1 := r1.num; set v1 := r1.denom
        set u2 := r2.num; set v2 := r2.denom
        set u3 := r3.num; set v3 := r3.denom
        set u4 := r4.num; set v4 := r4.denom
        have hv1 := RatFunc.denom_ne_zero r1; have hv2 := RatFunc.denom_ne_zero r2
        have hv3 := RatFunc.denom_ne_zero r3; have hv4 := RatFunc.denom_ne_zero r4
        have hcop1 := RatFunc.isCoprime_num_denom r1; have hcop2 := RatFunc.isCoprime_num_denom r2
        have hcop3 := RatFunc.isCoprime_num_denom r3; have hcop4 := RatFunc.isCoprime_num_denom r4
        set D := (u1 * v2 - u2 * v1) ^ 2
        set N1 := 2 * (u1 * v2 + u2 * v1) * (u1 * u2 - v1 * v2)
        set N0 := (u1 * u2 + v1 * v2) ^ 2
        have hinj := IsFractionRing.injective (Polynomial (ZMod p)) (RatFunc (ZMod p))
        have hD_ne : D ≠ 0 := by
          intro hD0
          have h0 : u1 * v2 - u2 * v1 = 0 := sq_eq_zero_iff.mp hD0
          have heq : u1 * v2 = u2 * v1 := sub_eq_zero.mp h0
          apply hXne
          rw [← RatFunc.num_div_denom r1, ← RatFunc.num_div_denom r2]
          have hv1_rf : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) v1 ≠ 0 := fun h =>
            hv1 (hinj (by rw [map_zero]; exact h))
          have hv2_rf : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) v2 ≠ 0 := fun h =>
            hv2 (hinj (by rw [map_zero]; exact h))
          rw [div_eq_div_iff hv1_rf hv2_rf, ← map_mul, ← map_mul, heq]
        have hv3v4_ne : v3 * v4 ≠ 0 := mul_ne_zero hv3 hv4
        have hr1 : r1 = algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) u1 /
            algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) v1 := (RatFunc.num_div_denom r1).symm
        have hr2 : r2 = algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) u2 /
            algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) v2 := (RatFunc.num_div_denom r2).symm
        have hr3 : r3 = algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) u3 /
            algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) v3 := (RatFunc.num_div_denom r3).symm
        have hr4 : r4 = algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) u4 /
            algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) v4 := (RatFunc.num_div_denom r4).symm
        have hv1_rf : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) v1 ≠ 0 := fun h =>
          hv1 (hinj (by rw [map_zero]; exact h))
        have hv2_rf : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) v2 ≠ 0 := fun h =>
          hv2 (hinj (by rw [map_zero]; exact h))
        have hv3_rf : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) v3 ≠ 0 := fun h =>
          hv3 (hinj (by rw [map_zero]; exact h))
        have hv4_rf : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) v4 ≠ 0 := fun h =>
          hv4 (hinj (by rw [map_zero]; exact h))
        have hD_rf : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) D ≠ 0 := fun h =>
          hD_ne (hinj (by rw [map_zero]; exact h))
        have hden_common : (r1 - r2) ^ 2 = algebraMap _ (RatFunc (ZMod p)) D /
            ((algebraMap _ (RatFunc (ZMod p)) v1) ^ 2 *
             (algebraMap _ (RatFunc (ZMod p)) v2) ^ 2) := by
          rw [hr1, hr2]; simp only [D, map_pow, map_sub, map_mul]
          rw [div_sub_div _ _ hv1_rf hv2_rf, div_pow, mul_pow]
          congr 1; ring
        have hB_eq : D * (u3 * v4 + u4 * v3) = N1 * (v3 * v4) := by
          apply hinj
          have hsum_rf : algebraMap _ (RatFunc (ZMod p)) (u3 * v4 + u4 * v3) /
              algebraMap _ (RatFunc (ZMod p)) (v3 * v4) =
              algebraMap _ (RatFunc (ZMod p)) N1 /
              algebraMap _ (RatFunc (ZMod p)) D := by
            have hL : algebraMap _ (RatFunc (ZMod p)) (u3 * v4 + u4 * v3) /
                algebraMap _ (RatFunc (ZMod p)) (v3 * v4) = r3 + r4 := by
              rw [hr3, hr4]; simp only [map_add, map_mul]
              rw [div_add_div _ _ hv3_rf hv4_rf]
              congr 1; ring
            have hR : algebraMap _ (RatFunc (ZMod p)) N1 /
                algebraMap _ (RatFunc (ZMod p)) D =
                2 * (r1 + r2) * (r1 * r2 - 1) / (r1 - r2) ^ 2 := by
              have hnum : 2 * (r1 + r2) * (r1 * r2 - 1) =
                  algebraMap _ (RatFunc (ZMod p)) N1 /
                  ((algebraMap _ (RatFunc (ZMod p)) v1) ^ 2 *
                   (algebraMap _ (RatFunc (ZMod p)) v2) ^ 2) := by
                rw [hr1, hr2]; simp only [N1, map_mul, map_add, map_sub, map_ofNat]
                have h12 := mul_ne_zero hv1_rf hv2_rf
                have hadd : algebraMap _ (RatFunc (ZMod p)) u1 / algebraMap _ (RatFunc (ZMod p)) v1 +
                    algebraMap _ (RatFunc (ZMod p)) u2 / algebraMap _ (RatFunc (ZMod p)) v2 =
                    (algebraMap _ (RatFunc (ZMod p)) u1 * algebraMap _ (RatFunc (ZMod p)) v2 +
                     algebraMap _ (RatFunc (ZMod p)) u2 * algebraMap _ (RatFunc (ZMod p)) v1) /
                    (algebraMap _ (RatFunc (ZMod p)) v1 * algebraMap _ (RatFunc (ZMod p)) v2) := by
                  rw [div_add_div _ _ hv1_rf hv2_rf]; congr 1; ring
                have hmul : algebraMap _ (RatFunc (ZMod p)) u1 / algebraMap _ (RatFunc (ZMod p)) v1 *
                    (algebraMap _ (RatFunc (ZMod p)) u2 / algebraMap _ (RatFunc (ZMod p)) v2) - 1 =
                    (algebraMap _ (RatFunc (ZMod p)) u1 * algebraMap _ (RatFunc (ZMod p)) u2 -
                     algebraMap _ (RatFunc (ZMod p)) v1 * algebraMap _ (RatFunc (ZMod p)) v2) /
                    (algebraMap _ (RatFunc (ZMod p)) v1 * algebraMap _ (RatFunc (ZMod p)) v2) := by
                  rw [div_mul_div_comm, eq_div_iff h12, sub_mul, div_mul_cancel₀ _ h12, one_mul]
                rw [hadd, hmul]
                set A := algebraMap _ (RatFunc (ZMod p)) u1 * algebraMap _ (RatFunc (ZMod p)) v2 +
                  algebraMap _ (RatFunc (ZMod p)) u2 * algebraMap _ (RatFunc (ZMod p)) v1
                set B := algebraMap _ (RatFunc (ZMod p)) u1 * algebraMap _ (RatFunc (ZMod p)) u2 -
                  algebraMap _ (RatFunc (ZMod p)) v1 * algebraMap _ (RatFunc (ZMod p)) v2
                set C := algebraMap _ (RatFunc (ZMod p)) v1 * algebraMap _ (RatFunc (ZMod p)) v2
                have hC2 : (algebraMap _ (RatFunc (ZMod p)) v1) ^ 2 *
                    (algebraMap _ (RatFunc (ZMod p)) v2) ^ 2 = C ^ 2 := by simp only [C]; ring
                rw [hC2, eq_div_iff (pow_ne_zero 2 h12)]
                have hrearr : 2 * (A / C) * (B / C) * C ^ 2 = 2 * (A / C * C) * (B / C * C) := by ring
                rw [hrearr, div_mul_cancel₀ _ h12, div_mul_cancel₀ _ h12]
              rw [hnum, hden_common,
                div_div_div_cancel_right₀ (mul_ne_zero (pow_ne_zero 2 hv1_rf) (pow_ne_zero 2 hv2_rf))]
            rw [hL, hR]; exact hsum
          have hdiv := (div_eq_div_iff (by rw [map_mul]; exact mul_ne_zero hv3_rf hv4_rf) hD_rf).mp hsum_rf
          simp only [map_mul] at hdiv ⊢
          linear_combination hdiv
        have hC_eq : D * (u3 * u4) = N0 * (v3 * v4) := by
          apply hinj
          have hprod_rf : algebraMap _ (RatFunc (ZMod p)) (u3 * u4) /
              algebraMap _ (RatFunc (ZMod p)) (v3 * v4) =
              algebraMap _ (RatFunc (ZMod p)) N0 /
              algebraMap _ (RatFunc (ZMod p)) D := by
            have hL : algebraMap _ (RatFunc (ZMod p)) (u3 * u4) /
                algebraMap _ (RatFunc (ZMod p)) (v3 * v4) = r3 * r4 := by
              rw [hr3, hr4]; simp only [map_mul]; exact (div_mul_div_comm ..).symm
            have hR : algebraMap _ (RatFunc (ZMod p)) N0 /
                algebraMap _ (RatFunc (ZMod p)) D =
                (r1 * r2 + 1) ^ 2 / (r1 - r2) ^ 2 := by
              have hnum : (r1 * r2 + 1) ^ 2 = algebraMap _ (RatFunc (ZMod p)) N0 /
                  ((algebraMap _ (RatFunc (ZMod p)) v1) ^ 2 *
                   (algebraMap _ (RatFunc (ZMod p)) v2) ^ 2) := by
                rw [hr1, hr2]; simp only [N0, map_pow, map_add, map_mul]
                have h12 := mul_ne_zero hv1_rf hv2_rf
                have hmul : algebraMap _ (RatFunc (ZMod p)) u1 / algebraMap _ (RatFunc (ZMod p)) v1 *
                    (algebraMap _ (RatFunc (ZMod p)) u2 / algebraMap _ (RatFunc (ZMod p)) v2) + 1 =
                    (algebraMap _ (RatFunc (ZMod p)) u1 * algebraMap _ (RatFunc (ZMod p)) u2 +
                     algebraMap _ (RatFunc (ZMod p)) v1 * algebraMap _ (RatFunc (ZMod p)) v2) /
                    (algebraMap _ (RatFunc (ZMod p)) v1 * algebraMap _ (RatFunc (ZMod p)) v2) := by
                  rw [div_mul_div_comm, eq_div_iff h12, add_mul, div_mul_cancel₀ _ h12, one_mul]
                rw [hmul, div_pow, mul_pow]
              rw [hnum, hden_common,
                div_div_div_cancel_right₀ (mul_ne_zero (pow_ne_zero 2 hv1_rf) (pow_ne_zero 2 hv2_rf))]
            rw [hL, hR]; exact hprod
          have hdiv := (div_eq_div_iff (by rw [map_mul]; exact mul_ne_zero hv3_rf hv4_rf) hD_rf).mp hprod_rf
          simp only [map_mul] at hdiv ⊢
          linear_combination hdiv
        have hdeg_eq := max_natDegree_eq_of_prim_ratio hD_ne hv3v4_ne
          (fun q hq ⟨ha, hb, hc⟩ => not_prime_dvd_vieta h2F hcop1 hcop2 hq ha hb hc)
          (fun q hq ⟨ha, hb, hc⟩ => not_prime_dvd_prod_lin hcop3 hcop4 hq ha hb hc)
          hB_eq hC_eq
        have hLHS := natDegree_vieta_max h2F (u1 := r1.num) (u2 := r2.num) hv1 hv2
        have hRHS := natDegree_prod_lin_max (u3 := r3.num) (u4 := r4.num) hv3 hv4
        dsimp only [D, u1, v1, u2, v2, v3, v4] at hdeg_eq
        dsimp only at hLHS hRHS
        have htot := hRHS.symm.trans (hdeg_eq.symm.trans hLHS)
        change max r3.num.natDegree r3.denom.natDegree + max r4.num.natDegree r4.denom.natDegree =
          2 * max r1.num.natDegree r1.denom.natDegree + 2 * max r2.num.natDegree r2.denom.natDegree
        exact htot.trans (mul_add 2 _ _)

/-! #### Quadratic-form bilinearity from the parallelogram law -/

section QuadForm

lemma quad_form_nsmul {G : Type*} [AddCommGroup G] (h : G → ℤ)
    (h0 : h 0 = 0)
    (hpar : ∀ x y : G, h (x + y) + h (x - y) = 2 * h x + 2 * h y)
    (n : ℕ) (x : G) : h (n • x) = (n : ℤ) ^ 2 * h x := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [h0]
    | 1 => simp
    | k + 2 =>
      have hk1 := ih (k + 1) (by omega)
      have hk0 := ih k (by omega)
      have hp := hpar ((k + 1) • x) x
      have hadd : (k + 1) • x + x = (k + 2) • x := (succ_nsmul x (k + 1)).symm
      have hsub : (k + 1) • x - x = k • x := by
        rw [add_nsmul, one_nsmul, add_sub_cancel_right]
      rw [hadd, hsub, hk1, hk0] at hp
      push_cast at hp ⊢
      linarith

lemma quad_form_zsmul {G : Type*} [AddCommGroup G] (h : G → ℤ)
    (h0 : h 0 = 0) (hneg : ∀ x, h (-x) = h x)
    (hpar : ∀ x y : G, h (x + y) + h (x - y) = 2 * h x + 2 * h y)
    (m : ℤ) (x : G) : h (m • x) = m ^ 2 * h x := by
  cases m with
  | ofNat n =>
    simpa using quad_form_nsmul h h0 hpar n x
  | negSucc n =>
    have : Int.negSucc n • x = -((n + 1) • x) := by
      rw [negSucc_zsmul]
    rw [this, hneg, quad_form_nsmul h h0 hpar (n + 1) x, Int.negSucc_eq]
    push_cast
    ring

lemma quad_form_bilinear_add {G : Type*} [AddCommGroup G] (h : G → ℤ)
    (hneg : ∀ x, h (-x) = h x)
    (hpar : ∀ x y : G, h (x + y) + h (x - y) = 2 * h x + 2 * h y)
    (x y z : G) :
    (h (x + y + z) - h (x + y) - h z) =
      (h (x + z) - h x - h z) + (h (y + z) - h y - h z) := by
  have h1 := hpar (x + z) y
  have h2 := hpar (y + z) x
  have h3 := hpar (x - y) z
  have h4 := hpar x y
  have e1 : x + z + y = x + y + z := by abel
  have e2 : y + z + x = x + y + z := by abel
  have e3 : x + z - y = x - y + z := by abel
  have e4 : y + z - x = -(x - y - z) := by abel
  rw [e1, e3] at h1
  rw [e2, e4, hneg] at h2
  linarith

lemma quad_form_bilinear_zsmul {G : Type*} [AddCommGroup G] (h : G → ℤ)
    (h0 : h 0 = 0) (hneg : ∀ x, h (-x) = h x)
    (hpar : ∀ x y : G, h (x + y) + h (x - y) = 2 * h x + 2 * h y)
    (m : ℤ) (x y : G) :
    h (m • x + y) - h (m • x) - h y = m * (h (x + y) - h x - h y) := by
  let B : G → G → ℤ := fun u v => h (u + v) - h u - h v
  have hB0 : ∀ v, B 0 v = 0 := fun v => by simp [B, h0]
  have hBadd : ∀ u1 u2 v, B (u1 + u2) v = B u1 v + B u2 v :=
    fun u1 u2 v => quad_form_bilinear_add h hneg hpar u1 u2 v
  have hBneg : ∀ u v, B (-u) v = -B u v := fun u v => by
    have := hBadd u (-u) v
    rw [add_neg_cancel, hB0] at this
    linarith
  have hBnat : ∀ n : ℕ, B (n • x) y = (n : ℤ) * B x y := by
    intro n
    induction n with
    | zero => simp [hB0]
    | succ k ih =>
      rw [add_nsmul, one_nsmul, hBadd, ih]
      push_cast; ring
  change B (m • x) y = m * B x y
  cases m with
  | ofNat n => simpa using hBnat n
  | negSucc n =>
    rw [negSucc_zsmul, hBneg, hBnat (n + 1), Int.negSucc_eq]
    push_cast; ring

/-- Expansion of `h (P - Q + m • R)` for a quadratic form `h`. -/
lemma quad_form_three {G : Type*} [AddCommGroup G] (h : G → ℤ)
    (h0 : h 0 = 0) (hneg : ∀ x, h (-x) = h x)
    (hpar : ∀ x y : G, h (x + y) + h (x - y) = 2 * h x + 2 * h y)
    (P Q R : G) (m : ℤ) :
    h (P - Q + m • R) =
      h P + h Q + m ^ 2 * h R - (h P + h Q - h (P - Q))
        + m * (h P + h R - h (P - R)) - m * (h (Q + R) - h Q - h R) := by
  have hB1 := quad_form_bilinear_zsmul h h0 hneg hpar m R (P - Q)
  have hB2 := quad_form_bilinear_add h hneg hpar P (-Q) R
  have hBQ : h (-Q + R) - h (-Q) - h R = -(h (Q + R) - h Q - h R) := by
    have h1 := quad_form_bilinear_add h hneg hpar Q (-Q) R
    rw [add_neg_cancel, zero_add, h0] at h1
    linarith
  have hBPR : h (P + R) + h (P - R) = 2 * h P + 2 * h R := hpar P R
  have hhm : h (m • R) = m ^ 2 * h R := quad_form_zsmul h h0 hneg hpar m R
  have hcomm1 : P - Q + m • R = m • R + (P - Q) := add_comm _ _
  have hcomm2 : R + (P - Q) = P - Q + R := add_comm _ _
  have hcomm3 : P + (-Q) = P - Q := (sub_eq_add_neg P Q).symm
  rw [hcomm1]
  rw [hcomm2] at hB1
  rw [hcomm3] at hB2
  have hPR : h (P + R) - h P - h R = h P + h R - h (P - R) := by linarith
  have hQR : h (P - Q + R) - h R - h (P - Q) =
      (h P + h R - h (P - R)) - (h (Q + R) - h Q - h R) := by
    linarith
  linear_combination hB1 + hhm + m * hQR

end QuadForm

/-! #### Abstract rank-1 valuation and subgroup `E_0` of negative-valuation points -/

structure SimpleVal (K : Type*) [Field K] where
  val : K → ℤ
  val_one : val 1 = 0
  val_two : val 2 = 0
  val_neg : ∀ x, val (-x) = val x
  val_mul : ∀ {x y}, x ≠ 0 → y ≠ 0 → val (x * y) = val x + val y
  val_add : ∀ {x y}, x ≠ 0 → y ≠ 0 → x + y ≠ 0 → min (val x) (val y) ≤ val (x + y)

namespace SimpleVal

variable {K : Type*} [Field K] (v : SimpleVal K)

lemma val_inv {x : K} (hx : x ≠ 0) : v.val x⁻¹ = -v.val x := by
  have h := v.val_mul hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, v.val_one] at h
  linarith

lemma val_div {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : v.val (x / y) = v.val x - v.val y := by
  rw [div_eq_mul_inv, v.val_mul hx (inv_ne_zero hy), v.val_inv hy]; ring

lemma val_pow {x : K} (hx : x ≠ 0) (n : ℕ) : v.val (x ^ n) = (n : ℤ) * v.val x := by
  induction n with
  | zero => simp [v.val_one]
  | succ k ih =>
    rw [pow_succ, v.val_mul (pow_ne_zero k hx) hx, ih]
    push_cast; ring

lemma val_sub {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x - y ≠ 0) :
    min (v.val x) (v.val y) ≤ v.val (x - y) := by
  rw [sub_eq_add_neg] at hxy ⊢
  simpa [v.val_neg] using v.val_add hx (neg_ne_zero.mpr hy) hxy

lemma val_add_eq_left {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (hlt : v.val x < v.val y) :
    x + y ≠ 0 ∧ v.val (x + y) = v.val x := by
  have hne : x + y ≠ 0 := by
    intro h0
    have : x = -y := eq_neg_of_add_eq_zero_left h0
    rw [this, v.val_neg] at hlt
    omega
  refine ⟨hne, le_antisymm ?_ ?_⟩
  · have h1 := v.val_sub hne hy (by simpa using hx : x + y - y ≠ 0)
    simp only [add_sub_cancel_right] at h1
    omega
  · have h2 := v.val_add hx hy hne
    omega

lemma val_add_eq_right {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (hlt : v.val y < v.val x) :
    x + y ≠ 0 ∧ v.val (x + y) = v.val y := by
  rw [add_comm]
  exact v.val_add_eq_left hy hx hlt

lemma val_sub_eq_left {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (hlt : v.val x < v.val y) :
    x - y ≠ 0 ∧ v.val (x - y) = v.val x := by
  rw [sub_eq_add_neg]
  exact v.val_add_eq_left hx (neg_ne_zero.mpr hy) (by rwa [v.val_neg])

lemma val_sub_eq_right {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (hlt : v.val y < v.val x) :
    x - y ≠ 0 ∧ v.val (x - y) = v.val y := by
  rw [sub_eq_add_neg]
  simpa [v.val_neg] using v.val_add_eq_right hx (neg_ne_zero.mpr hy) (by rwa [v.val_neg])

/-- Core valuation closure: if `v(X1) < 0` and `v(X2) < 0` on `EParam c` (with `v(c) = 0`),
then `P + Q` is either `0` or has `v(X(P + Q)) < 0`. -/
lemma neg_val_add_closed [DecidableEq K] {c : K} (hc : c ≠ 0) (h2 : (2 : K) ≠ 0)
    {P Q : (EParam c).toAffine.Point}
    (hP : P = 0 ∨ (xNorm c P ≠ 0 ∧ v.val (xNorm c P) < 0))
    (hQ : Q = 0 ∨ (xNorm c Q ≠ 0 ∧ v.val (xNorm c Q) < 0)) :
    P + Q = 0 ∨ (xNorm c (P + Q) ≠ 0 ∧ v.val (xNorm c (P + Q)) < 0) := by
  rcases hP with rfl | hP'
  · simpa using hQ
  rcases hQ with rfl | hQ'
  · simpa using Or.inr hP'
  cases P with
  | zero => exact absurd rfl hP'.1
  | some x1 y1 h1 =>
    cases Q with
    | zero => exact absurd rfl hQ'.1
    | some x2 y2 h2' =>
      change x1 / c ≠ 0 ∧ v.val (x1 / c) < 0 at hP'
      change x2 / c ≠ 0 ∧ v.val (x2 / c) < 0 at hQ'
      set X1 := x1 / c; set X2 := x2 / c
      by_cases hx : x1 = x2
      · subst hx
        have heq1 := eparam_eq_of_ns h1
        have heq2 := eparam_eq_of_ns h2'
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (heq1.trans heq2.symm) with rfl | hyneg
        · by_cases hy0 : y1 = 0
          · subst hy0
            left
            exact eparam_add_of_Y_eq h1 h2' (by simp)
          · have hEq : h1 = h2' := rfl
            subst hEq
            have hdup := eparam_dup hc h2 h1 hy0
            right
            have hX1sq : X1 ^ 2 ≠ 0 := pow_ne_zero 2 hP'.1
            have hX1sq_v : v.val (X1 ^ 2) = 2 * v.val X1 := by
              simpa using v.val_pow hP'.1 2
            have hnum1 := v.val_add_eq_left hX1sq one_ne_zero (by rw [v.val_one]; omega)
            have hden1 := v.val_sub_eq_left hX1sq one_ne_zero (by rw [v.val_one]; omega)
            have h4K : (4 : K) ≠ 0 := by
              have : (4 : K) = 2 * 2 := by ring
              rw [this]; exact mul_ne_zero h2 h2
            have h4v : v.val 4 = 0 := by
              have : (4 : K) = 2 * 2 := by ring
              rw [this, v.val_mul h2 h2, v.val_two]; ring
            have hden_ne : 4 * X1 * (X1 ^ 2 - 1) ≠ 0 :=
              mul_ne_zero (mul_ne_zero h4K hP'.1) hden1.1
            rw [hdup]
            refine ⟨div_ne_zero (pow_ne_zero 2 hnum1.1) hden_ne, ?_⟩
            rw [v.val_div (pow_ne_zero 2 hnum1.1) hden_ne, v.val_pow hnum1.1 2,
              v.val_mul (mul_ne_zero h4K hP'.1) hden1.1, v.val_mul h4K hP'.1,
              h4v, hnum1.2, hden1.2, hX1sq_v]
            omega
        · subst hyneg
          left
          exact eparam_add_of_Y_eq h1 h2' rfl
      · -- Generic case x1 ≠ x2
        obtain ⟨hXne, hsum, hprod⟩ := eparam_vieta h2 hc h1 h2' hx
        set X3 := xNorm c (WeierstrassCurve.Affine.Point.some x1 y1 h1 +
          WeierstrassCurve.Affine.Point.some x2 y2 h2')
        set X4 := xNorm c (WeierstrassCurve.Affine.Point.some x1 y1 h1 -
          WeierstrassCurve.Affine.Point.some x2 y2 h2')
        have hXsub_ne : X1 - X2 ≠ 0 := sub_ne_zero.mpr hXne
        have hX12_ne : X1 * X2 ≠ 0 := mul_ne_zero hP'.1 hQ'.1
        have hX12_v : v.val (X1 * X2) = v.val X1 + v.val X2 := v.val_mul hP'.1 hQ'.1
        have h12p := v.val_add_eq_left hX12_ne one_ne_zero (by rw [v.val_one]; omega)
        have h12m := v.val_sub_eq_left hX12_ne one_ne_zero (by rw [v.val_one]; omega)
        have hprod_ne : X3 * X4 ≠ 0 := by
          rw [hprod]
          exact div_ne_zero (pow_ne_zero 2 h12p.1) (pow_ne_zero 2 hXsub_ne)
        have hX3_ne : X3 ≠ 0 := left_ne_zero_of_mul hprod_ne
        have hX4_ne : X4 ≠ 0 := right_ne_zero_of_mul hprod_ne
        have hprod_v : v.val X3 + v.val X4 = 2 * (v.val X1 + v.val X2) - 2 * v.val (X1 - X2) := by
          rw [← v.val_mul hX3_ne hX4_ne, hprod,
            v.val_div (pow_ne_zero 2 h12p.1) (pow_ne_zero 2 hXsub_ne),
            v.val_pow h12p.1 2, v.val_pow hXsub_ne 2, h12p.2, hX12_v]
          ring
        right
        refine ⟨hX3_ne, ?_⟩
        by_contra hge
        push Not at hge
        -- Case split on v(X1) vs v(X2)
        rcases lt_trichotomy (v.val X1) (v.val X2) with hlt | heq | hgt
        · have hsub_v := (v.val_sub_eq_left hP'.1 hQ'.1 hlt).2
          have hadd_p := v.val_add_eq_left hP'.1 hQ'.1 hlt
          have hX4_le : v.val X4 ≤ 2 * v.val X2 := by omega
          have hsum_v1 := (v.val_add_eq_right hX3_ne hX4_ne (by omega)).2
          have hsum_v2 : v.val (X3 + X4) = v.val X2 := by
            rw [hsum, v.val_div (mul_ne_zero (mul_ne_zero h2 hadd_p.1) h12m.1) (pow_ne_zero 2 hXsub_ne),
              v.val_mul (mul_ne_zero h2 hadd_p.1) h12m.1, v.val_mul h2 hadd_p.1,
              v.val_pow hXsub_ne 2, v.val_two, hadd_p.2, h12m.2, hX12_v, hsub_v]
            ring
          omega
        · -- v(X1) = v(X2) = -k < 0
          have hsub_ge : v.val X1 ≤ v.val (X1 - X2) := by
            have := v.val_sub hP'.1 hQ'.1 hXsub_ne; omega
          rcases eq_or_lt_of_le hsub_ge with hsub_eq | hsub_gt
          · have hX4_le : v.val X4 ≤ 2 * v.val X1 := by omega
            have hsum_p := v.val_add_eq_right hX3_ne hX4_ne (by omega)
            by_cases h12z : X1 + X2 = 0
            · rw [h12z, mul_zero, zero_mul, zero_div] at hsum
              exact hsum_p.1 hsum
            · have hadd_ge : v.val X1 ≤ v.val (X1 + X2) := by
                have := v.val_add hP'.1 hQ'.1 h12z; omega
              have hsum_v2 : v.val (X3 + X4) = v.val (X1 + X2) := by
                rw [hsum, v.val_div (mul_ne_zero (mul_ne_zero h2 h12z) h12m.1) (pow_ne_zero 2 hXsub_ne),
                  v.val_mul (mul_ne_zero h2 h12z) h12m.1, v.val_mul h2 h12z,
                  v.val_pow hXsub_ne 2, v.val_two, h12m.2, hX12_v, ← hsub_eq]
                omega
              omega
          · -- v(X1 - X2) > v(X1): write X1 + X2 = 2 * X1 - (X1 - X2)
            have h2X1_ne : 2 * X1 ≠ 0 := mul_ne_zero h2 hP'.1
            have h2X1_v : v.val (2 * X1) = v.val X1 := by
              rw [v.val_mul h2 hP'.1, v.val_two, zero_add]
            have hadd_eq : X1 + X2 = 2 * X1 - (X1 - X2) := by ring
            have hadd_p := v.val_sub_eq_left h2X1_ne hXsub_ne (by omega)
            rw [← hadd_eq] at hadd_p
            have hX4_le : v.val X4 ≤ 4 * v.val X1 - 2 * v.val (X1 - X2) := by omega
            have hsum_v1 := (v.val_add_eq_right hX3_ne hX4_ne (by omega)).2
            have hsum_v2 : v.val (X3 + X4) = 3 * v.val X1 - 2 * v.val (X1 - X2) := by
              rw [hsum, v.val_div (mul_ne_zero (mul_ne_zero h2 hadd_p.1) h12m.1) (pow_ne_zero 2 hXsub_ne),
                v.val_mul (mul_ne_zero h2 hadd_p.1) h12m.1, v.val_mul h2 hadd_p.1,
                v.val_pow hXsub_ne 2, v.val_two, hadd_p.2, h2X1_v, h12m.2, hX12_v]
              omega
            omega
        · have hsub_v := (v.val_sub_eq_right hP'.1 hQ'.1 hgt).2
          have hadd_p := v.val_add_eq_right hP'.1 hQ'.1 hgt
          have hX4_le : v.val X4 ≤ 2 * v.val X1 := by omega
          have hsum_v1 := (v.val_add_eq_right hX3_ne hX4_ne (by omega)).2
          have hsum_v2 : v.val (X3 + X4) = v.val X1 := by
            rw [hsum, v.val_div (mul_ne_zero (mul_ne_zero h2 hadd_p.1) h12m.1) (pow_ne_zero 2 hXsub_ne),
              v.val_mul (mul_ne_zero h2 hadd_p.1) h12m.1, v.val_mul h2 hadd_p.1,
              v.val_pow hXsub_ne 2, v.val_two, hadd_p.2, h12m.2, hX12_v, hsub_v]
            ring
          omega

end SimpleVal

/-- The valuation at infinity `v_∞(u/v) = deg v - deg u` on `RatFunc (ZMod p)`. -/
noncomputable def vInf (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 1) : SimpleVal (RatFunc (ZMod p)) where
  val r := (r.denom.natDegree : ℤ) - (r.num.natDegree : ℤ)
  val_one := by
    have h1 : (1 : RatFunc (ZMod p)).num = 1 ∧ (1 : RatFunc (ZMod p)).denom = 1 := by
      have hnd := RatFunc.num_div_denom (1 : RatFunc (ZMod p))
      have hd := RatFunc.denom_ne_zero (1 : RatFunc (ZMod p))
      have hinj := IsFractionRing.injective (Polynomial (ZMod p)) (RatFunc (ZMod p))
      have hd_rf : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p))
          (1 : RatFunc (ZMod p)).denom ≠ 0 := fun h => hd (hinj (by rw [map_zero]; exact h))
      have heq : (1 : RatFunc (ZMod p)).num = (1 : RatFunc (ZMod p)).denom := by
        apply hinj
        exact (div_eq_one_iff_eq hd_rf).mp hnd
      have hcop := RatFunc.isCoprime_num_denom (1 : RatFunc (ZMod p))
      rw [heq] at hcop
      have hu : IsUnit (1 : RatFunc (ZMod p)).denom := isCoprime_self.mp hcop
      have hmon : (1 : RatFunc (ZMod p)).denom.Monic := RatFunc.monic_denom _
      have hd1 : (1 : RatFunc (ZMod p)).denom = 1 :=
        Polynomial.eq_one_of_monic_natDegree_zero hmon (Polynomial.natDegree_eq_zero_of_isUnit hu)
      exact ⟨heq.trans hd1, hd1⟩
    simp [h1.1, h1.2]
  val_two := by
    have h2F := zmod_two_ne_zero (p := p) hp8
    have h2 : (2 : RatFunc (ZMod p)) =
        algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) (Polynomial.C (2 : ZMod p)) /
        algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) 1 := by
      rw [poly_C_two, map_ofNat, map_one, div_one]
    have hinj := IsFractionRing.injective (Polynomial (ZMod p)) (RatFunc (ZMod p))
    have hnd := (RatFunc.num_div_denom (2 : RatFunc (ZMod p))).trans h2
    have hd := RatFunc.denom_ne_zero (2 : RatFunc (ZMod p))
    have hd_rf : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p))
        (2 : RatFunc (ZMod p)).denom ≠ 0 := fun h => hd (hinj (by rw [map_zero]; exact h))
    have hcross : (2 : RatFunc (ZMod p)).num = Polynomial.C (2 : ZMod p) * (2 : RatFunc (ZMod p)).denom := by
      apply hinj
      have := (div_eq_div_iff hd_rf (by simp : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) 1 ≠ 0)).mp hnd
      simpa [map_mul] using this
    rw [hcross, Polynomial.natDegree_C_mul h2F]
    ring
  val_neg x := by
    have hinj := IsFractionRing.injective (Polynomial (ZMod p)) (RatFunc (ZMod p))
    have hnd1 := RatFunc.num_div_denom x
    have hnd2 := RatFunc.num_div_denom (-x)
    have hd1 := RatFunc.denom_ne_zero x
    have hd2 := RatFunc.denom_ne_zero (-x)
    by_cases hx : x = 0
    · subst hx; simp
    · have hn1 : x.num ≠ 0 := fun h0 => hx (by rw [← hnd1, h0, map_zero, zero_div])
      have hn2 : (-x).num ≠ 0 := fun h0 => hx (neg_eq_zero.mp (by rw [← hnd2, h0, map_zero, zero_div]))
      have hd1_rf : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) x.denom ≠ 0 :=
        fun h => hd1 (hinj (by rw [map_zero]; exact h))
      have hd2_rf : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) (-x).denom ≠ 0 :=
        fun h => hd2 (hinj (by rw [map_zero]; exact h))
      have hcross : (-x).num * x.denom = -(x.num * (-x).denom) := by
        apply hinj
        rw [map_neg, map_mul, map_mul]
        have : algebraMap _ (RatFunc (ZMod p)) (-x).num / algebraMap _ (RatFunc (ZMod p)) (-x).denom =
            -(algebraMap _ (RatFunc (ZMod p)) x.num / algebraMap _ (RatFunc (ZMod p)) x.denom) := by
          rw [hnd1, hnd2]
        rw [← neg_div, div_eq_div_iff hd2_rf hd1_rf] at this
        linear_combination this
      have hdeg := congr_arg Polynomial.natDegree hcross
      rw [Polynomial.natDegree_neg, Polynomial.natDegree_mul hn2 hd1,
        Polynomial.natDegree_mul hn1 hd2] at hdeg
      omega
  val_mul {x y} hx hy := by
    have hinj := IsFractionRing.injective (Polynomial (ZMod p)) (RatFunc (ZMod p))
    have hnd1 := RatFunc.num_div_denom x
    have hnd2 := RatFunc.num_div_denom y
    have hnd3 := RatFunc.num_div_denom (x * y)
    have hd1 := RatFunc.denom_ne_zero x; have hd2 := RatFunc.denom_ne_zero y
    have hd3 := RatFunc.denom_ne_zero (x * y)
    have hn1 : x.num ≠ 0 := fun h0 => hx (by rw [← hnd1, h0, map_zero, zero_div])
    have hn2 : y.num ≠ 0 := fun h0 => hy (by rw [← hnd2, h0, map_zero, zero_div])
    have hn3 : (x * y).num ≠ 0 := fun h0 => (mul_ne_zero hx hy) (by rw [← hnd3, h0, map_zero, zero_div])
    have hd1_rf : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) x.denom ≠ 0 :=
      fun h => hd1 (hinj (by rw [map_zero]; exact h))
    have hd2_rf : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) y.denom ≠ 0 :=
      fun h => hd2 (hinj (by rw [map_zero]; exact h))
    have hd3_rf : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) (x * y).denom ≠ 0 :=
      fun h => hd3 (hinj (by rw [map_zero]; exact h))
    have hcross : (x * y).num * (x.denom * y.denom) = (x.num * y.num) * (x * y).denom := by
      apply hinj
      have : algebraMap _ (RatFunc (ZMod p)) (x * y).num /
          algebraMap _ (RatFunc (ZMod p)) (x * y).denom =
          algebraMap _ (RatFunc (ZMod p)) (x.num * y.num) /
          algebraMap _ (RatFunc (ZMod p)) (x.denom * y.denom) := by
        rw [hnd3, map_mul, map_mul, mul_div_mul_comm, hnd1, hnd2]
      rw [div_eq_div_iff hd3_rf (by rw [map_mul]; exact mul_ne_zero hd1_rf hd2_rf)] at this
      simpa [map_mul] using this
    have hdeg := congr_arg Polynomial.natDegree hcross
    rw [Polynomial.natDegree_mul hn3 (mul_ne_zero hd1 hd2),
      Polynomial.natDegree_mul hd1 hd2,
      Polynomial.natDegree_mul (mul_ne_zero hn1 hn2) hd3,
      Polynomial.natDegree_mul hn1 hn2] at hdeg
    omega
  val_add {x y} hx hy hxy := by
    have hinj := IsFractionRing.injective (Polynomial (ZMod p)) (RatFunc (ZMod p))
    have hnd1 := RatFunc.num_div_denom x
    have hnd2 := RatFunc.num_div_denom y
    have hnd3 := RatFunc.num_div_denom (x + y)
    have hd1 := RatFunc.denom_ne_zero x; have hd2 := RatFunc.denom_ne_zero y
    have hd3 := RatFunc.denom_ne_zero (x + y)
    have hn1 : x.num ≠ 0 := fun h0 => hx (by rw [← hnd1, h0, map_zero, zero_div])
    have hn2 : y.num ≠ 0 := fun h0 => hy (by rw [← hnd2, h0, map_zero, zero_div])
    have hn3 : (x + y).num ≠ 0 := fun h0 => hxy (by rw [← hnd3, h0, map_zero, zero_div])
    have hd1_rf : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) x.denom ≠ 0 :=
      fun h => hd1 (hinj (by rw [map_zero]; exact h))
    have hd2_rf : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) y.denom ≠ 0 :=
      fun h => hd2 (hinj (by rw [map_zero]; exact h))
    have hd3_rf : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) (x + y).denom ≠ 0 :=
      fun h => hd3 (hinj (by rw [map_zero]; exact h))
    have hcross : (x + y).num * (x.denom * y.denom) =
        (x.num * y.denom + y.num * x.denom) * (x + y).denom := by
      apply hinj
      have : algebraMap _ (RatFunc (ZMod p)) (x + y).num /
          algebraMap _ (RatFunc (ZMod p)) (x + y).denom =
          algebraMap _ (RatFunc (ZMod p)) (x.num * y.denom + y.num * x.denom) /
          algebraMap _ (RatFunc (ZMod p)) (x.denom * y.denom) := by
        calc algebraMap _ (RatFunc (ZMod p)) (x + y).num /
                algebraMap _ (RatFunc (ZMod p)) (x + y).denom
            = x + y := hnd3
          _ = algebraMap _ (RatFunc (ZMod p)) x.num / algebraMap _ (RatFunc (ZMod p)) x.denom +
              algebraMap _ (RatFunc (ZMod p)) y.num / algebraMap _ (RatFunc (ZMod p)) y.denom := by
              rw [hnd1, hnd2]
          _ = algebraMap _ (RatFunc (ZMod p)) (x.num * y.denom + y.num * x.denom) /
              algebraMap _ (RatFunc (ZMod p)) (x.denom * y.denom) := by
              simp only [map_add, map_mul]
              field_simp [hd1_rf, hd2_rf]
      rw [div_eq_div_iff hd3_rf (by rw [map_mul]; exact mul_ne_zero hd1_rf hd2_rf)] at this
      simpa [map_mul] using this
    have hsum_ne : x.num * y.denom + y.num * x.denom ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at hcross
      exact mul_ne_zero hn3 (mul_ne_zero hd1 hd2) hcross
    have hdeg := congr_arg Polynomial.natDegree hcross
    rw [Polynomial.natDegree_mul hn3 (mul_ne_zero hd1 hd2),
      Polynomial.natDegree_mul hd1 hd2,
      Polynomial.natDegree_mul hsum_ne hd3] at hdeg
    have hle := Polynomial.natDegree_add_le (x.num * y.denom) (y.num * x.denom)
    rw [Polynomial.natDegree_mul hn1 hd2, Polynomial.natDegree_mul hn2 hd1] at hle
    omega

lemma vInf_div {u v : Polynomial (ZMod p)} (hp8 : p % 8 = 1) (hu : u ≠ 0) (hv : v ≠ 0) :
    (vInf p hp8).val (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) u /
      algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) v) =
      (v.natDegree : ℤ) - (u.natDegree : ℤ) := by
  set r : RatFunc (ZMod p) := algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) u /
    algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) v
  have hinj := IsFractionRing.injective (Polynomial (ZMod p)) (RatFunc (ZMod p))
  have hnd := RatFunc.num_div_denom r
  have hd := RatFunc.denom_ne_zero r
  have hv_rf : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) v ≠ 0 :=
    fun h => hv (hinj (by rw [map_zero]; exact h))
  have hd_rf : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) r.denom ≠ 0 :=
    fun h => hd (hinj (by rw [map_zero]; exact h))
  have hcross : r.num * v = u * r.denom := by
    apply hinj
    rw [map_mul, map_mul]
    exact (div_eq_div_iff hd_rf hv_rf).mp hnd
  have hn : r.num ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hcross
    exact mul_ne_zero hu hd hcross.symm
  have hdeg := congr_arg Polynomial.natDegree hcross
  rw [Polynomial.natDegree_mul hn hv, Polynomial.natDegree_mul hu hd] at hdeg
  change (r.denom.natDegree : ℤ) - (r.num.natDegree : ℤ) = (v.natDegree : ℤ) - (u.natDegree : ℤ)
  omega

/-- The subgroup `E_0` of points on `Ef p` with `P = 0` or `v_∞(xNorm P) < 0`. -/
noncomputable def E0Subgroup (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 1) :
    AddSubgroup (Ef p).toAffine.Point where
  carrier := {P | P = 0 ∨ (xNorm (fRat p) P ≠ 0 ∧ (vInf p hp8).val (xNorm (fRat p) P) < 0)}
  zero_mem' := Or.inl rfl
  neg_mem' := by
    intro P hP
    rcases hP with rfl | hP'
    · left; simp
    · right
      cases P with
      | zero => exact absurd rfl hP'.1
      | some X Y h =>
        change xNorm (fRat p) (-(WeierstrassCurve.Affine.Point.some X Y h)) ≠ 0 ∧ _
        rw [eparam_neg_some (ratFunc_two_ne_zero hp8) fRat_ne_zero]
        exact hP'
  add_mem' := by
    intro P Q hP hQ
    exact (vInf p hp8).neg_val_add_closed (c := fRat p) fRat_ne_zero (ratFunc_two_ne_zero hp8) hP hQ

/-- On `E_0`, height `0` implies the point is `0`! -/
lemma eq_zero_of_mem_E0_of_hPt_zero (hp8 : p % 8 = 1) {P : (Ef p).toAffine.Point}
    (hmem : P ∈ E0Subgroup p hp8) (hh : hPt p P = 0) : P = 0 := by
  rcases hmem with rfl | ⟨_, hlt⟩
  · rfl
  · cases P with
    | zero => rfl
    | some X Y h =>
      change max (X / fRat p).num.natDegree (X / fRat p).denom.natDegree = 0 at hh
      change ((X / fRat p).denom.natDegree : ℤ) - ((X / fRat p).num.natDegree : ℤ) < 0 at hlt
      omega

end HeightAndCurve

/-! ### Part 3: Frobenius heights and the endomorphism identity `a • P_id = ± ι(P_π - P_id)` -/

section FrobeniusIdentity

open Polynomial
open Classical

variable {p a : ℕ} [Fact p.Prime]

private lemma isCoprime_X_sub_C {L : Type*} [Field L] {r1 r2 : L} (h : r1 ≠ r2) :
    IsCoprime (Polynomial.X - Polynomial.C r1) (Polynomial.X - Polynomial.C r2) := by
  have hne : r2 - r1 ≠ 0 := sub_ne_zero.mpr h.symm
  refine ⟨Polynomial.C (r2 - r1)⁻¹, -Polynomial.C (r2 - r1)⁻¹, ?_⟩
  calc Polynomial.C (r2 - r1)⁻¹ * (Polynomial.X - Polynomial.C r1) +
        -Polynomial.C (r2 - r1)⁻¹ * (Polynomial.X - Polynomial.C r2)
      = Polynomial.C (r2 - r1)⁻¹ * (Polynomial.C r2 - Polynomial.C r1) := by ring
    _ = Polynomial.C (r2 - r1)⁻¹ * Polynomial.C (r2 - r1) := by rw [← map_sub]
    _ = Polynomial.C ((r2 - r1)⁻¹ * (r2 - r1)) := by rw [← map_mul]
    _ = 1 := by rw [inv_mul_cancel₀ hne, map_one]

private lemma natDegree_gcd_mul_of_coprime {L : Type*} [Field L] [DecidableEq L]
    {A P Q : Polynomial L} (hP : P ≠ 0) (hQ : Q ≠ 0) (hcop : IsCoprime P Q) :
    (EuclideanDomain.gcd A (P * Q)).natDegree =
      (EuclideanDomain.gcd A P).natDegree + (EuclideanDomain.gcd A Q).natDegree := by
  set d := EuclideanDomain.gcd A (P * Q)
  set d1 := EuclideanDomain.gcd A P
  set d2 := EuclideanDomain.gcd A Q
  have hd_A : d ∣ A := EuclideanDomain.gcd_dvd_left A (P * Q)
  have hd_PQ : d ∣ P * Q := EuclideanDomain.gcd_dvd_right A (P * Q)
  have hd1_A : d1 ∣ A := EuclideanDomain.gcd_dvd_left A P
  have hd1_P : d1 ∣ P := EuclideanDomain.gcd_dvd_right A P
  have hd2_A : d2 ∣ A := EuclideanDomain.gcd_dvd_left A Q
  have hd2_Q : d2 ∣ Q := EuclideanDomain.gcd_dvd_right A Q
  have hd_ne : d ≠ 0 := fun h0 => mul_ne_zero hP hQ (by rwa [h0, zero_dvd_iff] at hd_PQ)
  have hd1_ne : d1 ≠ 0 := fun h0 => hP (by rwa [h0, zero_dvd_iff] at hd1_P)
  have hd2_ne : d2 ≠ 0 := fun h0 => hQ (by rwa [h0, zero_dvd_iff] at hd2_Q)
  have hcop12 : IsCoprime d1 d2 := by
    rcases hcop with ⟨s, t, hst⟩
    rcases hd1_P with ⟨p', hp'⟩
    rcases hd2_Q with ⟨q', hq'⟩
    refine ⟨s * p', t * q', ?_⟩
    calc s * p' * d1 + t * q' * d2 = s * (d1 * p') + t * (d2 * q') := by ring
      _ = s * P + t * Q := by rw [← hp', ← hq']
      _ = 1 := hst
  have h12_dvd_d : d1 * d2 ∣ d :=
    EuclideanDomain.dvd_gcd (hcop12.mul_dvd hd1_A hd2_A) (mul_dvd_mul hd1_P hd2_Q)
  have hd_dvd_12 : d ∣ d1 * d2 := by
    set g1 := EuclideanDomain.gcd d P
    have hg1_d : g1 ∣ d := EuclideanDomain.gcd_dvd_left d P
    have hg1_P : g1 ∣ P := EuclideanDomain.gcd_dvd_right d P
    have hg1_ne : g1 ≠ 0 := fun h0 => hP (by rwa [h0, zero_dvd_iff] at hg1_P)
    rcases hg1_d with ⟨d', hd'⟩
    rcases hg1_P with ⟨P', hP'⟩
    have hcop_dP : IsCoprime d' P' := by
      refine ⟨EuclideanDomain.gcdA d P, EuclideanDomain.gcdB d P, ?_⟩
      have hbez : g1 = d * EuclideanDomain.gcdA d P + P * EuclideanDomain.gcdB d P :=
        EuclideanDomain.gcd_eq_gcd_ab d P
      apply mul_left_cancel₀ hg1_ne
      calc g1 * (EuclideanDomain.gcdA d P * d' + EuclideanDomain.gcdB d P * P')
          = (g1 * d') * EuclideanDomain.gcdA d P + (g1 * P') * EuclideanDomain.gcdB d P := by ring
        _ = d * EuclideanDomain.gcdA d P + P * EuclideanDomain.gcdB d P := by rw [← hd', ← hP']
        _ = g1 := hbez.symm
        _ = g1 * 1 := (mul_one g1).symm
    have hd'_dvd_PQ : d' ∣ P' * Q := by
      rcases hd_PQ with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      apply mul_left_cancel₀ hg1_ne
      calc g1 * (P' * Q) = (g1 * P') * Q := by ring
        _ = P * Q := by rw [← hP']
        _ = d * k := hk
        _ = (g1 * d') * k := by rw [hd']
        _ = g1 * (d' * k) := by ring
    have hd'_dvd_Q : d' ∣ Q := hcop_dP.dvd_of_dvd_mul_left hd'_dvd_PQ
    have hd'_dvd_A : d' ∣ A := dvd_trans ⟨g1, by rw [hd', mul_comm]⟩ hd_A
    have hg1_dvd_d1 : g1 ∣ d1 := EuclideanDomain.dvd_gcd (dvd_trans ⟨d', hd'⟩ hd_A) ⟨P', hP'⟩
    have hd'_dvd_d2 : d' ∣ d2 := EuclideanDomain.dvd_gcd hd'_dvd_A hd'_dvd_Q
    rw [hd']
    exact mul_dvd_mul hg1_dvd_d1 hd'_dvd_d2
  have hdeg_eq : d.natDegree = (d1 * d2).natDegree :=
    le_antisymm (Polynomial.natDegree_le_of_dvd hd_dvd_12 (mul_ne_zero hd1_ne hd2_ne))
      (Polynomial.natDegree_le_of_dvd h12_dvd_d hd_ne)
  rw [hdeg_eq, Polynomial.natDegree_mul hd1_ne hd2_ne]

private lemma prime_X_sub_C' {L : Type*} [Field L] (r : L) :
    Prime (Polynomial.X - Polynomial.C r) := by
  have hirr : Irreducible (Polynomial.X - Polynomial.C r) :=
    Polynomial.irreducible_X_sub_C r
  exact UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr

private lemma natDegree_gcd_sq_linear {L : Type*} [Field L] [DecidableEq L]
    (A : Polynomial L) (r : L) :
    (EuclideanDomain.gcd A ((Polynomial.X - Polynomial.C r) ^ 2)).natDegree =
      if (Polynomial.X - Polynomial.C r) ^ 2 ∣ A then 2
      else if (Polynomial.X - Polynomial.C r) ∣ A then 1 else 0 := by
  set q := Polynomial.X - Polynomial.C r
  have hq_deg : q.natDegree = 1 := Polynomial.natDegree_X_sub_C r
  have hq_ne : q ≠ 0 := Polynomial.X_sub_C_ne_zero r
  have hq2_ne : q ^ 2 ≠ 0 := pow_ne_zero 2 hq_ne
  have hq2_deg : (q ^ 2).natDegree = 2 := by
    rw [Polynomial.natDegree_pow, hq_deg]
  set d := EuclideanDomain.gcd A (q ^ 2)
  have hd_A : d ∣ A := EuclideanDomain.gcd_dvd_left A (q ^ 2)
  have hd_q2 : d ∣ q ^ 2 := EuclideanDomain.gcd_dvd_right A (q ^ 2)
  have hd_ne : d ≠ 0 := fun h0 => hq2_ne (by rwa [h0, zero_dvd_iff] at hd_q2)
  have hd_le : d.natDegree ≤ 2 := hq2_deg ▸ Polynomial.natDegree_le_of_dvd hd_q2 hq2_ne
  by_cases h2 : q ^ 2 ∣ A
  · rw [if_pos h2]
    have hq2_d : q ^ 2 ∣ d := EuclideanDomain.dvd_gcd h2 (dvd_refl _)
    have hge : 2 ≤ d.natDegree := hq2_deg ▸ Polynomial.natDegree_le_of_dvd hq2_d hd_ne
    omega
  · rw [if_neg h2]
    by_cases h1 : q ∣ A
    · rw [if_pos h1]
      have hq_d : q ∣ d := EuclideanDomain.dvd_gcd h1 (dvd_pow_self q (by decide))
      have hge : 1 ≤ d.natDegree := hq_deg ▸ Polynomial.natDegree_le_of_dvd hq_d hd_ne
      have hne2 : d.natDegree ≠ 2 := by
        intro heq2
        rcases hd_q2 with ⟨u, hu⟩
        have hu_ne : u ≠ 0 := fun h0 => hq2_ne (by rw [hu, h0, mul_zero])
        have hdeg_sum := congr_arg Polynomial.natDegree hu
        rw [hq2_deg, Polynomial.natDegree_mul hd_ne hu_ne, heq2] at hdeg_sum
        have hu0 : u.natDegree = 0 := by omega
        have hu_unit : IsUnit u := Polynomial.isUnit_iff_degree_eq_zero.mpr
          (by rw [Polynomial.degree_eq_natDegree hu_ne, hu0]; rfl)
        rcases hu_unit.exists_right_inv with ⟨v, hv⟩
        have hq2_dvd_d : q ^ 2 ∣ d := ⟨v, by rw [hu, mul_assoc, hv, mul_one]⟩
        exact h2 (dvd_trans hq2_dvd_d hd_A)
      omega
    · rw [if_neg h1]
      by_contra hne0
      have hd_nu : ¬ IsUnit d := fun hu => hne0 (Polynomial.natDegree_eq_zero_of_isUnit hu)
      obtain ⟨w, hw_ir, hw_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hd_nu hd_ne
      have hw_prime : Prime w := UniqueFactorizationMonoid.irreducible_iff_prime.mp hw_ir
      have hw_q2 : w ∣ q ^ 2 := dvd_trans hw_dvd hd_q2
      have hw_q : w ∣ q := hw_prime.dvd_of_dvd_pow hw_q2
      have hq_ir : Irreducible q := Polynomial.irreducible_X_sub_C r
      rcases hw_q with ⟨u, hu⟩
      have hu_unit : IsUnit u := (hq_ir.isUnit_or_isUnit hu).resolve_left hw_ir.not_isUnit
      rcases hu_unit.exists_right_inv with ⟨v, hv⟩
      have hq_w : q ∣ w := ⟨v, by rw [hu, mul_assoc, hv, mul_one]⟩
      exact h1 (dvd_trans (dvd_trans hq_w hw_dvd) hd_A)

private lemma natDegree_gcd_prod_sq_linear {L : Type*} [Field L] [DecidableEq L]
    (S : Finset L) (A : Polynomial L) :
    (EuclideanDomain.gcd A (∏ r ∈ S, (Polynomial.X - Polynomial.C r) ^ 2)).natDegree =
      ∑ r ∈ S, (if (Polynomial.X - Polynomial.C r) ^ 2 ∣ A then 2
                else if (Polynomial.X - Polynomial.C r) ∣ A then 1 else 0) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    have hd : EuclideanDomain.gcd A (1 : Polynomial L) ∣ 1 := EuclideanDomain.gcd_dvd_right A 1
    exact Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hd)
  | insert r s hr ih =>
    rw [Finset.prod_insert hr, Finset.sum_insert hr]
    have hQ_ne : (Polynomial.X - Polynomial.C r) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero r)
    have hP_ne : (∏ x ∈ s, (Polynomial.X - Polynomial.C x) ^ 2) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun x _ => pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero x)
    have hcop : IsCoprime ((Polynomial.X - Polynomial.C r) ^ 2)
        (∏ x ∈ s, (Polynomial.X - Polynomial.C x) ^ 2) :=
      IsCoprime.prod_right fun x hx =>
        (isCoprime_X_sub_C (r1 := r) (r2 := x) (fun h => hr (h ▸ hx))).pow
    rw [natDegree_gcd_mul_of_coprime hQ_ne hP_ne hcop, natDegree_gcd_sq_linear A r, ih]

private lemma natDegree_gcd_map {F L : Type*} [Field F] [Field L] [DecidableEq F] [DecidableEq L]
    (φ : F →+* L) (A B : Polynomial F) (hB : B ≠ 0) :
    (EuclideanDomain.gcd (A.map φ) (B.map φ)).natDegree = (EuclideanDomain.gcd A B).natDegree := by
  set g := EuclideanDomain.gcd A B
  have hg_A : g ∣ A := EuclideanDomain.gcd_dvd_left A B
  have hg_B : g ∣ B := EuclideanDomain.gcd_dvd_right A B
  have hg_ne : g ≠ 0 := fun h0 => hB (by rwa [h0, zero_dvd_iff] at hg_B)
  have hB_map : B.map φ ≠ 0 := by
    intro h0
    have := Polynomial.map_injective φ φ.injective (by simpa using h0 : B.map φ = (0 : Polynomial F).map φ)
    exact hB this
  set g' := EuclideanDomain.gcd (A.map φ) (B.map φ)
  have hg'_A : g' ∣ A.map φ := EuclideanDomain.gcd_dvd_left _ _
  have hg'_B : g' ∣ B.map φ := EuclideanDomain.gcd_dvd_right _ _
  have hg'_ne : g' ≠ 0 := fun h0 => hB_map (by rwa [h0, zero_dvd_iff] at hg'_B)
  have h1 : g.map φ ∣ g' :=
    EuclideanDomain.dvd_gcd (Polynomial.map_dvd φ hg_A) (Polynomial.map_dvd φ hg_B)
  have h2 : g' ∣ g.map φ := by
    have hbez : g = A * EuclideanDomain.gcdA A B + B * EuclideanDomain.gcdB A B :=
      EuclideanDomain.gcd_eq_gcd_ab A B
    have hbez_map : g.map φ = A.map φ * (EuclideanDomain.gcdA A B).map φ +
        B.map φ * (EuclideanDomain.gcdB A B).map φ := by
      rw [hbez, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul]
    rw [hbez_map]
    exact dvd_add (dvd_mul_of_dvd_left hg'_A _) (dvd_mul_of_dvd_left hg'_B _)
  have hdeg : g'.natDegree = (g.map φ).natDegree :=
    le_antisymm (Polynomial.natDegree_le_of_dvd h2 (by
      intro h0
      exact hg_ne (Polynomial.map_injective φ φ.injective (by simpa using h0 : g.map φ = (0 : Polynomial F).map φ))))
      (Polynomial.natDegree_le_of_dvd h1 hg'_ne)
  rw [hdeg, Polynomial.natDegree_map_eq_of_injective φ.injective]

private lemma monic_eq_prod_linear {L : Type*} [Field L] [DecidableEq L]
    (S : Finset L) (P : Polynomial L) (hmon : P.Monic) (hdeg : P.natDegree = S.card)
    (hroot : ∀ r ∈ S, P.eval r = 0) :
    P = ∏ r ∈ S, (Polynomial.X - Polynomial.C r) := by
  have hdvd : (∏ r ∈ S, (Polynomial.X - Polynomial.C r)) ∣ P := by
    clear hmon hdeg
    induction S using Finset.induction_on with
    | empty => simp
    | insert r s hr ih =>
      rw [Finset.prod_insert hr]
      have hcop : IsCoprime (Polynomial.X - Polynomial.C r)
          (∏ x ∈ s, (Polynomial.X - Polynomial.C x)) :=
        IsCoprime.prod_right fun x hx =>
          isCoprime_X_sub_C (r1 := r) (r2 := x) (fun h => hr (h ▸ hx))
      have hr_dvd : (Polynomial.X - Polynomial.C r) ∣ P :=
        Polynomial.dvd_iff_isRoot.mpr (hroot r (Finset.mem_insert_self r s))
      have hs_dvd : (∏ x ∈ s, (Polynomial.X - Polynomial.C x)) ∣ P :=
        ih (fun x hx => hroot x (Finset.mem_insert_of_mem hx))
      exact hcop.mul_dvd hr_dvd hs_dvd
  set Q := ∏ r ∈ S, (Polynomial.X - Polynomial.C r)
  have hQ_mon : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun r _ => Polynomial.monic_X_sub_C r
  have hQ_deg : Q.natDegree = S.card := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun r _ => Polynomial.monic_X_sub_C r]
    simp
  rcases hdvd with ⟨u, hu⟩
  have hQ_ne : Q ≠ 0 := hQ_mon.ne_zero
  have hu_ne : u ≠ 0 := fun h0 => hmon.ne_zero (by rw [hu, h0, mul_zero])
  have hu_deg : u.natDegree = 0 := by
    have := congr_arg Polynomial.natDegree hu
    rw [hdeg, Polynomial.natDegree_mul hQ_ne hu_ne, hQ_deg] at this
    omega
  have hu_mon : u.Monic := by
    have hl := congr_arg Polynomial.leadingCoeff hu
    rw [hmon.leadingCoeff, Polynomial.leadingCoeff_mul, hQ_mon.leadingCoeff, one_mul] at hl
    exact hl.symm
  have hu1 : u = 1 := Polynomial.eq_one_of_monic_natDegree_zero hu_mon hu_deg
  rw [hu, hu1, mul_one]

/-- Helper for `min 2` multiplicity of `H = f * (f^k + c)^2` at a root `r` of `f` vs non-root. -/
private lemma dvd_sq_linear_shift {L : Type*} [Field L] {A H D : Polynomial L} {r : L}
    (hD : (Polynomial.X - Polynomial.C r) ^ 2 ∣ D) (hsub : A = H - D) :
    ((Polynomial.X - Polynomial.C r) ^ 2 ∣ A ↔ (Polynomial.X - Polynomial.C r) ^ 2 ∣ H) ∧
    ((Polynomial.X - Polynomial.C r) ∣ A ↔ (Polynomial.X - Polynomial.C r) ∣ H) := by
  have hD1 : (Polynomial.X - Polynomial.C r) ∣ D :=
    dvd_trans (dvd_pow_self _ (by decide)) hD
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have : H = A + D := by rw [hsub]; ring
    rw [this]; exact dvd_add h hD
  · rw [hsub]; exact dvd_sub h hD
  · have : H = A + D := by rw [hsub]; ring
    rw [this]; exact dvd_add h hD1
  · rw [hsub]; exact dvd_sub h hD1

/-- The polynomial `X` in `RatFunc (ZMod p)`. -/
noncomputable def tRat (p : ℕ) [Fact p.Prime] : RatFunc (ZMod p) :=
  algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) Polynomial.X

lemma fRat_eq_tRat : fRat p = (tRat p) ^ 3 - tRat p := by
  simp [fRat, fPoly, tRat]

lemma tRat_ne_zero : tRat p ≠ 0 := by
  intro h
  have h0 : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) Polynomial.X =
      algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) 0 := by
    rw [map_zero]; exact h
  exact Polynomial.X_ne_zero (IsFractionRing.injective (Polynomial (ZMod p)) (RatFunc (ZMod p)) h0)

/-- `i_p = (a : ZMod p)` satisfies `i_p ^ 2 = -1`. -/
lemma iP_sq (hpa : p = a ^ 2 + 1) : ((a : ZMod p)) ^ 2 = -1 := by
  have h0 : ((a ^ 2 + 1 : ℕ) : ZMod p) = 0 := by
    rw [← hpa, ZMod.natCast_self]
  push_cast at h0
  linear_combination h0

lemma iP_ne_zero (hpa : p = a ^ 2 + 1) : ((a : ZMod p)) ≠ 0 := by
  intro h
  have hsq := iP_sq (p := p) hpa
  rw [h, zero_pow (by decide)] at hsq
  exact zero_ne_one (by linear_combination -hsq : (0 : ZMod p) = 1)

noncomputable def iRat (p a : ℕ) [Fact p.Prime] : RatFunc (ZMod p) :=
  algebraMap (ZMod p) (RatFunc (ZMod p)) (a : ZMod p)

lemma iRat_sq (hpa : p = a ^ 2 + 1) : (iRat p a) ^ 2 = -1 := by
  unfold iRat
  rw [← map_pow, iP_sq hpa, map_neg, map_one]

lemma iRat_ne_zero (hpa : p = a ^ 2 + 1) : iRat p a ≠ 0 := by
  intro h
  have hsq := iRat_sq (p := p) hpa
  rw [h, zero_pow (by decide)] at hsq
  exact zero_ne_one (by linear_combination -hsq : (0 : RatFunc (ZMod p)) = 1)

lemma algebraMap_C_eq (c : ZMod p) :
    algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) (Polynomial.C c) =
      algebraMap (ZMod p) (RatFunc (ZMod p)) c :=
  (IsScalarTower.algebraMap_apply (ZMod p) (Polynomial (ZMod p)) (RatFunc (ZMod p)) c).symm

private lemma P_id_ns (hp8 : p % 8 = 1) :
    (Ef p).toAffine.Nonsingular (fRat p * tRat p) ((fRat p) ^ 2) :=
  eparam_nonsingular (ratFunc_two_ne_zero hp8) fRat_ne_zero (by
    have hf := fRat_eq_tRat (p := p)
    linear_combination (fRat p) ^ 3 * hf)

/-- Generic point `P_id = (f * t, f^2)` on `Ef p`. -/
noncomputable def P_id (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 1) : (Ef p).toAffine.Point :=
  WeierstrassCurve.Affine.Point.some (fRat p * tRat p) ((fRat p) ^ 2) (P_id_ns hp8)

private lemma P_i_ns (hp8 : p % 8 = 1) (hpa : p = a ^ 2 + 1) :
    (Ef p).toAffine.Nonsingular (-(fRat p * tRat p)) (iRat p a * (fRat p) ^ 2) :=
  eparam_nonsingular (ratFunc_two_ne_zero hp8) fRat_ne_zero (by
    have hf := fRat_eq_tRat (p := p)
    have hi := iRat_sq (p := p) hpa
    linear_combination (fRat p) ^ 4 * hi - (fRat p) ^ 3 * hf)

/-- CM point `P_i = (-f * t, i * f^2)` on `Ef p`. -/
noncomputable def P_i (p a : ℕ) [Fact p.Prime] (hp8 : p % 8 = 1) (hpa : p = a ^ 2 + 1) :
    (Ef p).toAffine.Point :=
  WeierstrassCurve.Affine.Point.some (-(fRat p * tRat p)) (iRat p a * (fRat p) ^ 2)
    (P_i_ns hp8 hpa)

lemma fPoly_pow_p (hp8 : p % 8 = 1) :
    (fPoly p) ^ p = Polynomial.X ^ (3 * p) - Polynomial.X ^ p := by
  have hp : p.Prime := Fact.out
  have hodd : Odd p := by
    refine ⟨p / 2, by omega⟩
  have hsub : (Polynomial.X ^ 3 - Polynomial.X : Polynomial (ZMod p)) ^ p =
      (Polynomial.X ^ 3 + (-Polynomial.X : Polynomial (ZMod p))) ^ p := by rw [sub_eq_add_neg]
  change (Polynomial.X ^ 3 - Polynomial.X : Polynomial (ZMod p)) ^ p = _
  rw [hsub, add_pow_char, hodd.neg_pow, ← pow_mul, sub_eq_add_neg]

private lemma P_pi_ns (hp8 : p % 8 = 1) :
    (Ef p).toAffine.Nonsingular (fRat p * (tRat p) ^ p)
      ((fRat p) ^ 2 * (fRat p) ^ ((p - 1) / 2)) :=
  eparam_nonsingular (ratFunc_two_ne_zero hp8) fRat_ne_zero (by
    have hfp : (fRat p) ^ p = (tRat p) ^ (3 * p) - (tRat p) ^ p := by
      unfold fRat tRat
      rw [← map_pow, fPoly_pow_p hp8, map_sub, map_pow, map_pow]
    have hexp : 2 * ((p - 1) / 2) = p - 1 := by omega
    have hsq : ((fRat p) ^ 2 * (fRat p) ^ ((p - 1) / 2)) ^ 2 = (fRat p) ^ 3 * (fRat p) ^ p := by
      calc ((fRat p) ^ 2 * (fRat p) ^ ((p - 1) / 2)) ^ 2
          = (fRat p) ^ 4 * ((fRat p) ^ ((p - 1) / 2)) ^ 2 := by ring
        _ = (fRat p) ^ 4 * (fRat p) ^ (2 * ((p - 1) / 2)) := by rw [← pow_mul, mul_comm 2]
        _ = (fRat p) ^ 4 * (fRat p) ^ (p - 1) := by rw [hexp]
        _ = (fRat p) ^ 3 * ((fRat p) * (fRat p) ^ (p - 1)) := by ring
        _ = (fRat p) ^ 3 * (fRat p) ^ p := by
            congr 1
            rw [← pow_succ', Nat.sub_add_cancel (by have := (Fact.out : p.Prime).pos; omega)]
    rw [hsq, hfp]
    have h3p : ((tRat p) ^ p) ^ 3 = (tRat p) ^ (3 * p) := by rw [← pow_mul, mul_comm]
    rw [mul_pow, h3p]; ring)

/-- Frobenius point `P_π = (f * t^p, f^2 * f^((p-1)/2))` on `Ef p`. -/
noncomputable def P_pi (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 1) : (Ef p).toAffine.Point :=
  WeierstrassCurve.Affine.Point.some (fRat p * (tRat p) ^ p)
    ((fRat p) ^ 2 * (fRat p) ^ ((p - 1) / 2)) (P_pi_ns hp8)

lemma P_id_mem_E0 (hp8 : p % 8 = 1) : P_id p hp8 ∈ E0Subgroup p hp8 := by
  right
  have hx : xNorm (fRat p) (P_id p hp8) = tRat p := by
    dsimp only [P_id, xNorm]
    exact mul_div_cancel_left₀ (tRat p) fRat_ne_zero
  rw [hx]
  refine ⟨tRat_ne_zero, ?_⟩
  have h1 : tRat p = algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) Polynomial.X /
      algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) 1 := by rw [tRat, map_one, div_one]
  rw [h1, vInf_div hp8 Polynomial.X_ne_zero one_ne_zero]
  simp

lemma P_i_mem_E0 (hp8 : p % 8 = 1) (hpa : p = a ^ 2 + 1) : P_i p a hp8 hpa ∈ E0Subgroup p hp8 := by
  right
  have hx : xNorm (fRat p) (P_i p a hp8 hpa) = -tRat p := by
    dsimp only [P_i, xNorm]
    rw [neg_div, mul_div_cancel_left₀ (tRat p) fRat_ne_zero]
  rw [hx]
  refine ⟨neg_ne_zero.mpr tRat_ne_zero, ?_⟩
  rw [(vInf p hp8).val_neg]
  have h1 : tRat p = algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) Polynomial.X /
      algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) 1 := by rw [tRat, map_one, div_one]
  rw [h1, vInf_div hp8 Polynomial.X_ne_zero one_ne_zero]
  simp

lemma P_pi_mem_E0 (hp8 : p % 8 = 1) : P_pi p hp8 ∈ E0Subgroup p hp8 := by
  right
  have hx : xNorm (fRat p) (P_pi p hp8) = (tRat p) ^ p := by
    dsimp only [P_pi, xNorm]
    exact mul_div_cancel_left₀ ((tRat p) ^ p) fRat_ne_zero
  rw [hx]
  refine ⟨pow_ne_zero p tRat_ne_zero, ?_⟩
  have h1 : (tRat p) ^ p = algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) (Polynomial.X ^ p) /
      algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) 1 := by
    rw [tRat, map_pow, map_one, div_one]
  rw [h1, vInf_div hp8 (pow_ne_zero p Polynomial.X_ne_zero) one_ne_zero]
  have hp : p.Prime := Fact.out
  have hp_pos := hp.pos
  simp only [Polynomial.natDegree_one, Polynomial.natDegree_X_pow]
  omega

lemma hPt_P_id (hp8 : p % 8 = 1) : hPt p (P_id p hp8) = 1 := by
  change hRat (fRat p * tRat p / fRat p) = 1
  rw [mul_div_cancel_left₀ _ fRat_ne_zero]
  have h1 : tRat p = algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) Polynomial.X /
      algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) 1 := by rw [tRat, map_one, div_one]
  rw [h1, hRat_div_of_coprime one_ne_zero isCoprime_one_right]
  simp

lemma hPt_P_i (hp8 : p % 8 = 1) (hpa : p = a ^ 2 + 1) : hPt p (P_i p a hp8 hpa) = 1 := by
  change hRat (-(fRat p * tRat p) / fRat p) = 1
  rw [neg_div, mul_div_cancel_left₀ _ fRat_ne_zero]
  have h1 : -tRat p = algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) (-Polynomial.X) /
      algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) 1 := by
    rw [tRat, map_neg, map_one, div_one]
  rw [h1, hRat_div_of_coprime one_ne_zero isCoprime_one_right]
  simp

lemma hPt_P_pi (hp8 : p % 8 = 1) : hPt p (P_pi p hp8) = p := by
  change hRat (fRat p * (tRat p) ^ p / fRat p) = p
  rw [mul_div_cancel_left₀ _ fRat_ne_zero]
  have h1 : (tRat p) ^ p = algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) (Polynomial.X ^ p) /
      algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) 1 := by
    rw [tRat, map_pow, map_one, div_one]
  rw [h1, hRat_div_of_coprime one_ne_zero isCoprime_one_right]
  simp

lemma hPt_P_id_add_P_i (hp8 : p % 8 = 1) (hpa : p = a ^ 2 + 1) :
    hPt p (P_id p hp8 + P_i p a hp8 hpa) = 2 := by
  have h2F := zmod_two_ne_zero (p := p) hp8
  have h2K := ratFunc_two_ne_zero (p := p) hp8
  have hxne : fRat p * tRat p ≠ -(fRat p * tRat p) := by
    intro h
    have : (2 : RatFunc (ZMod p)) * (fRat p * tRat p) = 0 := by linear_combination h
    exact (mul_eq_zero.mp this).elim h2K (mul_ne_zero fRat_ne_zero tRat_ne_zero)
  obtain ⟨h3, hadd⟩ := eparam_add_of_X_ne h2K fRat_ne_zero (P_id_ns hp8) (P_i_ns hp8 hpa) hxne
  have hadd' : P_id p hp8 + P_i p a hp8 hpa = WeierstrassCurve.Affine.Point.some _ _ h3 := hadd
  rw [hadd']
  set L := ((fRat p) ^ 2 - iRat p a * (fRat p) ^ 2) / (fRat p * tRat p - -(fRat p * tRat p))
  change hRat ((L ^ 2 - fRat p * tRat p - -(fRat p * tRat p)) / fRat p) = 2
  set U : Polynomial (ZMod p) := Polynomial.C (-(a : ZMod p)) * (Polynomial.X ^ 2 - 1)
  set V : Polynomial (ZMod p) := Polynomial.C (2 : ZMod p) * Polynomial.X
  have hrat_eq : (L ^ 2 - fRat p * tRat p - -(fRat p * tRat p)) / fRat p =
      algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) U /
      algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) V := by
    have hL : L = fRat p * (1 - iRat p a) / (2 * tRat p) := by
      simp only [L]
      have hden : fRat p * tRat p - -(fRat p * tRat p) = 2 * fRat p * tRat p := by ring
      rw [hden]
      field_simp [fRat_ne_zero, tRat_ne_zero, h2K]
    have hi2 := iRat_sq (p := p) hpa
    have hf := fRat_eq_tRat (p := p)
    have h1mi : (1 - iRat p a) ^ 2 = -2 * iRat p a := by linear_combination hi2
    have hL2 : (L ^ 2 - fRat p * tRat p - -(fRat p * tRat p)) / fRat p =
        (-iRat p a * ((tRat p) ^ 2 - 1)) / (2 * tRat p) := by
      have hsub0 : L ^ 2 - fRat p * tRat p - -(fRat p * tRat p) = L ^ 2 := by ring
      rw [hsub0, hL, div_pow, mul_pow, h1mi]
      have hf' : fRat p = tRat p * ((tRat p) ^ 2 - 1) := by rw [hf]; ring
      have h4K : (4 : RatFunc (ZMod p)) ≠ 0 := by
        rw [show (4 : RatFunc (ZMod p)) = 2 * 2 by ring]; exact mul_ne_zero h2K h2K
      have hstep : (fRat p) ^ 2 * (-2 * iRat p a) / (2 * tRat p) ^ 2 / fRat p =
          fRat p * (-2 * iRat p a) / (4 * (tRat p) ^ 2) := by
        rw [div_div, div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 (mul_ne_zero h2K tRat_ne_zero)) fRat_ne_zero)
          (mul_ne_zero h4K (pow_ne_zero 2 tRat_ne_zero))]
        ring
      rw [hstep, hf']
      rw [div_eq_div_iff (mul_ne_zero h4K (pow_ne_zero 2 tRat_ne_zero)) (mul_ne_zero h2K tRat_ne_zero)]
      ring
    rw [hL2]
    have hU : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) U =
        -iRat p a * ((tRat p) ^ 2 - 1) := by
      simp only [U, map_mul, map_sub, map_pow, map_one, map_neg, algebraMap_C_eq, iRat, tRat]
    have hV : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) V = 2 * tRat p := by
      simp only [V, map_mul, map_ofNat, tRat]
    rw [hU, hV]
  rw [hrat_eq]
  have hV_ne : V ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr h2F) Polynomial.X_ne_zero
  have hiP_ne := iP_ne_zero (p := p) hpa
  have hcopUV : IsCoprime U V := by
    refine ⟨Polynomial.C ((a : ZMod p)⁻¹), Polynomial.C (2⁻¹ : ZMod p) * Polynomial.X, ?_⟩
    simp only [U, V]
    have h1 : Polynomial.C ((a : ZMod p)⁻¹) * (Polynomial.C (-(a : ZMod p)) * (Polynomial.X ^ 2 - 1)) =
        -(Polynomial.X ^ 2 - 1) := by
      rw [← mul_assoc, ← map_mul, mul_neg, inv_mul_cancel₀ hiP_ne, map_neg, map_one, neg_one_mul]
    have h2 : Polynomial.C (2⁻¹ : ZMod p) * Polynomial.X * (Polynomial.C (2 : ZMod p) * Polynomial.X) =
        Polynomial.X ^ 2 := by
      calc Polynomial.C (2⁻¹ : ZMod p) * Polynomial.X * (Polynomial.C (2 : ZMod p) * Polynomial.X)
          = (Polynomial.C (2⁻¹ : ZMod p) * Polynomial.C (2 : ZMod p)) * Polynomial.X ^ 2 := by ring
        _ = Polynomial.C ((2 : ZMod p)⁻¹ * 2) * Polynomial.X ^ 2 := by rw [← map_mul]
        _ = Polynomial.X ^ 2 := by rw [inv_mul_cancel₀ h2F, map_one, one_mul]
    rw [h1, h2]; ring
  rw [hRat_div_of_coprime hV_ne hcopUV]
  have hdegU : U.natDegree = 2 := by
    simp only [U, Polynomial.natDegree_C_mul (neg_ne_zero.mpr hiP_ne)]
    rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simp)]
    simp
  have hdegV : V.natDegree = 1 := by
    simp [V, Polynomial.natDegree_C_mul h2F]
  rw [hdegU, hdegV]
  decide

/-- The numerator and denominator polynomials for `xNorm (P_π - P_id)`. -/
noncomputable def numPiSubId (p : ℕ) : Polynomial (ZMod p) :=
  fPoly p * ((fPoly p) ^ ((p - 1) / 2) + 1) ^ 2 -
    (Polynomial.X ^ p + Polynomial.X) * (Polynomial.X ^ p - Polynomial.X) ^ 2

noncomputable def denPiSubId (p : ℕ) : Polynomial (ZMod p) :=
  (Polynomial.X ^ p - Polynomial.X) ^ 2

lemma xNorm_P_pi_sub_P_id (hp8 : p % 8 = 1) :
    xNorm (fRat p) (P_pi p hp8 - P_id p hp8) =
      algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) (numPiSubId p) /
      algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) (denPiSubId p) := by
  have h2K := ratFunc_two_ne_zero (p := p) hp8
  have hp : p.Prime := Fact.out
  have hp2 := hp.two_le
  have hxne : fRat p * (tRat p) ^ p ≠ fRat p * tRat p := by
    intro h
    have ht : (tRat p) ^ p = tRat p := mul_left_cancel₀ fRat_ne_zero h
    have hpoly : (Polynomial.X ^ p : Polynomial (ZMod p)) = Polynomial.X :=
      IsFractionRing.injective (Polynomial (ZMod p)) (RatFunc (ZMod p))
        (by rw [map_pow]; exact ht)
    have hdeg := congr_arg Polynomial.natDegree hpoly
    simp at hdeg
    omega
  have hneg_ns : (Ef p).toAffine.Nonsingular (fRat p * tRat p) (-((fRat p) ^ 2)) :=
    eparam_nonsingular h2K fRat_ne_zero (by have hf := fRat_eq_tRat (p := p); linear_combination (fRat p) ^ 3 * hf)
  have hneg : -(P_id p hp8) = WeierstrassCurve.Affine.Point.some (fRat p * tRat p) (-((fRat p) ^ 2))
      hneg_ns := by
    unfold P_id
    rw [eparam_neg_some h2K fRat_ne_zero]
  obtain ⟨h3, hadd⟩ := eparam_add_of_X_ne h2K fRat_ne_zero (P_pi_ns hp8) hneg_ns hxne
  have hsub : P_pi p hp8 - P_id p hp8 = WeierstrassCurve.Affine.Point.some _ _ h3 := by
    rw [sub_eq_add_neg, hneg]
    exact hadd
  rw [hsub]
  change ((((fRat p) ^ 2 * (fRat p) ^ ((p - 1) / 2) - -((fRat p) ^ 2)) /
      (fRat p * (tRat p) ^ p - fRat p * tRat p)) ^ 2 -
      fRat p * (tRat p) ^ p - fRat p * tRat p) / fRat p = _
  have htp_ne : (tRat p) ^ p - tRat p ≠ 0 := by
    intro h0
    apply hxne
    have : (tRat p) ^ p = tRat p := sub_eq_zero.mp h0
    rw [this]
  have hnum : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) (numPiSubId p) =
      fRat p * ((fRat p) ^ ((p - 1) / 2) + 1) ^ 2 -
      ((tRat p) ^ p + tRat p) * ((tRat p) ^ p - tRat p) ^ 2 := by
    simp only [numPiSubId, map_sub, map_mul, map_pow, map_add, map_one, fRat, tRat]
  have hden : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) (denPiSubId p) =
      ((tRat p) ^ p - tRat p) ^ 2 := by
    simp only [denPiSubId, map_pow, map_sub, tRat]
  rw [hnum, hden]
  have hden1 : fRat p * (tRat p) ^ p - fRat p * tRat p = fRat p * ((tRat p) ^ p - tRat p) := by ring
  rw [hden1]
  field_simp [fRat_ne_zero, htp_ne]; ring

lemma natDegree_numPiSubId (hp8 : p % 8 = 1) (hpa : p = a ^ 2 + 1) :
    (numPiSubId p).natDegree = 2 * p + 1 := by
  have ⟨hp17, _, _⟩ := p_ge_17 (Fact.out : p.Prime) hp8 hpa
  have hrewrite : numPiSubId p =
      Polynomial.X ^ (2 * p + 1) +
        (Polynomial.X ^ (p + 2) - Polynomial.X ^ p - Polynomial.X +
         2 * (fPoly p) ^ ((p + 1) / 2)) := by
    unfold numPiSubId
    have hexp1 : fPoly p * ((fPoly p) ^ ((p - 1) / 2)) ^ 2 = (fPoly p) ^ p := by
      rw [← pow_mul, mul_comm ((p - 1) / 2) 2, show 2 * ((p - 1) / 2) = p - 1 by omega,
        ← pow_succ', Nat.sub_add_cancel (by omega)]
    have hexp2 : fPoly p * (fPoly p) ^ ((p - 1) / 2) = (fPoly p) ^ ((p + 1) / 2) := by
      rw [← pow_succ', show (p - 1) / 2 + 1 = (p + 1) / 2 by omega]
    have hfp := fPoly_pow_p (p := p) hp8
    have hpow1 : (Polynomial.X : Polynomial (ZMod p)) ^ p * Polynomial.X ^ (2 * p) =
        Polynomial.X ^ (3 * p) := by rw [← pow_add]; congr 1; omega
    have hpow2 : (Polynomial.X : Polynomial (ZMod p)) ^ p * Polynomial.X ^ p =
        Polynomial.X ^ (2 * p) := by rw [← pow_add]; congr 1; omega
    have hpow3 : (Polynomial.X : Polynomial (ZMod p)) ^ (2 * p) * Polynomial.X =
        Polynomial.X ^ (2 * p + 1) := by rw [← pow_succ]
    have hpow4 : (Polynomial.X : Polynomial (ZMod p)) ^ p * Polynomial.X ^ 2 =
        Polynomial.X ^ (p + 2) := by rw [← pow_add]
    have h1 : fPoly p * ((fPoly p) ^ ((p - 1) / 2) + 1) ^ 2 =
        (fPoly p) ^ p + 2 * (fPoly p) ^ ((p + 1) / 2) + fPoly p := by
      linear_combination hexp1 + 2 * hexp2
    have h2 : (Polynomial.X ^ p + Polynomial.X : Polynomial (ZMod p)) *
        (Polynomial.X ^ p - Polynomial.X) ^ 2 =
        Polynomial.X ^ (3 * p) - Polynomial.X ^ (2 * p + 1) - Polynomial.X ^ (p + 2) +
        Polynomial.X ^ 3 := by
      calc (Polynomial.X ^ p + Polynomial.X) * (Polynomial.X ^ p - Polynomial.X) ^ 2
          = Polynomial.X ^ p * (Polynomial.X ^ p * Polynomial.X ^ p) -
            (Polynomial.X ^ p * Polynomial.X ^ p) * Polynomial.X -
            Polynomial.X ^ p * Polynomial.X ^ 2 + Polynomial.X ^ 3 := by ring
        _ = Polynomial.X ^ p * Polynomial.X ^ (2 * p) - Polynomial.X ^ (2 * p) * Polynomial.X -
            Polynomial.X ^ (p + 2) + Polynomial.X ^ 3 := by rw [hpow2, hpow4]
        _ = Polynomial.X ^ (3 * p) - Polynomial.X ^ (2 * p + 1) - Polynomial.X ^ (p + 2) +
            Polynomial.X ^ 3 := by rw [hpow1, hpow3]
    rw [h1, h2, hfp]
    unfold fPoly
    ring
  rw [hrewrite]
  have hf_deg : (fPoly p).natDegree ≤ 3 := by
    unfold fPoly
    exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
  have htail_lt :
      (Polynomial.X ^ (p + 2) - Polynomial.X ^ p - Polynomial.X +
        2 * (fPoly p) ^ ((p + 1) / 2) : Polynomial (ZMod p)).natDegree <
      (Polynomial.X ^ (2 * p + 1) : Polynomial (ZMod p)).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    have h1 : (Polynomial.X ^ (p + 2) : Polynomial (ZMod p)).natDegree < 2 * p + 1 := by
      rw [Polynomial.natDegree_X_pow]; omega
    have h2 : (Polynomial.X ^ p : Polynomial (ZMod p)).natDegree < 2 * p + 1 := by
      rw [Polynomial.natDegree_X_pow]; omega
    have h3 : (Polynomial.X : Polynomial (ZMod p)).natDegree < 2 * p + 1 := by
      rw [Polynomial.natDegree_X]; omega
    have h4 : (2 * (fPoly p) ^ ((p + 1) / 2) : Polynomial (ZMod p)).natDegree < 2 * p + 1 := by
      rw [← poly_C_two]
      have ha := Polynomial.natDegree_C_mul_le (2 : ZMod p) ((fPoly p) ^ ((p + 1) / 2))
      have hb := Polynomial.natDegree_pow_le (p := fPoly p) (n := (p + 1) / 2)
      have hc : (p + 1) / 2 * (fPoly p).natDegree ≤ (p + 1) / 2 * 3 := Nat.mul_le_mul_left _ hf_deg
      omega
    exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _)
      (max_lt (lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _)
        (max_lt (lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt h1 h2)) h3)) h4)
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt htail_lt, Polynomial.natDegree_X_pow]

lemma natDegree_denPiSubId (hp8 : p % 8 = 1) : (denPiSubId p).natDegree = 2 * p := by
  have hp : p.Prime := Fact.out
  have hp2 := hp.two_le
  have h1 : (Polynomial.X ^ p - Polynomial.X : Polynomial (ZMod p)).natDegree = p := by
    rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow p
    · rw [Polynomial.natDegree_neg, Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; omega
  unfold denPiSubId
  rw [Polynomial.natDegree_pow, h1]

lemma hPt_P_pi_sub_P_id (hp8 : p % 8 = 1) (hpa : p = a ^ 2 + 1) :
    hPt p (P_pi p hp8 - P_id p hp8) = a ^ 2 := by
  have ⟨hp17, _, _⟩ := p_ge_17 (Fact.out : p.Prime) hp8 hpa
  have h2F := zmod_two_ne_zero (p := p) hp8
  have hnum_deg := natDegree_numPiSubId (p := p) hp8 hpa
  have hden_deg := natDegree_denPiSubId (p := p) hp8
  have hnum_ne : numPiSubId p ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hnum_deg; omega
  have hden_ne : denPiSubId p ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hden_deg; omega
  have hPt_eq : hPt p (P_pi p hp8 - P_id p hp8) = hRat (xNorm (fRat p) (P_pi p hp8 - P_id p hp8)) := by
    have hne : P_pi p hp8 - P_id p hp8 ≠ 0 := by
      intro h0
      have hx := xNorm_P_pi_sub_P_id (p := p) hp8
      rw [h0] at hx
      change (0 : RatFunc (ZMod p)) = _ at hx
      have hnum_rf : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) (numPiSubId p) ≠ 0 :=
        fun h => hnum_ne (IsFractionRing.injective (Polynomial (ZMod p)) (RatFunc (ZMod p))
          (by rw [map_zero]; exact h))
      have hden_rf : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) (denPiSubId p) ≠ 0 :=
        fun h => hden_ne (IsFractionRing.injective (Polynomial (ZMod p)) (RatFunc (ZMod p))
          (by rw [map_zero]; exact h))
      exact div_ne_zero hnum_rf hden_rf hx.symm
    cases hQ : P_pi p hp8 - P_id p hp8 with
    | zero => exact absurd hQ hne
    | some X Y h => rfl
  rw [hPt_eq, xNorm_P_pi_sub_P_id hp8, hRat_div_eq_sub_gcd hnum_ne hden_ne, hnum_deg, hden_deg]
  -- Factor denPiSubId p = ∏ c : ZMod p, (X - C c)^2
  have hfac1 : (Polynomial.X ^ p - Polynomial.X : Polynomial (ZMod p)) =
      ∏ c : ZMod p, (Polynomial.X - Polynomial.C c) := by
    apply monic_eq_prod_linear Finset.univ
    · rw [sub_eq_add_neg]
      apply Polynomial.Monic.add_of_left (Polynomial.monic_X_pow p)
      rw [Polynomial.degree_neg, Polynomial.degree_X, Polynomial.degree_X_pow]
      exact_mod_cast (by omega : 1 < p)
    · rw [Finset.card_univ, ZMod.card p]
      rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow p
      · rw [Polynomial.natDegree_neg, Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; omega
    · intro c _
      simp [ZMod.pow_card]
  have hfac2 : denPiSubId p = ∏ c : ZMod p, (Polynomial.X - Polynomial.C c) ^ 2 := by
    unfold denPiSubId
    rw [hfac1, Finset.prod_pow]
  rw [hfac2, natDegree_gcd_prod_sq_linear]
  obtain ⟨g, hg⟩ := exists_nat_gen (p := p)
  have hsum_curve := char_sum_curve g hg hp8 hpa
  have hterm : ∀ c : ZMod p,
      ((if (Polynomial.X - Polynomial.C c) ^ 2 ∣ numPiSubId p then 2
        else if (Polynomial.X - Polynomial.C c) ∣ numPiSubId p then 1 else 0 : ℕ) : ℤ) =
      1 - ((quarticChar g hg (c ^ 3 - c)) ^ 2).re := by
    intro c
    have hdvd_den : (Polynomial.X - Polynomial.C c) ^ 2 ∣
        (Polynomial.X ^ p + Polynomial.X) * (Polynomial.X ^ p - Polynomial.X) ^ 2 := by
      have hc_dvd : (Polynomial.X - Polynomial.C c) ∣ (Polynomial.X ^ p - Polynomial.X : Polynomial (ZMod p)) :=
        Polynomial.dvd_iff_isRoot.mpr (by simp [ZMod.pow_card])
      exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hc_dvd 2) _
    have hshift := dvd_sq_linear_shift hdvd_den (rfl : numPiSubId p =
      fPoly p * ((fPoly p) ^ ((p - 1) / 2) + 1) ^ 2 -
      (Polynomial.X ^ p + Polynomial.X) * (Polynomial.X ^ p - Polynomial.X) ^ 2)
    set H := fPoly p * ((fPoly p) ^ ((p - 1) / 2) + 1) ^ 2
    rw [hshift.1, hshift.2]
    have hfc : (fPoly p).eval c = c ^ 3 - c := by simp [fPoly]
    by_cases h0 : c ^ 3 - c = 0
    · -- Case 1: f(c) = 0, contribution = 1
      have hd1 : (Polynomial.X - Polynomial.C c) ∣ H :=
        dvd_mul_of_dvd_left (Polynomial.dvd_iff_isRoot.mpr (by simp [hfc, h0])) _
      have hnd2 : ¬ (Polynomial.X - Polynomial.C c) ^ 2 ∣ H := by
        rcases Polynomial.dvd_iff_isRoot.mpr (by simp [hfc, h0] : (fPoly p).IsRoot c) with ⟨q, hq⟩
        have hqc_ne : q.eval c ≠ 0 := by
          have hderiv := congr_arg Polynomial.derivative hq
          have hfp_d : Polynomial.derivative (fPoly p) = 3 * Polynomial.X ^ 2 - 1 := by
            simp [fPoly, poly_C_two]; ring
          rw [hfp_d, Polynomial.derivative_mul, Polynomial.derivative_sub,
            Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul] at hderiv
          have hev := congr_arg (Polynomial.eval c) hderiv
          simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
            Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_add,
            Polynomial.eval_C, sub_self, zero_mul, add_zero] at hev
          intro hq0
          rw [hq0] at hev
          have h3c2 : 3 * c ^ 2 = 1 := by linear_combination hev
          have h2c : (2 : ZMod p) * c = 0 := by linear_combination c * h3c2 - 3 * h0
          have hc0 : c = 0 := (mul_eq_zero.mp h2c).resolve_left h2F
          rw [hc0] at h3c2; simp at h3c2
        intro hd2
        have hH_eq : H = (Polynomial.X - Polynomial.C c) * (q * ((fPoly p) ^ ((p - 1) / 2) + 1) ^ 2) := by
          simp only [H, hq]; ring
        rw [hH_eq, sq] at hd2
        have hd_rem : (Polynomial.X - Polynomial.C c) ∣ q * ((fPoly p) ^ ((p - 1) / 2) + 1) ^ 2 :=
          (mul_dvd_mul_iff_left (Polynomial.X_sub_C_ne_zero c)).mp hd2
        have hroot_rem := Polynomial.dvd_iff_isRoot.mp hd_rem
        simp only [Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
          Polynomial.eval_one, hfc, h0, zero_pow (by omega : (p - 1) / 2 ≠ 0), zero_add,
          one_pow, mul_one] at hroot_rem
        exact hqc_ne hroot_rem
      rw [if_neg hnd2, if_pos hd1, h0, quarticChar_zero]
      simp
    · -- Case 2 & 3: f(c) ≠ 0
      have heuler := quad_euler g hg hp8 h0
      rcases quarticChar_sq_eq_pm_one g hg h0 with hpos | hneg
      · have hre : ((quarticChar g hg (c ^ 3 - c)) ^ 2).re = 1 := by rw [hpos]; rfl
        have hval : (c ^ 3 - c) ^ ((p - 1) / 2) = 1 := by rw [heuler, hre]; simp
        have hHev : H.eval c ≠ 0 := by
          simp only [H, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
            Polynomial.eval_one, hfc, hval]
          have : (1 + 1 : ZMod p) = 2 := by ring
          rw [this]
          exact mul_ne_zero h0 (pow_ne_zero 2 h2F)
        have hnd1 : ¬ (Polynomial.X - Polynomial.C c) ∣ H := fun h =>
          hHev (Polynomial.dvd_iff_isRoot.mp h)
        have hnd2 : ¬ (Polynomial.X - Polynomial.C c) ^ 2 ∣ H := fun h =>
          hnd1 (dvd_trans (dvd_pow_self _ (by decide)) h)
        rw [if_neg hnd2, if_neg hnd1, hre]
        simp
      · have hre : ((quarticChar g hg (c ^ 3 - c)) ^ 2).re = -1 := by rw [hneg]; rfl
        have hval : (c ^ 3 - c) ^ ((p - 1) / 2) = -1 := by rw [heuler, hre]; simp
        have hd_base : (Polynomial.X - Polynomial.C c) ∣ ((fPoly p) ^ ((p - 1) / 2) + 1) :=
          Polynomial.dvd_iff_isRoot.mpr (by
            simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow,
              Polynomial.eval_one, hfc, hval, neg_add_cancel])
        have hd2 : (Polynomial.X - Polynomial.C c) ^ 2 ∣ H :=
          dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hd_base 2) _
        rw [if_pos hd2, hre]
        norm_num
  have hsum_int : ((∑ c : ZMod p,
      (if (Polynomial.X - Polynomial.C c) ^ 2 ∣ numPiSubId p then 2
       else if (Polynomial.X - Polynomial.C c) ∣ numPiSubId p then 1 else 0) : ℕ) : ℤ) =
      (p : ℤ) + 2 := by
    rw [Nat.cast_sum, Finset.sum_congr rfl fun c _ => hterm c, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, ZMod.card p, nsmul_eq_mul, mul_one, hsum_curve]
    ring
  have hsum_nat : (∑ c : ZMod p,
      (if (Polynomial.X - Polynomial.C c) ^ 2 ∣ numPiSubId p then 2
       else if (Polynomial.X - Polynomial.C c) ∣ numPiSubId p then 1 else 0)) = p + 2 := by
    exact_mod_cast hsum_int
  rw [hsum_nat]
  omega

/-- The numerator and denominator polynomials for `xNorm (P_π - P_i)`. -/
noncomputable def numPiSubI (p a : ℕ) : Polynomial (ZMod p) :=
  fPoly p * ((fPoly p) ^ ((p - 1) / 2) + Polynomial.C (a : ZMod p)) ^ 2 -
    (Polynomial.X ^ p - Polynomial.X) * (Polynomial.X ^ p + Polynomial.X) ^ 2

noncomputable def denPiSubI (p : ℕ) : Polynomial (ZMod p) :=
  (Polynomial.X ^ p + Polynomial.X) ^ 2

lemma xNorm_P_pi_sub_P_i (hp8 : p % 8 = 1) (hpa : p = a ^ 2 + 1) :
    xNorm (fRat p) (P_pi p hp8 - P_i p a hp8 hpa) =
      algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) (numPiSubI p a) /
      algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) (denPiSubI p) := by
  have h2K := ratFunc_two_ne_zero (p := p) hp8
  have hp : p.Prime := Fact.out
  have hp2 := hp.two_le
  have hxne : fRat p * (tRat p) ^ p ≠ -(fRat p * tRat p) := by
    intro h
    have ht : (tRat p) ^ p = -tRat p := mul_left_cancel₀ fRat_ne_zero (by linear_combination h)
    have hpoly : (Polynomial.X ^ p : Polynomial (ZMod p)) = -Polynomial.X :=
      IsFractionRing.injective (Polynomial (ZMod p)) (RatFunc (ZMod p))
        (by rw [map_pow, map_neg]; exact ht)
    have hdeg := congr_arg Polynomial.natDegree hpoly
    simp at hdeg
    omega
  have hneg_ns : (Ef p).toAffine.Nonsingular (-(fRat p * tRat p)) (-(iRat p a * (fRat p) ^ 2)) :=
    eparam_nonsingular h2K fRat_ne_zero (by
      have hf := fRat_eq_tRat (p := p); have hi := iRat_sq (p := p) hpa
      linear_combination (fRat p) ^ 4 * hi - (fRat p) ^ 3 * hf)
  have hneg : -(P_i p a hp8 hpa) =
      WeierstrassCurve.Affine.Point.some (-(fRat p * tRat p)) (-(iRat p a * (fRat p) ^ 2))
      hneg_ns := by
    unfold P_i
    rw [eparam_neg_some h2K fRat_ne_zero]
  obtain ⟨h3, hadd⟩ := eparam_add_of_X_ne h2K fRat_ne_zero (P_pi_ns hp8) hneg_ns hxne
  have hsub : P_pi p hp8 - P_i p a hp8 hpa = WeierstrassCurve.Affine.Point.some _ _ h3 := by
    rw [sub_eq_add_neg, hneg]
    exact hadd
  rw [hsub]
  change ((((fRat p) ^ 2 * (fRat p) ^ ((p - 1) / 2) - -(iRat p a * (fRat p) ^ 2)) /
      (fRat p * (tRat p) ^ p - -(fRat p * tRat p))) ^ 2 -
      fRat p * (tRat p) ^ p - -(fRat p * tRat p)) / fRat p = _
  have htp_ne : (tRat p) ^ p + tRat p ≠ 0 := by
    intro h0
    apply hxne
    have : (tRat p) ^ p = -tRat p := eq_neg_of_add_eq_zero_left h0
    rw [this]; ring
  have hnum : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) (numPiSubI p a) =
      fRat p * ((fRat p) ^ ((p - 1) / 2) + iRat p a) ^ 2 -
      ((tRat p) ^ p - tRat p) * ((tRat p) ^ p + tRat p) ^ 2 := by
    simp only [numPiSubI, map_sub, map_mul, map_pow, map_add, algebraMap_C_eq, fRat, tRat, iRat]
  have hden : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) (denPiSubI p) =
      ((tRat p) ^ p + tRat p) ^ 2 := by
    simp only [denPiSubI, map_pow, map_add, tRat]
  rw [hnum, hden]
  have hden1 : fRat p * (tRat p) ^ p - -(fRat p * tRat p) = fRat p * ((tRat p) ^ p + tRat p) := by
    ring
  rw [hden1]
  field_simp [fRat_ne_zero, htp_ne]; ring

lemma natDegree_numPiSubI (hp8 : p % 8 = 1) (hpa : p = a ^ 2 + 1) :
    (numPiSubI p a).natDegree = 2 * p + 1 := by
  have ⟨hp17, _, _⟩ := p_ge_17 (Fact.out : p.Prime) hp8 hpa
  have hrewrite : numPiSubI p a =
      -(Polynomial.X ^ (2 * p + 1)) +
        (Polynomial.X ^ (p + 2) - Polynomial.X ^ p + Polynomial.X +
         2 * Polynomial.C (a : ZMod p) * (fPoly p) ^ ((p + 1) / 2)) := by
    unfold numPiSubI
    have hexp1 : fPoly p * ((fPoly p) ^ ((p - 1) / 2)) ^ 2 = (fPoly p) ^ p := by
      rw [← pow_mul, mul_comm ((p - 1) / 2) 2, show 2 * ((p - 1) / 2) = p - 1 by omega,
        ← pow_succ', Nat.sub_add_cancel (by omega)]
    have hexp2 : fPoly p * (fPoly p) ^ ((p - 1) / 2) = (fPoly p) ^ ((p + 1) / 2) := by
      rw [← pow_succ', show (p - 1) / 2 + 1 = (p + 1) / 2 by omega]
    have hi2 : (Polynomial.C (a : ZMod p)) ^ 2 = (-1 : Polynomial (ZMod p)) := by
      rw [← map_pow, iP_sq hpa, map_neg, map_one]
    have hfp := fPoly_pow_p (p := p) hp8
    have hpow1 : (Polynomial.X : Polynomial (ZMod p)) ^ p * Polynomial.X ^ (2 * p) =
        Polynomial.X ^ (3 * p) := by rw [← pow_add]; congr 1; omega
    have hpow2 : (Polynomial.X : Polynomial (ZMod p)) ^ p * Polynomial.X ^ p =
        Polynomial.X ^ (2 * p) := by rw [← pow_add]; congr 1; omega
    have hpow3 : (Polynomial.X : Polynomial (ZMod p)) ^ (2 * p) * Polynomial.X =
        Polynomial.X ^ (2 * p + 1) := by rw [← pow_succ]
    have hpow4 : (Polynomial.X : Polynomial (ZMod p)) ^ p * Polynomial.X ^ 2 =
        Polynomial.X ^ (p + 2) := by rw [← pow_add]
    have h1 : fPoly p * ((fPoly p) ^ ((p - 1) / 2) + Polynomial.C (a : ZMod p)) ^ 2 =
        (fPoly p) ^ p + 2 * Polynomial.C (a : ZMod p) * (fPoly p) ^ ((p + 1) / 2) - fPoly p := by
      linear_combination hexp1 + 2 * Polynomial.C (a : ZMod p) * hexp2 + fPoly p * hi2
    have h2 : (Polynomial.X ^ p - Polynomial.X : Polynomial (ZMod p)) *
        (Polynomial.X ^ p + Polynomial.X) ^ 2 =
        Polynomial.X ^ (3 * p) + Polynomial.X ^ (2 * p + 1) - Polynomial.X ^ (p + 2) -
        Polynomial.X ^ 3 := by
      calc (Polynomial.X ^ p - Polynomial.X) * (Polynomial.X ^ p + Polynomial.X) ^ 2
          = Polynomial.X ^ p * (Polynomial.X ^ p * Polynomial.X ^ p) +
            (Polynomial.X ^ p * Polynomial.X ^ p) * Polynomial.X -
            Polynomial.X ^ p * Polynomial.X ^ 2 - Polynomial.X ^ 3 := by ring
        _ = Polynomial.X ^ p * Polynomial.X ^ (2 * p) + Polynomial.X ^ (2 * p) * Polynomial.X -
            Polynomial.X ^ (p + 2) - Polynomial.X ^ 3 := by rw [hpow2, hpow4]
        _ = Polynomial.X ^ (3 * p) + Polynomial.X ^ (2 * p + 1) - Polynomial.X ^ (p + 2) -
            Polynomial.X ^ 3 := by rw [hpow1, hpow3]
    rw [h1, h2, hfp]
    unfold fPoly
    ring
  rw [hrewrite]
  have hf_deg : (fPoly p).natDegree ≤ 3 := by
    unfold fPoly
    exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
  have htail_lt :
      (Polynomial.X ^ (p + 2) - Polynomial.X ^ p + Polynomial.X +
        2 * Polynomial.C (a : ZMod p) * (fPoly p) ^ ((p + 1) / 2) : Polynomial (ZMod p)).natDegree <
      (-(Polynomial.X ^ (2 * p + 1)) : Polynomial (ZMod p)).natDegree := by
    rw [Polynomial.natDegree_neg, Polynomial.natDegree_X_pow]
    have h1 : (Polynomial.X ^ (p + 2) : Polynomial (ZMod p)).natDegree < 2 * p + 1 := by
      rw [Polynomial.natDegree_X_pow]; omega
    have h2 : (Polynomial.X ^ p : Polynomial (ZMod p)).natDegree < 2 * p + 1 := by
      rw [Polynomial.natDegree_X_pow]; omega
    have h3 : (Polynomial.X : Polynomial (ZMod p)).natDegree < 2 * p + 1 := by
      rw [Polynomial.natDegree_X]; omega
    have h4 : (2 * Polynomial.C (a : ZMod p) * (fPoly p) ^ ((p + 1) / 2) : Polynomial (ZMod p)).natDegree <
        2 * p + 1 := by
      rw [← poly_C_two, ← map_mul]
      have ha := Polynomial.natDegree_C_mul_le ((2 : ZMod p) * (a : ZMod p)) ((fPoly p) ^ ((p + 1) / 2))
      have hb := Polynomial.natDegree_pow_le (p := fPoly p) (n := (p + 1) / 2)
      have hc : (p + 1) / 2 * (fPoly p).natDegree ≤ (p + 1) / 2 * 3 := Nat.mul_le_mul_left _ hf_deg
      omega
    exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _)
      (max_lt (lt_of_le_of_lt (Polynomial.natDegree_add_le _ _)
        (max_lt (lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt h1 h2)) h3)) h4)
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt htail_lt, Polynomial.natDegree_neg,
    Polynomial.natDegree_X_pow]

lemma natDegree_denPiSubI (hp8 : p % 8 = 1) : (denPiSubI p).natDegree = 2 * p := by
  have hp : p.Prime := Fact.out
  have hp2 := hp.two_le
  have h1 : (Polynomial.X ^ p + Polynomial.X : Polynomial (ZMod p)).natDegree = p := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow p
    · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; omega
  unfold denPiSubI
  rw [Polynomial.natDegree_pow, h1]

lemma hPt_P_pi_sub_P_i (hp8 : p % 8 = 1) (hpa : p = a ^ 2 + 1) :
    hPt p (P_pi p hp8 - P_i p a hp8 hpa) = p + 1 + 2 * a ∨
    hPt p (P_pi p hp8 - P_i p a hp8 hpa) = p + 1 - 2 * a := by
  have ⟨hp17, ha4, _⟩ := p_ge_17 (Fact.out : p.Prime) hp8 hpa
  have h2F := zmod_two_ne_zero (p := p) hp8
  have hiP_ne := iP_ne_zero (p := p) hpa
  have hnum_deg := natDegree_numPiSubI (p := p) hp8 hpa
  have hden_deg := natDegree_denPiSubI (p := p) hp8
  have hnum_ne : numPiSubI p a ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hnum_deg; omega
  have hden_ne : denPiSubI p ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hden_deg; omega
  have hPt_eq : hPt p (P_pi p hp8 - P_i p a hp8 hpa) =
      hRat (xNorm (fRat p) (P_pi p hp8 - P_i p a hp8 hpa)) := by
    have hne : P_pi p hp8 - P_i p a hp8 hpa ≠ 0 := by
      intro h0
      have hx := xNorm_P_pi_sub_P_i (p := p) hp8 hpa
      rw [h0] at hx
      change (0 : RatFunc (ZMod p)) = _ at hx
      have hnum_rf : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) (numPiSubI p a) ≠ 0 :=
        fun h => hnum_ne (IsFractionRing.injective (Polynomial (ZMod p)) (RatFunc (ZMod p))
          (by rw [map_zero]; exact h))
      have hden_rf : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) (denPiSubI p) ≠ 0 :=
        fun h => hden_ne (IsFractionRing.injective (Polynomial (ZMod p)) (RatFunc (ZMod p))
          (by rw [map_zero]; exact h))
      exact div_ne_zero hnum_rf hden_rf hx.symm
    cases hQ : P_pi p hp8 - P_i p a hp8 hpa with
    | zero => exact absurd hQ hne
    | some X Y h => rfl
  rw [hPt_eq, xNorm_P_pi_sub_P_i hp8 hpa, hRat_div_eq_sub_gcd hnum_ne hden_ne, hnum_deg, hden_deg]
  -- Construct quadratic field extension K2 = ZMod p [√g]
  obtain ⟨g, hg⟩ := exists_nat_gen (p := p)
  set δ : ZMod p := (g : ZMod p)
  have hδ_ne : δ ≠ 0 := Units.ne_zero g
  have hδ_half : δ ^ ((p - 1) / 2) = -1 := by
    have := gen_half_pow_eq_neg_one g hg hp8
    simpa [δ] using this
  have hδ_nsq : ∀ x : ZMod p, x ^ 2 ≠ δ := by
    intro x hx
    have hx_ne : x ≠ 0 := fun h0 => hδ_ne (by rw [← hx, h0, zero_pow (by decide)])
    have hpow : (x ^ 2) ^ ((p - 1) / 2) = 1 := by
      rw [← pow_mul, mul_comm 2, show (p - 1) / 2 * 2 = p - 1 by omega]
      exact ZMod.pow_card_sub_one_eq_one hx_ne
    rw [hx, hδ_half] at hpow
    exact h2F (by linear_combination -hpow : (2 : ZMod p) = 0)
  set qPoly : Polynomial (ZMod p) := Polynomial.X ^ 2 - Polynomial.C δ
  have hq_deg : qPoly.natDegree = 2 := by
    dsimp only [qPoly]
    rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow 2
    · rw [Polynomial.natDegree_neg, Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; decide
  have hq_irr : Irreducible qPoly := by
    refine ⟨?_, ?_⟩
    · intro hu; have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
    · intro u v huv
      have hu_ne : u ≠ 0 := fun h0 => by
        rw [h0, zero_mul] at huv; rw [huv, Polynomial.natDegree_zero] at hq_deg; omega
      have hv_ne : v ≠ 0 := fun h0 => by
        rw [h0, mul_zero] at huv; rw [huv, Polynomial.natDegree_zero] at hq_deg; omega
      have hdeg := congr_arg Polynomial.natDegree huv
      rw [hq_deg, Polynomial.natDegree_mul hu_ne hv_ne] at hdeg
      by_cases hu0 : u.natDegree = 0
      · left
        exact Polynomial.isUnit_iff_degree_eq_zero.mpr
          (by rw [Polynomial.degree_eq_natDegree hu_ne, hu0]; rfl)
      · by_cases hv0 : v.natDegree = 0
        · right
          exact Polynomial.isUnit_iff_degree_eq_zero.mpr
            (by rw [Polynomial.degree_eq_natDegree hv_ne, hv0]; rfl)
        · exfalso
          have hu1 : u.natDegree = 1 := by omega
          have hlc : u.coeff 1 ≠ 0 := by
            rw [← hu1]; exact Polynomial.leadingCoeff_ne_zero.mpr hu_ne
          set r0 : ZMod p := -(u.coeff 0) / u.coeff 1
          have hur0 : u.eval r0 = 0 := by
            have hu_eq : u = Polynomial.C (u.coeff 1) * Polynomial.X + Polynomial.C (u.coeff 0) :=
              Polynomial.eq_X_add_C_of_degree_le_one (by rw [Polynomial.degree_eq_natDegree hu_ne, hu1]; rfl)
            conv_lhs => rw [hu_eq]
            simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_X, r0]
            field_simp [hlc]; ring
          have hqr0 : qPoly.eval r0 = 0 := by rw [huv, Polynomial.eval_mul, hur0, zero_mul]
          simp only [qPoly, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
            Polynomial.eval_C] at hqr0
          exact hδ_nsq r0 (sub_eq_zero.mp hqr0)
  have : Fact (Irreducible qPoly) := ⟨hq_irr⟩
  let K2 := AdjoinRoot qPoly
  let φ : ZMod p →+* K2 := AdjoinRoot.of qPoly
  let u : K2 := AdjoinRoot.root qPoly
  have hu_sq : u ^ 2 = φ δ := by
    have h0 := AdjoinRoot.eval₂_root qPoly
    simp only [qPoly, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h0
    exact sub_eq_zero.mp h0
  have hu_ne : u ≠ 0 := by
    intro h0
    have hφ0 : φ δ = 0 := by rw [← hu_sq, h0, zero_pow (by decide)]
    exact hδ_ne (φ.injective (hφ0.trans (map_zero φ).symm))
  have hu_pow_p : u ^ p = -u := by
    have hexp : p = 1 + 2 * ((p - 1) / 2) := by omega
    calc u ^ p = u ^ (1 + 2 * ((p - 1) / 2)) := congr_arg (u ^ ·) hexp
      _ = u * (u ^ 2) ^ ((p - 1) / 2) := by rw [pow_add, pow_one, pow_mul]
      _ = u * (φ δ) ^ ((p - 1) / 2) := by rw [hu_sq]
      _ = u * φ (δ ^ ((p - 1) / 2)) := by rw [← map_pow]
      _ = -u := by rw [hδ_half, map_neg, map_one, mul_neg_one]
  -- Map gcd into K2[X]
  rw [← natDegree_gcd_map φ (numPiSubI p a) (denPiSubI p) hden_ne]
  -- Factor (denPiSubI p).map φ = ∏ r ∈ R, (X - C r)^2 where R = univ.image (fun c => φ c * u)
  let R : Finset K2 := Finset.univ.image (fun c : ZMod p => φ c * u)
  have hinj_r : Function.Injective (fun c : ZMod p => φ c * u) := fun c1 c2 h =>
    φ.injective (mul_right_cancel₀ hu_ne h)
  have hR_card : R.card = p := by
    rw [Finset.card_image_of_injective _ hinj_r, Finset.card_univ, ZMod.card p]
  have hfac1 : (Polynomial.X ^ p + Polynomial.X : Polynomial K2) =
      ∏ r ∈ R, (Polynomial.X - Polynomial.C r) := by
    apply monic_eq_prod_linear R
    · apply Polynomial.Monic.add_of_left (Polynomial.monic_X_pow p)
      rw [Polynomial.degree_X, Polynomial.degree_X_pow]
      exact_mod_cast (by omega : 1 < p)
    · rw [hR_card, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow p
      · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; omega
    · intro r hr
      rcases Finset.mem_image.mp hr with ⟨c, _, rfl⟩
      rw [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, mul_pow,
        ← map_pow, ZMod.pow_card, hu_pow_p]
      ring
  have hden_map : (denPiSubI p).map φ = ∏ r ∈ R, (Polynomial.X - Polynomial.C r) ^ 2 := by
    unfold denPiSubI
    rw [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      hfac1, Finset.prod_pow]
  rw [hden_map, natDegree_gcd_prod_sq_linear, Finset.sum_image (fun x _ y _ h => hinj_r h)]
  -- Sign s ∈ {1, -1} such that δ^((p-1)/4) = s * a in ZMod p
  have hqtr_sq : (δ ^ ((p - 1) / 4)) ^ 2 = ((a : ZMod p)) ^ 2 := by
    rw [← pow_mul, show (p - 1) / 4 * 2 = (p - 1) / 2 by omega, hδ_half, iP_sq hpa]
  have hs_ex : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ δ ^ ((p - 1) / 4) = (s : ZMod p) * (a : ZMod p) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hqtr_sq with h | h
    · exact ⟨1, Or.inl rfl, by simpa using h⟩
    · exact ⟨-1, Or.inr rfl, by simpa using h⟩
  rcases hs_ex with ⟨s, hs_cases, hs_eq⟩
  have hterm : ∀ c : ZMod p,
      ((if (Polynomial.X - Polynomial.C (φ c * u)) ^ 2 ∣ (numPiSubI p a).map φ then 2
        else if (Polynomial.X - Polynomial.C (φ c * u)) ∣ (numPiSubI p a).map φ then 1 else 0 : ℕ) : ℤ) =
      1 - s * ((quarticChar g hg (c * (c ^ 2 * δ - 1))) ^ 2).re := by
    intro c
    set r := φ c * u
    set fK : Polynomial K2 := (fPoly p).map φ
    have hfK_eq : fK = Polynomial.X ^ 3 - Polynomial.X := by
      simp [fK, fPoly]
    have hnum_map : (numPiSubI p a).map φ =
        fK * (fK ^ ((p - 1) / 2) + Polynomial.C (φ (a : ZMod p))) ^ 2 -
        (Polynomial.X ^ p - Polynomial.X) * (Polynomial.X ^ p + Polynomial.X) ^ 2 := by
      simp [numPiSubI, fK]
    have hr_root_Xp : (Polynomial.X ^ p + Polynomial.X : Polynomial K2).eval r = 0 := by
      dsimp only [r]
      rw [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, mul_pow,
        ← map_pow, ZMod.pow_card, hu_pow_p]
      ring
    have hdvd_den : (Polynomial.X - Polynomial.C r) ^ 2 ∣
        (Polynomial.X ^ p - Polynomial.X) * (Polynomial.X ^ p + Polynomial.X) ^ 2 :=
      dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (Polynomial.dvd_iff_isRoot.mpr hr_root_Xp) 2) _
    have hshift := dvd_sq_linear_shift hdvd_den hnum_map
    set H := fK * (fK ^ ((p - 1) / 2) + Polynomial.C (φ (a : ZMod p))) ^ 2
    rw [hshift.1, hshift.2]
    by_cases hc0 : c = 0
    · subst hc0
      have hr0 : r = 0 := by simp [r]
      rw [hr0]
      have hd1 : (Polynomial.X - Polynomial.C (0 : K2)) ∣ H := by
        refine dvd_mul_of_dvd_left (Polynomial.dvd_iff_isRoot.mpr ?_) _
        simp [hfK_eq]
      have hnd2 : ¬ (Polynomial.X - Polynomial.C (0 : K2)) ^ 2 ∣ H := by
        intro hd2
        have hH_eq : H = (Polynomial.X - Polynomial.C (0 : K2)) *
            ((Polynomial.X ^ 2 - 1) * (fK ^ ((p - 1) / 2) + Polynomial.C (φ (a : ZMod p))) ^ 2) := by
          simp only [H, hfK_eq, map_zero, sub_zero]; ring
        rw [hH_eq, sq] at hd2
        have hd_rem : (Polynomial.X - Polynomial.C (0 : K2)) ∣
            (Polynomial.X ^ 2 - 1) * (fK ^ ((p - 1) / 2) + Polynomial.C (φ (a : ZMod p))) ^ 2 :=
          (mul_dvd_mul_iff_left (Polynomial.X_sub_C_ne_zero 0)).mp hd2
        have hroot_rem := Polynomial.dvd_iff_isRoot.mp hd_rem
        have hf0 : fK.eval (0 : K2) = 0 := by simp [hfK_eq]
        simp only [Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_add,
          Polynomial.eval_C, hf0, zero_pow (by omega : (p - 1) / 2 ≠ 0), zero_add,
          zero_pow (by decide : 2 ≠ 0), zero_sub, neg_one_mul, neg_eq_zero] at hroot_rem
        have hφa0 : φ (a : ZMod p) = 0 := sq_eq_zero_iff.mp hroot_rem
        exact hiP_ne (φ.injective (hφa0.trans (map_zero φ).symm))
      rw [if_neg hnd2, if_pos hd1]
      simp [quarticChar_zero]
    · -- c ≠ 0
      have hsq_ne : c ^ 2 * δ - 1 ≠ 0 := by
        intro h0
        have heq : c ^ 2 * δ = 1 := sub_eq_zero.mp h0
        apply hδ_nsq (c⁻¹)
        rw [inv_pow]
        exact inv_eq_of_mul_eq_one_right heq
      have hprod_ne : c * (c ^ 2 * δ - 1) ≠ 0 := mul_ne_zero hc0 hsq_ne
      have hfr : fK.eval r = φ (c * (c ^ 2 * δ - 1)) * u := by
        rw [hfK_eq]
        simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, r]
        have hu3 : u ^ 3 = φ δ * u := by rw [show u ^ 3 = u ^ 2 * u by ring, hu_sq]
        calc (φ c * u) ^ 3 - φ c * u
            = (φ c) ^ 3 * u ^ 3 - φ c * u := by ring
          _ = (φ c) ^ 3 * (φ δ * u) - φ c * u := by rw [hu3]
          _ = (φ c * ((φ c) ^ 2 * φ δ - 1)) * u := by ring
          _ = φ (c * (c ^ 2 * δ - 1)) * u := by simp [map_mul, map_sub, map_pow]
      have hfr_ne : fK.eval r ≠ 0 := by
        rw [hfr]
        exact mul_ne_zero (fun h => hprod_ne (φ.injective (h.trans (map_zero φ).symm))) hu_ne
      have hfr_pow : (fK.eval r) ^ ((p - 1) / 2) =
          φ ((s : ZMod p) * (((quarticChar g hg (c * (c ^ 2 * δ - 1))) ^ 2).re : ZMod p) *
            (a : ZMod p)) := by
        rw [hfr, mul_pow, ← map_pow, quad_euler g hg hp8 hprod_ne]
        have hupow : u ^ ((p - 1) / 2) = φ (δ ^ ((p - 1) / 4)) := by
          rw [show (p - 1) / 2 = 2 * ((p - 1) / 4) by omega, pow_mul, hu_sq, ← map_pow]
        rw [hupow, hs_eq, ← map_mul]
        congr 1; ring
      rcases quarticChar_sq_eq_pm_one g hg hprod_ne with hpos | hneg
      · have hre : ((quarticChar g hg (c * (c ^ 2 * δ - 1))) ^ 2).re = 1 := by rw [hpos]; rfl
        rw [hre] at hfr_pow ⊢
        rcases hs_cases with hs1 | hsm1
        · rw [hs1] at hfr_pow ⊢
          have hval : (fK.eval r) ^ ((p - 1) / 2) + φ (a : ZMod p) = φ (2 * (a : ZMod p)) := by
            rw [hfr_pow]; simp only [Int.cast_one, one_mul, map_mul, map_ofNat]; ring
          have hHev : H.eval r ≠ 0 := by
            simp only [H, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
              Polynomial.eval_C, hval]
            exact mul_ne_zero hfr_ne (pow_ne_zero 2 fun h =>
              mul_ne_zero h2F hiP_ne (φ.injective (h.trans (map_zero φ).symm)))
          have hnd1 : ¬ (Polynomial.X - Polynomial.C r) ∣ H := fun h =>
            hHev (Polynomial.dvd_iff_isRoot.mp h)
          have hnd2 : ¬ (Polynomial.X - Polynomial.C r) ^ 2 ∣ H := fun h =>
            hnd1 (dvd_trans (dvd_pow_self _ (by decide)) h)
          rw [if_neg hnd2, if_neg hnd1]; norm_num
        · rw [hsm1] at hfr_pow ⊢
          have hval : (fK.eval r) ^ ((p - 1) / 2) + φ (a : ZMod p) = 0 := by
            rw [hfr_pow]; simp
          have hd_base : (Polynomial.X - Polynomial.C r) ∣
              (fK ^ ((p - 1) / 2) + Polynomial.C (φ (a : ZMod p))) :=
            Polynomial.dvd_iff_isRoot.mpr (by
              simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow,
                Polynomial.eval_C, hval])
          have hd2 : (Polynomial.X - Polynomial.C r) ^ 2 ∣ H :=
            dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hd_base 2) _
          rw [if_pos hd2]; norm_num
      · have hre : ((quarticChar g hg (c * (c ^ 2 * δ - 1))) ^ 2).re = -1 := by rw [hneg]; rfl
        rw [hre] at hfr_pow ⊢
        rcases hs_cases with hs1 | hsm1
        · rw [hs1] at hfr_pow ⊢
          have hval : (fK.eval r) ^ ((p - 1) / 2) + φ (a : ZMod p) = 0 := by
            rw [hfr_pow]; simp
          have hd_base : (Polynomial.X - Polynomial.C r) ∣
              (fK ^ ((p - 1) / 2) + Polynomial.C (φ (a : ZMod p))) :=
            Polynomial.dvd_iff_isRoot.mpr (by
              simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow,
                Polynomial.eval_C, hval])
          have hd2 : (Polynomial.X - Polynomial.C r) ^ 2 ∣ H :=
            dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hd_base 2) _
          rw [if_pos hd2]; norm_num
        · rw [hsm1] at hfr_pow ⊢
          have hval : (fK.eval r) ^ ((p - 1) / 2) + φ (a : ZMod p) = φ (2 * (a : ZMod p)) := by
            rw [hfr_pow]; simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, neg_neg,
              map_mul, map_ofNat]; ring
          have hHev : H.eval r ≠ 0 := by
            simp only [H, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
              Polynomial.eval_C, hval]
            exact mul_ne_zero hfr_ne (pow_ne_zero 2 fun h =>
              mul_ne_zero h2F hiP_ne (φ.injective (h.trans (map_zero φ).symm)))
          have hnd1 : ¬ (Polynomial.X - Polynomial.C r) ∣ H := fun h =>
            hHev (Polynomial.dvd_iff_isRoot.mp h)
          have hnd2 : ¬ (Polynomial.X - Polynomial.C r) ^ 2 ∣ H := fun h =>
            hnd1 (dvd_trans (dvd_pow_self _ (by decide)) h)
          rw [if_neg hnd2, if_neg hnd1]; norm_num
  have hsum_twist := char_sum_twist g hg hp8 hpa
  have hsum_int : ((∑ c : ZMod p,
      (if (Polynomial.X - Polynomial.C (φ c * u)) ^ 2 ∣ (numPiSubI p a).map φ then 2
       else if (Polynomial.X - Polynomial.C (φ c * u)) ∣ (numPiSubI p a).map φ then 1 else 0) : ℕ) : ℤ) =
      (p : ℤ) - s * ∑ c : ZMod p, ((quarticChar g hg (c * (c ^ 2 * δ - 1))) ^ 2).re := by
    rw [Nat.cast_sum, Finset.sum_congr rfl fun c _ => hterm c, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, ZMod.card p, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
  have h2a_le : 2 * a ≤ p := by nlinarith
  dsimp only [δ] at hsum_int
  rcases hsum_twist with hS | hS
  · rcases hs_cases with hs1 | hsm1
    · rw [hs1, hS, one_mul] at hsum_int
      have hnat : (∑ c : ZMod p,
          (if (Polynomial.X - Polynomial.C (φ c * u)) ^ 2 ∣ (numPiSubI p a).map φ then 2
           else if (Polynomial.X - Polynomial.C (φ c * u)) ∣ (numPiSubI p a).map φ then 1 else 0)) =
          p - 2 * a := by omega
      rw [hnat]; left; omega
    · rw [hsm1, hS] at hsum_int
      have hnat : (∑ c : ZMod p,
          (if (Polynomial.X - Polynomial.C (φ c * u)) ^ 2 ∣ (numPiSubI p a).map φ then 2
           else if (Polynomial.X - Polynomial.C (φ c * u)) ∣ (numPiSubI p a).map φ then 1 else 0)) =
          p + 2 * a := by omega
      rw [hnat]; right; omega
  · rcases hs_cases with hs1 | hsm1
    · rw [hs1, hS] at hsum_int
      have hnat : (∑ c : ZMod p,
          (if (Polynomial.X - Polynomial.C (φ c * u)) ^ 2 ∣ (numPiSubI p a).map φ then 2
           else if (Polynomial.X - Polynomial.C (φ c * u)) ∣ (numPiSubI p a).map φ then 1 else 0)) =
          p + 2 * a := by omega
      rw [hnat]; right; omega
    · rw [hsm1, hS] at hsum_int
      have hnat : (∑ c : ZMod p,
          (if (Polynomial.X - Polynomial.C (φ c * u)) ^ 2 ∣ (numPiSubI p a).map φ then 2
           else if (Polynomial.X - Polynomial.C (φ c * u)) ∣ (numPiSubI p a).map φ then 1 else 0)) =
          p - 2 * a := by omega
      rw [hnat]; left; omega

/-- Complex multiplication automorphism `(X, Y) ↦ (-X, i * Y)` on `Ef p`. -/
private lemma cmEf_ns (hp8 : p % 8 = 1) (hpa : p = a ^ 2 + 1)
    {X Y : RatFunc (ZMod p)} (h : (Ef p).toAffine.Nonsingular X Y) :
    (Ef p).toAffine.Nonsingular (-X) (iRat p a * Y) :=
  eparam_nonsingular (ratFunc_two_ne_zero hp8) fRat_ne_zero (by
    have heq := eparam_eq_of_ns h
    have hi := iRat_sq (p := p) hpa
    linear_combination Y ^ 2 * hi - heq)

private noncomputable def cmEfFun (p a : ℕ) [Fact p.Prime] (hp8 : p % 8 = 1) (hpa : p = a ^ 2 + 1) :
    (Ef p).toAffine.Point → (Ef p).toAffine.Point
  | .zero => .zero
  | .some X Y h =>
    WeierstrassCurve.Affine.Point.some (-X) (iRat p a * Y) (cmEf_ns hp8 hpa h)

/-- Complex multiplication automorphism `(X, Y) ↦ (-X, i * Y)` on `Ef p`. -/
noncomputable def cmEf (p a : ℕ) [Fact p.Prime] (hp8 : p % 8 = 1) (hpa : p = a ^ 2 + 1) :
    (Ef p).toAffine.Point →+ (Ef p).toAffine.Point where
  toFun := cmEfFun p a hp8 hpa
  map_zero' := rfl
  map_add' P Q := by
    have h2K := ratFunc_two_ne_zero (p := p) hp8
    have hi2 := iRat_sq (p := p) hpa
    have hi_ne := iRat_ne_zero (p := p) hpa
    cases P with
    | zero =>
      change cmEfFun p a hp8 hpa (0 + Q) = 0 + cmEfFun p a hp8 hpa Q
      rw [zero_add, zero_add]
    | some X1 Y1 h1 =>
      cases Q with
      | zero =>
        change cmEfFun p a hp8 hpa (WeierstrassCurve.Affine.Point.some X1 Y1 h1 + 0) =
          cmEfFun p a hp8 hpa (WeierstrassCurve.Affine.Point.some X1 Y1 h1) + 0
        rw [add_zero, add_zero]
      | some X2 Y2 h2 =>
        have h1' : (Ef p).toAffine.Nonsingular (-X1) (iRat p a * Y1) := cmEf_ns hp8 hpa h1
        have h2' : (Ef p).toAffine.Nonsingular (-X2) (iRat p a * Y2) := cmEf_ns hp8 hpa h2
        by_cases hX : X1 = X2
        · subst hX
          have hYsq : Y1 ^ 2 = Y2 ^ 2 := (eparam_eq_of_ns h1).trans (eparam_eq_of_ns h2).symm
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hYsq with rfl | hyneg
          · by_cases hy0 : Y1 = 0
            · subst hy0
              have hL0 := eparam_add_of_Y_eq (c := fRat p) h1 h2 (by simp)
              have hR0 := eparam_add_of_Y_eq (c := fRat p) h1' h2' (by simp)
              rw [hL0]; exact hR0.symm
            · have hy_ne : Y1 ≠ -Y1 := fun hEq =>
                (mul_eq_zero.mp (by linear_combination hEq : (2 : RatFunc (ZMod p)) * Y1 = 0)).elim h2K hy0
              have hy'_ne : iRat p a * Y1 ≠ -(iRat p a * Y1) := fun hEq =>
                (mul_eq_zero.mp (by linear_combination hEq :
                  (2 : RatFunc (ZMod p)) * (iRat p a * Y1) = 0)).elim h2K (mul_ne_zero hi_ne hy0)
              have hEq : h1 = h2 := rfl
              subst hEq
              obtain ⟨h3, hL⟩ := eparam_add_self_of_Y_ne (c := fRat p) h2K fRat_ne_zero h1 hy_ne
              obtain ⟨h3', hR⟩ := eparam_add_self_of_Y_ne (c := fRat p) h2K fRat_ne_zero h1' hy'_ne
              rw [hL]
              change WeierstrassCurve.Affine.Point.some _ _ _ =
                WeierstrassCurve.Affine.Point.some (-X1) (iRat p a * Y1) h1' +
                WeierstrassCurve.Affine.Point.some (-X1) (iRat p a * Y1) h1'
              rw [hR]
              have h2Y : 2 * Y1 ≠ 0 := mul_ne_zero h2K hy0
              have hinv_i : (iRat p a)⁻¹ = -iRat p a :=
                inv_eq_of_mul_eq_one_right (by linear_combination -hi2)
              have hL_rel : (3 * (-X1) ^ 2 - (fRat p) ^ 2) / (2 * (iRat p a * Y1)) =
                  -iRat p a * ((3 * X1 ^ 2 - (fRat p) ^ 2) / (2 * Y1)) := by
                rw [← hinv_i]
                field_simp [h2Y, hi_ne]
              have hX_rel : ((3 * (-X1) ^ 2 - (fRat p) ^ 2) / (2 * (iRat p a * Y1))) ^ 2 -
                  2 * (-X1) = -(((3 * X1 ^ 2 - (fRat p) ^ 2) / (2 * Y1)) ^ 2 - 2 * X1) := by
                rw [hL_rel]
                linear_combination ((3 * X1 ^ 2 - (fRat p) ^ 2) / (2 * Y1)) ^ 2 * hi2
              congr 1
              · exact hX_rel.symm
              · rw [hX_rel, hL_rel]; ring
          · subst hyneg
            have hL0 := eparam_add_of_Y_eq (c := fRat p) h1 h2 rfl
            have hR0 := eparam_add_of_Y_eq (c := fRat p) h1' h2' (by ring)
            rw [hL0]; exact hR0.symm
        · have hX' : -X1 ≠ -X2 := fun h => hX (neg_injective h)
          obtain ⟨h3, hL⟩ := eparam_add_of_X_ne (c := fRat p) h2K fRat_ne_zero h1 h2 hX
          obtain ⟨h3', hR⟩ := eparam_add_of_X_ne (c := fRat p) h2K fRat_ne_zero h1' h2' hX'
          rw [hL]
          change WeierstrassCurve.Affine.Point.some _ _ _ =
            WeierstrassCurve.Affine.Point.some (-X1) (iRat p a * Y1) h1' +
            WeierstrassCurve.Affine.Point.some (-X2) (iRat p a * Y2) h2'
          rw [hR]
          have hsub_ne : X1 - X2 ≠ 0 := sub_ne_zero.mpr hX
          have hsub'_ne : -X1 - -X2 ≠ 0 := sub_ne_zero.mpr hX'
          have hL_rel : (iRat p a * Y1 - iRat p a * Y2) / (-X1 - -X2) =
              -iRat p a * ((Y1 - Y2) / (X1 - X2)) := by
            field_simp [hsub_ne, hsub'_ne]; ring
          have hX_rel : ((iRat p a * Y1 - iRat p a * Y2) / (-X1 - -X2)) ^ 2 - -X1 - -X2 =
              -(((Y1 - Y2) / (X1 - X2)) ^ 2 - X1 - X2) := by
            rw [hL_rel]
            linear_combination ((Y1 - Y2) / (X1 - X2)) ^ 2 * hi2
          congr 1
          · exact hX_rel.symm
          · rw [hX_rel, hL_rel]; ring

/-- Key identity in `Ef p`: `a • P_id = ± cmEf (P_π - P_id)`. -/
lemma a_smul_P_id_eq_pm_cm (hp8 : p % 8 = 1) (hpa : p = a ^ 2 + 1) :
    a • P_id p hp8 = cmEf p a hp8 hpa (P_pi p hp8 - P_id p hp8) ∨
    a • P_id p hp8 = -(cmEf p a hp8 hpa (P_pi p hp8 - P_id p hp8)) := by
  have ⟨hp17, ha4, _⟩ := p_ge_17 (Fact.out : p.Prime) hp8 hpa
  let hZ : (Ef p).toAffine.Point → ℤ := fun Q => (hPt p Q : ℤ)
  have hZ0 : hZ 0 = 0 := by simp [hZ, hPt_zero]
  have hZneg : ∀ Q, hZ (-Q) = hZ Q := fun Q => by simp [hZ, hPt_neg hp8]
  have hZpar : ∀ Q1 Q2, hZ (Q1 + Q2) + hZ (Q1 - Q2) = 2 * hZ Q1 + 2 * hZ Q2 := fun Q1 Q2 => by
    dsimp only [hZ]
    exact_mod_cast hPt_parallelogram hp8 Q1 Q2
  have h1 : hZ (P_id p hp8) = 1 := by simp [hZ, hPt_P_id hp8]
  have h2 : hZ (P_i p a hp8 hpa) = 1 := by simp [hZ, hPt_P_i hp8 hpa]
  have h3 : hZ (P_pi p hp8) = (p : ℤ) := by simp [hZ, hPt_P_pi hp8]
  have h4 : hZ (P_id p hp8 + P_i p a hp8 hpa) = 2 := by simp [hZ, hPt_P_id_add_P_i hp8 hpa]
  have h5 : hZ (P_pi p hp8 - P_id p hp8) = (a : ℤ) ^ 2 := by
    simp [hZ, hPt_P_pi_sub_P_id hp8 hpa]
  have h6_cases := hPt_P_pi_sub_P_i (p := p) hp8 hpa
  have hpz : (p : ℤ) = (a : ℤ) ^ 2 + 1 := by exact_mod_cast hpa
  have hrel : ∃ m : ℤ, (m = (a : ℤ) ∨ m = -(a : ℤ)) ∧
      P_pi p hp8 - P_id p hp8 + m • P_i p a hp8 hpa = 0 := by
    rcases h6_cases with hplus | hminus
    · refine ⟨(a : ℤ), Or.inl rfl, ?_⟩
      have h6 : hZ (P_pi p hp8 - P_i p a hp8 hpa) = (p : ℤ) + 1 + 2 * (a : ℤ) := by
        simp [hZ, hplus]
      have h0Z : hZ (P_pi p hp8 - P_id p hp8 + (a : ℤ) • P_i p a hp8 hpa) = 0 := by
        rw [quad_form_three hZ hZ0 hZneg hZpar, h1, h2, h3, h4, h5, h6]
        nlinarith
      have h0N : hPt p (P_pi p hp8 - P_id p hp8 + (a : ℤ) • P_i p a hp8 hpa) = 0 := by
        dsimp only [hZ] at h0Z
        exact_mod_cast h0Z
      have hmem : P_pi p hp8 - P_id p hp8 + (a : ℤ) • P_i p a hp8 hpa ∈ E0Subgroup p hp8 :=
        (E0Subgroup p hp8).add_mem
          ((E0Subgroup p hp8).sub_mem (P_pi_mem_E0 hp8) (P_id_mem_E0 hp8))
          ((E0Subgroup p hp8).zsmul_mem (P_i_mem_E0 hp8 hpa) _)
      exact eq_zero_of_mem_E0_of_hPt_zero hp8 hmem h0N
    · refine ⟨-(a : ℤ), Or.inr rfl, ?_⟩
      have h6 : hZ (P_pi p hp8 - P_i p a hp8 hpa) = (p : ℤ) + 1 - 2 * (a : ℤ) := by
        have hle : 2 * a ≤ p + 1 := by nlinarith
        simp only [hZ, hminus]
        omega
      have h0Z : hZ (P_pi p hp8 - P_id p hp8 + (-(a : ℤ)) • P_i p a hp8 hpa) = 0 := by
        rw [quad_form_three hZ hZ0 hZneg hZpar, h1, h2, h3, h4, h5, h6]
        nlinarith
      have h0N : hPt p (P_pi p hp8 - P_id p hp8 + (-(a : ℤ)) • P_i p a hp8 hpa) = 0 := by
        dsimp only [hZ] at h0Z
        exact_mod_cast h0Z
      have hmem : P_pi p hp8 - P_id p hp8 + (-(a : ℤ)) • P_i p a hp8 hpa ∈ E0Subgroup p hp8 :=
        (E0Subgroup p hp8).add_mem
          ((E0Subgroup p hp8).sub_mem (P_pi_mem_E0 hp8) (P_id_mem_E0 hp8))
          ((E0Subgroup p hp8).zsmul_mem (P_i_mem_E0 hp8 hpa) _)
      exact eq_zero_of_mem_E0_of_hPt_zero hp8 hmem h0N
  rcases hrel with ⟨m, hm, heq0⟩
  have hcm_Pi : cmEf p a hp8 hpa (P_i p a hp8 hpa) = -(P_id p hp8) := by
    have h2K := ratFunc_two_ne_zero (p := p) hp8
    have hi2 := iRat_sq (p := p) hpa
    change cmEfFun p a hp8 hpa (P_i p a hp8 hpa) = -(P_id p hp8)
    dsimp only [cmEfFun, P_i, P_id]
    rw [eparam_neg_some h2K fRat_ne_zero]
    congr 1
    · ring
    · linear_combination (fRat p) ^ 2 * hi2
  have happ := congr_arg (cmEf p a hp8 hpa) heq0
  rw [map_add, map_zsmul, hcm_Pi, map_zero] at happ
  have hneg_s : a • (-P_id p hp8) = -(a • P_id p hp8) :=
    map_neg (nsmulAddMonoidHom a) (P_id p hp8)
  rcases hm with rfl | rfl
  · left
    rw [natCast_zsmul, hneg_s] at happ
    exact (eq_of_sub_eq_zero (by rwa [sub_eq_add_neg])).symm
  · right
    rw [neg_zsmul, natCast_zsmul, hneg_s, neg_neg] at happ
    exact eq_neg_of_add_eq_zero_right happ

end FrobeniusIdentity

/-! ### Part 5: Elementary classification of finite abelian groups of order `a^2`, exponent `∣ a`, rank `≤ 2` -/

section FiniteAbelian

private def zmodSmulHom {G : Type*} [AddCommGroup G] (n : ℕ) [NeZero n]
    (x : G) (hx : n • x = 0) : ZMod n →+ G where
  toFun c := c.val • x
  map_zero' := by simp
  map_add' c1 c2 := by
    rw [ZMod.val_add]
    have hdiv : n * ((c1.val + c2.val) / n) + (c1.val + c2.val) % n = c1.val + c2.val :=
      Nat.div_add_mod (c1.val + c2.val) n
    have hmul : (n * ((c1.val + c2.val) / n)) • x = 0 := by
      rw [mul_nsmul, hx, smul_zero]
    calc ((c1.val + c2.val) % n) • x
        = 0 + ((c1.val + c2.val) % n) • x := (zero_add _).symm
      _ = (n * ((c1.val + c2.val) / n)) • x + ((c1.val + c2.val) % n) • x := by rw [hmul]
      _ = (n * ((c1.val + c2.val) / n) + (c1.val + c2.val) % n) • x := (add_nsmul ..).symm
      _ = (c1.val + c2.val) • x := by rw [hdiv]
      _ = c1.val • x + c2.val • x := add_nsmul ..

private lemma card_addSubgroup_le_mul_ker {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) (ℓ : ℕ) :
    Nat.card H ≤ Nat.card (H.map (nsmulAddMonoidHom ℓ : G →+ G)) *
      Nat.card {x : G // ℓ • x = 0} := by
  classical
  let φ : H →+ (H.map (nsmulAddMonoidHom ℓ : G →+ G)) :=
    { toFun := fun x => ⟨ℓ • (x : G), ⟨x, x.2, rfl⟩⟩
      map_zero' := by ext; simp
      map_add' := fun x y => by ext; simp [smul_add] }
  have hsurj : Function.Surjective φ := by
    rintro ⟨y, ⟨x, hx, rfl⟩⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hfib : Fintype.card H =
      ∑ y : H.map (nsmulAddMonoidHom ℓ : G →+ G),
        (Finset.univ.filter (fun x : H => φ x = y)).card := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := φ) (fun _ _ => Finset.mem_univ _)]
  have hfib_le : ∀ y : H.map (nsmulAddMonoidHom ℓ : G →+ G),
      (Finset.univ.filter (fun x : H => φ x = y)).card ≤ Fintype.card {x : G // ℓ • x = 0} := by
    intro y
    obtain ⟨x0, hx0⟩ := hsurj y
    let g : {x : H // φ x = y} → {z : G // ℓ • z = 0} := fun x =>
      ⟨(x.1 : G) - (x0 : G), by
        have h1 : φ (x.1 - x0) = 0 := by rw [map_sub, x.2, hx0, sub_self]
        have h2 := congr_arg Subtype.val h1
        simpa [φ, smul_sub] using h2⟩
    have hinj : Function.Injective g := by
      intro a b hab
      have hv : (a.1 : G) - (x0 : G) = (b.1 : G) - (x0 : G) := congr_arg Subtype.val hab
      exact Subtype.ext (Subtype.ext (sub_left_injective hv))
    rw [← Fintype.card_subtype]
    exact Fintype.card_le_of_injective g hinj
  calc Fintype.card H
      = ∑ y : H.map (nsmulAddMonoidHom ℓ : G →+ G),
          (Finset.univ.filter (fun x : H => φ x = y)).card := hfib
    _ ≤ ∑ _y : H.map (nsmulAddMonoidHom ℓ : G →+ G), Fintype.card {x : G // ℓ • x = 0} :=
        Finset.sum_le_sum fun y _ => hfib_le y
    _ = Fintype.card (H.map (nsmulAddMonoidHom ℓ : G →+ G)) *
          Fintype.card {x : G // ℓ • x = 0} := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

private lemma iso_zmod_prod_prime_pow {G : Type*} [AddCommGroup G] [Fintype G]
    {ℓ e : ℕ} (hℓ : ℓ.Prime) (he : 1 ≤ e)
    (hcard : Nat.card G = (ℓ ^ e) ^ 2)
    (hkill : ∀ x : G, ℓ ^ e • x = 0)
    (htors : Nat.card {x : G // ℓ • x = 0} ≤ ℓ ^ 2) :
    Nonempty (G ≃+ ZMod (ℓ ^ e) × ZMod (ℓ ^ e)) := by
  classical
  have : NeZero (ℓ ^ e) := ⟨pow_ne_zero e hℓ.ne_zero⟩
  let H : ℕ → AddSubgroup G := fun k => (⊤ : AddSubgroup G).map (nsmulAddMonoidHom (ℓ ^ k))
  have hH0 : Nat.card (H 0) = ℓ ^ (2 * e) := by
    have htop : H 0 = ⊤ := by
      ext x
      simp only [H, pow_zero, AddSubgroup.mem_map, AddSubgroup.mem_top, true_and,
        nsmulAddMonoidHom_apply, one_smul, exists_eq]
    rw [htop, Nat.card_congr AddSubgroup.topEquiv.toEquiv, hcard, ← pow_mul, mul_comm]
  have hHstep : ∀ k : ℕ, Nat.card (H k) ≤ Nat.card (H (k + 1)) * ℓ ^ 2 := by
    intro k
    have hmap : (H k).map (nsmulAddMonoidHom ℓ : G →+ G) = H (k + 1) := by
      ext y
      simp only [H, AddSubgroup.mem_map, AddSubgroup.mem_top, true_and, nsmulAddMonoidHom_apply]
      constructor
      · rintro ⟨z, ⟨x, rfl⟩, rfl⟩
        exact ⟨x, by rw [pow_succ, mul_nsmul]⟩
      · rintro ⟨x, rfl⟩
        exact ⟨ℓ ^ k • x, ⟨x, rfl⟩, by rw [pow_succ, mul_nsmul]⟩
    calc Nat.card (H k)
        ≤ Nat.card ((H k).map (nsmulAddMonoidHom ℓ : G →+ G)) *
            Nat.card {x : G // ℓ • x = 0} := card_addSubgroup_le_mul_ker (H k) ℓ
      _ = Nat.card (H (k + 1)) * Nat.card {x : G // ℓ • x = 0} := by rw [hmap]
      _ ≤ Nat.card (H (k + 1)) * ℓ ^ 2 := Nat.mul_le_mul_left _ htors
  have hHle : ∀ k : ℕ, Nat.card (H 0) ≤ Nat.card (H k) * (ℓ ^ 2) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc Nat.card (H 0)
          ≤ Nat.card (H k) * (ℓ ^ 2) ^ k := ih
        _ ≤ (Nat.card (H (k + 1)) * ℓ ^ 2) * (ℓ ^ 2) ^ k := Nat.mul_le_mul_right _ (hHstep k)
        _ = Nat.card (H (k + 1)) * (ℓ ^ 2) ^ (k + 1) := by rw [pow_succ']; ring
  have hH_em1_ge : ℓ ^ 2 ≤ Nat.card (H (e - 1)) := by
    have h := hHle (e - 1)
    rw [hH0, ← pow_mul] at h
    have hexp : 2 * e = 2 + 2 * (e - 1) := by omega
    rw [hexp, pow_add] at h
    exact Nat.le_of_mul_le_mul_right h (pow_pos hℓ.pos _)
  have hH_em1_sub : ∀ y ∈ H (e - 1), ℓ • y = 0 := by
    intro y hy
    simp only [H, AddSubgroup.mem_map, AddSubgroup.mem_top, true_and, nsmulAddMonoidHom_apply] at hy
    rcases hy with ⟨x, rfl⟩
    rw [← mul_nsmul, ← pow_succ, show e - 1 + 1 = e by omega]
    exact hkill x
  have hH_em1_card : Nat.card (H (e - 1)) = ℓ ^ 2 := by
    have hle : Nat.card (H (e - 1)) ≤ Nat.card {x : G // ℓ • x = 0} := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      let f : H (e - 1) → {x : G // ℓ • x = 0} := fun y => ⟨y.1, hH_em1_sub y.1 y.2⟩
      exact Fintype.card_le_of_injective f
        (fun a b h => Subtype.ext (congr_arg (fun z : {x : G // ℓ • x = 0} => z.1) h))
    omega
  have hgt1 : 1 < Nat.card (H (e - 1)) := by
    rw [hH_em1_card]
    have := hℓ.two_le
    nlinarith
  have ⟨y1, hy1_mem, hy1_ne⟩ : ∃ y1 ∈ H (e - 1), y1 ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsub : Subsingleton (H (e - 1)) :=
      ⟨fun a b => Subtype.ext ((hall a.1 a.2).trans (hall b.1 b.2).symm)⟩
    have : Nat.card (H (e - 1)) ≤ 1 := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_le_one_iff_subsingleton.mpr hsub
    omega
  have hy1_kill : ℓ • y1 = 0 := hH_em1_sub y1 hy1_mem
  have hspan_card : Nat.card (AddSubgroup.zmultiples y1) ≤ ℓ := by
    rw [Nat.card_eq_fintype_card]
    let f : Fin ℓ → AddSubgroup.zmultiples y1 := fun i =>
      ⟨i.1 • y1, ⟨(i.1 : ℤ), by simp⟩⟩
    have hsurj : Function.Surjective f := by
      have hnat_red : ∀ n : ℕ, ∃ m < ℓ, m • y1 = n • y1 := fun n => by
        refine ⟨n % ℓ, Nat.mod_lt n hℓ.pos, ?_⟩
        have hdiv : ℓ * (n / ℓ) + n % ℓ = n := Nat.div_add_mod n ℓ
        have hmul : (ℓ * (n / ℓ)) • y1 = 0 := by rw [mul_nsmul, hy1_kill, smul_zero]
        calc (n % ℓ) • y1 = 0 + (n % ℓ) • y1 := (zero_add _).symm
          _ = (ℓ * (n / ℓ)) • y1 + (n % ℓ) • y1 := by rw [hmul]
          _ = (ℓ * (n / ℓ) + n % ℓ) • y1 := (add_nsmul ..).symm
          _ = n • y1 := by rw [hdiv]
      rintro ⟨z, ⟨k, rfl⟩⟩
      cases k with
      | ofNat n =>
        obtain ⟨m, hm_lt, hm_eq⟩ := hnat_red n
        exact ⟨⟨m, hm_lt⟩, Subtype.ext (by simpa using hm_eq)⟩
      | negSucc n =>
        obtain ⟨r, hr_lt, hr_eq⟩ := hnat_red (n + 1)
        by_cases hr0 : r = 0
        · refine ⟨⟨0, hℓ.pos⟩, Subtype.ext ?_⟩
          change (0 : ℕ) • y1 = Int.negSucc n • y1
          rw [negSucc_zsmul, ← hr_eq, hr0, zero_nsmul, neg_zero]
        · refine ⟨⟨ℓ - r, by omega⟩, Subtype.ext ?_⟩
          change (ℓ - r) • y1 = Int.negSucc n • y1
          rw [negSucc_zsmul, ← hr_eq]
          have hsum : (ℓ - r) • y1 + r • y1 = 0 := by
            rw [← add_nsmul, Nat.sub_add_cancel (by omega), hy1_kill]
          exact eq_neg_of_add_eq_zero_left hsum
    simpa [Fintype.card_fin] using Fintype.card_le_of_surjective f hsurj
  have ⟨y2, hy2_mem, hy2_nmem⟩ : ∃ y2 ∈ H (e - 1), y2 ∉ AddSubgroup.zmultiples y1 := by
    by_contra hall
    push Not at hall
    have hle : Nat.card (H (e - 1)) ≤ Nat.card (AddSubgroup.zmultiples y1) := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      let f : H (e - 1) → AddSubgroup.zmultiples y1 := fun z => ⟨z.1, hall z.1 z.2⟩
      exact Fintype.card_le_of_injective f
        (fun a b h => Subtype.ext (congr_arg (fun z : AddSubgroup.zmultiples y1 => z.1) h))
    rw [hH_em1_card] at hle
    have := hℓ.two_le
    nlinarith
  have hy1_ex : ∃ x1 : G, ℓ ^ (e - 1) • x1 = y1 := by
    simpa [H, AddSubgroup.mem_map, nsmulAddMonoidHom_apply] using hy1_mem
  have hy2_ex : ∃ x2 : G, ℓ ^ (e - 1) • x2 = y2 := by
    simpa [H, AddSubgroup.mem_map, nsmulAddMonoidHom_apply] using hy2_mem
  rcases hy1_ex with ⟨x1, hx1⟩
  rcases hy2_ex with ⟨x2, hx2⟩
  let φ1 : ZMod (ℓ ^ e) →+ G := zmodSmulHom (ℓ ^ e) x1 (hkill x1)
  let φ2 : ZMod (ℓ ^ e) →+ G := zmodSmulHom (ℓ ^ e) x2 (hkill x2)
  let Φ : ZMod (ℓ ^ e) × ZMod (ℓ ^ e) →+ G :=
    φ1.comp (AddMonoidHom.fst _ _) + φ2.comp (AddMonoidHom.snd _ _)
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    by_contra hne
    have hkill_c : ℓ ^ e • c = 0 := by
      ext
      · change ℓ ^ e • c.1 = 0
        rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
      · change ℓ ^ e • c.2 = 0
        rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    have hex_r : ∃ r : ℕ, ℓ ^ r • c ≠ 0 ∧ ℓ ^ (r + 1) • c = 0 := by
      have h0 : ℓ ^ 0 • c ≠ 0 := by simpa using hne
      have hex : ∃ n : ℕ, ℓ ^ n • c = 0 := ⟨e, hkill_c⟩
      set n0 := Nat.find hex
      have hn0 : ℓ ^ n0 • c = 0 := Nat.find_spec hex
      have hn0_pos : 0 < n0 := by
        by_contra h0'
        have : n0 = 0 := by omega
        rw [this] at hn0
        exact h0 hn0
      refine ⟨n0 - 1, ?_, ?_⟩
      · exact Nat.find_min hex (by omega)
      · rwa [Nat.sub_add_cancel hn0_pos]
    rcases hex_r with ⟨r, hdr_ne, hdr_kill⟩
    set d := ℓ ^ r • c
    have hd_kill : ℓ • d = 0 := by
      change ℓ • (ℓ ^ r • c) = 0
      rw [← mul_nsmul, ← pow_succ]
      exact hdr_kill
    have hd_Φ : Φ d = 0 := by
      rw [show d = ℓ ^ r • c from rfl, map_nsmul, hc, smul_zero]
    have hdvd_val : ∀ z : ZMod (ℓ ^ e), ℓ • z = 0 → ℓ ^ (e - 1) ∣ z.val := by
      intro z hz
      have h0 : ((ℓ * z.val : ℕ) : ZMod (ℓ ^ e)) = 0 := by
        simpa [nsmul_eq_mul] using hz
      have hd : ℓ ^ e ∣ ℓ * z.val := (ZMod.natCast_eq_zero_iff _ _).mp h0
      have hd' : ℓ * ℓ ^ (e - 1) ∣ ℓ * z.val :=
        dvd_trans (dvd_of_eq (by rw [← pow_succ', show e - 1 + 1 = e by omega])) hd
      exact (Nat.mul_dvd_mul_iff_left hℓ.pos).mp hd'
    rcases hdvd_val d.1 (congr_arg Prod.fst hd_kill) with ⟨u1, hu1⟩
    rcases hdvd_val d.2 (congr_arg Prod.snd hd_kill) with ⟨u2, hu2⟩
    have hu1_lt : u1 < ℓ := by
      have hlt : d.1.val < ℓ ^ e := ZMod.val_lt d.1
      have heq : ℓ ^ e = ℓ ^ (e - 1) * ℓ := by rw [← pow_succ, show e - 1 + 1 = e by omega]
      rw [hu1, heq] at hlt
      exact (Nat.mul_lt_mul_left (pow_pos hℓ.pos _)).mp hlt
    have hu2_lt : u2 < ℓ := by
      have hlt : d.2.val < ℓ ^ e := ZMod.val_lt d.2
      have heq : ℓ ^ e = ℓ ^ (e - 1) * ℓ := by rw [← pow_succ, show e - 1 + 1 = e by omega]
      rw [hu2, heq] at hlt
      exact (Nat.mul_lt_mul_left (pow_pos hℓ.pos _)).mp hlt
    have hlin : u1 • y1 + u2 • y2 = 0 := by
      have : Φ d = d.1.val • x1 + d.2.val • x2 := rfl
      rw [this, hu1, hu2, mul_nsmul, mul_nsmul, hx1, hx2] at hd_Φ
      exact hd_Φ
    by_cases hu2_0 : u2 = 0
    · subst hu2_0
      simp only [zero_smul, add_zero] at hlin
      by_cases hu1_0 : u1 = 0
      · subst hu1_0
        have hd1 : d.1 = 0 := by apply ZMod.val_injective; simp [hu1]
        have hd2 : d.2 = 0 := by apply ZMod.val_injective; simp [hu2]
        exact hdr_ne (Prod.ext hd1 hd2)
      · have hcop : Nat.Coprime u1 ℓ :=
          ((hℓ.coprime_iff_not_dvd).mpr
            (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hu1_0) hu1_lt)).symm
        have hbez : (1 : ℤ) = (u1 : ℤ) * Nat.gcdA u1 ℓ + (ℓ : ℤ) * Nat.gcdB u1 ℓ := by
          have := Nat.gcd_eq_gcd_ab u1 ℓ
          rw [hcop.gcd_eq_one, Nat.cast_one] at this
          exact this
        have hy1_0 : y1 = 0 := by
          have h1 : (1 : ℤ) • y1 = ((u1 : ℤ) * Nat.gcdA u1 ℓ + (ℓ : ℤ) * Nat.gcdB u1 ℓ) • y1 := by
            rw [← hbez]
          rw [one_zsmul, add_zsmul, mul_comm (u1 : ℤ), mul_comm (ℓ : ℤ), mul_zsmul, mul_zsmul] at h1
          have ha : (u1 : ℤ) • y1 = 0 := by simpa using hlin
          have hb : (ℓ : ℤ) • y1 = 0 := by simpa using hy1_kill
          rw [ha, hb, smul_zero, smul_zero, add_zero] at h1
          exact h1
        exact hy1_ne hy1_0
    · have hcop : Nat.Coprime u2 ℓ :=
        ((hℓ.coprime_iff_not_dvd).mpr
          (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hu2_0) hu2_lt)).symm
      have hbez : (1 : ℤ) = (u2 : ℤ) * Nat.gcdA u2 ℓ + (ℓ : ℤ) * Nat.gcdB u2 ℓ := by
        have := Nat.gcd_eq_gcd_ab u2 ℓ
        rw [hcop.gcd_eq_one, Nat.cast_one] at this
        exact this
      have hy2_kill : ℓ • y2 = 0 := hH_em1_sub y2 hy2_mem
      have hy2_in : y2 ∈ AddSubgroup.zmultiples y1 := by
        have h1 : (1 : ℤ) • y2 = ((u2 : ℤ) * Nat.gcdA u2 ℓ + (ℓ : ℤ) * Nat.gcdB u2 ℓ) • y2 := by
          rw [← hbez]
        rw [one_zsmul, add_zsmul, mul_comm (u2 : ℤ), mul_comm (ℓ : ℤ), mul_zsmul, mul_zsmul] at h1
        have hu2y2 : (u2 : ℤ) • y2 = -((u1 : ℤ) • y1) := by
          have : (u1 : ℤ) • y1 + (u2 : ℤ) • y2 = 0 := by simpa using hlin
          exact eq_neg_of_add_eq_zero_right this
        have hℓy2 : (ℓ : ℤ) • y2 = 0 := by simpa using hy2_kill
        rw [hu2y2, hℓy2, smul_zero, add_zero, smul_neg, ← mul_zsmul, ← neg_zsmul] at h1
        exact ⟨-(Nat.gcdA u2 ℓ * (u1 : ℤ)), h1.symm⟩
      exact hy2_nmem hy2_in
  have hcard_eq : Fintype.card (ZMod (ℓ ^ e) × ZMod (ℓ ^ e)) = Fintype.card G := by
    rw [Fintype.card_prod, ZMod.card, ← sq, ← Nat.card_eq_fintype_card, hcard]
  have hbij : Function.Bijective Φ :=
    (Fintype.bijective_iff_injective_and_card Φ).mpr ⟨hinj, hcard_eq⟩
  exact ⟨(AddEquiv.ofBijective Φ hbij).symm⟩

private lemma coprime_card_of_kill {G : Type*} [AddCommGroup G] [Fintype G]
    {b c : ℕ} (hcop : Nat.Coprime b c) (hkill : ∀ x : G, b • x = 0) :
    Nat.Coprime (Nat.card G) c := by
  refine Nat.coprime_of_dvd fun q hq hqG hqc => ?_
  have : Fact q.Prime := ⟨hq⟩
  rw [Nat.card_eq_fintype_card] at hqG
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card q hqG
  have hd : addOrderOf x ∣ b := addOrderOf_dvd_of_nsmul_eq_zero (hkill x)
  rw [hx] at hd
  exact hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd hqc)

lemma finite_abelian_iso_zmod_prod :
    ∀ a : ℕ, 0 < a →
      ∀ (G : Type*) [AddCommGroup G] [Fintype G],
        Nat.card G = a ^ 2 →
        (∀ x : G, a • x = 0) →
        (∀ ℓ : ℕ, ℓ.Prime → Nat.card {x : G // ℓ • x = 0} ≤ ℓ ^ 2) →
        Nonempty (G ≃+ ZMod a × ZMod a) := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro ha G _ _ hcard hkill htors
    by_cases ha1 : a = 1
    · subst ha1
      have hsubG : Subsingleton G := by
        rw [Nat.card_eq_fintype_card] at hcard
        exact Fintype.card_le_one_iff_subsingleton.mp (by omega)
      exact ⟨{ toFun := fun _ => 0, invFun := fun _ => 0,
               left_inv := fun _ => Subsingleton.elim _ _,
               right_inv := fun _ => Subsingleton.elim _ _,
               map_add' := fun _ _ => Subsingleton.elim _ _ }⟩
    have ha2 : 2 ≤ a := by omega
    set ℓ := a.minFac
    have hℓ : ℓ.Prime := Nat.minFac_prime (by omega)
    have hℓ_dvd : ℓ ∣ a := Nat.minFac_dvd a
    set e := a.factorization ℓ
    have he : 1 ≤ e := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
      (Nat.mem_primeFactors.mpr ⟨hℓ, hℓ_dvd, by omega⟩))
    have hpe_dvd : ℓ ^ e ∣ a := Nat.ordProj_dvd a ℓ
    set c := a / ℓ ^ e
    have hac : ℓ ^ e * c = a := Nat.mul_div_cancel' hpe_dvd
    have hc_pos : 0 < c :=
      Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hac; omega
    have hcop : Nat.Coprime (ℓ ^ e) c := by
      refine Nat.Coprime.pow_left e ?_
      rw [hℓ.coprime_iff_not_dvd]
      intro hd
      have hpe1 : ℓ ^ (e + 1) ∣ a := by
        rcases hd with ⟨m, hm⟩
        refine ⟨m, ?_⟩
        rw [← hac, hm, pow_succ]; ring
      have hle := (Nat.Prime.pow_dvd_iff_le_factorization hℓ (by omega : a ≠ 0)).mp hpe1
      omega
    by_cases hc1 : c = 1
    · have ha_eq : a = ℓ ^ e := by rw [← hac, hc1, mul_one]
      rw [ha_eq] at hcard hkill ⊢
      exact iso_zmod_prod_prime_pow hℓ he hcard hkill (htors ℓ hℓ)
    · classical
      let b := ℓ ^ e
      have hb_pos : 0 < b := pow_pos hℓ.pos e
      have hb_lt : b < a := by
        have hbc : b * c = a := hac
        have : 2 ≤ c := by omega
        nlinarith
      have hc_lt : c < a := by
        have hbc : b * c = a := hac
        have : 2 ≤ b := by
          calc 2 ≤ ℓ := hℓ.two_le
            _ = ℓ ^ 1 := (pow_one ℓ).symm
            _ ≤ ℓ ^ e := Nat.pow_le_pow_right hℓ.pos he
        nlinarith
      let Gb : AddSubgroup G :=
        { carrier := {x : G | b • x = 0}
          add_mem' := fun hx hy => by
            simp only [Set.mem_ofPred_eq] at hx hy ⊢
            rw [smul_add, hx, hy, add_zero]
          zero_mem' := by simp
          neg_mem' := fun hx => by
            simp only [Set.mem_ofPred_eq] at hx ⊢
            rw [smul_neg, hx, neg_zero] }
      let Gc : AddSubgroup G :=
        { carrier := {x : G | c • x = 0}
          add_mem' := fun hx hy => by
            simp only [Set.mem_ofPred_eq] at hx hy ⊢
            rw [smul_add, hx, hy, add_zero]
          zero_mem' := by simp
          neg_mem' := fun hx => by
            simp only [Set.mem_ofPred_eq] at hx ⊢
            rw [smul_neg, hx, neg_zero] }
      have hbez : (b : ℤ) * Nat.gcdA b c + (c : ℤ) * Nat.gcdB b c = 1 := by
        have := Nat.gcd_eq_gcd_ab b c
        rw [hcop.gcd_eq_one, Nat.cast_one] at this
        linarith
      set u := Nat.gcdA b c
      set v := Nat.gcdB b c
      let eSplit : G ≃+ Gb × Gc :=
        { toFun := fun x =>
            (⟨(v * (c : ℤ)) • x, by
              change b • ((v * (c : ℤ)) • x) = 0
              rw [← natCast_zsmul, ← mul_zsmul, mul_comm (b : ℤ), mul_assoc, mul_comm (c : ℤ),
                ← Nat.cast_mul, hac, mul_zsmul, natCast_zsmul, hkill x, smul_zero]⟩,
             ⟨(u * (b : ℤ)) • x, by
              change c • ((u * (b : ℤ)) • x) = 0
              rw [← natCast_zsmul, ← mul_zsmul, mul_comm (c : ℤ), mul_assoc,
                ← Nat.cast_mul, hac, mul_zsmul, natCast_zsmul, hkill x, smul_zero]⟩)
          invFun := fun yz => (yz.1 : G) + (yz.2 : G)
          left_inv := fun x => by
            change (v * (c : ℤ)) • x + (u * (b : ℤ)) • x = x
            rw [← add_zsmul]
            have : v * (c : ℤ) + u * (b : ℤ) = 1 := by linarith
            rw [this, one_zsmul]
          right_inv := fun ⟨⟨y, hy⟩, ⟨z, hz⟩⟩ => by
            ext
            · change (v * (c : ℤ)) • (y + z) = y
              rw [smul_add]
              have hcz : (v * (c : ℤ)) • z = 0 := by
                rw [mul_zsmul, natCast_zsmul, hz, smul_zero]
              have hby : (u * (b : ℤ)) • y = 0 := by
                rw [mul_zsmul, natCast_zsmul, hy, smul_zero]
              have h1 : (v * (c : ℤ)) • y + (u * (b : ℤ)) • y = y := by
                rw [← add_zsmul]
                have : v * (c : ℤ) + u * (b : ℤ) = 1 := by linarith
                rw [this, one_zsmul]
              rw [hcz, add_zero]
              rw [hby, add_zero] at h1
              exact h1
            · change (u * (b : ℤ)) • (y + z) = z
              rw [smul_add]
              have hby : (u * (b : ℤ)) • y = 0 := by
                rw [mul_zsmul, natCast_zsmul, hy, smul_zero]
              have hcz : (v * (c : ℤ)) • z = 0 := by
                rw [mul_zsmul, natCast_zsmul, hz, smul_zero]
              have h1 : (v * (c : ℤ)) • z + (u * (b : ℤ)) • z = z := by
                rw [← add_zsmul]
                have : v * (c : ℤ) + u * (b : ℤ) = 1 := by linarith
                rw [this, one_zsmul]
              rw [hby, zero_add]
              rw [hcz, zero_add] at h1
              exact h1
          map_add' := fun x y => by
            ext <;> simp [smul_add] }
      have hcard_prod : Nat.card Gb * Nat.card Gc = b ^ 2 * c ^ 2 := by
        rw [← Nat.card_prod, ← Nat.card_congr eSplit.toEquiv, hcard, ← mul_pow, hac]
      have hkill_b : ∀ x : Gb, b • x = 0 := fun x => Subtype.ext x.2
      have hkill_c : ∀ x : Gc, c • x = 0 := fun x => Subtype.ext x.2
      have hcop_Gb_c : Nat.Coprime (Nat.card Gb) (c ^ 2) :=
        (coprime_card_of_kill hcop hkill_b).pow_right 2
      have hcop_Gc_b : Nat.Coprime (Nat.card Gc) (b ^ 2) :=
        (coprime_card_of_kill hcop.symm hkill_c).pow_right 2
      have hdvd_b : Nat.card Gb ∣ b ^ 2 :=
        hcop_Gb_c.dvd_of_dvd_mul_right ⟨Nat.card Gc, hcard_prod.symm⟩
      have hdvd_c : Nat.card Gc ∣ c ^ 2 :=
        hcop_Gc_b.dvd_of_dvd_mul_left ⟨Nat.card Gb, hcard_prod.symm.trans (mul_comm _ _)⟩
      have hcard_b : Nat.card Gb = b ^ 2 := by
        have hle_b := Nat.le_of_dvd (pow_pos hb_pos 2) hdvd_b
        have hle_c := Nat.le_of_dvd (pow_pos hc_pos 2) hdvd_c
        nlinarith
      have hcard_c : Nat.card Gc = c ^ 2 := by
        have hle_b := Nat.le_of_dvd (pow_pos hb_pos 2) hdvd_b
        have hle_c := Nat.le_of_dvd (pow_pos hc_pos 2) hdvd_c
        nlinarith
      have htors_b : ∀ q : ℕ, q.Prime → Nat.card {x : Gb // q • x = 0} ≤ q ^ 2 := by
        intro q hq
        let f : {x : Gb // q • x = 0} → {x : G // q • x = 0} := fun x =>
          ⟨x.1.1, congr_arg Subtype.val x.2⟩
        have hinj : Function.Injective f := fun x y h => by
          have h1 : x.1.1 = y.1.1 := congr_arg (fun z : {z : G // q • z = 0} => z.1) h
          exact Subtype.ext (Subtype.ext h1)
        rw [Nat.card_eq_fintype_card]
        exact (Fintype.card_le_of_injective f hinj).trans
          (by rw [← Nat.card_eq_fintype_card]; exact htors q hq)
      have htors_c : ∀ q : ℕ, q.Prime → Nat.card {x : Gc // q • x = 0} ≤ q ^ 2 := by
        intro q hq
        let f : {x : Gc // q • x = 0} → {x : G // q • x = 0} := fun x =>
          ⟨x.1.1, congr_arg Subtype.val x.2⟩
        have hinj : Function.Injective f := fun x y h => by
          have h1 : x.1.1 = y.1.1 := congr_arg (fun z : {z : G // q • z = 0} => z.1) h
          exact Subtype.ext (Subtype.ext h1)
        rw [Nat.card_eq_fintype_card]
        exact (Fintype.card_le_of_injective f hinj).trans
          (by rw [← Nat.card_eq_fintype_card]; exact htors q hq)
      obtain ⟨eb⟩ := ih b hb_lt hb_pos Gb hcard_b hkill_b htors_b
      obtain ⟨ec⟩ := ih c hc_lt hc_pos Gc hcard_c hkill_c htors_c
      have : NeZero b := ⟨hb_pos.ne'⟩
      have : NeZero c := ⟨hc_pos.ne'⟩
      have hcrt : ZMod a ≃+ ZMod b × ZMod c := by
        rw [← hac]
        exact (ZMod.chineseRemainder hcop).toAddEquiv
      let eProd : (ZMod b × ZMod b) × (ZMod c × ZMod c) ≃+ ZMod a × ZMod a :=
        { toFun := fun ⟨⟨x1, x2⟩, ⟨y1, y2⟩⟩ => (hcrt.symm (x1, y1), hcrt.symm (x2, y2))
          invFun := fun ⟨z1, z2⟩ => (((hcrt z1).1, (hcrt z2).1), ((hcrt z1).2, (hcrt z2).2))
          left_inv := fun ⟨⟨x1, x2⟩, ⟨y1, y2⟩⟩ => by simp
          right_inv := fun ⟨z1, z2⟩ => by simp
          map_add' := fun ⟨⟨x1, x2⟩, ⟨y1, y2⟩⟩ ⟨⟨x1', x2'⟩, ⟨y1', y2'⟩⟩ => by
            ext <;> simp [← map_add] }
      exact ⟨eSplit.trans ((eb.prodCongr ec).trans eProd)⟩

end FiniteAbelian

/-! ### Part 4: Specialization homomorphism `E_f →+ E(𝔽_p)`, `a`-torsion, and `ℓ`-torsion bound -/

section Specialization

open Polynomial
open Classical

variable {p a : ℕ} [Fact p.Prime]

private lemma e_eq_of_ns {x y : ZMod p}
    (h : (OMA.S_mo_275852.E p).toAffine.Nonsingular x y) :
    y ^ 2 = x ^ 3 - x := by
  have heq := (WeierstrassCurve.Affine.nonsingular_iff ..).mp h |>.1
  rw [WeierstrassCurve.Affine.equation_iff] at heq
  dsimp [OMA.S_mo_275852.E, WeierstrassCurve.toAffine] at heq
  linear_combination heq

private lemma e_negY (x y : ZMod p) :
    (OMA.S_mo_275852.E p).toAffine.negY x y = -y := by
  simp [WeierstrassCurve.Affine.negY, OMA.S_mo_275852.E, WeierstrassCurve.toAffine]

private lemma e_neg_some (hp8 : p % 8 = 1) {x y : ZMod p}
    (h : (OMA.S_mo_275852.E p).toAffine.Nonsingular x y) :
    -(WeierstrassCurve.Affine.Point.some x y h) =
      WeierstrassCurve.Affine.Point.some x (-y)
        (nonsingular_of_eq hp8 (by have := e_eq_of_ns h; linear_combination this)) := by
  change WeierstrassCurve.Affine.Point.some x ((OMA.S_mo_275852.E p).toAffine.negY x y) _ = _
  congr 1
  exact e_negY x y

private lemma e_addX (x1 x2 L : ZMod p) :
    (OMA.S_mo_275852.E p).toAffine.addX x1 x2 L = L ^ 2 - x1 - x2 := by
  simp [WeierstrassCurve.Affine.addX, OMA.S_mo_275852.E, WeierstrassCurve.toAffine]

private lemma e_addY (x1 x2 y1 L : ZMod p) :
    (OMA.S_mo_275852.E p).toAffine.addY x1 x2 y1 L = -(L * (L ^ 2 - x1 - x2 - x1) + y1) := by
  dsimp [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
    WeierstrassCurve.Affine.addX, OMA.S_mo_275852.E, WeierstrassCurve.toAffine]
  ring

private lemma e_slope_of_X_ne {x1 x2 : ZMod p} (y1 y2 : ZMod p) (hx : x1 ≠ x2) :
    (OMA.S_mo_275852.E p).toAffine.slope x1 x2 y1 y2 = (y1 - y2) / (x1 - x2) := by
  unfold WeierstrassCurve.Affine.slope
  simp [hx]

private lemma e_slope_of_Y_ne (x1 : ZMod p) {y1 : ZMod p} (hy : y1 ≠ -y1) :
    (OMA.S_mo_275852.E p).toAffine.slope x1 x1 y1 y1 = (3 * x1 ^ 2 - 1) / (2 * y1) := by
  rw [e_eq_eparam, eparam_slope_of_Y_ne (1 : ZMod p) x1 hy]
  congr 1 <;> ring

private lemma e_add_of_Y_eq {x1 y1 y2 : ZMod p}
    (h1 : (OMA.S_mo_275852.E p).toAffine.Nonsingular x1 y1)
    (h2 : (OMA.S_mo_275852.E p).toAffine.Nonsingular x1 y2) (hy : y1 = -y2) :
    WeierstrassCurve.Affine.Point.some x1 y1 h1 +
      WeierstrassCurve.Affine.Point.some x1 y2 h2 = 0 := by
  have hy' : y1 = (OMA.S_mo_275852.E p).toAffine.negY x1 y2 := by rwa [e_negY]
  change WeierstrassCurve.Affine.Point.add _ _ = _
  simp only [WeierstrassCurve.Affine.Point.add]
  split_ifs with h
  · rfl
  · exact absurd ⟨trivial, hy'⟩ h

private lemma e_add_of_X_ne (hp8 : p % 8 = 1) {x1 y1 x2 y2 : ZMod p}
    (h1 : (OMA.S_mo_275852.E p).toAffine.Nonsingular x1 y1)
    (h2 : (OMA.S_mo_275852.E p).toAffine.Nonsingular x2 y2) (hx : x1 ≠ x2) :
    let L := (y1 - y2) / (x1 - x2)
    let x3 := L ^ 2 - x1 - x2
    let y3 := -(L * (x3 - x1) + y1)
    ∃ h3, WeierstrassCurve.Affine.Point.some x1 y1 h1 +
          WeierstrassCurve.Affine.Point.some x2 y2 h2 =
          WeierstrassCurve.Affine.Point.some x3 y3 h3 := by
  intro L x3 y3
  have heq1 := e_eq_of_ns h1
  have heq2 := e_eq_of_ns h2
  have hsub : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx
  have hL : L * (x1 - x2) = y1 - y2 := div_mul_cancel₀ _ hsub
  have hA : (2 * L * y1 - 2 * L ^ 2 * x1 + 1 + (x1 * x2 + x1 * x3 + x2 * x3)) * (x1 - x2) = 0 := by
    have h1' : (L * (x1 - x1) + y1) ^ 2 - (x1 ^ 3 - x1) = 0 := by
      simp only [sub_self, mul_zero, zero_add]; linear_combination heq1
    have h2' : (L * (x2 - x1) + y1) ^ 2 - (x2 ^ 3 - x2) = 0 := by
      have hLy : L * (x2 - x1) + y1 = y2 := by linear_combination -hL
      rw [hLy]; linear_combination heq2
    dsimp only [x3]
    linear_combination h1' - h2'
  have hA0 : 2 * L * y1 - 2 * L ^ 2 * x1 + 1 + (x1 * x2 + x1 * x3 + x2 * x3) = 0 :=
    (mul_eq_zero.mp hA).resolve_right hsub
  have hB0 : (y1 - L * x1) ^ 2 - x1 * x2 * x3 = 0 := by
    have h1' : (L * (x1 - x1) + y1) ^ 2 - (x1 ^ 3 - x1) = 0 := by
      simp only [sub_self, mul_zero, zero_add]; linear_combination heq1
    dsimp only [x3] at hA0 ⊢
    linear_combination h1' - x1 * hA0
  have heq3 : y3 ^ 2 = x3 ^ 3 - x3 := by
    dsimp only [y3, x3] at hA0 hB0 ⊢
    linear_combination (L ^ 2 - x1 - x2) * hA0 + hB0
  have h3 : (OMA.S_mo_275852.E p).toAffine.Nonsingular x3 y3 := nonsingular_of_eq hp8 heq3
  refine ⟨h3, ?_⟩
  have hcond : ¬ (x1 = x2 ∧ y1 = (OMA.S_mo_275852.E p).toAffine.negY x2 y2) := fun h => hx h.1
  change WeierstrassCurve.Affine.Point.add _ _ = _
  simp only [WeierstrassCurve.Affine.Point.add]
  split_ifs with h
  · exact absurd h hcond
  · congr 1
    · rw [e_addX, e_slope_of_X_ne y1 y2 hx]
    · rw [e_addY, e_slope_of_X_ne y1 y2 hx]

private lemma e_add_self_of_Y_ne (hp8 : p % 8 = 1) {x1 y1 : ZMod p}
    (h1 : (OMA.S_mo_275852.E p).toAffine.Nonsingular x1 y1) (hy : y1 ≠ -y1) :
    let L := (3 * x1 ^ 2 - 1) / (2 * y1)
    let x3 := L ^ 2 - 2 * x1
    let y3 := -(L * (x3 - x1) + y1)
    ∃ h3, WeierstrassCurve.Affine.Point.some x1 y1 h1 +
          WeierstrassCurve.Affine.Point.some x1 y1 h1 =
          WeierstrassCurve.Affine.Point.some x3 y3 h3 := by
  intro L x3 y3
  have h2F := zmod_two_ne_zero (p := p) hp8
  have hy' : y1 ≠ (OMA.S_mo_275852.E p).toAffine.negY x1 y1 := by rwa [e_negY]
  have hy0 : y1 ≠ 0 := fun h0 => hy (by simp [h0])
  have h2y : 2 * y1 ≠ 0 := mul_ne_zero h2F hy0
  have heq1 := e_eq_of_ns h1
  have hL : 2 * L * y1 = 3 * x1 ^ 2 - 1 := by
    have : L * (2 * y1) = 3 * x1 ^ 2 - 1 := div_mul_cancel₀ _ h2y
    linear_combination this
  have heq3 : y3 ^ 2 = x3 ^ 3 - x3 := by
    dsimp only [y3, x3]
    linear_combination heq1 + (L ^ 2 - 3 * x1) * hL
  have h3 : (OMA.S_mo_275852.E p).toAffine.Nonsingular x3 y3 := nonsingular_of_eq hp8 heq3
  refine ⟨h3, ?_⟩
  change WeierstrassCurve.Affine.Point.add _ _ = _
  simp only [WeierstrassCurve.Affine.Point.add]
  split_ifs with h
  · exact absurd h.2 hy'
  · congr 1
    · rw [e_addX, e_slope_of_Y_ne x1 hy]; ring
    · rw [e_addY, e_slope_of_Y_ne x1 hy]; dsimp only [y3, x3, L]; ring

noncomputable def ePointEquiv (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 1) :
    Option { xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 - xy.1 } ≃
      (OMA.S_mo_275852.E p).toAffine.Point :=
  { toFun := fun o => match o with
      | none => .zero
      | some ⟨⟨x, y⟩, hxy⟩ => .some x y (nonsingular_of_eq hp8 hxy)
    invFun := fun P => match P with
      | .zero => none
      | .some x y h => some ⟨(x, y), e_eq_of_ns h⟩
    left_inv := fun o => by cases o <;> rfl
    right_inv := fun P => by cases P <;> rfl }

/-! #### Self-contained vanishing order `ordAt` and `vAt` valuation on `RatFunc (ZMod p)` -/

private lemma exists_ordAt {F : Type*} [Field F] (x0 : F) {P : Polynomial F} (hP : P ≠ 0) :
    ∃ (k : ℕ) (Q : Polynomial F), P = (Polynomial.X - Polynomial.C x0) ^ k * Q ∧ Q.eval x0 ≠ 0 := by
  have hrec : ∀ n : ℕ, ∀ P : Polynomial F, P.natDegree = n → P ≠ 0 →
      ∃ (k : ℕ) (Q : Polynomial F), P = (Polynomial.X - Polynomial.C x0) ^ k * Q ∧ Q.eval x0 ≠ 0 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro P hdeg hPne
      by_cases hev : P.eval x0 = 0
      · obtain ⟨P1, hP1⟩ := Polynomial.dvd_iff_isRoot.mpr hev
        have hP1_ne : P1 ≠ 0 := fun h0 => hPne (by rw [hP1, h0, mul_zero])
        have hdeg_lt : P1.natDegree < n := by
          have hd := congr_arg Polynomial.natDegree hP1
          rw [hdeg, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero x0) hP1_ne,
            Polynomial.natDegree_X_sub_C] at hd
          omega
        obtain ⟨k, Q, hQ, hQev⟩ := ih P1.natDegree hdeg_lt P1 rfl hP1_ne
        refine ⟨k + 1, Q, ?_, hQev⟩
        rw [hP1, hQ, pow_succ']; ring
      · exact ⟨0, P, by simp, hev⟩
  exact hrec P.natDegree P rfl hP

private lemma ordAt_unique {F : Type*} [Field F] {x0 : F} {k1 k2 : ℕ} {Q1 Q2 : Polynomial F}
    (heq : (Polynomial.X - Polynomial.C x0) ^ k1 * Q1 = (Polynomial.X - Polynomial.C x0) ^ k2 * Q2)
    (h1 : Q1.eval x0 ≠ 0) (h2 : Q2.eval x0 ≠ 0) : k1 = k2 := by
  set q := Polynomial.X - Polynomial.C x0
  have hq_ne : q ≠ 0 := Polynomial.X_sub_C_ne_zero x0
  rcases lt_trichotomy k1 k2 with hlt | hEq | hgt
  · exfalso
    have hsplit : q ^ k2 = q ^ k1 * q ^ (k2 - k1) := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
    have hcancel : Q1 = q ^ (k2 - k1) * Q2 :=
      mul_left_cancel₀ (pow_ne_zero k1 hq_ne) (by rw [heq, hsplit, mul_assoc])
    have hev := congr_arg (Polynomial.eval x0) hcancel
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, q, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_pow (by omega : k2 - k1 ≠ 0),
      zero_mul] at hev
    exact h1 hev
  · exact hEq
  · exfalso
    have hsplit : q ^ k1 = q ^ k2 * q ^ (k1 - k2) := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hgt)]
    have hcancel : Q2 = q ^ (k1 - k2) * Q1 :=
      mul_left_cancel₀ (pow_ne_zero k2 hq_ne) (by rw [← heq, hsplit, mul_assoc])
    have hev := congr_arg (Polynomial.eval x0) hcancel
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, q, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_pow (by omega : k1 - k2 ≠ 0),
      zero_mul] at hev
    exact h2 hev

private noncomputable def ordAt {F : Type*} [Field F] (x0 : F) (P : Polynomial F) : ℕ :=
  if h : P = 0 then 0 else Classical.choose (exists_ordAt x0 h)

private lemma ordAt_spec {F : Type*} [Field F] (x0 : F) {P : Polynomial F} (hP : P ≠ 0) :
    ∃ Q : Polynomial F, P = (Polynomial.X - Polynomial.C x0) ^ ordAt x0 P * Q ∧ Q.eval x0 ≠ 0 := by
  simp only [ordAt, dif_neg hP]
  exact Classical.choose_spec (exists_ordAt x0 hP)

private lemma ordAt_eq_of_eq {F : Type*} [Field F] (x0 : F) {P Q : Polynomial F} {k : ℕ}
    (heq : P = (Polynomial.X - Polynomial.C x0) ^ k * Q) (hQ : Q.eval x0 ≠ 0) :
    ordAt x0 P = k := by
  have hQ_ne : Q ≠ 0 := fun h0 => hQ (by rw [h0, Polynomial.eval_zero])
  have hP_ne : P ≠ 0 := by
    rw [heq]; exact mul_ne_zero (pow_ne_zero k (Polynomial.X_sub_C_ne_zero x0)) hQ_ne
  obtain ⟨Q', hQ', hQ'ev⟩ := ordAt_spec x0 hP_ne
  exact ordAt_unique (hQ'.symm.trans heq) hQ'ev hQ

private lemma ordAt_eq_zero_iff {F : Type*} [Field F] (x0 : F) {P : Polynomial F} (hP : P ≠ 0) :
    ordAt x0 P = 0 ↔ P.eval x0 ≠ 0 := by
  constructor
  · intro h0
    obtain ⟨Q, hQ, hQev⟩ := ordAt_spec x0 hP
    rw [h0, pow_zero, one_mul] at hQ
    rwa [hQ]
  · intro hev
    exact ordAt_eq_of_eq x0 (by simp : P = (Polynomial.X - Polynomial.C x0) ^ 0 * P) hev

private lemma ordAt_pos_iff {F : Type*} [Field F] (x0 : F) {P : Polynomial F} (hP : P ≠ 0) :
    0 < ordAt x0 P ↔ P.eval x0 = 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, ordAt_eq_zero_iff x0 hP, not_not]

private lemma ordAt_C {F : Type*} [Field F] (x0 : F) {c : F} (hc : c ≠ 0) :
    ordAt x0 (Polynomial.C c) = 0 :=
  (ordAt_eq_zero_iff x0 (Polynomial.C_ne_zero.mpr hc)).mpr (by simpa using hc)

private lemma ordAt_one {F : Type*} [Field F] (x0 : F) : ordAt x0 (1 : Polynomial F) = 0 := by
  rw [← map_one Polynomial.C]; exact ordAt_C x0 one_ne_zero

private lemma ordAt_neg {F : Type*} [Field F] (x0 : F) (P : Polynomial F) :
    ordAt x0 (-P) = ordAt x0 P := by
  by_cases hP : P = 0
  · subst hP; simp
  · obtain ⟨Q, hQ, hQev⟩ := ordAt_spec x0 hP
    set k := ordAt x0 P
    exact ordAt_eq_of_eq x0 (show -P = (Polynomial.X - Polynomial.C x0) ^ k * (-Q) by
      rw [hQ]; ring) (by simpa using neg_ne_zero.mpr hQev)

private lemma ordAt_mul {F : Type*} [Field F] (x0 : F) {P Q : Polynomial F}
    (hP : P ≠ 0) (hQ : Q ≠ 0) :
    ordAt x0 (P * Q) = ordAt x0 P + ordAt x0 Q := by
  obtain ⟨P1, hP1, hP1ev⟩ := ordAt_spec x0 hP
  obtain ⟨Q1, hQ1, hQ1ev⟩ := ordAt_spec x0 hQ
  set k1 := ordAt x0 P
  set k2 := ordAt x0 Q
  have hmul : P * Q = (Polynomial.X - Polynomial.C x0) ^ (k1 + k2) * (P1 * Q1) := by
    rw [hP1, hQ1, pow_add]; ring
  exact ordAt_eq_of_eq x0 hmul (by rw [Polynomial.eval_mul]; exact mul_ne_zero hP1ev hQ1ev)

private lemma pow_dvd_of_le_ordAt {F : Type*} [Field F] (x0 : F) {P : Polynomial F} {k : ℕ}
    (hP : P ≠ 0) (hk : k ≤ ordAt x0 P) : (Polynomial.X - Polynomial.C x0) ^ k ∣ P := by
  obtain ⟨Q, hQ, _⟩ := ordAt_spec x0 hP
  set m := ordAt x0 P
  refine ⟨(Polynomial.X - Polynomial.C x0) ^ (m - k) * Q, ?_⟩
  rw [hQ, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hk]

private lemma ordAt_ge_of_pow_dvd {F : Type*} [Field F] (x0 : F) {P : Polynomial F} {k : ℕ}
    (hP : P ≠ 0) (hdvd : (Polynomial.X - Polynomial.C x0) ^ k ∣ P) : k ≤ ordAt x0 P := by
  obtain ⟨Q, hQ, hQev⟩ := ordAt_spec x0 hP
  set m := ordAt x0 P
  rcases hdvd with ⟨R, hR⟩
  by_contra hlt
  push Not at hlt
  set q := Polynomial.X - Polynomial.C x0
  have hq_ne : q ≠ 0 := Polynomial.X_sub_C_ne_zero x0
  have hsplit : q ^ k = q ^ m * q ^ (k - m) := by
    rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
  have hcancel : Q = q ^ (k - m) * R :=
    mul_left_cancel₀ (pow_ne_zero m hq_ne) (by rw [← hQ, hR, hsplit, mul_assoc])
  have hev := congr_arg (Polynomial.eval x0) hcancel
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, q, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_pow (by omega : k - m ≠ 0),
    zero_mul] at hev
  exact hQev hev

private lemma ordAt_add_ge {F : Type*} [Field F] (x0 : F) {P Q : Polynomial F}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hPQ : P + Q ≠ 0) :
    min (ordAt x0 P) (ordAt x0 Q) ≤ ordAt x0 (P + Q) := by
  apply ordAt_ge_of_pow_dvd x0 hPQ
  exact dvd_add (pow_dvd_of_le_ordAt x0 hP (min_le_left _ _))
    (pow_dvd_of_le_ordAt x0 hQ (min_le_right _ _))

/-- Valuation `v_{x0}(u/v) = ord_{x0}(u) - ord_{x0}(v)` on `RatFunc (ZMod p)`. -/
noncomputable def vAt (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 1) (x0 : ZMod p) :
    SimpleVal (RatFunc (ZMod p)) where
  val r := (ordAt x0 r.num : ℤ) - (ordAt x0 r.denom : ℤ)
  val_one := by
    have hinj := IsFractionRing.injective (Polynomial (ZMod p)) (RatFunc (ZMod p))
    have hnd := RatFunc.num_div_denom (1 : RatFunc (ZMod p))
    have hd := RatFunc.denom_ne_zero (1 : RatFunc (ZMod p))
    have hd_rf : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p))
        (1 : RatFunc (ZMod p)).denom ≠ 0 := fun h => hd (hinj (by rw [map_zero]; exact h))
    have heq : (1 : RatFunc (ZMod p)).num = (1 : RatFunc (ZMod p)).denom :=
      hinj ((div_eq_one_iff_eq hd_rf).mp hnd)
    rw [heq]; ring
  val_two := by
    have h2F := zmod_two_ne_zero (p := p) hp8
    have h2 : (2 : RatFunc (ZMod p)) =
        algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) (Polynomial.C (2 : ZMod p)) /
        algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) 1 := by
      rw [poly_C_two, map_ofNat, map_one, div_one]
    have hinj := IsFractionRing.injective (Polynomial (ZMod p)) (RatFunc (ZMod p))
    have hnd := (RatFunc.num_div_denom (2 : RatFunc (ZMod p))).trans h2
    have hd := RatFunc.denom_ne_zero (2 : RatFunc (ZMod p))
    have hd_rf : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p))
        (2 : RatFunc (ZMod p)).denom ≠ 0 := fun h => hd (hinj (by rw [map_zero]; exact h))
    have hcross : (2 : RatFunc (ZMod p)).num =
        Polynomial.C (2 : ZMod p) * (2 : RatFunc (ZMod p)).denom := by
      apply hinj
      have := (div_eq_div_iff hd_rf (by simp : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) 1 ≠ 0)).mp hnd
      simpa [map_mul] using this
    rw [hcross, ordAt_mul x0 (Polynomial.C_ne_zero.mpr h2F) hd, ordAt_C x0 h2F, zero_add]
    ring
  val_neg x := by
    have hinj := IsFractionRing.injective (Polynomial (ZMod p)) (RatFunc (ZMod p))
    have hnd1 := RatFunc.num_div_denom x
    have hnd2 := RatFunc.num_div_denom (-x)
    have hd1 := RatFunc.denom_ne_zero x
    have hd2 := RatFunc.denom_ne_zero (-x)
    by_cases hx : x = 0
    · subst hx; simp
    · have hn1 : x.num ≠ 0 := fun h0 => hx (by rw [← hnd1, h0, map_zero, zero_div])
      have hn2 : (-x).num ≠ 0 := fun h0 => hx (neg_eq_zero.mp (by rw [← hnd2, h0, map_zero, zero_div]))
      have hd1_rf : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) x.denom ≠ 0 :=
        fun h => hd1 (hinj (by rw [map_zero]; exact h))
      have hd2_rf : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) (-x).denom ≠ 0 :=
        fun h => hd2 (hinj (by rw [map_zero]; exact h))
      have hcross : (-x).num * x.denom = -(x.num * (-x).denom) := by
        apply hinj
        rw [map_neg, map_mul, map_mul]
        have : algebraMap _ (RatFunc (ZMod p)) (-x).num / algebraMap _ (RatFunc (ZMod p)) (-x).denom =
            -(algebraMap _ (RatFunc (ZMod p)) x.num / algebraMap _ (RatFunc (ZMod p)) x.denom) := by
          rw [hnd1, hnd2]
        rw [← neg_div, div_eq_div_iff hd2_rf hd1_rf] at this
        linear_combination this
      have hord := congr_arg (ordAt x0) hcross
      rw [ordAt_neg, ordAt_mul x0 hn2 hd1, ordAt_mul x0 hn1 hd2] at hord
      omega
  val_mul {x y} hx hy := by
    have hinj := IsFractionRing.injective (Polynomial (ZMod p)) (RatFunc (ZMod p))
    have hnd1 := RatFunc.num_div_denom x
    have hnd2 := RatFunc.num_div_denom y
    have hnd3 := RatFunc.num_div_denom (x * y)
    have hd1 := RatFunc.denom_ne_zero x; have hd2 := RatFunc.denom_ne_zero y
    have hd3 := RatFunc.denom_ne_zero (x * y)
    have hn1 : x.num ≠ 0 := fun h0 => hx (by rw [← hnd1, h0, map_zero, zero_div])
    have hn2 : y.num ≠ 0 := fun h0 => hy (by rw [← hnd2, h0, map_zero, zero_div])
    have hn3 : (x * y).num ≠ 0 := fun h0 => (mul_ne_zero hx hy) (by rw [← hnd3, h0, map_zero, zero_div])
    have hd1_rf : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) x.denom ≠ 0 :=
      fun h => hd1 (hinj (by rw [map_zero]; exact h))
    have hd2_rf : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) y.denom ≠ 0 :=
      fun h => hd2 (hinj (by rw [map_zero]; exact h))
    have hd3_rf : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) (x * y).denom ≠ 0 :=
      fun h => hd3 (hinj (by rw [map_zero]; exact h))
    have hcross : (x * y).num * (x.denom * y.denom) = (x.num * y.num) * (x * y).denom := by
      apply hinj
      have : algebraMap _ (RatFunc (ZMod p)) (x * y).num /
          algebraMap _ (RatFunc (ZMod p)) (x * y).denom =
          algebraMap _ (RatFunc (ZMod p)) (x.num * y.num) /
          algebraMap _ (RatFunc (ZMod p)) (x.denom * y.denom) := by
        rw [hnd3, map_mul, map_mul, mul_div_mul_comm, hnd1, hnd2]
      rw [div_eq_div_iff hd3_rf (by rw [map_mul]; exact mul_ne_zero hd1_rf hd2_rf)] at this
      simpa [map_mul] using this
    have hord := congr_arg (ordAt x0) hcross
    rw [ordAt_mul x0 hn3 (mul_ne_zero hd1 hd2), ordAt_mul x0 hd1 hd2,
      ordAt_mul x0 (mul_ne_zero hn1 hn2) hd3, ordAt_mul x0 hn1 hn2] at hord
    omega
  val_add {x y} hx hy hxy := by
    have hinj := IsFractionRing.injective (Polynomial (ZMod p)) (RatFunc (ZMod p))
    have hnd1 := RatFunc.num_div_denom x
    have hnd2 := RatFunc.num_div_denom y
    have hnd3 := RatFunc.num_div_denom (x + y)
    have hd1 := RatFunc.denom_ne_zero x; have hd2 := RatFunc.denom_ne_zero y
    have hd3 := RatFunc.denom_ne_zero (x + y)
    have hn1 : x.num ≠ 0 := fun h0 => hx (by rw [← hnd1, h0, map_zero, zero_div])
    have hn2 : y.num ≠ 0 := fun h0 => hy (by rw [← hnd2, h0, map_zero, zero_div])
    have hn3 : (x + y).num ≠ 0 := fun h0 => hxy (by rw [← hnd3, h0, map_zero, zero_div])
    have hd1_rf : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) x.denom ≠ 0 :=
      fun h => hd1 (hinj (by rw [map_zero]; exact h))
    have hd2_rf : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) y.denom ≠ 0 :=
      fun h => hd2 (hinj (by rw [map_zero]; exact h))
    have hd3_rf : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) (x + y).denom ≠ 0 :=
      fun h => hd3 (hinj (by rw [map_zero]; exact h))
    have hcross : (x + y).num * (x.denom * y.denom) =
        (x.num * y.denom + y.num * x.denom) * (x + y).denom := by
      apply hinj
      have : algebraMap _ (RatFunc (ZMod p)) (x + y).num /
          algebraMap _ (RatFunc (ZMod p)) (x + y).denom =
          algebraMap _ (RatFunc (ZMod p)) (x.num * y.denom + y.num * x.denom) /
          algebraMap _ (RatFunc (ZMod p)) (x.denom * y.denom) := by
        calc algebraMap _ (RatFunc (ZMod p)) (x + y).num /
                algebraMap _ (RatFunc (ZMod p)) (x + y).denom
            = x + y := hnd3
          _ = algebraMap _ (RatFunc (ZMod p)) x.num / algebraMap _ (RatFunc (ZMod p)) x.denom +
              algebraMap _ (RatFunc (ZMod p)) y.num / algebraMap _ (RatFunc (ZMod p)) y.denom := by
              rw [hnd1, hnd2]
          _ = algebraMap _ (RatFunc (ZMod p)) (x.num * y.denom + y.num * x.denom) /
              algebraMap _ (RatFunc (ZMod p)) (x.denom * y.denom) := by
              simp only [map_add, map_mul]
              rw [div_add_div _ _ hd1_rf hd2_rf]
              congr 1; ring
      rw [div_eq_div_iff hd3_rf (by rw [map_mul]; exact mul_ne_zero hd1_rf hd2_rf)] at this
      simpa [map_mul] using this
    have hsum_ne : x.num * y.denom + y.num * x.denom ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at hcross
      exact mul_ne_zero hn3 (mul_ne_zero hd1 hd2) hcross
    have hord := congr_arg (ordAt x0) hcross
    rw [ordAt_mul x0 hn3 (mul_ne_zero hd1 hd2), ordAt_mul x0 hd1 hd2,
      ordAt_mul x0 hsum_ne hd3] at hord
    have hge := ordAt_add_ge x0 (mul_ne_zero hn1 hd2) (mul_ne_zero hn2 hd1) hsum_ne
    rw [ordAt_mul x0 hn1 hd2, ordAt_mul x0 hn2 hd1] at hge
    omega

private lemma vAt_div {u v : Polynomial (ZMod p)} (hp8 : p % 8 = 1) (x0 : ZMod p)
    (hu : u ≠ 0) (hv : v ≠ 0) :
    (vAt p hp8 x0).val (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) u /
      algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) v) =
      (ordAt x0 u : ℤ) - (ordAt x0 v : ℤ) := by
  set r : RatFunc (ZMod p) := algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) u /
    algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) v
  have hinj := IsFractionRing.injective (Polynomial (ZMod p)) (RatFunc (ZMod p))
  have hnd := RatFunc.num_div_denom r
  have hd := RatFunc.denom_ne_zero r
  have hv_rf : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) v ≠ 0 :=
    fun h => hv (hinj (by rw [map_zero]; exact h))
  have hd_rf : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) r.denom ≠ 0 :=
    fun h => hd (hinj (by rw [map_zero]; exact h))
  have hcross : r.num * v = u * r.denom := by
    apply hinj
    rw [map_mul, map_mul]
    exact (div_eq_div_iff hd_rf hv_rf).mp hnd
  have hn : r.num ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hcross
    exact mul_ne_zero hu hd hcross.symm
  have hord := congr_arg (ordAt x0) hcross
  rw [ordAt_mul x0 hn hv, ordAt_mul x0 hu hd] at hord
  change (ordAt x0 r.num : ℤ) - (ordAt x0 r.denom : ℤ) = (ordAt x0 u : ℤ) - (ordAt x0 v : ℤ)
  omega

private lemma vAt_fRat_eq_zero (hp8 : p % 8 = 1) {x0 y0 : ZMod p}
    (heq0 : y0 ^ 2 = x0 ^ 3 - x0) (hy0 : y0 ≠ 0) :
    (vAt p hp8 x0).val (fRat p) = 0 := by
  have h1 : fRat p = algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) (fPoly p) /
      algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) 1 := by rw [fRat, map_one, div_one]
  rw [h1, vAt_div hp8 x0 fPoly_ne_zero one_ne_zero, ordAt_one]
  have hev : (fPoly p).eval x0 ≠ 0 := by
    simp only [fPoly, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, ← heq0]
    exact pow_ne_zero 2 hy0
  rw [(ordAt_eq_zero_iff x0 fPoly_ne_zero).mpr hev]
  simp

/-! #### Specialization `evalAt x0` on regular rational functions -/

private noncomputable def evalAt {p : ℕ} [Fact p.Prime] (x0 : ZMod p) (r : RatFunc (ZMod p)) :
    ZMod p :=
  r.num.eval x0 / r.denom.eval x0

private def IsReg (hp8 : p % 8 = 1) (x0 : ZMod p) (r : RatFunc (ZMod p)) : Prop :=
  r = 0 ∨ 0 ≤ (vAt p hp8 x0).val r

private lemma denom_eval_ne_zero_of_reg (hp8 : p % 8 = 1) (x0 : ZMod p) {r : RatFunc (ZMod p)}
    (hr : IsReg hp8 x0 r) : r.denom.eval x0 ≠ 0 := by
  have hd := RatFunc.denom_ne_zero r
  have hcop := RatFunc.isCoprime_num_denom r
  rcases hr with rfl | hv
  · have hnd := RatFunc.num_div_denom (0 : RatFunc (ZMod p))
    have hinj := IsFractionRing.injective (Polynomial (ZMod p)) (RatFunc (ZMod p))
    have hd_rf : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p))
        (0 : RatFunc (ZMod p)).denom ≠ 0 := fun h => hd (hinj (by rw [map_zero]; exact h))
    have hn0 : (0 : RatFunc (ZMod p)).num = 0 := by
      apply hinj
      rw [map_zero]
      exact (div_eq_zero_iff.mp hnd).resolve_right hd_rf
    rw [hn0] at hcop
    have hu : IsUnit (0 : RatFunc (ZMod p)).denom := isCoprime_zero_left.mp hcop
    have h1 : (0 : RatFunc (ZMod p)).denom = 1 :=
      Polynomial.eq_one_of_monic_natDegree_zero (RatFunc.monic_denom 0)
        (Polynomial.natDegree_eq_zero_of_isUnit hu)
    rw [h1]; simp
  · intro hev0
    have hd_pos : 0 < ordAt x0 r.denom := (ordAt_pos_iff x0 hd).mpr hev0
    change 0 ≤ (ordAt x0 r.num : ℤ) - (ordAt x0 r.denom : ℤ) at hv
    have hn_pos : 0 < ordAt x0 r.num := by omega
    have hn_ne : r.num ≠ 0 := fun h0 => by simp [h0, ordAt] at hn_pos
    have hdvd_n : (Polynomial.X - Polynomial.C x0) ∣ r.num := by
      simpa using pow_dvd_of_le_ordAt x0 hn_ne (by omega : 1 ≤ ordAt x0 r.num)
    have hdvd_d : (Polynomial.X - Polynomial.C x0) ∣ r.denom := by
      simpa using pow_dvd_of_le_ordAt x0 hd (by omega : 1 ≤ ordAt x0 r.denom)
    rcases hcop with ⟨s, t, hst⟩
    have hdvd1 : (Polynomial.X - Polynomial.C x0) ∣ 1 := by
      rw [← hst]
      exact dvd_add (dvd_mul_of_dvd_right hdvd_n s) (dvd_mul_of_dvd_right hdvd_d t)
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hdvd1)
    rw [Polynomial.natDegree_X_sub_C] at hdeg
    omega

private lemma evalAt_div_eq (hp8 : p % 8 = 1) (x0 : ZMod p) {u v : Polynomial (ZMod p)}
    (hv_ev : v.eval x0 ≠ 0) :
    let r : RatFunc (ZMod p) := algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) u /
      algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) v
    IsReg hp8 x0 r ∧ evalAt x0 r = u.eval x0 / v.eval x0 := by
  intro r
  have hv_ne : v ≠ 0 := fun h0 => hv_ev (by rw [h0, Polynomial.eval_zero])
  have hinj := IsFractionRing.injective (Polynomial (ZMod p)) (RatFunc (ZMod p))
  have hv_rf : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) v ≠ 0 :=
    fun h => hv_ne (hinj (by rw [map_zero]; exact h))
  have hreg : IsReg hp8 x0 r := by
    by_cases hu : u = 0
    · left; simp [r, hu]
    · right
      rw [vAt_div hp8 x0 hu hv_ne, (ordAt_eq_zero_iff x0 hv_ne).mpr hv_ev]
      omega
  refine ⟨hreg, ?_⟩
  have hnd := RatFunc.num_div_denom r
  have hd := RatFunc.denom_ne_zero r
  have hd_rf : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) r.denom ≠ 0 :=
    fun h => hd (hinj (by rw [map_zero]; exact h))
  have hcross : r.num * v = u * r.denom := by
    apply hinj; rw [map_mul, map_mul]
    exact (div_eq_div_iff hd_rf hv_rf).mp hnd
  have hev_cross := congr_arg (Polynomial.eval x0) hcross
  simp only [Polynomial.eval_mul] at hev_cross
  have hd_ev : r.denom.eval x0 ≠ 0 := denom_eval_ne_zero_of_reg hp8 x0 hreg
  exact (div_eq_div_iff hd_ev hv_ev).mpr hev_cross

private lemma reg_zero (hp8 : p % 8 = 1) (x0 : ZMod p) : IsReg hp8 x0 0 := Or.inl rfl

private lemma evalAt_zero (hp8 : p % 8 = 1) (x0 : ZMod p) : evalAt x0 (0 : RatFunc (ZMod p)) = 0 := by
  have h0 : (0 : RatFunc (ZMod p)) = algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) 0 /
      algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) 1 := by simp
  rw [h0, (evalAt_div_eq hp8 x0 (u := 0) (v := 1) (by simp)).2]; simp

private lemma reg_one (hp8 : p % 8 = 1) (x0 : ZMod p) : IsReg hp8 x0 1 := by
  right; rw [(vAt p hp8 x0).val_one]

private lemma evalAt_one (hp8 : p % 8 = 1) (x0 : ZMod p) : evalAt x0 (1 : RatFunc (ZMod p)) = 1 := by
  have h1 : (1 : RatFunc (ZMod p)) = algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) 1 /
      algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) 1 := by simp
  rw [h1, (evalAt_div_eq hp8 x0 (u := 1) (v := 1) (by simp)).2]; simp

private lemma reg_fRat (hp8 : p % 8 = 1) (x0 : ZMod p) : IsReg hp8 x0 (fRat p) := by
  have h1 : fRat p = algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) (fPoly p) /
      algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) 1 := by rw [fRat, map_one, div_one]
  rw [h1]
  exact (evalAt_div_eq hp8 x0 (u := fPoly p) (v := 1) (by simp)).1

private lemma evalAt_fRat (hp8 : p % 8 = 1) (x0 : ZMod p) :
    evalAt x0 (fRat p) = x0 ^ 3 - x0 := by
  have h1 : fRat p = algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) (fPoly p) /
      algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) 1 := by rw [fRat, map_one, div_one]
  rw [h1, (evalAt_div_eq hp8 x0 (u := fPoly p) (v := 1) (by simp)).2]
  simp [fPoly]

private lemma reg_tRat (hp8 : p % 8 = 1) (x0 : ZMod p) : IsReg hp8 x0 (tRat p) := by
  have h1 : tRat p = algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) Polynomial.X /
      algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) 1 := by rw [tRat, map_one, div_one]
  rw [h1]
  exact (evalAt_div_eq hp8 x0 (u := Polynomial.X) (v := 1) (by simp)).1

private lemma evalAt_tRat (hp8 : p % 8 = 1) (x0 : ZMod p) : evalAt x0 (tRat p) = x0 := by
  have h1 : tRat p = algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) Polynomial.X /
      algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) 1 := by rw [tRat, map_one, div_one]
  rw [h1, (evalAt_div_eq hp8 x0 (u := Polynomial.X) (v := 1) (by simp)).2]
  simp

private lemma reg_neg (hp8 : p % 8 = 1) (x0 : ZMod p) {r : RatFunc (ZMod p)}
    (hr : IsReg hp8 x0 r) : IsReg hp8 x0 (-r) := by
  rcases hr with rfl | hv
  · left; simp
  · right; rwa [(vAt p hp8 x0).val_neg]

private lemma evalAt_neg (hp8 : p % 8 = 1) (x0 : ZMod p) {r : RatFunc (ZMod p)}
    (hr : IsReg hp8 x0 r) : evalAt x0 (-r) = -evalAt x0 r := by
  have hd_ev := denom_eval_ne_zero_of_reg hp8 x0 hr
  have h1 : -r = algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) (-r.num) /
      algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) r.denom := by
    rw [map_neg, neg_div, RatFunc.num_div_denom]
  rw [h1, (evalAt_div_eq hp8 x0 hd_ev).2, Polynomial.eval_neg, neg_div]
  rfl

private lemma reg_and_evalAt_add (hp8 : p % 8 = 1) (x0 : ZMod p) {r1 r2 : RatFunc (ZMod p)}
    (h1 : IsReg hp8 x0 r1) (h2 : IsReg hp8 x0 r2) :
    IsReg hp8 x0 (r1 + r2) ∧ evalAt x0 (r1 + r2) = evalAt x0 r1 + evalAt x0 r2 := by
  have hd1_ev := denom_eval_ne_zero_of_reg hp8 x0 h1
  have hd2_ev := denom_eval_ne_zero_of_reg hp8 x0 h2
  have hinj := IsFractionRing.injective (Polynomial (ZMod p)) (RatFunc (ZMod p))
  have hd1_rf : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) r1.denom ≠ 0 :=
    fun h => RatFunc.denom_ne_zero r1 (hinj (by rw [map_zero]; exact h))
  have hd2_rf : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) r2.denom ≠ 0 :=
    fun h => RatFunc.denom_ne_zero r2 (hinj (by rw [map_zero]; exact h))
  have hadd : r1 + r2 =
      algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) (r1.num * r2.denom + r2.num * r1.denom) /
      algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) (r1.denom * r2.denom) := by
    calc r1 + r2 = algebraMap _ _ r1.num / algebraMap _ _ r1.denom +
            algebraMap _ _ r2.num / algebraMap _ _ r2.denom := by
          rw [RatFunc.num_div_denom, RatFunc.num_div_denom]
      _ = _ := by
          simp only [map_add, map_mul]
          rw [div_add_div _ _ hd1_rf hd2_rf]
          congr 1; ring
  have hprod_ev : (r1.denom * r2.denom).eval x0 ≠ 0 := by
    rw [Polynomial.eval_mul]; exact mul_ne_zero hd1_ev hd2_ev
  obtain ⟨hreg, hev⟩ := evalAt_div_eq hp8 x0 (u := r1.num * r2.denom + r2.num * r1.denom) hprod_ev
  rw [← hadd] at hreg hev
  refine ⟨hreg, ?_⟩
  rw [hev]
  simp only [evalAt, Polynomial.eval_add, Polynomial.eval_mul]
  rw [div_add_div _ _ hd1_ev hd2_ev]
  congr 1; ring

private lemma reg_and_evalAt_sub (hp8 : p % 8 = 1) (x0 : ZMod p) {r1 r2 : RatFunc (ZMod p)}
    (h1 : IsReg hp8 x0 r1) (h2 : IsReg hp8 x0 r2) :
    IsReg hp8 x0 (r1 - r2) ∧ evalAt x0 (r1 - r2) = evalAt x0 r1 - evalAt x0 r2 := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ← evalAt_neg hp8 x0 h2]
  exact reg_and_evalAt_add hp8 x0 h1 (reg_neg hp8 x0 h2)

private lemma reg_and_evalAt_mul (hp8 : p % 8 = 1) (x0 : ZMod p) {r1 r2 : RatFunc (ZMod p)}
    (h1 : IsReg hp8 x0 r1) (h2 : IsReg hp8 x0 r2) :
    IsReg hp8 x0 (r1 * r2) ∧ evalAt x0 (r1 * r2) = evalAt x0 r1 * evalAt x0 r2 := by
  have hd1_ev := denom_eval_ne_zero_of_reg hp8 x0 h1
  have hd2_ev := denom_eval_ne_zero_of_reg hp8 x0 h2
  have hmul : r1 * r2 =
      algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) (r1.num * r2.num) /
      algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) (r1.denom * r2.denom) := by
    rw [map_mul, map_mul, ← div_mul_div_comm, RatFunc.num_div_denom, RatFunc.num_div_denom]
  have hprod_ev : (r1.denom * r2.denom).eval x0 ≠ 0 := by
    rw [Polynomial.eval_mul]; exact mul_ne_zero hd1_ev hd2_ev
  obtain ⟨hreg, hev⟩ := evalAt_div_eq hp8 x0 (u := r1.num * r2.num) hprod_ev
  rw [← hmul] at hreg hev
  refine ⟨hreg, ?_⟩
  rw [hev]
  simp only [evalAt, Polynomial.eval_mul, div_mul_div_comm]

private lemma reg_and_evalAt_pow (hp8 : p % 8 = 1) (x0 : ZMod p) {r : RatFunc (ZMod p)}
    (hr : IsReg hp8 x0 r) (n : ℕ) :
    IsReg hp8 x0 (r ^ n) ∧ evalAt x0 (r ^ n) = (evalAt x0 r) ^ n := by
  induction n with
  | zero => simp [reg_one hp8 x0, evalAt_one hp8 x0]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    obtain ⟨hreg, hev⟩ := reg_and_evalAt_mul hp8 x0 ih.1 hr
    exact ⟨hreg, by rw [hev, ih.2]⟩

private lemma reg_and_evalAt_two (hp8 : p % 8 = 1) (x0 : ZMod p) :
    IsReg hp8 x0 (2 : RatFunc (ZMod p)) ∧ evalAt x0 (2 : RatFunc (ZMod p)) = (2 : ZMod p) := by
  have h2 : (2 : RatFunc (ZMod p)) = 1 + 1 := by ring
  rw [h2]
  obtain ⟨hreg, hev⟩ := reg_and_evalAt_add hp8 x0 (reg_one hp8 x0) (reg_one hp8 x0)
  exact ⟨hreg, by rw [hev, evalAt_one hp8 x0]; ring⟩

private lemma reg_and_evalAt_three (hp8 : p % 8 = 1) (x0 : ZMod p) :
    IsReg hp8 x0 (3 : RatFunc (ZMod p)) ∧ evalAt x0 (3 : RatFunc (ZMod p)) = (3 : ZMod p) := by
  have h3 : (3 : RatFunc (ZMod p)) = 2 + 1 := by ring
  rw [h3]
  obtain ⟨h2r, h2e⟩ := reg_and_evalAt_two hp8 x0
  obtain ⟨hreg, hev⟩ := reg_and_evalAt_add hp8 x0 h2r (reg_one hp8 x0)
  exact ⟨hreg, by rw [hev, h2e, evalAt_one hp8 x0]; ring⟩

private lemma evalAt_eq_zero_iff (hp8 : p % 8 = 1) (x0 : ZMod p) {r : RatFunc (ZMod p)}
    (hr : IsReg hp8 x0 r) :
    evalAt x0 r = 0 ↔ r = 0 ∨ 0 < (vAt p hp8 x0).val r := by
  have hd_ev := denom_eval_ne_zero_of_reg hp8 x0 hr
  have hd := RatFunc.denom_ne_zero r
  have hd_ord : ordAt x0 r.denom = 0 := (ordAt_eq_zero_iff x0 hd).mpr hd_ev
  by_cases hr0 : r = 0
  · subst hr0; simp [evalAt_zero hp8 x0]
  · have hn_ne : r.num ≠ 0 := fun h0 => hr0 (by rw [← RatFunc.num_div_denom r, h0, map_zero, zero_div])
    simp only [evalAt, div_eq_zero_iff, hd_ev, or_false, hr0, false_or]
    change r.num.eval x0 = 0 ↔ 0 < (ordAt x0 r.num : ℤ) - (ordAt x0 r.denom : ℤ)
    rw [hd_ord, ← ordAt_pos_iff x0 hn_ne]
    omega

private lemma reg_and_evalAt_div (hp8 : p % 8 = 1) (x0 : ZMod p) {r1 r2 : RatFunc (ZMod p)}
    (h1 : IsReg hp8 x0 r1) (h2 : IsReg hp8 x0 r2) (h2ne : evalAt x0 r2 ≠ 0) :
    IsReg hp8 x0 (r1 / r2) ∧ evalAt x0 (r1 / r2) = evalAt x0 r1 / evalAt x0 r2 := by
  have hd1_ev := denom_eval_ne_zero_of_reg hp8 x0 h1
  have hd2_ev := denom_eval_ne_zero_of_reg hp8 x0 h2
  have hn2_ev : r2.num.eval x0 ≠ 0 := fun h0 => h2ne (by simp [evalAt, h0])
  have hdiv : r1 / r2 =
      algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) (r1.num * r2.denom) /
      algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) (r1.denom * r2.num) := by
    calc r1 / r2 = (algebraMap _ _ r1.num / algebraMap _ _ r1.denom) /
            (algebraMap _ _ r2.num / algebraMap _ _ r2.denom) := by
          rw [RatFunc.num_div_denom, RatFunc.num_div_denom]
      _ = (algebraMap _ _ r1.num / algebraMap _ _ r1.denom) *
            (algebraMap _ _ r2.denom / algebraMap _ _ r2.num) := by rw [div_eq_mul_inv, inv_div]
      _ = _ := by rw [div_mul_div_comm, ← map_mul, ← map_mul]
  have hden_ev : (r1.denom * r2.num).eval x0 ≠ 0 := by
    rw [Polynomial.eval_mul]; exact mul_ne_zero hd1_ev hn2_ev
  obtain ⟨hreg, hev⟩ := evalAt_div_eq hp8 x0 (u := r1.num * r2.denom) hden_ev
  rw [← hdiv] at hreg hev
  refine ⟨hreg, ?_⟩
  rw [hev]
  simp only [evalAt, Polynomial.eval_mul]
  symm
  rw [div_eq_mul_inv, inv_div, div_mul_div_comm]

/-! #### Normalized coordinates on `Ef p` and the specialization homomorphism `redAt` -/

private lemma norm_curve_eq {X Y : RatFunc (ZMod p)}
    (h : (Ef p).toAffine.Nonsingular X Y) :
    fRat p * (Y / (fRat p) ^ 2) ^ 2 = (X / fRat p) ^ 3 - X / fRat p := by
  have hf := fRat_ne_zero (p := p)
  have heq := eparam_eq_of_ns h
  have hL : fRat p * (Y / (fRat p) ^ 2) ^ 2 = Y ^ 2 / (fRat p) ^ 3 := by
    rw [div_pow, ← pow_mul, ← mul_div_assoc]
    rw [eq_div_iff (pow_ne_zero 3 hf), div_mul_eq_mul_div, show (2 * 2 : ℕ) = 4 by decide,
      div_eq_iff (pow_ne_zero 4 hf)]
    ring
  have hR : (X / fRat p) ^ 3 - X / fRat p = (X ^ 3 - (fRat p) ^ 2 * X) / (fRat p) ^ 3 := by
    rw [eq_div_iff (pow_ne_zero 3 hf), sub_mul, div_pow, div_mul_cancel₀ _ (pow_ne_zero 3 hf)]
    have : X / fRat p * (fRat p) ^ 3 = (X / fRat p * fRat p) * (fRat p) ^ 2 := by ring
    rw [this, div_mul_cancel₀ _ hf]; ring
  rw [hL, hR, heq]

private lemma reg_w_and_eval_eq (hp8 : p % 8 = 1) {x0 y0 : ZMod p}
    (heq0 : y0 ^ 2 = x0 ^ 3 - x0) (hy0 : y0 ≠ 0)
    {X Y : RatFunc (ZMod p)} (h : (Ef p).toAffine.Nonsingular X Y)
    (hregX : IsReg hp8 x0 (X / fRat p)) :
    IsReg hp8 x0 (Y / (fRat p) ^ 2) ∧
      (y0 * evalAt x0 (Y / (fRat p) ^ 2)) ^ 2 =
        (evalAt x0 (X / fRat p)) ^ 3 - evalAt x0 (X / fRat p) := by
  set x := X / fRat p
  set w := Y / (fRat p) ^ 2
  have hcurve : fRat p * w ^ 2 = x ^ 3 - x := norm_curve_eq h
  have hvf : (vAt p hp8 x0).val (fRat p) = 0 := vAt_fRat_eq_zero hp8 heq0 hy0
  have hx3 := reg_and_evalAt_pow hp8 x0 hregX 3
  have hrhs := reg_and_evalAt_sub hp8 x0 hx3.1 hregX
  have hregW : IsReg hp8 x0 w := by
    by_cases hw0 : w = 0
    · exact Or.inl hw0
    · right
      by_contra hlt
      push Not at hlt
      have hfw2_ne : fRat p * w ^ 2 ≠ 0 := mul_ne_zero fRat_ne_zero (pow_ne_zero 2 hw0)
      have hfw2_v : (vAt p hp8 x0).val (fRat p * w ^ 2) < 0 := by
        rw [(vAt p hp8 x0).val_mul fRat_ne_zero (pow_ne_zero 2 hw0),
          (vAt p hp8 x0).val_pow hw0 2, hvf]
        omega
      rw [hcurve] at hfw2_ne hfw2_v
      rcases hrhs.1 with h0 | hge
      · exact hfw2_ne h0
      · omega
  refine ⟨hregW, ?_⟩
  have hw2 := reg_and_evalAt_pow hp8 x0 hregW 2
  have hlhs := reg_and_evalAt_mul hp8 x0 (reg_fRat hp8 x0) hw2.1
  have hev_eq : evalAt x0 (fRat p * w ^ 2) = evalAt x0 (x ^ 3 - x) := by rw [hcurve]
  rw [hlhs.2, evalAt_fRat hp8 x0, ← heq0, hw2.2, hrhs.2, hx3.2] at hev_eq
  linear_combination hev_eq

private lemma vAt_x_le_neg_two_of_neg (hp8 : p % 8 = 1) {x0 y0 : ZMod p}
    (heq0 : y0 ^ 2 = x0 ^ 3 - x0) (hy0 : y0 ≠ 0)
    {X Y : RatFunc (ZMod p)} (h : (Ef p).toAffine.Nonsingular X Y)
    (hx_ne : X / fRat p ≠ 0) (hx_lt : (vAt p hp8 x0).val (X / fRat p) < 0) :
    (vAt p hp8 x0).val (X / fRat p) ≤ -2 := by
  set v := vAt p hp8 x0
  set x := X / fRat p
  set w := Y / (fRat p) ^ 2
  have hcurve : fRat p * w ^ 2 = x ^ 3 - x := norm_curve_eq h
  have hvf : v.val (fRat p) = 0 := vAt_fRat_eq_zero hp8 heq0 hy0
  have hx3_ne : x ^ 3 ≠ 0 := pow_ne_zero 3 hx_ne
  have hx3_v : v.val (x ^ 3) = 3 * v.val x := by simpa using v.val_pow hx_ne 3
  have hsub := v.val_sub_eq_left hx3_ne hx_ne (by omega)
  have hw_ne : w ≠ 0 := fun h0 => hsub.1 (by rw [← hcurve, h0, zero_pow (by decide), mul_zero])
  have hval_eq : v.val (fRat p * w ^ 2) = v.val (x ^ 3 - x) := by rw [hcurve]
  rw [v.val_mul fRat_ne_zero (pow_ne_zero 2 hw_ne), v.val_pow hw_ne 2, hvf, hsub.2, hx3_v] at hval_eq
  omega

private noncomputable def redAtFun (hp8 : p % 8 = 1) {x0 y0 : ZMod p}
    (heq0 : y0 ^ 2 = x0 ^ 3 - x0) (hy0 : y0 ≠ 0) :
    (Ef p).toAffine.Point → (OMA.S_mo_275852.E p).toAffine.Point
  | .zero => .zero
  | .some X Y h =>
    if hreg : IsReg hp8 x0 (X / fRat p) then
      WeierstrassCurve.Affine.Point.some
        (evalAt x0 (X / fRat p))
        (y0 * evalAt x0 (Y / (fRat p) ^ 2))
        (nonsingular_of_eq hp8 (reg_w_and_eval_eq hp8 heq0 hy0 h hreg).2)
    else .zero

private lemma redAtFun_some_of_reg (hp8 : p % 8 = 1) {x0 y0 : ZMod p}
    (heq0 : y0 ^ 2 = x0 ^ 3 - x0) (hy0 : y0 ≠ 0)
    {X Y : RatFunc (ZMod p)} (h : (Ef p).toAffine.Nonsingular X Y)
    (hreg : IsReg hp8 x0 (X / fRat p)) :
    redAtFun hp8 heq0 hy0 (WeierstrassCurve.Affine.Point.some X Y h) =
      WeierstrassCurve.Affine.Point.some
        (evalAt x0 (X / fRat p))
        (y0 * evalAt x0 (Y / (fRat p) ^ 2))
        (nonsingular_of_eq hp8 (reg_w_and_eval_eq hp8 heq0 hy0 h hreg).2) := by
  dsimp only [redAtFun]
  rw [dif_pos hreg]

private lemma redAtFun_some_of_not_reg (hp8 : p % 8 = 1) {x0 y0 : ZMod p}
    (heq0 : y0 ^ 2 = x0 ^ 3 - x0) (hy0 : y0 ≠ 0)
    {X Y : RatFunc (ZMod p)} (h : (Ef p).toAffine.Nonsingular X Y)
    (hnreg : ¬ IsReg hp8 x0 (X / fRat p)) :
    redAtFun hp8 heq0 hy0 (WeierstrassCurve.Affine.Point.some X Y h) = 0 := by
  dsimp only [redAtFun]
  rw [dif_neg hnreg]; rfl

private lemma redAtFun_neg (hp8 : p % 8 = 1) {x0 y0 : ZMod p}
    (heq0 : y0 ^ 2 = x0 ^ 3 - x0) (hy0 : y0 ≠ 0) (P : (Ef p).toAffine.Point) :
    redAtFun hp8 heq0 hy0 (-P) = -(redAtFun hp8 heq0 hy0 P) := by
  cases P with
  | zero =>
    change redAtFun hp8 heq0 hy0 (-0) = -(redAtFun hp8 heq0 hy0 0)
    rw [neg_zero]
    change (0 : (OMA.S_mo_275852.E p).toAffine.Point) = -0
    simp
  | some X Y h =>
    rw [eparam_neg_some (ratFunc_two_ne_zero hp8) fRat_ne_zero]
    by_cases hreg : IsReg hp8 x0 (X / fRat p)
    · rw [redAtFun_some_of_reg hp8 heq0 hy0 _ hreg,
        redAtFun_some_of_reg hp8 heq0 hy0 h hreg, e_neg_some hp8]
      congr 1
      have hregW := (reg_w_and_eval_eq hp8 heq0 hy0 h hreg).1
      rw [neg_div, evalAt_neg hp8 x0 hregW]; ring
    · rw [redAtFun_some_of_not_reg hp8 heq0 hy0 _ hreg,
        redAtFun_some_of_not_reg hp8 heq0 hy0 h hreg]
      simp

private lemma redAtFun_reg_add_reg_pole (hp8 : p % 8 = 1) {x0 y0 : ZMod p}
    (heq0 : y0 ^ 2 = x0 ^ 3 - x0) (hy0 : y0 ≠ 0)
    {X1 Y1 X2 Y2 : RatFunc (ZMod p)}
    (h1 : (Ef p).toAffine.Nonsingular X1 Y1)
    (h2 : (Ef p).toAffine.Nonsingular X2 Y2)
    (hreg1 : IsReg hp8 x0 (X1 / fRat p))
    (hreg2 : IsReg hp8 x0 (X2 / fRat p))
    (hpole : WeierstrassCurve.Affine.Point.some X1 Y1 h1 +
        WeierstrassCurve.Affine.Point.some X2 Y2 h2 = 0 ∨
      ¬ IsReg hp8 x0 (xNorm (fRat p) (WeierstrassCurve.Affine.Point.some X1 Y1 h1 +
        WeierstrassCurve.Affine.Point.some X2 Y2 h2))) :
    redAtFun hp8 heq0 hy0 (WeierstrassCurve.Affine.Point.some X1 Y1 h1) +
      redAtFun hp8 heq0 hy0 (WeierstrassCurve.Affine.Point.some X2 Y2 h2) = 0 := by
  have h2F := zmod_two_ne_zero (p := p) hp8
  have h2K := ratFunc_two_ne_zero (p := p) hp8
  have hf := fRat_ne_zero (p := p)
  set x1 := X1 / fRat p; set w1 := Y1 / (fRat p) ^ 2
  set x2 := X2 / fRat p; set w2 := Y2 / (fRat p) ^ 2
  have hw1 := reg_w_and_eval_eq hp8 heq0 hy0 h1 hreg1
  have hw2 := reg_w_and_eval_eq hp8 heq0 hy0 h2 hreg2
  have heq1' : fRat p * w1 ^ 2 = x1 ^ 3 - x1 := norm_curve_eq h1
  have heq2' : fRat p * w2 ^ 2 = x2 ^ 3 - x2 := norm_curve_eq h2
  have htarget : evalAt x0 x1 = evalAt x0 x2 ∧ y0 * evalAt x0 w1 = -(y0 * evalAt x0 w2) →
      redAtFun hp8 heq0 hy0 (WeierstrassCurve.Affine.Point.some X1 Y1 h1) +
        redAtFun hp8 heq0 hy0 (WeierstrassCurve.Affine.Point.some X2 Y2 h2) = 0 := by
    rintro ⟨hx_eq, hy_eq⟩
    rw [redAtFun_some_of_reg hp8 heq0 hy0 h1 hreg1,
      redAtFun_some_of_reg hp8 heq0 hy0 h2 hreg2]
    set h1' := nonsingular_of_eq hp8 hw1.2
    set h2' := nonsingular_of_eq hp8 hw2.2
    have h1'' : (OMA.S_mo_275852.E p).toAffine.Nonsingular (evalAt x0 x2) (y0 * evalAt x0 w1) := by
      rw [← hx_eq]; exact h1'
    have hpt1 : WeierstrassCurve.Affine.Point.some (evalAt x0 x1) (y0 * evalAt x0 w1) h1' =
        WeierstrassCurve.Affine.Point.some (evalAt x0 x2) (y0 * evalAt x0 w1) h1'' := by
      congr 1
    change WeierstrassCurve.Affine.Point.some (evalAt x0 x1) (y0 * evalAt x0 w1) h1' +
      WeierstrassCurve.Affine.Point.some (evalAt x0 x2) (y0 * evalAt x0 w2) h2' = 0
    rw [hpt1]
    exact e_add_of_Y_eq h1'' h2' hy_eq
  apply htarget
  by_cases hX : X1 = X2
  · subst hX
    have hYsq : Y1 ^ 2 = Y2 ^ 2 := (eparam_eq_of_ns h1).trans (eparam_eq_of_ns h2).symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hYsq with rfl | hyneg
    · refine ⟨rfl, ?_⟩
      by_cases hy1 : Y1 = 0
      · subst hy1
        have hw10 : w1 = 0 := by simp [w1]
        have hw20 : w2 = 0 := by simp [w2]
        rw [hw10, hw20, evalAt_zero hp8 x0]; ring
      · have hy1_ne : Y1 ≠ -Y1 := fun hEq =>
          (mul_eq_zero.mp (by linear_combination hEq : (2 : RatFunc (ZMod p)) * Y1 = 0)).elim h2K hy1
        have hEq : h1 = h2 := rfl
        subst hEq
        obtain ⟨h3, hadd⟩ := eparam_add_self_of_Y_ne h2K hf h1 hy1_ne
        have hnreg : ¬ IsReg hp8 x0 (xNorm (fRat p) (WeierstrassCurve.Affine.Point.some X1 Y1 h1 +
            WeierstrassCurve.Affine.Point.some X1 Y1 h1)) :=
          hpole.resolve_left (by rw [hadd]; intro h0; cases h0)
        rw [hadd] at hnreg
        change ¬ IsReg hp8 x0 ((((3 * X1 ^ 2 - (fRat p) ^ 2) / (2 * Y1)) ^ 2 - 2 * X1) / fRat p) at hnreg
        have hw1_zero : evalAt x0 w1 = 0 := by
          by_contra hw1_ne
          set L := (3 * X1 ^ 2 - (fRat p) ^ 2) / (2 * Y1)
          set L' := (3 * x1 ^ 2 - 1) / (2 * fRat p * w1)
          have hL'_eq : L / fRat p = L' := by
            have hY1_eq : Y1 = (fRat p) ^ 2 * w1 := by simp [w1, mul_div_cancel₀ _ (pow_ne_zero 2 hf)]
            have hX1_eq : X1 = fRat p * x1 := by simp [x1, mul_div_cancel₀ _ hf]
            have hw1_nz : w1 ≠ 0 := fun h0 => hw1_ne (by rw [h0, evalAt_zero hp8 x0])
            simp only [L, L']
            rw [hY1_eq, hX1_eq, div_div, div_eq_div_iff
              (mul_ne_zero (mul_ne_zero h2K (mul_ne_zero (pow_ne_zero 2 hf) hw1_nz)) hf)
              (mul_ne_zero (mul_ne_zero h2K hf) hw1_nz)]
            ring
          have hL_f : L = fRat p * L' := by rw [← hL'_eq, mul_div_cancel₀ _ hf]
          have hx3_eq : (L ^ 2 - 2 * X1) / fRat p =
              fRat p * L' ^ 2 - 2 * x1 := by
            have hX1_eq : X1 = fRat p * x1 := by simp [x1, mul_div_cancel₀ _ hf]
            rw [hL_f, hX1_eq, div_eq_iff hf]; ring
          have h3r := reg_and_evalAt_three hp8 x0
          have h2r := reg_and_evalAt_two hp8 x0
          have hnum_reg := (reg_and_evalAt_sub hp8 x0
            (reg_and_evalAt_mul hp8 x0 h3r.1 (reg_and_evalAt_pow hp8 x0 hreg1 2).1).1
            (reg_one hp8 x0)).1
          have hden_pair := reg_and_evalAt_mul hp8 x0
            (reg_and_evalAt_mul hp8 x0 h2r.1 (reg_fRat hp8 x0)).1 hw1.1
          have hden_ne : evalAt x0 (2 * fRat p * w1) ≠ 0 := by
            rw [hden_pair.2, (reg_and_evalAt_mul hp8 x0 h2r.1 (reg_fRat hp8 x0)).2, h2r.2,
              evalAt_fRat hp8 x0, ← heq0]
            exact mul_ne_zero (mul_ne_zero h2F (pow_ne_zero 2 hy0)) hw1_ne
          have hL'_reg := (reg_and_evalAt_div hp8 x0 hnum_reg hden_pair.1 hden_ne).1
          have hx3_reg := (reg_and_evalAt_sub hp8 x0
            (reg_and_evalAt_mul hp8 x0 (reg_fRat hp8 x0) (reg_and_evalAt_pow hp8 x0 hL'_reg 2).1).1
            (reg_and_evalAt_mul hp8 x0 h2r.1 hreg1).1).1
          exact hnreg (hx3_eq ▸ hx3_reg)
        have hw12 : w1 = w2 := rfl
        rw [← hw12, hw1_zero]; ring
    · subst hyneg
      refine ⟨rfl, ?_⟩
      have hw12 : w1 = -w2 := by simp [w1, w2, neg_div]
      rw [hw12, evalAt_neg hp8 x0 hw2.1]; ring
  · obtain ⟨h3, hadd⟩ := eparam_add_of_X_ne h2K hf h1 h2 hX
    have hnreg : ¬ IsReg hp8 x0 (xNorm (fRat p) (WeierstrassCurve.Affine.Point.some X1 Y1 h1 +
        WeierstrassCurve.Affine.Point.some X2 Y2 h2)) :=
      hpole.resolve_left (by rw [hadd]; intro h0; cases h0)
    rw [hadd] at hnreg
    change ¬ IsReg hp8 x0 ((((Y1 - Y2) / (X1 - X2)) ^ 2 - X1 - X2) / fRat p) at hnreg
    have hxne : x1 - x2 ≠ 0 := by
      intro h0
      apply hX
      have h12 : X1 / fRat p = X2 / fRat p := sub_eq_zero.mp h0
      have := congr_arg (· * fRat p) h12
      simpa [div_mul_cancel₀ _ hf] using this
    set L := (Y1 - Y2) / (X1 - X2)
    set L' := (w1 - w2) / (x1 - x2)
    have hL'_eq : L / fRat p = L' := by
      have hX1 : X1 = fRat p * x1 := by simp [x1, mul_div_cancel₀ _ hf]
      have hX2 : X2 = fRat p * x2 := by simp [x2, mul_div_cancel₀ _ hf]
      have hY1 : Y1 = (fRat p) ^ 2 * w1 := by simp [w1, mul_div_cancel₀ _ (pow_ne_zero 2 hf)]
      have hY2 : Y2 = (fRat p) ^ 2 * w2 := by simp [w2, mul_div_cancel₀ _ (pow_ne_zero 2 hf)]
      have hXsub : X1 - X2 ≠ 0 := sub_ne_zero.mpr hX
      simp only [L, L']
      rw [hX1, hX2] at hXsub
      rw [hX1, hX2, hY1, hY2]
      rw [div_div, div_eq_div_iff (mul_ne_zero hXsub hf) hxne]; ring
    have hL_f : L = fRat p * L' := by rw [← hL'_eq, mul_div_cancel₀ _ hf]
    have hx3_eq : (L ^ 2 - X1 - X2) / fRat p = fRat p * L' ^ 2 - x1 - x2 := by
      have hX1 : X1 = fRat p * x1 := by simp [x1, mul_div_cancel₀ _ hf]
      have hX2 : X2 = fRat p * x2 := by simp [x2, mul_div_cancel₀ _ hf]
      rw [hL_f, hX1, hX2, div_eq_iff hf]; ring
    have hx_sub_zero : evalAt x0 x1 = evalAt x0 x2 := by
      by_contra hne
      have hsub_ne : evalAt x0 (x1 - x2) ≠ 0 := by
        rw [(reg_and_evalAt_sub hp8 x0 hreg1 hreg2).2]; exact sub_ne_zero.mpr hne
      have hL'_reg := (reg_and_evalAt_div hp8 x0
        (reg_and_evalAt_sub hp8 x0 hw1.1 hw2.1).1
        (reg_and_evalAt_sub hp8 x0 hreg1 hreg2).1 hsub_ne).1
      have hx3_reg := (reg_and_evalAt_sub hp8 x0
        (reg_and_evalAt_sub hp8 x0
          (reg_and_evalAt_mul hp8 x0 (reg_fRat hp8 x0) (reg_and_evalAt_pow hp8 x0 hL'_reg 2).1).1
          hreg1).1 hreg2).1
      exact hnreg (hx3_eq ▸ hx3_reg)
    have hw_add_zero : evalAt x0 w1 = -evalAt x0 w2 := by
      by_contra hne
      have hadd_ne : evalAt x0 (w1 + w2) ≠ 0 := by
        rw [(reg_and_evalAt_add hp8 x0 hw1.1 hw2.1).2]
        intro h0; exact hne (eq_neg_of_add_eq_zero_left h0)
      have hw12_ne : w1 + w2 ≠ 0 := fun h0 => hadd_ne (by rw [h0, evalAt_zero hp8 x0])
      have hL'_alt : L' = (x1 ^ 2 + x1 * x2 + x2 ^ 2 - 1) / (fRat p * (w1 + w2)) := by
        simp only [L']
        rw [div_eq_div_iff hxne (mul_ne_zero hf hw12_ne)]
        linear_combination heq1' - heq2'
      have hnum_reg : IsReg hp8 x0 (x1 ^ 2 + x1 * x2 + x2 ^ 2 - 1) :=
        (reg_and_evalAt_sub hp8 x0
          (reg_and_evalAt_add hp8 x0
            (reg_and_evalAt_add hp8 x0 (reg_and_evalAt_pow hp8 x0 hreg1 2).1
              (reg_and_evalAt_mul hp8 x0 hreg1 hreg2).1).1
            (reg_and_evalAt_pow hp8 x0 hreg2 2).1).1 (reg_one hp8 x0)).1
      have hden_pair := reg_and_evalAt_mul hp8 x0 (reg_fRat hp8 x0)
        (reg_and_evalAt_add hp8 x0 hw1.1 hw2.1).1
      have hden_ne : evalAt x0 (fRat p * (w1 + w2)) ≠ 0 := by
        rw [hden_pair.2, evalAt_fRat hp8 x0, ← heq0]
        exact mul_ne_zero (pow_ne_zero 2 hy0) hadd_ne
      have hL'_reg : IsReg hp8 x0 L' := by
        rw [hL'_alt]
        exact (reg_and_evalAt_div hp8 x0 hnum_reg hden_pair.1 hden_ne).1
      have hx3_reg := (reg_and_evalAt_sub hp8 x0
        (reg_and_evalAt_sub hp8 x0
          (reg_and_evalAt_mul hp8 x0 (reg_fRat hp8 x0) (reg_and_evalAt_pow hp8 x0 hL'_reg 2).1).1
          hreg1).1 hreg2).1
      exact hnreg (hx3_eq ▸ hx3_reg)
    exact ⟨hx_sub_zero, by rw [hw_add_zero]; ring⟩

private lemma redAtFun_reg_add_reg_reg (hp8 : p % 8 = 1) {x0 y0 : ZMod p}
    (heq0 : y0 ^ 2 = x0 ^ 3 - x0) (hy0 : y0 ≠ 0)
    {X1 Y1 X2 Y2 X3 Y3 : RatFunc (ZMod p)}
    (h1 : (Ef p).toAffine.Nonsingular X1 Y1)
    (h2 : (Ef p).toAffine.Nonsingular X2 Y2)
    (h3 : (Ef p).toAffine.Nonsingular X3 Y3)
    (hreg1 : IsReg hp8 x0 (X1 / fRat p))
    (hreg2 : IsReg hp8 x0 (X2 / fRat p))
    (hreg3 : IsReg hp8 x0 (X3 / fRat p))
    (hsum : WeierstrassCurve.Affine.Point.some X1 Y1 h1 +
        WeierstrassCurve.Affine.Point.some X2 Y2 h2 =
        WeierstrassCurve.Affine.Point.some X3 Y3 h3) :
    redAtFun hp8 heq0 hy0 (WeierstrassCurve.Affine.Point.some X3 Y3 h3) =
      redAtFun hp8 heq0 hy0 (WeierstrassCurve.Affine.Point.some X1 Y1 h1) +
      redAtFun hp8 heq0 hy0 (WeierstrassCurve.Affine.Point.some X2 Y2 h2) := by
  have h2F := zmod_two_ne_zero (p := p) hp8
  have h2K := ratFunc_two_ne_zero (p := p) hp8
  have hf := fRat_ne_zero (p := p)
  have hvf : (vAt p hp8 x0).val (fRat p) = 0 := vAt_fRat_eq_zero hp8 heq0 hy0
  set x1 := X1 / fRat p; set w1 := Y1 / (fRat p) ^ 2
  set x2 := X2 / fRat p; set w2 := Y2 / (fRat p) ^ 2
  set x3 := X3 / fRat p; set w3 := Y3 / (fRat p) ^ 2
  have hw1 := reg_w_and_eval_eq hp8 heq0 hy0 h1 hreg1
  have hw2 := reg_w_and_eval_eq hp8 heq0 hy0 h2 hreg2
  have hw3 := reg_w_and_eval_eq hp8 heq0 hy0 h3 hreg3
  have heq1' : fRat p * w1 ^ 2 = x1 ^ 3 - x1 := norm_curve_eq h1
  have heq2' : fRat p * w2 ^ 2 = x2 ^ 3 - x2 := norm_curve_eq h2
  set X1' := evalAt x0 x1; set Y1' := y0 * evalAt x0 w1
  set X2' := evalAt x0 x2; set Y2' := y0 * evalAt x0 w2
  set X3' := evalAt x0 x3; set Y3' := y0 * evalAt x0 w3
  have h3x2_ne : ∀ z : ZMod p, z ^ 3 - z = 0 → 3 * z ^ 2 - 1 ≠ 0 := by
    intro z hz h3z
    have h2z : (2 : ZMod p) * z = 0 := by linear_combination z * h3z - 3 * hz
    have hz0 : z = 0 := (mul_eq_zero.mp h2z).resolve_left h2F
    rw [hz0] at h3z; simp at h3z
  -- Helper: if L' is a pole and x3 = f * L'^2 - x1 - x2, then x3 cannot be regular
  have hL'_reg_of_eq : ∀ L' : RatFunc (ZMod p),
      x3 = fRat p * L' ^ 2 - x1 - x2 → IsReg hp8 x0 L' := by
    intro L' hL'x3
    by_cases hL0 : L' = 0
    · exact Or.inl hL0
    · right
      by_contra hlt
      push Not at hlt
      have hfL2_ne : fRat p * L' ^ 2 ≠ 0 := mul_ne_zero hf (pow_ne_zero 2 hL0)
      have hfL2_v : (vAt p hp8 x0).val (fRat p * L' ^ 2) < 0 := by
        rw [(vAt p hp8 x0).val_mul hf (pow_ne_zero 2 hL0), (vAt p hp8 x0).val_pow hL0 2, hvf]
        omega
      have h12_reg := (reg_and_evalAt_add hp8 x0 hreg1 hreg2).1
      have hfL2_eq : fRat p * L' ^ 2 = x3 + (x1 + x2) := by linear_combination -hL'x3
      have hfL2_reg := (reg_and_evalAt_add hp8 x0 hreg3 h12_reg).1
      rw [← hfL2_eq] at hfL2_reg
      rcases hfL2_reg with h0 | hge
      · exact hfL2_ne h0
      · omega
  -- Helper: extract X3, Y3 formulas from a regular slope L'
  have hfinish_ne : ∀ (hx' : X1' ≠ X2') (L' : RatFunc (ZMod p)),
      IsReg hp8 x0 L' →
      evalAt x0 L' = (evalAt x0 w1 - evalAt x0 w2) / (X1' - X2') →
      x3 = fRat p * L' ^ 2 - x1 - x2 →
      w3 = -(L' * (x3 - x1) + w1) →
      redAtFun hp8 heq0 hy0 (WeierstrassCurve.Affine.Point.some X3 Y3 h3) =
        redAtFun hp8 heq0 hy0 (WeierstrassCurve.Affine.Point.some X1 Y1 h1) +
        redAtFun hp8 heq0 hy0 (WeierstrassCurve.Affine.Point.some X2 Y2 h2) := by
    intro hx' L' hL'r hL'ev hx3_eq hw3_eq
    rw [redAtFun_some_of_reg hp8 heq0 hy0 h3 hreg3,
      redAtFun_some_of_reg hp8 heq0 hy0 h1 hreg1,
      redAtFun_some_of_reg hp8 heq0 hy0 h2 hreg2]
    obtain ⟨h3', hadd'⟩ := e_add_of_X_ne hp8
      (nonsingular_of_eq hp8 hw1.2) (nonsingular_of_eq hp8 hw2.2) hx'
    rw [hadd']
    have hL0 : (Y1' - Y2') / (X1' - X2') = y0 * evalAt x0 L' := by
      rw [hL'ev]; simp only [Y1', Y2']; rw [← mul_sub, mul_div_assoc]
    have hX3' : X3' = ((Y1' - Y2') / (X1' - X2')) ^ 2 - X1' - X2' := by
      have h1_p := reg_and_evalAt_sub hp8 x0
        (reg_and_evalAt_sub hp8 x0
          (reg_and_evalAt_mul hp8 x0 (reg_fRat hp8 x0) (reg_and_evalAt_pow hp8 x0 hL'r 2).1).1
          hreg1).1 hreg2
      have h2_p := reg_and_evalAt_sub hp8 x0
        (reg_and_evalAt_mul hp8 x0 (reg_fRat hp8 x0) (reg_and_evalAt_pow hp8 x0 hL'r 2).1).1 hreg1
      have h3_p := reg_and_evalAt_mul hp8 x0 (reg_fRat hp8 x0) (reg_and_evalAt_pow hp8 x0 hL'r 2).1
      have h4_p := reg_and_evalAt_pow hp8 x0 hL'r 2
      change evalAt x0 x3 = _
      rw [hx3_eq, h1_p.2, h2_p.2, h3_p.2, evalAt_fRat hp8 x0, ← heq0, h4_p.2, hL0]
      ring
    have hY3' : Y3' = -((Y1' - Y2') / (X1' - X2') *
        (((Y1' - Y2') / (X1' - X2')) ^ 2 - X1' - X2' - X1') + Y1') := by
      have h1_p := reg_and_evalAt_add hp8 x0
        (reg_and_evalAt_mul hp8 x0 hL'r (reg_and_evalAt_sub hp8 x0 hreg3 hreg1).1).1 hw1.1
      have h2_p := reg_and_evalAt_mul hp8 x0 hL'r (reg_and_evalAt_sub hp8 x0 hreg3 hreg1).1
      have h3_p := reg_and_evalAt_sub hp8 x0 hreg3 hreg1
      change y0 * evalAt x0 w3 = _
      rw [hw3_eq, evalAt_neg hp8 x0 h1_p.1, h1_p.2, h2_p.2, h3_p.2, ← hX3', hL0]
      simp only [X3', X1', Y1', w1]; ring
    congr 1
  have hfinish_eq : ∀ (hx' : X1' = X2') (hy' : Y1' = Y2') (hy'ne : Y1' ≠ -Y1')
      (L' : RatFunc (ZMod p)),
      IsReg hp8 x0 L' →
      evalAt x0 L' = (3 * X1' ^ 2 - 1) / (2 * y0 ^ 2 * evalAt x0 w1) →
      x3 = fRat p * L' ^ 2 - x1 - x2 →
      w3 = -(L' * (x3 - x1) + w1) →
      redAtFun hp8 heq0 hy0 (WeierstrassCurve.Affine.Point.some X3 Y3 h3) =
        redAtFun hp8 heq0 hy0 (WeierstrassCurve.Affine.Point.some X1 Y1 h1) +
        redAtFun hp8 heq0 hy0 (WeierstrassCurve.Affine.Point.some X2 Y2 h2) := by
    intro hx' hy' hy'ne L' hL'r hL'ev hx3_eq hw3_eq
    rw [redAtFun_some_of_reg hp8 heq0 hy0 h3 hreg3,
      redAtFun_some_of_reg hp8 heq0 hy0 h1 hreg1,
      redAtFun_some_of_reg hp8 heq0 hy0 h2 hreg2]
    have hpt2 : WeierstrassCurve.Affine.Point.some X2' Y2' (nonsingular_of_eq hp8 hw2.2) =
        WeierstrassCurve.Affine.Point.some X1' Y1' (nonsingular_of_eq hp8 hw1.2) := by
      congr 1
      · exact hx'.symm
      · exact hy'.symm
    change WeierstrassCurve.Affine.Point.some X3' Y3' (nonsingular_of_eq hp8 hw3.2) =
      WeierstrassCurve.Affine.Point.some X1' Y1' (nonsingular_of_eq hp8 hw1.2) +
      WeierstrassCurve.Affine.Point.some X2' Y2' (nonsingular_of_eq hp8 hw2.2)
    rw [hpt2]
    obtain ⟨h3', hadd'⟩ := e_add_self_of_Y_ne hp8 (nonsingular_of_eq hp8 hw1.2) hy'ne
    rw [hadd']
    have hw1_ev_ne : evalAt x0 w1 ≠ 0 := fun h0 => hy'ne (by simp [Y1', h0])
    have hL0 : (3 * X1' ^ 2 - 1) / (2 * Y1') = y0 * evalAt x0 L' := by
      rw [hL'ev]; simp only [Y1']
      rw [mul_div_assoc', div_eq_div_iff
        (mul_ne_zero h2F (mul_ne_zero hy0 hw1_ev_ne))
        (mul_ne_zero (mul_ne_zero h2F (pow_ne_zero 2 hy0)) hw1_ev_ne)]
      ring
    have hX3' : X3' = ((3 * X1' ^ 2 - 1) / (2 * Y1')) ^ 2 - 2 * X1' := by
      have h1_p := reg_and_evalAt_sub hp8 x0
        (reg_and_evalAt_sub hp8 x0
          (reg_and_evalAt_mul hp8 x0 (reg_fRat hp8 x0) (reg_and_evalAt_pow hp8 x0 hL'r 2).1).1
          hreg1).1 hreg2
      have h2_p := reg_and_evalAt_sub hp8 x0
        (reg_and_evalAt_mul hp8 x0 (reg_fRat hp8 x0) (reg_and_evalAt_pow hp8 x0 hL'r 2).1).1 hreg1
      have h3_p := reg_and_evalAt_mul hp8 x0 (reg_fRat hp8 x0) (reg_and_evalAt_pow hp8 x0 hL'r 2).1
      have h4_p := reg_and_evalAt_pow hp8 x0 hL'r 2
      change evalAt x0 x3 = _
      rw [hx3_eq, h1_p.2, h2_p.2, h3_p.2, evalAt_fRat hp8 x0, ← heq0, h4_p.2, hL0]
      change _ - X1' - X2' = _
      rw [← hx']; ring
    have hY3' : Y3' = -((3 * X1' ^ 2 - 1) / (2 * Y1') *
        (((3 * X1' ^ 2 - 1) / (2 * Y1')) ^ 2 - 2 * X1' - X1') + Y1') := by
      have h1_p := reg_and_evalAt_add hp8 x0
        (reg_and_evalAt_mul hp8 x0 hL'r (reg_and_evalAt_sub hp8 x0 hreg3 hreg1).1).1 hw1.1
      have h2_p := reg_and_evalAt_mul hp8 x0 hL'r (reg_and_evalAt_sub hp8 x0 hreg3 hreg1).1
      have h3_p := reg_and_evalAt_sub hp8 x0 hreg3 hreg1
      change y0 * evalAt x0 w3 = _
      rw [hw3_eq, evalAt_neg hp8 x0 h1_p.1, h1_p.2, h2_p.2, h3_p.2, ← hX3', hL0]
      simp only [X3', X1', Y1', w1]; ring
    congr 1
  -- Split on X1 = X2 vs X1 ≠ X2
  by_cases hX : X1 = X2
  · subst hX
    have hYsq : Y1 ^ 2 = Y2 ^ 2 := (eparam_eq_of_ns h1).trans (eparam_eq_of_ns h2).symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hYsq with rfl | hyneg
    · by_cases hy1 : Y1 = 0
      · subst hy1
        have h0 := eparam_add_of_Y_eq (c := fRat p) h1 h2 (by simp)
        rw [h0] at hsum; cases hsum
      · have hy1_ne : Y1 ≠ -Y1 := fun hEq =>
          (mul_eq_zero.mp (by linear_combination hEq : (2 : RatFunc (ZMod p)) * Y1 = 0)).elim h2K hy1
        have hEq : h1 = h2 := rfl
        subst hEq
        obtain ⟨h3a, hadd⟩ := eparam_add_self_of_Y_ne h2K hf h1 hy1_ne
        rw [hadd] at hsum
        injection hsum with hX3_raw hY3_raw
        set L := (3 * X1 ^ 2 - (fRat p) ^ 2) / (2 * Y1)
        set L' := (3 * x1 ^ 2 - 1) / (2 * fRat p * w1)
        have hw1_ne : w1 ≠ 0 := div_ne_zero hy1 (pow_ne_zero 2 hf)
        have hL'_eq : L / fRat p = L' := by
          have hY1_eq : Y1 = (fRat p) ^ 2 * w1 := by simp [w1, mul_div_cancel₀ _ (pow_ne_zero 2 hf)]
          have hX1_eq : X1 = fRat p * x1 := by simp [x1, mul_div_cancel₀ _ hf]
          simp only [L, L']
          rw [hY1_eq, hX1_eq, div_div, div_eq_div_iff
            (mul_ne_zero (mul_ne_zero h2K (mul_ne_zero (pow_ne_zero 2 hf) hw1_ne)) hf)
            (mul_ne_zero (mul_ne_zero h2K hf) hw1_ne)]
          ring
        have hL_f : L = fRat p * L' := by rw [← hL'_eq, mul_div_cancel₀ _ hf]
        have hx3_eq : x3 = fRat p * L' ^ 2 - x1 - x1 := by
          simp only [x3, ← hX3_raw]
          have hX1_eq : X1 = fRat p * x1 := by simp [x1, mul_div_cancel₀ _ hf]
          change (L ^ 2 - 2 * X1) / fRat p = _
          rw [hL_f, hX1_eq, div_eq_iff hf]; ring
        have hw3_eq : w3 = -(L' * (x3 - x1) + w1) := by
          simp only [w3, ← hY3_raw]
          have hX3_eq : X3 = fRat p * x3 := by simp [x3, mul_div_cancel₀ _ hf]
          have hX1_eq : X1 = fRat p * x1 := by simp [x1, mul_div_cancel₀ _ hf]
          have hY1_eq : Y1 = (fRat p) ^ 2 * w1 := by simp [w1, mul_div_cancel₀ _ (pow_ne_zero 2 hf)]
          change -(L * (L ^ 2 - 2 * X1 - X1) + Y1) / (fRat p) ^ 2 = _
          rw [hX3_raw, hL_f, hX3_eq, hX1_eq, hY1_eq, div_eq_iff (pow_ne_zero 2 hf)]; ring
        have hL'r : IsReg hp8 x0 L' := hL'_reg_of_eq L' hx3_eq
        have hw1_ev_ne : evalAt x0 w1 ≠ 0 := by
          intro hw1_0
          have hx1_cube : X1' ^ 3 - X1' = 0 := by
            have := hw1.2; change Y1' ^ 2 = X1' ^ 3 - X1' at this
            rw [show Y1' = 0 by simp [Y1', hw1_0], zero_pow (by decide)] at this
            exact this.symm
          have h3r := reg_and_evalAt_three hp8 x0
          have h2r := reg_and_evalAt_two hp8 x0
          have hnum_p := reg_and_evalAt_sub hp8 x0
            (reg_and_evalAt_mul hp8 x0 h3r.1 (reg_and_evalAt_pow hp8 x0 hreg1 2).1).1 (reg_one hp8 x0)
          have hden_p := reg_and_evalAt_mul hp8 x0
            (reg_and_evalAt_mul hp8 x0 h2r.1 (reg_fRat hp8 x0)).1 hw1.1
          have hmul_eq : L' * (2 * fRat p * w1) = 3 * x1 ^ 2 - 1 :=
            div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero h2K hf) hw1_ne)
          have hev_mul := congr_arg (evalAt x0) hmul_eq
          rw [(reg_and_evalAt_mul hp8 x0 hL'r hden_p.1).2, hden_p.2, hw1_0, mul_zero, mul_zero,
            hnum_p.2, (reg_and_evalAt_mul hp8 x0 h3r.1 (reg_and_evalAt_pow hp8 x0 hreg1 2).1).2,
            h3r.2, (reg_and_evalAt_pow hp8 x0 hreg1 2).2, evalAt_one hp8 x0] at hev_mul
          exact h3x2_ne X1' hx1_cube hev_mul.symm
        have h3r := reg_and_evalAt_three hp8 x0
        have h2r := reg_and_evalAt_two hp8 x0
        have hnum_p := reg_and_evalAt_sub hp8 x0
          (reg_and_evalAt_mul hp8 x0 h3r.1 (reg_and_evalAt_pow hp8 x0 hreg1 2).1).1 (reg_one hp8 x0)
        have hden_p := reg_and_evalAt_mul hp8 x0
          (reg_and_evalAt_mul hp8 x0 h2r.1 (reg_fRat hp8 x0)).1 hw1.1
        have hden_ev : evalAt x0 (2 * fRat p * w1) = 2 * y0 ^ 2 * evalAt x0 w1 := by
          rw [hden_p.2, (reg_and_evalAt_mul hp8 x0 h2r.1 (reg_fRat hp8 x0)).2, h2r.2,
            evalAt_fRat hp8 x0, ← heq0]
        have hden_ne : evalAt x0 (2 * fRat p * w1) ≠ 0 := by
          rw [hden_ev]; exact mul_ne_zero (mul_ne_zero h2F (pow_ne_zero 2 hy0)) hw1_ev_ne
        have hL'ev : evalAt x0 L' = (3 * X1' ^ 2 - 1) / (2 * y0 ^ 2 * evalAt x0 w1) := by
          rw [(reg_and_evalAt_div hp8 x0 hnum_p.1 hden_p.1 hden_ne).2, hden_ev, hnum_p.2,
            (reg_and_evalAt_mul hp8 x0 h3r.1 (reg_and_evalAt_pow hp8 x0 hreg1 2).1).2,
            h3r.2, (reg_and_evalAt_pow hp8 x0 hreg1 2).2, evalAt_one hp8 x0]
        have hY1'_ne : Y1' ≠ -Y1' := fun hEq =>
          (mul_eq_zero.mp (by linear_combination hEq : (2 : ZMod p) * Y1' = 0)).elim h2F
            (mul_ne_zero hy0 hw1_ev_ne)
        exact hfinish_eq rfl rfl hY1'_ne L' hL'r hL'ev hx3_eq hw3_eq
    · subst hyneg
      have h0 := eparam_add_of_Y_eq (c := fRat p) h1 h2 rfl
      rw [h0] at hsum; cases hsum
  · -- X1 ≠ X2
    obtain ⟨h3a, hadd⟩ := eparam_add_of_X_ne h2K hf h1 h2 hX
    rw [hadd] at hsum
    injection hsum with hX3_raw hY3_raw
    have hxne : x1 - x2 ≠ 0 := fun h0 => hX (by
      have := congr_arg (· * fRat p) (sub_eq_zero.mp h0)
      simpa [x1, x2, div_mul_cancel₀ _ hf] using this)
    set L := (Y1 - Y2) / (X1 - X2)
    set L' := (w1 - w2) / (x1 - x2)
    have hL'_eq : L / fRat p = L' := by
      have hX1 : X1 = fRat p * x1 := by simp [x1, mul_div_cancel₀ _ hf]
      have hX2 : X2 = fRat p * x2 := by simp [x2, mul_div_cancel₀ _ hf]
      have hY1 : Y1 = (fRat p) ^ 2 * w1 := by simp [w1, mul_div_cancel₀ _ (pow_ne_zero 2 hf)]
      have hY2 : Y2 = (fRat p) ^ 2 * w2 := by simp [w2, mul_div_cancel₀ _ (pow_ne_zero 2 hf)]
      have hXsub : X1 - X2 ≠ 0 := sub_ne_zero.mpr hX
      simp only [L, L']
      rw [hX1, hX2] at hXsub
      rw [hX1, hX2, hY1, hY2]
      rw [div_div, div_eq_div_iff (mul_ne_zero hXsub hf) hxne]; ring
    have hL_f : L = fRat p * L' := by rw [← hL'_eq, mul_div_cancel₀ _ hf]
    have hx3_eq : x3 = fRat p * L' ^ 2 - x1 - x2 := by
      simp only [x3, ← hX3_raw]
      have hX1 : X1 = fRat p * x1 := by simp [x1, mul_div_cancel₀ _ hf]
      have hX2 : X2 = fRat p * x2 := by simp [x2, mul_div_cancel₀ _ hf]
      change (L ^ 2 - X1 - X2) / fRat p = _
      rw [hL_f, hX1, hX2, div_eq_iff hf]; ring
    have hw3_eq : w3 = -(L' * (x3 - x1) + w1) := by
      simp only [w3, ← hY3_raw]
      have hX3 : X3 = fRat p * x3 := by simp [x3, mul_div_cancel₀ _ hf]
      have hX1 : X1 = fRat p * x1 := by simp [x1, mul_div_cancel₀ _ hf]
      have hY1 : Y1 = (fRat p) ^ 2 * w1 := by simp [w1, mul_div_cancel₀ _ (pow_ne_zero 2 hf)]
      change -(L * (L ^ 2 - X1 - X2 - X1) + Y1) / (fRat p) ^ 2 = _
      rw [hX3_raw, hL_f, hX3, hX1, hY1, div_eq_iff (pow_ne_zero 2 hf)]; ring
    have hL'r : IsReg hp8 x0 L' := hL'_reg_of_eq L' hx3_eq
    by_cases hx' : X1' = X2'
    · -- X1' = X2', X1 ≠ X2
      have hYsq' : Y1' ^ 2 = Y2' ^ 2 := by
        have h1e : Y1' ^ 2 = X1' ^ 3 - X1' := hw1.2
        have h2e : Y2' ^ 2 = X2' ^ 3 - X2' := hw2.2
        rw [h1e, h2e, hx']
      have hw12_ev_ne : evalAt x0 w1 + evalAt x0 w2 ≠ 0 := by
        intro hw_add0
        have hw12_sub0 : evalAt x0 w1 - evalAt x0 w2 = 0 := by
          have hmul_eq : L' * (x1 - x2) = w1 - w2 := div_mul_cancel₀ _ hxne
          have hev_mul := congr_arg (evalAt x0) hmul_eq
          rw [(reg_and_evalAt_mul hp8 x0 hL'r (reg_and_evalAt_sub hp8 x0 hreg1 hreg2).1).2,
            (reg_and_evalAt_sub hp8 x0 hreg1 hreg2).2,
            (reg_and_evalAt_sub hp8 x0 hw1.1 hw2.1).2] at hev_mul
          change evalAt x0 L' * (X1' - X2') = _ at hev_mul
          rw [hx', sub_self, mul_zero] at hev_mul
          exact hev_mul.symm
        have hw1_0 : evalAt x0 w1 = 0 := by
          have : (2 : ZMod p) * evalAt x0 w1 = 0 := by linear_combination hw_add0 + hw12_sub0
          exact (mul_eq_zero.mp this).resolve_left h2F
        have hx1_cube : X1' ^ 3 - X1' = 0 := by
          have := hw1.2; change Y1' ^ 2 = X1' ^ 3 - X1' at this
          rw [show Y1' = 0 by simp [Y1', hw1_0], zero_pow (by decide)] at this
          exact this.symm
        have hpoly_eq : L' * (fRat p * (w1 + w2)) = x1 ^ 2 + x1 * x2 + x2 ^ 2 - 1 := by
          apply mul_left_cancel₀ hxne
          have hLx : (x1 - x2) * L' = w1 - w2 := by
            rw [mul_comm]; exact div_mul_cancel₀ _ hxne
          linear_combination fRat p * (w1 + w2) * hLx + (heq1' - heq2')
        have hnum_reg : IsReg hp8 x0 (x1 ^ 2 + x1 * x2 + x2 ^ 2 - 1) :=
          (reg_and_evalAt_sub hp8 x0
            (reg_and_evalAt_add hp8 x0
              (reg_and_evalAt_add hp8 x0 (reg_and_evalAt_pow hp8 x0 hreg1 2).1
                (reg_and_evalAt_mul hp8 x0 hreg1 hreg2).1).1
              (reg_and_evalAt_pow hp8 x0 hreg2 2).1).1 (reg_one hp8 x0)).1
        have hden_p := reg_and_evalAt_mul hp8 x0 (reg_fRat hp8 x0)
          (reg_and_evalAt_add hp8 x0 hw1.1 hw2.1).1
        have hev_p := congr_arg (evalAt x0) hpoly_eq
        rw [(reg_and_evalAt_mul hp8 x0 hL'r hden_p.1).2, hden_p.2,
          (reg_and_evalAt_add hp8 x0 hw1.1 hw2.1).2, hw_add0, mul_zero, mul_zero,
          (reg_and_evalAt_sub hp8 x0
            (reg_and_evalAt_add hp8 x0
              (reg_and_evalAt_add hp8 x0 (reg_and_evalAt_pow hp8 x0 hreg1 2).1
                (reg_and_evalAt_mul hp8 x0 hreg1 hreg2).1).1
              (reg_and_evalAt_pow hp8 x0 hreg2 2).1).1 (reg_one hp8 x0)).2,
          (reg_and_evalAt_add hp8 x0
            (reg_and_evalAt_add hp8 x0 (reg_and_evalAt_pow hp8 x0 hreg1 2).1
              (reg_and_evalAt_mul hp8 x0 hreg1 hreg2).1).1
            (reg_and_evalAt_pow hp8 x0 hreg2 2).1).2,
          (reg_and_evalAt_add hp8 x0 (reg_and_evalAt_pow hp8 x0 hreg1 2).1
            (reg_and_evalAt_mul hp8 x0 hreg1 hreg2).1).2,
          (reg_and_evalAt_pow hp8 x0 hreg1 2).2,
          (reg_and_evalAt_mul hp8 x0 hreg1 hreg2).2,
          (reg_and_evalAt_pow hp8 x0 hreg2 2).2, evalAt_one hp8 x0] at hev_p
        change 0 = X1' ^ 2 + X1' * X2' + X2' ^ 2 - 1 at hev_p
        rw [← hx'] at hev_p
        exact h3x2_ne X1' hx1_cube (by linear_combination -hev_p)
      have hy' : Y1' = Y2' := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hYsq' with h | h
        · exact h
        · exfalso; apply hw12_ev_ne
          have : y0 * (evalAt x0 w1 + evalAt x0 w2) = 0 := by
            change y0 * evalAt x0 w1 = -(y0 * evalAt x0 w2) at h; linear_combination h
          exact (mul_eq_zero.mp this).resolve_left hy0
      have hw1_eq_w2 : evalAt x0 w1 = evalAt x0 w2 := mul_left_cancel₀ hy0 hy'
      have hw1_ev_ne : evalAt x0 w1 ≠ 0 := fun h0 => hw12_ev_ne (by rw [← hw1_eq_w2, h0, add_zero])
      have hY1'_ne : Y1' ≠ -Y1' := fun hEq =>
        (mul_eq_zero.mp (by linear_combination hEq : (2 : ZMod p) * Y1' = 0)).elim h2F
          (mul_ne_zero hy0 hw1_ev_ne)
      have hw12_ne : w1 + w2 ≠ 0 := fun h0 => by
        have := (reg_and_evalAt_add hp8 x0 hw1.1 hw2.1).2
        rw [h0, evalAt_zero hp8 x0] at this
        exact hw12_ev_ne this.symm
      have hL'_alt : L' = (x1 ^ 2 + x1 * x2 + x2 ^ 2 - 1) / (fRat p * (w1 + w2)) := by
        simp only [L']
        rw [div_eq_div_iff hxne (mul_ne_zero hf hw12_ne)]
        linear_combination heq1' - heq2'
      have hnum_p := reg_and_evalAt_sub hp8 x0
        (reg_and_evalAt_add hp8 x0
          (reg_and_evalAt_add hp8 x0 (reg_and_evalAt_pow hp8 x0 hreg1 2).1
            (reg_and_evalAt_mul hp8 x0 hreg1 hreg2).1).1
          (reg_and_evalAt_pow hp8 x0 hreg2 2).1).1 (reg_one hp8 x0)
      have hden_p := reg_and_evalAt_mul hp8 x0 (reg_fRat hp8 x0)
        (reg_and_evalAt_add hp8 x0 hw1.1 hw2.1).1
      have hden_ev : evalAt x0 (fRat p * (w1 + w2)) = 2 * y0 ^ 2 * evalAt x0 w1 := by
        rw [hden_p.2, evalAt_fRat hp8 x0, ← heq0, (reg_and_evalAt_add hp8 x0 hw1.1 hw2.1).2,
          ← hw1_eq_w2]; ring
      have hden_ne : evalAt x0 (fRat p * (w1 + w2)) ≠ 0 := by
        rw [hden_ev]; exact mul_ne_zero (mul_ne_zero h2F (pow_ne_zero 2 hy0)) hw1_ev_ne
      have hL'ev : evalAt x0 L' = (3 * X1' ^ 2 - 1) / (2 * y0 ^ 2 * evalAt x0 w1) := by
        rw [hL'_alt, (reg_and_evalAt_div hp8 x0 hnum_p.1 hden_p.1 hden_ne).2, hden_ev, hnum_p.2,
          (reg_and_evalAt_add hp8 x0
            (reg_and_evalAt_add hp8 x0 (reg_and_evalAt_pow hp8 x0 hreg1 2).1
              (reg_and_evalAt_mul hp8 x0 hreg1 hreg2).1).1
            (reg_and_evalAt_pow hp8 x0 hreg2 2).1).2,
          (reg_and_evalAt_add hp8 x0 (reg_and_evalAt_pow hp8 x0 hreg1 2).1
            (reg_and_evalAt_mul hp8 x0 hreg1 hreg2).1).2,
          (reg_and_evalAt_pow hp8 x0 hreg1 2).2,
          (reg_and_evalAt_mul hp8 x0 hreg1 hreg2).2,
          (reg_and_evalAt_pow hp8 x0 hreg2 2).2, evalAt_one hp8 x0]
        change (X1' ^ 2 + X1' * X2' + X2' ^ 2 - 1) / _ = _
        rw [← hx']; congr 1; ring
      exact hfinish_eq hx' hy' hY1'_ne L' hL'r hL'ev hx3_eq hw3_eq
    · -- X1' ≠ X2'
      have hsub_ne : evalAt x0 (x1 - x2) ≠ 0 := by
        rw [(reg_and_evalAt_sub hp8 x0 hreg1 hreg2).2]; exact sub_ne_zero.mpr hx'
      have hL'ev : evalAt x0 L' = (evalAt x0 w1 - evalAt x0 w2) / (X1' - X2') := by
        rw [(reg_and_evalAt_div hp8 x0 (reg_and_evalAt_sub hp8 x0 hw1.1 hw2.1).1
          (reg_and_evalAt_sub hp8 x0 hreg1 hreg2).1 hsub_ne).2,
          (reg_and_evalAt_sub hp8 x0 hw1.1 hw2.1).2,
          (reg_and_evalAt_sub hp8 x0 hreg1 hreg2).2]
      exact hfinish_ne hx' L' hL'r hL'ev hx3_eq hw3_eq

/-- The specialization group homomorphism `redAt : Ef(𝔽_p(t)) →+ E(𝔽_p)` at `(x0, y0)` with `y0 ≠ 0`. -/
noncomputable def redAt (hp8 : p % 8 = 1) {x0 y0 : ZMod p}
    (heq0 : y0 ^ 2 = x0 ^ 3 - x0) (hy0 : y0 ≠ 0) :
    (Ef p).toAffine.Point →+ (OMA.S_mo_275852.E p).toAffine.Point where
  toFun := redAtFun hp8 heq0 hy0
  map_zero' := rfl
  map_add' P Q := by
    have h2K := ratFunc_two_ne_zero (p := p) hp8
    have hf := fRat_ne_zero (p := p)
    have hpole_iff : ∀ R : (Ef p).toAffine.Point,
        (R = 0 ∨ (xNorm (fRat p) R ≠ 0 ∧ (vAt p hp8 x0).val (xNorm (fRat p) R) < 0)) ↔
        (R = 0 ∨ ¬ IsReg hp8 x0 (xNorm (fRat p) R)) := by
      intro R
      constructor
      · rintro (rfl | ⟨hne, hlt⟩)
        · exact Or.inl rfl
        · right; rintro (h0 | hge)
          · exact hne h0
          · omega
      · rintro (rfl | hnreg)
        · exact Or.inl rfl
        · right
          refine ⟨fun h0 => hnreg (Or.inl h0), ?_⟩
          by_contra hge; push Not at hge; exact hnreg (Or.inr hge)
    have hred_of_pole : ∀ R : (Ef p).toAffine.Point,
        (R = 0 ∨ ¬ IsReg hp8 x0 (xNorm (fRat p) R)) → redAtFun hp8 heq0 hy0 R = 0 := by
      intro R hR
      cases R with
      | zero => rfl
      | some X Y h =>
        have hnreg : ¬ IsReg hp8 x0 (X / fRat p) := hR.resolve_left (by intro h0; cases h0)
        exact redAtFun_some_of_not_reg hp8 heq0 hy0 h hnreg
    have hpole_neg : ∀ R : (Ef p).toAffine.Point,
        (R = 0 ∨ ¬ IsReg hp8 x0 (xNorm (fRat p) R)) →
        (-R = 0 ∨ ¬ IsReg hp8 x0 (xNorm (fRat p) (-R))) := by
      intro R hR
      cases R with
      | zero => left; change -(0 : (Ef p).toAffine.Point) = 0; simp
      | some X Y h =>
        right
        rw [eparam_neg_some h2K hf]
        exact hR.resolve_left (by intro h0; cases h0)
    have hpole_add : ∀ A B : (Ef p).toAffine.Point,
        (A = 0 ∨ ¬ IsReg hp8 x0 (xNorm (fRat p) A)) →
        (B = 0 ∨ ¬ IsReg hp8 x0 (xNorm (fRat p) B)) →
        (A + B = 0 ∨ ¬ IsReg hp8 x0 (xNorm (fRat p) (A + B))) := fun A B hA hB =>
      (hpole_iff (A + B)).mp ((vAt p hp8 x0).neg_val_add_closed hf h2K
        ((hpole_iff A).mpr hA) ((hpole_iff B).mpr hB))
    -- Handle pole + regular via symmetry using Case C
    have hpole_add_reg : ∀ A B : (Ef p).toAffine.Point,
        (A = 0 ∨ ¬ IsReg hp8 x0 (xNorm (fRat p) A)) →
        (∃ X2 Y2 h2, B = WeierstrassCurve.Affine.Point.some X2 Y2 h2 ∧ IsReg hp8 x0 (X2 / fRat p)) →
        redAtFun hp8 heq0 hy0 (A + B) = redAtFun hp8 heq0 hy0 A + redAtFun hp8 heq0 hy0 B := by
      rintro A B hA ⟨X2, Y2, h2, rfl, hreg2⟩
      rw [hred_of_pole A hA, zero_add]
      set R := -(A + WeierstrassCurve.Affine.Point.some X2 Y2 h2)
      have hR_not_pole : ¬ (R = 0 ∨ ¬ IsReg hp8 x0 (xNorm (fRat p) R)) := by
        intro hRp
        have hB_eq : WeierstrassCurve.Affine.Point.some X2 Y2 h2 = (-A) + (-R) := by
          simp only [R]; abel
        have hBp := hpole_add (-A) (-R) (hpole_neg A hA) (hpole_neg R hRp)
        rw [← hB_eq] at hBp
        exact hBp.elim (fun h0 => by cases h0) (fun hn => hn hreg2)
      cases hR_eq : R with
      | zero => exact absurd (Or.inl rfl) (hR_eq ▸ hR_not_pole)
      | some XR YR hR =>
        have hregR : IsReg hp8 x0 (XR / fRat p) := by
          by_contra hn; exact hR_not_pole (Or.inr (by rw [hR_eq]; exact hn))
        have hBR : WeierstrassCurve.Affine.Point.some X2 Y2 h2 +
            WeierstrassCurve.Affine.Point.some XR YR hR = -A := by
          rw [← hR_eq]; simp only [R]; abel
        have hBR_pole : WeierstrassCurve.Affine.Point.some X2 Y2 h2 +
            WeierstrassCurve.Affine.Point.some XR YR hR = 0 ∨
            ¬ IsReg hp8 x0 (xNorm (fRat p) (WeierstrassCurve.Affine.Point.some X2 Y2 h2 +
              WeierstrassCurve.Affine.Point.some XR YR hR)) := by
          rw [hBR]; exact hpole_neg A hA
        have hsum0 := redAtFun_reg_add_reg_pole hp8 heq0 hy0 h2 hR hreg2 hregR hBR_pole
        rw [← hR_eq, redAtFun_neg hp8 heq0 hy0] at hsum0
        exact (eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact hsum0)).symm
    by_cases hPp : P = 0 ∨ ¬ IsReg hp8 x0 (xNorm (fRat p) P)
    · by_cases hQp : Q = 0 ∨ ¬ IsReg hp8 x0 (xNorm (fRat p) Q)
      · rw [hred_of_pole (P + Q) (hpole_add P Q hPp hQp),
          hred_of_pole P hPp, hred_of_pole Q hQp, zero_add]
      · cases Q with
        | zero => exact absurd (Or.inl rfl) hQp
        | some X2 Y2 h2 =>
          have hreg2 : IsReg hp8 x0 (X2 / fRat p) := by
            by_contra hn; exact hQp (Or.inr hn)
          exact hpole_add_reg P _ hPp ⟨X2, Y2, h2, rfl, hreg2⟩
    · by_cases hQp : Q = 0 ∨ ¬ IsReg hp8 x0 (xNorm (fRat p) Q)
      · cases P with
        | zero => exact absurd (Or.inl rfl) hPp
        | some X1 Y1 h1 =>
          have hreg1 : IsReg hp8 x0 (X1 / fRat p) := by
            by_contra hn; exact hPp (Or.inr hn)
          rw [add_comm, add_comm (redAtFun hp8 heq0 hy0 _)]
          exact hpole_add_reg Q _ hQp ⟨X1, Y1, h1, rfl, hreg1⟩
      · cases P with
        | zero => exact absurd (Or.inl rfl) hPp
        | some X1 Y1 h1 =>
          cases Q with
          | zero => exact absurd (Or.inl rfl) hQp
          | some X2 Y2 h2 =>
            have hreg1 : IsReg hp8 x0 (X1 / fRat p) := by by_contra hn; exact hPp (Or.inr hn)
            have hreg2 : IsReg hp8 x0 (X2 / fRat p) := by by_contra hn; exact hQp (Or.inr hn)
            by_cases hPQp : WeierstrassCurve.Affine.Point.some X1 Y1 h1 +
                WeierstrassCurve.Affine.Point.some X2 Y2 h2 = 0 ∨
                ¬ IsReg hp8 x0 (xNorm (fRat p) (WeierstrassCurve.Affine.Point.some X1 Y1 h1 +
                  WeierstrassCurve.Affine.Point.some X2 Y2 h2))
            · rw [hred_of_pole _ hPQp,
                redAtFun_reg_add_reg_pole hp8 heq0 hy0 h1 h2 hreg1 hreg2 hPQp]
            · cases hsum : WeierstrassCurve.Affine.Point.some X1 Y1 h1 +
                  WeierstrassCurve.Affine.Point.some X2 Y2 h2 with
              | zero => exact absurd (Or.inl hsum) hPQp
              | some X3 Y3 h3 =>
                have hreg3 : IsReg hp8 x0 (X3 / fRat p) := by
                  by_contra hn; exact hPQp (Or.inr (by rw [hsum]; exact hn))
                exact redAtFun_reg_add_reg_reg hp8 heq0 hy0 h1 h2 h3 hreg1 hreg2 hreg3 hsum

private lemma redAt_P_id (hp8 : p % 8 = 1) {x0 y0 : ZMod p}
    (heq0 : y0 ^ 2 = x0 ^ 3 - x0) (hy0 : y0 ≠ 0) :
    redAt hp8 heq0 hy0 (P_id p hp8) =
      WeierstrassCurve.Affine.Point.some x0 y0 (nonsingular_of_eq hp8 heq0) := by
  change redAtFun hp8 heq0 hy0 (P_id p hp8) = _
  dsimp only [P_id]
  have hx : fRat p * tRat p / fRat p = tRat p := mul_div_cancel_left₀ _ fRat_ne_zero
  have hw : (fRat p) ^ 2 / (fRat p) ^ 2 = 1 := div_self (pow_ne_zero 2 fRat_ne_zero)
  have hreg : IsReg hp8 x0 (fRat p * tRat p / fRat p) := by rw [hx]; exact reg_tRat hp8 x0
  rw [redAtFun_some_of_reg hp8 heq0 hy0 _ hreg]
  congr 1
  · rw [hx, evalAt_tRat hp8 x0]
  · rw [hw, evalAt_one hp8 x0, mul_one]

private lemma xNorm_cmEf (hp8 : p % 8 = 1) (hpa : p = a ^ 2 + 1) (Q : (Ef p).toAffine.Point) :
    xNorm (fRat p) (cmEf p a hp8 hpa Q) = -(xNorm (fRat p) Q) := by
  cases Q with
  | zero =>
    change xNorm (fRat p) 0 = -(xNorm (fRat p) 0)
    simp [xNorm]
  | some X Y h =>
    change (-X) / fRat p = -(X / fRat p)
    exact neg_div (fRat p) X

/-! #### Main consequences: `a • P = 0` and `#E[ℓ] ≤ ℓ^2` -/

lemma kill_by_a (hp8 : p % 8 = 1) (hpa : p = a ^ 2 + 1) :
    ∀ P : (OMA.S_mo_275852.E p).toAffine.Point, a • P = 0 := by
  have ⟨hp17, _, ha4⟩ := p_ge_17 (Fact.out : p.Prime) hp8 hpa
  have h2F := zmod_two_ne_zero (p := p) hp8
  intro P
  cases P with
  | zero => exact nsmul_zero a
  | some x0 y0 h =>
    have heq0 : y0 ^ 2 = x0 ^ 3 - x0 := e_eq_of_ns h
    by_cases hy0 : y0 = 0
    · subst hy0
      have h2P : 2 • WeierstrassCurve.Affine.Point.some x0 0 h = 0 := by
        rw [two_nsmul]; exact e_add_of_Y_eq h h (by simp)
      rcases ha4 with ⟨k, hk⟩
      have ha2 : a = 2 * (2 * k) := by omega
      rw [ha2, mul_nsmul, h2P, nsmul_zero]
    · set φ := redAt hp8 heq0 hy0
      have hP : φ (P_id p hp8) = WeierstrassCurve.Affine.Point.some x0 y0 h := redAt_P_id hp8 heq0 hy0
      have hcm_zero : φ (cmEf p a hp8 hpa (P_pi p hp8 - P_id p hp8)) = 0 := by
        set Q := cmEf p a hp8 hpa (P_pi p hp8 - P_id p hp8)
        cases hQ : Q with
        | zero => exact map_zero φ
        | some X Y hns =>
          change redAtFun hp8 heq0 hy0 (WeierstrassCurve.Affine.Point.some X Y hns) = 0
          have hnreg : ¬ IsReg hp8 x0 (X / fRat p) := by
            have hx_eq : X / fRat p =
                -(algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) (numPiSubId p) /
                  algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) (denPiSubId p)) := by
              have h1 : X / fRat p = xNorm (fRat p) Q := by rw [hQ]; rfl
              rw [h1, xNorm_cmEf, xNorm_P_pi_sub_P_id hp8]
            have hnum_ev : (numPiSubId p).eval x0 = 4 * y0 ^ 2 := by
              have hf_ev : (fPoly p).eval x0 = y0 ^ 2 := by
                simp only [fPoly, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, ← heq0]
              have hpow : (y0 ^ 2) ^ ((p - 1) / 2) = 1 := by
                rw [← pow_mul, show 2 * ((p - 1) / 2) = p - 1 by omega]
                exact ZMod.pow_card_sub_one_eq_one hy0
              have hXp : x0 ^ p - x0 = 0 := by rw [ZMod.pow_card, sub_self]
              simp only [numPiSubId, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
                Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X, hf_ev, hpow, hXp]
              ring
            have h4F : (4 : ZMod p) ≠ 0 := by
              rw [show (4 : ZMod p) = 2 * 2 by ring]; exact mul_ne_zero h2F h2F
            have hnum_ev_ne : (numPiSubId p).eval x0 ≠ 0 := by
              rw [hnum_ev]; exact mul_ne_zero h4F (pow_ne_zero 2 hy0)
            have hnum_ne : numPiSubId p ≠ 0 := fun h0 => hnum_ev_ne (by rw [h0, Polynomial.eval_zero])
            have hden_ev : (denPiSubId p).eval x0 = 0 := by
              simp [denPiSubId, ZMod.pow_card]
            have hden_deg := natDegree_denPiSubId (p := p) hp8
            have hden_ne : denPiSubId p ≠ 0 := fun h0 => by
              rw [h0, Polynomial.natDegree_zero] at hden_deg; omega
            have hnum_ord : ordAt x0 (numPiSubId p) = 0 :=
              (ordAt_eq_zero_iff x0 hnum_ne).mpr hnum_ev_ne
            have hden_ord : 0 < ordAt x0 (denPiSubId p) :=
              (ordAt_pos_iff x0 hden_ne).mpr hden_ev
            have hx_ne : X / fRat p ≠ 0 := by
              rw [hx_eq, neg_ne_zero]
              have hinj := IsFractionRing.injective (Polynomial (ZMod p)) (RatFunc (ZMod p))
              exact div_ne_zero
                (fun h0 => hnum_ne (hinj (by rw [map_zero]; exact h0)))
                (fun h0 => hden_ne (hinj (by rw [map_zero]; exact h0)))
            have hv_lt : (vAt p hp8 x0).val (X / fRat p) < 0 := by
              rw [hx_eq, (vAt p hp8 x0).val_neg, vAt_div hp8 x0 hnum_ne hden_ne, hnum_ord]
              omega
            rintro (h0 | hge)
            · exact hx_ne h0
            · omega
          exact redAtFun_some_of_not_reg hp8 heq0 hy0 hns hnreg
      rw [← hP, ← map_nsmul]
      rcases a_smul_P_id_eq_pm_cm (p := p) hp8 hpa with heq | heq
      · rw [heq, hcm_zero]
      · rw [heq, map_neg, hcm_zero, neg_zero]

lemma torsion_card_le (hp8 : p % 8 = 1) :
    ∀ ℓ : ℕ, ℓ.Prime →
      Nat.card {P : (OMA.S_mo_275852.E p).toAffine.Point // ℓ • P = 0} ≤ ℓ ^ 2 := by
  have h2F := zmod_two_ne_zero (p := p) hp8
  let : Fintype (OMA.S_mo_275852.E p).toAffine.Point := Fintype.ofEquiv _ (ePointEquiv p hp8)
  intro ℓ hℓ
  by_cases hℓ2 : ℓ = 2
  · subst hℓ2
    let f : {P : (OMA.S_mo_275852.E p).toAffine.Point // 2 • P = 0} → Option (Fin 3) := fun ⟨P, _⟩ =>
      match P with
      | .zero => none
      | .some x _ _ => if x = 0 then some 0 else if x = 1 then some 1 else some 2
    have h2_char : ∀ {x y : ZMod p} (h : (OMA.S_mo_275852.E p).toAffine.Nonsingular x y),
        2 • WeierstrassCurve.Affine.Point.some x y h = 0 →
        y = 0 ∧ (x = 0 ∨ x = 1 ∨ x = -1) := by
      intro x y h h2P
      rw [two_nsmul] at h2P
      have hneg : WeierstrassCurve.Affine.Point.some x y h =
          -(WeierstrassCurve.Affine.Point.some x y h) := eq_neg_of_add_eq_zero_left h2P
      rw [e_neg_some hp8] at hneg
      injection hneg with _ hy
      have hy0 : y = 0 := (mul_eq_zero.mp (by linear_combination hy : (2 : ZMod p) * y = 0)).resolve_left h2F
      have heq := e_eq_of_ns h
      rw [hy0, zero_pow (by decide)] at heq
      have hfac : x * (x - 1) * (x + 1) = 0 := by linear_combination -heq
      refine ⟨hy0, ?_⟩
      rcases mul_eq_zero.mp hfac with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
      · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h3))
    have hinj : Function.Injective f := by
      rintro ⟨P1, h1⟩ ⟨P2, h2⟩ heq
      apply Subtype.ext
      cases P1 with
      | zero =>
        cases P2 with
        | zero => rfl
        | some x2 y2 hns2 =>
          simp only [f] at heq
          split_ifs at heq
      | some x1 y1 hns1 =>
        cases P2 with
        | zero =>
          simp only [f] at heq
          split_ifs at heq
        | some x2 y2 hns2 =>
          obtain ⟨hy1, hx1⟩ := h2_char hns1 h1
          obtain ⟨hy2, hx2⟩ := h2_char hns2 h2
          subst hy1 hy2
          simp only [f] at heq
          have hx_eq : x1 = x2 := by
            by_cases h10 : x1 = 0
            · rw [if_pos h10] at heq
              by_cases h20 : x2 = 0
              · rw [h10, h20]
              · rw [if_neg h20] at heq
                split_ifs at heq <;> simp at heq
            · rw [if_neg h10] at heq
              by_cases h11 : x1 = 1
              · rw [if_pos h11] at heq
                by_cases h20 : x2 = 0
                · rw [if_pos h20] at heq; simp at heq
                · rw [if_neg h20] at heq
                  by_cases h21 : x2 = 1
                  · rw [h11, h21]
                  · rw [if_neg h21] at heq; simp at heq
              · rw [if_neg h11] at heq
                have hx1m : x1 = -1 := (hx1.resolve_left h10).resolve_left h11
                by_cases h20 : x2 = 0
                · rw [if_pos h20] at heq; simp at heq
                · rw [if_neg h20] at heq
                  by_cases h21 : x2 = 1
                  · rw [if_pos h21] at heq; simp at heq
                  · have hx2m : x2 = -1 := (hx2.resolve_left h20).resolve_left h21
                    rw [hx1m, hx2m]
          subst hx_eq; rfl
    rw [Nat.card_eq_fintype_card]
    have hle := Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_option, Fintype.card_fin] at hle
    omega
  · -- Odd prime ℓ
    have hℓ_ge3 : 3 ≤ ℓ := by have := hℓ.two_le; omega
    have hcop2ℓ : Nat.Coprime 2 ℓ := by
      rw [Nat.coprime_comm, hℓ.coprime_iff_not_dvd]
      intro hd
      have := Nat.le_of_dvd (by decide) hd
      omega
    set Qℓ := ℓ • P_id p hp8
    have hQℓ_h : hPt p Qℓ = ℓ ^ 2 := by
      let hZ : (Ef p).toAffine.Point → ℤ := fun Q => (hPt p Q : ℤ)
      have hZ0 : hZ 0 = 0 := by simp [hZ, hPt_zero]
      have hZpar : ∀ Q1 Q2, hZ (Q1 + Q2) + hZ (Q1 - Q2) = 2 * hZ Q1 + 2 * hZ Q2 := fun Q1 Q2 => by
        dsimp only [hZ]; exact_mod_cast hPt_parallelogram hp8 Q1 Q2
      have hsq := quad_form_nsmul hZ hZ0 hZpar ℓ (P_id p hp8)
      rw [show hZ (P_id p hp8) = 1 by simp [hZ, hPt_P_id hp8], mul_one] at hsq
      dsimp only [hZ] at hsq
      exact_mod_cast hsq
    have hQℓ_E0 : Qℓ ∈ E0Subgroup p hp8 := (E0Subgroup p hp8).nsmul_mem (P_id_mem_E0 hp8) ℓ
    have hQℓ_ne : Qℓ ≠ 0 := by
      intro h0
      rw [h0, hPt_zero] at hQℓ_h
      nlinarith
    cases hQℓ_eq : Qℓ with
    | zero => exact absurd hQℓ_eq hQℓ_ne
    | some Xℓ Yℓ hℓ_ns =>
      set rℓ := Xℓ / fRat p
      set u := rℓ.num
      set v := rℓ.denom
      have hv_ne : v ≠ 0 := RatFunc.denom_ne_zero rℓ
      have hv_deg_lt : v.natDegree < u.natDegree := by
        rcases hQℓ_E0 with h0 | ⟨_, hlt⟩
        · exact absurd h0 hQℓ_ne
        · rw [hQℓ_eq] at hlt
          change (v.natDegree : ℤ) - (u.natDegree : ℤ) < 0 at hlt
          omega
      have hv_deg_le : v.natDegree ≤ ℓ ^ 2 - 1 := by
        rw [hQℓ_eq] at hQℓ_h
        change max u.natDegree v.natDegree = ℓ ^ 2 at hQℓ_h
        omega
      let S : Finset (ZMod p) := Finset.univ.filter fun x0 : ZMod p =>
        ∃ (y0 : ZMod p) (h : (OMA.S_mo_275852.E p).toAffine.Nonsingular x0 y0),
          ℓ • WeierstrassCurve.Affine.Point.some x0 y0 h = 0
      have hS_dvd : ∀ x0 ∈ S, (Polynomial.X - Polynomial.C x0) ^ 2 ∣ v := by
        intro x0 hx0
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx0
        rcases hx0 with ⟨y0, hns0, hkill0⟩
        have heq0 : y0 ^ 2 = x0 ^ 3 - x0 := e_eq_of_ns hns0
        have hy0 : y0 ≠ 0 := by
          intro h0
          subst h0
          have h2P : 2 • WeierstrassCurve.Affine.Point.some x0 0 hns0 = 0 := by
            rw [two_nsmul]; exact e_add_of_Y_eq hns0 hns0 (by simp)
          have hbez : (2 : ℤ) * Nat.gcdA 2 ℓ + (ℓ : ℤ) * Nat.gcdB 2 ℓ = 1 := by
            have := Nat.gcd_eq_gcd_ab 2 ℓ
            rw [hcop2ℓ.gcd_eq_one, Nat.cast_one, Nat.cast_ofNat] at this
            linarith
          have hP0 : WeierstrassCurve.Affine.Point.some x0 0 hns0 = 0 := by
            set P0 := WeierstrassCurve.Affine.Point.some x0 0 hns0
            calc P0 = (1 : ℤ) • P0 := (one_zsmul P0).symm
              _ = ((2 : ℤ) * Nat.gcdA 2 ℓ + (ℓ : ℤ) * Nat.gcdB 2 ℓ) • P0 := by rw [hbez]
              _ = (Nat.gcdA 2 ℓ) • ((2 : ℤ) • P0) + (Nat.gcdB 2 ℓ) • ((ℓ : ℤ) • P0) := by
                  rw [add_zsmul, mul_comm (2 : ℤ), mul_zsmul, mul_comm (ℓ : ℤ), mul_zsmul]
              _ = 0 := by
                  rw [show (2 : ℤ) • P0 = 2 • P0 from natCast_zsmul P0 2,
                    show (ℓ : ℤ) • P0 = ℓ • P0 from natCast_zsmul P0 ℓ,
                    h2P, hkill0, zsmul_zero, zsmul_zero, add_zero]
          cases hP0
        have hred0 : redAt hp8 heq0 hy0 Qℓ = 0 := by
          rw [map_nsmul, redAt_P_id hp8 heq0 hy0]
          exact hkill0
        rw [hQℓ_eq] at hred0
        change redAtFun hp8 heq0 hy0 (WeierstrassCurve.Affine.Point.some Xℓ Yℓ hℓ_ns) = 0 at hred0
        have hnreg : ¬ IsReg hp8 x0 rℓ := by
          intro hreg
          rw [redAtFun_some_of_reg hp8 heq0 hy0 hℓ_ns hreg] at hred0
          cases hred0
        have hrℓ_ne : rℓ ≠ 0 := fun h0 => hnreg (Or.inl h0)
        have hrℓ_lt : (vAt p hp8 x0).val rℓ < 0 := by
          by_contra hge; push Not at hge; exact hnreg (Or.inr hge)
        have hrℓ_le2 : (vAt p hp8 x0).val rℓ ≤ -2 :=
          vAt_x_le_neg_two_of_neg hp8 heq0 hy0 hℓ_ns hrℓ_ne hrℓ_lt
        change (ordAt x0 u : ℤ) - (ordAt x0 v : ℤ) ≤ -2 at hrℓ_le2
        exact pow_dvd_of_le_ordAt x0 hv_ne (by omega : 2 ≤ ordAt x0 v)
      have hprod_dvd : (∏ x0 ∈ S, (Polynomial.X - Polynomial.C x0) ^ 2) ∣ v := by
        have hrec : ∀ T : Finset (ZMod p),
            (∀ x0 ∈ T, (Polynomial.X - Polynomial.C x0) ^ 2 ∣ v) →
            (∏ x0 ∈ T, (Polynomial.X - Polynomial.C x0) ^ 2) ∣ v := by
          intro T
          induction T using Finset.induction_on with
          | empty => intro _; simp
          | insert r s hr ih =>
            intro hd
            rw [Finset.prod_insert hr]
            have hcop : IsCoprime ((Polynomial.X - Polynomial.C r) ^ 2)
                (∏ x ∈ s, (Polynomial.X - Polynomial.C x) ^ 2) :=
              IsCoprime.prod_right fun x hx =>
                (isCoprime_X_sub_C (r1 := r) (r2 := x) (fun h => hr (h ▸ hx))).pow
            exact hcop.mul_dvd (hd r (Finset.mem_insert_self r s))
              (ih fun x hx => hd x (Finset.mem_insert_of_mem hx))
        exact hrec S hS_dvd
      have hprod_deg : (∏ x0 ∈ S, (Polynomial.X - Polynomial.C x0) ^ 2).natDegree = 2 * S.card := by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun x0 _ => (Polynomial.monic_X_sub_C x0).pow 2]
        simp [Polynomial.natDegree_pow, mul_comm]
      have h2S_le : 2 * S.card ≤ ℓ ^ 2 - 1 := by
        have hle := Polynomial.natDegree_le_of_dvd hprod_dvd hv_ne
        omega
      -- Canonical y-coordinate for each x0 ∈ S, yielding an injection E[ℓ] ↪ Option (S × Bool)
      have hS_ex : ∀ x0 : S, ∃ y0 : ZMod p, y0 ^ 2 = x0.1 ^ 3 - x0.1 := fun ⟨x0, hx0⟩ => by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx0
        rcases hx0 with ⟨y0, hns, _⟩
        exact ⟨y0, e_eq_of_ns hns⟩
      let yCan : S → ZMod p := fun x0 => Classical.choose (hS_ex x0)
      have hyCan_sq : ∀ x0 : S, (yCan x0) ^ 2 = x0.1 ^ 3 - x0.1 :=
        fun x0 => Classical.choose_spec (hS_ex x0)
      let f : {P : (OMA.S_mo_275852.E p).toAffine.Point // ℓ • P = 0} → Option (S × Bool) :=
        fun ⟨P, hkill⟩ =>
          match P with
          | .zero => none
          | .some x0 y0 hns =>
            have hx0 : x0 ∈ S := by
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨y0, hns, hkill⟩
            some (⟨x0, hx0⟩, decide (y0 = yCan ⟨x0, hx0⟩))
      have hinj : Function.Injective f := by
        rintro ⟨P1, h1⟩ ⟨P2, h2⟩ heq
        apply Subtype.ext
        cases P1 with
        | zero =>
          cases P2 with
          | zero => rfl
          | some x2 y2 hns2 => simp only [f] at heq; cases heq
        | some x1 y1 hns1 =>
          cases P2 with
          | zero => simp only [f] at heq; cases heq
          | some x2 y2 hns2 =>
            simp only [f, Option.some.injEq, Prod.mk.injEq] at heq
            rcases heq with ⟨hx_sub, hb⟩
            have hx_eq : x1 = x2 := congr_arg (fun z : S => z.1) hx_sub
            subst hx_eq
            have hx_mem : x1 ∈ S := by
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨y1, hns1, h1⟩
            have hy1_sq : y1 ^ 2 = (yCan ⟨x1, hx_mem⟩) ^ 2 :=
              (e_eq_of_ns hns1).trans (hyCan_sq ⟨x1, hx_mem⟩).symm
            have hy2_sq : y2 ^ 2 = (yCan ⟨x1, hx_mem⟩) ^ 2 :=
              (e_eq_of_ns hns2).trans (hyCan_sq ⟨x1, hx_mem⟩).symm
            have hy_eq : y1 = y2 := by
              by_cases h1c : y1 = yCan ⟨x1, hx_mem⟩
              · have hb1 : decide (y1 = yCan ⟨x1, hx_mem⟩) = true := decide_eq_true h1c
                rw [hb1] at hb
                have h2c : y2 = yCan ⟨x1, hx_mem⟩ := of_decide_eq_true hb.symm
                exact h1c.trans h2c.symm
              · have hb1 : decide (y1 = yCan ⟨x1, hx_mem⟩) = false := decide_eq_false h1c
                rw [hb1] at hb
                have h2c : y2 ≠ yCan ⟨x1, hx_mem⟩ := of_decide_eq_false hb.symm
                have h1m : y1 = -yCan ⟨x1, hx_mem⟩ :=
                  (sq_eq_sq_iff_eq_or_eq_neg.mp hy1_sq).resolve_left h1c
                have h2m : y2 = -yCan ⟨x1, hx_mem⟩ :=
                  (sq_eq_sq_iff_eq_or_eq_neg.mp hy2_sq).resolve_left h2c
                exact h1m.trans h2m.symm
            subst hy_eq; rfl
      rw [Nat.card_eq_fintype_card]
      have hle := Fintype.card_le_of_injective f hinj
      simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_coe, Fintype.card_bool] at hle
      have hℓ2_pos : 1 ≤ ℓ ^ 2 := by nlinarith
      omega

end Specialization

end OMA_mo_275852_proof

theorem OMA.solution : type_of% @OMA.S_mo_275852.main := by
  intro p a hp hp8 hpa
  have ⟨_, ha4, _⟩ := OMA_mo_275852_proof.p_ge_17 hp.out hp8 hpa
  let : Fintype (OMA.S_mo_275852.E p).toAffine.Point :=
    Fintype.ofEquiv _ (OMA_mo_275852_proof.ePointEquiv p hp8)
  exact OMA_mo_275852_proof.finite_abelian_iso_zmod_prod a (by omega : 0 < a)
    (OMA.S_mo_275852.E p).toAffine.Point
    (OMA_mo_275852_proof.card_E_eq hp8 hpa)
    (OMA_mo_275852_proof.kill_by_a hp8 hpa)
    (OMA_mo_275852_proof.torsion_card_le hp8)
