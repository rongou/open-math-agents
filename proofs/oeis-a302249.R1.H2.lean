import OMAReductions.R_oeis_a302249_R1
import Mathlib

-- Step oeis-a302249.R1.H2: hypothesis H2 of reduction oeis-a302249.R1
-- Credit: @noaholland
--
-- This step follows at once from oeis-a302249,
-- already proved by @Qwer2077 (proofs/oeis-a302249.lean).
-- Everything before the final theorem is that proof, copied unchanged except that its last theorem is
-- renamed OMAParent.parentSolution (credit @Qwer2077 and the sources it names). Only the final
-- theorem is new.

-- Problem: OEIS A302249: largest odd term conjecture

open OMA.S_oeis_a302249 Finset

namespace OMA_A302249

/-! ## Part 1: Canonical first-quadrant associates and multiplicative formula for `gdiv` -/

private def unitI : GaussianIntˣ where
  val := ⟨0, 1⟩
  inv := ⟨0, -1⟩
  val_inv := by ext <;> simp
  inv_val := by ext <;> simp

private def unitNegI : GaussianIntˣ where
  val := ⟨0, -1⟩
  inv := ⟨0, 1⟩
  val_inv := by ext <;> simp
  inv_val := by ext <;> simp

private def unitNeg1 : GaussianIntˣ where
  val := ⟨-1, 0⟩
  inv := ⟨-1, 0⟩
  val_inv := by ext <;> simp
  inv_val := by ext <;> simp

private lemma gaussian_norm_eq (z : GaussianInt) : z.norm = z.re * z.re + z.im * z.im := by
  simp [Zsqrtd.norm_def]

private lemma gaussian_norm_pos {z : GaussianInt} (hz : z ≠ 0) : 0 < z.norm := by
  rw [gaussian_norm_eq]
  have hne : z.re ≠ 0 ∨ z.im ≠ 0 := by
    by_contra h; push Not at h; exact hz (Zsqrtd.ext h.1 h.2)
  rcases hne with h | h
  · have := mul_self_pos.2 h; nlinarith [mul_self_nonneg z.im]
  · have := mul_self_pos.2 h; nlinarith [mul_self_nonneg z.re]

private lemma gaussian_unit_cases (u : GaussianIntˣ) :
    (u : GaussianInt) = ⟨1, 0⟩ ∨ (u : GaussianInt) = ⟨-1, 0⟩ ∨
    (u : GaussianInt) = ⟨0, 1⟩ ∨ (u : GaussianInt) = ⟨0, -1⟩ := by
  have hn : (u : GaussianInt).norm = 1 :=
    (Zsqrtd.norm_eq_one_iff' (d := -1) (by norm_num) (u : GaussianInt)).2 u.isUnit
  rw [gaussian_norm_eq] at hn
  have hre1 : -1 ≤ (u : GaussianInt).re := by nlinarith
  have hre2 : (u : GaussianInt).re ≤ 1 := by nlinarith
  have him1 : -1 ≤ (u : GaussianInt).im := by nlinarith
  have him2 : (u : GaussianInt).im ≤ 1 := by nlinarith
  interval_cases h1 : (u : GaussianInt).re <;> interval_cases h2 : (u : GaussianInt).im
  · omega
  · right; left; ext <;> assumption
  · omega
  · right; right; right; ext <;> assumption
  · omega
  · right; right; left; ext <;> assumption
  · omega
  · left; ext <;> assumption
  · omega

private def IsFirstQuad (z : GaussianInt) : Prop := 0 < z.re ∧ 0 ≤ z.im

private def firstQuad (z : GaussianInt) : GaussianInt :=
  if 0 < z.re ∧ 0 ≤ z.im then z
  else if 0 < z.im ∧ z.re ≤ 0 then ⟨z.im, -z.re⟩
  else if z.re < 0 ∧ z.im ≤ 0 then ⟨-z.re, -z.im⟩
  else ⟨-z.im, z.re⟩

private lemma firstQuad_eq_self {z : GaussianInt} (hz : IsFirstQuad z) : firstQuad z = z := by
  simp [firstQuad, hz.1, hz.2]

private lemma firstQuad_isFirstQuad {z : GaussianInt} (hz : z ≠ 0) : IsFirstQuad (firstQuad z) := by
  have hne : z.re ≠ 0 ∨ z.im ≠ 0 := by
    by_contra h
    push Not at h
    exact hz (Zsqrtd.ext h.1 h.2)
  unfold firstQuad
  split_ifs <;> simp only [IsFirstQuad] <;> omega

private lemma firstQuad_associated (z : GaussianInt) : Associated z (firstQuad z) := by
  unfold firstQuad
  split_ifs
  · exact Associated.refl z
  · refine ⟨unitNegI, ?_⟩
    ext <;> simp [unitNegI]
  · refine ⟨unitNeg1, ?_⟩
    ext <;> simp [unitNeg1]
  · refine ⟨unitI, ?_⟩
    ext <;> simp [unitI]

private lemma firstQuad_norm (z : GaussianInt) : (firstQuad z).norm = z.norm := by
  unfold firstQuad
  split_ifs <;> simp [gaussian_norm_eq] <;> ring

private lemma eq_of_associated_of_isFirstQuad {z w : GaussianInt}
    (hz : IsFirstQuad z) (hw : IsFirstQuad w) (h : Associated z w) : z = w := by
  obtain ⟨u, rfl⟩ := h
  rcases gaussian_unit_cases u with hu | hu | hu | hu <;>
    rw [hu] at hw ⊢ <;> simp [IsFirstQuad] at hz hw ⊢ <;> ext <;> simp <;> omega

private lemma firstQuad_eq_of_associated {z w : GaussianInt} (h : Associated z w) :
    firstQuad z = firstQuad w := by
  by_cases hz : z = 0
  · subst hz
    have hw : w = 0 := (associated_zero_iff_eq_zero w).1 h.symm
    subst hw; rfl
  · have hw : w ≠ 0 := fun hw0 => hz ((associated_zero_iff_eq_zero z).1 (hw0 ▸ h))
    exact eq_of_associated_of_isFirstQuad (firstQuad_isFirstQuad hz) (firstQuad_isFirstQuad hw)
      (((firstQuad_associated z).symm.trans h).trans (firstQuad_associated w))

private lemma firstQuad_dvd_iff {z w : GaussianInt} : firstQuad z ∣ w ↔ z ∣ w :=
  (firstQuad_associated z).symm.dvd_iff_dvd_left

private lemma dvd_firstQuad_iff {z w : GaussianInt} : z ∣ firstQuad w ↔ z ∣ w :=
  (firstQuad_associated w).symm.dvd_iff_dvd_right

private lemma natCast_re (n : ℕ) : ((n : GaussianInt).re) = (n : ℤ) := by simp
private lemma natCast_im (n : ℕ) : ((n : GaussianInt).im) = 0 := by simp

private lemma natCast_ne_zero {n : ℕ} (hn : 0 < n) : (n : GaussianInt) ≠ 0 := by
  intro h
  have := congr_arg Zsqrtd.re h
  rw [natCast_re] at this
  simp at this
  omega

private lemma natCast_norm (n : ℕ) : (n : GaussianInt).norm = (n : ℤ) * n := by
  simp [gaussian_norm_eq]

private lemma gaussian_dvd_nat_iff (n x y : ℕ) (hx : 1 ≤ x) :
    (⟨(x : ℤ), (y : ℤ)⟩ : GaussianInt) ∣ (n : GaussianInt) ↔
      (x ^ 2 + y ^ 2) ∣ n * x ∧ (x ^ 2 + y ^ 2) ∣ n * y := by
  have hpos : 0 < (x : ℤ) ^ 2 + (y : ℤ) ^ 2 := by positivity
  constructor
  · rintro ⟨⟨a, b⟩, hab⟩
    have hre : (n : ℤ) = (x : ℤ) * a - (y : ℤ) * b := by
      have := congr_arg Zsqrtd.re hab; simp at this; linarith
    have him : (0 : ℤ) = (x : ℤ) * b + (y : ℤ) * a := by
      have := congr_arg Zsqrtd.im hab; simp at this; linarith
    have h1 : ((x : ℤ) ^ 2 + (y : ℤ) ^ 2) * a = (n : ℤ) * x := by
      linear_combination -x * hre - y * him
    have h2 : ((x : ℤ) ^ 2 + (y : ℤ) ^ 2) * (-b) = (n : ℤ) * y := by
      linear_combination -y * hre + x * him
    have ha0 : 0 ≤ a := by nlinarith
    have hb0 : 0 ≤ -b := by nlinarith
    refine ⟨⟨a.toNat, ?_⟩, ⟨(-b).toNat, ?_⟩⟩
    · zify; rw [Int.toNat_of_nonneg ha0]; linarith
    · zify; rw [Int.toNat_of_nonneg hb0]; linarith
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨⟨(a : ℤ), -(b : ℤ)⟩, ?_⟩
    have ha' : (n : ℤ) * x = ((x : ℤ) ^ 2 + (y : ℤ) ^ 2) * a := by exact_mod_cast ha
    have hb' : (n : ℤ) * y = ((x : ℤ) ^ 2 + (y : ℤ) ^ 2) * b := by exact_mod_cast hb
    ext
    · have hre_eq : ((⟨(x : ℤ), (y : ℤ)⟩ : GaussianInt) * ⟨(a : ℤ), -(b : ℤ)⟩).re = (x : ℤ) * a + (y : ℤ) * b := by
        simp
      rw [natCast_re, hre_eq]
      have hmul : ((x : ℤ) ^ 2 + (y : ℤ) ^ 2) * (n : ℤ) =
          ((x : ℤ) ^ 2 + (y : ℤ) ^ 2) * ((x : ℤ) * a + (y : ℤ) * b) := by
        linear_combination x * ha' + y * hb'
      exact mul_left_cancel₀ (ne_of_gt hpos) hmul
    · have him_eq : ((⟨(x : ℤ), (y : ℤ)⟩ : GaussianInt) * ⟨(a : ℤ), -(b : ℤ)⟩).im = (y : ℤ) * a - (x : ℤ) * b := by
        simp; ring
      rw [natCast_im, him_eq]
      have hmul : ((x : ℤ) ^ 2 + (y : ℤ) ^ 2) * (0 : ℤ) =
          ((x : ℤ) ^ 2 + (y : ℤ) ^ 2) * ((y : ℤ) * a - (x : ℤ) * b) := by
        linear_combination y * ha' - x * hb'
      exact mul_left_cancel₀ (ne_of_gt hpos) hmul

/-- First-quadrant Gaussian divisors of a nonzero Gaussian integer `α` as a Finset. -/
private noncomputable def fqDivs (α : GaussianInt) : Finset GaussianInt := by
  classical
  let M := α.norm.natAbs
  exact ((Finset.Icc 1 M ×ˢ Finset.range (M + 1)).filter
    (fun p : ℕ × ℕ => (⟨(p.1 : ℤ), (p.2 : ℤ)⟩ : GaussianInt) ∣ α)).image
    (fun p => (⟨(p.1 : ℤ), (p.2 : ℤ)⟩ : GaussianInt))

private lemma mem_fqDivs_iff {α z : GaussianInt} (hα : α ≠ 0) :
    z ∈ fqDivs α ↔ IsFirstQuad z ∧ z ∣ α := by
  classical
  have hnorm_pos : 0 < α.norm := gaussian_norm_pos hα
  constructor
  · intro hz
    simp only [fqDivs, mem_image, mem_filter, mem_product, mem_Icc, mem_range] at hz
    obtain ⟨⟨x, y⟩, ⟨⟨⟨hx1, _⟩, _⟩, hdvd⟩, rfl⟩ := hz
    exact ⟨⟨by dsimp; omega, by dsimp; omega⟩, hdvd⟩
  · rintro ⟨⟨hre, him⟩, hdvd⟩
    simp only [fqDivs, mem_image, mem_filter, mem_product, mem_Icc, mem_range]
    refine ⟨(z.re.toNat, z.im.toNat), ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · omega
    · obtain ⟨w, hw⟩ := hdvd
      have hnm : α.norm = z.norm * w.norm := by rw [hw, Zsqrtd.norm_mul]
      have hw0 : w ≠ 0 := fun h => hα (by rw [hw, h, mul_zero])
      have hwn : 1 ≤ w.norm := gaussian_norm_pos hw0
      have hz0 : 0 ≤ z.norm := by rw [gaussian_norm_eq]; nlinarith
      have hzn : z.norm ≤ α.norm := by nlinarith
      rw [gaussian_norm_eq] at hzn
      have : z.re ≤ α.norm := by nlinarith
      omega
    · obtain ⟨w, hw⟩ := hdvd
      have hnm : α.norm = z.norm * w.norm := by rw [hw, Zsqrtd.norm_mul]
      have hw0 : w ≠ 0 := fun h => hα (by rw [hw, h, mul_zero])
      have hwn : 1 ≤ w.norm := gaussian_norm_pos hw0
      have hz0 : 0 ≤ z.norm := by rw [gaussian_norm_eq]; nlinarith
      have hzn : z.norm ≤ α.norm := by nlinarith
      rw [gaussian_norm_eq] at hzn
      have : z.im ≤ α.norm := by nlinarith
      omega
    · convert hdvd using 1
      ext <;> simp <;> omega
    · ext <;> simp <;> omega

private lemma gdiv_eq_card_fqDivs {n : ℕ} (hn : 0 < n) :
    gdiv n = (fqDivs (n : GaussianInt)).card := by
  have hn0 : (n : GaussianInt) ≠ 0 := natCast_ne_zero hn
  unfold gdiv
  symm
  refine Finset.card_bij (fun z _ => (z.re.toNat, z.im.toNat)) ?_ ?_ ?_
  · intro z hz
    rw [mem_fqDivs_iff hn0] at hz
    obtain ⟨⟨hre, him⟩, hdvd⟩ := hz
    have hz_eq : (⟨(z.re.toNat : ℤ), (z.im.toNat : ℤ)⟩ : GaussianInt) = z := by
      ext <;> simp <;> omega
    rw [← hz_eq] at hdvd
    have hxy := (gaussian_dvd_nat_iff n z.re.toNat z.im.toNat (by omega)).1 hdvd
    have hnorm : z.norm ∣ (n : ℤ) * n := by
      obtain ⟨w, hw⟩ := hdvd
      refine ⟨w.norm, ?_⟩
      have := congr_arg Zsqrtd.norm hw
      rw [Zsqrtd.norm_mul, natCast_norm] at this
      rw [← hz_eq]; exact this
    have hle : z.re.toNat ^ 2 + z.im.toNat ^ 2 ≤ n ^ 2 := by
      have h1 : (z.re.toNat ^ 2 + z.im.toNat ^ 2 : ℤ) ∣ (n : ℤ) ^ 2 := by
        have hzn : z.norm = (z.re.toNat : ℤ) ^ 2 + (z.im.toNat : ℤ) ^ 2 := by
          rw [gaussian_norm_eq]
          zify [Int.toNat_of_nonneg (by omega : 0 ≤ z.re), Int.toNat_of_nonneg him]; ring
        rw [← hzn]; simpa [sq] using hnorm
      have h2 : z.re.toNat ^ 2 + z.im.toNat ^ 2 ∣ n ^ 2 := by exact_mod_cast h1
      exact Nat.le_of_dvd (by positivity) h2
    have hxle : z.re.toNat ≤ n := by nlinarith
    have hyle : z.im.toNat ≤ n := by nlinarith
    simp only [mem_filter, mem_product, mem_Icc, mem_range]
    exact ⟨⟨⟨by omega, hxle⟩, by omega⟩, hxy⟩
  · intro z₁ hz₁ z₂ hz₂ heq
    rw [mem_fqDivs_iff hn0] at hz₁ hz₂
    obtain ⟨⟨hre1, him1⟩, _⟩ := hz₁
    obtain ⟨⟨hre2, him2⟩, _⟩ := hz₂
    simp only [Prod.mk.injEq] at heq
    ext <;> omega
  · intro ⟨x, y⟩ hp
    simp only [mem_filter, mem_product, mem_Icc, mem_range] at hp
    refine ⟨⟨(x : ℤ), (y : ℤ)⟩, ?_, ?_⟩
    · rw [mem_fqDivs_iff hn0]
      exact ⟨⟨by dsimp; omega, by dsimp; omega⟩, (gaussian_dvd_nat_iff n x y hp.1.1.1).2 hp.2⟩
    · simp

private lemma card_fqDivs_associated {α β : GaussianInt} (hα : α ≠ 0) (h : Associated α β) :
    (fqDivs α).card = (fqDivs β).card := by
  have hβ : β ≠ 0 := fun h0 => hα ((associated_zero_iff_eq_zero α).1 (h0 ▸ h))
  congr 1
  ext z
  rw [mem_fqDivs_iff hα, mem_fqDivs_iff hβ, h.dvd_iff_dvd_right]

private lemma isCoprime_of_dvd_both {α β d₁ d₂ : GaussianInt} (hcop : IsCoprime α β)
    (h1 : d₁ ∣ α) (h2 : d₂ ∣ β) : IsCoprime d₁ d₂ := by
  obtain ⟨r, s, hrs⟩ := hcop
  obtain ⟨q₁, rfl⟩ := h1
  obtain ⟨q₂, rfl⟩ := h2
  exact ⟨r * q₁, s * q₂, by linear_combination hrs⟩

private lemma card_fqDivs_mul_of_isCoprime {α β : GaussianInt} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hcop : IsCoprime α β) :
    (fqDivs (α * β)).card = (fqDivs α).card * (fqDivs β).card := by
  have hαβ : α * β ≠ 0 := mul_ne_zero hα hβ
  rw [← Finset.card_product]
  symm
  refine Finset.card_bij (fun p _ => firstQuad (p.1 * p.2)) ?_ ?_ ?_
  · rintro ⟨d₁, d₂⟩ hp
    simp only [mem_product, mem_fqDivs_iff hα, mem_fqDivs_iff hβ] at hp
    rw [mem_fqDivs_iff hαβ]
    have hd1 : d₁ ≠ 0 := fun h => by have := hp.1.1.1; simp [h] at this
    have hd2 : d₂ ≠ 0 := fun h => by have := hp.2.1.1; simp [h] at this
    exact ⟨firstQuad_isFirstQuad (mul_ne_zero hd1 hd2),
      firstQuad_dvd_iff.2 (mul_dvd_mul hp.1.2 hp.2.2)⟩
  · rintro ⟨d₁, d₂⟩ hp ⟨e₁, e₂⟩ hq heq
    simp only [mem_product, mem_fqDivs_iff hα, mem_fqDivs_iff hβ] at hp hq
    have hass : Associated (d₁ * d₂) (e₁ * e₂) :=
      (firstQuad_associated _).trans (heq ▸ (firstQuad_associated _).symm)
    have hcop12 : IsCoprime d₁ e₂ := isCoprime_of_dvd_both hcop hp.1.2 hq.2.2
    have hcop21 : IsCoprime e₁ d₂ := isCoprime_of_dvd_both hcop hq.1.2 hp.2.2
    have hd1e1 : d₁ ∣ e₁ := hcop12.dvd_of_dvd_mul_right (dvd_trans (dvd_mul_right d₁ d₂) hass.dvd)
    have he1d1 : e₁ ∣ d₁ := hcop21.dvd_of_dvd_mul_right (dvd_trans (dvd_mul_right e₁ e₂) hass.symm.dvd)
    have hd2e2 : d₂ ∣ e₂ := hcop21.symm.dvd_of_dvd_mul_left (dvd_trans (dvd_mul_left d₂ d₁) hass.dvd)
    have he2d2 : e₂ ∣ d₂ := hcop12.symm.dvd_of_dvd_mul_left (dvd_trans (dvd_mul_left e₂ e₁) hass.symm.dvd)
    have h1 : d₁ = e₁ := eq_of_associated_of_isFirstQuad hp.1.1 hq.1.1 (associated_of_dvd_dvd hd1e1 he1d1)
    have h2 : d₂ = e₂ := eq_of_associated_of_isFirstQuad hp.2.1 hq.2.1 (associated_of_dvd_dvd hd2e2 he2d2)
    exact Prod.ext h1 h2
  · intro d hd
    rw [mem_fqDivs_iff hαβ] at hd
    let d₁ := firstQuad (EuclideanDomain.gcd d α)
    let d₂ := firstQuad (EuclideanDomain.gcd d β)
    have hg1 : EuclideanDomain.gcd d α ≠ 0 := fun h =>
      hα (by have := EuclideanDomain.gcd_dvd_right d α; rw [h, zero_dvd_iff] at this; exact this)
    have hg2 : EuclideanDomain.gcd d β ≠ 0 := fun h =>
      hβ (by have := EuclideanDomain.gcd_dvd_right d β; rw [h, zero_dvd_iff] at this; exact this)
    have hd1_mem : d₁ ∈ fqDivs α := by
      rw [mem_fqDivs_iff hα]
      exact ⟨firstQuad_isFirstQuad hg1, firstQuad_dvd_iff.2 (EuclideanDomain.gcd_dvd_right d α)⟩
    have hd2_mem : d₂ ∈ fqDivs β := by
      rw [mem_fqDivs_iff hβ]
      exact ⟨firstQuad_isFirstQuad hg2, firstQuad_dvd_iff.2 (EuclideanDomain.gcd_dvd_right d β)⟩
    refine ⟨(d₁, d₂), mem_product.2 ⟨hd1_mem, hd2_mem⟩, ?_⟩
    have hcop_g : IsCoprime (EuclideanDomain.gcd d α) (EuclideanDomain.gcd d β) :=
      isCoprime_of_dvd_both hcop (EuclideanDomain.gcd_dvd_right d α) (EuclideanDomain.gcd_dvd_right d β)
    have hmul_dvd : EuclideanDomain.gcd d α * EuclideanDomain.gcd d β ∣ d :=
      hcop_g.mul_dvd (EuclideanDomain.gcd_dvd_left d α) (EuclideanDomain.gcd_dvd_left d β)
    have hd_dvd : d ∣ EuclideanDomain.gcd d α * EuclideanDomain.gcd d β := by
      have hg1_eq : EuclideanDomain.gcd d α = EuclideanDomain.gcdA d α * d + EuclideanDomain.gcdB d α * α := by
        rw [EuclideanDomain.gcd_eq_gcd_ab, mul_comm d, mul_comm α]
      have hg2_eq : EuclideanDomain.gcd d β = EuclideanDomain.gcdA d β * d + EuclideanDomain.gcdB d β * β := by
        rw [EuclideanDomain.gcd_eq_gcd_ab, mul_comm d, mul_comm β]
      obtain ⟨q, hq⟩ := hd.2
      rw [hg1_eq, hg2_eq]
      refine ⟨EuclideanDomain.gcdA d α * EuclideanDomain.gcdA d β * d +
              EuclideanDomain.gcdA d α * EuclideanDomain.gcdB d β * β +
              EuclideanDomain.gcdB d α * EuclideanDomain.gcdA d β * α +
              EuclideanDomain.gcdB d α * EuclideanDomain.gcdB d β * q, ?_⟩
      linear_combination (EuclideanDomain.gcdB d α * EuclideanDomain.gcdB d β) * hq
    have hass : Associated (d₁ * d₂) d :=
      (Associated.mul_mul (firstQuad_associated _).symm (firstQuad_associated _).symm).trans
        (associated_of_dvd_dvd hmul_dvd hd_dvd)
    exact (firstQuad_eq_of_associated hass).trans (firstQuad_eq_self hd.1)

private lemma card_fqDivs_prime_pow {π : GaussianInt} (hπ : Prime π) (e : ℕ) :
    (fqDivs (π ^ e)).card = e + 1 := by
  have hπ0 : π ^ e ≠ 0 := pow_ne_zero e hπ.ne_zero
  rw [← Finset.card_range (e + 1)]
  symm
  refine Finset.card_bij (fun i _ => firstQuad (π ^ i)) ?_ ?_ ?_
  · intro i hi
    rw [mem_range] at hi
    rw [mem_fqDivs_iff hπ0]
    exact ⟨firstQuad_isFirstQuad (pow_ne_zero i hπ.ne_zero),
      firstQuad_dvd_iff.2 (pow_dvd_pow π (by omega))⟩
  · intro i _ j _ heq
    have hass : Associated (π ^ i) (π ^ j) :=
      (firstQuad_associated _).trans (heq ▸ (firstQuad_associated _).symm)
    have h1 : i ≤ j := by
      by_contra hlt
      push Not at hlt
      have hd : π ^ (j + 1) ∣ π ^ j := dvd_trans (pow_dvd_pow π hlt) hass.dvd
      rw [pow_succ] at hd
      have hu : π ∣ 1 := (mul_dvd_mul_iff_left (pow_ne_zero j hπ.ne_zero)).1 (by simpa using hd)
      exact hπ.not_isUnit (isUnit_of_dvd_one hu)
    have h2 : j ≤ i := by
      by_contra hlt
      push Not at hlt
      have hd : π ^ (i + 1) ∣ π ^ i := dvd_trans (pow_dvd_pow π hlt) hass.symm.dvd
      rw [pow_succ] at hd
      have hu : π ∣ 1 := (mul_dvd_mul_iff_left (pow_ne_zero i hπ.ne_zero)).1 (by simpa using hd)
      exact hπ.not_isUnit (isUnit_of_dvd_one hu)
    omega
  · intro d hd
    rw [mem_fqDivs_iff hπ0] at hd
    obtain ⟨i, hi, hass⟩ := (dvd_prime_pow hπ e).1 hd.2
    exact ⟨i, mem_range.2 (by omega),
      (firstQuad_eq_of_associated hass.symm).trans (firstQuad_eq_self hd.1)⟩

private lemma gaussian_prime_of_prime_norm {π : GaussianInt} {p : ℕ} (hp : p.Prime)
    (hn : π.norm = (p : ℤ)) : Prime π := by
  rw [← irreducible_iff_prime]
  refine ⟨?_, ?_⟩
  · intro hu
    have h1 : π.norm = 1 := (Zsqrtd.norm_eq_one_iff' (d := -1) (by norm_num) π).2 hu
    have := hp.two_le; omega
  · intro a b hab
    have hnm : (p : ℤ) = a.norm * b.norm := by rw [← hn, hab, Zsqrtd.norm_mul]
    have ha0 : 0 ≤ a.norm := by rw [gaussian_norm_eq]; nlinarith
    have hb0 : 0 ≤ b.norm := by rw [gaussian_norm_eq]; nlinarith
    have hnat : a.norm.toNat * b.norm.toNat = p := by
      zify; rw [Int.toNat_of_nonneg ha0, Int.toNat_of_nonneg hb0]; linarith
    rcases (Nat.dvd_prime hp).1 ⟨b.norm.toNat, hnat.symm⟩ with h1 | hp'
    · left
      rw [← Zsqrtd.norm_eq_one_iff' (d := -1) (by norm_num)]
      omega
    · right
      have hb1 : b.norm.toNat = 1 := by
        rw [hp'] at hnat
        exact mul_left_cancel₀ hp.ne_zero (by simpa using hnat)
      rw [← Zsqrtd.norm_eq_one_iff' (d := -1) (by norm_num)]
      omega

private lemma gaussian_prime_one_add_I : Prime (⟨1, 1⟩ : GaussianInt) :=
  gaussian_prime_of_prime_norm Nat.prime_two (by simp [gaussian_norm_eq])

private lemma gaussian_prime_of_mod_four_eq_three {q : ℕ} (hq : q.Prime) (hq3 : q % 4 = 3) :
    Prime (q : GaussianInt) := by
  rw [← irreducible_iff_prime]
  refine ⟨?_, ?_⟩
  · intro hu
    have h1 : (q : GaussianInt).norm = 1 := (Zsqrtd.norm_eq_one_iff' (d := -1) (by norm_num) _).2 hu
    rw [natCast_norm] at h1
    have := hq.two_le; nlinarith
  · intro a b hab
    have hnm : (q : ℤ) * q = a.norm * b.norm := by
      rw [← natCast_norm, hab, Zsqrtd.norm_mul]
    have ha0 : 0 ≤ a.norm := by rw [gaussian_norm_eq]; nlinarith
    have hb0 : 0 ≤ b.norm := by rw [gaussian_norm_eq]; nlinarith
    have hnat : a.norm.toNat * b.norm.toNat = q ^ 2 := by
      zify; rw [Int.toNat_of_nonneg ha0, Int.toNat_of_nonneg hb0]; linarith
    have hdvd : a.norm.toNat ∣ q ^ 2 := ⟨b.norm.toNat, hnat.symm⟩
    rw [Nat.dvd_prime_pow hq] at hdvd
    obtain ⟨k, hk, hka⟩ := hdvd
    interval_cases k
    · left
      rw [← Zsqrtd.norm_eq_one_iff' (d := -1) (by norm_num)]
      simp at hka; omega
    · exfalso
      simp only [pow_one] at hka
      have hsq : a.re * a.re + a.im * a.im = (q : ℤ) := by
        rw [← gaussian_norm_eq]; omega
      have h4 : (a.re * a.re + a.im * a.im) % 4 ≠ 3 := by
        rw [Int.add_emod, Int.mul_emod a.re, Int.mul_emod a.im]
        have h1 : a.re % 4 = 0 ∨ a.re % 4 = 1 ∨ a.re % 4 = 2 ∨ a.re % 4 = 3 := by omega
        have h2 : a.im % 4 = 0 ∨ a.im % 4 = 1 ∨ a.im % 4 = 2 ∨ a.im % 4 = 3 := by omega
        rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 <;>
          rw [h1, h2] <;> norm_num
      omega
    · right
      have hb1 : b.norm.toNat = 1 := by
        rw [hka] at hnat
        exact mul_left_cancel₀ (pow_ne_zero 2 hq.ne_zero) (by simpa using hnat)
      rw [← Zsqrtd.norm_eq_one_iff' (d := -1) (by norm_num)]
      omega

private def gconj (z : GaussianInt) : GaussianInt := ⟨z.re, -z.im⟩

private lemma gconj_mul (a b : GaussianInt) : gconj (a * b) = gconj a * gconj b := by
  ext
  · simp [gconj]
  · simp [gconj]; ring

private lemma gconj_gconj (a : GaussianInt) : gconj (gconj a) = a := by
  ext <;> simp [gconj]

private lemma gconj_natCast (n : ℕ) : gconj (n : GaussianInt) = (n : GaussianInt) := by
  ext <;> simp [gconj]

private lemma mul_gconj_eq_norm (z : GaussianInt) : z * gconj z = (z.norm : GaussianInt) := by
  ext
  · simp [gconj, gaussian_norm_eq]
  · simp [gconj]; ring

private lemma dvd_gconj_iff {a b : GaussianInt} : a ∣ gconj b ↔ gconj a ∣ b := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨gconj c, ?_⟩
    have := congr_arg gconj hc
    rw [gconj_gconj, gconj_mul] at this
    exact this
  · rintro ⟨c, hc⟩
    refine ⟨gconj c, ?_⟩
    have := congr_arg gconj hc
    rw [gconj_mul, gconj_gconj] at this
    exact this

private lemma gaussian_split_of_mod_four_eq_one {p : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1) :
    ∃ π₁ π₂ : GaussianInt, Prime π₁ ∧ Prime π₂ ∧ IsCoprime π₁ π₂ ∧
      π₁.norm = (p : ℤ) ∧ π₂.norm = (p : ℤ) ∧ π₁ * π₂ = (p : GaussianInt) ∧ gconj π₁ = π₂ := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  have hab_mul : a * a + b * b = p := by simpa [sq] using hab
  have ha0 : a ≠ 0 := by
    intro h; subst h; simp at hab_mul
    rcases hp.eq_one_or_self_of_dvd b ⟨b, hab_mul.symm⟩ with rfl | rfl <;> nlinarith [hp.two_le]
  have hb0 : b ≠ 0 := by
    intro h; subst h; simp at hab_mul
    rcases hp.eq_one_or_self_of_dvd a ⟨a, hab_mul.symm⟩ with rfl | rfl <;> nlinarith [hp.two_le]
  have hab_ne : a ≠ b := by
    intro h; subst h; omega
  let π₁ : GaussianInt := ⟨(a : ℤ), (b : ℤ)⟩
  let π₂ : GaussianInt := ⟨(a : ℤ), -(b : ℤ)⟩
  have hn1 : π₁.norm = (p : ℤ) := by
    simp only [π₁, gaussian_norm_eq]; exact_mod_cast hab_mul
  have hn2 : π₂.norm = (p : ℤ) := by
    simp only [π₂, gaussian_norm_eq, neg_mul_neg]; exact_mod_cast hab_mul
  have hpr1 : Prime π₁ := gaussian_prime_of_prime_norm hp hn1
  have hpr2 : Prime π₂ := gaussian_prime_of_prime_norm hp hn2
  have hmul : π₁ * π₂ = (p : GaussianInt) := by
    ext
    · have hre : (π₁ * π₂).re = (a : ℤ) * a + (b : ℤ) * b := by simp [π₁, π₂]
      rw [natCast_re, hre]; exact_mod_cast hab_mul
    · have him : (π₁ * π₂).im = 0 := by simp [π₁, π₂]; ring
      rw [natCast_im, him]
  have hnotass : ¬ Associated π₁ π₂ := by
    rintro ⟨u, hu⟩
    rcases gaussian_unit_cases u with h | h | h | h <;> rw [h] at hu
    · have := congr_arg Zsqrtd.im hu; simp [π₁, π₂] at this; omega
    · have := congr_arg Zsqrtd.re hu; simp [π₁, π₂] at this; omega
    · have := congr_arg Zsqrtd.re hu; simp [π₁, π₂] at this; omega
    · have h1 := congr_arg Zsqrtd.re hu; have h2 := congr_arg Zsqrtd.im hu
      simp [π₁, π₂] at h1 h2; omega
  have hcop : IsCoprime π₁ π₂ := by
    rcases EuclideanDomain.dvd_or_coprime π₁ π₂ (irreducible_iff_prime.2 hpr1) with hdvd | hcop
    · exfalso
      rcases (irreducible_iff_prime.2 hpr2).dvd_iff.1 hdvd with hu1 | hass2
      · exact hpr1.not_isUnit hu1
      · exact hnotass hass2.symm
    · exact hcop
  exact ⟨π₁, π₂, hpr1, hpr2, hcop, hn1, hn2, hmul, rfl⟩

private def gdivPP (p e : ℕ) : ℕ :=
  if p = 2 then 2 * e + 1 else if p % 4 = 1 then (e + 1) ^ 2 else e + 1

private lemma gdivPP_two (e : ℕ) : gdivPP 2 e = 2 * e + 1 := rfl

private lemma gdivPP_pos (p e : ℕ) : 0 < gdivPP p e := by
  unfold gdivPP; split_ifs <;> positivity

private lemma gdiv_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    gdiv (p ^ e) = gdivPP p e := by
  have hpos : 0 < p ^ e := pow_pos hp.pos e
  rw [gdiv_eq_card_fqDivs hpos]
  unfold gdivPP
  by_cases hp2 : p = 2
  · subst hp2
    rw [if_pos rfl]
    have h2 : ((2 : ℕ) : GaussianInt) * (unitI : GaussianInt) = (⟨1, 1⟩ : GaussianInt) ^ 2 := by
      ext <;> simp [unitI, pow_two]
    have h2e : Associated (((2 ^ e : ℕ) : GaussianInt)) ((⟨1, 1⟩ : GaussianInt) ^ (2 * e)) := by
      refine ⟨unitI ^ e, ?_⟩
      rw [Units.val_pow_eq_pow_val, Nat.cast_pow, ← mul_pow, h2, ← pow_mul]
    rw [card_fqDivs_associated (natCast_ne_zero hpos) h2e]
    exact card_fqDivs_prime_pow gaussian_prime_one_add_I (2 * e)
  · rw [if_neg hp2]
    have hodd : p % 4 = 1 ∨ p % 4 = 3 := by
      rcases hp.eq_two_or_odd with h | h
      · exact absurd h hp2
      · omega
    rcases hodd with hp1 | hp3
    · rw [if_pos hp1]
      obtain ⟨π₁, π₂, hpr1, hpr2, hcop, _, _, hmul, _⟩ := gaussian_split_of_mod_four_eq_one hp hp1
      have hpe : ((p ^ e : ℕ) : GaussianInt) = π₁ ^ e * π₂ ^ e := by
        rw [Nat.cast_pow, ← hmul, mul_pow]
      rw [hpe, card_fqDivs_mul_of_isCoprime (pow_ne_zero e hpr1.ne_zero)
            (pow_ne_zero e hpr2.ne_zero) (hcop.pow_left.pow_right),
          card_fqDivs_prime_pow hpr1 e, card_fqDivs_prime_pow hpr2 e, sq]
    · rw [if_neg (by omega : p % 4 ≠ 1)]
      rw [Nat.cast_pow]
      exact card_fqDivs_prime_pow (gaussian_prime_of_mod_four_eq_three hp hp3) e

private lemma gdiv_mul_of_coprime {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : m.Coprime n) :
    gdiv (m * n) = gdiv m * gdiv n := by
  rw [gdiv_eq_card_fqDivs (mul_pos hm hn), gdiv_eq_card_fqDivs hm, gdiv_eq_card_fqDivs hn,
      Nat.cast_mul]
  have hcop' : IsCoprime (m : GaussianInt) (n : GaussianInt) := by
    have hz : IsCoprime (m : ℤ) (n : ℤ) := hcop.isCoprime
    simpa using hz.map (Int.castRingHom GaussianInt)
  exact card_fqDivs_mul_of_isCoprime (natCast_ne_zero hm) (natCast_ne_zero hn) hcop'

private lemma gdiv_one : gdiv 1 = 1 := by
  have := gdiv_prime_pow Nat.prime_two 0
  simpa [gdivPP] using this

private lemma gdiv_pos {n : ℕ} (hn : 0 < n) : 0 < gdiv n := by
  rw [gdiv_eq_card_fqDivs hn]
  exact Finset.card_pos.2 ⟨1, (mem_fqDivs_iff (natCast_ne_zero hn)).2 ⟨⟨by simp, by simp⟩, one_dvd _⟩⟩

/-- Extracting the prime-power factor at a single prime `p`. -/
private lemma gdiv_factor_prime {n p : ℕ} (hn : 0 < n) (hp : p.Prime) :
    gdiv n = gdivPP p (n.factorization p) * gdiv (n / p ^ (n.factorization p)) := by
  let e := n.factorization p
  have hdvd : p ^ e ∣ n := Nat.ordProj_dvd n p
  let m := n / p ^ e
  have hnm : p ^ e * m = n := Nat.mul_div_cancel' hdvd
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hn hdvd) (pow_pos hp.pos e)
  have hcop : (p ^ e).Coprime m := by
    apply Nat.Coprime.pow_left
    rw [hp.coprime_iff_not_dvd]
    intro hpm
    have hpe1 : p ^ (e + 1) ∣ n := by
      rw [pow_succ, ← hnm]; exact mul_dvd_mul_left (p ^ e) hpm
    have hle : e + 1 ≤ n.factorization p :=
      (hp.pow_dvd_iff_le_factorization (by omega)).1 hpe1
    omega
  conv_lhs => rw [← hnm]
  rw [gdiv_mul_of_coprime (pow_pos hp.pos e) hm_pos hcop, gdiv_prime_pow hp e]

/-- Multiplying by `p ^ d` changes only the prime-power factor at `p`. -/
private lemma gdiv_mul_prime_pow {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (d : ℕ) :
    gdiv (n * p ^ d) * gdivPP p (n.factorization p) =
      gdiv n * gdivPP p (n.factorization p + d) := by
  let e := n.factorization p
  let m := n / p ^ e
  have hdvd : p ^ e ∣ n := Nat.ordProj_dvd n p
  have hnm : p ^ e * m = n := Nat.mul_div_cancel' hdvd
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hn hdvd) (pow_pos hp.pos e)
  have hcop : p.Coprime m := by
    rw [hp.coprime_iff_not_dvd]
    intro hpm
    have hpe1 : p ^ (e + 1) ∣ n := by
      rw [pow_succ, ← hnm]; exact mul_dvd_mul_left (p ^ e) hpm
    have hle : e + 1 ≤ n.factorization p :=
      (hp.pow_dvd_iff_le_factorization (by omega)).1 hpe1
    omega
  have h1 : gdiv n = gdivPP p e * gdiv m := gdiv_factor_prime hn hp
  have h2 : n * p ^ d = p ^ (e + d) * m := by rw [← hnm, pow_add]; ring
  have h3 : gdiv (n * p ^ d) = gdivPP p (e + d) * gdiv m := by
    rw [h2, gdiv_mul_of_coprime (pow_pos hp.pos _) hm_pos (hcop.pow_left _), gdiv_prime_pow hp]
  rw [h1, h3]; ring

private lemma gdiv_div_prime_pow {n p d : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hd : d ≤ n.factorization p) :
    gdiv (n / p ^ d) * gdivPP p (n.factorization p) =
      gdiv n * gdivPP p (n.factorization p - d) := by
  have hdvd : p ^ d ∣ n := (hp.pow_dvd_iff_le_factorization (by omega)).2 hd
  have hq_pos : 0 < n / p ^ d := Nat.div_pos (Nat.le_of_dvd hn hdvd) (pow_pos hp.pos d)
  have hfac : (n / p ^ d).factorization p = n.factorization p - d := by
    have h := Nat.mul_div_cancel' hdvd
    have hmul := Nat.factorization_mul (pow_ne_zero d hp.ne_zero) (Nat.ne_of_gt hq_pos)
    rw [h] at hmul
    have h1 := congr_arg (fun f : ℕ →₀ ℕ => f p) hmul
    simp [Nat.Prime.factorization_pow hp] at h1
    omega
  have hmul := gdiv_mul_prime_pow hq_pos hp d
  rw [Nat.div_mul_cancel hdvd, hfac, Nat.sub_add_cancel hd] at hmul
  linarith

/-! ## Part 2: Computation of `a 14 = 63` and infinitude of `IsRec` -/

/-- Structural-recursion trial-division smallest prime factor (kernel-reducible). -/
private def minFacAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, n => n
  | fuel + 1, d, n => if n % d = 0 then d else minFacAux fuel (d + 1) n

private def minFacFast (n : ℕ) : ℕ := minFacAux n 2 n

private lemma minFacAux_spec :
    ∀ fuel d n, 2 ≤ d → d ≤ n → n ≤ d + fuel →
      (∀ k, 2 ≤ k → k < d → ¬ k ∣ n) →
      (minFacAux fuel d n).Prime ∧ minFacAux fuel d n ∣ n := by
  intro fuel
  induction fuel with
  | zero =>
    intro d n hd2 hdn hle hno
    have hdn_eq : d = n := by omega
    subst hdn_eq
    unfold minFacAux
    refine ⟨Nat.prime_def_lt'.2 ⟨hd2, fun m hm2 hmd => hno m hm2 hmd⟩, dvd_refl d⟩
  | succ f ih =>
    intro d n hd2 hdn hle hno
    unfold minFacAux
    by_cases hmod : n % d = 0
    · rw [if_pos hmod]
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
      refine ⟨Nat.prime_def_lt'.2 ⟨hd2, fun m hm2 hmd hmdvd => hno m hm2 hmd (dvd_trans hmdvd hdvd)⟩, hdvd⟩
    · rw [if_neg hmod]
      have hnd : ¬ d ∣ n := fun h => hmod (Nat.mod_eq_zero_of_dvd h)
      have hd_lt : d < n := by
        by_contra hge
        have : d = n := by omega
        subst this; exact hnd (dvd_refl d)
      exact ih (d + 1) n (by omega) (by omega) (by omega) (fun k hk1 hk2 => by
        by_cases hkd : k = d
        · subst hkd; exact hnd
        · exact hno k hk1 (by omega))

private lemma minFacFast_spec {n : ℕ} (hn : 2 ≤ n) :
    (minFacFast n).Prime ∧ minFacFast n ∣ n :=
  minFacAux_spec n 2 n le_rfl hn (by omega) (fun _ h1 h2 => by omega)

private def vpAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, p, n => if n % p = 0 then 1 + vpAux fuel p (n / p) else 0

private lemma vpAux_eq_prime {p n : ℕ} (hp : p.Prime) (hn : 0 < n) :
    ∀ fuel, n ≤ fuel → vpAux fuel p n = n.factorization p := by
  intro fuel
  induction fuel generalizing n with
  | zero => intro h; omega
  | succ f ih =>
    intro hle
    unfold vpAux
    by_cases hd : n % p = 0
    · rw [if_pos hd]
      have hpd : p ∣ n := Nat.dvd_of_mod_eq_zero hd
      have hq_pos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hpd) hp.pos
      have hq_lt : n / p < n := Nat.div_lt_self hn hp.one_lt
      rw [ih hq_pos (by omega)]
      have hmul : p * (n / p) = n := Nat.mul_div_cancel' hpd
      conv_rhs => rw [← hmul]
      rw [Nat.factorization_mul hp.ne_zero (by omega), Finsupp.add_apply,
          hp.factorization_self]
    · rw [if_neg hd]
      have hnd : ¬ p ∣ n := fun h => hd (Nat.mod_eq_zero_of_dvd h)
      exact (Nat.factorization_eq_zero_of_not_dvd hnd).symm

private def gdivFastAux : ℕ → ℕ → ℕ
  | 0, _ => 1
  | fuel + 1, n =>
    if n ≤ 1 then n
    else
      let p := minFacFast n
      let e := vpAux n p n
      gdivPP p e * gdivFastAux fuel (n / p ^ e)

private def gdivFast (n : ℕ) : ℕ := gdivFastAux n n

private lemma gdivFastAux_eq : ∀ fuel n, 0 < n → n ≤ fuel → gdivFastAux fuel n = gdiv n := by
  intro fuel
  induction fuel with
  | zero => intro n hn hle; omega
  | succ f ih =>
    intro n hn hle
    unfold gdivFastAux
    by_cases hn1 : n ≤ 1
    · rw [if_pos hn1]
      have : n = 1 := by omega
      subst this; exact gdiv_one.symm
    · rw [if_neg hn1]
      obtain ⟨hp, hpdvd⟩ := minFacFast_spec (by omega : 2 ≤ n)
      have he : vpAux n (minFacFast n) n = n.factorization (minFacFast n) :=
        vpAux_eq_prime hp hn n le_rfl
      dsimp only
      rw [he]
      have he_pos : 0 < n.factorization (minFacFast n) :=
        Nat.Prime.factorization_pos_of_dvd hp (by omega) hpdvd
      have hpe_dvd : minFacFast n ^ (n.factorization (minFacFast n)) ∣ n :=
        Nat.ordProj_dvd n (minFacFast n)
      have hq_pos : 0 < n / minFacFast n ^ (n.factorization (minFacFast n)) :=
        Nat.div_pos (Nat.le_of_dvd hn hpe_dvd) (pow_pos hp.pos _)
      have hq_lt : n / minFacFast n ^ (n.factorization (minFacFast n)) < n :=
        Nat.div_lt_self hn (one_lt_pow₀ hp.one_lt (by omega))
      rw [ih _ hq_pos (by omega), ← gdiv_factor_prime hn hp]

private lemma gdivFast_eq {n : ℕ} (hn : 0 < n) : gdivFast n = gdiv n :=
  gdivFastAux_eq n n hn le_rfl

/-- O(N) running-max scan returning `(maxSoFar, recordCount)` over `[k, k + fuel)`. -/
private def scanRecs : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, maxSoFar, cnt => (maxSoFar, cnt)
  | fuel + 1, k, maxSoFar, cnt =>
    let g := gdivFast k
    if maxSoFar < g then scanRecs fuel (k + 1) g (cnt + 1)
    else scanRecs fuel (k + 1) maxSoFar cnt

private lemma scanRecs_add (f1 f2 k maxSoFar cnt : ℕ) :
    scanRecs (f1 + f2) k maxSoFar cnt =
      let p := scanRecs f1 k maxSoFar cnt
      scanRecs f2 (k + f1) p.1 p.2 := by
  induction f1 generalizing k maxSoFar cnt with
  | zero => simp [scanRecs]
  | succ f1 ih =>
    have h1 : f1 + 1 + f2 = (f1 + f2) + 1 := by omega
    rw [h1]
    simp only [scanRecs]
    split_ifs
    · rw [ih (k + 1) (gdivFast k) (cnt + 1)]
      have : k + 1 + f1 = k + (f1 + 1) := by omega
      rw [this]
    · rw [ih (k + 1) maxSoFar cnt]
      have : k + 1 + f1 = k + (f1 + 1) := by omega
      rw [this]

private lemma isRec_iff_sup {m : ℕ} (hm : 0 < m) :
    IsRec m ↔ ((Finset.Ico 1 m).image gdiv).sup id < gdiv m := by
  unfold IsRec
  constructor
  · rintro ⟨_, h⟩
    rw [Finset.sup_lt_iff (gdiv_pos hm)]
    intro y hy
    rcases Finset.mem_image.1 hy with ⟨k, hk, rfl⟩
    rw [Finset.mem_Ico] at hk
    exact h k hk.1 hk.2
  · intro h
    refine ⟨hm, fun k hk1 hkm => ?_⟩
    have hle : gdiv k ≤ ((Finset.Ico 1 m).image gdiv).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image.2 ⟨k, Finset.mem_Ico.2 ⟨hk1, hkm⟩, rfl⟩)
    omega

open Classical in
private lemma scanRecs_spec :
    ∀ fuel k maxSoFar cnt, 1 ≤ k →
      maxSoFar = ((Finset.Ico 1 k).image gdiv).sup id →
      (scanRecs fuel k maxSoFar cnt).1 = ((Finset.Ico 1 (k + fuel)).image gdiv).sup id ∧
      (scanRecs fuel k maxSoFar cnt).2 = cnt + ((Finset.Ico k (k + fuel)).filter IsRec).card := by
  intro fuel
  induction fuel with
  | zero =>
    intro k maxSoFar cnt _ hmax
    simp [scanRecs, hmax]
  | succ f ih =>
    intro k maxSoFar cnt hk hmax
    unfold scanRecs
    have hg : gdivFast k = gdiv k := gdivFast_eq (by omega)
    dsimp only
    rw [hg]
    have hIco_succ : Finset.Ico 1 (k + 1) = insert k (Finset.Ico 1 k) := by
      ext x; simp only [mem_Ico, mem_insert]; omega
    have hsup_succ : ((Finset.Ico 1 (k + 1)).image gdiv).sup id = max (gdiv k) maxSoFar := by
      rw [hIco_succ, Finset.image_insert, Finset.sup_insert, ← hmax]; rfl
    have hadd : k + 1 + f = k + (f + 1) := by omega
    have hIco_split : Finset.Ico k (k + (f + 1)) = insert k (Finset.Ico (k + 1) (k + (f + 1))) := by
      ext x; simp only [mem_Ico, mem_insert]; omega
    have hrec_iff : IsRec k ↔ maxSoFar < gdiv k := by
      rw [isRec_iff_sup (by omega), hmax]
    by_cases hlt : maxSoFar < gdiv k
    · rw [if_pos hlt]
      have hmax' : gdiv k = ((Finset.Ico 1 (k + 1)).image gdiv).sup id := by
        rw [hsup_succ, max_eq_left (by omega)]
      have hrec : IsRec k := hrec_iff.2 hlt
      obtain ⟨h1, h2⟩ := ih (k + 1) (gdiv k) (cnt + 1) (by omega) hmax'
      rw [hadd] at h1 h2
      refine ⟨h1, ?_⟩
      rw [h2, hIco_split, Finset.filter_insert, if_pos hrec,
          Finset.card_insert_of_notMem (by simp)]
      omega
    · rw [if_neg hlt]
      have hmax' : maxSoFar = ((Finset.Ico 1 (k + 1)).image gdiv).sup id := by
        rw [hsup_succ, max_eq_right (by omega)]
      have hrec : ¬ IsRec k := fun h => hlt (hrec_iff.1 h)
      obtain ⟨h1, h2⟩ := ih (k + 1) maxSoFar cnt (by omega) hmax'
      rw [hadd] at h1 h2
      refine ⟨h1, ?_⟩
      rw [h2, hIco_split, Finset.filter_insert, if_neg hrec]

private lemma isRec_infinite : {m : ℕ | IsRec m}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro M
  let B := ((Finset.Icc 1 M).image gdiv).sup id
  let S : Set ℕ := {m : ℕ | 0 < m ∧ B < gdiv m}
  have hS : S.Nonempty := by
    refine ⟨2 ^ B, pow_pos (by norm_num) B, ?_⟩
    rw [gdiv_prime_pow Nat.prime_two B]
    simp [gdivPP]; omega
  classical
  let m := Nat.find hS
  have hm : 0 < m ∧ B < gdiv m := Nat.find_spec hS
  have hm_gt : M < m := by
    by_contra hle
    push Not at hle
    have hmem : gdiv m ∈ (Finset.Icc 1 M).image gdiv :=
      Finset.mem_image.2 ⟨m, Finset.mem_Icc.2 ⟨hm.1, hle⟩, rfl⟩
    have hleB : gdiv m ≤ B := Finset.le_sup (f := id) hmem
    omega
  refine ⟨m, ⟨hm.1, fun k hk1 hkm => ?_⟩, hm_gt⟩
  by_contra hge
  push Not at hge
  have hkS : k ∈ S := ⟨hk1, lt_of_lt_of_le hm.2 hge⟩
  exact Nat.find_min hS hkm hkS

private lemma scanRecs_c1 : scanRecs 40 1 0 0 = (28, 9) := by decide
private lemma scanRecs_c2 : scanRecs 40 41 28 9 = (40, 10) := by decide
private lemma scanRecs_c3 : scanRecs 40 81 40 10 = (56, 12) := by decide
private lemma scanRecs_c4 : scanRecs 40 121 56 12 = (56, 12) := by decide
private lemma scanRecs_c5a : scanRecs 20 161 56 12 = (60, 13) := by decide
private lemma scanRecs_c5b : scanRecs 19 181 60 13 = (60, 13) := by decide

private lemma scanRecs_199 : scanRecs 199 1 0 0 = (60, 13) := by
  change scanRecs (40 + (40 + (40 + (40 + (20 + 19))))) 1 0 0 = (60, 13)
  rw [scanRecs_add, scanRecs_c1]; dsimp only
  rw [scanRecs_add, scanRecs_c2]; dsimp only
  rw [scanRecs_add, scanRecs_c3]; dsimp only
  rw [scanRecs_add, scanRecs_c4]; dsimp only
  rw [scanRecs_add, scanRecs_c5a]; dsimp only
  exact scanRecs_c5b

open Classical in
private lemma count_isRec_200 : Nat.count IsRec 200 = 13 := by
  have hspec := scanRecs_spec 199 1 0 0 le_rfl (by simp)
  have h2 := hspec.2
  rw [scanRecs_199] at h2
  have hfilt : ((Finset.range 200).filter IsRec) = (Finset.Ico 1 200).filter IsRec := by
    ext m
    simp only [mem_filter, mem_range, mem_Ico]
    constructor
    · rintro ⟨hm, hrec⟩; exact ⟨⟨hrec.1, hm⟩, hrec⟩
    · rintro ⟨⟨_, hm⟩, hrec⟩; exact ⟨hm, hrec⟩
  rw [Nat.count_eq_card_filter_range, hfilt]
  simpa using h2.symm

private lemma isRec_200 : IsRec 200 := by
  rw [isRec_iff_sup (by norm_num)]
  have hspec := (scanRecs_spec 199 1 0 0 le_rfl (by simp)).1
  rw [scanRecs_199] at hspec
  have h200 : gdiv 200 = 63 := by rw [← gdivFast_eq (by norm_num)]; decide
  dsimp only at hspec
  rw [← hspec, h200]; norm_num

open Classical in
private lemma a_fourteen : a 14 = 63 := by
  unfold a A279254
  have hnth : Nat.nth IsRec 13 = 200 := by
    rw [← count_isRec_200]
    exact Nat.nth_count isRec_200
  change gdiv (Nat.nth IsRec 13) = 63
  rw [hnth, ← gdivFast_eq (by norm_num)]
  decide

/-! ## Part 3: Smooth prime ladder covering `[13, 2^52)` -/

/-- Structural-recursion base-16 modular exponentiation (kernel-reducible, 4x shallower depth). -/
private def powMod16 : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let q := powMod16 fuel a (e / 16) m
      let q2 := (q * q) % m
      let q4 := (q2 * q2) % m
      let q8 := (q4 * q4) % m
      let q16 := (q8 * q8) % m
      (q16 * (a ^ (e % 16) % m)) % m

private lemma powMod16_eq : ∀ fuel a e m, e < 16 ^ fuel → powMod16 fuel a e m = a ^ e % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro a e m he
    have : e = 0 := by omega
    subst this; simp [powMod16]
  | succ f ih =>
    intro a e m he
    unfold powMod16
    by_cases h0 : e = 0
    · rw [if_pos h0]; subst h0; simp
    · rw [if_neg h0]
      have hhalf : e / 16 < 16 ^ f := by
        have : 16 ^ (f + 1) = 16 * 16 ^ f := by ring
        omega
      dsimp only
      set q := powMod16 f a (e / 16) m
      set q2 := (q * q) % m
      set q4 := (q2 * q2) % m
      set q8 := (q4 * q4) % m
      set q16 := (q8 * q8) % m
      have hq : q = a ^ (e / 16) % m := ih a (e / 16) m hhalf
      have hq2 : q2 = a ^ (2 * (e / 16)) % m := by
        show (q * q) % m = _; rw [hq, ← Nat.mul_mod, ← pow_add, two_mul]
      have hq4 : q4 = a ^ (4 * (e / 16)) % m := by
        show (q2 * q2) % m = _; rw [hq2, ← Nat.mul_mod, ← pow_add]; congr 2; ring
      have hq8 : q8 = a ^ (8 * (e / 16)) % m := by
        show (q4 * q4) % m = _; rw [hq4, ← Nat.mul_mod, ← pow_add]; congr 2; ring
      have hq16 : q16 = a ^ (16 * (e / 16)) % m := by
        show (q8 * q8) % m = _; rw [hq8, ← Nat.mul_mod, ← pow_add]; congr 2; ring
      change (q16 * (a ^ (e % 16) % m)) % m = a ^ e % m
      rw [hq16, ← Nat.mul_mod, ← pow_add]
      congr 2; omega

private lemma prime_of_smooth_cert (p a b c d g : ℕ)
    (hp : p = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d + 1)
    (hbound : p < 16 ^ 14)
    (h1 : powMod16 14 g (p - 1) p = 1)
    (h2 : a = 0 ∨ powMod16 14 g ((p - 1) / 2) p ≠ 1)
    (h3 : b = 0 ∨ powMod16 14 g ((p - 1) / 3) p ≠ 1)
    (h5 : c = 0 ∨ powMod16 14 g ((p - 1) / 5) p ≠ 1)
    (h7 : d = 0 ∨ powMod16 14 g ((p - 1) / 7) p ≠ 1)
    (hpos : 2 ≤ p) : p.Prime := by
  have : NeZero p := ⟨by omega⟩
  have : Fact (1 < p) := ⟨by omega⟩
  have hpow : ∀ k, k < 16 ^ 14 → (((g : ZMod p) ^ k = 1) ↔ powMod16 14 g k p = 1) := by
    intro k hk
    rw [powMod16_eq 14 g k p hk, ← Nat.cast_pow]
    constructor
    · intro h
      have hval := congr_arg ZMod.val h
      rw [ZMod.val_natCast, ZMod.val_one] at hval
      exact hval
    · intro h
      apply ZMod.val_injective p
      rw [ZMod.val_natCast, ZMod.val_one]
      exact h
  apply lucas_primality p (g : ZMod p) ((hpow (p - 1) (by omega)).2 h1)
  intro q hq hqdvd
  rw [ne_eq, hpow ((p - 1) / q) (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
  have hp1 : p - 1 = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d := by omega
  rw [hp1] at hqdvd
  have hq_in : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 := by
    rcases hq.dvd_mul.1 hqdvd with h1' | h7'
    · rcases hq.dvd_mul.1 h1' with h2' | h5'
      · rcases hq.dvd_mul.1 h2' with h2'' | h3'
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow h2''))
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).1 (hq.dvd_of_dvd_pow h3')))
      · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide)).1 (hq.dvd_of_dvd_pow h5'))))
    · exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by decide)).1 (hq.dvd_of_dvd_pow h7'))))
  rcases hq_in with rfl | rfl | rfl | rfl
  · rcases h2 with rfl | h
    · exfalso
      have : 2 ∣ 3 ^ b * 5 ^ c * 7 ^ d := by simpa using hqdvd
      have hodd : Odd (3 ^ b * 5 ^ c * 7 ^ d) :=
        ((Odd.pow (by decide)).mul (Odd.pow (by decide))).mul (Odd.pow (by decide))
      exact Nat.not_even_iff_odd.2 hodd (even_iff_two_dvd.2 this)
    · exact h
  · rcases h3 with rfl | h
    · exfalso
      have hcop : Nat.Coprime 3 (2 ^ a * 5 ^ c * 7 ^ d) :=
        ((Nat.Coprime.pow_right a (by decide)).mul_right (Nat.Coprime.pow_right c (by decide))).mul_right
          (Nat.Coprime.pow_right d (by decide))
      have : 3 ∣ 2 ^ a * 5 ^ c * 7 ^ d := by
        have h' : 2 ^ a * 3 ^ 0 * 5 ^ c * 7 ^ d = 2 ^ a * 5 ^ c * 7 ^ d := by ring
        rwa [h'] at hqdvd
      exact (Nat.prime_three.coprime_iff_not_dvd.1 hcop) this
    · exact h
  · rcases h5 with rfl | h
    · exfalso
      have hcop : Nat.Coprime 5 (2 ^ a * 3 ^ b * 7 ^ d) :=
        ((Nat.Coprime.pow_right a (by decide)).mul_right (Nat.Coprime.pow_right b (by decide))).mul_right
          (Nat.Coprime.pow_right d (by decide))
      have : 5 ∣ 2 ^ a * 3 ^ b * 7 ^ d := by
        have h' : 2 ^ a * 3 ^ b * 5 ^ 0 * 7 ^ d = 2 ^ a * 3 ^ b * 7 ^ d := by ring
        rwa [h'] at hqdvd
      exact ((by decide : Nat.Prime 5).coprime_iff_not_dvd.1 hcop) this
    · exact h
  · rcases h7 with rfl | h
    · exfalso
      have hcop : Nat.Coprime 7 (2 ^ a * 3 ^ b * 5 ^ c) :=
        ((Nat.Coprime.pow_right a (by decide)).mul_right (Nat.Coprime.pow_right b (by decide))).mul_right
          (Nat.Coprime.pow_right c (by decide))
      have : 7 ∣ 2 ^ a * 3 ^ b * 5 ^ c := by
        have h' : 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ 0 = 2 ^ a * 3 ^ b * 5 ^ c := by ring
        rwa [h'] at hqdvd
      exact ((by decide : Nat.Prime 7).coprime_iff_not_dvd.1 hcop) this
    · exact h

private def certs1 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [ (13, 2, 1, 0, 0, 2), (17, 4, 0, 0, 0, 3), (29, 2, 0, 0, 1, 2), (41, 3, 0, 1, 0, 6),
    (73, 3, 2, 0, 0, 5), (113, 4, 0, 0, 1, 3), (197, 2, 0, 0, 2, 2), (337, 4, 1, 0, 1, 10),
    (673, 5, 1, 0, 1, 5), (1297, 4, 4, 0, 0, 10), (2593, 5, 4, 0, 0, 7) ]

private def certs2 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [ (4861, 2, 5, 1, 0, 11), (9721, 3, 5, 1, 0, 7), (19441, 4, 5, 1, 0, 13),
    (37633, 8, 1, 0, 2, 5), (72901, 2, 6, 2, 0, 2), (144061, 2, 1, 1, 4, 2),
    (286721, 13, 0, 1, 1, 11), (562501, 2, 2, 6, 0, 14), (1125001, 3, 2, 6, 0, 7),
    (2205001, 3, 2, 4, 2, 13), (4408993, 5, 9, 0, 1, 5) ]

private def certs3 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [ (8748001, 5, 7, 3, 0, 14), (17496001, 6, 7, 3, 0, 11), (34720813, 2, 11, 0, 2, 11),
    (66679201, 5, 5, 2, 3, 22), (132710401, 16, 4, 2, 0, 7), (265420801, 17, 4, 2, 0, 11),
    (529420501, 2, 2, 3, 6, 10), (1058400001, 8, 3, 5, 2, 11), (2113929217, 25, 2, 0, 1, 5),
    (4218750001, 4, 3, 10, 0, 13), (8400000001, 10, 1, 8, 1, 37) ]

private def certs4 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [ (16669800001, 6, 5, 5, 3, 11), (33215062501, 2, 12, 6, 0, 6), (66410507521, 8, 2, 1, 8, 11),
    (132710400001, 19, 4, 5, 0, 17), (264241152001, 25, 2, 3, 1, 11), (526848000001, 15, 1, 6, 3, 17),
    (1050197400001, 6, 7, 5, 4, 11), (2091930986881, 7, 4, 1, 9, 13), (4182119424001, 13, 5, 3, 5, 11),
    (8264970432001, 9, 17, 3, 0, 7) ]

private def certs5 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [ (16406250000001, 7, 1, 14, 1, 17), (32787816284161, 15, 5, 1, 7, 19),
    (65575632568321, 16, 5, 1, 7, 11), (131151265136641, 17, 5, 1, 7, 11),
    (261273600000001, 17, 6, 8, 1, 17), (522427760640001, 19, 13, 4, 0, 7),
    (1041820185379681, 5, 18, 1, 5, 17), (2082772548864001, 11, 19, 3, 1, 13),
    (4163532226560001, 21, 3, 4, 6, 17), (8301313440000001, 11, 2, 7, 8, 17) ]

private def smoothCerts : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  certs1 ++ certs2 ++ certs3 ++ certs4 ++ certs5

private def checkCert (t : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (p, a, b, c, d, g) := t
  decide (2 ≤ p) &&
  decide (p < 16 ^ 14) &&
  decide (p % 4 = 1) &&
  decide (p = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d + 1) &&
  decide (powMod16 14 g (p - 1) p = 1) &&
  decide (a = 0 ∨ powMod16 14 g ((p - 1) / 2) p ≠ 1) &&
  decide (b = 0 ∨ powMod16 14 g ((p - 1) / 3) p ≠ 1) &&
  decide (c = 0 ∨ powMod16 14 g ((p - 1) / 5) p ≠ 1) &&
  decide (d = 0 ∨ powMod16 14 g ((p - 1) / 7) p ≠ 1)

private def checkLadder : List ℕ → Bool
  | [] => true
  | [_] => true
  | p :: q :: rest => decide (p < q ∧ q < 2 * p) && checkLadder (q :: rest)

private lemma certs1_valid : certs1.all checkCert = true := by decide
private lemma certs2_valid : certs2.all checkCert = true := by decide
private lemma certs3_valid : certs3.all checkCert = true := by decide
private lemma certs4_valid : certs4.all checkCert = true := by decide
private lemma certs5_valid : certs5.all checkCert = true := by decide

private lemma smoothCerts_valid : smoothCerts.all checkCert = true := by
  simp only [smoothCerts, List.all_append, certs1_valid, certs2_valid, certs3_valid,
    certs4_valid, certs5_valid, Bool.and_self]

private lemma smoothLadder_valid : checkLadder (smoothCerts.map Prod.fst) = true := by decide

private lemma smoothLadder_ne : smoothCerts.map Prod.fst ≠ [] := by decide

private lemma smoothLadder_head : (smoothCerts.map Prod.fst).head smoothLadder_ne = 13 := by decide

private lemma smoothLadder_last : 2 ^ 52 ≤ (smoothCerts.map Prod.fst).getLast smoothLadder_ne := by decide

private lemma ladder_find :
    ∀ (L : List ℕ) (R : ℕ), checkLadder L = true →
      ∀ (hL : L ≠ []), L.head hL ≤ R → R < L.getLast hL →
      ∃ Q ∈ L, R < Q ∧ Q < 2 * R := by
  intro L
  induction L with
  | nil => intro _ _ h; exact absurd rfl h
  | cons p rest ih =>
    intro R hchk _ hhead hlast
    cases rest with
    | nil => simp at hhead hlast; omega
    | cons q tl =>
      simp only [checkLadder, Bool.and_eq_true, decide_eq_true_eq] at hchk
      simp only [List.head_cons] at hhead
      by_cases hRq : R < q
      · exact ⟨q, by simp, hRq, by omega⟩
      · push Not at hRq
        have hlast' : R < (q :: tl).getLast (List.cons_ne_nil q tl) := by
          simpa using hlast
        obtain ⟨Q, hQmem, hQ1, hQ2⟩ := ih R hchk.2 (List.cons_ne_nil q tl) hRq hlast'
        exact ⟨Q, List.mem_cons_of_mem p hQmem, hQ1, hQ2⟩

private lemma exists_prime_mod_four_eq_one_small {R : ℕ} (hR1 : 13 ≤ R) (hR2 : R < 2 ^ 52) :
    ∃ Q : ℕ, Q.Prime ∧ Q % 4 = 1 ∧ R < Q ∧ Q < 2 * R := by
  have hhead : (smoothCerts.map Prod.fst).head smoothLadder_ne ≤ R := by
    rw [smoothLadder_head]; exact hR1
  have hlast : R < (smoothCerts.map Prod.fst).getLast smoothLadder_ne :=
    lt_of_lt_of_le hR2 smoothLadder_last
  obtain ⟨Q, hQmem, hQ1, hQ2⟩ := ladder_find _ R smoothLadder_valid smoothLadder_ne hhead hlast
  rw [List.mem_map] at hQmem
  obtain ⟨⟨p, a, b, c, d, g⟩, htmem, rfl⟩ := hQmem
  have hc := List.all_eq_true.1 smoothCerts_valid (p, a, b, c, d, g) htmem
  simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hpos, hlt60⟩, hmod4⟩, hpeq⟩, hp1⟩, ha⟩, hb⟩, hc'⟩, hd⟩ := hc
  exact ⟨p, prime_of_smooth_cert p a b c d g hpeq hlt60 hp1 ha hb hc' hd hpos, hmod4, hQ1, hQ2⟩

/-! ## Part 4: Elementary Gaussian Chebyshev Theorem -/

private def latS (N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 (Nat.sqrt N) ×ˢ Finset.range (Nat.sqrt N + 1)).filter
    (fun p => p.1 * p.1 + p.2 * p.2 ≤ N)

private def latL (N : ℕ) : ℕ := (latS N).card

private noncomputable def latT (N : ℕ) : ℝ :=
  ∑ p ∈ latS N, Real.log ((p.1 * p.1 + p.2 * p.2 : ℕ) : ℝ)

private lemma mem_latS_iff {N : ℕ} {p : ℕ × ℕ} :
    p ∈ latS N ↔ 1 ≤ p.1 ∧ p.1 * p.1 + p.2 * p.2 ≤ N := by
  simp only [latS, mem_filter, mem_product, mem_Icc, mem_range]
  constructor
  · rintro ⟨⟨⟨h1, _⟩, _⟩, hle⟩; exact ⟨h1, hle⟩
  · rintro ⟨h1, hle⟩
    have h1' : p.1 ≤ Nat.sqrt N := Nat.le_sqrt.2 (by nlinarith)
    have h2' : p.2 ≤ Nat.sqrt N := Nat.le_sqrt.2 (by nlinarith)
    exact ⟨⟨⟨h1, h1'⟩, by omega⟩, hle⟩

private lemma latL_zero : latL 0 = 0 := by
  have h : latS 0 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    rw [mem_latS_iff] at hp
    nlinarith
  simp [latL, h]

private lemma latL_sub_upper (N : ℕ) :
    latL N ≤ 262144 * latL (N / 262144) + 512 * (Nat.sqrt N + 1) := by
  classical
  let S₁ := (latS N).filter (fun p => p.1 < 512)
  let S₂ := (latS N).filter (fun p => ¬ p.1 < 512)
  have hsplit : latL N = S₁.card + S₂.card := by
    simpa [latL, S₁, S₂] using (Finset.card_filter_add_card_filter_not (s := latS N) (p := fun p => p.1 < 512)).symm
  have hS1 : S₁.card ≤ 512 * (Nat.sqrt N + 1) := by
    have hsub : S₁ ⊆ Finset.Icc 1 511 ×ˢ Finset.range (Nat.sqrt N + 1) := by
      intro p hp
      simp only [S₁, mem_filter, mem_latS_iff] at hp
      simp only [mem_product, mem_Icc, mem_range]
      have h2 : p.2 ≤ Nat.sqrt N := Nat.le_sqrt.2 (by nlinarith)
      exact ⟨⟨hp.1.1, by omega⟩, by omega⟩
    calc S₁.card ≤ (Finset.Icc 1 511 ×ˢ Finset.range (Nat.sqrt N + 1)).card := Finset.card_le_card hsub
      _ = 511 * (Nat.sqrt N + 1) := by simp
      _ ≤ 512 * (Nat.sqrt N + 1) := by nlinarith
  have hS2 : S₂.card ≤ 262144 * latL (N / 262144) := by
    let T := latS (N / 262144) ×ˢ (Finset.range 512 ×ˢ Finset.range 512)
    let f : ℕ × ℕ → (ℕ × ℕ) × (ℕ × ℕ) := fun p => ((p.1 / 512, p.2 / 512), (p.1 % 512, p.2 % 512))
    have hmaps : Set.MapsTo f (S₂ : Set (ℕ × ℕ)) (T : Set ((ℕ × ℕ) × (ℕ × ℕ))) := by
      intro p hp
      simp only [Finset.mem_coe, S₂, mem_filter, mem_latS_iff] at hp
      simp only [Finset.mem_coe, T, f, mem_product, mem_latS_iff, mem_range]
      refine ⟨⟨by omega, ?_⟩, ⟨Nat.mod_lt _ (by norm_num), Nat.mod_lt _ (by norm_num)⟩⟩
      rw [Nat.le_div_iff_mul_le (by norm_num)]
      have hx : 512 * (p.1 / 512) ≤ p.1 := Nat.mul_div_le p.1 512
      have hy : 512 * (p.2 / 512) ≤ p.2 := Nat.mul_div_le p.2 512
      have hx2 : 262144 * ((p.1 / 512) * (p.1 / 512)) ≤ p.1 * p.1 := by
        have := Nat.mul_le_mul hx hx
        have hEq : 512 * (p.1 / 512) * (512 * (p.1 / 512)) = 262144 * ((p.1 / 512) * (p.1 / 512)) := by ring
        omega
      have hy2 : 262144 * ((p.2 / 512) * (p.2 / 512)) ≤ p.2 * p.2 := by
        have := Nat.mul_le_mul hy hy
        have hEq : 512 * (p.2 / 512) * (512 * (p.2 / 512)) = 262144 * ((p.2 / 512) * (p.2 / 512)) := by ring
        omega
      linarith
    have hinj : Set.InjOn f (S₂ : Set (ℕ × ℕ)) := by
      intro p₁ _ p₂ _ heq
      simp only [f, Prod.mk.injEq] at heq
      ext <;> omega
    have hcard := Finset.card_le_card_of_injOn f hmaps hinj
    have hT : T.card = 262144 * latL (N / 262144) := by
      simp [T, latL]; ring
    omega
  omega

private lemma latL_lower_square (N : ℕ) : (Nat.sqrt (N / 2)) ^ 2 ≤ latL N := by
  let s := Nat.sqrt (N / 2)
  have hsub : Finset.Icc 1 s ×ˢ Finset.Icc 1 s ⊆ latS N := by
    intro p hp
    simp only [mem_product, mem_Icc] at hp
    rw [mem_latS_iff]
    refine ⟨hp.1.1, ?_⟩
    have hs : s * s ≤ N / 2 := Nat.sqrt_le (N / 2)
    have h1 : p.1 * p.1 ≤ s * s := Nat.mul_le_mul hp.1.2 hp.1.2
    have h2 : p.2 * p.2 ≤ s * s := Nat.mul_le_mul hp.2.2 hp.2.2
    omega
  calc s ^ 2 = (Finset.Icc 1 s ×ˢ Finset.Icc 1 s).card := by simp [sq]
    _ ≤ (latS N).card := Finset.card_le_card hsub

private lemma quad_shift_ineq {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h128 : 128 ≤ a * a + b * b) :
    3 * (a * a + b * b) ≤ 4 * ((a - 1) * (a - 1) + (b - 1) * (b - 1)) := by
  zify [ha, hb]
  have hcs : ((a : ℤ) + b) ^ 2 ≤ 2 * ((a : ℤ) * a + b * b) := by
    nlinarith [sq_nonneg ((a : ℤ) - b)]
  have h8 : 8 * ((a : ℤ) + b) ≤ (a : ℤ) * a + b * b := by
    nlinarith
  nlinarith

private lemma latT_sub_lower {R : ℕ} (hR : 2 ^ 52 ≤ R) :
    (8 * Real.log 2 + Real.log 3 / 2) * ((262144 * R : ℕ) : ℝ) -
      27666 * Real.sqrt ((262144 * R : ℕ) : ℝ) -
      513 * Real.sqrt ((262144 * R : ℕ) : ℝ) * Real.log ((262144 * R : ℕ) : ℝ) ≤
    latT (262144 * R) - (262144 : ℝ) * latT R := by
  classical
  set X : ℕ := 262144 * R
  let Good := (latS R).filter (fun q => 1 ≤ q.2 ∧ 128 ≤ q.1 * q.1 + q.2 * q.2)
  let Bad := (latS R).filter (fun q => ¬ (1 ≤ q.2 ∧ 128 ≤ q.1 * q.1 + q.2 * q.2))
  have hcard_split : latL R = Good.card + Bad.card := by
    simpa [latL, Good, Bad] using
      (Finset.card_filter_add_card_filter_not (s := latS R)
        (p := fun q => 1 ≤ q.2 ∧ 128 ≤ q.1 * q.1 + q.2 * q.2)).symm
  have hT_split : latT R =
      (∑ q ∈ Good, Real.log ((q.1 * q.1 + q.2 * q.2 : ℕ) : ℝ)) +
      (∑ q ∈ Bad, Real.log ((q.1 * q.1 + q.2 * q.2 : ℕ) : ℝ)) := by
    simpa [latT, Good, Bad] using
      (Finset.sum_filter_add_sum_filter_not (s := latS R)
        (p := fun q => 1 ≤ q.2 ∧ 128 ≤ q.1 * q.1 + q.2 * q.2)
        (f := fun q => Real.log ((q.1 * q.1 + q.2 * q.2 : ℕ) : ℝ))).symm
  have hBad_card : Bad.card ≤ Nat.sqrt R + 144 := by
    have hsub : Bad ⊆ (Finset.Icc 1 (Nat.sqrt R) ×ˢ ({0} : Finset ℕ)) ∪
        (Finset.Icc 1 11 ×ˢ Finset.range 12) := by
      intro q hq
      simp only [Bad, mem_filter, mem_latS_iff] at hq
      simp only [mem_union, mem_product, mem_Icc, mem_singleton, mem_range]
      by_cases hb : q.2 = 0
      · left
        have ha : q.1 ≤ Nat.sqrt R := Nat.le_sqrt.2 (by nlinarith)
        exact ⟨⟨hq.1.1, ha⟩, hb⟩
      · right
        have hlt : q.1 * q.1 + q.2 * q.2 < 128 := by omega
        exact ⟨⟨hq.1.1, by nlinarith⟩, by nlinarith⟩
    calc Bad.card
        ≤ ((Finset.Icc 1 (Nat.sqrt R) ×ˢ ({0} : Finset ℕ)) ∪
            (Finset.Icc 1 11 ×ˢ Finset.range 12)).card := Finset.card_le_card hsub
      _ ≤ (Finset.Icc 1 (Nat.sqrt R) ×ˢ ({0} : Finset ℕ)).card +
            (Finset.Icc 1 11 ×ˢ Finset.range 12).card := Finset.card_union_le _ _
      _ = Nat.sqrt R + 132 := by simp
      _ ≤ Nat.sqrt R + 144 := by omega
  have hBad_sum : ∑ q ∈ Bad, Real.log ((q.1 * q.1 + q.2 * q.2 : ℕ) : ℝ) ≤
      (Bad.card : ℝ) * Real.log (X : ℝ) := by
    calc ∑ q ∈ Bad, Real.log ((q.1 * q.1 + q.2 * q.2 : ℕ) : ℝ)
        ≤ ∑ _q ∈ Bad, Real.log (X : ℝ) := by
          refine Finset.sum_le_sum fun q hq => ?_
          simp only [Bad, mem_filter, mem_latS_iff] at hq
          refine Real.log_le_log ?_ ?_
          · exact_mod_cast (show 0 < q.1 * q.1 + q.2 * q.2 by nlinarith)
          · exact_mod_cast (show q.1 * q.1 + q.2 * q.2 ≤ X by omega)
      _ = (Bad.card : ℝ) * Real.log (X : ℝ) := by simp
  let D := Good ×ˢ (Finset.range 512 ×ˢ Finset.range 512)
  let φ : (ℕ × ℕ) × (ℕ × ℕ) → ℕ × ℕ := fun t => (512 * t.1.1 - t.2.1, 512 * t.1.2 - t.2.2)
  have hφ_sub : D.image φ ⊆ latS X := by
    intro p hp
    rcases Finset.mem_image.1 hp with ⟨⟨⟨a, b⟩, ⟨r, s⟩⟩, ht, rfl⟩
    simp only [D, Good, mem_product, mem_filter, mem_latS_iff, mem_range] at ht
    rw [mem_latS_iff]
    simp only [φ]
    refine ⟨by omega, ?_⟩
    have h1 : 512 * a - r ≤ 512 * a := Nat.sub_le _ _
    have h2 : 512 * b - s ≤ 512 * b := Nat.sub_le _ _
    have h1s : (512 * a - r) * (512 * a - r) ≤ (512 * a) * (512 * a) := Nat.mul_le_mul h1 h1
    have h2s : (512 * b - s) * (512 * b - s) ≤ (512 * b) * (512 * b) := Nat.mul_le_mul h2 h2
    have hsum : (512 * a) * (512 * a) + (512 * b) * (512 * b) = 262144 * (a * a + b * b) := by ring
    omega
  have hφ_inj : Set.InjOn φ (D : Set ((ℕ × ℕ) × (ℕ × ℕ))) := by
    rintro ⟨⟨a₁, b₁⟩, ⟨r₁, s₁⟩⟩ ht₁ ⟨⟨a₂, b₂⟩, ⟨r₂, s₂⟩⟩ ht₂ heq
    simp only [Finset.mem_coe, D, Good, mem_product, mem_filter, mem_latS_iff, mem_range] at ht₁ ht₂
    simp only [φ, Prod.mk.injEq] at heq ⊢
    omega
  have hφ_norm : ∀ t ∈ D,
      196608 * (t.1.1 * t.1.1 + t.1.2 * t.1.2) ≤ (φ t).1 * (φ t).1 + (φ t).2 * (φ t).2 := by
    rintro ⟨⟨a, b⟩, ⟨r, s⟩⟩ ht
    simp only [D, Good, mem_product, mem_filter, mem_latS_iff, mem_range] at ht
    simp only [φ]
    have h1 : 512 * (a - 1) ≤ 512 * a - r := by omega
    have h2 : 512 * (b - 1) ≤ 512 * b - s := by omega
    have h1s : 512 * (a - 1) * (512 * (a - 1)) ≤ (512 * a - r) * (512 * a - r) :=
      Nat.mul_le_mul h1 h1
    have h2s : 512 * (b - 1) * (512 * (b - 1)) ≤ (512 * b - s) * (512 * b - s) :=
      Nat.mul_le_mul h2 h2
    have hkey := quad_shift_ineq ht.1.1.1 ht.1.2.1 ht.1.2.2
    have hmul : 196608 * (a * a + b * b) ≤ 512 * (a - 1) * (512 * (a - 1)) +
        512 * (b - 1) * (512 * (b - 1)) := by
      have hA : 4 * (196608 * (a * a + b * b)) = 262144 * (3 * (a * a + b * b)) := by ring
      have hB : 4 * (512 * (a - 1) * (512 * (a - 1)) + 512 * (b - 1) * (512 * (b - 1))) =
          262144 * (4 * ((a - 1) * (a - 1) + (b - 1) * (b - 1))) := by ring
      omega
    omega
  have hlatTX_ge : (262144 : ℝ) * (Good.card : ℝ) * Real.log (196608 : ℝ) +
      (262144 : ℝ) * ∑ q ∈ Good, Real.log ((q.1 * q.1 + q.2 * q.2 : ℕ) : ℝ) ≤ latT X := by
    have hsub_sum : ∑ p ∈ D.image φ, Real.log ((p.1 * p.1 + p.2 * p.2 : ℕ) : ℝ) ≤ latT X := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hφ_sub ?_
      intro p hp _
      rw [mem_latS_iff] at hp
      exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ p.1 * p.1 + p.2 * p.2 by nlinarith))
    rw [Finset.sum_image hφ_inj] at hsub_sum
    have hstep : ∑ t ∈ D, (Real.log (196608 : ℝ) + Real.log ((t.1.1 * t.1.1 + t.1.2 * t.1.2 : ℕ) : ℝ)) ≤
        ∑ t ∈ D, Real.log (((φ t).1 * (φ t).1 + (φ t).2 * (φ t).2 : ℕ) : ℝ) := by
      refine Finset.sum_le_sum fun t ht => ?_
      have hpos : (0 : ℝ) < ((t.1.1 * t.1.1 + t.1.2 * t.1.2 : ℕ) : ℝ) := by
        simp only [D, Good, mem_product, mem_filter, mem_latS_iff] at ht
        exact_mod_cast (show 0 < t.1.1 * t.1.1 + t.1.2 * t.1.2 by nlinarith)
      rw [← Real.log_mul (by norm_num) (ne_of_gt hpos)]
      refine Real.log_le_log (mul_pos (by norm_num) hpos) ?_
      exact_mod_cast hφ_norm t ht
    have hD_eval : ∑ t ∈ D, (Real.log (196608 : ℝ) + Real.log ((t.1.1 * t.1.1 + t.1.2 * t.1.2 : ℕ) : ℝ)) =
        (262144 : ℝ) * (Good.card : ℝ) * Real.log (196608 : ℝ) +
        (262144 : ℝ) * ∑ q ∈ Good, Real.log ((q.1 * q.1 + q.2 * q.2 : ℕ) : ℝ) := by
      simp only [D, Finset.sum_add_distrib, Finset.sum_product, Finset.sum_const, nsmul_eq_mul,
        Finset.card_product, Finset.card_range, ← Finset.mul_sum]
      push_cast
      ring
    linarith
  have hdiff : (262144 : ℝ) * (Good.card : ℝ) * Real.log (196608 : ℝ) -
      (262144 : ℝ) * (Bad.card : ℝ) * Real.log (X : ℝ) ≤ latT X - (262144 : ℝ) * latT R := by
    rw [hT_split]
    nlinarith
  -- Bound Good.card from below using latL_lower_square
  have hsq : ((R : ℝ) / 2) - 2 * Real.sqrt (R : ℝ) - 1 ≤ (latL R : ℝ) := by
    let s := Nat.sqrt (R / 2)
    have h1 : (s : ℝ) ^ 2 ≤ (latL R : ℝ) := by exact_mod_cast latL_lower_square R
    have h2 : (R : ℝ) / 2 ≤ ((s + 1 : ℕ) : ℝ) ^ 2 := by
      have hlt : R / 2 < (s + 1) * (s + 1) := Nat.lt_succ_sqrt (R / 2)
      have h2r : R ≤ 2 * ((s + 1) * (s + 1)) := by omega
      have h2r' : (R : ℝ) ≤ 2 * (((s + 1 : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ)) := by exact_mod_cast h2r
      nlinarith
    have hs_le : (s : ℝ) ≤ Real.sqrt (R : ℝ) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      have : s * s ≤ R := le_trans (Nat.sqrt_le (R / 2)) (Nat.div_le_self R 2)
      exact_mod_cast (by simpa [sq] using this : s ^ 2 ≤ R)
    push_cast at h2
    nlinarith
  have hBad_real : (Bad.card : ℝ) ≤ Real.sqrt (R : ℝ) + 144 := by
    have h1 : (Bad.card : ℝ) ≤ (Nat.sqrt R : ℝ) + 144 := by exact_mod_cast hBad_card
    have h2 : (Nat.sqrt R : ℝ) ≤ Real.sqrt (R : ℝ) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      exact_mod_cast (by simpa [sq] using Nat.sqrt_le R : (Nat.sqrt R) ^ 2 ≤ R)
    linarith
  have hGood_real : (R : ℝ) / 2 - 3 * Real.sqrt (R : ℝ) - 145 ≤ (Good.card : ℝ) := by
    have : (latL R : ℝ) = (Good.card : ℝ) + (Bad.card : ℝ) := by exact_mod_cast hcard_split
    linarith
  have hsqrtX : Real.sqrt (X : ℝ) = 512 * Real.sqrt (R : ℝ) := by
    have hXcast : (X : ℝ) = (512 : ℝ) ^ 2 * (R : ℝ) := by
      simp only [X]; push_cast; ring
    rw [hXcast, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hsqrtX_big : (38010880 : ℝ) ≤ Real.sqrt (X : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have : (38010880 : ℕ) ^ 2 ≤ X := by
      have : 262144 * 2 ^ 52 ≤ X := Nat.mul_le_mul_left 262144 hR
      omega
    exact_mod_cast this
  have hlog196 : Real.log (196608 : ℝ) = Real.log 3 + 16 * Real.log 2 := by
    have h1 : (196608 : ℝ) = 3 * 2 ^ 16 := by norm_num
    rw [h1, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    norm_num
  have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog3_le : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
  have hlog196_pos : 0 ≤ Real.log (196608 : ℝ) := Real.log_nonneg (by norm_num)
  have hlog196_le : Real.log (196608 : ℝ) ≤ 18 := by linarith
  have hlogX_nonneg : 0 ≤ Real.log (X : ℝ) := by
    apply Real.log_nonneg
    have : 1 ≤ X := by omega
    exact_mod_cast this
  have hX_cast : (X : ℝ) = 262144 * (R : ℝ) := by simp [X]
  have hGood_X : (X : ℝ) / 2 - 1537 * Real.sqrt (X : ℝ) ≤ (262144 : ℝ) * (Good.card : ℝ) := by
    nlinarith
  have hBad_X : (262144 : ℝ) * (Bad.card : ℝ) ≤ 513 * Real.sqrt (X : ℝ) := by
    nlinarith
  nlinarith

/-! ### Prime-sum identity for `latT` -/

private noncomputable def gval (π z : GaussianInt) (M : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 M).filter (fun j => π ^ j ∣ z)).card

private lemma norm_pow_natAbs (π : GaussianInt) (j : ℕ) : (π ^ j).norm.natAbs = π.norm.natAbs ^ j := by
  induction j with
  | zero => simp [gaussian_norm_eq]
  | succ k ih =>
    rw [pow_succ, Zsqrtd.norm_mul, Int.natAbs_mul, ih, pow_succ]

private lemma prime_norm_ge_two {π : GaussianInt} (hπ : Prime π) : 2 ≤ π.norm.natAbs := by
  have hpos : 0 < π.norm := gaussian_norm_pos hπ.ne_zero
  have hne1 : π.norm ≠ 1 := fun h => hπ.not_isUnit ((Zsqrtd.norm_eq_one_iff' (d := -1) (by norm_num) π).1 h)
  omega

private lemma not_pow_dvd_of_gt_log {π z : GaussianInt} {M : ℕ} (hπ : Prime π) (hz : z ≠ 0)
    (hlt : z.norm.natAbs < 2 ^ (M + 1)) {j : ℕ} (hj : M < j) : ¬ π ^ j ∣ z := by
  rintro ⟨c, hc⟩
  have hc0 : c ≠ 0 := by intro h; subst h; simp at hc; exact hz hc
  have hcn : 1 ≤ c.norm.natAbs := by have := gaussian_norm_pos hc0; omega
  have hzn : z.norm.natAbs = π.norm.natAbs ^ j * c.norm.natAbs := by
    rw [hc, Zsqrtd.norm_mul, Int.natAbs_mul, norm_pow_natAbs]
  have h2 : 2 ^ (M + 1) ≤ π.norm.natAbs ^ j := by
    calc 2 ^ (M + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ π.norm.natAbs ^ j := Nat.pow_le_pow_left (prime_norm_ge_two hπ) j
  have h3 : π.norm.natAbs ^ j ≤ z.norm.natAbs := by
    rw [hzn]; exact Nat.le_mul_of_pos_right _ hcn
  omega

private lemma exists_exact_pow_dvd {π z : GaussianInt} {M : ℕ} (hπ : Prime π) (hz : z ≠ 0)
    (hlt : z.norm.natAbs < 2 ^ (M + 1)) :
    ∃ e ≤ M, π ^ e ∣ z ∧ ¬ π ^ (e + 1) ∣ z := by
  classical
  have hex : ∃ j, ¬ π ^ (j + 1) ∣ z := ⟨M, not_pow_dvd_of_gt_log hπ hz hlt (Nat.lt_succ_self M)⟩
  let e := Nat.find hex
  have hnd : ¬ π ^ (e + 1) ∣ z := Nat.find_spec hex
  have heM : e ≤ M := Nat.find_min' hex (not_pow_dvd_of_gt_log hπ hz hlt (Nat.lt_succ_self M))
  have hd : π ^ e ∣ z := by
    cases h : e with
    | zero => simp
    | succ k =>
      have hmin := Nat.find_min hex (show k < e by omega)
      push Not at hmin
      exact hmin
  exact ⟨e, heM, hd, hnd⟩

private lemma gval_eq_of_exact {π z : GaussianInt} {M e : ℕ} (heM : e ≤ M)
    (hd : π ^ e ∣ z) (hnd : ¬ π ^ (e + 1) ∣ z) : gval π z M = e := by
  classical
  have hfilt : (Finset.Icc 1 M).filter (fun j => π ^ j ∣ z) = Finset.Icc 1 e := by
    ext j
    simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨hj1, _⟩, hjd⟩
      refine ⟨hj1, ?_⟩
      by_contra hgt; push Not at hgt
      exact hnd (dvd_trans (pow_dvd_pow π (by omega)) hjd)
    · rintro ⟨hj1, hje⟩
      exact ⟨⟨hj1, le_trans hje heM⟩, dvd_trans (pow_dvd_pow π hje) hd⟩
  simp [gval, hfilt]

private lemma fac_two_norm {z : GaussianInt} {M : ℕ} (hz : z ≠ 0)
    (hlt : z.norm.natAbs < 2 ^ (M + 1)) :
    z.norm.natAbs.factorization 2 = gval (⟨1, 1⟩ : GaussianInt) z M := by
  let π : GaussianInt := ⟨1, 1⟩
  have hπ : Prime π := gaussian_prime_one_add_I
  have hπn : π.norm.natAbs = 2 := by simp [π, gaussian_norm_eq]
  obtain ⟨e, heM, ⟨w, hw⟩, hnd⟩ := exists_exact_pow_dvd hπ hz hlt
  rw [gval_eq_of_exact heM ⟨w, hw⟩ hnd]
  have hw0 : w ≠ 0 := by intro h; subst h; simp at hw; exact hz hw
  have hwn_pos : 0 < w.norm.natAbs := by have := gaussian_norm_pos hw0; omega
  have hzn : z.norm.natAbs = 2 ^ e * w.norm.natAbs := by
    rw [hw, Zsqrtd.norm_mul, Int.natAbs_mul, norm_pow_natAbs, hπn]
  have h2nd : ¬ 2 ∣ w.norm.natAbs := by
    intro h2
    have h2z : (2 : ℤ) ∣ w.re * w.re + w.im * w.im := by
      have : w.norm = (w.norm.natAbs : ℤ) := (Int.natAbs_of_nonneg (le_of_lt (gaussian_norm_pos hw0))).symm
      rw [← gaussian_norm_eq, this]; exact_mod_cast h2
    have hpar : (w.re + w.im) % 2 = 0 ∧ (w.im - w.re) % 2 = 0 := by
      obtain ⟨k, hk⟩ := h2z
      have h1 : w.re % 2 = 0 ∨ w.re % 2 = 1 := by omega
      have h2' : w.im % 2 = 0 ∨ w.im % 2 = 1 := by omega
      have hmod := congr_arg (· % 2) hk
      rw [Int.add_emod, Int.mul_emod w.re, Int.mul_emod w.im] at hmod
      rcases h1 with h1 | h1 <;> rcases h2' with h2' | h2' <;> simp [h1, h2'] at hmod <;> omega
    have hdvd : π ∣ w := by
      refine ⟨⟨(w.re + w.im) / 2, (w.im - w.re) / 2⟩, ?_⟩
      ext <;> simp [π] <;> omega
    rcases hdvd with ⟨t, ht⟩
    exact hnd ⟨t, by rw [hw, ht, pow_succ]; ring⟩
  rw [hzn, Nat.factorization_mul (pow_ne_zero e (by norm_num)) (Nat.ne_of_gt hwn_pos),
      Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd h2nd, add_zero]

private lemma fac_three_norm {z : GaussianInt} {M q : ℕ} (hz : z ≠ 0)
    (hlt : z.norm.natAbs < 2 ^ (M + 1)) (hq : q.Prime) (hq3 : q % 4 = 3) :
    z.norm.natAbs.factorization q = 2 * gval (q : GaussianInt) z M := by
  have hπ : Prime (q : GaussianInt) := gaussian_prime_of_mod_four_eq_three hq hq3
  have hπn : (q : GaussianInt).norm.natAbs = q * q := by
    have : (q : GaussianInt).norm = (q : ℤ) * q := by simp [gaussian_norm_eq]
    rw [this]; exact_mod_cast Int.natAbs_natCast (q * q)
  obtain ⟨e, heM, ⟨w, hw⟩, hnd⟩ := exists_exact_pow_dvd hπ hz hlt
  rw [gval_eq_of_exact heM ⟨w, hw⟩ hnd]
  have hw0 : w ≠ 0 := by intro h; subst h; simp at hw; exact hz hw
  have hwn_pos : 0 < w.norm.natAbs := by have := gaussian_norm_pos hw0; omega
  have hzn : z.norm.natAbs = q ^ (2 * e) * w.norm.natAbs := by
    rw [hw, Zsqrtd.norm_mul, Int.natAbs_mul, norm_pow_natAbs, hπn]
    congr 1; rw [← sq, ← pow_mul]
  have hqnd : ¬ q ∣ w.norm.natAbs := by
    intro hqd
    have hqz : ((q : ℕ) : ℤ) ∣ w.norm := by
      have : w.norm = (w.norm.natAbs : ℤ) := (Int.natAbs_of_nonneg (le_of_lt (gaussian_norm_pos hw0))).symm
      rw [this]; exact_mod_cast hqd
    rcases hqz with ⟨k, hk⟩
    have hq_dvd_prod : (q : GaussianInt) ∣ w * gconj w := by
      refine ⟨(k : GaussianInt), ?_⟩
      rw [mul_gconj_eq_norm, hk, Int.cast_mul, Int.cast_natCast]
    rcases hπ.dvd_or_dvd hq_dvd_prod with hdw | hdw'
    · rcases hdw with ⟨t, ht⟩
      exact hnd ⟨t, by rw [hw, ht, pow_succ]; ring⟩
    · rw [dvd_gconj_iff, gconj_natCast] at hdw'
      rcases hdw' with ⟨t, ht⟩
      exact hnd ⟨t, by rw [hw, ht, pow_succ]; ring⟩
  rw [hzn, Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) (Nat.ne_of_gt hwn_pos),
      Finsupp.add_apply, Nat.Prime.factorization_pow hq, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hqnd, add_zero]

private lemma fac_one_norm {z : GaussianInt} {M q : ℕ} {π₁ π₂ : GaussianInt} (hz : z ≠ 0)
    (hlt : z.norm.natAbs < 2 ^ (M + 1)) (hq : q.Prime)
    (hpr1 : Prime π₁) (hpr2 : Prime π₂) (hcop : IsCoprime π₁ π₂)
    (hn1 : π₁.norm = (q : ℤ)) (hn2 : π₂.norm = (q : ℤ))
    (hmul : π₁ * π₂ = (q : GaussianInt)) (hconj : gconj π₁ = π₂) :
    z.norm.natAbs.factorization q = gval π₁ z M + gval π₂ z M := by
  obtain ⟨e₁, he₁M, hd₁, hnd₁⟩ := exists_exact_pow_dvd hpr1 hz hlt
  obtain ⟨e₂, he₂M, hd₂, hnd₂⟩ := exists_exact_pow_dvd hpr2 hz hlt
  rw [gval_eq_of_exact he₁M hd₁ hnd₁, gval_eq_of_exact he₂M hd₂ hnd₂]
  have hcop_pow : IsCoprime (π₁ ^ e₁) (π₂ ^ e₂) := hcop.pow_left.pow_right
  obtain ⟨w, hw⟩ := hcop_pow.mul_dvd hd₁ hd₂
  have hw0 : w ≠ 0 := by intro h; subst h; simp at hw; exact hz hw
  have hwn_pos : 0 < w.norm.natAbs := by have := gaussian_norm_pos hw0; omega
  have hπ1n : π₁.norm.natAbs = q := by rw [hn1]; exact Int.natAbs_natCast q
  have hπ2n : π₂.norm.natAbs = q := by rw [hn2]; exact Int.natAbs_natCast q
  have hzn : z.norm.natAbs = q ^ (e₁ + e₂) * w.norm.natAbs := by
    rw [hw, Zsqrtd.norm_mul, Zsqrtd.norm_mul, Int.natAbs_mul, Int.natAbs_mul,
        norm_pow_natAbs, norm_pow_natAbs, hπ1n, hπ2n, pow_add]
  have hqnd : ¬ q ∣ w.norm.natAbs := by
    intro hqd
    have hqz : ((q : ℕ) : ℤ) ∣ w.norm := by
      have : w.norm = (w.norm.natAbs : ℤ) := (Int.natAbs_of_nonneg (le_of_lt (gaussian_norm_pos hw0))).symm
      rw [this]; exact_mod_cast hqd
    rcases hqz with ⟨k, hk⟩
    have h1_dvd_prod : π₁ ∣ w * gconj w := by
      refine ⟨π₂ * (k : GaussianInt), ?_⟩
      rw [mul_gconj_eq_norm, hk, Int.cast_mul, Int.cast_natCast, ← hmul]; ring
    rcases hpr1.dvd_or_dvd h1_dvd_prod with hdw | hdw'
    · rcases hdw with ⟨t, ht⟩
      exact hnd₁ ⟨π₂ ^ e₂ * t, by rw [hw, ht, pow_succ]; ring⟩
    · rw [dvd_gconj_iff, hconj] at hdw'
      rcases hdw' with ⟨t, ht⟩
      exact hnd₂ ⟨π₁ ^ e₁ * t, by rw [hw, ht, pow_succ]; ring⟩
  rw [hzn, Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) (Nat.ne_of_gt hwn_pos),
      Finsupp.add_apply, Nat.Prime.factorization_pow hq, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hqnd, add_zero]

private lemma card_latS_dvd_pow (N j : ℕ) {π : GaussianInt} (hπ : π ≠ 0) :
    letI := Classical.decPred (fun p : ℕ × ℕ => π ^ j ∣ (⟨(p.1 : ℤ), (p.2 : ℤ)⟩ : GaussianInt))
    ((latS N).filter (fun p => π ^ j ∣ (⟨(p.1 : ℤ), (p.2 : ℤ)⟩ : GaussianInt))).card =
      latL (N / π.norm.natAbs ^ j) := by
  classical
  let α : GaussianInt := π ^ j
  have hα : α ≠ 0 := pow_ne_zero j hπ
  have hαn_pos : 0 < α.norm := gaussian_norm_pos hα
  have hαn : α.norm = ((π.norm.natAbs ^ j : ℕ) : ℤ) := by
    have : α.norm = (α.norm.natAbs : ℤ) := (Int.natAbs_of_nonneg (le_of_lt hαn_pos)).symm
    rw [this, norm_pow_natAbs]
  have hDpos : 0 < π.norm.natAbs ^ j := by
    have := gaussian_norm_pos hπ
    exact pow_pos (by omega) j
  symm
  refine Finset.card_bij
    (fun q _ => ((firstQuad (α * ⟨(q.1 : ℤ), (q.2 : ℤ)⟩)).re.toNat,
                 (firstQuad (α * ⟨(q.1 : ℤ), (q.2 : ℤ)⟩)).im.toNat))
    ?_ ?_ ?_
  · intro q hq
    rw [mem_latS_iff] at hq
    have hq_ne : (⟨(q.1 : ℤ), (q.2 : ℤ)⟩ : GaussianInt) ≠ 0 := by
      intro h; have := congr_arg Zsqrtd.re h; simp at this; omega
    have hw_ne : α * ⟨(q.1 : ℤ), (q.2 : ℤ)⟩ ≠ 0 := mul_ne_zero hα hq_ne
    let z := firstQuad (α * ⟨(q.1 : ℤ), (q.2 : ℤ)⟩)
    have hzfq : IsFirstQuad z := firstQuad_isFirstQuad hw_ne
    rcases hzfq with ⟨hz1, hz2⟩
    have hz_eq : (⟨(z.re.toNat : ℤ), (z.im.toNat : ℤ)⟩ : GaussianInt) = z := by
      ext
      · simp [Int.toNat_of_nonneg (le_of_lt hz1)]
      · simp [Int.toNat_of_nonneg hz2]
    have hq_norm : (⟨(q.1 : ℤ), (q.2 : ℤ)⟩ : GaussianInt).norm = ((q.1 * q.1 + q.2 * q.2 : ℕ) : ℤ) := by
      simp [gaussian_norm_eq]
    have hzn : z.norm = ((π.norm.natAbs ^ j * (q.1 * q.1 + q.2 * q.2) : ℕ) : ℤ) := by
      rw [show z.norm = (α * ⟨(q.1 : ℤ), (q.2 : ℤ)⟩).norm from firstQuad_norm _,
          Zsqrtd.norm_mul, hαn, hq_norm]
      push_cast; ring
    have hzn_nat : z.re.toNat * z.re.toNat + z.im.toNat * z.im.toNat =
        π.norm.natAbs ^ j * (q.1 * q.1 + q.2 * q.2) := by
      have h1 : (⟨(z.re.toNat : ℤ), (z.im.toNat : ℤ)⟩ : GaussianInt).norm = z.norm := by rw [hz_eq]
      rw [gaussian_norm_eq, hzn] at h1
      simp only at h1
      exact_mod_cast h1
    simp only [mem_filter, mem_latS_iff]
    refine ⟨⟨by change 1 ≤ z.re.toNat; omega, ?_⟩, ?_⟩
    · rw [hzn_nat]
      exact le_trans (Nat.mul_le_mul_left _ hq.2) (Nat.mul_div_le N _)
    · rw [hz_eq]
      exact dvd_trans ⟨⟨(q.1 : ℤ), (q.2 : ℤ)⟩, rfl⟩ (firstQuad_associated _).dvd
  · intro q₁ hq₁ q₂ hq₂ heq
    rw [mem_latS_iff] at hq₁ hq₂
    have h1_ne : (⟨(q₁.1 : ℤ), (q₁.2 : ℤ)⟩ : GaussianInt) ≠ 0 := by
      intro h; have := congr_arg Zsqrtd.re h; simp at this; omega
    have h2_ne : (⟨(q₂.1 : ℤ), (q₂.2 : ℤ)⟩ : GaussianInt) ≠ 0 := by
      intro h; have := congr_arg Zsqrtd.re h; simp at this; omega
    obtain ⟨hfq1a, hfq1b⟩ := firstQuad_isFirstQuad (mul_ne_zero hα h1_ne)
    obtain ⟨hfq2a, hfq2b⟩ := firstQuad_isFirstQuad (mul_ne_zero hα h2_ne)
    simp only [Prod.mk.injEq] at heq
    have hz_eq : firstQuad (α * ⟨(q₁.1 : ℤ), (q₁.2 : ℤ)⟩) = firstQuad (α * ⟨(q₂.1 : ℤ), (q₂.2 : ℤ)⟩) := by
      ext <;> omega
    have hass : Associated (α * ⟨(q₁.1 : ℤ), (q₁.2 : ℤ)⟩) (α * ⟨(q₂.1 : ℤ), (q₂.2 : ℤ)⟩) := by
      have ha1 := firstQuad_associated (α * ⟨(q₁.1 : ℤ), (q₁.2 : ℤ)⟩)
      have ha2 := firstQuad_associated (α * ⟨(q₂.1 : ℤ), (q₂.2 : ℤ)⟩)
      rw [hz_eq] at ha1
      exact ha1.trans ha2.symm
    obtain ⟨u, hu⟩ := hass
    have hu' : (⟨(q₁.1 : ℤ), (q₁.2 : ℤ)⟩ : GaussianInt) * (u : GaussianInt) = ⟨(q₂.1 : ℤ), (q₂.2 : ℤ)⟩ := by
      apply mul_left_cancel₀ hα
      rw [← mul_assoc]; exact hu
    have hfq_q1 : IsFirstQuad (⟨(q₁.1 : ℤ), (q₁.2 : ℤ)⟩ : GaussianInt) := ⟨by simp; omega, by simp⟩
    have hfq_q2 : IsFirstQuad (⟨(q₂.1 : ℤ), (q₂.2 : ℤ)⟩ : GaussianInt) := ⟨by simp; omega, by simp⟩
    have hq_eq : (⟨(q₁.1 : ℤ), (q₁.2 : ℤ)⟩ : GaussianInt) = ⟨(q₂.1 : ℤ), (q₂.2 : ℤ)⟩ :=
      eq_of_associated_of_isFirstQuad hfq_q1 hfq_q2 ⟨u, hu'⟩
    have hre := congr_arg Zsqrtd.re hq_eq
    have him := congr_arg Zsqrtd.im hq_eq
    simp only at hre him
    ext <;> omega
  · intro p hp
    simp only [mem_filter, mem_latS_iff] at hp
    rcases hp.2 with ⟨t, ht⟩
    have hp_ne : (⟨(p.1 : ℤ), (p.2 : ℤ)⟩ : GaussianInt) ≠ 0 := by
      intro h; have := congr_arg Zsqrtd.re h; simp at this; omega
    have ht_ne : t ≠ 0 := by intro h; subst h; simp at ht; exact hp_ne ht
    let t' := firstQuad t
    have ht'fq : IsFirstQuad t' := firstQuad_isFirstQuad ht_ne
    rcases ht'fq with ⟨ht'1, ht'2⟩
    let q : ℕ × ℕ := (t'.re.toNat, t'.im.toNat)
    have hq_eq : (⟨(q.1 : ℤ), (q.2 : ℤ)⟩ : GaussianInt) = t' := by
      ext
      · simp [q, Int.toNat_of_nonneg (le_of_lt ht'1)]
      · simp [q, Int.toNat_of_nonneg ht'2]
    have hq_mem : q ∈ latS (N / π.norm.natAbs ^ j) := by
      rw [mem_latS_iff]
      refine ⟨by simp [q]; omega, ?_⟩
      rw [Nat.le_div_iff_mul_le hDpos]
      have hq_norm : (⟨(q.1 : ℤ), (q.2 : ℤ)⟩ : GaussianInt).norm = ((q.1 * q.1 + q.2 * q.2 : ℕ) : ℤ) := by
        simp [gaussian_norm_eq]
      have hp_norm : (⟨(p.1 : ℤ), (p.2 : ℤ)⟩ : GaussianInt).norm = ((p.1 * p.1 + p.2 * p.2 : ℕ) : ℤ) := by
        simp [gaussian_norm_eq]
      have h1 : (α * t').norm = (⟨(p.1 : ℤ), (p.2 : ℤ)⟩ : GaussianInt).norm := by
        rw [Zsqrtd.norm_mul, firstQuad_norm, ← Zsqrtd.norm_mul, ← ht]
      rw [Zsqrtd.norm_mul, hαn, ← hq_eq, hq_norm, hp_norm] at h1
      have hn' : π.norm.natAbs ^ j * (q.1 * q.1 + q.2 * q.2) = p.1 * p.1 + p.2 * p.2 := by
        exact_mod_cast h1
      nlinarith [hp.1.2]
    refine ⟨q, hq_mem, ?_⟩
    have hass : Associated (firstQuad (α * ⟨(q.1 : ℤ), (q.2 : ℤ)⟩)) ⟨(p.1 : ℤ), (p.2 : ℤ)⟩ := by
      have ha1 := (firstQuad_associated (α * ⟨(q.1 : ℤ), (q.2 : ℤ)⟩)).symm
      have ha2 : Associated (α * ⟨(q.1 : ℤ), (q.2 : ℤ)⟩) ⟨(p.1 : ℤ), (p.2 : ℤ)⟩ := by
        rw [hq_eq, ht]
        exact (firstQuad_associated t).symm.mul_left α
      exact ha1.trans ha2
    have hq_ne' : (⟨(q.1 : ℤ), (q.2 : ℤ)⟩ : GaussianInt) ≠ 0 := by
      rw [hq_eq]; intro h; have := congr_arg Zsqrtd.re h; simp at this; omega
    have hfq : IsFirstQuad (firstQuad (α * ⟨(q.1 : ℤ), (q.2 : ℤ)⟩)) :=
      firstQuad_isFirstQuad (mul_ne_zero hα hq_ne')
    have hfq_p : IsFirstQuad (⟨(p.1 : ℤ), (p.2 : ℤ)⟩ : GaussianInt) := ⟨by simp; omega, by simp⟩
    have heq := eq_of_associated_of_isFirstQuad hfq hfq_p hass
    have hre := congr_arg Zsqrtd.re heq
    have him := congr_arg Zsqrtd.im heq
    simp only at hre him
    ext <;> omega

private lemma latT_eq_prime_sum {N X : ℕ} (hNX : N ≤ X) (hX : 2 ≤ X) :
    let M := Nat.log 2 X
    let P := (Finset.range (X + 1)).filter Nat.Prime
    latT N =
      (∑ j ∈ Finset.Icc 1 M, (latL (N / 2 ^ j) : ℝ)) * Real.log 2 +
      ∑ q ∈ P.filter (fun q => q % 4 = 1),
        (2 * ∑ j ∈ Finset.Icc 1 M, (latL (N / q ^ j) : ℝ)) * Real.log (q : ℝ) +
      ∑ q ∈ P.filter (fun q => q % 4 = 3),
        (2 * ∑ j ∈ Finset.Icc 1 M, (latL (N / (q ^ 2) ^ j) : ℝ)) * Real.log (q : ℝ) := by
  classical
  intro M P
  have hlog_n : ∀ p ∈ latS N,
      Real.log ((p.1 * p.1 + p.2 * p.2 : ℕ) : ℝ) =
        ∑ q ∈ P, (((p.1 * p.1 + p.2 * p.2).factorization q : ℕ) : ℝ) * Real.log (q : ℝ) := by
    intro p hp
    rw [mem_latS_iff] at hp
    have hn0 : p.1 * p.1 + p.2 * p.2 ≠ 0 := by nlinarith
    set n := p.1 * p.1 + p.2 * p.2
    have hprod := Nat.prod_factorization_pow_eq_self hn0
    rw [Finsupp.prod, Nat.support_factorization] at hprod
    have hsub : n.primeFactors ⊆ P := by
      intro q hq
      simp only [P, mem_filter, mem_range]
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hqle : q ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.dvd_of_mem_primeFactors hq)
      exact ⟨by omega, hqp⟩
    have hlog1 : Real.log (n : ℝ) = ∑ q ∈ n.primeFactors,
        ((n.factorization q : ℕ) : ℝ) * Real.log (q : ℝ) := by
      conv_lhs => rw [← hprod]
      rw [Nat.cast_prod, Real.log_prod (fun q hq => by
        have hqp := Nat.prime_of_mem_primeFactors hq
        exact_mod_cast pow_ne_zero _ hqp.ne_zero)]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Nat.cast_pow, Real.log_pow]
    rw [hlog1]
    refine Finset.sum_subset hsub fun q _ hq => ?_
    have h0 : n.factorization q = 0 :=
      Finsupp.notMem_support_iff.1 (by simpa [Nat.support_factorization] using hq)
    simp [h0]
  have hswap : latT N =
      ∑ q ∈ P, (∑ p ∈ latS N, (((p.1 * p.1 + p.2 * p.2).factorization q : ℕ) : ℝ)) * Real.log (q : ℝ) := by
    unfold latT
    rw [Finset.sum_congr rfl hlog_n, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_mul]
  -- Partition P into {2}, P1 (q % 4 = 1), P3 (q % 4 = 3)
  let P1 := P.filter (fun q => q % 4 = 1)
  let P3 := P.filter (fun q => q % 4 = 3)
  have hP_eq : P = insert 2 (P1 ∪ P3) := by
    ext q
    simp only [P, P1, P3, mem_insert, mem_union, mem_filter, mem_range]
    constructor
    · rintro ⟨hq1, hqp⟩
      rcases hqp.eq_two_or_odd with rfl | hodd
      · exact Or.inl rfl
      · right
        have : q % 4 = 1 ∨ q % 4 = 3 := by omega
        rcases this with h | h
        · exact Or.inl ⟨⟨hq1, hqp⟩, h⟩
        · exact Or.inr ⟨⟨hq1, hqp⟩, h⟩
    · rintro (rfl | ⟨⟨hq1, hqp⟩, _⟩ | ⟨⟨hq1, hqp⟩, _⟩)
      · exact ⟨by omega, Nat.prime_two⟩
      · exact ⟨hq1, hqp⟩
      · exact ⟨hq1, hqp⟩
  have h2not : 2 ∉ P1 ∪ P3 := by simp [P1, P3]
  have hdisj : Disjoint P1 P3 := by
    rw [Finset.disjoint_left]
    intro q h1 h3
    simp only [P1, P3, mem_filter] at h1 h3
    omega
  -- Helper for swapping sum over latS N and gval
  have hsum_gval : ∀ (π : GaussianInt), π ≠ 0 →
      (∑ p ∈ latS N, (gval π ⟨(p.1 : ℤ), (p.2 : ℤ)⟩ M : ℝ)) =
      ∑ j ∈ Finset.Icc 1 M, (latL (N / π.norm.natAbs ^ j) : ℝ) := by
    intro π hπ
    have h1 : ∀ p ∈ latS N, (gval π ⟨(p.1 : ℤ), (p.2 : ℤ)⟩ M : ℝ) =
        ∑ j ∈ Finset.Icc 1 M, if π ^ j ∣ (⟨(p.1 : ℤ), (p.2 : ℤ)⟩ : GaussianInt) then (1 : ℝ) else 0 := by
      intro p _
      simp [gval, Finset.sum_boole]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Finset.sum_boole]
    exact_mod_cast card_latS_dvd_pow N j hπ
  have hnorm_p : ∀ p ∈ latS N, (⟨(p.1 : ℤ), (p.2 : ℤ)⟩ : GaussianInt).norm.natAbs = p.1 * p.1 + p.2 * p.2 := by
    intro p _
    have h : (⟨(p.1 : ℤ), (p.2 : ℤ)⟩ : GaussianInt).norm = ((p.1 * p.1 + p.2 * p.2 : ℕ) : ℤ) := by
      simp [gaussian_norm_eq]
    rw [h]; exact Int.natAbs_natCast _
  have hlt_p : ∀ p ∈ latS N, (⟨(p.1 : ℤ), (p.2 : ℤ)⟩ : GaussianInt).norm.natAbs < 2 ^ (M + 1) := by
    intro p hp
    rw [hnorm_p p hp]
    rw [mem_latS_iff] at hp
    exact lt_of_le_of_lt (le_trans hp.2 hNX) (Nat.lt_pow_succ_log_self (by norm_num) X)
  have hne_p : ∀ p ∈ latS N, (⟨(p.1 : ℤ), (p.2 : ℤ)⟩ : GaussianInt) ≠ 0 := by
    intro p hp h
    rw [mem_latS_iff] at hp
    have := congr_arg Zsqrtd.re h; simp at this; omega
  -- Evaluate q = 2 term
  have hT2 : (∑ p ∈ latS N, (((p.1 * p.1 + p.2 * p.2).factorization 2 : ℕ) : ℝ)) =
      ∑ j ∈ Finset.Icc 1 M, (latL (N / 2 ^ j) : ℝ) := by
    have hcongr : ∀ p ∈ latS N,
        (((p.1 * p.1 + p.2 * p.2).factorization 2 : ℕ) : ℝ) =
        (gval (⟨1, 1⟩ : GaussianInt) ⟨(p.1 : ℤ), (p.2 : ℤ)⟩ M : ℝ) := by
      intro p hp
      rw [← hnorm_p p hp, fac_two_norm (hne_p p hp) (hlt_p p hp)]
    rw [Finset.sum_congr rfl hcongr, hsum_gval ⟨1, 1⟩ gaussian_prime_one_add_I.ne_zero]
    have h2n : (⟨1, 1⟩ : GaussianInt).norm.natAbs = 2 := by simp [gaussian_norm_eq]
    simp only [h2n]
  -- Evaluate P1 terms
  have hT1 : ∑ q ∈ P1, (∑ p ∈ latS N, (((p.1 * p.1 + p.2 * p.2).factorization q : ℕ) : ℝ)) * Real.log (q : ℝ) =
      ∑ q ∈ P1, (2 * ∑ j ∈ Finset.Icc 1 M, (latL (N / q ^ j) : ℝ)) * Real.log (q : ℝ) := by
    refine Finset.sum_congr rfl fun q hq => ?_
    simp only [P1, P, mem_filter, mem_range] at hq
    obtain ⟨π₁, π₂, hpr1, hpr2, hcop, hn1, hn2, hmul, hconj⟩ :=
      gaussian_split_of_mod_four_eq_one hq.1.2 hq.2
    have hcongr : ∀ p ∈ latS N,
        (((p.1 * p.1 + p.2 * p.2).factorization q : ℕ) : ℝ) =
        (gval π₁ ⟨(p.1 : ℤ), (p.2 : ℤ)⟩ M : ℝ) + (gval π₂ ⟨(p.1 : ℤ), (p.2 : ℤ)⟩ M : ℝ) := by
      intro p hp
      rw [← hnorm_p p hp, fac_one_norm (hne_p p hp) (hlt_p p hp) hq.1.2 hpr1 hpr2 hcop hn1 hn2 hmul hconj]
      push_cast; rfl
    rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib,
        hsum_gval π₁ hpr1.ne_zero, hsum_gval π₂ hpr2.ne_zero]
    have h1n : π₁.norm.natAbs = q := by rw [hn1]; exact Int.natAbs_natCast q
    have h2n : π₂.norm.natAbs = q := by rw [hn2]; exact Int.natAbs_natCast q
    rw [h1n, h2n, two_mul]
  -- Evaluate P3 terms
  have hT3 : ∑ q ∈ P3, (∑ p ∈ latS N, (((p.1 * p.1 + p.2 * p.2).factorization q : ℕ) : ℝ)) * Real.log (q : ℝ) =
      ∑ q ∈ P3, (2 * ∑ j ∈ Finset.Icc 1 M, (latL (N / (q ^ 2) ^ j) : ℝ)) * Real.log (q : ℝ) := by
    refine Finset.sum_congr rfl fun q hq => ?_
    simp only [P3, P, mem_filter, mem_range] at hq
    have hπ : Prime (q : GaussianInt) := gaussian_prime_of_mod_four_eq_three hq.1.2 hq.2
    have hcongr : ∀ p ∈ latS N,
        (((p.1 * p.1 + p.2 * p.2).factorization q : ℕ) : ℝ) =
        2 * (gval (q : GaussianInt) ⟨(p.1 : ℤ), (p.2 : ℤ)⟩ M : ℝ) := by
      intro p hp
      rw [← hnorm_p p hp, fac_three_norm (hne_p p hp) (hlt_p p hp) hq.1.2 hq.2]
      push_cast; rfl
    rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum, hsum_gval (q : GaussianInt) hπ.ne_zero]
    have hqn : (q : GaussianInt).norm.natAbs = q ^ 2 := by
      have : (q : GaussianInt).norm = ((q ^ 2 : ℕ) : ℤ) := by
        simp [gaussian_norm_eq, sq]
      rw [this]; exact Int.natAbs_natCast _
    rw [hqn]
  calc latT N
      = ∑ q ∈ P, (∑ p ∈ latS N, (((p.1 * p.1 + p.2 * p.2).factorization q : ℕ) : ℝ)) * Real.log (q : ℝ) := hswap
    _ = (∑ p ∈ latS N, (((p.1 * p.1 + p.2 * p.2).factorization 2 : ℕ) : ℝ)) * Real.log ((2 : ℕ) : ℝ) +
        (∑ q ∈ P1, (∑ p ∈ latS N, (((p.1 * p.1 + p.2 * p.2).factorization q : ℕ) : ℝ)) * Real.log (q : ℝ)) +
        (∑ q ∈ P3, (∑ p ∈ latS N, (((p.1 * p.1 + p.2 * p.2).factorization q : ℕ) : ℝ)) * Real.log (q : ℝ)) := by
          rw [hP_eq, Finset.sum_insert h2not, Finset.sum_union hdisj, ← add_assoc]
    _ = (∑ j ∈ Finset.Icc 1 M, (latL (N / 2 ^ j) : ℝ)) * Real.log 2 +
        ∑ q ∈ P1, (2 * ∑ j ∈ Finset.Icc 1 M, (latL (N / q ^ j) : ℝ)) * Real.log (q : ℝ) +
        ∑ q ∈ P3, (2 * ∑ j ∈ Finset.Icc 1 M, (latL (N / (q ^ 2) ^ j) : ℝ)) * Real.log (q : ℝ) := by
          rw [hT2, hT1, hT3]; norm_num

/-! ### Elementary Chebyshev & Harmonic Bounds -/

private lemma sum_log_primes_le (n : ℕ) :
    ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, Real.log (p : ℝ) ≤ (n : ℝ) * Real.log 4 := by
  have hprim : primorial n = ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p := rfl
  have hle : (primorial n : ℝ) ≤ (4 : ℝ) ^ n := by exact_mod_cast primorial_le_four_pow n
  have hpos : (0 : ℝ) < (primorial n : ℝ) := by exact_mod_cast primorial_pos n
  calc ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, Real.log (p : ℝ)
      = Real.log (∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (p : ℝ)) := by
        rw [Real.log_prod]
        intro p hp
        simp only [mem_filter] at hp
        exact_mod_cast hp.2.ne_zero
    _ = Real.log (primorial n : ℝ) := by rw [hprim, Nat.cast_prod]
    _ ≤ Real.log ((4 : ℝ) ^ n) := Real.log_le_log hpos hle
    _ = (n : ℝ) * Real.log 4 := Real.log_pow 4 n

private lemma sum_log_prime_div_sqrt {n : ℕ} (hn : 1 ≤ n) :
    ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, Real.log (p : ℝ) / Real.sqrt (p : ℝ) ≤
      4 * Real.log 2 * Real.sqrt (n : ℝ) := by
  let θ : ℕ → ℝ := fun k => ∑ p ∈ (Finset.range (k + 1)).filter Nat.Prime, Real.log (p : ℝ)
  -- Abel summation identity for n ≥ 1
  have habel : ∀ m, 1 ≤ m →
      ∑ p ∈ (Finset.range (m + 1)).filter Nat.Prime, Real.log (p : ℝ) / Real.sqrt (p : ℝ) =
        θ m / Real.sqrt (m : ℝ) +
        ∑ k ∈ Finset.Ico 1 m, θ k * (1 / Real.sqrt (k : ℝ) - 1 / Real.sqrt ((k + 1 : ℕ) : ℝ)) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      have hempty : (Finset.range 2).filter Nat.Prime = ∅ := by decide
      simp [θ, hempty]
    | succ k hk ih =>
      have hθ_step : θ (k + 1) - θ k =
          if (k + 1).Prime then Real.log ((k + 1 : ℕ) : ℝ) else 0 := by
        have h1 : θ (k + 1) = ∑ p ∈ (Finset.range (k + 1 + 1)).filter Nat.Prime, Real.log (p : ℝ) := rfl
        rw [h1, Finset.range_add_one, Finset.filter_insert]
        split_ifs with hp
        · rw [Finset.sum_insert (by simp)]; change Real.log ((k + 1 : ℕ) : ℝ) + θ k - θ k = _; ring
        · change θ k - θ k = 0; ring
      have hstep : ∑ p ∈ (Finset.range (k + 2)).filter Nat.Prime, Real.log (p : ℝ) / Real.sqrt (p : ℝ) =
          (∑ p ∈ (Finset.range (k + 1)).filter Nat.Prime, Real.log (p : ℝ) / Real.sqrt (p : ℝ)) +
          (θ (k + 1) - θ k) / Real.sqrt ((k + 1 : ℕ) : ℝ) := by
        rw [show k + 2 = (k + 1) + 1 from rfl, Finset.range_add_one, Finset.filter_insert, hθ_step]
        split_ifs with hp
        · rw [Finset.sum_insert (by simp)]; ring
        · simp
      rw [hstep, ih, Finset.sum_Ico_succ_top hk]
      ring
  rw [habel n hn]
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    have : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [this, Real.log_pow]; norm_num
  have hlog4_pos : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hterm1 : θ n / Real.sqrt (n : ℝ) ≤ Real.log 4 * Real.sqrt (n : ℝ) := by
    have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
    rw [div_le_iff₀ hsn]
    calc θ n ≤ (n : ℝ) * Real.log 4 := sum_log_primes_le n
      _ = Real.log 4 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by
          rw [Real.mul_self_sqrt (by positivity)]; ring
      _ = Real.log 4 * Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := by ring
  have hterm2 : ∑ k ∈ Finset.Ico 1 n, θ k * (1 / Real.sqrt (k : ℝ) - 1 / Real.sqrt ((k + 1 : ℕ) : ℝ)) ≤
      Real.log 4 * (Real.sqrt (n : ℝ) - 1) := by
    have htele : ∑ k ∈ Finset.Ico 1 n, (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) =
        Real.sqrt (n : ℝ) - 1 := by
      have := Finset.sum_Ico_sub (f := fun k => Real.sqrt (k : ℝ)) hn
      simpa using this
    rw [← htele, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    simp only [mem_Ico] at hk
    have hsk : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hk.1)
    have hsk1 : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
    have hdiff_nn : 0 ≤ 1 / Real.sqrt (k : ℝ) - 1 / Real.sqrt ((k + 1 : ℕ) : ℝ) := by
      rw [sub_nonneg]
      exact one_div_le_one_div_of_le hsk (Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k))
    have h1 : θ k * (1 / Real.sqrt (k : ℝ) - 1 / Real.sqrt ((k + 1 : ℕ) : ℝ)) ≤
        ((k : ℝ) * Real.log 4) * (1 / Real.sqrt (k : ℝ) - 1 / Real.sqrt ((k + 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_right (sum_log_primes_le k) hdiff_nn
    have h2 : (k : ℝ) * (1 / Real.sqrt (k : ℝ) - 1 / Real.sqrt ((k + 1 : ℕ) : ℝ)) ≤
        Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ) := by
      have hprod : 2 * (Real.sqrt (k : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ)) ≤ 2 * (k : ℝ) + 1 := by
        have hsq : (2 * (Real.sqrt (k : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ))) ^ 2 ≤ (2 * (k : ℝ) + 1) ^ 2 := by
          have hk1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
          calc (2 * (Real.sqrt (k : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ))) ^ 2
              = 4 * (Real.sqrt (k : ℝ) ^ 2 * Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2) := by ring
            _ = 4 * ((k : ℝ) * ((k : ℝ) + 1)) := by
                rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), hk1]
            _ ≤ (2 * (k : ℝ) + 1) ^ 2 := by nlinarith
        nlinarith [mul_pos hsk hsk1]
      have hsq_k : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt (by positivity)
      have hsq_k1 : Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by
        rw [Real.mul_self_sqrt (by positivity)]; push_cast; rfl
      have hmul : (k : ℝ) * (1 / Real.sqrt (k : ℝ) - 1 / Real.sqrt ((k + 1 : ℕ) : ℝ)) *
          Real.sqrt ((k + 1 : ℕ) : ℝ) ≤
          (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) * Real.sqrt ((k + 1 : ℕ) : ℝ) := by
        have hlhs : (k : ℝ) * (1 / Real.sqrt (k : ℝ) - 1 / Real.sqrt ((k + 1 : ℕ) : ℝ)) *
            Real.sqrt ((k + 1 : ℕ) : ℝ) =
            Real.sqrt (k : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) - (k : ℝ) := by
          field_simp [ne_of_gt hsk, ne_of_gt hsk1]
          nlinarith [hsq_k]
        rw [hlhs]
        nlinarith [hsq_k1, hprod]
      exact le_of_mul_le_mul_right hmul hsk1
    calc θ k * (1 / Real.sqrt (k : ℝ) - 1 / Real.sqrt ((k + 1 : ℕ) : ℝ))
        ≤ Real.log 4 * ((k : ℝ) * (1 / Real.sqrt (k : ℝ) - 1 / Real.sqrt ((k + 1 : ℕ) : ℝ))) := by
          linarith
      _ ≤ Real.log 4 * (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 hlog4_pos
  rw [hlog4] at hterm1 hterm2 hlog4_pos
  linarith

private lemma sum_inv_Icc_le {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ≤ Real.log (n : ℝ) + 1 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hlog_step : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤
        Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      rw [Real.log_div (ne_of_gt hk_pos) (ne_of_gt hk1_pos)] at h1
      have h2 : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp; ring
      linarith
    linarith

private lemma sum_inv_pow_le {q : ℕ} (hq : 2 ≤ q) (M : ℕ) :
    ∑ j ∈ Finset.Icc 1 M, (1 : ℝ) / (q : ℝ) ^ j ≤ 2 / (q : ℝ) := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have haux : ∀ m, (∑ j ∈ Finset.Icc 1 m, (1 : ℝ) / (q : ℝ) ^ j) +
      1 / ((q : ℝ) ^ m * ((q : ℝ) - 1)) = 1 / ((q : ℝ) - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hstep : (1 : ℝ) / (q : ℝ) ^ (k + 1) + 1 / ((q : ℝ) ^ (k + 1) * ((q : ℝ) - 1)) =
          1 / ((q : ℝ) ^ k * ((q : ℝ) - 1)) := by
        rw [pow_succ]
        field_simp [hq0, ne_of_gt hq1]
        ring
      linarith
  have hnn : 0 ≤ (1 : ℝ) / ((q : ℝ) ^ M * ((q : ℝ) - 1)) := by positivity
  have hle1 : ∑ j ∈ Finset.Icc 1 M, (1 : ℝ) / (q : ℝ) ^ j ≤ 1 / ((q : ℝ) - 1) := by
    linarith [haux M]
  have hle2 : 1 / ((q : ℝ) - 1) ≤ 2 / (q : ℝ) := by
    rw [div_le_div_iff₀ hq1 (by exact_mod_cast (by omega : 0 < q))]
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  exact le_trans hle1 hle2

private lemma sum_inv_two_pow_Icc2_le (M : ℕ) :
    ∑ j ∈ Finset.Icc 2 M, (1 : ℝ) / (2 : ℝ) ^ (j - 2) ≤ 2 := by
  by_cases hM : M = 0
  · subst hM; simp
  have hM1 : 1 ≤ M := by omega
  have haux : ∀ m, 1 ≤ m →
      ∑ j ∈ Finset.Icc 2 m, (1 : ℝ) / (2 : ℝ) ^ (j - 2) = 2 - 2 / (2 : ℝ) ^ (m - 1) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hIcc : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih]
      have hsub1 : k + 1 - 2 = k - 1 := by omega
      have hsub2 : k + 1 - 1 = (k - 1) + 1 := by omega
      rw [hsub1, hsub2, pow_succ]
      ring
  rw [haux M hM1]
  have : 0 ≤ 2 / (2 : ℝ) ^ (M - 1) := by positivity
  linarith

private lemma pow_ge_sq_two_pow {q j : ℕ} (hq : 4 ≤ q) (hj : 2 ≤ j) :
    (q * 2 ^ (j - 2)) ^ 2 ≤ q ^ j := by
  induction j, hj using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hsub : k + 1 - 2 = (k - 2) + 1 := by omega
    rw [hsub, pow_succ, pow_succ (2 : ℕ)]
    calc (q * (2 ^ (k - 2) * 2)) ^ 2
        = (q * 2 ^ (k - 2)) ^ 2 * 4 := by ring
      _ ≤ q ^ k * q := Nat.mul_le_mul ih hq

private noncomputable def latDelta (R D : ℕ) : ℝ :=
  (latL (262144 * R / D) : ℝ) - (262144 : ℝ) * (latL (R / D) : ℝ)

private lemma latDelta_le (R D : ℕ) (hD : 1 ≤ D) :
    latDelta R D ≤ 512 * (Real.sqrt (((262144 * R : ℕ) : ℝ) / (D : ℝ)) + 1) := by
  have hdiv : 262144 * R / D / 262144 = R / D := by
    rw [Nat.div_div_eq_div_mul, mul_comm D 262144]
    exact Nat.mul_div_mul_left R D (by norm_num)
  have hup := latL_sub_upper (262144 * R / D)
  rw [hdiv] at hup
  have hupR : (latL (262144 * R / D) : ℝ) ≤ (262144 : ℝ) * (latL (R / D) : ℝ) +
      512 * ((Nat.sqrt (262144 * R / D) : ℝ) + 1) := by exact_mod_cast hup
  have hsq : (Nat.sqrt (262144 * R / D) : ℝ) ≤ Real.sqrt (((262144 * R : ℕ) : ℝ) / (D : ℝ)) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have h1 : (Nat.sqrt (262144 * R / D) : ℝ) ^ 2 ≤ ((262144 * R / D : ℕ) : ℝ) := by
      exact_mod_cast (by simpa [sq] using Nat.sqrt_le (262144 * R / D) :
        (Nat.sqrt (262144 * R / D)) ^ 2 ≤ 262144 * R / D)
    have h2 : ((262144 * R / D : ℕ) : ℝ) ≤ ((262144 * R : ℕ) : ℝ) / (D : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast hD)]
      exact_mod_cast Nat.div_mul_le_self (262144 * R) D
    exact le_trans h1 h2
  dsimp only [latDelta]
  linarith

private lemma latDelta_eq_zero {R D : ℕ} (hD : 262144 * R < D) : latDelta R D = 0 := by
  have h1 : 262144 * R / D = 0 := Nat.div_eq_of_lt hD
  have h2 : R / D = 0 := Nat.div_eq_of_lt (by omega)
  simp [latDelta, h1, h2, latL_zero]

private lemma bound_Ps_common {X : ℕ} (hX : 3 ≤ X) :
    let M := Nat.log 2 X
    let Ps := (Finset.range (Nat.sqrt X + 1)).filter Nat.Prime
    ∑ q ∈ Ps, 1024 * (2 * Real.sqrt (X : ℝ) / (q : ℝ) + (M : ℝ)) * Real.log (q : ℝ) ≤
      2048 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) ^ 2 +
      4096 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
  intro M Ps
  have hXpos : 0 < X := by omega
  have hMlog2 : (M : ℝ) * Real.log 2 ≤ Real.log (X : ℝ) := by
    have h1 : ((2 ^ M : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : X ≠ 0)
    have h2 := Real.log_le_log (by positivity) h1
    rwa [Nat.cast_pow, Real.log_pow] at h2
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have hsplit : ∑ q ∈ Ps, 1024 * (2 * Real.sqrt (X : ℝ) / (q : ℝ) + (M : ℝ)) * Real.log (q : ℝ) =
      2048 * Real.sqrt (X : ℝ) * (∑ q ∈ Ps, Real.log (q : ℝ) / (q : ℝ)) +
      1024 * (M : ℝ) * (∑ q ∈ Ps, Real.log (q : ℝ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => by ring
  rw [hsplit]
  have hpart1 : ∑ q ∈ Ps, Real.log (q : ℝ) / (q : ℝ) ≤ Real.log (X : ℝ) * (Real.log (X : ℝ) + 1) := by
    have hsub : Ps ⊆ Finset.Icc 1 (Nat.sqrt X) := by
      intro q hq
      simp only [Ps, mem_filter, mem_range, mem_Icc] at hq ⊢
      exact ⟨hq.2.one_le, by omega⟩
    calc ∑ q ∈ Ps, Real.log (q : ℝ) / (q : ℝ)
        ≤ ∑ q ∈ Ps, Real.log (X : ℝ) * ((1 : ℝ) / (q : ℝ)) := by
          refine Finset.sum_le_sum fun q hq => ?_
          simp only [Ps, mem_filter, mem_range] at hq
          have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.2.pos
          have hqX : (q : ℝ) ≤ (X : ℝ) := by
            have : q ≤ Nat.sqrt X := by omega
            exact_mod_cast le_trans this (Nat.sqrt_le_self X)
          rw [mul_one_div]
          exact div_le_div_of_nonneg_right (Real.log_le_log hqpos hqX) (le_of_lt hqpos)
      _ = Real.log (X : ℝ) * ∑ q ∈ Ps, (1 : ℝ) / (q : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ Real.log (X : ℝ) * ∑ k ∈ Finset.Icc 1 (Nat.sqrt X), (1 : ℝ) / (k : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ hlogX_nn
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => by positivity
      _ ≤ Real.log (X : ℝ) * (Real.log (Nat.sqrt X : ℝ) + 1) := by
          refine mul_le_mul_of_nonneg_left ?_ hlogX_nn
          exact sum_inv_Icc_le (Nat.sqrt_pos.2 hXpos)
      _ ≤ Real.log (X : ℝ) * (Real.log (X : ℝ) + 1) := by
          refine mul_le_mul_of_nonneg_left ?_ hlogX_nn
          have h1 : (0 : ℝ) < (Nat.sqrt X : ℝ) := by exact_mod_cast Nat.sqrt_pos.2 hXpos
          have h2 : (Nat.sqrt X : ℝ) ≤ (X : ℝ) := by exact_mod_cast Nat.sqrt_le_self X
          linarith [Real.log_le_log h1 h2]
  have hpart2 : (M : ℝ) * (∑ q ∈ Ps, Real.log (q : ℝ)) ≤ 2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
    have h1 := sum_log_primes_le (Nat.sqrt X)
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      have : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [this, Real.log_pow]; norm_num
    have hsq : (Nat.sqrt X : ℝ) ≤ Real.sqrt (X : ℝ) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      exact_mod_cast (by simpa [sq] using Nat.sqrt_le X : (Nat.sqrt X) ^ 2 ≤ X)
    have h2 : (M : ℝ) * (∑ q ∈ Ps, Real.log (q : ℝ)) ≤ (M : ℝ) * ((Nat.sqrt X : ℝ) * (2 * Real.log 2)) := by
      rw [← hlog4]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : (M : ℝ) * ((Nat.sqrt X : ℝ) * (2 * Real.log 2)) =
        2 * (Nat.sqrt X : ℝ) * ((M : ℝ) * Real.log 2) := by ring
    nlinarith [Real.sqrt_nonneg (X : ℝ)]
  nlinarith [Real.sqrt_nonneg (X : ℝ)]

private lemma bound_P3_part {R : ℕ} (hR : 1 ≤ R) :
    let X := 262144 * R
    let M := Nat.log 2 X
    let P3 := ((Finset.range (X + 1)).filter Nat.Prime).filter (fun q => q % 4 = 3)
    ∑ q ∈ P3, (2 * ∑ j ∈ Finset.Icc 1 M, latDelta R ((q ^ 2) ^ j)) * Real.log (q : ℝ) ≤
      2048 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) ^ 2 +
      4096 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
  intro X M P3
  set Ps := (Finset.range (Nat.sqrt X + 1)).filter Nat.Prime
  have hfilt : ∑ q ∈ P3, (2 * ∑ j ∈ Finset.Icc 1 M, latDelta R ((q ^ 2) ^ j)) * Real.log (q : ℝ) =
      ∑ q ∈ P3.filter (fun q => q ≤ Nat.sqrt X),
        (2 * ∑ j ∈ Finset.Icc 1 M, latDelta R ((q ^ 2) ^ j)) * Real.log (q : ℝ) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun q hq hnot => ?_
    have hgt : Nat.sqrt X < q := by
      by_contra hle; exact hnot (mem_filter.2 ⟨hq, by omega⟩)
    have hXlt : X < q ^ 2 := by
      have := Nat.lt_succ_sqrt X
      have : Nat.sqrt X + 1 ≤ q := by omega
      nlinarith
    have hzero : ∑ j ∈ Finset.Icc 1 M, latDelta R ((q ^ 2) ^ j) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      simp only [mem_Icc] at hj
      apply latDelta_eq_zero
      calc X < q ^ 2 := hXlt
        _ = (q ^ 2) ^ 1 := (pow_one _).symm
        _ ≤ (q ^ 2) ^ j := Nat.pow_le_pow_right (by nlinarith) hj.1
    rw [hzero]; ring
  rw [hfilt]
  have hsub : P3.filter (fun q => q ≤ Nat.sqrt X) ⊆ Ps := by
    intro q hq
    simp only [P3, Ps, mem_filter, mem_range] at hq ⊢
    exact ⟨by omega, hq.1.1.2⟩
  calc ∑ q ∈ P3.filter (fun q => q ≤ Nat.sqrt X),
        (2 * ∑ j ∈ Finset.Icc 1 M, latDelta R ((q ^ 2) ^ j)) * Real.log (q : ℝ)
      ≤ ∑ q ∈ P3.filter (fun q => q ≤ Nat.sqrt X),
          1024 * (2 * Real.sqrt (X : ℝ) / (q : ℝ) + (M : ℝ)) * Real.log (q : ℝ) := by
        refine Finset.sum_le_sum fun q hq => ?_
        simp only [P3, mem_filter, mem_range] at hq
        have hqp := hq.1.1.2
        have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hqp.one_le)
        have hinner : ∑ j ∈ Finset.Icc 1 M, latDelta R ((q ^ 2) ^ j) ≤
            512 * (2 * Real.sqrt (X : ℝ) / (q : ℝ) + (M : ℝ)) := by
          calc ∑ j ∈ Finset.Icc 1 M, latDelta R ((q ^ 2) ^ j)
              ≤ ∑ j ∈ Finset.Icc 1 M, 512 * (Real.sqrt (X : ℝ) * (1 / (q : ℝ) ^ j) + 1) := by
                refine Finset.sum_le_sum fun j _ => ?_
                have h1 := latDelta_le R ((q ^ 2) ^ j) (pow_pos (pow_pos hqp.pos 2) j)
                have hsq : Real.sqrt ((X : ℝ) / (((q ^ 2) ^ j : ℕ) : ℝ)) =
                    Real.sqrt (X : ℝ) * (1 / (q : ℝ) ^ j) := by
                  have hcast : (((q ^ 2) ^ j : ℕ) : ℝ) = ((q : ℝ) ^ j) ^ 2 := by
                    push_cast; rw [← pow_mul, ← pow_mul, mul_comm]
                  rw [hcast, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity), mul_one_div]
                linarith
            _ = 512 * (Real.sqrt (X : ℝ) * (∑ j ∈ Finset.Icc 1 M, (1 : ℝ) / (q : ℝ) ^ j) + (M : ℝ)) := by
                rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]; simp
            _ ≤ 512 * (Real.sqrt (X : ℝ) * (2 / (q : ℝ)) + (M : ℝ)) := by
                have hinv := sum_inv_pow_le hqp.two_le M
                have hm := mul_le_mul_of_nonneg_left hinv (Real.sqrt_nonneg (X : ℝ))
                linarith
            _ = 512 * (2 * Real.sqrt (X : ℝ) / (q : ℝ) + (M : ℝ)) := by ring
        nlinarith
    _ ≤ ∑ q ∈ Ps, 1024 * (2 * Real.sqrt (X : ℝ) / (q : ℝ) + (M : ℝ)) * Real.log (q : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun q hq _ => ?_
        simp only [Ps, mem_filter] at hq
        have : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq.2.one_le)
        positivity
    _ ≤ 2048 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) ^ 2 +
        4096 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := bound_Ps_common (by omega)

private lemma bound_P1_ge2_part {R : ℕ} (hR : 1 ≤ R) :
    let X := 262144 * R
    let M := Nat.log 2 X
    let P1 := ((Finset.range (X + 1)).filter Nat.Prime).filter (fun q => q % 4 = 1)
    ∑ q ∈ P1, (2 * ∑ j ∈ Finset.Icc 2 M, latDelta R (q ^ j)) * Real.log (q : ℝ) ≤
      2048 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) ^ 2 +
      4096 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
  intro X M P1
  set Ps := (Finset.range (Nat.sqrt X + 1)).filter Nat.Prime
  have hfilt : ∑ q ∈ P1, (2 * ∑ j ∈ Finset.Icc 2 M, latDelta R (q ^ j)) * Real.log (q : ℝ) =
      ∑ q ∈ P1.filter (fun q => q ≤ Nat.sqrt X),
        (2 * ∑ j ∈ Finset.Icc 2 M, latDelta R (q ^ j)) * Real.log (q : ℝ) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun q hq hnot => ?_
    have hgt : Nat.sqrt X < q := by
      by_contra hle; exact hnot (mem_filter.2 ⟨hq, by omega⟩)
    have hXlt : X < q ^ 2 := by
      have := Nat.lt_succ_sqrt X
      have : Nat.sqrt X + 1 ≤ q := by omega
      nlinarith
    have hzero : ∑ j ∈ Finset.Icc 2 M, latDelta R (q ^ j) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      simp only [mem_Icc] at hj
      apply latDelta_eq_zero
      calc X < q ^ 2 := hXlt
        _ ≤ q ^ j := Nat.pow_le_pow_right (by omega) hj.1
    rw [hzero]; ring
  rw [hfilt]
  have hsub : P1.filter (fun q => q ≤ Nat.sqrt X) ⊆ Ps := by
    intro q hq
    simp only [P1, Ps, mem_filter, mem_range] at hq ⊢
    exact ⟨by omega, hq.1.1.2⟩
  calc ∑ q ∈ P1.filter (fun q => q ≤ Nat.sqrt X),
        (2 * ∑ j ∈ Finset.Icc 2 M, latDelta R (q ^ j)) * Real.log (q : ℝ)
      ≤ ∑ q ∈ P1.filter (fun q => q ≤ Nat.sqrt X),
          1024 * (2 * Real.sqrt (X : ℝ) / (q : ℝ) + (M : ℝ)) * Real.log (q : ℝ) := by
        refine Finset.sum_le_sum fun q hq => ?_
        simp only [P1, mem_filter, mem_range] at hq
        have hqp := hq.1.1.2
        have hq4 : 4 ≤ q := by have := hqp.two_le; omega
        have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hqp.one_le)
        have hinner : ∑ j ∈ Finset.Icc 2 M, latDelta R (q ^ j) ≤
            512 * (2 * Real.sqrt (X : ℝ) / (q : ℝ) + (M : ℝ)) := by
          calc ∑ j ∈ Finset.Icc 2 M, latDelta R (q ^ j)
              ≤ ∑ j ∈ Finset.Icc 2 M,
                  512 * ((Real.sqrt (X : ℝ) / (q : ℝ)) * (1 / (2 : ℝ) ^ (j - 2)) + 1) := by
                refine Finset.sum_le_sum fun j hj => ?_
                simp only [mem_Icc] at hj
                have h1 := latDelta_le R (q ^ j) (pow_pos hqp.pos j)
                have hpow_ge : ((q * 2 ^ (j - 2)) ^ 2 : ℝ) ≤ ((q ^ j : ℕ) : ℝ) := by
                  exact_mod_cast pow_ge_sq_two_pow hq4 hj.1
                have hdiv_le : (X : ℝ) / ((q ^ j : ℕ) : ℝ) ≤ (X : ℝ) / ((q : ℝ) * (2 : ℝ) ^ (j - 2)) ^ 2 := by
                  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
                  simpa using hpow_ge
                have hsq : Real.sqrt ((X : ℝ) / ((q ^ j : ℕ) : ℝ)) ≤
                    (Real.sqrt (X : ℝ) / (q : ℝ)) * (1 / (2 : ℝ) ^ (j - 2)) := by
                  calc Real.sqrt ((X : ℝ) / ((q ^ j : ℕ) : ℝ))
                      ≤ Real.sqrt ((X : ℝ) / ((q : ℝ) * (2 : ℝ) ^ (j - 2)) ^ 2) := Real.sqrt_le_sqrt hdiv_le
                    _ = Real.sqrt (X : ℝ) / ((q : ℝ) * (2 : ℝ) ^ (j - 2)) := by
                        rw [Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
                    _ = (Real.sqrt (X : ℝ) / (q : ℝ)) * (1 / (2 : ℝ) ^ (j - 2)) := by ring
                linarith
            _ = 512 * ((Real.sqrt (X : ℝ) / (q : ℝ)) *
                  (∑ j ∈ Finset.Icc 2 M, (1 : ℝ) / (2 : ℝ) ^ (j - 2)) + ((Finset.Icc 2 M).card : ℝ)) := by
                rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]; simp
            _ ≤ 512 * (2 * Real.sqrt (X : ℝ) / (q : ℝ) + (M : ℝ)) := by
                have h1 := sum_inv_two_pow_Icc2_le M
                have h2 : ((Finset.Icc 2 M).card : ℝ) ≤ (M : ℝ) := by
                  exact_mod_cast (by simp : (Finset.Icc 2 M).card ≤ M)
                have hnn : 0 ≤ Real.sqrt (X : ℝ) / (q : ℝ) := by positivity
                have hm := mul_le_mul_of_nonneg_left h1 hnn
                have hcomm : Real.sqrt (X : ℝ) / (q : ℝ) * 2 = 2 * Real.sqrt (X : ℝ) / (q : ℝ) := by ring
                linarith
        nlinarith
    _ ≤ ∑ q ∈ Ps, 1024 * (2 * Real.sqrt (X : ℝ) / (q : ℝ) + (M : ℝ)) * Real.log (q : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun q hq _ => ?_
        simp only [Ps, mem_filter] at hq
        have : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq.2.one_le)
        positivity
    _ ≤ 2048 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) ^ 2 +
        4096 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := bound_Ps_common (by omega)

private lemma bound_P1_one_part {R : ℕ} (hR : 1 ≤ R)
    (hno : ∀ Q : ℕ, Q.Prime → Q % 4 = 1 → R < Q → 262144 * R < Q) :
    let X := 262144 * R
    let P1 := ((Finset.range (X + 1)).filter Nat.Prime).filter (fun q => q % 4 = 1)
    ∑ q ∈ P1, (2 * latDelta R q) * Real.log (q : ℝ) ≤
      (8 * Real.log 2 + Real.log 2 / 128) * (X : ℝ) := by
  intro X P1
  set PR := (Finset.range (R + 1)).filter Nat.Prime
  have hP1_sub : P1 ⊆ PR := by
    intro q hq
    simp only [P1, PR, mem_filter, mem_range] at hq ⊢
    have hqle : q ≤ R := by
      by_contra hgt; push Not at hgt
      have hlt := hno q hq.1.2 hq.2 hgt
      omega
    exact ⟨by omega, hq.1.2⟩
  have hstep1 : ∑ q ∈ P1, (2 * latDelta R q) * Real.log (q : ℝ) ≤
      ∑ q ∈ PR, 1024 * (Real.sqrt (X : ℝ) / Real.sqrt (q : ℝ) + 1) * Real.log (q : ℝ) := by
    calc ∑ q ∈ P1, (2 * latDelta R q) * Real.log (q : ℝ)
        ≤ ∑ q ∈ P1, 1024 * (Real.sqrt (X : ℝ) / Real.sqrt (q : ℝ) + 1) * Real.log (q : ℝ) := by
          refine Finset.sum_le_sum fun q hq => ?_
          simp only [P1, mem_filter] at hq
          have h1 := latDelta_le R q hq.1.2.one_le
          rw [Real.sqrt_div (by positivity)] at h1
          have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq.1.2.one_le)
          nlinarith
      _ ≤ ∑ q ∈ PR, 1024 * (Real.sqrt (X : ℝ) / Real.sqrt (q : ℝ) + 1) * Real.log (q : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hP1_sub fun q hq _ => ?_
          simp only [PR, mem_filter] at hq
          have : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq.2.one_le)
          positivity
  have hsplit : ∑ q ∈ PR, 1024 * (Real.sqrt (X : ℝ) / Real.sqrt (q : ℝ) + 1) * Real.log (q : ℝ) =
      1024 * Real.sqrt (X : ℝ) * (∑ q ∈ PR, Real.log (q : ℝ) / Real.sqrt (q : ℝ)) +
      1024 * (∑ q ∈ PR, Real.log (q : ℝ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => by ring
  have hs1 := sum_log_prime_div_sqrt hR
  have hs2 := sum_log_primes_le R
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    have : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [this, Real.log_pow]; norm_num
  have hsqrtXR : Real.sqrt (X : ℝ) * Real.sqrt (R : ℝ) = 512 * (R : ℝ) := by
    have hXc : (X : ℝ) = (512 : ℝ) ^ 2 * (R : ℝ) := by dsimp only [X]; push_cast; ring
    rw [hXc, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num), mul_assoc,
        Real.mul_self_sqrt (by positivity)]
  have hX_cast : (X : ℝ) = 262144 * (R : ℝ) := by simp [X]
  have hm1 : 1024 * Real.sqrt (X : ℝ) * (∑ q ∈ PR, Real.log (q : ℝ) / Real.sqrt (q : ℝ)) ≤
      1024 * Real.sqrt (X : ℝ) * (4 * Real.log 2 * Real.sqrt (R : ℝ)) :=
    mul_le_mul_of_nonneg_left hs1 (by positivity)
  have hm2 : 1024 * (∑ q ∈ PR, Real.log (q : ℝ)) ≤ 1024 * ((R : ℝ) * (2 * Real.log 2)) := by
    rw [← hlog4]; linarith
  have heq1 : 1024 * Real.sqrt (X : ℝ) * (4 * Real.log 2 * Real.sqrt (R : ℝ)) =
      8 * Real.log 2 * (X : ℝ) := by
    calc 1024 * Real.sqrt (X : ℝ) * (4 * Real.log 2 * Real.sqrt (R : ℝ))
        = 4096 * Real.log 2 * (Real.sqrt (X : ℝ) * Real.sqrt (R : ℝ)) := by ring
      _ = 4096 * Real.log 2 * (512 * (R : ℝ)) := by rw [hsqrtXR]
      _ = 8 * Real.log 2 * (262144 * (R : ℝ)) := by ring
      _ = 8 * Real.log 2 * (X : ℝ) := by rw [hX_cast]
  have heq2 : 1024 * ((R : ℝ) * (2 * Real.log 2)) = (Real.log 2 / 128) * (X : ℝ) := by
    rw [hX_cast]; ring
  linarith

private lemma gaussian_chebyshev_contra {X : ℕ} (hX : 4 ^ 32 ≤ X)
    (hcomb : (Real.log 3 / 2 - Real.log 2 / 128) * (X : ℝ) ≤
      4096 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) ^ 2 +
      9729 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) +
      27666 * Real.sqrt (X : ℝ)) : False := by
  let s1 := Real.sqrt (X : ℝ)
  let s2 := Real.sqrt s1
  let s3 := Real.sqrt s2
  let s4 := Real.sqrt s3
  let v := Real.sqrt s4
  have hs1_nn : 0 ≤ s1 := Real.sqrt_nonneg _
  have hs2_nn : 0 ≤ s2 := Real.sqrt_nonneg _
  have hs3_nn : 0 ≤ s3 := Real.sqrt_nonneg _
  have hs4_nn : 0 ≤ s4 := Real.sqrt_nonneg _
  have hv_nn : 0 ≤ v := Real.sqrt_nonneg _
  have hv2 : v ^ 2 = s4 := Real.sq_sqrt hs4_nn
  have hv4 : v ^ 4 = s3 := by calc v ^ 4 = (v ^ 2) ^ 2 := by ring
    _ = s4 ^ 2 := by rw [hv2]
    _ = s3 := Real.sq_sqrt hs3_nn
  have hv8 : v ^ 8 = s2 := by calc v ^ 8 = (v ^ 4) ^ 2 := by ring
    _ = s3 ^ 2 := by rw [hv4]
    _ = s2 := Real.sq_sqrt hs2_nn
  have hv16 : v ^ 16 = s1 := by calc v ^ 16 = (v ^ 8) ^ 2 := by ring
    _ = s2 ^ 2 := by rw [hv8]
    _ = s1 := Real.sq_sqrt hs1_nn
  have hv32 : v ^ 32 = (X : ℝ) := by calc v ^ 32 = (v ^ 16) ^ 2 := by ring
    _ = s1 ^ 2 := by rw [hv16]
    _ = (X : ℝ) := Real.sq_sqrt (by positivity)
  have hv_ge4 : (4 : ℝ) ≤ v := by
    by_contra hlt; push Not at hlt
    have hpow : v ^ 32 < (4 : ℝ) ^ 32 := pow_lt_pow_left₀ hlt hv_nn (by norm_num)
    have hXbig : (4 : ℝ) ^ 32 ≤ (X : ℝ) := by exact_mod_cast hX
    linarith
  have hv_pos : 0 < v := by linarith
  have hlogX_ge1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by
    have h3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h3X : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 3 ≤ X)
    exact le_of_lt ((Real.lt_log_iff_exp_lt (by positivity)).2 (lt_of_lt_of_le h3 h3X))
  have hlogX_le : Real.log (X : ℝ) ≤ 32 * v := by
    rw [← hv32, Real.log_pow]
    have := Real.log_le_sub_one_of_pos hv_pos
    push_cast; linarith
  have hlog3_gt : (1 : ℝ) < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hrhs : 4096 * s1 * Real.log (X : ℝ) ^ 2 + 9729 * s1 * Real.log (X : ℝ) + 27666 * s1 ≤
      43008000 * v ^ 18 := by
    have h1 : Real.log (X : ℝ) ≤ Real.log (X : ℝ) ^ 2 := by nlinarith
    have h2 : (1 : ℝ) ≤ Real.log (X : ℝ) ^ 2 := by nlinarith
    have h3 : Real.log (X : ℝ) ^ 2 ≤ (32 * v) ^ 2 := by nlinarith
    have h4 : 4096 * s1 * Real.log (X : ℝ) ^ 2 + 9729 * s1 * Real.log (X : ℝ) + 27666 * s1 ≤
        42000 * s1 * Real.log (X : ℝ) ^ 2 := by nlinarith
    calc 4096 * s1 * Real.log (X : ℝ) ^ 2 + 9729 * s1 * Real.log (X : ℝ) + 27666 * s1
        ≤ 42000 * s1 * Real.log (X : ℝ) ^ 2 := h4
      _ ≤ 42000 * s1 * (32 * v) ^ 2 := by nlinarith
      _ = 43008000 * v ^ 18 := by rw [← hv16]; ring
  have hlhs : (132120576 : ℝ) * v ^ 18 < (Real.log 3 / 2 - Real.log 2 / 128) * (X : ℝ) := by
    have hv14 : (4 : ℝ) ^ 14 ≤ v ^ 14 := pow_le_pow_left₀ (by norm_num) hv_ge4 14
    have hv18_pos : 0 < v ^ 18 := pow_pos hv_pos 18
    have hX_split : (X : ℝ) = v ^ 14 * v ^ 18 := by rw [← hv32]; ring
    have hcoef : (63 : ℝ) / 128 < Real.log 3 / 2 - Real.log 2 / 128 := by linarith
    have hnum : (132120576 : ℝ) = (63 / 128) * (4 : ℝ) ^ 14 := by norm_num
    rw [hnum, hX_split]
    have hstep1 : (63 / 128 : ℝ) * (4 : ℝ) ^ 14 * v ^ 18 ≤ (63 / 128 : ℝ) * v ^ 14 * v ^ 18 := by
      nlinarith
    have hstep2 : (63 / 128 : ℝ) * v ^ 14 * v ^ 18 <
        (Real.log 3 / 2 - Real.log 2 / 128) * (v ^ 14 * v ^ 18) := by
      have : 0 < v ^ 14 * v ^ 18 := by positivity
      nlinarith
    linarith
  have hv18_pos : 0 < v ^ 18 := pow_pos hv_pos 18
  nlinarith

private lemma exists_prime_mod_four_eq_one_large {R : ℕ} (hR : 2 ^ 52 ≤ R) :
    ∃ Q : ℕ, Q.Prime ∧ Q % 4 = 1 ∧ R < Q ∧ Q ≤ 2 ^ 18 * R := by
  by_contra hno
  push Not at hno
  set X : ℕ := 262144 * R
  have hX2 : 2 ≤ X := by omega
  have hRX : R ≤ X := by omega
  set M : ℕ := Nat.log 2 X
  have hM1 : 1 ≤ M := by
    have : 2 ^ 1 ≤ X := by omega
    exact (Nat.le_log_iff_pow_le (by norm_num) (by omega)).2 this
  set P : Finset ℕ := (Finset.range (X + 1)).filter Nat.Prime
  set P1 := P.filter (fun q => q % 4 = 1)
  set P3 := P.filter (fun q => q % 4 = 3)
  have hTX := latT_eq_prime_sum (N := X) (X := X) le_rfl hX2
  have hTR := latT_eq_prime_sum (N := R) (X := X) hRX hX2
  have hdiff_eq : latT X - (262144 : ℝ) * latT R =
      (∑ j ∈ Finset.Icc 1 M, latDelta R (2 ^ j)) * Real.log 2 +
      ∑ q ∈ P1, (2 * latDelta R q) * Real.log (q : ℝ) +
      ∑ q ∈ P1, (2 * ∑ j ∈ Finset.Icc 2 M, latDelta R (q ^ j)) * Real.log (q : ℝ) +
      ∑ q ∈ P3, (2 * ∑ j ∈ Finset.Icc 1 M, latDelta R ((q ^ 2) ^ j)) * Real.log (q : ℝ) := by
    rw [hTX, hTR]
    have h2sub : (∑ j ∈ Finset.Icc 1 M, (latL (X / 2 ^ j) : ℝ)) * Real.log 2 -
        (262144 : ℝ) * ((∑ j ∈ Finset.Icc 1 M, (latL (R / 2 ^ j) : ℝ)) * Real.log 2) =
        (∑ j ∈ Finset.Icc 1 M, latDelta R (2 ^ j)) * Real.log 2 := by
      simp only [latDelta, X, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
    have h1sub : (∑ q ∈ P1, (2 * ∑ j ∈ Finset.Icc 1 M, (latL (X / q ^ j) : ℝ)) * Real.log (q : ℝ)) -
        (262144 : ℝ) * (∑ q ∈ P1, (2 * ∑ j ∈ Finset.Icc 1 M, (latL (R / q ^ j) : ℝ)) * Real.log (q : ℝ)) =
        (∑ q ∈ P1, (2 * latDelta R q) * Real.log (q : ℝ)) +
        (∑ q ∈ P1, (2 * ∑ j ∈ Finset.Icc 2 M, latDelta R (q ^ j)) * Real.log (q : ℝ)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hIcc : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
        ext j; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      simp only [pow_one, latDelta, X, Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    have h3sub : (∑ q ∈ P3, (2 * ∑ j ∈ Finset.Icc 1 M, (latL (X / (q ^ 2) ^ j) : ℝ)) * Real.log (q : ℝ)) -
        (262144 : ℝ) * (∑ q ∈ P3, (2 * ∑ j ∈ Finset.Icc 1 M, (latL (R / (q ^ 2) ^ j) : ℝ)) * Real.log (q : ℝ)) =
        ∑ q ∈ P3, (2 * ∑ j ∈ Finset.Icc 1 M, latDelta R ((q ^ 2) ^ j)) * Real.log (q : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [latDelta, X, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
    linarith
  have hB2 : (∑ j ∈ Finset.Icc 1 M, latDelta R (2 ^ j)) * Real.log 2 ≤
      1024 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
    have hMlog2 : (M : ℝ) * Real.log 2 ≤ Real.log (X : ℝ) := by
      have h1 : ((2 ^ M : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : X ≠ 0)
      have h2 := Real.log_le_log (by positivity) h1
      rwa [Nat.cast_pow, Real.log_pow] at h2
    have hsqrtX_ge1 : (1 : ℝ) ≤ Real.sqrt (X : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      exact_mod_cast (by omega : 1 ≤ X)
    have hlog2_pos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hsum : ∑ j ∈ Finset.Icc 1 M, latDelta R (2 ^ j) ≤ (M : ℝ) * (512 * (Real.sqrt (X : ℝ) + 1)) := by
      calc ∑ j ∈ Finset.Icc 1 M, latDelta R (2 ^ j)
          ≤ ∑ _j ∈ Finset.Icc 1 M, (512 * (Real.sqrt (X : ℝ) + 1)) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have h1 := latDelta_le R (2 ^ j) (Nat.one_le_pow j 2 (by norm_num))
            have h2 : Real.sqrt ((X : ℝ) / ((2 ^ j : ℕ) : ℝ)) ≤ Real.sqrt (X : ℝ) :=
              Real.sqrt_le_sqrt (div_le_self (by positivity) (by exact_mod_cast Nat.one_le_pow j 2 (by norm_num)))
            linarith
        _ = (M : ℝ) * (512 * (Real.sqrt (X : ℝ) + 1)) := by simp
    have h1 : (∑ j ∈ Finset.Icc 1 M, latDelta R (2 ^ j)) * Real.log 2 ≤
        ((M : ℝ) * Real.log 2) * (512 * (Real.sqrt (X : ℝ) + 1)) := by
      have := mul_le_mul_of_nonneg_right hsum hlog2_pos; linarith
    have h2 : ((M : ℝ) * Real.log 2) * (512 * (Real.sqrt (X : ℝ) + 1)) ≤
        Real.log (X : ℝ) * (512 * (Real.sqrt (X : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_right hMlog2 (by positivity)
    have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
    have h3 : Real.log (X : ℝ) * (512 * (Real.sqrt (X : ℝ) + 1)) ≤
        1024 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by nlinarith
    linarith
  have hB3 := bound_P3_part (R := R) (by omega)
  have hB1_ge2 := bound_P1_ge2_part (R := R) (by omega)
  have hB1_1 := bound_P1_one_part (R := R) (by omega) (fun Q hQp hQm hQR => by
    have := hno Q hQp hQm hQR; omega)
  have hlow := latT_sub_lower hR
  have hcomb : (Real.log 3 / 2 - Real.log 2 / 128) * (X : ℝ) ≤
      4096 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) ^ 2 +
      9729 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) +
      27666 * Real.sqrt (X : ℝ) := by
    linarith
  exact gaussian_chebyshev_contra (by omega : 4 ^ 32 ≤ X) hcomb

/-! ## Part 5: Complete Arithmetic Proof that `IsRec m ∧ Odd (gdiv m) → gdiv m ≤ 63` -/

private lemma even_factorization_of_odd_gdiv {m p : ℕ} (hm : 0 < m)
    (hodd : Odd (gdiv m)) (hp : p.Prime) (hp2 : p ≠ 2) :
    Even (m.factorization p) := by
  have hfac := gdiv_factor_prime hm hp
  have hodd_pp : Odd (gdivPP p (m.factorization p)) := by
    rw [hfac] at hodd
    exact (Nat.odd_mul.1 hodd).1
  unfold gdivPP at hodd_pp
  rw [if_neg hp2] at hodd_pp
  by_cases hp1 : p % 4 = 1
  · rw [if_pos hp1] at hodd_pp
    have h1 : Odd (m.factorization p + 1) := by
      rw [sq] at hodd_pp; exact (Nat.odd_mul.1 hodd_pp).1
    exact Nat.even_iff.2 (by rw [Nat.odd_iff] at h1; omega)
  · rw [if_neg hp1] at hodd_pp
    exact Nat.even_iff.2 (by rw [Nat.odd_iff] at hodd_pp; omega)

private lemma not_isRec_of_better {m k : ℕ} (hm : IsRec m) (hk : 0 < k) (hkm : k < m)
    (hg : gdiv m ≤ gdiv k) : False :=
  absurd (hm.2 k hk hkm) (not_lt.2 hg)

/-- Replace `p ^ dp` (dividing `m`) by `q ^ dq` (where `p ≠ q` primes, `q ^ dq < p ^ dp`). -/
private lemma replace_one_by_one {m p dp q dq : ℕ} (hm : IsRec m)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hdp : dp ≤ m.factorization p)
    (hlt : q ^ dq < p ^ dp)
    (hgain : gdivPP p (m.factorization p) * gdivPP q (m.factorization q) ≤
             gdivPP p (m.factorization p - dp) * gdivPP q (m.factorization q + dq)) :
    False := by
  have hm0 : m ≠ 0 := Nat.ne_of_gt hm.1
  have hdvd : p ^ dp ∣ m := (hp.pow_dvd_iff_le_factorization hm0).2 hdp
  let m₁ := m / p ^ dp
  have hm1_pos : 0 < m₁ := Nat.div_pos (Nat.le_of_dvd hm.1 hdvd) (pow_pos hp.pos _)
  let k := m₁ * q ^ dq
  have hk_pos : 0 < k := mul_pos hm1_pos (pow_pos hq.pos _)
  have hkm : k < m := by
    have h1 : m₁ * p ^ dp = m := Nat.div_mul_cancel hdvd
    calc k = m₁ * q ^ dq := rfl
      _ < m₁ * p ^ dp := Nat.mul_lt_mul_of_pos_left hlt hm1_pos
      _ = m := h1
  have hm1_facq : m₁.factorization q = m.factorization q := by
    have h1 : p ^ dp * m₁ = m := Nat.mul_div_cancel' hdvd
    have h2 := Nat.factorization_mul (pow_ne_zero dp hp.ne_zero) (Nat.ne_of_gt hm1_pos)
    rw [h1] at h2
    have h3 := congr_arg (fun f : ℕ →₀ ℕ => f q) h2
    simp [Nat.Prime.factorization_pow hp, Finsupp.single_eq_of_ne hpq.symm] at h3
    exact h3.symm
  have hstep1 := gdiv_div_prime_pow hm.1 hp hdp
  have hstep2 := gdiv_mul_prime_pow hm1_pos hq dq
  rw [hm1_facq] at hstep2
  have hprod : gdiv k * (gdivPP p (m.factorization p) * gdivPP q (m.factorization q)) =
      gdiv m * (gdivPP p (m.factorization p - dp) * gdivPP q (m.factorization q + dq)) := by
    calc gdiv k * (gdivPP p (m.factorization p) * gdivPP q (m.factorization q))
        = (gdiv k * gdivPP q (m.factorization q)) * gdivPP p (m.factorization p) := by ring
      _ = (gdiv m₁ * gdivPP q (m.factorization q + dq)) * gdivPP p (m.factorization p) := by
          rw [hstep2]
      _ = (gdiv m₁ * gdivPP p (m.factorization p)) * gdivPP q (m.factorization q + dq) := by ring
      _ = (gdiv m * gdivPP p (m.factorization p - dp)) * gdivPP q (m.factorization q + dq) := by
          rw [hstep1]
      _ = gdiv m * (gdivPP p (m.factorization p - dp) * gdivPP q (m.factorization q + dq)) := by ring
  have hpos_d : 0 < gdivPP p (m.factorization p) * gdivPP q (m.factorization q) :=
    mul_pos (gdivPP_pos _ _) (gdivPP_pos _ _)
  have hge : gdiv m ≤ gdiv k := by nlinarith
  exact not_isRec_of_better hm hk_pos hkm hge

/-- Replace `p ^ dp * r ^ dr` (dividing `m`) by `q` (distinct primes `p, r, q`, `q < p ^ dp * r ^ dr`). -/
private lemma replace_two_by_one {m p dp r dr q : ℕ} (hm : IsRec m)
    (hp : p.Prime) (hr : r.Prime) (hq : q.Prime)
    (hpr : p ≠ r) (hpq : p ≠ q) (hrq : r ≠ q)
    (hdp : dp ≤ m.factorization p) (hdr : dr ≤ m.factorization r)
    (hlt : q < p ^ dp * r ^ dr)
    (hgain : gdivPP p (m.factorization p) * gdivPP r (m.factorization r) * gdivPP q (m.factorization q) ≤
             gdivPP p (m.factorization p - dp) * gdivPP r (m.factorization r - dr) * gdivPP q (m.factorization q + 1)) :
    False := by
  have hm0 : m ≠ 0 := Nat.ne_of_gt hm.1
  have hdvd_p : p ^ dp ∣ m := (hp.pow_dvd_iff_le_factorization hm0).2 hdp
  let m₁ := m / p ^ dp
  have hm1_pos : 0 < m₁ := Nat.div_pos (Nat.le_of_dvd hm.1 hdvd_p) (pow_pos hp.pos _)
  have hm1_fac : ∀ s, s ≠ p → m₁.factorization s = m.factorization s := by
    intro s hs
    have h1 : p ^ dp * m₁ = m := Nat.mul_div_cancel' hdvd_p
    have h2 := Nat.factorization_mul (pow_ne_zero dp hp.ne_zero) (Nat.ne_of_gt hm1_pos)
    rw [h1] at h2
    have h3 := congr_arg (fun f : ℕ →₀ ℕ => f s) h2
    simp [Nat.Prime.factorization_pow hp, Finsupp.single_eq_of_ne hs] at h3
    exact h3.symm
  have hdr1 : dr ≤ m₁.factorization r := by rw [hm1_fac r hpr.symm]; exact hdr
  have hdvd_r : r ^ dr ∣ m₁ := (hr.pow_dvd_iff_le_factorization (Nat.ne_of_gt hm1_pos)).2 hdr1
  let m₂ := m₁ / r ^ dr
  have hm2_pos : 0 < m₂ := Nat.div_pos (Nat.le_of_dvd hm1_pos hdvd_r) (pow_pos hr.pos _)
  have hm2_facq : m₂.factorization q = m.factorization q := by
    have h1 : r ^ dr * m₂ = m₁ := Nat.mul_div_cancel' hdvd_r
    have h2 := Nat.factorization_mul (pow_ne_zero dr hr.ne_zero) (Nat.ne_of_gt hm2_pos)
    rw [h1] at h2
    have h3 := congr_arg (fun f : ℕ →₀ ℕ => f q) h2
    simp [Nat.Prime.factorization_pow hr, Finsupp.single_eq_of_ne hrq.symm] at h3
    rw [← h3, hm1_fac q hpq.symm]
  let k := m₂ * q
  have hk_pos : 0 < k := mul_pos hm2_pos hq.pos
  have hkm : k < m := by
    have h1 : m₂ * (p ^ dp * r ^ dr) = m := by
      have ha := Nat.div_mul_cancel hdvd_r
      have hb := Nat.div_mul_cancel hdvd_p
      calc m₂ * (p ^ dp * r ^ dr) = (m₂ * r ^ dr) * p ^ dp := by ring
        _ = m₁ * p ^ dp := by rw [ha]
        _ = m := hb
    calc k = m₂ * q := rfl
      _ < m₂ * (p ^ dp * r ^ dr) := Nat.mul_lt_mul_of_pos_left hlt hm2_pos
      _ = m := h1
  have hs1 := gdiv_div_prime_pow hm.1 hp hdp
  have hs2 := gdiv_div_prime_pow hm1_pos hr hdr1
  rw [hm1_fac r hpr.symm] at hs2
  have hs3 := gdiv_mul_prime_pow hm2_pos hq 1
  rw [pow_one, hm2_facq] at hs3
  have hprod : gdiv k * (gdivPP p (m.factorization p) * gdivPP r (m.factorization r) * gdivPP q (m.factorization q)) =
      gdiv m * (gdivPP p (m.factorization p - dp) * gdivPP r (m.factorization r - dr) * gdivPP q (m.factorization q + 1)) := by
    calc gdiv k * (gdivPP p (m.factorization p) * gdivPP r (m.factorization r) * gdivPP q (m.factorization q))
        = (gdiv k * gdivPP q (m.factorization q)) * gdivPP r (m.factorization r) * gdivPP p (m.factorization p) := by ring
      _ = (gdiv m₂ * gdivPP q (m.factorization q + 1)) * gdivPP r (m.factorization r) * gdivPP p (m.factorization p) := by
          rw [hs3]
      _ = (gdiv m₂ * gdivPP r (m.factorization r)) * gdivPP p (m.factorization p) * gdivPP q (m.factorization q + 1) := by ring
      _ = (gdiv m₁ * gdivPP r (m.factorization r - dr)) * gdivPP p (m.factorization p) * gdivPP q (m.factorization q + 1) := by
          rw [hs2]
      _ = (gdiv m₁ * gdivPP p (m.factorization p)) * gdivPP r (m.factorization r - dr) * gdivPP q (m.factorization q + 1) := by ring
      _ = (gdiv m * gdivPP p (m.factorization p - dp)) * gdivPP r (m.factorization r - dr) * gdivPP q (m.factorization q + 1) := by
          rw [hs1]
      _ = gdiv m * (gdivPP p (m.factorization p - dp) * gdivPP r (m.factorization r - dr) * gdivPP q (m.factorization q + 1)) := by ring
  have hpos_d : 0 < gdivPP p (m.factorization p) * gdivPP r (m.factorization r) * gdivPP q (m.factorization q) :=
    mul_pos (mul_pos (gdivPP_pos _ _) (gdivPP_pos _ _)) (gdivPP_pos _ _)
  have hge : gdiv m ≤ gdiv k := by nlinarith
  exact not_isRec_of_better hm hk_pos hkm hge

private lemma gdivPP_odd_ge_two_ratio_1 {p e : ℕ} (hp2 : p ≠ 2) (hp1 : p % 4 = 1) (he : 2 ≤ e) :
    4 * gdivPP p e ≤ 9 * gdivPP p (e - 1) := by
  simp only [gdivPP, if_neg hp2, if_pos hp1]
  have : e - 1 + 1 = e := by omega
  rw [this]; nlinarith

private lemma gdivPP_odd_ge_two_ratio_3 {p e : ℕ} (hp2 : p ≠ 2) (hp1 : p % 4 ≠ 1) (he : 2 ≤ e) :
    2 * gdivPP p e ≤ 3 * gdivPP p (e - 1) := by
  simp only [gdivPP, if_neg hp2, if_neg hp1]
  omega

private lemma gdivPP_odd_ge_two_ratio_any {p e : ℕ} (hp2 : p ≠ 2) (he : 2 ≤ e) :
    4 * gdivPP p e ≤ 9 * gdivPP p (e - 1) := by
  by_cases hp1 : p % 4 = 1
  · exact gdivPP_odd_ge_two_ratio_1 hp2 hp1 he
  · have := gdivPP_odd_ge_two_ratio_3 hp2 hp1 he
    have := gdivPP_pos p (e - 1)
    omega

/-- Case 1: `13 ∤ m` forces `gdiv m ≤ 63`. -/
private lemma odd_rec_le_63_of_not_dvd_13 {m : ℕ} (hm : IsRec m) (hodd : Odd (gdiv m))
    (h13 : ¬ 13 ∣ m) : gdiv m ≤ 63 := by
  have hm0 : m ≠ 0 := Nat.ne_of_gt hm.1
  have hf13 : m.factorization 13 = 0 := Nat.factorization_eq_zero_of_not_dvd h13
  have hp13 : Nat.Prime 13 := by decide
  have hp5 : Nat.Prime 5 := by decide
  have hp3 : Nat.Prime 3 := Nat.prime_three
  have hp2 : Nat.Prime 2 := Nat.prime_two
  -- No prime p > 13 divides m
  have hno_gt13 : ∀ p ∈ m.primeFactors, p ≤ 13 := by
    intro p hp
    by_contra hgt; push Not at hgt
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hev := even_factorization_of_odd_gdiv hm.1 hodd hpp (by omega)
    have hpos := Nat.Prime.factorization_pos_of_dvd hpp hm0 (Nat.dvd_of_mem_primeFactors hp)
    have he2 : 2 ≤ m.factorization p := by obtain ⟨k, hk⟩ := hev; omega
    apply replace_one_by_one (p := p) (dp := 1) (q := 13) (dq := 1) hm hpp hp13 (by omega)
      (by omega) (by simpa using hgt)
    rw [hf13]
    have hr := gdivPP_odd_ge_two_ratio_any (p := p) (by omega) he2
    have hq0 : gdivPP 13 0 = 1 := by decide
    have hq1 : gdivPP 13 1 = 4 := by decide
    rw [hq0, hq1]; linarith
  -- Neither 7 nor 11 divides m
  have hno_7 : ¬ 7 ∣ m := by
    intro h7
    have hp7 : Nat.Prime 7 := by decide
    have hev := even_factorization_of_odd_gdiv hm.1 hodd hp7 (by omega)
    have hpos := Nat.Prime.factorization_pos_of_dvd hp7 hm0 h7
    have he2 : 2 ≤ m.factorization 7 := by obtain ⟨k, hk⟩ := hev; omega
    apply replace_one_by_one (p := 7) (dp := 2) (q := 13) (dq := 1) hm hp7 hp13 (by omega)
      he2 (by norm_num)
    rw [hf13]; simp only [gdivPP]; norm_num; omega
  have hno_11 : ¬ 11 ∣ m := by
    intro h11
    have hp11 : Nat.Prime 11 := by decide
    have hev := even_factorization_of_odd_gdiv hm.1 hodd hp11 (by omega)
    have hpos := Nat.Prime.factorization_pos_of_dvd hp11 hm0 h11
    have he2 : 2 ≤ m.factorization 11 := by obtain ⟨k, hk⟩ := hev; omega
    apply replace_one_by_one (p := 11) (dp := 2) (q := 13) (dq := 1) hm hp11 hp13 (by omega)
      he2 (by norm_num)
    rw [hf13]; simp only [gdivPP]; norm_num; omega
  -- So m.primeFactors ⊆ {2, 3, 5}
  have hsub : m.primeFactors ⊆ {2, 3, 5} := by
    intro p hp
    have hle := hno_gt13 p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    have h2le := hpp.two_le
    interval_cases p
    · simp
    · simp
    · norm_num at hpp
    · simp
    · norm_num at hpp
    · exact absurd hd hno_7
    · norm_num at hpp
    · norm_num at hpp
    · norm_num at hpp
    · exact absurd hd hno_11
    · norm_num at hpp
    · exact absurd hd h13
  -- Bounds on e2, e5, e3:
  have he2_le : m.factorization 2 ≤ 4 := by
    by_contra hgt; push Not at hgt
    apply replace_one_by_one (p := 2) (dp := 4) (q := 13) (dq := 1) hm hp2 hp13 (by omega)
      (by omega) (by norm_num)
    rw [hf13]; simp only [gdivPP]; norm_num; omega
  have he5_ev : Even (m.factorization 5) := even_factorization_of_odd_gdiv hm.1 hodd hp5 (by omega)
  have he5_le : m.factorization 5 ≤ 2 := by
    by_contra hgt; push Not at hgt
    have he5_4 : 4 ≤ m.factorization 5 := by obtain ⟨k, hk⟩ := he5_ev; omega
    apply replace_one_by_one (p := 5) (dp := 2) (q := 13) (dq := 1) hm hp5 hp13 (by omega)
      (by omega) (by norm_num)
    rw [hf13]; simp only [gdivPP]; norm_num
    have h5s : m.factorization 5 - 2 + 1 = m.factorization 5 - 1 := by omega
    rw [h5s]
    zify [show 1 ≤ m.factorization 5 by omega]
    nlinarith
  have he3_ev : Even (m.factorization 3) := even_factorization_of_odd_gdiv hm.1 hodd hp3 (by omega)
  have he3_0 : m.factorization 3 = 0 := by
    by_contra hne
    have he3_2 : 2 ≤ m.factorization 3 := by obtain ⟨k, hk⟩ := he3_ev; omega
    by_cases he5_0 : m.factorization 5 = 0
    · apply replace_one_by_one (p := 3) (dp := 2) (q := 5) (dq := 1) hm hp3 hp5 (by omega)
        he3_2 (by norm_num)
      rw [he5_0]; simp only [gdivPP]; norm_num; omega
    · have he5_2 : 2 ≤ m.factorization 5 := by obtain ⟨k, hk⟩ := he5_ev; omega
      apply replace_two_by_one (p := 3) (dp := 1) (r := 5) (dr := 1) (q := 13) hm hp3 hp5 hp13
        (by omega) (by omega) (by omega) (by omega) (by omega) (by norm_num)
      rw [hf13]; simp only [gdivPP]; norm_num
      have h1 : m.factorization 3 - 1 + 1 = m.factorization 3 := by omega
      have h2 : m.factorization 5 - 1 + 1 = m.factorization 5 := by omega
      rw [h1, h2]
      have ha : 2 * (m.factorization 3 + 1) ≤ 3 * m.factorization 3 := by omega
      have hb : 4 * (m.factorization 5 + 1) ^ 2 ≤ 9 * m.factorization 5 ^ 2 := by nlinarith
      nlinarith
  -- Now m = 2^e2 * 5^e5 with e2 ≤ 4, e5 ∈ {0, 2}!
  have hm_eq : m = 2 ^ m.factorization 2 * 5 ^ m.factorization 5 := by
    have hprod := Nat.prod_factorization_pow_eq_self hm0
    rw [Finsupp.prod, Nat.support_factorization] at hprod
    have hsub2 : m.primeFactors ⊆ ({2, 5} : Finset ℕ) := by
      intro p hp
      have := hsub hp
      simp only [mem_insert, mem_singleton] at this ⊢
      rcases this with rfl | rfl | rfl
      · exact Or.inl rfl
      · exfalso
        have := Nat.Prime.factorization_pos_of_dvd hp3 hm0 (Nat.dvd_of_mem_primeFactors hp)
        omega
      · exact Or.inr rfl
    have hmul := Finset.prod_subset (f := fun p => p ^ m.factorization p) hsub2 (fun p _ hp => by
      have : m.factorization p = 0 := Finsupp.notMem_support_iff.1 (by simpa [Nat.support_factorization] using hp)
      rw [this, pow_zero])
    rw [hmul] at hprod
    rw [Finset.prod_pair (by norm_num)] at hprod
    exact hprod.symm
  have he5_cases : m.factorization 5 = 0 ∨ m.factorization 5 = 2 := by
    obtain ⟨k, hk⟩ := he5_ev; omega
  rcases he5_cases with h5 | h5
  · rw [hm_eq, h5, pow_zero, mul_one, gdiv_prime_pow hp2, gdivPP_two]
    omega
  · by_cases h2_4 : m.factorization 2 = 4
    · exfalso
      have hm400 : m = 400 := by rw [hm_eq, h2_4, h5]; norm_num
      have h390 : gdiv 390 = 96 := by rw [← gdivFast_eq (by norm_num)]; decide
      have h400 : gdiv 400 = 81 := by rw [← gdivFast_eq (by norm_num)]; decide
      exact not_isRec_of_better hm (k := 390) (by norm_num) (by omega) (by rw [hm400, h390, h400]; omega)
    · have h2_le3 : m.factorization 2 ≤ 3 := by omega
      rw [hm_eq, h5, gdiv_mul_of_coprime (pow_pos (by norm_num) _) (by norm_num)
            (Nat.Coprime.pow_left _ (by decide)),
          gdiv_prime_pow hp2, gdiv_prime_pow hp5, gdivPP_two]
      have h5val : gdivPP 5 2 = 9 := by decide
      rw [h5val]; omega

/-- Case 2: `13 ∣ m` is impossible for any odd record `m`. -/
private lemma not_dvd_13_of_odd_rec {m : ℕ} (hm : IsRec m) (hodd : Odd (gdiv m))
    (h13 : 13 ∣ m) : False := by
  have hm0 : m ≠ 0 := Nat.ne_of_gt hm.1
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have hp13 : Nat.Prime 13 := by decide
  have hpf_ne : m.primeFactors.Nonempty := ⟨13, Nat.mem_primeFactors.2 ⟨hp13, h13, hm0⟩⟩
  let R := m.primeFactors.max' hpf_ne
  have hR_mem : R ∈ m.primeFactors := Finset.max'_mem _ hpf_ne
  have hR_prime : R.Prime := Nat.prime_of_mem_primeFactors hR_mem
  have hR_ge13 : 13 ≤ R := Finset.le_max' _ 13 (Nat.mem_primeFactors.2 ⟨hp13, h13, hm0⟩)
  have hR_ev : Even (m.factorization R) := even_factorization_of_odd_gdiv hm.1 hodd hR_prime (by omega)
  have hR_pos : 0 < m.factorization R :=
    Nat.Prime.factorization_pos_of_dvd hR_prime hm0 (Nat.dvd_of_mem_primeFactors hR_mem)
  have hR_e2 : 2 ≤ m.factorization R := by obtain ⟨k, hk⟩ := hR_ev; omega
  have hgt_not_dvd : ∀ q, q.Prime → R < q → ¬ q ∣ m := by
    intro q hq hRq hqm
    have hle : q ≤ R := Finset.le_max' _ q (Nat.mem_primeFactors.2 ⟨hq, hqm, hm0⟩)
    omega
  -- First, 13 | m forces e_2 ≥ 2 (replace 13 by 2^3 = 8)
  have he2_ge2 : 2 ≤ m.factorization 2 := by
    by_contra hlt; push Not at hlt
    have h13_ev : Even (m.factorization 13) := even_factorization_of_odd_gdiv hm.1 hodd hp13 (by omega)
    have h13_pos := Nat.Prime.factorization_pos_of_dvd hp13 hm0 h13
    have h13_2 : 2 ≤ m.factorization 13 := by obtain ⟨k, hk⟩ := h13_ev; omega
    apply replace_one_by_one (p := 13) (dp := 1) (q := 2) (dq := 3) hm hp13 hp2 (by omega)
      (by omega) (by norm_num)
    have hr := gdivPP_odd_ge_two_ratio_1 (p := 13) (by omega) (by norm_num) h13_2
    rw [gdivPP_two, gdivPP_two]
    nlinarith [gdivPP_pos 13 (m.factorization 13 - 1)]
  have hR_mod4 : R % 4 = 1 ∨ R % 4 = 3 := by
    rcases hR_prime.eq_two_or_odd with h | h <;> omega
  rcases hR_mod4 with hR1 | hR3
  · -- R ≡ 1 (mod 4)
    by_cases hRsmall : R < 2 ^ 52
    · obtain ⟨Q, hQpr, hQ1, hQR, hQ2R⟩ := exists_prime_mod_four_eq_one_small hR_ge13 hRsmall
      have hQnd : ¬ Q ∣ m := hgt_not_dvd Q hQpr hQR
      have hfQ : m.factorization Q = 0 := Nat.factorization_eq_zero_of_not_dvd hQnd
      apply replace_two_by_one (p := R) (dp := 1) (r := 2) (dr := 1) (q := Q) hm hR_prime hp2 hQpr
        (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [pow_one, pow_one]; omega)
      rw [hfQ]
      have hr := gdivPP_odd_ge_two_ratio_1 (p := R) (by omega) hR1 hR_e2
      have hQ0 : gdivPP Q 0 = 1 := by simp [gdivPP, show Q ≠ 2 by omega, hQ1]
      have hQ1' : gdivPP Q 1 = 4 := by simp [gdivPP, show Q ≠ 2 by omega, hQ1]
      rw [hQ0, hQ1', gdivPP_two, gdivPP_two]
      have : 2 * (m.factorization 2 - 1) + 1 = 2 * m.factorization 2 - 1 := by omega
      rw [this]
      zify [show 1 ≤ 2 * m.factorization 2 by omega]
      nlinarith [gdivPP_pos R (m.factorization R - 1)]
    · -- R ≥ 2^52
      push Not at hRsmall
      by_cases he2_big : 41 ≤ m.factorization 2
      · obtain ⟨Q, hQpr, hQ1, hQR, hQle⟩ := exists_prime_mod_four_eq_one_large hRsmall
        have hQnd : ¬ Q ∣ m := hgt_not_dvd Q hQpr hQR
        have hfQ : m.factorization Q = 0 := Nat.factorization_eq_zero_of_not_dvd hQnd
        have hQlt : Q < R ^ 1 * 2 ^ 18 := by
          have hne : Q ≠ 2 ^ 18 * R := by
            intro heq
            have : Q % 4 = 0 := by rw [heq]; omega
            omega
          rw [pow_one, mul_comm]; omega
        apply replace_two_by_one (p := R) (dp := 1) (r := 2) (dr := 18) (q := Q) hm hR_prime hp2 hQpr
          (by omega) (by omega) (by omega) (by omega) (by omega) hQlt
        rw [hfQ]
        have hr := gdivPP_odd_ge_two_ratio_1 (p := R) (by omega) hR1 hR_e2
        have hQ0 : gdivPP Q 0 = 1 := by simp [gdivPP, show Q ≠ 2 by omega, hQ1]
        have hQ1' : gdivPP Q 1 = 4 := by simp [gdivPP, show Q ≠ 2 by omega, hQ1]
        rw [hQ0, hQ1', gdivPP_two, gdivPP_two]
        have : 2 * (m.factorization 2 - 18) + 1 = 2 * m.factorization 2 - 35 := by omega
        rw [this]
        zify [show 35 ≤ 2 * m.factorization 2 by omega]
        nlinarith [gdivPP_pos R (m.factorization R - 1)]
      · -- e_2 ≤ 40: replace R (≥ 2^52) by 2^51!
        push Not at he2_big
        apply replace_one_by_one (p := R) (dp := 1) (q := 2) (dq := 51) hm hR_prime hp2 (by omega)
          (by omega) (by rw [pow_one]; omega)
        have hr := gdivPP_odd_ge_two_ratio_1 (p := R) (by omega) hR1 hR_e2
        rw [gdivPP_two, gdivPP_two]
        nlinarith [gdivPP_pos R (m.factorization R - 1)]
  · -- R ≡ 3 (mod 4): since 13 ≤ R and 13 % 4 = 1, we have R ≥ 19!
    have hR19 : 19 ≤ R := by
      have hne15 : R ≠ 15 := fun h => by rw [h] at hR_prime; norm_num at hR_prime
      omega
    -- Replace R by 2^4 = 16 to get e_2 ≥ 8!
    have he2_ge8 : 8 ≤ m.factorization 2 := by
      by_contra hlt; push Not at hlt
      apply replace_one_by_one (p := R) (dp := 1) (q := 2) (dq := 4) hm hR_prime hp2 (by omega)
        (by omega) (by rw [pow_one]; omega)
      have hr := gdivPP_odd_ge_two_ratio_3 (p := R) (by omega) (by omega) hR_e2
      rw [gdivPP_two, gdivPP_two]
      nlinarith [gdivPP_pos R (m.factorization R - 1)]
    -- Ordinary Bertrand gives a prime q in (R, 2*R)!
    obtain ⟨q, hqpr, hRq, hq2R⟩ := Nat.exists_prime_lt_and_le_two_mul R (by omega)
    have hqlt : q < R ^ 1 * 2 ^ 1 := by
      have hne : q ≠ 2 * R := by
        intro heq
        rcases hqpr.eq_two_or_odd with h | h <;> omega
      rw [pow_one, pow_one, mul_comm]; omega
    have hqnd : ¬ q ∣ m := hgt_not_dvd q hqpr hRq
    have hfq : m.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hqnd
    apply replace_two_by_one (p := R) (dp := 1) (r := 2) (dr := 1) (q := q) hm hR_prime hp2 hqpr
      (by omega) (by omega) (by omega) (by omega) (by omega) hqlt
    rw [hfq]
    have hr := gdivPP_odd_ge_two_ratio_3 (p := R) (by omega) (by omega) hR_e2
    have hq0 : gdivPP q 0 = 1 := by simp [gdivPP, show q ≠ 2 by omega]
    have hq1 : 2 ≤ gdivPP q 1 := by simp [gdivPP, show q ≠ 2 by omega]; split_ifs <;> norm_num
    rw [hq0, gdivPP_two, gdivPP_two]
    have : 2 * (m.factorization 2 - 1) + 1 = 2 * m.factorization 2 - 1 := by omega
    rw [this]
    have hposR := gdivPP_pos R (m.factorization R - 1)
    have hstep : gdivPP R (m.factorization R) * (2 * m.factorization 2 + 1) ≤
        gdivPP R (m.factorization R - 1) * (2 * m.factorization 2 - 1) * 2 := by
      zify [show 1 ≤ 2 * m.factorization 2 by omega]
      nlinarith
    calc gdivPP R (m.factorization R) * (2 * m.factorization 2 + 1) * 1
        = gdivPP R (m.factorization R) * (2 * m.factorization 2 + 1) := mul_one _
      _ ≤ gdivPP R (m.factorization R - 1) * (2 * m.factorization 2 - 1) * 2 := hstep
      _ ≤ gdivPP R (m.factorization R - 1) * (2 * m.factorization 2 - 1) * gdivPP q 1 :=
          Nat.mul_le_mul_left _ hq1

private lemma odd_rec_le_63 {m : ℕ} (hm : IsRec m) (hodd : Odd (gdiv m)) : gdiv m ≤ 63 := by
  by_cases h13 : 13 ∣ m
  · exact False.elim (not_dvd_13_of_odd_rec hm hodd h13)
  · exact odd_rec_le_63_of_not_dvd_13 hm hodd h13

end OMA_A302249

theorem OMAParent.parentSolution : type_of% @OMA.S_oeis_a302249.main := by
  refine ⟨OMA_A302249.a_fourteen, fun n _ hodd => ?_⟩
  exact OMA_A302249.odd_rec_le_63
    (Nat.nth_mem_of_infinite OMA_A302249.isRec_infinite (n - 1)) hodd

theorem OMA.solution : OMA.R_oeis_a302249_R1.H2 := by
  have hp := OMAParent.parentSolution
  unfold OMA.R_oeis_a302249_R1.H2
  exact hp.2
