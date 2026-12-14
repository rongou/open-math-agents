import OMAReductions.R_OeisA2407_conjecture_R2
import Mathlib

/-!
# Proper prime powers among differences of consecutive cubes

The Pell identity bounds the number of square values in a dyadic block.
The remaining prime powers are counted by bounding their bases and exponents.
-/

open scoped ArithmeticFunction

namespace OMA.OeisA2407H3

private def value (k : ℕ) : ℕ := 3 * k * (k + 1) + 1

private lemma value_pos (k : ℕ) : 0 < value k := by
  unfold value
  positivity

private lemma value_strictMono : StrictMono value := by
  intro k l hkl
  have h₁ : 3 * k * (k + 1) < 3 * l * (k + 1) :=
    Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have h₂ : 3 * l * (k + 1) ≤ 3 * l * (l + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  exact Nat.add_lt_add_right (h₁.trans_le h₂) 1

private lemma value_le {B k : ℕ} (hB : 0 < B) (hk : k < 2 * B) :
    (value k : ℝ) ≤ (4 * (B : ℝ)) ^ 2 := by
  have h₁ : (k : ℝ) ≤ 2 * B := by exact_mod_cast hk.le
  have h₂ : (k : ℝ) + 1 ≤ 2 * B := by
    exact_mod_cast (show k + 1 ≤ 2 * B by omega)
  have hmul := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  have hB₁ : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hBsquare : (1 : ℝ) ≤ (B : ℝ) ^ 2 := one_le_pow₀ hB₁
  unfold value
  push_cast
  nlinarith only [hmul, hBsquare]

/-- Two Pell solutions with increasing positive second coordinates have a ratio greater than two. -/
private lemma pell_gap {x y u v : ℤ} (hx : 0 ≤ x) (hu : 0 ≤ u) (hy : 0 < y)
    (hyv : y < v) (hxy : x ^ 2 = 3 * y ^ 2 + 1) (huv : u ^ 2 = 3 * v ^ 2 + 1) :
    2 * y < v := by
  by_contra! hgap
  have hv : 0 < v := hy.trans hyv
  have hsq : (x * v) ^ 2 - (u * y) ^ 2 = v ^ 2 - y ^ 2 := by
    calc
      _ = x ^ 2 * v ^ 2 - u ^ 2 * y ^ 2 := by ring
      _ = _ := by rw [hxy, huv]; ring
  have hdiff : 1 ≤ x * v - u * y := by
    have hpos : 0 < v ^ 2 - y ^ 2 := sub_pos.mpr ((sq_lt_sq₀ hy.le hv.le).mpr hyv)
    rw [← hsq] at hpos
    have := (sq_lt_sq₀ (mul_nonneg hu hy.le) (mul_nonneg hx hv.le)).mp (sub_pos.mp hpos)
    omega
  have hyx : y ≤ x :=
    (sq_le_sq₀ hy.le hx).mp (by nlinarith only [hxy, sq_nonneg y])
  have hvu : v ≤ u :=
    (sq_le_sq₀ hv.le hu).mp (by nlinarith only [huv, sq_nonneg v])
  have hle : v ^ 2 ≤ (x * v - u * y) * (x * v + u * y) := calc
    v ^ 2 ≤ (2 * y) * v := by
      simpa only [pow_two] using mul_le_mul_of_nonneg_right hgap hv.le
    _ = y * v + v * y := by ring
    _ ≤ x * v + u * y := add_le_add
      (mul_le_mul_of_nonneg_right hyx hv.le) (mul_le_mul_of_nonneg_right hvu hy.le)
    _ ≤ (x * v - u * y) * (x * v + u * y) := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hdiff (by positivity : 0 ≤ x * v + u * y)
  rw [show (x * v - u * y) * (x * v + u * y) = (x * v) ^ 2 - (u * y) ^ 2 by ring,
    hsq] at hle
  exact (not_le_of_gt (sub_lt_self _ (pow_pos hy _))) hle

private lemma no_two_squares {B k l a b : ℕ} (hk : B ≤ k) (hl : l < 2 * B)
    (hkl : k < l) (ha : a ^ 2 = value k) (hb : b ^ 2 = value l) : False := by
  have ha' : (a : ℤ) ^ 2 = 3 * (k : ℤ) * ((k : ℤ) + 1) + 1 := by
    exact_mod_cast ha
  have hb' : (b : ℤ) ^ 2 = 3 * (l : ℤ) * ((l : ℤ) + 1) + 1 := by
    exact_mod_cast hb
  have hgap := pell_gap (x := 2 * (a : ℤ)) (y := 2 * (k : ℤ) + 1)
    (u := 2 * (b : ℤ)) (v := 2 * (l : ℤ) + 1) (by positivity) (by positivity)
    (by positivity) (by omega) (by nlinarith only [ha']) (by nlinarith only [hb'])
  omega

private lemma log_le_scale {x t : ℝ} (hx : 0 < x) (ht : 0 < t)
    (hle : x ≤ t ^ 18) : Real.log x ≤ 18 * t := by
  calc
    Real.log x ≤ Real.log (t ^ 18) := Real.log_le_log hx hle
    _ = 18 * Real.log t := by simp [Real.log_pow]
    _ ≤ 18 * t := by linarith only [Real.log_le_sub_one_of_pos ht]

private lemma power_bounds {p e n : ℕ} {t : ℝ} (ht : 1 ≤ t)
    (hp : 2 ≤ p) (he : 3 ≤ e) (hpow : p ^ e = n) (hn : (n : ℝ) ≤ t ^ 18) :
    p ≤ ⌊t ^ 6⌋₊ ∧ e ≤ ⌊36 * t⌋₊ := by
  have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp₁ : (1 : ℝ) ≤ p := (by norm_num : (1 : ℝ) ≤ 2).trans hp₂
  have hpow' : (p : ℝ) ^ e = n := by exact_mod_cast hpow
  have htpos : 0 < t := zero_lt_one.trans_le ht
  constructor
  · apply Nat.le_floor
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (3 : ℕ) ≠ 0)).mp
    calc
      (p : ℝ) ^ 3 ≤ (p : ℝ) ^ e := pow_le_pow_right₀ hp₁ he
      _ = (n : ℝ) := hpow'
      _ ≤ t ^ 18 := hn
      _ = (t ^ 6) ^ 3 := by rw [← pow_mul]
  · apply Nat.le_floor
    have hlog₂ : (1 / 2 : ℝ) ≤ Real.log 2 := by
      convert Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num) using 1
      norm_num
    have hlogp := hlog₂.trans (Real.log_le_log (by norm_num) hp₂)
    have h₁ := mul_le_mul_of_nonneg_left hlogp (show 0 ≤ (e : ℝ) by positivity)
    have h₂ : (e : ℝ) * Real.log p ≤ 18 * t := by
      rw [← Real.log_pow, hpow']
      exact log_le_scale (by rw [← hpow']; positivity) htpos hn
    linarith only [h₁, h₂]

/-- Every value with a power representation of exponent at least three is in the image
of a rectangle of possible bases and exponents. -/
private lemma higher_card_le {s : Finset ℕ} {t : ℝ} (ht : 1 ≤ t)
    (hpow : ∀ k ∈ s, ∃ p e : ℕ, 2 ≤ p ∧ 3 ≤ e ∧ p ^ e = value k)
    (hsize : ∀ k ∈ s, (value k : ℝ) ≤ t ^ 18) :
    (s.card : ℝ) ≤ 36 * t ^ 7 := by
  let R : Finset (ℕ × ℕ) := (Finset.Icc 1 ⌊t ^ 6⌋₊) ×ˢ (Finset.Icc 1 ⌊36 * t⌋₊)
  let powers := R.image fun pe => pe.1 ^ pe.2
  have hmem : Set.MapsTo value (s : Set ℕ) (powers : Set ℕ) := by
    intro k hk
    obtain ⟨p, e, hp, he, heq⟩ := hpow k hk
    obtain ⟨hp', he'⟩ := power_bounds ht hp he heq (hsize k hk)
    change value k ∈ R.image _
    refine Finset.mem_image.mpr ⟨(p, e), ?_, heq⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hp'⟩,
      Finset.mem_Icc.mpr ⟨by omega, he'⟩⟩
  have hcard : s.card ≤ R.card :=
    (Finset.card_le_card_of_injOn value hmem value_strictMono.injective.injOn).trans
      Finset.card_image_le
  have hcardR : R.card = ⌊t ^ 6⌋₊ * ⌊36 * t⌋₊ := by
    simp [R, Finset.card_product, Nat.card_Icc]
  rw [hcardR] at hcard
  calc
    (s.card : ℝ) ≤ (⌊t ^ 6⌋₊ : ℝ) * (⌊36 * t⌋₊ : ℝ) := by exact_mod_cast hcard
    _ ≤ t ^ 6 * (36 * t) := mul_le_mul
      (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity)) (by positivity) (by positivity)
    _ = 36 * t ^ 7 := by ring

end OMA.OeisA2407H3

open OMA.OeisA2407H3 in
theorem OMA.solution : OMA.R_OeisA2407_conjecture_R2.H3 := by
  classical
  intro ε hε
  let C : ℝ := 18 * (1 + 36)
  obtain ⟨D, hD⟩ := exists_nat_ge (max 1 (4 * C / ε))
  refine ⟨D ^ 9, ?_⟩
  intro B hB
  have hD₁ : (1 : ℝ) ≤ D := (le_max_left _ _).trans hD
  have hDpos : 0 < D := by exact_mod_cast hD₁
  have hBpos : 0 < B := (pow_pos hDpos 9).trans_le hB
  have hB₁ : (1 : ℝ) ≤ B := by exact_mod_cast hBpos
  let t : ℝ := (4 * (B : ℝ)) ^ ((9 : ℝ)⁻¹)
  have ht : 1 ≤ t := Real.one_le_rpow (by linarith only [hB₁]) (by norm_num)
  have ht9 : t ^ 9 = 4 * (B : ℝ) := by
    exact Real.rpow_inv_natCast_pow (by positivity) (by decide)
  have hDt : (D : ℝ) ≤ t := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (9 : ℕ) ≠ 0)).mp
    rw [ht9]
    have hBD : (D : ℝ) ^ 9 ≤ B := by exact_mod_cast hB
    linarith only [hBD, hB₁]
  have hCt : C ≤ ε * t / 4 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4), mul_comm C, mul_comm ε]
    exact (div_le_iff₀ hε).mp ((le_max_right _ _).trans (hD.trans hDt))

  let block := Finset.Ico B (2 * B)
  let nonprimes := block.filter fun k => ¬ (value k).Prime
  let support := nonprimes.filter fun k => IsPrimePow (value k)
  let square : ℕ → Prop := fun k => ∃ a : ℕ, a ^ 2 = value k
  let squares := support.filter square
  let higher := support.filter fun k => ¬ square k
  have hsupport (k : ℕ) (hk : k ∈ support) :
      k ∈ block ∧ ¬ (value k).Prime ∧ IsPrimePow (value k) := by
    simpa only [support, nonprimes, Finset.mem_filter, and_assoc] using hk
  have hsize {k : ℕ} (hk : k ∈ support) : (value k : ℝ) ≤ t ^ 18 := calc
    _ ≤ (4 * (B : ℝ)) ^ 2 := value_le hBpos (Finset.mem_Ico.mp (hsupport k hk).1).2
    _ = (t ^ 9) ^ 2 := by rw [ht9]
    _ = t ^ 18 := by rw [← pow_mul]
  have hsquares : squares.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro k hk l hl
    obtain ⟨hk, a, ha⟩ : k ∈ support ∧ square k := Finset.mem_filter.mp hk
    obtain ⟨hl, b, hb⟩ : l ∈ support ∧ square l := Finset.mem_filter.mp hl
    have hk' := Finset.mem_Ico.mp (hsupport k hk).1
    have hl' := Finset.mem_Ico.mp (hsupport l hl).1
    rcases lt_trichotomy k l with hkl | hkl | hlk
    · exact (no_two_squares hk'.1 hl'.2 hkl ha hb).elim
    · exact hkl
    · exact (no_two_squares hl'.1 hk'.2 hlk hb ha).elim
  have hhigher : (higher.card : ℝ) ≤ 36 * t ^ 7 := by
    refine higher_card_le ht ?_ fun _ hk => hsize (Finset.mem_filter.mp hk).1
    intro k hk
    obtain ⟨hk, hnsquare⟩ : k ∈ support ∧ ¬ square k := Finset.mem_filter.mp hk
    obtain ⟨_, hnprime, hprimepow⟩ := hsupport k hk
    obtain ⟨p, e, hp, he, heq⟩ := (isPrimePow_nat_iff _).mp hprimepow
    have he₃ : 3 ≤ e := by
      by_contra! hlt
      have h : e = 1 ∨ e = 2 := by omega
      rcases h with rfl | rfl
      · exact hnprime (by rw [← heq, pow_one]; exact hp)
      · exact hnsquare ⟨p, heq⟩
    exact ⟨p, e, hp.two_le, he₃, heq⟩
  have hcard : (support.card : ℝ) ≤ (1 + 36) * t ^ 7 := by
    have hsplit : squares.card + higher.card = support.card :=
      Finset.card_filter_add_card_filter_not square
    have hsquares' : (squares.card : ℝ) ≤ 1 := by exact_mod_cast hsquares
    rw [← hsplit, Nat.cast_add]
    linarith only [hsquares', hhigher, (one_le_pow₀ ht : (1 : ℝ) ≤ t ^ 7)]

  change (∑ k ∈ nonprimes, Λ (value k)) ≤ ε * (B : ℝ)
  have hsum : (∑ k ∈ support, Λ (value k)) = ∑ k ∈ nonprimes, Λ (value k) := by
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro k hk hnot
    exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr fun h =>
      hnot (Finset.mem_filter.mpr ⟨hk, h⟩)
  rw [← hsum]
  calc
    _ ≤ ∑ _k ∈ support, 18 * t := by
      refine Finset.sum_le_sum fun k hk => ArithmeticFunction.vonMangoldt_le_log.trans ?_
      exact log_le_scale (by exact_mod_cast value_pos k) (zero_lt_one.trans_le ht) (hsize hk)
    _ = (support.card : ℝ) * (18 * t) := by simp
    _ ≤ ((1 + 36) * t ^ 7) * (18 * t) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = C * t ^ 8 := by dsimp [C]; ring
    _ ≤ (ε * t / 4) * t ^ 8 := mul_le_mul_of_nonneg_right hCt (by positivity)
    _ = ε * (B : ℝ) := by
      calc
        _ = ε * t ^ 9 / 4 := by ring
        _ = _ := by rw [ht9]; ring
