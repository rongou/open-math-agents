import OMAReductions.R_oeis_a094740_R1

/-!
# Proof of `oeis-a094740.R1.H2`

We prove Jacobi's two-square representation count via unique factorization in `GaussianInt`,
the elementary conductor factor bounds `5*b ≤ 2*f` (for `m = 1, 5 < f`) and `5*b ≤ 3*f`
(for `m > 1, 1 < f`), and Gauss's genus divisibility `2^j ∣ classNumber m` via a free action
of `(ℤ/2ℤ)^j` on primitive reduced binary quadratic forms of discriminant `-4m` induced by
multiplication with ramified prime ideals in `ℤ[√(-m)]`.
-/

namespace OMA_A094740_H2

open Finset

/-! ## Part 1: Jacobi's two-square formula via `GaussianInt` -/

/-- Pairs `(x, y) ∈ ℤ × ℤ` with `x^2 + y^2 = n`. -/
def sqPairs (n : ℕ) : Set (ℤ × ℤ) := {p | (n : ℤ) = p.1 ^ 2 + p.2 ^ 2}

/-- First-quadrant Gaussian integers of norm `n` (canonical associate representatives). -/
def firstQuad (n : ℕ) : Set GaussianInt :=
  {z : GaussianInt | z.norm = (n : ℤ) ∧ 0 < z.re ∧ 0 ≤ z.im}

/-- Canonical unit rotation sending any nonzero `z : GaussianInt` into the first quadrant. -/
def toQuadUnit (z : GaussianInt) : GaussianInt :=
  if 0 < z.re ∧ 0 ≤ z.im then 1
  else if z.re ≤ 0 ∧ 0 < z.im then ⟨0, -1⟩
  else if z.re < 0 ∧ z.im ≤ 0 then -1
  else ⟨0, 1⟩

lemma gauss_norm_pow (z : GaussianInt) (k : ℕ) : (z ^ k).norm = z.norm ^ k := by
  induction k with
  | zero => simp [Zsqrtd.norm_def]
  | succ k ih => rw [pow_succ, pow_succ, Zsqrtd.norm_mul, ih]

lemma gauss_norm_nonneg (z : GaussianInt) : 0 ≤ z.norm := by
  simp [Zsqrtd.norm_def]; nlinarith

lemma gauss_norm_dvd_of_dvd {a b : GaussianInt} (h : a ∣ b) : a.norm ∣ b.norm := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨c.norm, Zsqrtd.norm_mul a c⟩

lemma gauss_mul_star_eq_norm (z : GaussianInt) : z * star z = (z.norm : GaussianInt) := by
  ext <;> (simp [Zsqrtd.norm_def]; try ring)

lemma toQuadUnit_isUnit (z : GaussianInt) : IsUnit (toQuadUnit z) := by
  unfold toQuadUnit
  split_ifs
  · exact isUnit_one
  · exact isUnit_iff_exists_inv.mpr ⟨⟨0, 1⟩, by ext <;> simp⟩
  · exact isUnit_one.neg
  · exact isUnit_iff_exists_inv.mpr ⟨⟨0, -1⟩, by ext <;> simp⟩

lemma toQuadUnit_norm (z : GaussianInt) : (toQuadUnit z).norm = 1 := by
  unfold toQuadUnit
  split_ifs <;> simp [Zsqrtd.norm_def]

lemma associated_toQuad (z : GaussianInt) : Associated (toQuadUnit z * z) z := by
  refine ⟨(toQuadUnit_isUnit z).unit⁻¹, ?_⟩
  rw [mul_comm (toQuadUnit z) z, mul_assoc, (toQuadUnit_isUnit z).mul_val_inv, mul_one]

lemma int_sq_eq_one_or_zero {x y : ℤ} (h : x * x + y * y = 1) :
    (x = 1 ∧ y = 0) ∨ (x = -1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = -1) := by
  have hx : -1 ≤ x ∧ x ≤ 1 := by constructor <;> nlinarith
  have hy : -1 ≤ y ∧ y ≤ 1 := by constructor <;> nlinarith
  have hx' : x = -1 ∨ x = 0 ∨ x = 1 := by omega
  have hy' : y = -1 ∨ y = 0 ∨ y = 1 := by omega
  rcases hx' with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl <;> simp_all

lemma isUnit_gauss_iff (u : GaussianInt) :
    IsUnit u ↔ u = 1 ∨ u = -1 ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩ := by
  constructor
  · intro hu
    have hn : u.norm = 1 := by
      obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
      have h1 : u.norm * v.norm = 1 := by
        rw [← Zsqrtd.norm_mul, hv]; simp [Zsqrtd.norm_def]
      have hnn := gauss_norm_nonneg u
      have hle : u.norm ≤ 1 := Int.le_of_dvd (by decide) ⟨v.norm, h1.symm⟩
      have hne : u.norm ≠ 0 := by intro h0; rw [h0, zero_mul] at h1; norm_num at h1
      omega
    simp only [Zsqrtd.norm_def, neg_mul, one_mul, sub_neg_eq_add] at hn
    rcases int_sq_eq_one_or_zero hn with ⟨hr, hi⟩ | ⟨hr, hi⟩ | ⟨hr, hi⟩ | ⟨hr, hi⟩
    · left; ext <;> simp [hr, hi]
    · right; left; ext <;> simp [hr, hi]
    · right; right; left; ext <;> simp [hr, hi]
    · right; right; right; ext <;> simp [hr, hi]
  · rintro (rfl | rfl | rfl | rfl)
    · exact isUnit_one
    · exact isUnit_one.neg
    · exact isUnit_iff_exists_inv.mpr ⟨⟨0, -1⟩, by ext <;> simp⟩
    · exact isUnit_iff_exists_inv.mpr ⟨⟨0, 1⟩, by ext <;> simp⟩

lemma isUnit_gauss_iff_norm_eq_one (u : GaussianInt) : IsUnit u ↔ u.norm = 1 := by
  constructor
  · intro hu
    rcases (isUnit_gauss_iff u).mp hu with rfl | rfl | rfl | rfl <;> simp [Zsqrtd.norm_def]
  · intro hn
    have hinv : u * star u = 1 := by
      ext <;> (simp [Zsqrtd.norm_def] at hn ⊢; try linarith)
    exact isUnit_iff_exists_inv.mpr ⟨star u, hinv⟩

lemma toQuad_mem {n : ℕ} (hn : 0 < n) {z : GaussianInt} (hz : z.norm = (n : ℤ)) :
    toQuadUnit z * z ∈ firstQuad n := by
  have hne : z.re ≠ 0 ∨ z.im ≠ 0 := by
    by_contra h
    push Not at h
    have : z.norm = 0 := by simp [Zsqrtd.norm_def, h.1, h.2]
    omega
  refine ⟨by rw [Zsqrtd.norm_mul, toQuadUnit_norm, one_mul, hz], ?_, ?_⟩ <;>
  · unfold toQuadUnit
    split_ifs <;> (simp_all; try omega)

lemma firstQuad_unique_associated {n : ℕ} {z w : GaussianInt}
    (hz : z ∈ firstQuad n) (hw : w ∈ firstQuad n) (ha : Associated z w) : z = w := by
  obtain ⟨u, rfl⟩ := ha
  have hu := (isUnit_gauss_iff (u : GaussianInt)).mp u.isUnit
  rcases hz with ⟨_, hz1, hz2⟩
  rcases hw with ⟨_, hw1, hw2⟩
  rcases hu with h | h | h | h <;> rw [h] at hw1 hw2 ⊢
  · simp
  · simp at hw1 hw2; omega
  · simp at hw1 hw2; omega
  · simp at hw1 hw2; omega

lemma firstQuad_finite (n : ℕ) : (firstQuad n).Finite := by
  have hbox : (Set.Icc (-(n : ℤ)) n ×ˢ Set.Icc (-(n : ℤ)) n).Finite :=
    (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  have hsub : (fun z : GaussianInt => (z.re, z.im)) '' firstQuad n ⊆
      Set.Icc (-(n : ℤ)) n ×ˢ Set.Icc (-(n : ℤ)) n := by
    rintro _ ⟨z, ⟨hz, _, _⟩, rfl⟩
    simp only [Zsqrtd.norm_def, neg_mul, one_mul, sub_neg_eq_add] at hz
    have hb : ∀ x : ℤ, x ^ 2 ≤ (n : ℤ) → -(n : ℤ) ≤ x ∧ x ≤ n := by
      intro x hx
      have hna : x.natAbs ^ 2 ≤ n := by
        exact_mod_cast (by rwa [Int.natAbs_pow_two] : (x.natAbs : ℤ) ^ 2 ≤ n)
      have hle : x.natAbs ≤ n := (Nat.le_self_pow (by decide : 2 ≠ 0) x.natAbs).trans hna
      have : (x.natAbs : ℤ) ≤ n := by exact_mod_cast hle
      constructor <;> omega
    exact ⟨hb z.re (by nlinarith), hb z.im (by nlinarith)⟩
  exact Set.Finite.of_finite_image (hbox.subset hsub) (fun a _ b _ h => by
    ext
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h)

lemma sqPairs_ncard_eq_four_mul {n : ℕ} (hn : 0 < n) :
    (sqPairs n).ncard = 4 * (firstQuad n).ncard := by
  let U : Finset GaussianInt := {1, -1, ⟨0, 1⟩, ⟨0, -1⟩}
  have hU4 : U.card = 4 := by decide
  let f : GaussianInt × GaussianInt → ℤ × ℤ := fun p => ((p.1 * p.2).re, (p.1 * p.2).im)
  have hbij : Set.BijOn f ((U : Set GaussianInt) ×ˢ firstQuad n) (sqPairs n) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨u, z⟩ ⟨hu, hz⟩
      have hun : u.norm = 1 := by
        simp only [U, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl <;> simp [Zsqrtd.norm_def]
      change (n : ℤ) = (u * z).re ^ 2 + (u * z).im ^ 2
      have := Zsqrtd.norm_mul u z
      rw [hun, one_mul, hz.1] at this
      simp only [Zsqrtd.norm_def, neg_mul, one_mul, sub_neg_eq_add] at this
      linarith
    · rintro ⟨u₁, z₁⟩ ⟨hu₁, hz₁⟩ ⟨u₂, z₂⟩ ⟨hu₂, hz₂⟩ heq
      have hmul : u₁ * z₁ = u₂ * z₂ := by
        ext
        · exact congrArg Prod.fst heq
        · exact congrArg Prod.snd heq
      have hu₁' : IsUnit u₁ := (isUnit_gauss_iff u₁).mpr (by simpa [U] using hu₁)
      have hu₂' : IsUnit u₂ := (isUnit_gauss_iff u₂).mpr (by simpa [U] using hu₂)
      have hass : Associated z₁ z₂ := by
        refine ⟨hu₁'.unit * hu₂'.unit⁻¹, ?_⟩
        rw [Units.val_mul, IsUnit.unit_spec, ← mul_assoc, mul_comm z₁ u₁, hmul,
          mul_comm u₂ z₂, mul_assoc, hu₂'.mul_val_inv, mul_one]
      have hz : z₁ = z₂ := firstQuad_unique_associated hz₁ hz₂ hass
      subst hz
      have hne : z₁ ≠ 0 := by intro h0; rw [h0] at hz₁; simp [firstQuad, Zsqrtd.norm_def] at hz₁
      have hu : u₁ = u₂ := mul_right_cancel₀ hne hmul
      exact Prod.ext hu rfl
    · rintro ⟨x, y⟩ hxy
      let z : GaussianInt := ⟨x, y⟩
      have hzn : z.norm = (n : ℤ) := by
        change (n : ℤ) = x ^ 2 + y ^ 2 at hxy
        simp [z, Zsqrtd.norm_def]; linarith
      let u := toQuadUnit z
      have hu_unit := toQuadUnit_isUnit z
      obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu_unit
      have hv_mem : v ∈ (U : Set GaussianInt) := by
        have hv_unit : IsUnit v := isUnit_iff_exists_inv.mpr ⟨u, by rw [mul_comm, hv]⟩
        simpa [U] using (isUnit_gauss_iff v).mp hv_unit
      refine ⟨(v, u * z), ⟨hv_mem, toQuad_mem hn hzn⟩, ?_⟩
      change ((v * (u * z)).re, (v * (u * z)).im) = (x, y)
      have hvu : v * (u * z) = z := by rw [← mul_assoc, mul_comm v u, hv, one_mul]
      rw [hvu]
  rw [← hbij.ncard_eq, Set.ncard_prod, Set.ncard_coe_finset, hU4]

lemma isCoprime_of_dvd_left {R : Type*} [CommRing R] {a a' b : R}
    (hd : a' ∣ a) (h : IsCoprime a b) : IsCoprime a' b := by
  obtain ⟨c, rfl⟩ := hd
  obtain ⟨x, y, hxy⟩ := h
  exact ⟨x * c, y, by linear_combination hxy⟩

lemma isCoprime_of_dvd_right {R : Type*} [CommRing R] {a b b' : R}
    (hd : b' ∣ b) (h : IsCoprime a b) : IsCoprime a b' :=
  (isCoprime_of_dvd_left hd h.symm).symm

lemma gauss_isCoprime_of_norm_coprime {a b : GaussianInt}
    (h : IsCoprime a.norm b.norm) : IsCoprime a b := by
  have hg : IsUnit (EuclideanDomain.gcd a b) := by
    rw [isUnit_gauss_iff_norm_eq_one]
    have hd1 : (EuclideanDomain.gcd a b).norm ∣ a.norm :=
      gauss_norm_dvd_of_dvd (EuclideanDomain.gcd_dvd_left a b)
    have hd2 : (EuclideanDomain.gcd a b).norm ∣ b.norm :=
      gauss_norm_dvd_of_dvd (EuclideanDomain.gcd_dvd_right a b)
    have h1 : (EuclideanDomain.gcd a b).norm ∣ 1 := by
      obtain ⟨x, y, hxy⟩ := h
      have hadd := dvd_add (dvd_mul_of_dvd_right hd1 x) (dvd_mul_of_dvd_right hd2 y)
      rwa [hxy] at hadd
    have hnn := gauss_norm_nonneg (EuclideanDomain.gcd a b)
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one h1) with heq | heq <;> omega
  obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp hg
  refine ⟨u * EuclideanDomain.gcdA a b, u * EuclideanDomain.gcdB a b, ?_⟩
  calc u * EuclideanDomain.gcdA a b * a + u * EuclideanDomain.gcdB a b * b
      = u * (a * EuclideanDomain.gcdA a b + b * EuclideanDomain.gcdB a b) := by ring
    _ = u * EuclideanDomain.gcd a b := by rw [← EuclideanDomain.gcd_eq_gcd_ab]
    _ = 1 := by rw [mul_comm, hu]

lemma firstQuad_one : (firstQuad 1).ncard = 1 := by
  have h : firstQuad 1 = {1} := by
    ext z
    simp only [firstQuad, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hn, hr, hi⟩
      have hu := (isUnit_gauss_iff z).mp ((isUnit_gauss_iff_norm_eq_one z).mpr hn)
      rcases hu with rfl | rfl | rfl | rfl <;> simp at hr hi ⊢
    · rintro rfl; simp [Zsqrtd.norm_def]
  rw [h, Set.ncard_singleton]

lemma firstQuad_mul_of_coprime {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) :
    (firstQuad (a * b)).ncard = (firstQuad a).ncard * (firstQuad b).ncard := by
  let f : GaussianInt × GaussianInt → GaussianInt := fun p => toQuadUnit (p.1 * p.2) * (p.1 * p.2)
  have hcopZ : IsCoprime (a : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  have hbij : Set.BijOn f (firstQuad a ×ˢ firstQuad b) (firstQuad (a * b)) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨u, v⟩ ⟨hu, hv⟩
      apply toQuad_mem (Nat.mul_pos ha hb)
      rw [Zsqrtd.norm_mul, hu.1, hv.1]; push_cast; rfl
    · rintro ⟨u₁, v₁⟩ ⟨hu₁, hv₁⟩ ⟨u₂, v₂⟩ ⟨hu₂, hv₂⟩ heq
      have hass : Associated (u₁ * v₁) (u₂ * v₂) := by
        have h1 : Associated (f (u₁, v₁)) (u₁ * v₁) := associated_toQuad (u₁ * v₁)
        have h2 : Associated (f (u₂, v₂)) (u₂ * v₂) := associated_toQuad (u₂ * v₂)
        rw [heq] at h1
        exact h1.symm.trans h2
      have hcop12 : IsCoprime u₁ v₂ := gauss_isCoprime_of_norm_coprime (by rw [hu₁.1, hv₂.1]; exact hcopZ)
      have hcop21 : IsCoprime u₂ v₁ := gauss_isCoprime_of_norm_coprime (by rw [hu₂.1, hv₁.1]; exact hcopZ)
      have hd12 : u₁ ∣ u₂ := hcop12.dvd_of_dvd_mul_right (dvd_trans (dvd_mul_right u₁ v₁) hass.dvd)
      have hd21 : u₂ ∣ u₁ := hcop21.dvd_of_dvd_mul_right (dvd_trans (dvd_mul_right u₂ v₂) hass.symm.dvd)
      have hu : u₁ = u₂ := firstQuad_unique_associated hu₁ hu₂ (associated_of_dvd_dvd hd12 hd21)
      subst hu
      have hne : u₁ ≠ 0 := by intro h0; rw [h0] at hu₁; simp [firstQuad, Zsqrtd.norm_def] at hu₁
      have hv_ass : Associated v₁ v₂ := by
        obtain ⟨c, hc⟩ := hass
        refine ⟨c, mul_left_cancel₀ hne ?_⟩
        calc u₁ * (v₁ * c) = (u₁ * v₁) * c := by ring
          _ = u₁ * v₂ := hc
      exact Prod.ext rfl (firstQuad_unique_associated hv₁ hv₂ hv_ass)
    · intro z hz
      have hcop_ab : IsCoprime (a : GaussianInt) (b : GaussianInt) := by
        obtain ⟨x, y, hxy⟩ := hcopZ
        refine ⟨(x : GaussianInt), (y : GaussianInt), ?_⟩
        exact_mod_cast hxy
      have hzdvd : z ∣ (a : GaussianInt) * (b : GaussianInt) := by
        refine ⟨star z, ?_⟩
        rw [gauss_mul_star_eq_norm, hz.1]; push_cast; rfl
      let u0 := EuclideanDomain.gcd z (a : GaussianInt)
      let v0 := EuclideanDomain.gcd z (b : GaussianInt)
      have hcop_uv : IsCoprime u0 v0 :=
        isCoprime_of_dvd_left (EuclideanDomain.gcd_dvd_right _ _)
          (isCoprime_of_dvd_right (EuclideanDomain.gcd_dvd_right _ _) hcop_ab)
      have huv_dvd : u0 * v0 ∣ z :=
        hcop_uv.mul_dvd (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_left _ _)
      have hz_dvd : z ∣ u0 * v0 := by
        have : u0 * v0 = (z * EuclideanDomain.gcdA z a + a * EuclideanDomain.gcdB z a) *
            (z * EuclideanDomain.gcdA z b + b * EuclideanDomain.gcdB z b) := by
          rw [← EuclideanDomain.gcd_eq_gcd_ab, ← EuclideanDomain.gcd_eq_gcd_ab]
        rw [this]
        have hexp : (z * EuclideanDomain.gcdA z a + a * EuclideanDomain.gcdB z a) *
            (z * EuclideanDomain.gcdA z b + b * EuclideanDomain.gcdB z b) =
            z * (z * EuclideanDomain.gcdA z a * EuclideanDomain.gcdA z b +
                 b * EuclideanDomain.gcdA z a * EuclideanDomain.gcdB z b +
                 a * EuclideanDomain.gcdB z a * EuclideanDomain.gcdA z b) +
            (a * b) * (EuclideanDomain.gcdB z a * EuclideanDomain.gcdB z b) := by ring
        rw [hexp]
        exact dvd_add (dvd_mul_right z _) (dvd_mul_of_dvd_left hzdvd _)
      have hass : Associated (u0 * v0) z := associated_of_dvd_dvd huv_dvd hz_dvd
      have hnorm_prod : u0.norm * v0.norm = (a : ℤ) * (b : ℤ) := by
        rw [← Zsqrtd.norm_mul]
        obtain ⟨c, hc⟩ := hass
        have hcn : (c : GaussianInt).norm = 1 := (isUnit_gauss_iff_norm_eq_one _).mp c.isUnit
        have := congrArg Zsqrtd.norm hc
        rw [Zsqrtd.norm_mul, hcn, mul_one, hz.1] at this
        simpa using this
      have hun_dvd_a2 : u0.norm ∣ (a : ℤ) ^ 2 := by
        have h := gauss_norm_dvd_of_dvd (EuclideanDomain.gcd_dvd_right z (a : GaussianInt))
        simpa [Zsqrtd.norm_def, sq] using h
      have hvn_dvd_b2 : v0.norm ∣ (b : ℤ) ^ 2 := by
        have h := gauss_norm_dvd_of_dvd (EuclideanDomain.gcd_dvd_right z (b : GaussianInt))
        simpa [Zsqrtd.norm_def, sq] using h
      have hun_dvd_a : u0.norm ∣ (a : ℤ) := by
        have hcop_ub : IsCoprime u0.norm (b : ℤ) :=
          isCoprime_of_dvd_left hun_dvd_a2 hcopZ.pow_left
        exact hcop_ub.dvd_of_dvd_mul_right ⟨v0.norm, hnorm_prod.symm⟩
      have hvn_dvd_b : v0.norm ∣ (b : ℤ) := by
        have hcop_va : IsCoprime v0.norm (a : ℤ) :=
          isCoprime_of_dvd_left hvn_dvd_b2 hcopZ.symm.pow_left
        exact hcop_va.dvd_of_dvd_mul_left ⟨u0.norm, by linarith⟩
      have hun_pos : 0 < u0.norm := by
        have := gauss_norm_nonneg u0
        by_contra h; push Not at h
        have h0 : u0.norm = 0 := by omega
        rw [h0, zero_mul] at hnorm_prod
        have : (0 : ℤ) < (a : ℤ) * (b : ℤ) := by positivity
        omega
      have hvn_pos : 0 < v0.norm := by
        have := gauss_norm_nonneg v0
        by_contra h; push Not at h
        have h0 : v0.norm = 0 := by omega
        rw [h0, mul_zero] at hnorm_prod
        have : (0 : ℤ) < (a : ℤ) * (b : ℤ) := by positivity
        omega
      have hun_le : u0.norm ≤ a := Int.le_of_dvd (by positivity) hun_dvd_a
      have hvn_le : v0.norm ≤ b := Int.le_of_dvd (by positivity) hvn_dvd_b
      have hun_eq : u0.norm = a := by nlinarith
      have hvn_eq : v0.norm = b := by nlinarith
      let u := toQuadUnit u0 * u0
      let v := toQuadUnit v0 * v0
      have hu_mem : u ∈ firstQuad a := toQuad_mem ha hun_eq
      have hv_mem : v ∈ firstQuad b := toQuad_mem hb hvn_eq
      refine ⟨(u, v), ⟨hu_mem, hv_mem⟩, ?_⟩
      apply firstQuad_unique_associated
      · exact toQuad_mem (Nat.mul_pos ha hb) (by rw [Zsqrtd.norm_mul, hu_mem.1, hv_mem.1]; push_cast; rfl)
      · exact hz
      · exact ((associated_toQuad (u * v)).trans (Associated.mul_mul (associated_toQuad u0) (associated_toQuad v0))).trans hass
  rw [← hbij.ncard_eq, Set.ncard_prod]

lemma gauss_prime_of_norm_prime {π : GaussianInt} {p : ℕ} (hp : p.Prime)
    (hnorm : π.norm = (p : ℤ)) : Prime π := by
  rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
  refine ⟨?_, ?_⟩
  · rw [isUnit_gauss_iff_norm_eq_one, hnorm]; exact_mod_cast hp.ne_one
  · intro a b hab
    have hmul : a.norm * b.norm = (p : ℤ) := by rw [← Zsqrtd.norm_mul, ← hab, hnorm]
    have ha0 := gauss_norm_nonneg a
    have hb0 := gauss_norm_nonneg b
    have hna : a.norm.natAbs * b.norm.natAbs = p := by
      have : ((a.norm.natAbs * b.norm.natAbs : ℕ) : ℤ) = (p : ℤ) := by
        push_cast; rw [abs_of_nonneg ha0, abs_of_nonneg hb0]; exact hmul
      exact_mod_cast this
    rcases hp.eq_one_or_self_of_dvd _ ⟨b.norm.natAbs, hna.symm⟩ with ha1 | hap
    · left; rw [isUnit_gauss_iff_norm_eq_one]; omega
    · right; rw [isUnit_gauss_iff_norm_eq_one]
      have hb1 : b.norm.natAbs = 1 := by
        rw [hap] at hna
        exact Nat.eq_of_mul_eq_mul_left hp.pos (by simpa using hna)
      omega

lemma firstQuad_two_pow (e : ℕ) : (firstQuad (2 ^ e)).ncard = 1 := by
  let π : GaussianInt := ⟨1, 1⟩
  have hπn : π.norm = 2 := by simp [π, Zsqrtd.norm_def]
  have hπp : Prime π := gauss_prime_of_norm_prime Nat.prime_two hπn
  have h2eq : (2 : GaussianInt) = ⟨0, -1⟩ * π ^ 2 := by ext <;> simp [π, sq]
  let z0 := toQuadUnit (π ^ e) * π ^ e
  have hz0_mem : z0 ∈ firstQuad (2 ^ e) := by
    apply toQuad_mem (by positivity)
    rw [gauss_norm_pow, hπn]; push_cast; rfl
  have hset : firstQuad (2 ^ e) = {z0} := by
    ext z
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hz
      have hdvd : z ∣ π ^ (2 * e) := by
        have h1 : z ∣ (2 : GaussianInt) ^ e := by
          refine ⟨star z, ?_⟩
          rw [gauss_mul_star_eq_norm, hz.1]; push_cast; rfl
        rw [h2eq, mul_pow, ← pow_mul] at h1
        have hu : IsUnit ((⟨0, -1⟩ : GaussianInt) ^ e) :=
          ((isUnit_gauss_iff ⟨0, -1⟩).mpr (Or.inr (Or.inr (Or.inr rfl)))).pow e
        exact hu.dvd_mul_left.mp h1
      obtain ⟨k, _, hass⟩ := (dvd_prime_pow hπp (2 * e)).mp hdvd
      have hk : k = e := by
        obtain ⟨u, hu⟩ := hass
        have h1 := congrArg Zsqrtd.norm hu
        rw [Zsqrtd.norm_mul, (isUnit_gauss_iff_norm_eq_one _).mp u.isUnit, mul_one,
          gauss_norm_pow, hπn, hz.1] at h1
        have h2 : (2 : ℕ) ^ k = 2 ^ e := by exact_mod_cast h1.symm
        exact Nat.pow_right_injective (by norm_num) h2
      rw [hk] at hass
      have hass' : Associated z z0 := hass.trans (associated_toQuad (π ^ e)).symm
      exact firstQuad_unique_associated hz hz0_mem hass'
    · rintro rfl; exact hz0_mem
  rw [hset, Set.ncard_singleton]

lemma firstQuad_prime_mod4_eq3 {p : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3) (e : ℕ) :
    (firstQuad (p ^ e)).ncard = if Even e then 1 else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hpp : Prime (p : GaussianInt) :=
    (GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime p).mpr hp3
  have hpn : (p : GaussianInt).norm = (p : ℤ) ^ 2 := by
    simp [Zsqrtd.norm_def, sq]
  split_ifs with he
  · obtain ⟨k, rfl⟩ := he
    let z0 : GaussianInt := ((p ^ k : ℕ) : GaussianInt)
    have hz0_eq : z0 = (p : GaussianInt) ^ k := by simp [z0]
    have hz0 : z0 ∈ firstQuad (p ^ (k + k)) := by
      refine ⟨?_, ?_, ?_⟩
      · rw [hz0_eq, gauss_norm_pow, hpn, ← pow_mul, two_mul]; push_cast; rfl
      · change 0 < ((p ^ k : ℕ) : ℤ); exact_mod_cast pow_pos hp.pos k
      · change (0 : ℤ) ≤ 0; exact le_rfl
    have hset : firstQuad (p ^ (k + k)) = {z0} := by
      ext z
      simp only [Set.mem_singleton_iff]
      constructor
      · intro hz
        have hdvd : z ∣ (p : GaussianInt) ^ (k + k) := by
          refine ⟨star z, ?_⟩
          rw [gauss_mul_star_eq_norm, hz.1]; push_cast; rfl
        obtain ⟨j, _, hass⟩ := (dvd_prime_pow hpp (k + k)).mp hdvd
        have hj : j = k := by
          obtain ⟨u, hu⟩ := hass
          have h1 := congrArg Zsqrtd.norm hu
          rw [Zsqrtd.norm_mul, (isUnit_gauss_iff_norm_eq_one _).mp u.isUnit, mul_one,
            gauss_norm_pow, hpn, ← pow_mul, hz.1] at h1
          have h2 : p ^ (2 * j) = p ^ (k + k) := by exact_mod_cast h1.symm
          have h3 := Nat.pow_right_injective hp.two_le h2
          omega
        rw [hj, ← hz0_eq] at hass
        exact firstQuad_unique_associated hz hz0 hass
      · rintro rfl; exact hz0
    rw [hset, Set.ncard_singleton]
  · have hemp : firstQuad (p ^ e) = ∅ := by
      ext z
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hz
      have hdvd : z ∣ (p : GaussianInt) ^ e := by
        refine ⟨star z, ?_⟩
        rw [gauss_mul_star_eq_norm, hz.1]; push_cast; rfl
      obtain ⟨j, _, hass⟩ := (dvd_prime_pow hpp e).mp hdvd
      obtain ⟨u, hu⟩ := hass
      have h1 := congrArg Zsqrtd.norm hu
      rw [Zsqrtd.norm_mul, (isUnit_gauss_iff_norm_eq_one _).mp u.isUnit, mul_one,
        gauss_norm_pow, hpn, ← pow_mul, hz.1] at h1
      have h2 : p ^ (2 * j) = p ^ e := by exact_mod_cast h1.symm
      have h3 := Nat.pow_right_injective hp.two_le h2
      exact he ⟨j, by omega⟩
    rw [hemp, Set.ncard_empty]

lemma firstQuad_prime_mod4_eq1 {p : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1) (e : ℕ) :
    (firstQuad (p ^ e)).ncard = e + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  let π : GaussianInt := ⟨a, b⟩
  have hπn : π.norm = (p : ℤ) := by
    simp only [π, Zsqrtd.norm_def, neg_mul, one_mul, sub_neg_eq_add]
    exact_mod_cast (by simpa [sq] using hab : a * a + b * b = p)
  have hπ'n : (star π).norm = (p : ℤ) := by
    simp only [π, Zsqrtd.norm_def, Zsqrtd.star_mk, neg_mul, mul_neg, neg_neg, one_mul, sub_neg_eq_add]
    exact_mod_cast (by simpa [sq] using hab : a * a + b * b = p)
  have hπp : Prime π := gauss_prime_of_norm_prime hp hπn
  have hπ'p : Prime (star π) := gauss_prime_of_norm_prime hp hπ'n
  have hnotass : ¬ Associated π (star π) := by
    rintro ⟨u, hu⟩
    have huf := (isUnit_gauss_iff (u : GaussianInt)).mp u.isUnit
    rcases huf with h | h | h | h <;> rw [h] at hu
    · have him := congrArg Zsqrtd.im hu
      simp [π] at him
      have hb0 : b = 0 := by omega
      rw [hb0, zero_pow (by decide), add_zero] at hab
      have hd : a ∣ p := ⟨a, by rw [← hab, sq]⟩
      rcases hp.eq_one_or_self_of_dvd a hd with rfl | rfl
      · norm_num at hab; exact hp.ne_one hab.symm
      · nlinarith [hp.two_le]
    · have hre := congrArg Zsqrtd.re hu
      simp [π] at hre
      have ha0 : a = 0 := by omega
      rw [ha0, zero_pow (by decide), zero_add] at hab
      have hd : b ∣ p := ⟨b, by rw [← hab, sq]⟩
      rcases hp.eq_one_or_self_of_dvd b hd with rfl | rfl
      · norm_num at hab; exact hp.ne_one hab.symm
      · nlinarith [hp.two_le]
    · have hre := congrArg Zsqrtd.re hu
      simp [π] at hre
      have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      rw [ha0, hb0] at hab; norm_num at hab; omega
    · have hre := congrArg Zsqrtd.re hu
      simp [π] at hre
      have hab_eq : a = b := by omega
      rw [hab_eq] at hab
      omega
  have hcop_pow : ∀ k l : ℕ, IsCoprime (π ^ k) ((star π) ^ l) := by
    intro k l
    have hcop1 : IsCoprime π (star π) := by
      have hg : IsUnit (EuclideanDomain.gcd π (star π)) := by
        obtain ⟨c, hc⟩ := EuclideanDomain.gcd_dvd_left π (star π)
        rcases hπp.irreducible.isUnit_or_isUnit hc with hu | hu
        · exact hu
        · exfalso
          have hass1 : Associated (EuclideanDomain.gcd π (star π)) π :=
            ⟨hu.unit, by rw [IsUnit.unit_spec, ← hc]⟩
          have hd : π ∣ star π := dvd_trans hass1.symm.dvd (EuclideanDomain.gcd_dvd_right _ _)
          obtain ⟨d, hd_eq⟩ := hd
          rcases hπ'p.irreducible.isUnit_or_isUnit hd_eq with h1 | h2
          · exact hπp.not_isUnit h1
          · exact hnotass ⟨h2.unit, by rw [IsUnit.unit_spec, ← hd_eq]⟩
      obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp hg
      refine ⟨u * EuclideanDomain.gcdA π (star π), u * EuclideanDomain.gcdB π (star π), ?_⟩
      calc u * EuclideanDomain.gcdA π (star π) * π + u * EuclideanDomain.gcdB π (star π) * star π
          = u * (π * EuclideanDomain.gcdA π (star π) + star π * EuclideanDomain.gcdB π (star π)) := by ring
        _ = u * EuclideanDomain.gcd π (star π) := by rw [← EuclideanDomain.gcd_eq_gcd_ab]
        _ = 1 := by rw [mul_comm, hu]
    exact hcop1.pow_left.pow_right
  let f : Fin (e + 1) → GaussianInt := fun k =>
    toQuadUnit (π ^ k.val * (star π) ^ (e - k.val)) * (π ^ k.val * (star π) ^ (e - k.val))
  have hbij : Set.BijOn f Set.univ (firstQuad (p ^ e)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro k _
      apply toQuad_mem (pow_pos hp.pos e)
      rw [Zsqrtd.norm_mul, gauss_norm_pow, gauss_norm_pow, hπn, hπ'n, ← pow_add,
        Nat.add_sub_cancel' (Nat.le_of_lt_succ k.isLt)]
      push_cast; rfl
    · intro k₁ _ k₂ _ heq
      have hass : Associated (π ^ k₁.val * (star π) ^ (e - k₁.val))
          (π ^ k₂.val * (star π) ^ (e - k₂.val)) := by
        have h1 : Associated (f k₁) (π ^ k₁.val * (star π) ^ (e - k₁.val)) := associated_toQuad _
        have h2 : Associated (f k₂) (π ^ k₂.val * (star π) ^ (e - k₂.val)) := associated_toQuad _
        rw [heq] at h1
        exact h1.symm.trans h2
      have hd1 : π ^ k₁.val ∣ π ^ k₂.val :=
        (hcop_pow k₁.val (e - k₂.val)).dvd_of_dvd_mul_right (dvd_trans (dvd_mul_right _ _) hass.dvd)
      have hd2 : π ^ k₂.val ∣ π ^ k₁.val :=
        (hcop_pow k₂.val (e - k₁.val)).dvd_of_dvd_mul_right (dvd_trans (dvd_mul_right _ _) hass.symm.dvd)
      have hnorm_eq : (p : ℤ) ^ k₁.val = (p : ℤ) ^ k₂.val := by
        have ha := associated_of_dvd_dvd hd1 hd2
        obtain ⟨u, hu⟩ := ha
        have h := congrArg Zsqrtd.norm hu
        rw [Zsqrtd.norm_mul, (isUnit_gauss_iff_norm_eq_one _).mp u.isUnit, mul_one,
          gauss_norm_pow, gauss_norm_pow, hπn] at h
        exact h
      have hval : k₁.val = k₂.val := Nat.pow_right_injective hp.two_le (by exact_mod_cast hnorm_eq)
      exact Fin.ext hval
    · intro z hz
      have hpe : (p : GaussianInt) ^ e = π ^ e * (star π) ^ e := by
        rw [← mul_pow, gauss_mul_star_eq_norm, hπn]; push_cast; rfl
      have hzdvd : z ∣ π ^ e * (star π) ^ e := by
        rw [← hpe]
        refine ⟨star z, ?_⟩
        rw [gauss_mul_star_eq_norm, hz.1]; push_cast; rfl
      let u0 := EuclideanDomain.gcd z (π ^ e)
      let v0 := EuclideanDomain.gcd z ((star π) ^ e)
      have hcop_uv : IsCoprime u0 v0 :=
        isCoprime_of_dvd_left (EuclideanDomain.gcd_dvd_right _ _)
          (isCoprime_of_dvd_right (EuclideanDomain.gcd_dvd_right _ _) (hcop_pow e e))
      have huv_dvd : u0 * v0 ∣ z :=
        hcop_uv.mul_dvd (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_left _ _)
      have hz_dvd : z ∣ u0 * v0 := by
        have : u0 * v0 = (z * EuclideanDomain.gcdA z (π ^ e) + π ^ e * EuclideanDomain.gcdB z (π ^ e)) *
            (z * EuclideanDomain.gcdA z ((star π) ^ e) + (star π) ^ e * EuclideanDomain.gcdB z ((star π) ^ e)) := by
          rw [← EuclideanDomain.gcd_eq_gcd_ab, ← EuclideanDomain.gcd_eq_gcd_ab]
        rw [this]
        have hexp : (z * EuclideanDomain.gcdA z (π ^ e) + π ^ e * EuclideanDomain.gcdB z (π ^ e)) *
            (z * EuclideanDomain.gcdA z ((star π) ^ e) + (star π) ^ e * EuclideanDomain.gcdB z ((star π) ^ e)) =
            z * (z * EuclideanDomain.gcdA z (π ^ e) * EuclideanDomain.gcdA z ((star π) ^ e) +
                 (star π) ^ e * EuclideanDomain.gcdA z (π ^ e) * EuclideanDomain.gcdB z ((star π) ^ e) +
                 π ^ e * EuclideanDomain.gcdB z (π ^ e) * EuclideanDomain.gcdA z ((star π) ^ e)) +
            (π ^ e * (star π) ^ e) * (EuclideanDomain.gcdB z (π ^ e) * EuclideanDomain.gcdB z ((star π) ^ e)) := by ring
        rw [hexp]
        exact dvd_add (dvd_mul_right z _) (dvd_mul_of_dvd_left hzdvd _)
      have hass_z : Associated (u0 * v0) z := associated_of_dvd_dvd huv_dvd hz_dvd
      obtain ⟨k, hke, hass_u⟩ := (dvd_prime_pow hπp e).mp (EuclideanDomain.gcd_dvd_right z (π ^ e))
      obtain ⟨l, hle, hass_v⟩ := (dvd_prime_pow hπ'p e).mp (EuclideanDomain.gcd_dvd_right z ((star π) ^ e))
      have hass_kl : Associated (π ^ k * (star π) ^ l) z :=
        (Associated.mul_mul hass_u.symm hass_v.symm).trans hass_z
      have hkl : k + l = e := by
        obtain ⟨u, hu⟩ := hass_kl
        have h := congrArg Zsqrtd.norm hu
        rw [Zsqrtd.norm_mul, (isUnit_gauss_iff_norm_eq_one _).mp u.isUnit, mul_one,
          Zsqrtd.norm_mul, gauss_norm_pow, gauss_norm_pow, hπn, hπ'n, ← pow_add, hz.1] at h
        exact Nat.pow_right_injective hp.two_le (by exact_mod_cast h)
      have hl_eq : l = e - k := by omega
      subst hl_eq
      refine ⟨⟨k, Nat.lt_succ_of_le hke⟩, Set.mem_univ _, ?_⟩
      apply firstQuad_unique_associated
      · exact toQuad_mem (pow_pos hp.pos e) (by
          rw [Zsqrtd.norm_mul, gauss_norm_pow, gauss_norm_pow, hπn, hπ'n, ← pow_add,
            Nat.add_sub_cancel' hke]; push_cast; rfl)
      · exact hz
      · exact (associated_toQuad _).trans hass_kl
  rw [← hbij.ncard_eq, Set.ncard_univ, Nat.card_fin]

/-- Local factor of `r₂(n) / 4` at a prime power `p^e`. -/
def qFactor (p e : ℕ) : ℕ :=
  if p = 2 then 1
  else if p % 4 = 1 then e + 1
  else if Even e then 1 else 0

lemma firstQuad_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (firstQuad (p ^ e)).ncard = qFactor p e := by
  unfold qFactor
  by_cases hp2 : p = 2
  · subst hp2; simp [firstQuad_two_pow]
  · have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
    have hmod : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases hmod with hp1 | hp3
    · simp [hp2, hp1, firstQuad_prime_mod4_eq1 hp hp1 e]
    · simp [hp2, hp3, firstQuad_prime_mod4_eq3 hp hp3 e]

lemma firstQuad_eq_prod {n : ℕ} (hn : 0 < n) :
    (firstQuad n).ncard = ∏ p ∈ n.primeFactors, qFactor p (n.factorization p) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn1 : n = 1
    · subst hn1; simp [firstQuad_one]
    · have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
      obtain ⟨p, hp_mem⟩ := hne
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      set e := n.factorization p with he_def
      have he_pos : 0 < e := hp.factorization_pos_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp_mem)
      set m := n / p ^ e
      have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
      have hm_mul : p ^ e * m = n := Nat.mul_div_cancel' hpe_dvd
      have hm_ne : m ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hm_mul; omega
      have hm_pos : 0 < m := Nat.pos_of_ne_zero hm_ne
      have hcop : Nat.Coprime (p ^ e) m := by
        refine Nat.Coprime.pow_left e (hp.coprime_iff_not_dvd.mpr ?_)
        intro hdvd
        have h1 : p ^ (e + 1) ∣ n := by
          rw [← hm_mul, pow_succ]; exact mul_dvd_mul_left (p ^ e) hdvd
        have h2 : e + 1 ≤ e := (hp.pow_dvd_iff_le_factorization (by omega)).mp h1
        omega
      have hm_lt : m < n := by
        have hpe_gt : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
        nlinarith
      rw [← hm_mul, firstQuad_mul_of_coprime (pow_pos hp.pos e) hm_pos hcop,
        firstQuad_prime_pow hp e, ih m hm_lt hm_pos]
      have hpf : (p ^ e * m).primeFactors = insert p m.primeFactors := by
        rw [Nat.primeFactors_mul (pow_ne_zero e hp.ne_zero) hm_ne,
          Nat.primeFactors_pow p (Nat.ne_of_gt he_pos), hp.primeFactors]
        simp
      have hp_not_mem : p ∉ m.primeFactors := by
        intro h
        have hdvd_m : p ∣ m := Nat.dvd_of_mem_primeFactors h
        have hcop_pm : Nat.Coprime p m :=
          Nat.Coprime.coprime_dvd_left (dvd_pow_self p (Nat.ne_of_gt he_pos)) hcop
        exact hp.not_dvd_one (hcop_pm.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hdvd_m)
      rw [hpf, Finset.prod_insert hp_not_mem]
      congr 1
      · rw [hm_mul]
      · refine Finset.prod_congr rfl fun q hq => ?_
        have hqp : q ≠ p := by rintro rfl; exact hp_not_mem hq
        have hq_fac : (p ^ e * m).factorization q = m.factorization q := by
          rw [Nat.factorization_mul (pow_ne_zero e hp.ne_zero) hm_ne, Finsupp.add_apply,
            hp.factorization_pow, Finsupp.single_eq_of_ne hqp, zero_add]
        rw [hq_fac]

/-! ## Part 2: Conductor factor inequalities -/

lemma odd_prime_factor_le_pow {p a : ℕ} (hp : p.Prime) (_hodd : p ≠ 2) (ha : 1 ≤ a) :
    (if p % 4 = 1 then 2 * a + 1 else 1) ≤ p ^ a := by
  split_ifs with hp1
  · have hp5 : 5 ≤ p := by have := hp.two_le; omega
    induction a, ha using Nat.le_induction with
    | base => rw [pow_one]; omega
    | succ k hk ih =>
      have : 5 * p ^ k ≤ p ^ (k + 1) := by rw [pow_succ]; nlinarith
      have : 1 ≤ p ^ k := pow_pos hp.pos k
      omega
  · exact pow_pos hp.pos a

lemma five_mul_le_three_mul_pow {p a : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (ha : 1 ≤ a) :
    5 * (if p % 4 = 1 then 2 * a + 1 else 1) ≤ 3 * p ^ a := by
  split_ifs with hp1
  · have hp5 : 5 ≤ p := by have := hp.two_le; omega
    induction a, ha using Nat.le_induction with
    | base => rw [pow_one]; omega
    | succ k hk ih =>
      have h1 : 5 * p ^ k ≤ p ^ (k + 1) := by rw [pow_succ]; nlinarith
      have h2 : 5 ≤ p ^ k := calc 5 ≤ p := hp5
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
      omega
  · have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have h2 : 3 ≤ p ^ a := calc 3 ≤ p := hp3
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha
    omega

lemma five_mul_le_two_mul_pow_of_ne_five_one {p a : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (ha : 1 ≤ a)
    (hne : ¬ (p = 5 ∧ a = 1)) :
    5 * (if p % 4 = 1 then 2 * a + 1 else 1) ≤ 2 * p ^ a := by
  split_ifs with hp1
  · by_cases hp5 : p = 5
    · subst hp5
      have ha2 : 2 ≤ a := by omega
      induction a, ha2 using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        have h1 : 25 ≤ 5 ^ k := calc 25 = 5 ^ 2 := by norm_num
          _ ≤ 5 ^ k := Nat.pow_le_pow_right (by norm_num) hk
        rw [pow_succ]; omega
    · have hp13 : 13 ≤ p := by
        have h2 := hp.two_le
        by_contra hlt
        push Not at hlt
        have hcases : p = 5 ∨ p = 9 := by omega
        rcases hcases with rfl | rfl
        · exact hp5 rfl
        · exact absurd hp (by decide)
      induction a, ha using Nat.le_induction with
      | base => rw [pow_one]; omega
      | succ k hk ih =>
        have h1 : 13 * p ^ k ≤ p ^ (k + 1) := by
          rw [pow_succ, mul_comm (p ^ k) p]; exact Nat.mul_le_mul_right (p ^ k) hp13
        have h2 : 13 ≤ p ^ k := calc 13 ≤ p := hp13
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
        have ih' : 5 * (2 * k + 1) ≤ 2 * p ^ k := ih (fun h => hp5 h.1)
        omega
  · have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have h2 : 3 ≤ p ^ a := calc 3 ≤ p := hp3
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha
    omega

lemma nat_eq_prod_primeFactors {n : ℕ} (hn : n ≠ 0) :
    n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
  exact (Nat.prod_factorization_pow_eq_self hn).symm

lemma conductor_bound_m1 {f : ℕ} (hf_odd : Odd f) (hf5 : 5 < f) :
    5 * (∏ p ∈ f.primeFactors, if p % 4 = 1 then 2 * f.factorization p + 1 else 1) ≤ 2 * f := by
  have hf0 : f ≠ 0 := by omega
  have h2_ndvd : ∀ p ∈ f.primeFactors, p ≠ 2 := by
    intro p hp rfl
    have := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨k, hk⟩ := hf_odd
    omega
  have hle_each : ∀ p ∈ f.primeFactors,
      (if p % 4 = 1 then 2 * f.factorization p + 1 else 1) ≤ p ^ f.factorization p := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    exact odd_prime_factor_le_pow hpr (h2_ndvd p hp)
      (hpr.factorization_pos_of_dvd hf0 (Nat.dvd_of_mem_primeFactors hp))
  have hex : ∃ p₀ ∈ f.primeFactors, ¬ (p₀ = 5 ∧ f.factorization p₀ = 1) := by
    by_contra hall
    push Not at hall
    have hsub : f.primeFactors ⊆ {5} := by
      intro p hp; simp [(hall p hp).1]
    have hne : f.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
    obtain ⟨p, hp⟩ := hne
    have hp5 : p = 5 := (hall p hp).1
    have hpf : f.primeFactors = {5} := Finset.Subset.antisymm hsub (by simp [← hp5, hp])
    have hf_eq : f = 5 := by
      rw [nat_eq_prod_primeFactors hf0, hpf, Finset.prod_singleton]
      have hfac := (hall 5 (by rw [hpf]; simp)).2
      rw [hfac, pow_one]
    omega
  obtain ⟨p₀, hp₀, hne51⟩ := hex
  have hpr₀ := Nat.prime_of_mem_primeFactors hp₀
  have h1 := five_mul_le_two_mul_pow_of_ne_five_one hpr₀ (h2_ndvd p₀ hp₀)
    (hpr₀.factorization_pos_of_dvd hf0 (Nat.dvd_of_mem_primeFactors hp₀)) hne51
  have h2 : ∏ p ∈ f.primeFactors.erase p₀, (if p % 4 = 1 then 2 * f.factorization p + 1 else 1) ≤
      ∏ p ∈ f.primeFactors.erase p₀, p ^ f.factorization p :=
    Finset.prod_le_prod' (fun p hp => hle_each p (Finset.mem_of_mem_erase hp))
  calc 5 * ∏ p ∈ f.primeFactors, (if p % 4 = 1 then 2 * f.factorization p + 1 else 1)
      = (5 * (if p₀ % 4 = 1 then 2 * f.factorization p₀ + 1 else 1)) *
        ∏ p ∈ f.primeFactors.erase p₀, (if p % 4 = 1 then 2 * f.factorization p + 1 else 1) := by
          rw [← Finset.mul_prod_erase f.primeFactors
            (fun p => if p % 4 = 1 then 2 * f.factorization p + 1 else 1) hp₀, mul_assoc]
    _ ≤ (2 * p₀ ^ f.factorization p₀) * ∏ p ∈ f.primeFactors.erase p₀, p ^ f.factorization p :=
          Nat.mul_le_mul h1 h2
    _ = 2 * ∏ p ∈ f.primeFactors, p ^ f.factorization p := by
          rw [mul_assoc, Finset.mul_prod_erase f.primeFactors (fun p => p ^ f.factorization p) hp₀]
    _ = 2 * f := by rw [← nat_eq_prod_primeFactors hf0]

lemma conductor_bound_general {f : ℕ} {S_odd : Finset ℕ} (hS1 : ∀ p ∈ S_odd, p % 4 = 1)
    (hf_odd : Odd f) (hf1 : 1 < f) :
    5 * (∏ p ∈ f.primeFactors,
      if p ∈ S_odd then f.factorization p + 1
      else if p % 4 = 1 then 2 * f.factorization p + 1 else 1) ≤ 3 * f := by
  have hf0 : f ≠ 0 := by omega
  have h2_ndvd : ∀ p ∈ f.primeFactors, p ≠ 2 := by
    intro p hp rfl
    have := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨k, hk⟩ := hf_odd
    omega
  have hdom : ∀ p ∈ f.primeFactors,
      (if p ∈ S_odd then f.factorization p + 1
       else if p % 4 = 1 then 2 * f.factorization p + 1 else 1) ≤
      (if p % 4 = 1 then 2 * f.factorization p + 1 else 1) := by
    intro p _
    split_ifs with h1 h2
    · omega
    · exact absurd (hS1 p h1) h2
    · exact le_rfl
    · exact le_rfl
  have hprod_le : (∏ p ∈ f.primeFactors,
      if p ∈ S_odd then f.factorization p + 1
      else if p % 4 = 1 then 2 * f.factorization p + 1 else 1) ≤
      ∏ p ∈ f.primeFactors, (if p % 4 = 1 then 2 * f.factorization p + 1 else 1) :=
    Finset.prod_le_prod' hdom
  have hne : f.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  obtain ⟨p₀, hp₀⟩ := hne
  have hpr₀ := Nat.prime_of_mem_primeFactors hp₀
  have h1 := five_mul_le_three_mul_pow hpr₀ (h2_ndvd p₀ hp₀)
    (hpr₀.factorization_pos_of_dvd hf0 (Nat.dvd_of_mem_primeFactors hp₀))
  have h2 : ∏ p ∈ f.primeFactors.erase p₀, (if p % 4 = 1 then 2 * f.factorization p + 1 else 1) ≤
      ∏ p ∈ f.primeFactors.erase p₀, p ^ f.factorization p := by
    refine Finset.prod_le_prod' (fun p hp => ?_)
    have hpm := Finset.mem_of_mem_erase hp
    have hpr := Nat.prime_of_mem_primeFactors hpm
    exact odd_prime_factor_le_pow hpr (h2_ndvd p hpm)
      (hpr.factorization_pos_of_dvd hf0 (Nat.dvd_of_mem_primeFactors hpm))
  calc 5 * ∏ p ∈ f.primeFactors,
        (if p ∈ S_odd then f.factorization p + 1
         else if p % 4 = 1 then 2 * f.factorization p + 1 else 1)
      ≤ 5 * ∏ p ∈ f.primeFactors, (if p % 4 = 1 then 2 * f.factorization p + 1 else 1) :=
          Nat.mul_le_mul_left 5 hprod_le
    _ = (5 * (if p₀ % 4 = 1 then 2 * f.factorization p₀ + 1 else 1)) *
        ∏ p ∈ f.primeFactors.erase p₀, (if p % 4 = 1 then 2 * f.factorization p + 1 else 1) := by
          rw [← Finset.mul_prod_erase f.primeFactors
            (fun p => if p % 4 = 1 then 2 * f.factorization p + 1 else 1) hp₀, mul_assoc]
    _ ≤ (3 * p₀ ^ f.factorization p₀) * ∏ p ∈ f.primeFactors.erase p₀, p ^ f.factorization p :=
          Nat.mul_le_mul h1 h2
    _ = 3 * ∏ p ∈ f.primeFactors, p ^ f.factorization p := by
          rw [mul_assoc, Finset.mul_prod_erase f.primeFactors (fun p => p ^ f.factorization p) hp₀]
    _ = 3 * f := by rw [← nat_eq_prod_primeFactors hf0]

/-! ## Part 3: Gauss genus divisor `2^j ∣ classNumber m` -/

/-- Fundamental discriminant absolute value matching `OMAReductions.R_oeis_a094740_R1`. -/
def discAbs' (m : ℕ) : ℕ := if m % 4 = 3 then m else 4 * m

/-- Primitive reduced positive binary quadratic forms of discriminant `-discAbs' m`. -/
def redSet (m : ℕ) : Set (ℤ × ℤ × ℤ) :=
  {q : ℤ × ℤ × ℤ | 0 < q.1 ∧ |q.2.1| ≤ q.1 ∧ q.1 ≤ q.2.2 ∧
    ((|q.2.1| = q.1 ∨ q.1 = q.2.2) → 0 ≤ q.2.1) ∧
    q.2.1 ^ 2 - 4 * q.1 * q.2.2 = -(discAbs' m : ℤ) ∧
    Int.gcd q.1 (Int.gcd q.2.1 q.2.2 : ℤ) = 1}

lemma redSet_finite (m : ℕ) : (redSet m).Finite := by
  let B : ℤ := (discAbs' m : ℤ) + 1
  have hbox : (Set.Icc (-B) B ×ˢ (Set.Icc (-B) B ×ˢ Set.Icc (-B) B)).Finite :=
    (Set.finite_Icc _ _).prod ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _))
  refine hbox.subset ?_
  rintro ⟨a, b, c⟩ ⟨ha, hba, hac, _, hdisc, _⟩
  have h1 : b ^ 2 ≤ a ^ 2 := by nlinarith [abs_le.mp hba]
  have h2 : a ^ 2 ≤ a * c := by nlinarith
  have h3 : 3 * a ^ 2 ≤ (discAbs' m : ℤ) := by nlinarith
  have haB : a ≤ B := by nlinarith
  have hbB : |b| ≤ B := le_trans hba haB
  have hcB : c ≤ B := by
    have h4 : 4 * c ≤ 4 * a * c := by nlinarith
    have h5 : b ^ 2 ≤ a ^ 2 := h1
    nlinarith
  exact ⟨⟨by omega, haB⟩, ⟨by exact abs_le.mp hbB |>.1, by exact abs_le.mp hbB |>.2⟩,
    ⟨by omega, hcB⟩⟩

/-- Primitive positive definite binary form `(a, 2k, c)` of discriminant `-4m` (`a*c - k^2 = m`). -/
structure PForm (m : ℕ) where
  a : ℤ
  k : ℤ
  c : ℤ
  ha : 0 < a
  hdisc : a * c - k ^ 2 = (m : ℤ)
  hprim : Int.gcd a (Int.gcd (2 * k) c : ℤ) = 1

namespace PForm

lemma ext {m : ℕ} {F₁ F₂ : PForm m} (ha : F₁.a = F₂.a) (hk : F₁.k = F₂.k) (hc : F₁.c = F₂.c) :
    F₁ = F₂ := by
  cases F₁; cases F₂; simp only [mk.injEq]; exact ⟨ha, hk, hc⟩

def isRed {m : ℕ} (F : PForm m) : Prop :=
  |2 * F.k| ≤ F.a ∧ F.a ≤ F.c ∧ ((|2 * F.k| = F.a ∨ F.a = F.c) → 0 ≤ F.k)

lemma hc_pos {m : ℕ} (hm : 0 < m) (F : PForm m) : 0 < F.c := by
  have h1 : 0 < F.a * F.c := by nlinarith [F.hdisc, sq_nonneg F.k]
  nlinarith [F.ha]

def conj {m : ℕ} (F : PForm m) : PForm m where
  a := F.a
  k := -F.k
  c := F.c
  ha := F.ha
  hdisc := by linear_combination F.hdisc
  hprim := by
    have h1 : Int.gcd (2 * -F.k) F.c = Int.gcd (2 * F.k) F.c := by
      rw [show 2 * -F.k = -(2 * F.k) by ring, Int.neg_gcd]
    rw [h1]; exact F.hprim

def swap {m : ℕ} (hm : 0 < m) (F : PForm m) : PForm m where
  a := F.c
  k := -F.k
  c := F.a
  ha := F.hc_pos hm
  hdisc := by linear_combination F.hdisc
  hprim := by
    have h1 : Int.gcd F.c (Int.gcd (2 * -F.k) F.a : ℤ) =
        Int.gcd F.a (Int.gcd (2 * F.k) F.c : ℤ) := by
      rw [show 2 * -F.k = -(2 * F.k) by ring, Int.neg_gcd]
      simp only [Int.gcd, Int.natAbs_natCast]
      rw [Nat.gcd_comm F.c.natAbs, Nat.gcd_comm (2 * F.k).natAbs,
        Nat.gcd_assoc, Nat.gcd_comm F.a.natAbs]
    rw [h1]; exact F.hprim

def shift {m : ℕ} (t : ℤ) (F : PForm m) : PForm m where
  a := F.a
  k := F.k + t * F.a
  c := F.c + 2 * t * F.k + t ^ 2 * F.a
  ha := F.ha
  hdisc := by linear_combination F.hdisc
  hprim := by
    have h1 : ∀ d : ℤ, d ∣ F.a → d ∣ 2 * (F.k + t * F.a) → d ∣ (F.c + 2 * t * F.k + t ^ 2 * F.a) →
        d ∣ 2 * F.k ∧ d ∣ F.c := by
      intro d hda hdk hdc
      have hk' : d ∣ 2 * F.k := by
        have : 2 * F.k = 2 * (F.k + t * F.a) - 2 * t * F.a := by ring
        rw [this]; exact dvd_sub hdk (dvd_mul_of_dvd_right hda _)
      have hc' : d ∣ F.c := by
        have : F.c = (F.c + 2 * t * F.k + t ^ 2 * F.a) - t * (2 * F.k) - t ^ 2 * F.a := by ring
        rw [this]; exact dvd_sub (dvd_sub hdc (dvd_mul_of_dvd_right hk' _)) (dvd_mul_of_dvd_right hda _)
      exact ⟨hk', hc'⟩
    set g := Int.gcd F.a (Int.gcd (2 * (F.k + t * F.a)) (F.c + 2 * t * F.k + t ^ 2 * F.a) : ℤ)
    have hga : (g : ℤ) ∣ F.a := Int.gcd_dvd_left _ _
    have hg2 : (g : ℤ) ∣ (Int.gcd (2 * (F.k + t * F.a)) (F.c + 2 * t * F.k + t ^ 2 * F.a) : ℤ) :=
      Int.gcd_dvd_right _ _
    have hgk : (g : ℤ) ∣ 2 * (F.k + t * F.a) := dvd_trans hg2 (Int.gcd_dvd_left _ _)
    have hgc : (g : ℤ) ∣ (F.c + 2 * t * F.k + t ^ 2 * F.a) := dvd_trans hg2 (Int.gcd_dvd_right _ _)
    obtain ⟨hk', hc'⟩ := h1 g hga hgk hgc
    have hg_nat : g ∣ Int.gcd F.a (Int.gcd (2 * F.k) F.c : ℤ) :=
      Int.dvd_gcd hga (Int.ofNat_dvd.mpr (Int.dvd_gcd hk' hc'))
    rw [F.hprim] at hg_nat
    exact Nat.eq_one_of_dvd_one hg_nat

end PForm

lemma zsqrtd_re_intCast {d : ℤ} (a : ℤ) : (a : Zsqrtd d).re = a := by simp
lemma zsqrtd_im_intCast {d : ℤ} (a : ℤ) : (a : Zsqrtd d).im = 0 := by simp
lemma zsqrtd_re_star {d : ℤ} (z : Zsqrtd d) : (star z).re = z.re := by cases z; rfl
lemma zsqrtd_im_star {d : ℤ} (z : Zsqrtd d) : (star z).im = -z.im := by cases z; rfl

/-- Ideal `I(F) = (a, -k + √(-m))` in `ℤ[√(-m)]`. -/
def formIdeal {m : ℕ} (F : PForm m) : Ideal (Zsqrtd (-(m : ℤ))) :=
  Ideal.span {(F.a : Zsqrtd (-(m : ℤ))), ⟨-F.k, 1⟩}

lemma zsqrtd_norm_eq {m : ℕ} (z : Zsqrtd (-(m : ℤ))) :
    z.norm = z.re ^ 2 + (m : ℤ) * z.im ^ 2 := by
  simp only [Zsqrtd.norm_def, neg_mul, sub_neg_eq_add]; ring

lemma zsqrtd_norm_nonneg {m : ℕ} (z : Zsqrtd (-(m : ℤ))) : 0 ≤ z.norm := by
  rw [zsqrtd_norm_eq]; nlinarith [sq_nonneg z.re, sq_nonneg z.im]

lemma zsqrtd_norm_pos {m : ℕ} (hm : 0 < m) {z : Zsqrtd (-(m : ℤ))} (hz : z ≠ 0) :
    0 < z.norm := by
  rw [zsqrtd_norm_eq]
  have hne : z.re ≠ 0 ∨ z.im ≠ 0 := by
    by_contra h; push Not at h; exact hz (by ext <;> simp [h.1, h.2])
  rcases hne with hr | hi
  · have : 0 < z.re ^ 2 := by positivity
    nlinarith [sq_nonneg z.im]
  · have : 0 < z.im ^ 2 := by positivity
    nlinarith [sq_nonneg z.re]

lemma zsqrtd_mul_ne_zero {m : ℕ} (hm : 0 < m) {u v : Zsqrtd (-(m : ℤ))}
    (hu : u ≠ 0) (hv : v ≠ 0) : u * v ≠ 0 := by
  intro h0
  have h1 : 0 < (u * v).norm := by
    rw [Zsqrtd.norm_mul]; exact mul_pos (zsqrtd_norm_pos hm hu) (zsqrtd_norm_pos hm hv)
  rw [h0] at h1; simp [Zsqrtd.norm_def] at h1

lemma zsqrtd_mul_left_cancel {m : ℕ} (hm : 0 < m) {u x y : Zsqrtd (-(m : ℤ))}
    (hu : u ≠ 0) (h : u * x = u * y) : x = y := by
  have hsub : u * (x - y) = 0 := by rw [mul_sub, h, sub_self]
  by_contra hne
  exact zsqrtd_mul_ne_zero hm hu (sub_ne_zero.mpr hne) hsub

lemma mem_formIdeal_iff {m : ℕ} (F : PForm m) (z : Zsqrtd (-(m : ℤ))) :
    z ∈ formIdeal F ↔ F.a ∣ (z.re + F.k * z.im) := by
  constructor
  · intro hz
    let S : Ideal (Zsqrtd (-(m : ℤ))) :=
      { carrier := {w | F.a ∣ (w.re + F.k * w.im)}
        add_mem' := fun {x y} hx hy => by
          change F.a ∣ ((x.re + y.re) + F.k * (x.im + y.im))
          have : (x.re + y.re) + F.k * (x.im + y.im) = (x.re + F.k * x.im) + (y.re + F.k * y.im) := by ring
          rw [this]; exact dvd_add hx hy
        zero_mem' := by change F.a ∣ (0 + F.k * 0); simp
        smul_mem' := fun r {x} hx => by
          change F.a ∣ ((r * x).re + F.k * (r * x).im)
          have heq : (r * x).re + F.k * (r * x).im =
              (r.re + F.k * r.im) * (x.re + F.k * x.im) - F.a * (r.im * F.c * x.im) := by
            simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
            linear_combination r.im * x.im * F.hdisc
          rw [heq]
          exact dvd_sub (dvd_mul_of_dvd_right hx _) (dvd_mul_right F.a _) }
    have hle : formIdeal F ≤ S := by
      rw [formIdeal, Ideal.span_le]
      rintro w (rfl | rfl)
      · change F.a ∣ (F.a + F.k * 0); simp
      · change F.a ∣ (-F.k + F.k * 1); simp
    exact hle hz
  · rintro ⟨x, hx⟩
    have hdecomp : z = (x : Zsqrtd (-(m : ℤ))) * (F.a : Zsqrtd (-(m : ℤ))) +
        (z.im : Zsqrtd (-(m : ℤ))) * ⟨-F.k, 1⟩ := by
      ext
      · simp; linarith
      · simp
    rw [hdecomp]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))

lemma mem_span_mul_iff {R : Type*} [CommRing R] (u : R) (I : Ideal R) (z : R) :
    z ∈ Ideal.span {u} * I ↔ ∃ y ∈ I, z = u * y := by
  constructor
  · intro hz
    let S : Ideal R :=
      { carrier := {w | ∃ y ∈ I, w = u * y}
        add_mem' := fun {a b} ⟨x, hx, hax⟩ ⟨y, hy, hby⟩ => ⟨x + y, I.add_mem hx hy, by rw [hax, hby]; ring⟩
        zero_mem' := ⟨0, I.zero_mem, by ring⟩
        smul_mem' := fun r {a} ⟨x, hx, hax⟩ => ⟨r * x, I.mul_mem_left r hx, by rw [hax]; ring⟩ }
    have hle : Ideal.span {u} * I ≤ S := by
      rw [Ideal.mul_le]
      intro a ha b hb
      rw [Ideal.mem_span_singleton] at ha
      obtain ⟨r, rfl⟩ := ha
      exact ⟨r * b, I.mul_mem_left r hb, by ring⟩
    exact hle hz
  · rintro ⟨y, hy, rfl⟩
    exact Ideal.mul_mem_mul (Ideal.subset_span rfl) hy

lemma ideal_span_mul_cancel {m : ℕ} (hm : 0 < m) {u : Zsqrtd (-(m : ℤ))} (hu : u ≠ 0)
    {I J : Ideal (Zsqrtd (-(m : ℤ)))} (h : Ideal.span {u} * I = Ideal.span {u} * J) : I = J := by
  ext x
  constructor
  · intro hx
    have hux : u * x ∈ Ideal.span {u} * J := by
      rw [← h]; exact (mem_span_mul_iff u I _).mpr ⟨x, hx, rfl⟩
    obtain ⟨y, hy, heq⟩ := (mem_span_mul_iff u J _).mp hux
    rwa [zsqrtd_mul_left_cancel hm hu heq]
  · intro hx
    have hux : u * x ∈ Ideal.span {u} * I := by
      rw [h]; exact (mem_span_mul_iff u J _).mpr ⟨x, hx, rfl⟩
    obtain ⟨y, hy, heq⟩ := (mem_span_mul_iff u I _).mp hux
    rwa [zsqrtd_mul_left_cancel hm hu heq]

lemma formIdeal_mul_conj {m : ℕ} (F : PForm m) :
    formIdeal F * formIdeal F.conj = Ideal.span {(F.a : Zsqrtd (-(m : ℤ)))} := by
  apply le_antisymm
  · rw [formIdeal, formIdeal, Ideal.span_mul_span', Ideal.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    dsimp only
    rw [SetLike.mem_coe, Ideal.mem_span_singleton]
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact ⟨F.a, rfl⟩
    · exact ⟨⟨F.k, 1⟩, by simp [PForm.conj]⟩
    · refine ⟨⟨-F.k, 1⟩, ?_⟩
      ext
      · simp [PForm.conj]; ring
      · simp [PForm.conj]
    · refine ⟨(-F.c : Zsqrtd (-(m : ℤ))), ?_⟩
      ext
      · simp [PForm.conj]; linear_combination F.hdisc
      · simp [PForm.conj]
  · rw [Ideal.span_le]
    rintro _ rfl
    have h1 : (F.a : Zsqrtd (-(m : ℤ))) * (F.a : Zsqrtd (-(m : ℤ))) ∈ formIdeal F * formIdeal F.conj :=
      Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp [PForm.conj]))
    have h2 : (F.a : Zsqrtd (-(m : ℤ))) * (2 * F.k : ℤ) ∈ formIdeal F * formIdeal F.conj := by
      have ha1 : (F.a : Zsqrtd (-(m : ℤ))) * ⟨F.k, 1⟩ ∈ formIdeal F * formIdeal F.conj :=
        Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp [PForm.conj]))
      have ha2 : (⟨-F.k, 1⟩ : Zsqrtd (-(m : ℤ))) * (F.a : Zsqrtd (-(m : ℤ))) ∈ formIdeal F * formIdeal F.conj :=
        Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp [PForm.conj]))
      have heq : (F.a : Zsqrtd (-(m : ℤ))) * ((2 * F.k : ℤ) : Zsqrtd (-(m : ℤ))) =
          (F.a : Zsqrtd (-(m : ℤ))) * ⟨F.k, 1⟩ - ⟨-F.k, 1⟩ * (F.a : Zsqrtd (-(m : ℤ))) := by
        ext
        · simp; ring
        · simp
      rw [heq]; exact Ideal.sub_mem _ ha1 ha2
    have h3 : (F.a : Zsqrtd (-(m : ℤ))) * (F.c : Zsqrtd (-(m : ℤ))) ∈ formIdeal F * formIdeal F.conj := by
      have hprod : (⟨-F.k, 1⟩ : Zsqrtd (-(m : ℤ))) * ⟨F.k, 1⟩ ∈ formIdeal F * formIdeal F.conj :=
        Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp [PForm.conj]))
      have heq : (F.a : Zsqrtd (-(m : ℤ))) * (F.c : Zsqrtd (-(m : ℤ))) =
          -(⟨-F.k, 1⟩ * ⟨F.k, 1⟩) := by
        ext
        · simp; linear_combination F.hdisc
        · simp
      rw [heq]; exact Submodule.neg_mem _ hprod
    set g1 := Int.gcd (2 * F.k) F.c
    have hbez1 : (g1 : ℤ) = (2 * F.k) * Int.gcdA (2 * F.k) F.c + F.c * Int.gcdB (2 * F.k) F.c :=
      Int.gcd_eq_gcd_ab (2 * F.k) F.c
    have hbez2 : (1 : ℤ) = F.a * Int.gcdA F.a g1 + (g1 : ℤ) * Int.gcdB F.a g1 := by
      have := Int.gcd_eq_gcd_ab F.a g1; rwa [F.hprim] at this
    have hcomb : (F.a : Zsqrtd (-(m : ℤ))) =
        (Int.gcdA F.a g1 : Zsqrtd (-(m : ℤ))) * ((F.a : Zsqrtd (-(m : ℤ))) * F.a) +
        ((Int.gcdB F.a g1 * Int.gcdA (2 * F.k) F.c : ℤ) : Zsqrtd (-(m : ℤ))) *
          ((F.a : Zsqrtd (-(m : ℤ))) * (2 * F.k : ℤ)) +
        ((Int.gcdB F.a g1 * Int.gcdB (2 * F.k) F.c : ℤ) : Zsqrtd (-(m : ℤ))) *
          ((F.a : Zsqrtd (-(m : ℤ))) * F.c) := by
      ext
      · simp
        have hmul : F.a = F.a * (F.a * Int.gcdA F.a g1 +
            ((2 * F.k) * Int.gcdA (2 * F.k) F.c + F.c * Int.gcdB (2 * F.k) F.c) * Int.gcdB F.a g1) := by
          rw [← hbez1, ← hbez2, mul_one]
        linarith
      · simp
    rw [hcomb]
    exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_left _ _ h2))
      (Ideal.mul_mem_left _ _ h3)

/-- Proper equivalence of primitive forms via scaling of ideals in `ℤ[√(-m)]`. -/
def FormEquiv {m : ℕ} (F₁ F₂ : PForm m) : Prop :=
  ∃ u v : Zsqrtd (-(m : ℤ)), u ≠ 0 ∧ v ≠ 0 ∧
    Ideal.span {u} * formIdeal F₁ = Ideal.span {v} * formIdeal F₂

lemma FormEquiv.refl {m : ℕ} (F : PForm m) : FormEquiv F F :=
  ⟨1, 1, one_ne_zero, one_ne_zero, rfl⟩

lemma FormEquiv.symm {m : ℕ} {F₁ F₂ : PForm m} (h : FormEquiv F₁ F₂) : FormEquiv F₂ F₁ := by
  obtain ⟨u, v, hu, hv, heq⟩ := h
  exact ⟨v, u, hv, hu, heq.symm⟩

lemma FormEquiv.trans {m : ℕ} (hm : 0 < m) {F₁ F₂ F₃ : PForm m}
    (h12 : FormEquiv F₁ F₂) (h23 : FormEquiv F₂ F₃) : FormEquiv F₁ F₃ := by
  obtain ⟨u₁, v₁, hu₁, hv₁, heq1⟩ := h12
  obtain ⟨u₂, v₂, hu₂, hv₂, heq2⟩ := h23
  refine ⟨u₁ * u₂, v₁ * v₂, zsqrtd_mul_ne_zero hm hu₁ hu₂, zsqrtd_mul_ne_zero hm hv₁ hv₂, ?_⟩
  rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton,
    mul_assoc, mul_comm (Ideal.span {u₂}) (formIdeal F₁), ← mul_assoc, heq1,
    mul_assoc, mul_comm (formIdeal F₂) (Ideal.span {u₂}), heq2, ← mul_assoc]

lemma formIdeal_shift {m : ℕ} (t : ℤ) (F : PForm m) :
    formIdeal (F.shift t) = formIdeal F := by
  ext z
  rw [mem_formIdeal_iff, mem_formIdeal_iff]
  simp only [PForm.shift]
  have heq : z.re + (F.k + t * F.a) * z.im = (z.re + F.k * z.im) + F.a * (t * z.im) := by ring
  rw [heq]
  exact dvd_add_left (dvd_mul_right F.a _)

lemma formEquiv_shift {m : ℕ} (t : ℤ) (F : PForm m) : FormEquiv F (F.shift t) :=
  ⟨1, 1, one_ne_zero, one_ne_zero, by rw [formIdeal_shift]⟩

lemma formEquiv_swap {m : ℕ} (hm : 0 < m) (F : PForm m) : FormEquiv F (F.swap hm) := by
  refine ⟨⟨F.k, 1⟩, (F.a : Zsqrtd (-(m : ℤ))), ?_, ?_, ?_⟩
  · intro h; have := congrArg Zsqrtd.im h; simp at this
  · intro h; have := congrArg Zsqrtd.re h; simp at this; linarith [F.ha]
  · apply le_antisymm
    · rw [formIdeal, Ideal.span_mul_span', Ideal.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      simp only [Set.mem_singleton_iff, Set.mem_insert_iff] at hx hy
      subst hx
      dsimp only
      rw [SetLike.mem_coe, mem_span_mul_iff]
      rcases hy with rfl | rfl
      · exact ⟨⟨F.k, 1⟩, Ideal.subset_span (by simp [PForm.swap]), by ring⟩
      · refine ⟨(-F.c : Zsqrtd (-(m : ℤ))), Submodule.neg_mem _ (Ideal.subset_span (by simp [PForm.swap])), ?_⟩
        ext
        · simp; linear_combination F.hdisc
        · simp
    · rw [formIdeal, Ideal.span_mul_span', Ideal.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      simp only [Set.mem_singleton_iff, Set.mem_insert_iff] at hx hy
      subst hx
      dsimp only
      rw [SetLike.mem_coe, mem_span_mul_iff]
      rcases hy with rfl | rfl
      · refine ⟨⟨F.k, -1⟩, ?_, ?_⟩
        · rw [mem_formIdeal_iff]; simp
        · ext
          · simp [PForm.swap]; linear_combination F.hdisc
          · simp [PForm.swap]
      · refine ⟨(F.a : Zsqrtd (-(m : ℤ))), Ideal.subset_span (by simp), ?_⟩
        ext
        · simp [PForm.swap]; ring
        · simp [PForm.swap]

lemma exists_isRed_formEquiv {m : ℕ} (hm : 0 < m) (F : PForm m) :
    ∃ G : PForm m, G.isRed ∧ FormEquiv F G := by
  suffices ∀ N : ℕ, ∀ F : PForm m, F.a.natAbs ≤ N → ∃ G : PForm m, G.isRed ∧ FormEquiv F G from
    this F.a.natAbs F le_rfl
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro F hFa
    let q : ℤ := (2 * F.k + F.a - 1) / (2 * F.a)
    let F₁ : PForm m := F.shift (-q)
    have hF1_eq : FormEquiv F F₁ := formEquiv_shift (-q) F
    have h2a_pos : 0 < 2 * F.a := by linarith [F.ha]
    have hmod_nn : 0 ≤ (2 * F.k + F.a - 1) % (2 * F.a) := Int.emod_nonneg _ (ne_of_gt h2a_pos)
    have hmod_lt : (2 * F.k + F.a - 1) % (2 * F.a) < 2 * F.a := Int.emod_lt_of_pos _ h2a_pos
    have hdiv_eq : 2 * F.a * q + (2 * F.k + F.a - 1) % (2 * F.a) = 2 * F.k + F.a - 1 :=
      Int.mul_ediv_add_emod _ _
    have hk1_lo : -F₁.a < 2 * F₁.k := by
      change -F.a < 2 * (F.k + (-q) * F.a); linarith
    have hk1_hi : 2 * F₁.k ≤ F₁.a := by
      change 2 * (F.k + (-q) * F.a) ≤ F.a; linarith
    have hk1_abs : |2 * F₁.k| ≤ F₁.a := abs_le.mpr ⟨by linarith, hk1_hi⟩
    by_cases hlt : F₁.c < F₁.a
    · let F₂ := F₁.swap hm
      have hF2_lt : F₂.a.natAbs < N := by
        have hc_pos := F₁.hc_pos hm
        have hF1a : F₁.a = F.a := rfl
        have hF2a : F₂.a = F₁.c := rfl
        omega
      obtain ⟨G, hGred, hGeq⟩ := ih F₂.a.natAbs hF2_lt F₂ le_rfl
      exact ⟨G, hGred, (hF1_eq.trans hm (formEquiv_swap hm F₁)).trans hm hGeq⟩
    · push Not at hlt
      by_cases heq : F₁.a = F₁.c
      · by_cases hk0 : 0 ≤ F₁.k
        · exact ⟨F₁, ⟨hk1_abs, hlt, fun _ => hk0⟩, hF1_eq⟩
        · let F₂ := F₁.swap hm
          have hF2_red : F₂.isRed := by
            refine ⟨?_, ?_, ?_⟩
            · simp only [F₂, PForm.swap, mul_neg, abs_neg, ← heq]; exact hk1_abs
            · simp only [F₂, PForm.swap, heq]; exact le_rfl
            · intro _; simp only [F₂, PForm.swap]; linarith
          exact ⟨F₂, hF2_red, hF1_eq.trans hm (formEquiv_swap hm F₁)⟩
      · refine ⟨F₁, ⟨hk1_abs, hlt, fun h => ?_⟩, hF1_eq⟩
        rcases h with habs | heq'
        · rcases abs_cases (2 * F₁.k) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
        · exact absurd heq' heq

/-- Elementary uniqueness of reduced primitive binary quadratic forms under `SL₂(ℤ)` equivalence. -/
lemma reduced_sl2_unique {m : ℕ} {F₁ F₂ : PForm m} (h1 : F₁.isRed) (h2 : F₂.isRed)
    {p q r s : ℤ} (hdet : p * s - q * r = 1)
    (ha : F₁.a = F₂.a * p ^ 2 - 2 * F₂.k * p * q + F₂.c * q ^ 2)
    (hc : F₁.c = F₂.a * r ^ 2 - 2 * F₂.k * r * s + F₂.c * s ^ 2)
    (hk : -F₁.k = F₂.a * p * r - F₂.k * (p * s + q * r) + F₂.c * q * s) : F₁ = F₂ := by
  have qf_ge : ∀ (F : PForm m), F.isRed → ∀ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) →
      F.a ≤ F.a * x ^ 2 - 2 * F.k * x * y + F.c * y ^ 2 := by
    intro F hF x y hne
    have hba := hF.1
    have hac := hF.2.1
    have hab : -F.a * |x * y| ≤ -2 * F.k * (x * y) := by
      have h1 : |2 * F.k * (x * y)| ≤ F.a * |x * y| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hba (abs_nonneg _)
      have h2 := (abs_le.mp h1).2
      linarith
    have hxy_abs : |x * y| = |x| * |y| := abs_mul x y
    have hcore : 1 ≤ |x| ^ 2 - |x| * |y| + |y| ^ 2 := by
      have hxnn := abs_nonneg x
      have hynn := abs_nonneg y
      have h0 : |x| ≠ 0 ∨ |y| ≠ 0 := by rwa [abs_ne_zero, abs_ne_zero]
      rcases h0 with hx | hy
      · have hx1 : 1 ≤ |x| := by omega
        by_cases hy0 : |y| = 0
        · rw [hy0]; nlinarith only [hx1]
        · have hy1 : 1 ≤ |y| := by omega
          nlinarith only [hx1, hy1, sq_nonneg (|x| - |y|)]
      · have hy1 : 1 ≤ |y| := by omega
        by_cases hx0 : |x| = 0
        · rw [hx0]; nlinarith only [hy1]
        · have hx1 : 1 ≤ |x| := by omega
          nlinarith only [hx1, hy1, sq_nonneg (|x| - |y|)]
    have hsq : F.a * x ^ 2 - 2 * F.k * x * y + F.c * y ^ 2 ≥
        F.a * (|x| ^ 2 - |x| * |y| + |y| ^ 2) := by
      rw [hxy_abs] at hab
      rw [← sq_abs x, ← sq_abs y]
      nlinarith only [hab, hac, sq_nonneg y]
    nlinarith only [hsq, hcore, F.ha]
  have ha_ge : F₂.a ≤ F₁.a := by
    rw [ha]; apply qf_ge F₂ h2 p q
    by_contra h; push Not at h; rw [h.1, h.2] at hdet; norm_num at hdet
  have ha_le : F₁.a ≤ F₂.a := by
    have hinv : F₂.a = F₁.a * s ^ 2 + 2 * F₁.k * s * q + F₁.c * q ^ 2 := by
      have hsub1 : F₁.a * s ^ 2 + 2 * F₁.k * s * q + F₁.c * q ^ 2 =
          F₂.a * (p * s - q * r) ^ 2 := by linear_combination s ^ 2 * ha - 2 * s * q * hk + q ^ 2 * hc
      rw [hdet, one_pow, mul_one] at hsub1; exact hsub1.symm
    have hqf := qf_ge F₁ h1 s (-q) (by by_contra h; push Not at h; rw [h.1, neg_eq_zero.mp h.2] at hdet; norm_num at hdet)
    linarith only [hinv, hqf]
  have ha_eq : F₁.a = F₂.a := le_antisymm ha_le ha_ge
  have hba1 := h1.1; have hac1 := h1.2.1; have htie1 := h1.2.2
  have hba2 := h2.1; have hac2 := h2.2.1; have htie2 := h2.2.2
  have hq_small : |q| ≤ 1 := by
    by_contra hq2; push Not at hq2
    have hq2' : 2 ≤ |q| := by omega
    have hab : -F₂.a * (|p| * |q|) ≤ -2 * F₂.k * p * q := by
      have h1' : |2 * F₂.k * (p * q)| ≤ F₂.a * |p * q| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hba2 (abs_nonneg _)
      have h2' := (abs_le.mp h1').2
      rw [abs_mul] at h2'
      linarith only [h2']
    have h1' : F₂.a * p ^ 2 - 2 * F₂.k * p * q + F₂.c * q ^ 2 ≥
        F₂.a * (|p| ^ 2 - |p| * |q| + |q| ^ 2) := by
      rw [← sq_abs p, ← sq_abs q]; nlinarith only [hab, hac2, sq_nonneg q]
    have h2' : 4 * (|p| ^ 2 - |p| * |q| + |q| ^ 2) = (2 * |p| - |q|) ^ 2 + 3 * |q| ^ 2 := by ring
    have h3' : 3 ≤ |p| ^ 2 - |p| * |q| + |q| ^ 2 := by
      nlinarith only [h2', hq2', sq_nonneg (2 * |p| - |q|)]
    nlinarith only [ha, ha_eq, h1', h3', F₂.ha]
  have hq_cases : q = 0 ∨ q = 1 ∨ q = -1 := by
    have := abs_le.mp hq_small; omega
  have h1' := abs_le.mp hba1
  have h2' := abs_le.mp hba2
  have hdisc_eq : F₁.a * F₁.c - F₁.k ^ 2 = F₂.a * F₂.c - F₂.k ^ 2 := by rw [F₁.hdisc, F₂.hdisc]
  have hk_eq : F₁.k = F₂.k := by
    rcases hq_cases with rfl | rfl | rfl
    · have hps : p * s = 1 := by linarith only [hdet]
      have hk_rel : F₁.k = F₂.k - F₂.a * (p * r) := by
        rw [hps] at hk; linarith only [hk]
      have hpr_bound : -1 ≤ p * r ∧ p * r ≤ 1 := by
        constructor <;> nlinarith only [hk_rel, h1'.1, h1'.2, h2'.1, h2'.2, ha_eq, F₂.ha]
      have hpr_cases : p * r = 0 ∨ p * r = 1 ∨ p * r = -1 := by omega
      rcases hpr_cases with h0 | h1p | hm1
      · rw [h0] at hk_rel; linarith only [hk_rel]
      · rw [h1p] at hk_rel
        have hk1_neg : 2 * F₁.k = -F₁.a := by linarith only [hk_rel, h1'.1, h2'.2, ha_eq]
        have h0' : 0 ≤ F₁.k := htie1 (Or.inl (by rw [hk1_neg, abs_neg, abs_of_pos F₁.ha]))
        linarith only [hk1_neg, h0', F₁.ha]
      · rw [hm1] at hk_rel
        have hk2_neg : 2 * F₂.k = -F₂.a := by linarith only [hk_rel, h1'.2, h2'.1, ha_eq]
        have h0' : 0 ≤ F₂.k := htie2 (Or.inl (by rw [hk2_neg, abs_neg, abs_of_pos F₂.ha]))
        linarith only [hk2_neg, h0', F₂.ha]
    · -- q = 1
      have ha1 : F₂.a = F₂.a * p ^ 2 - 2 * F₂.k * p + F₂.c := by linarith only [ha, ha_eq]
      have hp_bound : -1 ≤ p ∧ p ≤ 1 := by
        constructor
        · by_contra h; push Not at h; have hp2 : p ≤ -2 := by omega
          have hpp : 2 ≤ p ^ 2 + p := by nlinarith only [hp2]
          have hpk : 0 ≤ (-p) * (F₂.a + 2 * F₂.k) := by nlinarith only [hp2, h2'.1]
          nlinarith only [ha1, hpp, hpk, hac2, F₂.ha]
        · by_contra h; push Not at h; have hp2 : 2 ≤ p := by omega
          have hpp : 2 ≤ p ^ 2 - p := by nlinarith only [hp2]
          have hpk : 0 ≤ p * (F₂.a - 2 * F₂.k) := by nlinarith only [hp2, h2'.2]
          nlinarith only [ha1, hpp, hpk, hac2, F₂.ha]
      have hp_cases : p = 0 ∨ p = 1 ∨ p = -1 := by omega
      rcases hp_cases with rfl | rfl | rfl
      · have hca2 : F₂.a = F₂.c := by linarith only [ha1]
        have hr_eq : r = -1 := by linarith only [hdet]
        have hk2_nn : 0 ≤ F₂.k := htie2 (Or.inr hca2)
        have hsum : F₁.k + F₂.k = -F₂.a * s := by
          rw [hr_eq, ← hca2] at hk; linarith only [hk]
        have hs_lo : -1 ≤ s := by nlinarith only [hsum, h1'.2, h2'.2, ha_eq, F₂.ha]
        have hs_hi : s ≤ 1 := by nlinarith only [hsum, h1'.1, h2'.1, ha_eq, F₂.ha]
        have hs_cases : s = 0 ∨ s = -1 ∨ s = 1 := by omega
        rcases hs_cases with rfl | rfl | rfl
        · have hc1_eq : F₁.c = F₂.a := by rw [hr_eq] at hc; linarith only [hc]
          have hk1_nn : 0 ≤ F₁.k := htie1 (Or.inr (by linarith only [ha_eq, hc1_eq]))
          linarith only [hsum, hk1_nn, hk2_nn]
        · linarith only [hsum, h1'.2, h2'.2, ha_eq]
        · linarith only [hsum, h1'.1, h2'.1, hk2_nn, ha_eq, F₂.ha]
      · have hca2 : F₂.a = F₂.c := by nlinarith only [ha1, h2'.2, hac2]
        have hk2_eq : 2 * F₂.k = F₂.a := by linarith only [ha1, hca2]
        have hs_eq : s = r + 1 := by linarith only [hdet]
        have hk1_rel : 2 * F₁.k = -F₂.a * (2 * r + 1) := by
          rw [hs_eq, ← hca2] at hk; linear_combination -2 * hk + (2 * r + 1) * hk2_eq
        have hr_lo : -1 ≤ r := by nlinarith only [hk1_rel, h1'.2, ha_eq, F₂.ha]
        have hr_hi : r ≤ 0 := by nlinarith only [hk1_rel, h1'.1, ha_eq, F₂.ha]
        have hr_cases : r = 0 ∨ r = -1 := by omega
        rcases hr_cases with rfl | rfl
        · have hk1_neg : 2 * F₁.k = -F₁.a := by linarith only [hk1_rel, ha_eq]
          have h0' : 0 ≤ F₁.k := htie1 (Or.inl (by rw [hk1_neg, abs_neg, abs_of_pos F₁.ha]))
          linarith only [hk1_neg, h0', F₁.ha]
        · linarith only [hk1_rel, hk2_eq]
      · have hca2 : F₂.a = F₂.c := by nlinarith only [ha1, h2'.1, hac2]
        have hk2_eq : 2 * F₂.k = -F₂.a := by linarith only [ha1, hca2]
        have hk2_nn : 0 ≤ F₂.k := htie2 (Or.inr hca2)
        linarith only [hk2_eq, hk2_nn, F₂.ha]
    · -- q = -1
      have ha1 : F₂.a = F₂.a * p ^ 2 + 2 * F₂.k * p + F₂.c := by linarith only [ha, ha_eq]
      have hp_bound : -1 ≤ p ∧ p ≤ 1 := by
        constructor
        · by_contra h; push Not at h; have hp2 : p ≤ -2 := by omega
          have hpp : 2 ≤ p ^ 2 + p := by nlinarith only [hp2]
          have hpk : 0 ≤ (-p) * (F₂.a - 2 * F₂.k) := by nlinarith only [hp2, h2'.2]
          nlinarith only [ha1, hpp, hpk, hac2, F₂.ha]
        · by_contra h; push Not at h; have hp2 : 2 ≤ p := by omega
          have hpp : 2 ≤ p ^ 2 - p := by nlinarith only [hp2]
          have hpk : 0 ≤ p * (F₂.a + 2 * F₂.k) := by nlinarith only [hp2, h2'.1]
          nlinarith only [ha1, hpp, hpk, hac2, F₂.ha]
      have hp_cases : p = 0 ∨ p = 1 ∨ p = -1 := by omega
      rcases hp_cases with rfl | rfl | rfl
      · have hca2 : F₂.a = F₂.c := by linarith only [ha1]
        have hr_eq : r = 1 := by linarith only [hdet]
        have hk2_nn : 0 ≤ F₂.k := htie2 (Or.inr hca2)
        have hsum : F₁.k + F₂.k = F₂.a * s := by
          rw [hr_eq, ← hca2] at hk; linarith only [hk]
        have hs_lo : -1 ≤ s := by nlinarith only [hsum, h1'.1, h2'.1, ha_eq, F₂.ha]
        have hs_hi : s ≤ 1 := by nlinarith only [hsum, h1'.2, h2'.2, ha_eq, F₂.ha]
        have hs_cases : s = 0 ∨ s = 1 ∨ s = -1 := by omega
        rcases hs_cases with rfl | rfl | rfl
        · have hc1_eq : F₁.c = F₂.a := by rw [hr_eq] at hc; linarith only [hc]
          have hk1_nn : 0 ≤ F₁.k := htie1 (Or.inr (by linarith only [ha_eq, hc1_eq]))
          linarith only [hsum, hk1_nn, hk2_nn]
        · linarith only [hsum, h1'.2, h2'.2, ha_eq]
        · linarith only [hsum, h1'.1, h2'.1, hk2_nn, ha_eq, F₂.ha]
      · have hca2 : F₂.a = F₂.c := by nlinarith only [ha1, h2'.1, hac2]
        have hk2_eq : 2 * F₂.k = -F₂.a := by linarith only [ha1, hca2]
        have hk2_nn : 0 ≤ F₂.k := htie2 (Or.inr hca2)
        linarith only [hk2_eq, hk2_nn, F₂.ha]
      · have hca2 : F₂.a = F₂.c := by nlinarith only [ha1, h2'.2, hac2]
        have hk2_eq : 2 * F₂.k = F₂.a := by linarith only [ha1, hca2]
        have hr_eq : r = s + 1 := by linarith only [hdet]
        have hk1_rel : 2 * F₁.k = F₂.a * (2 * s + 1) := by
          rw [hr_eq, ← hca2] at hk; linear_combination -2 * hk - (2 * s + 1) * hk2_eq
        have hs_lo : -1 ≤ s := by nlinarith only [hk1_rel, h1'.1, ha_eq, F₂.ha]
        have hs_hi : s ≤ 0 := by nlinarith only [hk1_rel, h1'.2, ha_eq, F₂.ha]
        have hs_cases : s = 0 ∨ s = -1 := by omega
        rcases hs_cases with rfl | rfl
        · linarith only [hk1_rel, hk2_eq]
        · have hk1_neg : 2 * F₁.k = -F₁.a := by linarith only [hk1_rel, ha_eq]
          have h0' : 0 ≤ F₁.k := htie1 (Or.inl (by rw [hk1_neg, abs_neg, abs_of_pos F₁.ha]))
          linarith only [hk1_neg, h0', F₁.ha]
  have hc_eq : F₁.c = F₂.c := by
    rw [hk_eq] at hdisc_eq
    have : F₁.a * F₁.c = F₂.a * F₂.c := by linarith only [hdisc_eq]
    rw [ha_eq] at this
    exact mul_left_cancel₀ (ne_of_gt F₂.ha) this
  exact PForm.ext ha_eq hk_eq hc_eq

lemma isRed_eq_of_formEquiv {m : ℕ} (hm : 0 < m) {F₁ F₂ : PForm m}
    (h1 : F₁.isRed) (h2 : F₂.isRed) (heq : FormEquiv F₁ F₂) : F₁ = F₂ := by
  obtain ⟨u, v, hu, hv, hideal⟩ := heq
  have hbasis : ∀ (F : PForm m) (z : Zsqrtd (-(m : ℤ))), z ∈ formIdeal F →
      ∃ x y : ℤ, z = (x : Zsqrtd (-(m : ℤ))) * F.a + (y : Zsqrtd (-(m : ℤ))) * ⟨-F.k, 1⟩ := by
    intro F z hz
    obtain ⟨x, hx⟩ := (mem_formIdeal_iff F z).mp hz
    refine ⟨x, z.im, ?_⟩
    ext
    · simp; linarith
    · simp
  have h1a : u * (F₁.a : Zsqrtd (-(m : ℤ))) ∈ Ideal.span {v} * formIdeal F₂ := by
    rw [← hideal]; exact (mem_span_mul_iff u _ _).mpr ⟨F₁.a, Ideal.subset_span (by simp), rfl⟩
  have h1w : u * ⟨-F₁.k, 1⟩ ∈ Ideal.span {v} * formIdeal F₂ := by
    rw [← hideal]; exact (mem_span_mul_iff u _ _).mpr ⟨⟨-F₁.k, 1⟩, Ideal.subset_span (by simp), rfl⟩
  obtain ⟨z₁, hz₁, heq₁⟩ := (mem_span_mul_iff v _ _).mp h1a
  obtain ⟨z₂, hz₂, heq₂⟩ := (mem_span_mul_iff v _ _).mp h1w
  obtain ⟨p, q, rfl⟩ := hbasis F₂ z₁ hz₁
  obtain ⟨r, s, rfl⟩ := hbasis F₂ z₂ hz₂
  have h2a : v * (F₂.a : Zsqrtd (-(m : ℤ))) ∈ Ideal.span {u} * formIdeal F₁ := by
    rw [hideal]; exact (mem_span_mul_iff v _ _).mpr ⟨F₂.a, Ideal.subset_span (by simp), rfl⟩
  have h2w : v * ⟨-F₂.k, 1⟩ ∈ Ideal.span {u} * formIdeal F₁ := by
    rw [hideal]; exact (mem_span_mul_iff v _ _).mpr ⟨⟨-F₂.k, 1⟩, Ideal.subset_span (by simp), rfl⟩
  obtain ⟨w₁, hw₁, heq₃⟩ := (mem_span_mul_iff u _ _).mp h2a
  obtain ⟨w₂, hw₂, heq₄⟩ := (mem_span_mul_iff u _ _).mp h2w
  obtain ⟨p', q', rfl⟩ := hbasis F₁ w₁ hw₁
  obtain ⟨r', s', rfl⟩ := hbasis F₁ w₂ hw₂
  have huv : u * v ≠ 0 := zsqrtd_mul_ne_zero hm hu hv
  have hmat1 : (F₁.a : Zsqrtd (-(m : ℤ))) =
      ((p * p' + q * r' : ℤ) : Zsqrtd (-(m : ℤ))) * F₁.a +
      ((p * q' + q * s' : ℤ) : Zsqrtd (-(m : ℤ))) * ⟨-F₁.k, 1⟩ := by
    apply zsqrtd_mul_left_cancel hm huv
    calc (u * v) * F₁.a = v * (u * F₁.a) := by ring
      _ = v * (v * ((p : Zsqrtd (-(m : ℤ))) * F₂.a + (q : Zsqrtd (-(m : ℤ))) * ⟨-F₂.k, 1⟩)) := by rw [heq₁]
      _ = (p : Zsqrtd (-(m : ℤ))) * (v * (v * F₂.a)) + (q : Zsqrtd (-(m : ℤ))) * (v * (v * ⟨-F₂.k, 1⟩)) := by ring
      _ = (p : Zsqrtd (-(m : ℤ))) * (v * (u * ((p' : Zsqrtd (-(m : ℤ))) * F₁.a + (q' : Zsqrtd (-(m : ℤ))) * ⟨-F₁.k, 1⟩))) +
          (q : Zsqrtd (-(m : ℤ))) * (v * (u * ((r' : Zsqrtd (-(m : ℤ))) * F₁.a + (s' : Zsqrtd (-(m : ℤ))) * ⟨-F₁.k, 1⟩))) := by
            rw [heq₃, heq₄]
      _ = (u * v) * (((p * p' + q * r' : ℤ) : Zsqrtd (-(m : ℤ))) * F₁.a +
          ((p * q' + q * s' : ℤ) : Zsqrtd (-(m : ℤ))) * ⟨-F₁.k, 1⟩) := by push_cast; ring
  have hmat2 : (⟨-F₁.k, 1⟩ : Zsqrtd (-(m : ℤ))) =
      ((r * p' + s * r' : ℤ) : Zsqrtd (-(m : ℤ))) * F₁.a +
      ((r * q' + s * s' : ℤ) : Zsqrtd (-(m : ℤ))) * ⟨-F₁.k, 1⟩ := by
    apply zsqrtd_mul_left_cancel hm huv
    calc (u * v) * ⟨-F₁.k, 1⟩ = v * (u * ⟨-F₁.k, 1⟩) := by ring
      _ = v * (v * ((r : Zsqrtd (-(m : ℤ))) * F₂.a + (s : Zsqrtd (-(m : ℤ))) * ⟨-F₂.k, 1⟩)) := by rw [heq₂]
      _ = (r : Zsqrtd (-(m : ℤ))) * (v * (v * F₂.a)) + (s : Zsqrtd (-(m : ℤ))) * (v * (v * ⟨-F₂.k, 1⟩)) := by ring
      _ = (r : Zsqrtd (-(m : ℤ))) * (v * (u * ((p' : Zsqrtd (-(m : ℤ))) * F₁.a + (q' : Zsqrtd (-(m : ℤ))) * ⟨-F₁.k, 1⟩))) +
          (s : Zsqrtd (-(m : ℤ))) * (v * (u * ((r' : Zsqrtd (-(m : ℤ))) * F₁.a + (s' : Zsqrtd (-(m : ℤ))) * ⟨-F₁.k, 1⟩))) := by
            rw [heq₃, heq₄]
      _ = (u * v) * (((r * p' + s * r' : ℤ) : Zsqrtd (-(m : ℤ))) * F₁.a +
          ((r * q' + s * s' : ℤ) : Zsqrtd (-(m : ℤ))) * ⟨-F₁.k, 1⟩) := by push_cast; ring
  have h12 : p * q' + q * s' = 0 := by have := congrArg Zsqrtd.im hmat1; simp at this; linarith
  have h11 : p * p' + q * r' = 1 := by
    have := congrArg Zsqrtd.re hmat1; simp [h12] at this
    exact mul_right_cancel₀ (ne_of_gt F₁.ha) (by linarith)
  have h22 : r * q' + s * s' = 1 := by have := congrArg Zsqrtd.im hmat2; simp at this; linarith
  have h21 : r * p' + s * r' = 0 := by
    have := congrArg Zsqrtd.re hmat2; simp [h22] at this
    exact this.resolve_right (ne_of_gt F₁.ha)
  have hdet_mul : (p * s - q * r) * (p' * s' - q' * r') = 1 := by
    have halg : (p * s - q * r) * (p' * s' - q' * r') =
        (p * p' + q * r') * (r * q' + s * s') - (p * q' + q * s') * (r * p' + s * r') := by ring
    rw [halg, h11, h22, h12, h21]; ring
  have hprod_star : (u * ⟨-F₁.k, 1⟩) * star (u * (F₁.a : Zsqrtd (-(m : ℤ)))) =
      (v * ((r : Zsqrtd (-(m : ℤ))) * F₂.a + (s : Zsqrtd (-(m : ℤ))) * ⟨-F₂.k, 1⟩)) *
      star (v * ((p : Zsqrtd (-(m : ℤ))) * F₂.a + (q : Zsqrtd (-(m : ℤ))) * ⟨-F₂.k, 1⟩)) := by
    rw [heq₁, heq₂]
  have him_eq : u.norm * F₁.a = v.norm * F₂.a * (p * s - q * r) := by
    have h := congrArg Zsqrtd.im hprod_star
    simp only [Zsqrtd.im_mul, Zsqrtd.re_mul, zsqrtd_re_star, zsqrtd_im_star, zsqrtd_re_intCast,
      zsqrtd_im_intCast, Zsqrtd.re_add, Zsqrtd.im_add, zsqrtd_norm_eq] at h ⊢
    linear_combination h
  have hu_pos : 0 < u.norm := zsqrtd_norm_pos hm hu
  have hv_pos : 0 < v.norm := zsqrtd_norm_pos hm hv
  have hdet_pos : 0 < p * s - q * r := by
    have h1' : 0 < u.norm * F₁.a := mul_pos hu_pos F₁.ha
    have h2' : 0 < v.norm * F₂.a := mul_pos hv_pos F₂.ha
    nlinarith
  have hdet : p * s - q * r = 1 := by
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one ⟨p' * s' - q' * r', hdet_mul.symm⟩) with h | h <;> omega
  have hscale : u.norm * F₁.a = v.norm * F₂.a := by rw [him_eq, hdet, mul_one]
  have hnorm1 : u.norm * F₁.a ^ 2 = v.norm * F₂.a * (F₂.a * p ^ 2 - 2 * F₂.k * p * q + F₂.c * q ^ 2) := by
    have h := congrArg Zsqrtd.norm heq₁
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_mul] at h
    have hL : (F₁.a : Zsqrtd (-(m : ℤ))).norm = F₁.a ^ 2 := by simp [zsqrtd_norm_eq]
    have hR : ((p : Zsqrtd (-(m : ℤ))) * F₂.a + (q : Zsqrtd (-(m : ℤ))) * ⟨-F₂.k, 1⟩).norm =
        F₂.a * (F₂.a * p ^ 2 - 2 * F₂.k * p * q + F₂.c * q ^ 2) := by
      simp only [zsqrtd_norm_eq, Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_mul, Zsqrtd.im_mul,
        zsqrtd_re_intCast, zsqrtd_im_intCast]
      linear_combination -q ^ 2 * F₂.hdisc
    rw [hL, hR] at h; linarith
  have hnorm2 : u.norm * (F₁.a * F₁.c) = v.norm * F₂.a * (F₂.a * r ^ 2 - 2 * F₂.k * r * s + F₂.c * s ^ 2) := by
    have h := congrArg Zsqrtd.norm heq₂
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_mul] at h
    have hL : (⟨-F₁.k, 1⟩ : Zsqrtd (-(m : ℤ))).norm = F₁.a * F₁.c := by
      simp only [zsqrtd_norm_eq]; linear_combination -F₁.hdisc
    have hR : ((r : Zsqrtd (-(m : ℤ))) * F₂.a + (s : Zsqrtd (-(m : ℤ))) * ⟨-F₂.k, 1⟩).norm =
        F₂.a * (F₂.a * r ^ 2 - 2 * F₂.k * r * s + F₂.c * s ^ 2) := by
      simp only [zsqrtd_norm_eq, Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_mul, Zsqrtd.im_mul,
        zsqrtd_re_intCast, zsqrtd_im_intCast]
      linear_combination -s ^ 2 * F₂.hdisc
    rw [hL, hR] at h; linarith
  have hre_eq : -(u.norm * F₁.a) * F₁.k =
      v.norm * F₂.a * (F₂.a * p * r - F₂.k * (p * s + q * r) + F₂.c * q * s) := by
    have h := congrArg Zsqrtd.re hprod_star
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, zsqrtd_re_star, zsqrtd_im_star, zsqrtd_re_intCast,
      zsqrtd_im_intCast, Zsqrtd.re_add, Zsqrtd.im_add, zsqrtd_norm_eq] at h ⊢
    linear_combination h - (v.re ^ 2 + (m : ℤ) * v.im ^ 2) * q * s * F₂.hdisc
  have hscale_ne : v.norm * F₂.a ≠ 0 := ne_of_gt (mul_pos hv_pos F₂.ha)
  have ha_eq : F₁.a = F₂.a * p ^ 2 - 2 * F₂.k * p * q + F₂.c * q ^ 2 := by
    apply mul_left_cancel₀ hscale_ne
    calc v.norm * F₂.a * F₁.a = u.norm * F₁.a ^ 2 := by linear_combination -F₁.a * hscale
      _ = v.norm * F₂.a * (F₂.a * p ^ 2 - 2 * F₂.k * p * q + F₂.c * q ^ 2) := hnorm1
  have hc_eq : F₁.c = F₂.a * r ^ 2 - 2 * F₂.k * r * s + F₂.c * s ^ 2 := by
    apply mul_left_cancel₀ hscale_ne
    calc v.norm * F₂.a * F₁.c = u.norm * (F₁.a * F₁.c) := by linear_combination -F₁.c * hscale
      _ = v.norm * F₂.a * (F₂.a * r ^ 2 - 2 * F₂.k * r * s + F₂.c * s ^ 2) := hnorm2
  have hk_eq : -F₁.k = F₂.a * p * r - F₂.k * (p * s + q * r) + F₂.c * q * s := by
    apply mul_left_cancel₀ hscale_ne
    calc v.norm * F₂.a * (-F₁.k) = -(u.norm * F₁.a) * F₁.k := by linear_combination F₁.k * hscale
      _ = v.norm * F₂.a * (F₂.a * p * r - F₂.k * (p * s + q * r) + F₂.c * q * s) := hre_eq
  exact reduced_sl2_unique h1 h2 hdet ha_eq hc_eq hk_eq

/-- Ramified prime ideal `𝔮 = (q, r_q + √(-m))` in `ℤ[√(-m)]`. -/
def ramR (q : ℕ) : ℤ := if q = 2 then 1 else 0

def ramIdeal (m q : ℕ) : Ideal (Zsqrtd (-(m : ℤ))) :=
  Ideal.span {(q : Zsqrtd (-(m : ℤ))), ⟨ramR q, 1⟩}

lemma ramIdeal_sq {m q : ℕ} (hm_sqf : Squarefree m) (hq : q.Prime)
    (hcond : (q = 2 ∧ m % 4 = 1) ∨ (q ≠ 2 ∧ q ∣ m)) :
    ramIdeal m q * ramIdeal m q = Ideal.span {(q : Zsqrtd (-(m : ℤ)))} := by
  have hqdvd : (q : ℤ) ∣ ramR q ^ 2 + (m : ℤ) := by
    rcases hcond with ⟨rfl, hm1⟩ | ⟨hq2, hqm⟩
    · simp only [ramR, ↓reduceIte]; omega
    · simp [ramR, hq2]; exact_mod_cast hqm
  obtain ⟨c, hc⟩ := hqdvd
  have hc_ndvd : ¬ ((q : ℤ) ∣ c) := by
    intro hqc
    rcases hcond with ⟨rfl, hm1⟩ | ⟨hq2, _⟩
    · simp only [ramR, ↓reduceIte] at hc; omega
    · simp [ramR, hq2] at hc
      obtain ⟨d, hd⟩ := hqc
      have hq2m : q * q ∣ m := by
        have : ((q * q : ℕ) : ℤ) ∣ (m : ℤ) := ⟨d, by rw [hc, hd]; push_cast; ring⟩
        exact_mod_cast this
      exact hq.not_isUnit (hm_sqf q hq2m)
  have hcop : IsCoprime (q : ℤ) c := by
    have hpZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
    exact hpZ.coprime_iff_not_dvd.mpr hc_ndvd
  let F : PForm m :=
    { a := q
      k := -ramR q
      c := c
      ha := by exact_mod_cast hq.pos
      hdisc := by linarith
      hprim := by
        set g := Int.gcd (q : ℤ) (Int.gcd (2 * -ramR q) c : ℤ)
        have hgq : (g : ℤ) ∣ (q : ℤ) := Int.gcd_dvd_left _ _
        have hgc : (g : ℤ) ∣ c := dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_right _ _)
        obtain ⟨x, y, hxy⟩ := hcop
        have hg1 : (g : ℤ) ∣ 1 := by
          have := dvd_add (dvd_mul_of_dvd_right hgq x) (dvd_mul_of_dvd_right hgc y)
          rwa [hxy] at this
        exact Nat.eq_one_of_dvd_one (by exact_mod_cast hg1) }
  have hI1 : formIdeal F = ramIdeal m q := by
    simp only [formIdeal, ramIdeal, F, neg_neg, Int.cast_natCast]
  have hI2 : formIdeal F.conj = ramIdeal m q := by
    rw [← hI1]
    ext z
    rw [mem_formIdeal_iff, mem_formIdeal_iff]
    simp only [PForm.conj, F, neg_neg]
    have h2r : (q : ℤ) ∣ 2 * ramR q := by
      rcases hcond with ⟨rfl, _⟩ | ⟨hq2, _⟩ <;> simp [ramR, *]
    have heq : z.re + ramR q * z.im = (z.re + -ramR q * z.im) + (2 * ramR q) * z.im := by ring
    rw [heq]
    exact dvd_add_left (dvd_mul_of_dvd_left h2r _)
  calc ramIdeal m q * ramIdeal m q = formIdeal F * formIdeal F.conj := by rw [hI1, hI2]
    _ = Ideal.span {(q : Zsqrtd (-(m : ℤ)))} := formIdeal_mul_conj F

lemma exists_formEquiv_dvd_a {m q : ℕ} (hm : 0 < m) (hq : q.Prime)
    (hcond : (q = 2 ∧ m % 4 = 1) ∨ (q ≠ 2 ∧ q ∣ m)) (F : PForm m) :
    ∃ F₁ : PForm m, FormEquiv F F₁ ∧ (q : ℤ) ∣ F₁.a := by
  by_cases ha : (q : ℤ) ∣ F.a
  · exact ⟨F, FormEquiv.refl F, ha⟩
  · have : Fact q.Prime := ⟨hq⟩
    have ha_ne : (F.a : ZMod q) ≠ 0 := by
      intro h0
      exact ha ((ZMod.intCast_zmod_eq_zero_iff_dvd F.a q).mp h0)
    let t_mod : ZMod q := ((ramR q - F.k : ℤ) : ZMod q) * (F.a : ZMod q)⁻¹
    let t : ℤ := (t_mod.val : ℤ)
    have ht_eq : (F.a : ZMod q) * (t : ZMod q) + (F.k : ZMod q) = (ramR q : ZMod q) := by
      have ht_cast : (t : ZMod q) = t_mod := by simp [t]
      rw [ht_cast, mul_comm (F.a : ZMod q) t_mod]
      dsimp [t_mod]
      rw [mul_assoc, inv_mul_cancel₀ ha_ne, mul_one]
      push_cast; ring
    have hdvd_prod : (q : ℤ) ∣ F.a * (F.c + 2 * t * F.k + t ^ 2 * F.a) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have halg : F.a * (F.c + 2 * t * F.k + t ^ 2 * F.a) =
          (F.a * t + F.k) ^ 2 + (m : ℤ) := by linear_combination F.hdisc
      rw [halg]
      push_cast
      rw [ht_eq]
      rcases hcond with ⟨rfl, hm1⟩ | ⟨hq2, hqm⟩
      · have : ((ramR 2 ^ 2 + (m : ℤ) : ℤ) : ZMod 2) = 0 := by
          rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; simp [ramR]; omega
        simpa using this
      · have : ((ramR q ^ 2 + (m : ℤ) : ℤ) : ZMod q) = 0 := by
          rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; simp [ramR, hq2]; exact_mod_cast hqm
        simpa using this
    have hpZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
    have hdvd_c' : (q : ℤ) ∣ (F.c + 2 * t * F.k + t ^ 2 * F.a) :=
      (hpZ.dvd_or_dvd hdvd_prod).resolve_left ha
    let F₁ := (F.shift t).swap hm
    refine ⟨F₁, (formEquiv_shift t F).trans hm (formEquiv_swap hm (F.shift t)), hdvd_c'⟩

lemma mul_ramIdeal_exists {m q : ℕ} (hm : 0 < m) (hm_sqf : Squarefree m) (hq : q.Prime)
    (hcond : (q = 2 ∧ m % 4 = 1) ∨ (q ≠ 2 ∧ q ∣ m)) (F : PForm m) :
    ∃ F' : PForm m, ∃ u v : Zsqrtd (-(m : ℤ)), u ≠ 0 ∧ v ≠ 0 ∧
      Ideal.span {u} * (ramIdeal m q * formIdeal F) = Ideal.span {v} * formIdeal F' := by
  obtain ⟨F₁, ⟨u, v, hu, hv, hideal⟩, hqa⟩ := exists_formEquiv_dvd_a hm hq hcond F
  obtain ⟨a', ha'⟩ := hqa
  have ha'_pos : 0 < a' := by
    have hq_pos : (0 : ℤ) < q := by exact_mod_cast hq.pos
    nlinarith [F₁.ha]
  have hqdvd_k : (q : ℤ) ∣ (ramR q - F₁.k) := by
    have hk2 : (q : ℤ) ∣ (F₁.k ^ 2 - ramR q ^ 2) := by
      have h1 : F₁.k ^ 2 - ramR q ^ 2 = F₁.a * F₁.c - (ramR q ^ 2 + (m : ℤ)) := by
        linear_combination -F₁.hdisc
      rw [h1]
      refine dvd_sub (dvd_mul_of_dvd_left ⟨a', ha'⟩ _) ?_
      rcases hcond with ⟨rfl, hm1⟩ | ⟨hq2, hqm⟩
      · simp [ramR]; omega
      · simp [ramR, hq2]; exact_mod_cast hqm
    rcases hcond with ⟨rfl, _⟩ | ⟨hq2, _⟩
    · simp only [ramR, ↓reduceIte] at hk2 ⊢
      have h2p : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
      have hmul : (2 : ℤ) ∣ (1 - F₁.k) * (1 + F₁.k) := by
        obtain ⟨t, ht⟩ := hk2; exact ⟨-t, by push_cast at ht; linarith⟩
      rcases h2p.dvd_or_dvd hmul with h | h
      · exact h
      · obtain ⟨t, ht⟩ := h; exact ⟨1 - t, by push_cast; linarith⟩
    · simp only [ramR, hq2, ↓reduceIte] at hk2 ⊢
      have hpZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
      have hqk : (q : ℤ) ∣ F₁.k := hpZ.dvd_of_dvd_pow (by simpa using hk2 : (q : ℤ) ∣ F₁.k ^ 2)
      simpa using hqk.neg_right
  have hq_ndvd_c : ¬ ((q : ℤ) ∣ F₁.c) := by
    intro hqc
    rcases hcond with ⟨rfl, hm1⟩ | ⟨hq2, _⟩
    · simp only [ramR, ↓reduceIte] at hqdvd_k
      have hdisc := F₁.hdisc
      rw [ha'] at hdisc
      obtain ⟨c', hc'⟩ := hqc
      rw [hc'] at hdisc
      obtain ⟨k', hk'⟩ := hqdvd_k
      push_cast at hk' hdisc
      have hk_eq : F₁.k = 1 - 2 * k' := by linarith
      rw [hk_eq] at hdisc
      have hmod4 : (m : ℤ) = 4 * (a' * c' - k' ^ 2 + k') - 1 := by linarith
      omega
    · simp only [ramR, hq2, ↓reduceIte, zero_sub, dvd_neg] at hqdvd_k
      have hqd : q ∣ Int.gcd F₁.a (Int.gcd (2 * F₁.k) F₁.c : ℤ) :=
        Int.dvd_gcd ⟨a', ha'⟩ (Int.ofNat_dvd.mpr (Int.dvd_gcd (dvd_mul_of_dvd_right hqdvd_k 2) hqc))
      rw [F₁.hprim] at hqd
      exact hq.not_isUnit (isUnit_of_dvd_one hqd)
  have hq_ndvd_a' : ¬ ((q : ℤ) ∣ a') := by
    intro hqa'
    rcases hcond with ⟨rfl, hm1⟩ | ⟨hq2, _⟩
    · simp only [ramR, ↓reduceIte] at hqdvd_k
      have hdisc := F₁.hdisc
      rw [ha'] at hdisc
      obtain ⟨a'', ha''⟩ := hqa'
      rw [ha''] at hdisc
      obtain ⟨k', hk'⟩ := hqdvd_k
      push_cast at hk' hdisc
      have hk_eq : F₁.k = 1 - 2 * k' := by linarith
      rw [hk_eq] at hdisc
      have hmod4 : (m : ℤ) = 4 * (a'' * F₁.c - k' ^ 2 + k') - 1 := by linarith
      omega
    · simp only [ramR, hq2, ↓reduceIte, zero_sub, dvd_neg] at hqdvd_k
      obtain ⟨a'', ha''⟩ := hqa'
      obtain ⟨k', hk'⟩ := hqdvd_k
      have hq2m : q * q ∣ m := by
        have : ((q * q : ℕ) : ℤ) ∣ (m : ℤ) := ⟨a'' * F₁.c - k' ^ 2, by
          have := F₁.hdisc; rw [ha', ha'', hk'] at this; push_cast; linarith⟩
        exact_mod_cast this
      exact hq.not_isUnit (hm_sqf q hq2m)
  let F₂ : PForm m :=
    { a := a'
      k := F₁.k
      c := F₁.c * q
      ha := ha'_pos
      hdisc := by rw [← F₁.hdisc, ha']; ring
      hprim := by
        set g := Int.gcd a' (Int.gcd (2 * F₁.k) (F₁.c * q) : ℤ)
        have hga' : (g : ℤ) ∣ a' := Int.gcd_dvd_left _ _
        have hgk : (g : ℤ) ∣ 2 * F₁.k := dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_left _ _)
        have hgcq : (g : ℤ) ∣ F₁.c * q := dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_right _ _)
        have hcop_gq : IsCoprime (g : ℤ) (q : ℤ) := by
          have hpZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
          refine (hpZ.coprime_iff_not_dvd.mpr ?_).symm
          intro hqg; exact hq_ndvd_a' (dvd_trans hqg hga')
        have hgc : (g : ℤ) ∣ F₁.c := hcop_gq.dvd_of_dvd_mul_right hgcq
        have hga : (g : ℤ) ∣ F₁.a := by rw [ha']; exact dvd_mul_of_dvd_right hga' _
        have hg_nat : g ∣ Int.gcd F₁.a (Int.gcd (2 * F₁.k) F₁.c : ℤ) :=
          Int.dvd_gcd hga (Int.ofNat_dvd.mpr (Int.dvd_gcd hgk hgc))
        rw [F₁.hprim] at hg_nat
        exact Nat.eq_one_of_dvd_one hg_nat }
  have hram_eq : ramIdeal m q * formIdeal F₁ = Ideal.span {(q : Zsqrtd (-(m : ℤ)))} * formIdeal F₂ := by
    obtain ⟨t, ht⟩ := hqdvd_k
    have hqdvd_rm : (q : ℤ) ∣ (-ramR q * F₁.k - (m : ℤ)) := by
      have : -ramR q * F₁.k - (m : ℤ) = ramR q * (ramR q - F₁.k) - (ramR q ^ 2 + (m : ℤ)) := by ring
      rw [this]
      refine dvd_sub (dvd_mul_of_dvd_right ⟨t, ht⟩ _) ?_
      rcases hcond with ⟨rfl, hm1⟩ | ⟨hq2, hqm⟩
      · simp [ramR]; omega
      · simp [ramR, hq2]; exact_mod_cast hqm
    obtain ⟨s, hs⟩ := hqdvd_rm
    apply le_antisymm
    · rw [ramIdeal, formIdeal, Ideal.span_mul_span', Ideal.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      dsimp only
      rw [SetLike.mem_coe, mem_span_mul_iff]
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · refine ⟨(F₁.a : Zsqrtd (-(m : ℤ))), ?_, rfl⟩
        rw [mem_formIdeal_iff]; simp [F₂, ha']
      · exact ⟨⟨-F₁.k, 1⟩, Ideal.subset_span (by simp [F₂]), rfl⟩
      · refine ⟨(a' : Zsqrtd (-(m : ℤ))) * ⟨ramR q, 1⟩, ?_, ?_⟩
        · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp [F₂]))
        · ext
          · simp [ha']; ring
          · simp [ha']
      · refine ⟨⟨s, t⟩, ?_, ?_⟩
        · rw [mem_formIdeal_iff]
          have hq_pos : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
          refine ⟨-F₁.c, mul_left_cancel₀ hq_pos ?_⟩
          have : (q : ℤ) * (s + F₂.k * t) = (-ramR q * F₁.k - (m : ℤ)) + F₁.k * (ramR q - F₁.k) := by
            simp only [F₂]; rw [hs, ht]; ring
          rw [this]
          have hdisc := F₁.hdisc; rw [ha'] at hdisc
          simp only [F₂]; linarith
        · ext <;> simp <;> linarith
    · rw [formIdeal, Ideal.span_mul_span', Ideal.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      simp only [Set.mem_singleton_iff, Set.mem_insert_iff] at hx hy
      subst hx
      dsimp only
      rcases hy with rfl | rfl
      · have hmem1 : (q : Zsqrtd (-(m : ℤ))) * (F₁.a : Zsqrtd (-(m : ℤ))) ∈ ramIdeal m q * formIdeal F₁ :=
          Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
        have hmem2 : (q : Zsqrtd (-(m : ℤ))) * (-(a' * F₁.c) : Zsqrtd (-(m : ℤ))) ∈ ramIdeal m q * formIdeal F₁ := by
          have ha1 : (⟨ramR q, 1⟩ : Zsqrtd (-(m : ℤ))) * ⟨-F₁.k, 1⟩ ∈ ramIdeal m q * formIdeal F₁ :=
            Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
          have ha2 : (q : Zsqrtd (-(m : ℤ))) * ⟨-F₁.k, 1⟩ ∈ ramIdeal m q * formIdeal F₁ :=
            Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
          have heq : (q : Zsqrtd (-(m : ℤ))) * (-(a' * F₁.c) : Zsqrtd (-(m : ℤ))) =
              ⟨ramR q, 1⟩ * ⟨-F₁.k, 1⟩ - (t : Zsqrtd (-(m : ℤ))) * ((q : Zsqrtd (-(m : ℤ))) * ⟨-F₁.k, 1⟩) := by
            ext
            · simp
              have hdisc := F₁.hdisc; rw [ha'] at hdisc
              linear_combination -hdisc + F₁.k * ht
            · simp
              linarith [ht]
          rw [heq]; exact Ideal.sub_mem _ ha1 (Ideal.mul_mem_left _ _ ha2)
        have hcop_qc : IsCoprime (q : ℤ) F₁.c :=
          (Nat.prime_iff_prime_int.mp hq).coprime_iff_not_dvd.mpr hq_ndvd_c
        obtain ⟨α, β, hαβ⟩ := hcop_qc
        have hcomb : (q : Zsqrtd (-(m : ℤ))) * (F₂.a : Zsqrtd (-(m : ℤ))) =
            (α : Zsqrtd (-(m : ℤ))) * ((q : Zsqrtd (-(m : ℤ))) * (F₁.a : Zsqrtd (-(m : ℤ)))) +
            ((-β : ℤ) : Zsqrtd (-(m : ℤ))) * ((q : Zsqrtd (-(m : ℤ))) * (-(a' * F₁.c) : Zsqrtd (-(m : ℤ)))) := by
          ext
          · simp [F₂]
            have : (q : ℤ) * a' = (q : ℤ) * a' * (α * q + β * F₁.c) := by rw [hαβ, mul_one]
            rw [ha']; linarith
          · simp
        rw [hcomb]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hmem1) (Ideal.mul_mem_left _ _ hmem2)
      · exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp [F₂]))
  refine ⟨F₂, u, v * (q : Zsqrtd (-(m : ℤ))), hu, zsqrtd_mul_ne_zero hm hv ?_, ?_⟩
  · intro h0; have := congrArg Zsqrtd.re h0; simp at this; exact hq.ne_zero (by exact_mod_cast this)
  · calc Ideal.span {u} * (ramIdeal m q * formIdeal F)
        = ramIdeal m q * (Ideal.span {u} * formIdeal F) := by ring
      _ = ramIdeal m q * (Ideal.span {v} * formIdeal F₁) := by rw [hideal]
      _ = Ideal.span {v} * (ramIdeal m q * formIdeal F₁) := by ring
      _ = Ideal.span {v} * (Ideal.span {(q : Zsqrtd (-(m : ℤ)))} * formIdeal F₂) := by rw [hram_eq]
      _ = Ideal.span {v * (q : Zsqrtd (-(m : ℤ)))} * formIdeal F₂ := by
            rw [← mul_assoc, Ideal.span_singleton_mul_span_singleton]

lemma prod_ramIdeal_exists {m : ℕ} (hm : 0 < m) (hm_sqf : Squarefree m)
    {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime ∧ ((q = 2 ∧ m % 4 = 1) ∨ (q ≠ 2 ∧ q ∣ m)))
    (F : PForm m) :
    ∃ G : PForm m, G.isRed ∧ ∃ u v : Zsqrtd (-(m : ℤ)), u ≠ 0 ∧ v ≠ 0 ∧
      Ideal.span {u} * ((∏ q ∈ S, ramIdeal m q) * formIdeal F) = Ideal.span {v} * formIdeal G := by
  classical
  induction S using Finset.induction_on generalizing F with
  | empty =>
    obtain ⟨G, hGred, u, v, hu, hv, heq⟩ := exists_isRed_formEquiv hm F
    exact ⟨G, hGred, u, v, hu, hv, by simpa using heq⟩
  | @insert q S hqS ih =>
    have hq := hS q (Finset.mem_insert_self q S)
    have hS' : ∀ r ∈ S, r.Prime ∧ ((r = 2 ∧ m % 4 = 1) ∨ (r ≠ 2 ∧ r ∣ m)) :=
      fun r hr => hS r (Finset.mem_insert_of_mem hr)
    obtain ⟨F₁, u₁, v₁, hu₁, hv₁, heq₁⟩ := mul_ramIdeal_exists hm hm_sqf hq.1 hq.2 F
    obtain ⟨G, hGred, u₂, v₂, hu₂, hv₂, heq₂⟩ := ih hS' F₁
    refine ⟨G, hGred, u₁ * u₂, v₁ * v₂, zsqrtd_mul_ne_zero hm hu₁ hu₂, zsqrtd_mul_ne_zero hm hv₁ hv₂, ?_⟩
    rw [Finset.prod_insert hqS, ← Ideal.span_singleton_mul_span_singleton,
      ← Ideal.span_singleton_mul_span_singleton]
    calc Ideal.span {u₁} * Ideal.span {u₂} * (ramIdeal m q * (∏ r ∈ S, ramIdeal m r) * formIdeal F)
        = Ideal.span {u₂} * ((∏ r ∈ S, ramIdeal m r) * (Ideal.span {u₁} * (ramIdeal m q * formIdeal F))) := by ring
      _ = Ideal.span {u₂} * ((∏ r ∈ S, ramIdeal m r) * (Ideal.span {v₁} * formIdeal F₁)) := by rw [heq₁]
      _ = Ideal.span {v₁} * (Ideal.span {u₂} * ((∏ r ∈ S, ramIdeal m r) * formIdeal F₁)) := by ring
      _ = Ideal.span {v₁} * (Ideal.span {v₂} * formIdeal G) := by rw [heq₂]
      _ = Ideal.span {v₁} * Ideal.span {v₂} * formIdeal G := by ring

lemma prod_ramIdeal_sq {m : ℕ} (hm_sqf : Squarefree m)
    {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime ∧ ((q = 2 ∧ m % 4 = 1) ∨ (q ≠ 2 ∧ q ∣ m))) :
    (∏ q ∈ S, ramIdeal m q) * (∏ q ∈ S, ramIdeal m q) =
      Ideal.span {((∏ q ∈ S, q : ℕ) : Zsqrtd (-(m : ℤ)))} := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q S hqS ih =>
    have hq := hS q (Finset.mem_insert_self q S)
    have hS' : ∀ r ∈ S, r.Prime ∧ ((r = 2 ∧ m % 4 = 1) ∨ (r ≠ 2 ∧ r ∣ m)) :=
      fun r hr => hS r (Finset.mem_insert_of_mem hr)
    rw [Finset.prod_insert hqS, Finset.prod_insert hqS]
    calc ramIdeal m q * (∏ r ∈ S, ramIdeal m r) * (ramIdeal m q * ∏ r ∈ S, ramIdeal m r)
        = (ramIdeal m q * ramIdeal m q) * ((∏ r ∈ S, ramIdeal m r) * ∏ r ∈ S, ramIdeal m r) := by ring
      _ = Ideal.span {(q : Zsqrtd (-(m : ℤ)))} * Ideal.span {((∏ r ∈ S, r : ℕ) : Zsqrtd (-(m : ℤ)))} := by
            rw [ramIdeal_sq hm_sqf hq.1 hq.2, ih hS']
      _ = Ideal.span {((q * ∏ r ∈ S, r : ℕ) : Zsqrtd (-(m : ℤ)))} := by
            rw [Ideal.span_singleton_mul_span_singleton]; push_cast; rfl

lemma prod_ramIdeal_not_principal {m : ℕ} (hm1 : 1 < m) (hm_sqf : Squarefree m)
    {T : Finset ℕ} (hT : ∀ q ∈ T, q.Prime ∧ ((q = 2 ∧ m % 4 = 1) ∨ (q ≠ 2 ∧ q ∣ m)))
    (hd_ne_m : ∏ q ∈ T, q ≠ m) (hTne : T.Nonempty)
    (w : Zsqrtd (-(m : ℤ))) (hw : ∏ q ∈ T, ramIdeal m q = Ideal.span {w}) : False := by
  have hm : 0 < m := by omega
  set d := ∏ q ∈ T, q
  have hsq : Ideal.span {w ^ 2} = Ideal.span {(d : Zsqrtd (-(m : ℤ)))} := by
    rw [sq, ← Ideal.span_singleton_mul_span_singleton, ← hw]
    exact prod_ramIdeal_sq hm_sqf hT
  have hdvd1 : w ^ 2 ∣ (d : Zsqrtd (-(m : ℤ))) :=
    Ideal.mem_span_singleton.mp (by rw [hsq]; exact Ideal.subset_span rfl)
  have hdvd2 : (d : Zsqrtd (-(m : ℤ))) ∣ w ^ 2 :=
    Ideal.mem_span_singleton.mp (by rw [← hsq]; exact Ideal.subset_span rfl)
  obtain ⟨u₁, hu₁⟩ := hdvd1
  obtain ⟨u₂, hu₂⟩ := hdvd2
  have hn1 : (w ^ 2).norm ∣ ((d : Zsqrtd (-(m : ℤ)))).norm := ⟨u₁.norm, by rw [hu₁, Zsqrtd.norm_mul]⟩
  have hn2 : ((d : Zsqrtd (-(m : ℤ)))).norm ∣ (w ^ 2).norm := ⟨u₂.norm, by rw [hu₂, Zsqrtd.norm_mul]⟩
  have hwn_sq : (w ^ 2).norm = w.norm ^ 2 := by rw [sq, sq, Zsqrtd.norm_mul]
  have hdn_sq : ((d : Zsqrtd (-(m : ℤ)))).norm = (d : ℤ) ^ 2 := by simp [zsqrtd_norm_eq]
  rw [hwn_sq, hdn_sq] at hn1 hn2
  have hwn_eq_d : w.norm = (d : ℤ) := by
    have h1 : w.norm ^ 2 = (d : ℤ) ^ 2 := Int.dvd_antisymm (sq_nonneg _) (sq_nonneg _) hn1 hn2
    have h2 := zsqrtd_norm_nonneg w
    nlinarith
  have hd_gt1 : 1 < d := by
    obtain ⟨q₀, hq₀⟩ := hTne
    have hq₀p := (hT q₀ hq₀).1
    have h1 : 1 ≤ ∏ q ∈ T.erase q₀, q := Finset.one_le_prod' (fun q hq => (hT q (Finset.mem_of_mem_erase hq)).1.pos)
    have h2 : d = q₀ * ∏ q ∈ T.erase q₀, q := (Finset.mul_prod_erase T id hq₀).symm
    nlinarith [hq₀p.two_le]
  have hd_sqf : Squarefree d := by
    classical
    have hd_prod : ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime) → Squarefree (∏ q ∈ S, q) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | @insert a s has ih =>
        intro h
        rw [Finset.prod_insert has]
        have ha := h a (Finset.mem_insert_self a s)
        have hs := ih (fun q hq => h q (Finset.mem_insert_of_mem hq))
        have hcop : Nat.Coprime a (∏ q ∈ s, q) :=
          Nat.Coprime.prod_right (fun q hq =>
            (ha.coprime_iff_not_dvd.mpr (fun hdvd =>
              has ((Nat.prime_dvd_prime_iff_eq ha (h q (Finset.mem_insert_of_mem hq))).mp hdvd ▸ hq))))
        exact (Nat.squarefree_mul hcop).mpr ⟨ha.squarefree, hs⟩
    exact hd_prod T (fun q hq => (hT q hq).1)
  rw [zsqrtd_norm_eq] at hwn_eq_d
  by_cases hy : w.im = 0
  · rw [hy] at hwn_eq_d
    have hxsq : w.re.natAbs * w.re.natAbs = d := by
      have : ((w.re.natAbs * w.re.natAbs : ℕ) : ℤ) = (d : ℤ) := by
        push_cast; rw [← sq, sq_abs]; linarith
      exact_mod_cast this
    have hu : IsUnit w.re.natAbs := hd_sqf w.re.natAbs ⟨1, by rw [mul_one, hxsq]⟩
    have hx1 : w.re.natAbs = 1 := Nat.isUnit_iff.mp hu
    rw [hx1] at hxsq; omega
  · have hy2 : 1 ≤ w.im ^ 2 := by
      have h1 : 1 ≤ |w.im| := by
        have := abs_nonneg w.im; have : |w.im| ≠ 0 := abs_ne_zero.mpr hy; omega
      nlinarith [sq_abs w.im]
    have hm_le_d : m ≤ d := by
      have : (m : ℤ) ≤ (d : ℤ) := by nlinarith [sq_nonneg w.re]
      exact_mod_cast this
    have hm_eq : ∏ q ∈ m.primeFactors, q = m := by
      conv_rhs => rw [nat_eq_prod_primeFactors (Nat.ne_of_gt hm)]
      refine Finset.prod_congr rfl fun q hq => ?_
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hqm := Nat.dvd_of_mem_primeFactors hq
      have hfac1 : m.factorization q = 1 := by
        have hge := hqp.factorization_pos_of_dvd (Nat.ne_of_gt hm) hqm
        have hle : m.factorization q ≤ 1 := by
          by_contra h2; push Not at h2
          have hq2 : q * q ∣ m := by
            rw [← sq]; exact (hqp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hm)).mpr h2
          exact hqp.not_isUnit (hm_sqf q hq2)
        omega
      rw [hfac1, pow_one]
    -- Show d ∣ 2 * m if 2 ∈ T (so m % 4 = 1), or d ∣ m if 2 ∉ T
    by_cases h2T : 2 ∈ T
    · have hT_sub : T.erase 2 ⊆ m.primeFactors := by
        intro q hq
        have hqT := Finset.mem_of_mem_erase hq
        have hqne2 : q ≠ 2 := Finset.ne_of_mem_erase hq
        have hqp := (hT q hqT).1
        have hqm : q ∣ m := ((hT q hqT).2).resolve_left (fun h => hqne2 h.1) |>.2
        exact Nat.mem_primeFactors.mpr ⟨hqp, hqm, Nat.ne_of_gt hm⟩
      have hdvd_2m : d ∣ 2 * m := by
        have h1 : (∏ q ∈ T.erase 2, q) ∣ ∏ q ∈ m.primeFactors, q := Finset.prod_dvd_prod_of_subset _ _ _ hT_sub
        rw [hm_eq] at h1
        have hd_eq : d = 2 * ∏ q ∈ T.erase 2, q := (Finset.mul_prod_erase T id h2T).symm
        rw [hd_eq]; exact mul_dvd_mul_left 2 h1
      obtain ⟨k, hk⟩ := hdvd_2m
      have hk_cases : k = 1 ∨ k = 2 := by
        have hkle : k ≤ 2 := by nlinarith
        have hkpos : 1 ≤ k := by nlinarith
        omega
      rcases hk_cases with rfl | rfl
      · have hd2m : d = 2 * m := by omega
        have hy2_le : w.im ^ 2 ≤ 2 := by nlinarith [sq_nonneg w.re]
        have hy2_eq1 : w.im ^ 2 = 1 := by
          have habs : |w.im| ≤ 1 := by
            by_contra h; push Not at h
            have : 2 ≤ |w.im| := by omega
            nlinarith [sq_abs w.im]
          have : w.im ^ 2 ≤ 1 := by nlinarith [sq_abs w.im, abs_nonneg w.im]
          omega
        have hx2_eq_m : w.re.natAbs * w.re.natAbs = m := by
          have : ((w.re.natAbs * w.re.natAbs : ℕ) : ℤ) = (m : ℤ) := by
            push_cast; rw [← sq, sq_abs]; nlinarith
          exact_mod_cast this
        have hu : IsUnit w.re.natAbs := hm_sqf w.re.natAbs ⟨1, by rw [mul_one, hx2_eq_m]⟩
        have hx1 : w.re.natAbs = 1 := Nat.isUnit_iff.mp hu
        rw [hx1] at hx2_eq_m; omega
      · exact hd_ne_m (by omega)
    · have hT_sub : T ⊆ m.primeFactors := by
        intro q hq
        have hqne2 : q ≠ 2 := by rintro rfl; exact h2T hq
        have hqp := (hT q hq).1
        have hqm : q ∣ m := ((hT q hq).2).resolve_left (fun h => hqne2 h.1) |>.2
        exact Nat.mem_primeFactors.mpr ⟨hqp, hqm, Nat.ne_of_gt hm⟩
      have hdvd_m : d ∣ m := by
        have h1 : (∏ q ∈ T, q) ∣ ∏ q ∈ m.primeFactors, q := Finset.prod_dvd_prod_of_subset _ _ _ hT_sub
        rwa [hm_eq] at h1
      have hd_le_m : d ≤ m := Nat.le_of_dvd hm hdvd_m
      exact hd_ne_m (le_antisymm hd_le_m hm_le_d)

lemma two_pow_dvd_redSet_ncard {m : ℕ} (hm1 : 1 < m) (hm_sqf : Squarefree m)
    (hm_mod : m % 4 = 1 ∨ m % 4 = 2) :
    2 ^ (m.primeFactors.filter (· ≠ 2)).card ∣ (redSet m).ncard := by
  classical
  have hm : 0 < m := by omega
  let S_odd : Finset ℕ := m.primeFactors.filter (· ≠ 2)
  let P : Finset ℕ :=
    if h2 : 2 ∣ m then S_odd
    else
      if hne : S_odd.Nonempty then insert 2 (S_odd.erase (S_odd.min' hne))
      else ∅
  have hP_card : P.card = S_odd.card := by
    dsimp [P]
    split_ifs with h2 hne
    · rfl
    · have hmin : S_odd.min' hne ∈ S_odd := Finset.min'_mem S_odd hne
      have h2_not : 2 ∉ S_odd.erase (S_odd.min' hne) := by
        intro h; exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2 rfl
      rw [Finset.card_insert_of_notMem h2_not, Finset.card_erase_of_mem hmin]
      have : 1 ≤ S_odd.card := Finset.card_pos.mpr hne
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
  have hP_prop : ∀ q ∈ P, q.Prime ∧ ((q = 2 ∧ m % 4 = 1) ∨ (q ≠ 2 ∧ q ∣ m)) := by
    intro q hq
    dsimp [P] at hq
    split_ifs at hq with h2 hne
    · obtain ⟨hqm, hq2⟩ := Finset.mem_filter.mp hq
      exact ⟨Nat.prime_of_mem_primeFactors hqm, Or.inr ⟨hq2, Nat.dvd_of_mem_primeFactors hqm⟩⟩
    · have hm_odd : m % 4 = 1 := by
        rcases hm_mod with h | h
        · exact h
        · exfalso; exact h2 ⟨m / 2, by omega⟩
      rcases Finset.mem_insert.mp hq with rfl | hq'
      · exact ⟨Nat.prime_two, Or.inl ⟨rfl, hm_odd⟩⟩
      · obtain ⟨hqm, hq2⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase hq')
        exact ⟨Nat.prime_of_mem_primeFactors hqm, Or.inr ⟨hq2, Nat.dvd_of_mem_primeFactors hqm⟩⟩
    · simp at hq
  have hP_prod_ne_m : ∀ T ⊆ P, ∏ q ∈ T, q ≠ m := by
    intro T hTP hEq
    dsimp [P] at hTP
    split_ifs at hTP with h2 hne
    · have h2_ndvd : ¬ (2 ∣ ∏ q ∈ T, q) := by
        intro h2p
        obtain ⟨q, hqT, h2q⟩ := Nat.prime_two.prime.exists_mem_finset_dvd h2p
        have hqP := hTP hqT
        obtain ⟨hqm, hq2⟩ := Finset.mem_filter.mp hqP
        exact hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (Nat.prime_of_mem_primeFactors hqm)).mp h2q).symm
      rw [hEq] at h2_ndvd; exact h2_ndvd h2
    · set p₀ := S_odd.min' hne
      have hp₀_mem : p₀ ∈ S_odd := Finset.min'_mem S_odd hne
      have hp₀_p : p₀.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp₀_mem).1
      have hp₀_dvd : p₀ ∣ m := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp₀_mem).1
      have hp₀_ne2 : p₀ ≠ 2 := (Finset.mem_filter.mp hp₀_mem).2
      have hp₀_not_P : p₀ ∉ insert 2 (S_odd.erase p₀) := by
        simp [hp₀_ne2]
      have hp₀_ndvd : ¬ (p₀ ∣ ∏ q ∈ T, q) := by
        intro hd
        obtain ⟨q, hqT, hp₀q⟩ := hp₀_p.prime.exists_mem_finset_dvd hd
        have hqP := hTP hqT
        have hqp : q.Prime := by
          rcases Finset.mem_insert.mp hqP with rfl | hq'
          · exact Nat.prime_two
          · exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq')).1
        have hq_eq : p₀ = q := (Nat.prime_dvd_prime_iff_eq hp₀_p hqp).mp hp₀q
        rw [← hq_eq] at hqP
        exact hp₀_not_P hqP
      rw [hEq] at hp₀_ndvd; exact hp₀_ndvd hp₀_dvd
    · have hTe : T = ∅ := Finset.subset_empty.mp hTP
      rw [hTe, Finset.prod_empty] at hEq; omega
  -- Bijection between `redSet m` and `{F : PForm m | F.isRed}`
  let redForms : Set (PForm m) := {F : PForm m | F.isRed}
  have hdisc_eq : discAbs' m = 4 * m := by unfold discAbs'; rcases hm_mod with h | h <;> simp [h]
  have hbij : Set.BijOn (fun F : PForm m => (F.a, 2 * F.k, F.c)) redForms (redSet m) := by
    refine ⟨?_, ?_, ?_⟩
    · intro F hF
      refine ⟨F.ha, hF.1, hF.2.1, fun h => ?_, ?_, F.hprim⟩
      · have := hF.2.2 h; linarith
      · rw [hdisc_eq]; push_cast; linear_combination -4 * F.hdisc
    · intro F₁ _ F₂ _ heq
      have h1 : F₁.a = F₂.a := congrArg Prod.fst heq
      have h2 : 2 * F₁.k = 2 * F₂.k := congrArg (fun p => p.2.1) heq
      have h3 : F₁.c = F₂.c := congrArg (fun p => p.2.2) heq
      exact PForm.ext h1 (by omega) h3
    · rintro ⟨a, b, c⟩ ⟨ha, hba, hac, htie, hdisc, hprim⟩
      rw [hdisc_eq] at hdisc
      push_cast at hdisc
      have hb_even : 2 ∣ b := by
        have h2b2 : (2 : ℤ) ∣ b ^ 2 := ⟨2 * a * c - 2 * (m : ℤ), by linarith⟩
        exact (Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_of_dvd_pow h2b2
      obtain ⟨k, rfl⟩ := hb_even
      let F : PForm m := ⟨a, k, c, ha, by linarith, hprim⟩
      refine ⟨F, ⟨hba, hac, fun h => by have := htie h; linarith⟩, rfl⟩
  have hfin_red : redForms.Finite :=
    Set.Finite.of_finite_image ((redSet_finite m).subset hbij.mapsTo.image_subset) hbij.injOn
  rw [← hbij.ncard_eq]
  -- Define the action of subsets `S ⊆ P` on `redForms`
  let act (S : Finset ℕ) (F : PForm m) : PForm m :=
    if hS : S ⊆ P then
      (prod_ramIdeal_exists hm hm_sqf (fun q hq => hP_prop q (hS hq)) F).choose
    else F
  have hact_spec : ∀ {S : Finset ℕ} (hS : S ⊆ P) (F : PForm m),
      (act S F).isRed ∧ ∃ u v : Zsqrtd (-(m : ℤ)), u ≠ 0 ∧ v ≠ 0 ∧
        Ideal.span {u} * ((∏ q ∈ S, ramIdeal m q) * formIdeal F) = Ideal.span {v} * formIdeal (act S F) := by
    intro S hS F
    dsimp [act]; rw [dif_pos hS]
    exact (prod_ramIdeal_exists hm hm_sqf (fun q hq => hP_prop q (hS hq)) F).choose_spec
  have hact_unique : ∀ {S : Finset ℕ} (hS : S ⊆ P) {F G : PForm m},
      G.isRed → (∃ u v : Zsqrtd (-(m : ℤ)), u ≠ 0 ∧ v ≠ 0 ∧
        Ideal.span {u} * ((∏ q ∈ S, ramIdeal m q) * formIdeal F) = Ideal.span {v} * formIdeal G) →
      G = act S F := by
    intro S hS F G hG ⟨u₁, v₁, hu₁, hv₁, heq₁⟩
    obtain ⟨hAred, u₂, v₂, hu₂, hv₂, heq₂⟩ := hact_spec hS F
    apply isRed_eq_of_formEquiv hm hG hAred
    refine ⟨u₂ * v₁, u₁ * v₂, zsqrtd_mul_ne_zero hm hu₂ hv₁, zsqrtd_mul_ne_zero hm hu₁ hv₂, ?_⟩
    rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton]
    calc Ideal.span {u₂} * Ideal.span {v₁} * formIdeal G
        = Ideal.span {u₂} * (Ideal.span {v₁} * formIdeal G) := by ring
      _ = Ideal.span {u₂} * (Ideal.span {u₁} * ((∏ q ∈ S, ramIdeal m q) * formIdeal F)) := by rw [heq₁]
      _ = Ideal.span {u₁} * (Ideal.span {u₂} * ((∏ q ∈ S, ramIdeal m q) * formIdeal F)) := by ring
      _ = Ideal.span {u₁} * (Ideal.span {v₂} * formIdeal (act S F)) := by rw [heq₂]
      _ = Ideal.span {u₁} * Ideal.span {v₂} * formIdeal (act S F) := by ring
  have hact_empty : ∀ {F : PForm m}, F.isRed → act ∅ F = F := by
    intro F hF
    exact (hact_unique (Finset.empty_subset P) hF ⟨1, 1, one_ne_zero, one_ne_zero, by simp⟩).symm
  have hact_comp : ∀ {S₁ S₂ : Finset ℕ} (hS₁ : S₁ ⊆ P) (hS₂ : S₂ ⊆ P) (F : PForm m),
      act S₁ (act S₂ F) = act (symmDiff S₁ S₂) F := by
    intro S₁ S₂ hS₁ hS₂ F
    have hSD : symmDiff S₁ S₂ ⊆ P := by
      intro q hq
      rcases Finset.mem_symmDiff.mp hq with ⟨h, _⟩ | ⟨h, _⟩
      · exact hS₁ h
      · exact hS₂ h
    obtain ⟨h2red, u₂, v₂, hu₂, hv₂, heq₂⟩ := hact_spec hS₂ F
    obtain ⟨h1red, u₁, v₁, hu₁, hv₁, heq₁⟩ := hact_spec hS₁ (act S₂ F)
    apply hact_unique hSD h1red
    let I_inter := S₁ ∩ S₂
    have hI_sub : I_inter ⊆ P := fun q hq => hS₁ (Finset.mem_inter.mp hq).1
    have hprod_split : (∏ q ∈ S₁, ramIdeal m q) * (∏ q ∈ S₂, ramIdeal m q) =
        (∏ q ∈ symmDiff S₁ S₂, ramIdeal m q) * ((∏ q ∈ I_inter, ramIdeal m q) * (∏ q ∈ I_inter, ramIdeal m q)) := by
      have h1 : S₁ = (S₁ \ S₂) ∪ I_inter := (Finset.sdiff_union_inter S₁ S₂).symm
      have h2 : S₂ = (S₂ \ S₁) ∪ I_inter := by
        dsimp [I_inter]; rw [Finset.inter_comm]; exact (Finset.sdiff_union_inter S₂ S₁).symm
      have hd1 : Disjoint (S₁ \ S₂) I_inter := Finset.disjoint_sdiff_inter S₁ S₂
      have hd2 : Disjoint (S₂ \ S₁) I_inter := by
        rw [show I_inter = S₂ ∩ S₁ from Finset.inter_comm S₁ S₂]; exact Finset.disjoint_sdiff_inter S₂ S₁
      have hd3 : Disjoint (S₁ \ S₂) (S₂ \ S₁) :=
        Finset.disjoint_left.mpr (fun x hx1 hx2 => (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1)
      have hsd : symmDiff S₁ S₂ = (S₁ \ S₂) ∪ (S₂ \ S₁) := rfl
      have hp1 : ∏ q ∈ S₁, ramIdeal m q = (∏ q ∈ S₁ \ S₂, ramIdeal m q) * ∏ q ∈ I_inter, ramIdeal m q := by
        conv_lhs => rw [h1]
        exact Finset.prod_union hd1
      have hp2 : ∏ q ∈ S₂, ramIdeal m q = (∏ q ∈ S₂ \ S₁, ramIdeal m q) * ∏ q ∈ I_inter, ramIdeal m q := by
        conv_lhs => rw [h2]
        exact Finset.prod_union hd2
      rw [hp1, hp2, hsd, Finset.prod_union hd3]; ring
    set d_int := ∏ q ∈ I_inter, q
    have hd_ne : ((d_int : ℕ) : Zsqrtd (-(m : ℤ))) ≠ 0 := by
      intro h0
      have hd0 : d_int = 0 := by
        have := congrArg Zsqrtd.re h0; simp at this; exact_mod_cast this
      have hdpos : 0 < d_int := Finset.prod_pos (fun q hq => (hP_prop q (hI_sub hq)).1.pos)
      omega
    refine ⟨u₁ * u₂ * (d_int : Zsqrtd (-(m : ℤ))), v₁ * v₂,
      zsqrtd_mul_ne_zero hm (zsqrtd_mul_ne_zero hm hu₁ hu₂) hd_ne,
      zsqrtd_mul_ne_zero hm hv₁ hv₂, ?_⟩
    rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton,
      ← Ideal.span_singleton_mul_span_singleton]
    have hsq := prod_ramIdeal_sq hm_sqf (fun q hq => hP_prop q (hI_sub hq))
    calc Ideal.span {u₁} * Ideal.span {u₂} * Ideal.span {(d_int : Zsqrtd (-(m : ℤ)))} *
          ((∏ q ∈ symmDiff S₁ S₂, ramIdeal m q) * formIdeal F)
        = Ideal.span {u₁} * Ideal.span {u₂} *
          (((∏ q ∈ symmDiff S₁ S₂, ramIdeal m q) *
            ((∏ q ∈ I_inter, ramIdeal m q) * ∏ q ∈ I_inter, ramIdeal m q)) * formIdeal F) := by
          rw [hsq]; ring
      _ = Ideal.span {u₁} * ((∏ q ∈ S₁, ramIdeal m q) *
          (Ideal.span {u₂} * ((∏ q ∈ S₂, ramIdeal m q) * formIdeal F))) := by
          rw [← hprod_split]; ring
      _ = Ideal.span {u₁} * ((∏ q ∈ S₁, ramIdeal m q) * (Ideal.span {v₂} * formIdeal (act S₂ F))) := by
          rw [heq₂]
      _ = Ideal.span {v₂} * (Ideal.span {u₁} * ((∏ q ∈ S₁, ramIdeal m q) * formIdeal (act S₂ F))) := by
          ring
      _ = Ideal.span {v₂} * (Ideal.span {v₁} * formIdeal (act S₁ (act S₂ F))) := by rw [heq₁]
      _ = Ideal.span {v₁} * Ideal.span {v₂} * formIdeal (act S₁ (act S₂ F)) := by ring
  have hact_free : ∀ {T : Finset ℕ} (hT : T ⊆ P) {F : PForm m}, F.isRed → act T F = F → T = ∅ := by
    intro T hT F _ hfix
    by_contra hne
    have hTne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
    obtain ⟨_, u, v, hu, hv, heq⟩ := hact_spec hT F
    rw [hfix] at heq
    have heq' : Ideal.span {u} * (∏ q ∈ T, ramIdeal m q) = Ideal.span {v} := by
      have hmul : Ideal.span {(F.a : Zsqrtd (-(m : ℤ)))} * (Ideal.span {u} * ∏ q ∈ T, ramIdeal m q) =
          Ideal.span {(F.a : Zsqrtd (-(m : ℤ)))} * Ideal.span {v} := by
        rw [← formIdeal_mul_conj F]
        calc formIdeal F * formIdeal F.conj * (Ideal.span {u} * ∏ q ∈ T, ramIdeal m q)
            = formIdeal F.conj * (Ideal.span {u} * ((∏ q ∈ T, ramIdeal m q) * formIdeal F)) := by ring
          _ = formIdeal F.conj * (Ideal.span {v} * formIdeal F) := by rw [heq]
          _ = formIdeal F * formIdeal F.conj * Ideal.span {v} := by ring
      have hFa_ne : (F.a : Zsqrtd (-(m : ℤ))) ≠ 0 := by
        intro h0; have := congrArg Zsqrtd.re h0; simp at this; linarith [F.ha]
      exact ideal_span_mul_cancel hm hFa_ne hmul
    have hv_mem : v ∈ Ideal.span {u} * ∏ q ∈ T, ramIdeal m q := by
      rw [heq']; exact Ideal.subset_span rfl
    obtain ⟨w, hw_mem, rfl⟩ := (mem_span_mul_iff u _ v).mp hv_mem
    have hprinc : ∏ q ∈ T, ramIdeal m q = Ideal.span {w} := by
      apply ideal_span_mul_cancel hm hu
      rw [heq', Ideal.span_singleton_mul_span_singleton]
    exact prod_ramIdeal_not_principal hm1 hm_sqf (fun q hq => hP_prop q (hT hq))
      (hP_prod_ne_m T hT) hTne w hprinc
  -- Now partition the finite set `redForms.toFinset` into orbits of `P.powerset`, each of size `2^P.card`!
  let RF : Finset (PForm m) := hfin_red.toFinset
  have hRF_card : redForms.ncard = RF.card := by
    rw [Set.ncard_eq_toFinset_card redForms hfin_red]
  rw [hRF_card, ← hP_card]
  have horb_dvd : ∀ X : Finset (PForm m),
      (∀ F ∈ X, F.isRed) → (∀ F ∈ X, ∀ S ∈ P.powerset, act S F ∈ X) → 2 ^ P.card ∣ X.card := by
    intro X
    induction X using Finset.strongInduction with
    | H X ih =>
      intro hXred hXcl
      by_cases hemp : X = ∅
      · rw [hemp]; simp
      · obtain ⟨F₀, hF₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        let orb : Finset (PForm m) := P.powerset.image (fun S => act S F₀)
        have horb_sub : orb ⊆ X := by
          intro G hG
          obtain ⟨S, hSP, rfl⟩ := Finset.mem_image.mp hG
          exact hXcl F₀ hF₀ S hSP
        have horb_card : orb.card = 2 ^ P.card := by
          rw [Finset.card_image_of_injOn, Finset.card_powerset]
          intro S₁ hS₁ S₂ hS₂ heq
          dsimp only at heq
          have hS₁' := Finset.mem_powerset.mp hS₁
          have hS₂' := Finset.mem_powerset.mp hS₂
          have hfix : act (symmDiff S₁ S₂) F₀ = F₀ := by
            rw [← hact_comp hS₁' hS₂' F₀, ← heq, hact_comp hS₁' hS₁' F₀, symmDiff_self,
              Finset.bot_eq_empty, hact_empty (hXred F₀ hF₀)]
          have hsd : symmDiff S₁ S₂ ⊆ P := fun q hq => by
            rcases Finset.mem_symmDiff.mp hq with ⟨h, _⟩ | ⟨h, _⟩
            · exact hS₁' h
            · exact hS₂' h
          exact symmDiff_eq_bot.mp (hact_free hsd (hXred F₀ hF₀) hfix)
        have hlt : X \ orb ⊂ X := by
          refine Finset.sdiff_ssubset horb_sub ⟨F₀, ?_⟩
          refine Finset.mem_image.mpr ⟨∅, Finset.empty_mem_powerset P, hact_empty (hXred F₀ hF₀)⟩
        have hrem_dvd : 2 ^ P.card ∣ (X \ orb).card := by
          apply ih (X \ orb) hlt (fun F hF => hXred F (Finset.mem_sdiff.mp hF).1)
          intro F hF S hSP
          obtain ⟨hFX, hFnO⟩ := Finset.mem_sdiff.mp hF
          refine Finset.mem_sdiff.mpr ⟨hXcl F hFX S hSP, ?_⟩
          intro hO
          obtain ⟨S', hS'P, hEq⟩ := Finset.mem_image.mp hO
          apply hFnO
          have hSP' := Finset.mem_powerset.mp hSP
          have hS'P' := Finset.mem_powerset.mp hS'P
          refine Finset.mem_image.mpr ⟨symmDiff S S', Finset.mem_powerset.mpr (fun q hq => by
            rcases Finset.mem_symmDiff.mp hq with ⟨h, _⟩ | ⟨h, _⟩
            · exact hSP' h
            · exact hS'P' h), ?_⟩
          rw [← hact_comp hSP' hS'P' F₀, hEq, hact_comp hSP' hSP' F, symmDiff_self,
            Finset.bot_eq_empty, hact_empty (hXred F hFX)]
        have hcard_eq : X.card = (X \ orb).card + orb.card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr horb_sub,
            Nat.sub_add_cancel (Finset.card_le_card horb_sub)]
        rw [hcard_eq, horb_card]
        exact dvd_add hrem_dvd dvd_rfl
  refine horb_dvd RF (fun F hF => (hfin_red.mem_toFinset).mp hF) (fun F _ S hSP => ?_)
  exact (hfin_red.mem_toFinset).mpr (hact_spec (Finset.mem_powerset.mp hSP) F).1

/-! ## Part 4: Assembly of `OMA.R_oeis_a094740_R1.H2` -/

lemma qFactor_f2m {m f : ℕ} (hm : 0 < m) (hm_sqf : Squarefree m) (hf_odd : Odd f)
    (hm_no3 : ∀ p ∈ m.primeFactors, p % 4 ≠ 3) :
    (firstQuad (f ^ 2 * m)).ncard =
      2 ^ (m.primeFactors.filter (· ≠ 2)).card *
      ∏ p ∈ f.primeFactors,
        (if p ∈ m.primeFactors.filter (· ≠ 2) then f.factorization p + 1
         else if p % 4 = 1 then 2 * f.factorization p + 1 else 1) := by
  classical
  have hf_pos : 0 < f := by obtain ⟨k, rfl⟩ := hf_odd; omega
  have hf_ne : f ≠ 0 := Nat.ne_of_gt hf_pos
  have hm_ne : m ≠ 0 := Nat.ne_of_gt hm
  have hn_pos : 0 < f ^ 2 * m := Nat.mul_pos (pow_pos hf_pos 2) hm
  rw [firstQuad_eq_prod hn_pos]
  let S_odd : Finset ℕ := m.primeFactors.filter (· ≠ 2)
  have hS_odd_mod1 : ∀ p ∈ S_odd, p % 4 = 1 := by
    intro p hp
    obtain ⟨hpm, hp2⟩ := Finset.mem_filter.mp hp
    have hpr := Nat.prime_of_mem_primeFactors hpm
    have hodd : p % 2 = 1 := hpr.eq_two_or_odd.resolve_left hp2
    have hne3 := hm_no3 p hpm
    omega
  have h2_not_f : 2 ∉ f.primeFactors := by
    intro h
    have := Nat.dvd_of_mem_primeFactors h
    obtain ⟨k, hk⟩ := hf_odd; omega
  have hm_fac : ∀ p : ℕ, m.factorization p = if p ∈ m.primeFactors then 1 else 0 := by
    intro p
    split_ifs with hp
    · have hpr := Nat.prime_of_mem_primeFactors hp
      have hge := hpr.factorization_pos_of_dvd hm_ne (Nat.dvd_of_mem_primeFactors hp)
      have hle : m.factorization p ≤ 1 := by
        by_contra h2; push Not at h2
        have hq2 : p * p ∣ m := by
          rw [← sq]; exact (hpr.pow_dvd_iff_le_factorization hm_ne).mpr h2
        exact hpr.not_isUnit (hm_sqf p hq2)
      omega
    · by_cases hpr : p.Prime
      · exact Nat.factorization_eq_zero_of_not_dvd (fun hd => hp (Nat.mem_primeFactors.mpr ⟨hpr, hd, hm_ne⟩))
      · exact Nat.factorization_eq_zero_of_not_prime m hpr
  have hfac_eq : ∀ p : ℕ, (f ^ 2 * m).factorization p = 2 * f.factorization p + m.factorization p := by
    intro p
    rw [Nat.factorization_mul (pow_ne_zero 2 hf_ne) hm_ne, Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  have hpf_eq : (f ^ 2 * m).primeFactors = f.primeFactors ∪ m.primeFactors := by
    rw [Nat.primeFactors_mul (pow_ne_zero 2 hf_ne) hm_ne, Nat.primeFactors_pow f (by decide)]
  rw [hpf_eq]
  have h_erase2 : ∏ p ∈ f.primeFactors ∪ m.primeFactors, qFactor p ((f ^ 2 * m).factorization p) =
      ∏ p ∈ f.primeFactors ∪ S_odd, qFactor p ((f ^ 2 * m).factorization p) := by
    have hsub : f.primeFactors ∪ S_odd ⊆ f.primeFactors ∪ m.primeFactors :=
      Finset.union_subset_union_right (Finset.filter_subset _ _)
    symm
    refine Finset.prod_subset hsub fun p hp hnot => ?_
    have hp2 : p = 2 := by
      rcases Finset.mem_union.mp hp with hf | hmf
      · exact absurd (Finset.mem_union_left _ hf) hnot
      · by_contra hne
        exact hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmf, hne⟩))
    subst hp2; simp [qFactor]
  rw [h_erase2]
  -- Split `f.primeFactors ∪ S_odd` into `S_odd` and `f.primeFactors \ S_odd`
  have hunion : f.primeFactors ∪ S_odd = S_odd ∪ (f.primeFactors \ S_odd) := by
    ext p; simp; tauto
  have hdisj : Disjoint S_odd (f.primeFactors \ S_odd) := Finset.disjoint_sdiff
  rw [hunion, Finset.prod_union hdisj]
  have hS_prod : ∏ p ∈ S_odd, qFactor p ((f ^ 2 * m).factorization p) =
      2 ^ S_odd.card * ∏ p ∈ S_odd, (f.factorization p + 1) := by
    rw [← Finset.prod_const 2, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp1 := hS_odd_mod1 p hp
    have hp2 : p ≠ 2 := (Finset.mem_filter.mp hp).2
    have hpm : p ∈ m.primeFactors := (Finset.mem_filter.mp hp).1
    rw [hfac_eq, hm_fac, if_pos hpm]
    simp only [qFactor, hp2, ↓reduceIte, hp1]
    ring
  rw [hS_prod, mul_assoc]
  congr 1
  -- Show `(∏ p ∈ S_odd, (f.factorization p + 1)) * (∏ p ∈ f.primeFactors \ S_odd, qFactor p (2 * f.factorization p))`
  -- equals the product over `f.primeFactors`!
  have hS_f : ∏ p ∈ S_odd, (f.factorization p + 1) =
      ∏ p ∈ f.primeFactors ∩ S_odd, (f.factorization p + 1) := by
    symm
    refine Finset.prod_subset Finset.inter_subset_right fun p hp hnot => ?_
    have hpnf : p ∉ f.primeFactors := fun hf => hnot (Finset.mem_inter.mpr ⟨hf, hp⟩)
    have hfac0 : f.factorization p = 0 := by
      have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      exact Nat.factorization_eq_zero_of_not_dvd (fun hd => hpnf (Nat.mem_primeFactors.mpr ⟨hpr, hd, hf_ne⟩))
    rw [hfac0, zero_add]
  have hdiff_f : ∏ p ∈ f.primeFactors \ S_odd, qFactor p ((f ^ 2 * m).factorization p) =
      ∏ p ∈ f.primeFactors \ S_odd, (if p % 4 = 1 then 2 * f.factorization p + 1 else 1) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    obtain ⟨hpf, hpns⟩ := Finset.mem_sdiff.mp hp
    have hp2 : p ≠ 2 := by rintro rfl; exact h2_not_f hpf
    have hpnm : p ∉ m.primeFactors := fun hm' => hpns (Finset.mem_filter.mpr ⟨hm', hp2⟩)
    rw [hfac_eq, hm_fac, if_neg hpnm, add_zero]
    simp only [qFactor, hp2, ↓reduceIte]
    split_ifs with hp1 hev
    · rfl
    · rfl
    · exact absurd (even_two_mul _) hev
  rw [hS_f, hdiff_f]
  have hsplit_f : f.primeFactors = (f.primeFactors ∩ S_odd) ∪ (f.primeFactors \ S_odd) := by
    ext p; simp; tauto
  have hdisj_f : Disjoint (f.primeFactors ∩ S_odd) (f.primeFactors \ S_odd) :=
    Finset.disjoint_of_subset_left Finset.inter_subset_right Finset.disjoint_sdiff
  conv_rhs => rw [hsplit_f, Finset.prod_union hdisj_f]
  congr 1
  · refine Finset.prod_congr rfl fun p hp => ?_
    rw [if_pos (Finset.mem_inter.mp hp).2]
  · refine Finset.prod_congr rfl fun p hp => ?_
    rw [if_neg (Finset.mem_sdiff.mp hp).2]

lemma mod4_of_no_prime_mod4_eq3 {m : ℕ} (hm : 0 < m) (hm_sqf : Squarefree m)
    (hm_no3 : ∀ p ∈ m.primeFactors, p % 4 ≠ 3) : m % 4 = 1 ∨ m % 4 = 2 := by
  have hm_ne : m ≠ 0 := Nat.ne_of_gt hm
  have hm_eq : m = ∏ p ∈ m.primeFactors, p := by
    conv_lhs => rw [nat_eq_prod_primeFactors hm_ne]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hge := hpr.factorization_pos_of_dvd hm_ne (Nat.dvd_of_mem_primeFactors hp)
    have hle : m.factorization p ≤ 1 := by
      by_contra h2; push Not at h2
      have hq2 : p * p ∣ m := by
        rw [← sq]; exact (hpr.pow_dvd_iff_le_factorization hm_ne).mpr h2
      exact hpr.not_isUnit (hm_sqf p hq2)
    have : m.factorization p = 1 := by omega
    rw [this, pow_one]
  have hprod_mod1 : ∀ S : Finset ℕ, (∀ p ∈ S, p % 4 = 1) → (∏ p ∈ S, p) % 4 = 1 := by
    classical
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | @insert a s has ih =>
      intro h
      rw [Finset.prod_insert has, Nat.mul_mod, h a (Finset.mem_insert_self a s),
        ih (fun p hp => h p (Finset.mem_insert_of_mem hp))]
  by_cases h2 : 2 ∈ m.primeFactors
  · right
    have heq : m = 2 * ∏ p ∈ m.primeFactors.erase 2, p := by
      conv_lhs => rw [hm_eq]
      exact (Finset.mul_prod_erase m.primeFactors id h2).symm
    have h1 : (∏ p ∈ m.primeFactors.erase 2, p) % 4 = 1 := by
      apply hprod_mod1
      intro p hp
      have hpm := Finset.mem_of_mem_erase hp
      have hp2 := Finset.ne_of_mem_erase hp
      have hodd := (Nat.prime_of_mem_primeFactors hpm).eq_two_or_odd.resolve_left hp2
      have hne3 := hm_no3 p hpm
      omega
    rw [heq, Nat.mul_mod, h1]
  · left
    rw [hm_eq]
    apply hprod_mod1
    intro p hp
    have hp2 : p ≠ 2 := by rintro rfl; exact h2 hp
    have hodd := (Nat.prime_of_mem_primeFactors hp).eq_two_or_odd.resolve_left hp2
    have hne3 := hm_no3 p hp
    omega

lemma sqPairs_eq_zero_of_prime_mod4_eq3 {m f p : ℕ} (hm : 0 < m) (hm_sqf : Squarefree m)
    (hf_odd : Odd f) (hp : p ∈ m.primeFactors) (hp3 : p % 4 = 3) :
    (sqPairs (f ^ 2 * m)).ncard = 0 := by
  have hf_pos : 0 < f := by obtain ⟨k, rfl⟩ := hf_odd; omega
  have hf_ne : f ≠ 0 := Nat.ne_of_gt hf_pos
  have hm_ne : m ≠ 0 := Nat.ne_of_gt hm
  have hn_pos : 0 < f ^ 2 * m := Nat.mul_pos (pow_pos hf_pos 2) hm
  rw [sqPairs_ncard_eq_four_mul hn_pos, firstQuad_eq_prod hn_pos]
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hp_in : p ∈ (f ^ 2 * m).primeFactors := by
    rw [Nat.primeFactors_mul (pow_ne_zero 2 hf_ne) hm_ne]
    exact Finset.mem_union_right _ hp
  have hfac_m : m.factorization p = 1 := by
    have hge := hpr.factorization_pos_of_dvd hm_ne (Nat.dvd_of_mem_primeFactors hp)
    have hle : m.factorization p ≤ 1 := by
      by_contra h2; push Not at h2
      have hq2 : p * p ∣ m := by
        rw [← sq]; exact (hpr.pow_dvd_iff_le_factorization hm_ne).mpr h2
      exact hpr.not_isUnit (hm_sqf p hq2)
    omega
  have hfac_n : (f ^ 2 * m).factorization p = 2 * f.factorization p + 1 := by
    rw [Nat.factorization_mul (pow_ne_zero 2 hf_ne) hm_ne, Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hfac_m]
  have hq0 : qFactor p ((f ^ 2 * m).factorization p) = 0 := by
    rw [hfac_n]
    have hp2 : p ≠ 2 := by omega
    have hp1 : p % 4 ≠ 1 := by omega
    have hnot_even : ¬ Even (2 * f.factorization p + 1) := by
      rintro ⟨k, hk⟩; omega
    simp [qFactor, hp2, hp1, hnot_even]
  have hprod0 : ∏ q ∈ (f ^ 2 * m).primeFactors, qFactor q ((f ^ 2 * m).factorization q) = 0 :=
    Finset.prod_eq_zero hp_in hq0
  rw [hprod0, mul_zero]

theorem main_H2 :
    ∀ m f : ℕ, 0 < m → Squarefree m → Odd f →
      let r := (sqPairs (f ^ 2 * m)).ncard
      (m = 3 → r = 0) ∧
        (m = 1 → ∃ b : ℕ, r = 4 * b ∧ (5 < f → 5 * b ≤ 2 * f)) ∧
        (m ≠ 1 → m ≠ 3 →
          r = 0 ∨ ∃ j b : ℕ, (m % 4 = 1 ∨ m % 4 = 2) ∧ 2 ^ j ∣ (redSet m).ncard ∧
            r = 4 * 2 ^ j * b ∧ (f = 1 → b = 1) ∧ (1 < f → 5 * b ≤ 3 * f)) := by
  intro m f hm hm_sqf hf_odd
  have hf_pos : 0 < f := by obtain ⟨k, rfl⟩ := hf_odd; omega
  have hn_pos : 0 < f ^ 2 * m := Nat.mul_pos (pow_pos hf_pos 2) hm
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    exact sqPairs_eq_zero_of_prime_mod4_eq3 hm hm_sqf hf_odd
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_three, dvd_rfl, by decide⟩) (by decide)
  · rintro rfl
    let b := ∏ p ∈ f.primeFactors, if p % 4 = 1 then 2 * f.factorization p + 1 else 1
    refine ⟨b, ?_, fun hf5 => conductor_bound_m1 hf_odd hf5⟩
    rw [sqPairs_ncard_eq_four_mul hn_pos, qFactor_f2m hm hm_sqf hf_odd (by simp)]
    simp [b]
  · intro hm1 hm3
    by_cases hex3 : ∃ p ∈ m.primeFactors, p % 4 = 3
    · obtain ⟨p, hp, hp3⟩ := hex3
      exact Or.inl (sqPairs_eq_zero_of_prime_mod4_eq3 hm hm_sqf hf_odd hp hp3)
    · push Not at hex3
      right
      let S_odd := m.primeFactors.filter (· ≠ 2)
      let j := S_odd.card
      let b := ∏ p ∈ f.primeFactors,
        (if p ∈ S_odd then f.factorization p + 1
         else if p % 4 = 1 then 2 * f.factorization p + 1 else 1)
      have hm_mod := mod4_of_no_prime_mod4_eq3 hm hm_sqf hex3
      have hS1 : ∀ p ∈ S_odd, p % 4 = 1 := by
        intro p hp
        obtain ⟨hpm, hp2⟩ := Finset.mem_filter.mp hp
        have hodd := (Nat.prime_of_mem_primeFactors hpm).eq_two_or_odd.resolve_left hp2
        have hne3 := hex3 p hpm
        omega
      refine ⟨j, b, hm_mod, two_pow_dvd_redSet_ncard (by omega) hm_sqf hm_mod, ?_, ?_, ?_⟩
      · rw [sqPairs_ncard_eq_four_mul hn_pos, qFactor_f2m hm hm_sqf hf_odd hex3, mul_assoc]
      · rintro rfl; simp [b]
      · intro hf1; exact conductor_bound_general hS1 hf_odd hf1

end OMA_A094740_H2

theorem OMA.solution : OMA.R_oeis_a094740_R1.H2 := OMA_A094740_H2.main_H2
