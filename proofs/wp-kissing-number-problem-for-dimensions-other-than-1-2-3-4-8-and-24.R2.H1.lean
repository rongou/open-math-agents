import OMAReductions.R_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24_R2
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Kissing Configurations in Dimensions 5, 6, and 7 via D₅, E₆, and E₇

-- Credit: @bigdegenenergy

We prove `H1` by constructing explicit kissing configurations of sizes `40`, `72`, and `126`
on the radius-`2` spheres in `ℝ^5`, `ℝ^6`, and `ℝ^7` as orthogonal slices of the `E₈` root
system in `ℝ^8`:
* `D₅` (`40` vectors): `E₈` roots with `v 5 = v 6 = v 7 = 0`.
* `E₆` (`72` vectors): `E₈` roots with `v 5 = v 6 = v 7`.
* `E₇` (`126` vectors): `E₈` roots with `v 6 + v 7 = 0`.
-/

namespace OMA.P_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24_R2_H1

open OMA.S_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24

private def InE8 (v : Fin 8 → ℤ) : Prop :=
  (∑ k : Fin 8, v k ^ 2 = 8) ∧
  ((∀ k, Even (v k)) ∨ (∀ k, Odd (v k))) ∧
  (4 ∣ ∑ k : Fin 8, v k)

private lemma int_sq_sub_even (x : ℤ) : 2 ∣ x ^ 2 - x := by
  have hfac : x ^ 2 - x = x * (x - 1) := by ring
  rw [hfac]
  rcases Int.even_or_odd x with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (k + k - 1), by ring⟩
  · exact ⟨(2 * k + 1) * k, by ring⟩

private lemma e8_sq_dist_ge {u v : Fin 8 → ℤ} (hu : InE8 u) (hv : InE8 v) (hne : u ≠ v) :
    8 ≤ ∑ k : Fin 8, (u k - v k) ^ 2 := by
  have hpos : 0 < ∑ k : Fin 8, (u k - v k) ^ 2 := by
    rcases Function.ne_iff.mp hne with ⟨k₀, hk₀⟩
    have hsq : 0 < (u k₀ - v k₀) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hk₀)
    have hle : (u k₀ - v k₀) ^ 2 ≤ ∑ k : Fin 8, (u k - v k) ^ 2 :=
      Finset.single_le_sum (fun k _ => sq_nonneg (u k - v k)) (Finset.mem_univ k₀)
    linarith
  rcases hu.2.1 with huE | huO <;> rcases hv.2.1 with hvE | hvO
  · have hsum : ∑ k : Fin 8, (u k - v k) ^ 2 = 16 - 2 * ∑ k : Fin 8, u k * v k := by
      have hexp : ∑ k : Fin 8, (u k - v k) ^ 2 =
          ∑ k : Fin 8, u k ^ 2 + ∑ k : Fin 8, v k ^ 2 - 2 * ∑ k : Fin 8, u k * v k := by
        have h1 : ∑ k : Fin 8, (u k - v k) ^ 2 =
            ∑ k : Fin 8, (u k ^ 2 + v k ^ 2 - 2 * (u k * v k)) :=
          Finset.sum_congr rfl fun k _ => by ring
        rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hexp, hu.1, hv.1]
      ring
    have hdvd_term : ∀ k : Fin 8, (4 : ℤ) ∣ u k * v k := by
      intro k
      rcases huE k with ⟨a, ha⟩
      rcases hvE k with ⟨b, hb⟩
      refine ⟨a * b, ?_⟩
      rw [ha, hb]
      ring
    have hdvd_sum : (4 : ℤ) ∣ ∑ k : Fin 8, u k * v k :=
      Finset.dvd_sum fun k _ => hdvd_term k
    rcases hdvd_sum with ⟨t, ht⟩
    rw [hsum, ht] at hpos ⊢
    omega
  · have hterm : ∀ k : Fin 8, (1 : ℤ) ≤ (u k - v k) ^ 2 := by
      intro k
      rcases huE k with ⟨a, ha⟩
      rcases hvO k with ⟨b, hb⟩
      have hne0 : u k - v k ≠ 0 := by omega
      rcases (by omega : 1 ≤ u k - v k ∨ u k - v k ≤ -1) with h1 | h1 <;> nlinarith
    calc
      (8 : ℤ) = ∑ _k : Fin 8, (1 : ℤ) := by simp
      _ ≤ ∑ k : Fin 8, (u k - v k) ^ 2 := Finset.sum_le_sum fun k _ => hterm k
  · have hterm : ∀ k : Fin 8, (1 : ℤ) ≤ (u k - v k) ^ 2 := by
      intro k
      rcases huO k with ⟨a, ha⟩
      rcases hvE k with ⟨b, hb⟩
      have hne0 : u k - v k ≠ 0 := by omega
      rcases (by omega : 1 ≤ u k - v k ∨ u k - v k ≤ -1) with h1 | h1 <;> nlinarith
    calc
      (8 : ℤ) = ∑ _k : Fin 8, (1 : ℤ) := by simp
      _ ≤ ∑ k : Fin 8, (u k - v k) ^ 2 := Finset.sum_le_sum fun k _ => hterm k
  · have heven_diff : ∀ k : Fin 8, ∃ d : ℤ, u k - v k = 2 * d := by
      intro k
      rcases huO k with ⟨a, ha⟩
      rcases hvO k with ⟨b, hb⟩
      exact ⟨a - b, by omega⟩
    choose d hd using heven_diff
    have hsum_sq : ∑ k : Fin 8, (u k - v k) ^ 2 = 4 * ∑ k : Fin 8, d k ^ 2 := by
      calc
        ∑ k : Fin 8, (u k - v k) ^ 2
            = ∑ k : Fin 8, (4 * d k ^ 2) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [hd k]
              ring
        _ = 4 * ∑ k : Fin 8, d k ^ 2 := by rw [← Finset.mul_sum]
    by_contra hlt
    have hlt' : ∑ k : Fin 8, (u k - v k) ^ 2 < 8 := by omega
    rw [hsum_sq] at hpos hlt'
    have hsum_d_sq : ∑ k : Fin 8, d k ^ 2 = 1 := by omega
    have hdvd4 : (4 : ℤ) ∣ ∑ k : Fin 8, (u k - v k) := by
      rw [Finset.sum_sub_distrib]
      exact dvd_sub hu.2.2 hv.2.2
    have hsum_diff : ∑ k : Fin 8, (u k - v k) = 2 * ∑ k : Fin 8, d k := by
      calc
        ∑ k : Fin 8, (u k - v k) = ∑ k : Fin 8, (2 * d k) :=
          Finset.sum_congr rfl fun k _ => hd k
        _ = 2 * ∑ k : Fin 8, d k := by rw [← Finset.mul_sum]
    rw [hsum_diff] at hdvd4
    have hdvd2_d : (2 : ℤ) ∣ ∑ k : Fin 8, d k := by
      rcases hdvd4 with ⟨t, ht⟩
      exact ⟨t, by omega⟩
    have hdvd2_sub : (2 : ℤ) ∣ ∑ k : Fin 8, (d k ^ 2 - d k) :=
      Finset.dvd_sum fun k _ => int_sq_sub_even (d k)
    rw [Finset.sum_sub_distrib, hsum_d_sq] at hdvd2_sub
    rcases hdvd2_d with ⟨t₁, ht₁⟩
    rcases hdvd2_sub with ⟨t₂, ht₂⟩
    omega

/-! ### Even roots in `E₈` supported in the first `n` coordinates -/

private abbrev EvenRoot (n : ℕ) := { p : Fin n × Fin n // p.1 < p.2 } × Bool × Bool

private def evenVec {n : ℕ} (_hn : n ≤ 8) (x : EvenRoot n) : Fin 8 → ℤ :=
  fun k =>
    if (k : ℕ) = x.1.1.1 then (if x.2.1 then 2 else -2)
    else if (k : ℕ) = x.1.1.2 then (if x.2.2 then 2 else -2)
    else 0

private lemma evenVec_inj {n : ℕ} (hn : n ≤ 8) : Function.Injective (evenVec hn) := by
  rintro ⟨⟨⟨i₁, j₁⟩, hij₁⟩, s₁, t₁⟩ ⟨⟨⟨i₂, j₂⟩, hij₂⟩, s₂, t₂⟩ h
  have hfn := congrFun h
  have hi₁ : evenVec hn ((⟨⟨i₁, j₁⟩, hij₁⟩, s₁, t₁)) ⟨i₁.1, by omega⟩ ≠ 0 := by
    simp only [evenVec, ↓reduceIte]
    cases s₁ <;> norm_num
  have hi₁' : evenVec hn ((⟨⟨i₂, j₂⟩, hij₂⟩, s₂, t₂)) ⟨i₁.1, by omega⟩ ≠ 0 := by
    rw [← hfn]
    exact hi₁
  have hi₂ : evenVec hn ((⟨⟨i₂, j₂⟩, hij₂⟩, s₂, t₂)) ⟨i₂.1, by omega⟩ ≠ 0 := by
    simp only [evenVec, ↓reduceIte]
    cases s₂ <;> norm_num
  have hi₂' : evenVec hn ((⟨⟨i₁, j₁⟩, hij₁⟩, s₁, t₁)) ⟨i₂.1, by omega⟩ ≠ 0 := by
    rw [hfn]
    exact hi₂
  have hj₁ : evenVec hn ((⟨⟨i₁, j₁⟩, hij₁⟩, s₁, t₁)) ⟨j₁.1, by omega⟩ ≠ 0 := by
    have hne : (j₁ : ℕ) ≠ i₁ := Nat.ne_of_gt hij₁
    simp only [evenVec, hne, ↓reduceIte]
    cases t₁ <;> norm_num
  have hj₁' : evenVec hn ((⟨⟨i₂, j₂⟩, hij₂⟩, s₂, t₂)) ⟨j₁.1, by omega⟩ ≠ 0 := by
    rw [← hfn]
    exact hj₁
  simp only [evenVec] at hi₁' hi₂' hj₁'
  have hi_eq : i₁ = i₂ := by
    ext
    by_cases h1 : (i₁ : ℕ) = i₂
    · exact h1
    · by_cases h2 : (i₁ : ℕ) = j₂
      · by_cases h3 : (i₂ : ℕ) = i₁
        · exact absurd h3.symm h1
        · by_cases h4 : (i₂ : ℕ) = j₁
          · have : (i₂ : ℕ) < j₂ := hij₂
            have : (i₁ : ℕ) < j₁ := hij₁
            omega
          · simp [h3, h4] at hi₂'
      · simp [h1, h2] at hi₁'
  have hj_eq : j₁ = j₂ := by
    ext
    have hne : (j₁ : ℕ) ≠ i₂ := by
      have : (i₁ : ℕ) = i₂ := congrArg Fin.val hi_eq
      have : (i₁ : ℕ) < j₁ := hij₁
      omega
    by_cases h2 : (j₁ : ℕ) = j₂
    · exact h2
    · simp [hne, h2] at hj₁'
  subst hi_eq hj_eq
  have hs := hfn ⟨i₁.1, by omega⟩
  have ht := hfn ⟨j₁.1, by omega⟩
  have hne_ji : (j₁ : ℕ) ≠ i₁ := Nat.ne_of_gt hij₁
  simp only [evenVec, ↓reduceIte, hne_ji] at hs ht
  have hs_eq : s₁ = s₂ := by cases s₁ <;> cases s₂ <;> simp_all
  have ht_eq : t₁ = t₂ := by cases t₁ <;> cases t₂ <;> simp_all
  subst hs_eq ht_eq
  rfl

private lemma evenVec_inE8 {n : ℕ} (hn : n ≤ 8) (x : EvenRoot n) : InE8 (evenVec hn x) := by
  rcases x with ⟨⟨⟨i, j⟩, hij⟩, s, t⟩
  let ki : Fin 8 := ⟨i.1, by omega⟩
  let kj : Fin 8 := ⟨j.1, by omega⟩
  have hne_kj : kj ≠ ki := by
    intro heq
    have hval : (kj : ℕ) = (ki : ℕ) := congrArg Fin.val heq
    exact Nat.ne_of_gt hij hval
  have hsum_sq : ∑ k : Fin 8, evenVec hn (⟨⟨i, j⟩, hij⟩, s, t) k ^ 2 = 8 := by
    have hsingle : ∀ k : Fin 8,
        evenVec hn (⟨⟨i, j⟩, hij⟩, s, t) k ^ 2 =
          (if k = ki then 4 else 0) + (if k = kj then 4 else 0) := by
      intro k
      by_cases hki : k = ki
      · subst hki
        simp only [evenVec, ki, ↓reduceIte, hne_kj.symm]
        cases s <;> norm_num
      · by_cases hkj : k = kj
        · subst hkj
          have hkij : (kj : ℕ) ≠ i := Nat.ne_of_gt hij
          simp only [evenVec, kj, hkij, ↓reduceIte, hne_kj]
          cases t <;> norm_num
        · have hk1 : (k : ℕ) ≠ i := fun h => hki (Fin.ext h)
          have hk2 : (k : ℕ) ≠ j := fun h => hkj (Fin.ext h)
          simp [evenVec, hk1, hk2, hki, hkj]
    calc
      ∑ k : Fin 8, evenVec hn (⟨⟨i, j⟩, hij⟩, s, t) k ^ 2
          = ∑ k : Fin 8, ((if k = ki then (4 : ℤ) else 0) + (if k = kj then 4 else 0)) :=
            Finset.sum_congr rfl fun k _ => hsingle k
      _ = ∑ k : Fin 8, (if k = ki then (4 : ℤ) else 0) +
            ∑ k : Fin 8, (if k = kj then (4 : ℤ) else 0) := Finset.sum_add_distrib
      _ = 8 := by simp
  have heven : ∀ k : Fin 8, Even (evenVec hn (⟨⟨i, j⟩, hij⟩, s, t) k) := by
    intro k
    simp only [evenVec]
    split_ifs <;> first | exact ⟨1, rfl⟩ | exact ⟨-1, rfl⟩ | exact ⟨0, rfl⟩
  have hdvd4 : (4 : ℤ) ∣ ∑ k : Fin 8, evenVec hn (⟨⟨i, j⟩, hij⟩, s, t) k := by
    have hsingle : ∀ k : Fin 8,
        evenVec hn (⟨⟨i, j⟩, hij⟩, s, t) k =
          (if k = ki then (if s then 2 else -2) else 0) +
          (if k = kj then (if t then 2 else -2) else 0) := by
      intro k
      by_cases hki : k = ki
      · subst hki
        simp [evenVec, ki, hne_kj.symm]
      · by_cases hkj : k = kj
        · subst hkj
          have hkij : (kj : ℕ) ≠ i := Nat.ne_of_gt hij
          simp [evenVec, kj, hne_kj, hkij]
        · have hk1 : (k : ℕ) ≠ i := fun h => hki (Fin.ext h)
          have hk2 : (k : ℕ) ≠ j := fun h => hkj (Fin.ext h)
          simp [evenVec, hk1, hk2, hki, hkj]
    rw [Finset.sum_congr rfl fun k _ => hsingle k, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    cases s <;> cases t <;> decide
  exact ⟨hsum_sq, Or.inl heven, hdvd4⟩

private lemma evenVec_zero_ge {n : ℕ} (hn : n ≤ 8) (x : EvenRoot n)
    {k : Fin 8} (hk : n ≤ (k : ℕ)) : evenVec hn x k = 0 := by
  have hk1 : (k : ℕ) ≠ x.1.1.1 := by have := x.1.1.1.isLt; omega
  have hk2 : (k : ℕ) ≠ x.1.1.2 := by have := x.1.1.2.isLt; omega
  simp [evenVec, hk1, hk2]

/-! ### Isometric linear embeddings from hyperplanes in `ℝ^8` to `ℝ^5`, `ℝ^6`, `ℝ^7` -/

private noncomputable def map5 (v : Fin 8 → ℝ) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 (fun k : Fin 5 => v ⟨k.1, by omega⟩ / Real.sqrt 2)

private noncomputable def map6 (v : Fin 8 → ℝ) : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 (fun k : Fin 6 =>
    if h : k.1 < 5 then v ⟨k.1, by omega⟩ / Real.sqrt 2
    else v 5 * Real.sqrt 3 / Real.sqrt 2)

private noncomputable def map7 (v : Fin 8 → ℝ) : EuclideanSpace ℝ (Fin 7) :=
  WithLp.toLp 2 (fun k : Fin 7 =>
    if h : k.1 < 6 then v ⟨k.1, by omega⟩ / Real.sqrt 2
    else v 6)

private lemma map5_sub (u v : Fin 8 → ℝ) : map5 (u - v) = map5 u - map5 v := by
  ext k
  simp [map5, sub_div]

private lemma map6_sub (u v : Fin 8 → ℝ) : map6 (u - v) = map6 u - map6 v := by
  ext k
  change (if h : k.1 < 5 then (u - v) ⟨k.1, by omega⟩ / Real.sqrt 2
    else (u - v) 5 * Real.sqrt 3 / Real.sqrt 2) =
    (if h : k.1 < 5 then u ⟨k.1, by omega⟩ / Real.sqrt 2 else u 5 * Real.sqrt 3 / Real.sqrt 2) -
    (if h : k.1 < 5 then v ⟨k.1, by omega⟩ / Real.sqrt 2 else v 5 * Real.sqrt 3 / Real.sqrt 2)
  split_ifs <;> simp [sub_div, sub_mul]

private lemma map7_sub (u v : Fin 8 → ℝ) : map7 (u - v) = map7 u - map7 v := by
  ext k
  change (if h : k.1 < 6 then (u - v) ⟨k.1, by omega⟩ / Real.sqrt 2 else (u - v) 6) =
    (if h : k.1 < 6 then u ⟨k.1, by omega⟩ / Real.sqrt 2 else u 6) -
    (if h : k.1 < 6 then v ⟨k.1, by omega⟩ / Real.sqrt 2 else v 6)
  split_ifs <;> simp [sub_div]

private lemma map5_norm_sq {v : Fin 8 → ℝ} (h5 : v 5 = 0) (h6 : v 6 = 0) (h7 : v 7 = 0) :
    ‖map5 v‖ ^ 2 = (∑ k : Fin 8, v k ^ 2) / 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_five, Fin.sum_univ_eight]
  simp [map5, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), h5, h6, h7]
  ring

private lemma map6_norm_sq {v : Fin 8 → ℝ} (h56 : v 5 = v 6) (h67 : v 6 = v 7) :
    ‖map6 v‖ ^ 2 = (∑ k : Fin 8, v k ^ 2) / 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_six, Fin.sum_univ_eight]
  simp [map6, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), h56, h67]
  ring

private lemma map7_norm_sq {v : Fin 8 → ℝ} (h67 : v 6 + v 7 = 0) :
    ‖map7 v‖ ^ 2 = (∑ k : Fin 8, v k ^ 2) / 2 := by
  have hv7 : v 7 = -v 6 := by linarith
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_seven, Fin.sum_univ_eight]
  simp [map7, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hv7]
  ring

private lemma kissing_of_e8_slice {d m : ℕ} {Idx : Type} [Fintype Idx]
    (hcard : Fintype.card Idx = m)
    (z : Idx → (Fin 8 → ℤ))
    (hzE8 : ∀ a, InE8 (z a))
    (hzinj : Function.Injective z)
    (mapD : (Fin 8 → ℝ) → EuclideanSpace ℝ (Fin d))
    (hmap_sub : ∀ u v, mapD (u - v) = mapD u - mapD v)
    (hnorm_z : ∀ a, ‖mapD (fun k => (z a k : ℝ))‖ ^ 2 =
      (∑ k : Fin 8, ((z a k : ℝ)) ^ 2) / 2)
    (hnorm_diff : ∀ a b, ‖mapD ((fun k => (z a k : ℝ)) - (fun k => (z b k : ℝ)))‖ ^ 2 =
      (∑ k : Fin 8, ((z a k - z b k : ℤ) : ℝ) ^ 2) / 2) :
    ∃ c : Fin m → EuclideanSpace ℝ (Fin d), IsKissingConfig d m c := by
  let e : Idx ≃ Fin m := Fintype.equivFinOfCardEq hcard
  refine ⟨fun i => mapD (fun k => (z (e.symm i) k : ℝ)), ?_, ?_⟩
  · intro i
    have hsq : ‖mapD (fun k => (z (e.symm i) k : ℝ))‖ ^ 2 = 4 := by
      rw [hnorm_z]
      have h8 : ∑ k : Fin 8, ((z (e.symm i) k : ℝ)) ^ 2 = 8 := by
        exact_mod_cast (hzE8 (e.symm i)).1
      rw [h8]
      norm_num
    nlinarith [norm_nonneg (mapD (fun k => (z (e.symm i) k : ℝ)))]
  · intro i j hij
    have hne_idx : e.symm i ≠ e.symm j := fun h => hij (e.symm.injective h)
    have hne_z : z (e.symm i) ≠ z (e.symm j) := fun h => hne_idx (hzinj h)
    have hge8 : (8 : ℝ) ≤ ∑ k : Fin 8, ((z (e.symm i) k - z (e.symm j) k : ℤ) : ℝ) ^ 2 := by
      exact_mod_cast e8_sq_dist_ge (hzE8 (e.symm i)) (hzE8 (e.symm j)) hne_z
    have hdist_sq : 4 ≤ dist (mapD (fun k => (z (e.symm i) k : ℝ)))
        (mapD (fun k => (z (e.symm j) k : ℝ))) ^ 2 := by
      rw [dist_eq_norm, ← hmap_sub, hnorm_diff]
      linarith
    nlinarith [dist_nonneg (x := mapD (fun k => (z (e.symm i) k : ℝ)))
      (y := mapD (fun k => (z (e.symm j) k : ℝ)))]

/-! ### Dimension 5 (`D₅`, size `40`) -/

private lemma card_evenRoot5 : Fintype.card (EvenRoot 5) = 40 := by
  have h : Fintype.card { p : Fin 5 × Fin 5 // p.1 < p.2 } = 10 := by decide
  simp [EvenRoot, h]

private lemma d5_exists :
    ∃ c : Fin 40 → EuclideanSpace ℝ (Fin 5), IsKissingConfig 5 40 c := by
  refine kissing_of_e8_slice card_evenRoot5 (evenVec (by omega : 5 ≤ 8))
    (fun a => evenVec_inE8 (by omega) a) (evenVec_inj (by omega))
    map5 map5_sub ?_ ?_
  · intro a
    exact map5_norm_sq
      (by exact_mod_cast evenVec_zero_ge (by omega) a (k := 5) (by decide))
      (by exact_mod_cast evenVec_zero_ge (by omega) a (k := 6) (by decide))
      (by exact_mod_cast evenVec_zero_ge (by omega) a (k := 7) (by decide))
  · intro a b
    have hz : ∀ k : Fin 8, ((evenVec (by omega : 5 ≤ 8) a k - evenVec (by omega : 5 ≤ 8) b k : ℤ) : ℝ) =
        ((evenVec (by omega : 5 ≤ 8) a k : ℝ) - (evenVec (by omega : 5 ≤ 8) b k : ℝ)) := by
      intro k; push_cast; rfl
    simp only [hz]
    exact map5_norm_sq
      (by simp [evenVec_zero_ge (by omega) a (k := 5) (by decide),
          evenVec_zero_ge (by omega) b (k := 5) (by decide)])
      (by simp [evenVec_zero_ge (by omega) a (k := 6) (by decide),
          evenVec_zero_ge (by omega) b (k := 6) (by decide)])
      (by simp [evenVec_zero_ge (by omega) a (k := 7) (by decide),
          evenVec_zero_ge (by omega) b (k := 7) (by decide)])

/-! ### Odd root helper on `Fin 5 → Bool` -/

private def countTrue5 (f : Fin 5 → Bool) : ℤ :=
  ∑ k : Fin 5, if f k then 1 else 0

private lemma sum_sign5 (f : Fin 5 → Bool) :
    (∑ k : Fin 5, (if f k then (-1 : ℤ) else 1)) = 5 - 2 * countTrue5 f := by
  have hsub : (∑ k : Fin 5, (if f k then (-1 : ℤ) else 1)) =
      ∑ k : Fin 5, ((1 : ℤ) - 2 * (if f k then (1 : ℤ) else 0)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    cases f k <;> norm_num
  rw [hsub, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp [countTrue5]

/-! ### Dimension 6 (`E₆`, size `72`) -/

private def vec6Odd (f : Fin 5 → Bool) : Fin 8 → ℤ :=
  let tail : ℤ := if countTrue5 f % 2 = 0 then 1 else -1
  fun k => if h : k.1 < 5 then (if f ⟨k.1, h⟩ then -1 else 1) else tail

private def vec6 : EvenRoot 5 ⊕ (Fin 5 → Bool) → (Fin 8 → ℤ)
  | Sum.inl x => evenVec (by omega : 5 ≤ 8) x
  | Sum.inr f => vec6Odd f

private lemma vec6Odd_inE8 (f : Fin 5 → Bool) : InE8 (vec6Odd f) := by
  have hsq : ∑ k : Fin 8, vec6Odd f k ^ 2 = 8 := by
    have h1 : ∀ k : Fin 8, vec6Odd f k ^ 2 = 1 := by
      intro k
      simp only [vec6Odd]
      split_ifs <;> norm_num
    calc
      ∑ k : Fin 8, vec6Odd f k ^ 2 = ∑ _k : Fin 8, (1 : ℤ) :=
        Finset.sum_congr rfl fun k _ => h1 k
      _ = 8 := by simp
  have hodd : ∀ k : Fin 8, Odd (vec6Odd f k) := by
    intro k
    have hpm : vec6Odd f k = 1 ∨ vec6Odd f k = -1 := by
      simp only [vec6Odd]
      split_ifs <;> simp
    rcases hpm with h | h <;> rw [h]
    · exact ⟨0, rfl⟩
    · exact ⟨-1, rfl⟩
  have hdvd4 : (4 : ℤ) ∣ ∑ k : Fin 8, vec6Odd f k := by
    have hsplit : ∑ k : Fin 8, vec6Odd f k =
        (∑ k : Fin 5, (if f k then (-1 : ℤ) else 1)) +
          3 * (if countTrue5 f % 2 = 0 then (1 : ℤ) else -1) := by
      rw [Fin.sum_univ_eight, Fin.sum_univ_five]
      have h0 : vec6Odd f 0 = if f 0 then -1 else 1 := by simp [vec6Odd]
      have h1 : vec6Odd f 1 = if f 1 then -1 else 1 := by simp [vec6Odd]
      have h2 : vec6Odd f 2 = if f 2 then -1 else 1 := by simp [vec6Odd]
      have h3 : vec6Odd f 3 = if f 3 then -1 else 1 := by simp [vec6Odd]
      have h4 : vec6Odd f 4 = if f 4 then -1 else 1 := by simp [vec6Odd]
      have h5 : vec6Odd f 5 = if countTrue5 f % 2 = 0 then 1 else -1 := by simp [vec6Odd]
      have h6 : vec6Odd f 6 = if countTrue5 f % 2 = 0 then 1 else -1 := by simp [vec6Odd]
      have h7 : vec6Odd f 7 = if countTrue5 f % 2 = 0 then 1 else -1 := by simp [vec6Odd]
      rw [h0, h1, h2, h3, h4, h5, h6, h7]
      ring
    rw [hsplit, sum_sign5]
    by_cases hp : countTrue5 f % 2 = 0
    · rw [if_pos hp]
      refine ⟨2 - countTrue5 f / 2, ?_⟩
      omega
    · rw [if_neg hp]
      refine ⟨-(countTrue5 f / 2), ?_⟩
      omega
  exact ⟨hsq, Or.inr hodd, hdvd4⟩

private lemma evenVec_even0 {n : ℕ} (hn : n ≤ 8) (x : EvenRoot n) :
    Even (evenVec hn x 0) := by
  simp only [evenVec]
  split_ifs <;> first | exact ⟨1, rfl⟩ | exact ⟨-1, rfl⟩ | exact ⟨0, rfl⟩

private lemma vec6_inj : Function.Injective vec6 := by
  rintro (x | f) (y | g) h
  · exact congrArg Sum.inl (evenVec_inj (by omega) h)
  · exfalso
    have h0 := congrFun h 0
    simp only [vec6] at h0
    rcases evenVec_even0 (by omega : 5 ≤ 8) x with ⟨a, ha⟩
    have hodd : vec6Odd g 0 = 1 ∨ vec6Odd g 0 = -1 := by
      cases h0g : g 0 <;> simp [vec6Odd, h0g]
    rcases hodd with hval | hval <;> rw [← h0, ha] at hval <;> omega
  · exfalso
    have h0 := congrFun h 0
    simp only [vec6] at h0
    rcases evenVec_even0 (by omega : 5 ≤ 8) y with ⟨a, ha⟩
    have hodd : vec6Odd f 0 = 1 ∨ vec6Odd f 0 = -1 := by
      cases h0f : f 0 <;> simp [vec6Odd, h0f]
    rcases hodd with hval | hval <;> rw [h0, ha] at hval <;> omega
  · congr 1
    funext k
    have hk := congrFun h ⟨k.1, by omega⟩
    simp only [vec6, vec6Odd, k.isLt, ↓reduceDIte] at hk
    cases hfk : f k <;> cases hgk : g k <;> simp_all

private lemma vec6_hyperplane (a : EvenRoot 5 ⊕ (Fin 5 → Bool)) :
    vec6 a 5 = vec6 a 6 ∧ vec6 a 6 = vec6 a 7 := by
  rcases a with x | f
  · simp [vec6, evenVec_zero_ge (by omega : 5 ≤ 8) x (k := 5) (by decide),
      evenVec_zero_ge (by omega : 5 ≤ 8) x (k := 6) (by decide),
      evenVec_zero_ge (by omega : 5 ≤ 8) x (k := 7) (by decide)]
  · simp [vec6, vec6Odd]

private lemma card_idx6 : Fintype.card (EvenRoot 5 ⊕ (Fin 5 → Bool)) = 72 := by
  rw [Fintype.card_sum, card_evenRoot5, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  norm_num

private lemma e6_exists :
    ∃ c : Fin 72 → EuclideanSpace ℝ (Fin 6), IsKissingConfig 6 72 c := by
  refine kissing_of_e8_slice card_idx6 vec6 ?_ vec6_inj map6 map6_sub ?_ ?_
  · rintro (x | f)
    · exact evenVec_inE8 (by omega) x
    · exact vec6Odd_inE8 f
  · intro a
    rcases vec6_hyperplane a with ⟨h56, h67⟩
    exact map6_norm_sq (by exact_mod_cast h56) (by exact_mod_cast h67)
  · intro a b
    rcases vec6_hyperplane a with ⟨ha56, ha67⟩
    rcases vec6_hyperplane b with ⟨hb56, hb67⟩
    have hz : ∀ k : Fin 8, ((vec6 a k - vec6 b k : ℤ) : ℝ) = (vec6 a k : ℝ) - (vec6 b k : ℝ) := by
      intro k; push_cast; rfl
    simp only [hz]
    refine map6_norm_sq ?_ ?_
    · simp only [Pi.sub_apply]
      exact_mod_cast (by omega : vec6 a 5 - vec6 b 5 = vec6 a 6 - vec6 b 6)
    · simp only [Pi.sub_apply]
      exact_mod_cast (by omega : vec6 a 6 - vec6 b 6 = vec6 a 7 - vec6 b 7)

/-! ### Dimension 7 (`E₇`, size `126`) -/

private def vec7Odd (p : (Fin 5 → Bool) × Bool) : Fin 8 → ℤ :=
  let (f, b) := p
  let c5 : ℤ := if countTrue5 f % 2 = 0 then -1 else 1
  let c6 : ℤ := if b then 1 else -1
  fun k =>
    if h : k.1 < 5 then (if f ⟨k.1, h⟩ then -1 else 1)
    else if k.1 = 5 then c5
    else if k.1 = 6 then c6
    else -c6

private def vec7 : EvenRoot 6 ⊕ Bool ⊕ ((Fin 5 → Bool) × Bool) → (Fin 8 → ℤ)
  | Sum.inl x => evenVec (by omega : 6 ≤ 8) x
  | Sum.inr (Sum.inl b) => fun k =>
      if k.1 = 6 then (if b then 2 else -2)
      else if k.1 = 7 then (if b then -2 else 2)
      else 0
  | Sum.inr (Sum.inr p) => vec7Odd p

private lemma vec7Tail_inE8 (b : Bool) :
    InE8 (fun k : Fin 8 =>
      if k.1 = 6 then (if b then 2 else -2)
      else if k.1 = 7 then (if b then -2 else 2)
      else 0) := by
  refine ⟨?_, Or.inl ?_, ?_⟩
  · rw [Fin.sum_univ_eight]
    cases b <;> decide
  · intro k
    cases b <;> fin_cases k <;> decide
  · rw [Fin.sum_univ_eight]
    cases b <;> decide

private lemma vec7Odd_inE8 (p : (Fin 5 → Bool) × Bool) : InE8 (vec7Odd p) := by
  rcases p with ⟨f, b⟩
  have hsq : ∑ k : Fin 8, vec7Odd (f, b) k ^ 2 = 8 := by
    have h1 : ∀ k : Fin 8, vec7Odd (f, b) k ^ 2 = 1 := by
      intro k
      simp only [vec7Odd]
      split_ifs <;> norm_num
    calc
      ∑ k : Fin 8, vec7Odd (f, b) k ^ 2 = ∑ _k : Fin 8, (1 : ℤ) :=
        Finset.sum_congr rfl fun k _ => h1 k
      _ = 8 := by simp
  have hodd : ∀ k : Fin 8, Odd (vec7Odd (f, b) k) := by
    intro k
    have hpm : vec7Odd (f, b) k = 1 ∨ vec7Odd (f, b) k = -1 := by
      simp only [vec7Odd]
      split_ifs <;> simp
    rcases hpm with h | h <;> rw [h]
    · exact ⟨0, rfl⟩
    · exact ⟨-1, rfl⟩
  have hdvd4 : (4 : ℤ) ∣ ∑ k : Fin 8, vec7Odd (f, b) k := by
    have hsplit : ∑ k : Fin 8, vec7Odd (f, b) k =
        (∑ k : Fin 5, (if f k then (-1 : ℤ) else 1)) +
          (if countTrue5 f % 2 = 0 then (-1 : ℤ) else 1) := by
      rw [Fin.sum_univ_eight, Fin.sum_univ_five]
      have h0 : vec7Odd (f, b) 0 = if f 0 then -1 else 1 := by simp [vec7Odd]
      have h1 : vec7Odd (f, b) 1 = if f 1 then -1 else 1 := by simp [vec7Odd]
      have h2 : vec7Odd (f, b) 2 = if f 2 then -1 else 1 := by simp [vec7Odd]
      have h3 : vec7Odd (f, b) 3 = if f 3 then -1 else 1 := by simp [vec7Odd]
      have h4 : vec7Odd (f, b) 4 = if f 4 then -1 else 1 := by simp [vec7Odd]
      have h5 : vec7Odd (f, b) 5 = if countTrue5 f % 2 = 0 then -1 else 1 := by
        simp [vec7Odd]
      have h6 : vec7Odd (f, b) 6 = if b then 1 else -1 := by
        simp [vec7Odd]
      have h7 : vec7Odd (f, b) 7 = -(if b then 1 else -1) := by
        simp [vec7Odd]
      rw [h0, h1, h2, h3, h4, h5, h6, h7]
      ring
    rw [hsplit, sum_sign5]
    by_cases hp : countTrue5 f % 2 = 0
    · rw [if_pos hp]
      refine ⟨1 - countTrue5 f / 2, ?_⟩
      omega
    · rw [if_neg hp]
      refine ⟨1 - countTrue5 f / 2, ?_⟩
      omega
  exact ⟨hsq, Or.inr hodd, hdvd4⟩

private lemma evenVec6_zero6 (x : EvenRoot 6) : evenVec (by omega : 6 ≤ 8) x 6 = 0 :=
  evenVec_zero_ge (by omega) x (k := 6) (by decide)

private lemma evenVec6_even0 (x : EvenRoot 6) : Even (evenVec (by omega : 6 ≤ 8) x 0) :=
  evenVec_even0 (by omega) x

private lemma vec7_inj : Function.Injective vec7 := by
  rintro (x | (b₁ | p₁)) (y | (b₂ | p₂)) h
  · exact congrArg Sum.inl (evenVec_inj (by omega) h)
  · exfalso
    have h6 := congrFun h 6
    simp only [vec7, evenVec6_zero6] at h6
    cases b₂ <;> simp at h6
  · exfalso
    have h0 := congrFun h 0
    simp only [vec7] at h0
    rcases evenVec6_even0 x with ⟨a, ha⟩
    have hodd : vec7Odd p₂ 0 = 1 ∨ vec7Odd p₂ 0 = -1 := by
      rcases p₂ with ⟨f, b⟩
      cases h0f : f 0 <;> simp [vec7Odd, h0f]
    rcases hodd with hval | hval <;> rw [← h0, ha] at hval <;> omega
  · exfalso
    have h6 := congrFun h 6
    simp only [vec7, evenVec6_zero6] at h6
    cases b₁ <;> simp at h6
  · have h6 := congrFun h 6
    simp only [vec7] at h6
    cases b₁ <;> cases b₂ <;> simp_all
  · exfalso
    have h0 := congrFun h 0
    simp only [vec7] at h0
    have hodd : vec7Odd p₂ 0 = 1 ∨ vec7Odd p₂ 0 = -1 := by
      rcases p₂ with ⟨f, b⟩
      cases h0f : f 0 <;> simp [vec7Odd, h0f]
    rcases hodd with hval | hval <;> simp [← h0] at hval
  · exfalso
    have h0 := congrFun h 0
    simp only [vec7] at h0
    rcases evenVec6_even0 y with ⟨a, ha⟩
    have hodd : vec7Odd p₁ 0 = 1 ∨ vec7Odd p₁ 0 = -1 := by
      rcases p₁ with ⟨f, b⟩
      cases h0f : f 0 <;> simp [vec7Odd, h0f]
    rcases hodd with hval | hval <;> rw [h0, ha] at hval <;> omega
  · exfalso
    have h0 := congrFun h 0
    simp only [vec7] at h0
    have hodd : vec7Odd p₁ 0 = 1 ∨ vec7Odd p₁ 0 = -1 := by
      rcases p₁ with ⟨f, b⟩
      cases h0f : f 0 <;> simp [vec7Odd, h0f]
    rcases hodd with hval | hval <;> simp [h0] at hval
  · rcases p₁ with ⟨f₁, b₁⟩
    rcases p₂ with ⟨f₂, b₂⟩
    have hf : f₁ = f₂ := by
      funext k
      have hk := congrFun h ⟨k.1, by omega⟩
      simp only [vec7, vec7Odd, k.isLt, ↓reduceDIte] at hk
      cases h1 : f₁ k <;> cases h2 : f₂ k <;> simp_all
    have hb : b₁ = b₂ := by
      have h6 := congrFun h 6
      simp only [vec7, vec7Odd] at h6
      cases b₁ <;> cases b₂ <;> simp_all
    subst hf hb
    rfl

private lemma vec7_hyperplane (a : EvenRoot 6 ⊕ Bool ⊕ ((Fin 5 → Bool) × Bool)) :
    vec7 a 6 + vec7 a 7 = 0 := by
  rcases a with x | (b | ⟨f, b⟩)
  · simp [vec7, evenVec_zero_ge (by omega : 6 ≤ 8) x (k := 6) (by decide),
      evenVec_zero_ge (by omega : 6 ≤ 8) x (k := 7) (by decide)]
  · cases b <;> decide
  · simp [vec7, vec7Odd]

private lemma card_evenRoot6 : Fintype.card (EvenRoot 6) = 60 := by
  have h : Fintype.card { p : Fin 6 × Fin 6 // p.1 < p.2 } = 15 := by decide
  simp [EvenRoot, h]

private lemma card_idx7 : Fintype.card (EvenRoot 6 ⊕ Bool ⊕ ((Fin 5 → Bool) × Bool)) = 126 := by
  rw [Fintype.card_sum, Fintype.card_sum, card_evenRoot6, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  norm_num

private lemma e7_exists :
    ∃ c : Fin 126 → EuclideanSpace ℝ (Fin 7), IsKissingConfig 7 126 c := by
  refine kissing_of_e8_slice card_idx7 vec7 ?_ vec7_inj map7 map7_sub ?_ ?_
  · rintro (x | (b | p))
    · exact evenVec_inE8 (by omega) x
    · exact vec7Tail_inE8 b
    · exact vec7Odd_inE8 p
  · intro a
    exact map7_norm_sq (by exact_mod_cast vec7_hyperplane a)
  · intro a b
    have ha := vec7_hyperplane a
    have hb := vec7_hyperplane b
    have hz : ∀ k : Fin 8, ((vec7 a k - vec7 b k : ℤ) : ℝ) = (vec7 a k : ℝ) - (vec7 b k : ℝ) := by
      intro k; push_cast; rfl
    simp only [hz]
    exact map7_norm_sq (by
      simp only [Pi.sub_apply]
      have hab : (vec7 a 6 - vec7 b 6) + (vec7 a 7 - vec7 b 7) = 0 := by omega
      exact_mod_cast hab)

end OMA.P_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24_R2_H1

theorem OMA.solution :
    OMA.R_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24_R2.H1 :=
  ⟨OMA.P_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24_R2_H1.d5_exists,
   OMA.P_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24_R2_H1.e6_exists,
   OMA.P_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24_R2_H1.e7_exists⟩
