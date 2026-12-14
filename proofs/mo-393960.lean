import OMAStatements.S_mo_393960
import Mathlib

/-!
The paired polynomials in the Rudin–Shapiro recursion have constant total
squared modulus on the circle. Their translates of a single narrow bump
have bounded supremum norms, since at most one translate can peak at any
given point. The Sidon coefficient inequality cannot hold for both members
of the pair as the number of translates increases.
-/

namespace SidonBumps
open OMA.S_mo_393960

noncomputable def poly (s : Finset ℤ) (a : ℤ → ℂ) : C(Circle, ℂ) :=
  ∑ k ∈ s, a k • character k

lemma poly_apply (s : Finset ℤ) (a : ℤ → ℂ) (z : Circle) :
    poly s a z = ∑ k ∈ s, a k * character k z := by
  simp [poly, ContinuousMap.sum_apply, smul_eq_mul]

lemma char_mul (k : ℤ) (z w : Circle) :
    character k (z * w) = character k z * character k w := by
  simp [character, mul_zpow]

lemma char_norm (k : ℤ) (z : Circle) : ‖character k z‖ = 1 :=
  Circle.norm_coe (z ^ k)

noncomputable def weights (q : Circle) (k : ℤ) : ℕ → ℂ × ℂ
  | 0 => (1, 1)
  | m + 1 =>
    let (u, v) := weights q k m
    let w := character k (q ^ (2 ^ m))
    (u + w * v, u - w * v)

lemma weights_energy (q : Circle) (k : ℤ) (m : ℕ) :
    ‖(weights q k m).1‖ ^ 2 + ‖(weights q k m).2‖ ^ 2 = 2 * (2 : ℝ) ^ m := by
  induction m with
  | zero => norm_num [weights]
  | succ m ih =>
    change ‖(weights q k m).1 + character k (q ^ (2 ^ m)) * (weights q k m).2‖ ^ 2 +
      ‖(weights q k m).1 - character k (q ^ (2 ^ m)) * (weights q k m).2‖ ^ 2 = _
    rw [parallelogram_law_with_norm ℂ, norm_mul, char_norm, one_mul, ih, pow_succ]
    ring

lemma poly_add (s : Finset ℤ) (a b : ℤ → ℂ) (z : Circle) :
    poly s (fun k => a k + b k) z = poly s a z + poly s b z := by
  simp [poly_apply, add_mul, Finset.sum_add_distrib]

lemma poly_sub (s : Finset ℤ) (a b : ℤ → ℂ) (z : Circle) :
    poly s (fun k => a k - b k) z = poly s a z - poly s b z := by
  simp [poly_apply, sub_mul, Finset.sum_sub_distrib]

lemma poly_shift (s : Finset ℤ) (a : ℤ → ℂ) (v z : Circle) :
    poly s (fun k => a k * character k v) z = poly s a (v * z) := by
  simp [poly_apply, char_mul, mul_assoc]

noncomputable def mass (P : C(Circle, ℂ)) (q : Circle) (n : ℕ) (z : Circle) : ℝ :=
  ∑ j ∈ Finset.range n, ‖P (q ^ j * z)‖

lemma mass_double (P : C(Circle, ℂ)) (q : Circle) (n : ℕ) (z : Circle) :
    mass P q (n + n) z = mass P q n z + mass P q n (q ^ n * z) := by
  simp only [mass, Finset.sum_range_add, pow_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm (q ^ n) (q ^ j), mul_assoc]

lemma weighted_norms (s : Finset ℤ) (a : ℤ → ℂ) (q : Circle) (m : ℕ) (z : Circle) :
    ‖poly s (fun k => a k * (weights q k m).1) z‖ ≤ mass (poly s a) q (2 ^ m) z ∧
    ‖poly s (fun k => a k * (weights q k m).2) z‖ ≤ mass (poly s a) q (2 ^ m) z := by
  induction m generalizing z with
  | zero => simp [weights, mass]
  | succ m ih =>
    let A (k : ℤ) := a k * (weights q k m).1
    let B (k : ℤ) := a k * (weights q k m).2
    let v := q ^ (2 ^ m)
    have up : poly s (fun k => a k * (weights q k (m+1)).1) z =
        poly s A z + poly s B (v*z) := by
      rw [← poly_shift s B v z, ← poly_add]
      congr 2
      funext k
      change a k * (_ + _ * _) = a k * _ + (a k * _) * _
      ring
    have down : poly s (fun k => a k * (weights q k (m+1)).2) z =
        poly s A z - poly s B (v*z) := by
      rw [← poly_shift s B v z, ← poly_sub]
      congr 2
      funext k
      change a k * (_ - _ * _) = a k * _ - (a k * _) * _
      ring
    rw [up, down, pow_succ, Nat.mul_two, mass_double]
    have hb := add_le_add (ih z).1 (ih (v*z)).2
    exact ⟨(norm_add_le _ _).trans hb, (norm_sub_le _ _).trans hb⟩

lemma separated_powers (n : ℕ) (hn : 0 < n) :
    ∃ q : Circle, ∃ η : ℝ, 0 < η ∧ ∀ i j : ℕ, i < n → j < n → i ≠ j →
      2*η < ‖((q^i : Circle) : ℂ) - ((q^j : Circle) : ℂ)‖ := by
  classical
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn.ne'
  let q : Circle := ⟨ζ, mem_sphere_zero_iff_norm.mpr (hζ.norm'_eq_one hn.ne')⟩
  let gap (p : Fin n × Fin n) : ℝ :=
    if p.1 = p.2 then 1 else ‖ζ ^ p.1.val - ζ ^ p.2.val‖
  have positive (p : Fin n × Fin n) : 0 < gap p := by
    dsimp only [gap]
    split_ifs with h
    · norm_num
    · apply norm_pos_iff.mpr
      exact sub_ne_zero.mpr fun e => h (Fin.ext (hζ.pow_inj p.1.isLt p.2.isLt e))
  let o : Fin n := ⟨0, hn⟩
  obtain ⟨p, _, hp⟩ := (Finset.univ : Finset (Fin n × Fin n)).exists_min_image gap
    ⟨(o,o), Finset.mem_univ _⟩
  refine ⟨q, gap p / 3, by linarith [positive p], ?_⟩
  intro i j hi hj hne
  have hd : (⟨i,hi⟩ : Fin n) ≠ ⟨j,hj⟩ := fun e => hne (congrArg Fin.val e)
  have bound := hp (⟨i,hi⟩, ⟨j,hj⟩) (Finset.mem_univ _)
  change gap p ≤ (if (⟨i,hi⟩ : Fin n) = ⟨j,hj⟩ then 1 else ‖ζ^i - ζ^j‖) at bound
  rw [if_neg hd] at bound
  simp only [Circle.coe_pow]
  change 2 * (gap p / 3) < ‖ζ^i - ζ^j‖
  linarith [positive p]

lemma mass_le (P : C(Circle, ℂ)) (q : Circle) (n : ℕ) (hn : 0 < n) (z : Circle)
    (δ b : ℝ) (hb : 0 ≤ b) (hbig : ∀ w : Circle, ‖P w‖ ≤ 2)
    (hsmall : ∀ w : Circle, δ < ‖(w : ℂ) - 1‖ → ‖P w‖ ≤ b)
    (hsep : ∀ i j : ℕ, i < n → j < n → i ≠ j →
      2*δ < ‖((q^i : Circle) : ℂ) - ((q^j : Circle) : ℂ)‖) :
    mass P q n z ≤ 2 + n * b := by
  classical
  let d (i : ℕ) := ‖((q^i * z : Circle) : ℂ) - 1‖
  have apart (i j : ℕ) (hi : i < n) (hj : j < n) (hne : i ≠ j) :
      2*δ < d i + d j := by
    calc
      2*δ < ‖((q^i : Circle) : ℂ) - ((q^j : Circle) : ℂ)‖ := hsep i j hi hj hne
      _ = ‖((q^i * z : Circle) : ℂ) - ((q^j * z : Circle) : ℂ)‖ := by
        rw [Circle.coe_mul, Circle.coe_mul, ← sub_mul, norm_mul, Circle.norm_coe, mul_one]
      _ = ‖(((q^i * z : Circle) : ℂ) - 1) - (((q^j * z : Circle) : ℂ) - 1)‖ := by
        congr 1
        abel
      _ ≤ d i + d j := norm_sub_le _ _
  have pick : ∃ i : ℕ, i < n ∧ ∀ j : ℕ, j < n → j ≠ i → δ < d j := by
    by_cases some : ∃ i : ℕ, i < n ∧ d i ≤ δ
    · obtain ⟨i, hi, hdi⟩ := some
      exact ⟨i, hi, fun j hj hne => by linarith [apart j i hj hi hne]⟩
    · exact ⟨0, hn, fun j hj _ => lt_of_not_ge fun h => some ⟨j,hj,h⟩⟩
  obtain ⟨i, hi, far⟩ := pick
  calc
    mass P q n z ≤ ∑ j ∈ Finset.range n, ((if j=i then (2:ℝ) else 0) + b) := by
      apply Finset.sum_le_sum
      intro j hj
      by_cases he : j = i
      · rw [if_pos he]
        linarith [hbig (q^j*z)]
      · rw [if_neg he, zero_add]
        exact hsmall _ (far j (Finset.mem_range.mp hj) he)
    _ = 2 + n * b := by simp [Finset.sum_add_distrib, hi, nsmul_eq_mul]

lemma span_poly {E : Set ℤ} {P : C(Circle, ℂ)} (h : P ∈ Submodule.span ℂ (character '' E)) :
    ∃ s : Finset ℤ, (s : Set ℤ) ⊆ E ∧ ∃ a : ℤ → ℂ, poly s a = P := by
  classical
  obtain ⟨s, hs, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun ℂ).mp h
  let a (k : ℤ) : ℂ := if hk : k ∈ s then c ⟨k,hk⟩ else 0
  refine ⟨s, hs, a, ?_⟩
  calc
    poly s a = ∑ k : s, a k • character k := (s.sum_coe_sort _).symm
    _ = ∑ k : s, c k • character k := by simp [a]
    _ = P := hc

lemma local_poly (E : Set ℤ) (h : IsBumpBasis (spectralSpan E : Set C(Circle, ℂ)))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ s : Finset ℤ, (s : Set ℤ) ⊆ E ∧ ∃ a : ℤ → ℂ, ∃ δ : ℝ, δ < ε ∧
      1 - ε ≤ ‖poly s a 1‖ ∧ (∀ z : Circle, ‖poly s a z‖ ≤ 1 + 2*ε) ∧
      ∀ z : Circle, δ < ‖(z : ℂ) - 1‖ → ‖poly s a z‖ ≤ 2*ε := by
  obtain ⟨δ, hδε, f, hf, _, h1, hnorm, hsmall⟩ := h 1 (by simp) ε hε
  change f ∈ closure ((Submodule.span ℂ (character '' E)) : Set C(Circle, ℂ)) at hf
  obtain ⟨P, hP, hnear⟩ := Metric.mem_closure_iff.mp hf ε hε
  obtain ⟨s, hs, a, rfl⟩ := span_poly hP
  have approx (z : Circle) : |‖f z‖ - ‖poly s a z‖| < ε := by
    have hz := (ContinuousMap.dist_apply_le_dist (f := f) (g := poly s a) z).trans_lt hnear
    exact (abs_norm_sub_norm_le _ _).trans_lt (by simpa [dist_eq_norm] using hz)
  refine ⟨s, hs, a, δ, hδε, ?_, ?_, ?_⟩
  · have hz := (abs_lt.mp (approx 1)).2
    rw [h1, norm_one] at hz
    linarith
  · intro z
    have hz := (abs_lt.mp (approx z)).1
    have hfz := (f.norm_coe_le_norm z).trans hnorm
    linarith
  · intro z hz
    have hpz := (abs_lt.mp (approx z)).1
    have hfz := hsmall z (by simpa using hz)
    linarith

lemma coeff_mass (s : Finset ℤ) (a : ℤ → ℂ) :
    ‖poly s a 1‖ ≤ ∑ k ∈ s, ‖a k‖ := by
  rw [poly_apply]
  calc
    _ ≤ ∑ k ∈ s, ‖a k * character k 1‖ := norm_sum_le _ _
    _ = _ := by simp only [norm_mul, char_norm, mul_one]

theorem incompatible (E : Set ℤ) (hsidon : IsSidon E)
    (hbump : IsBumpBasis (spectralSpan E : Set C(Circle, ℂ))) : False := by
  obtain ⟨C, hC, sidon⟩ := hsidon
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ((16*C)^2) (by norm_num : (1:ℝ) < 2)
  let n : ℕ := 2^m
  have hn : 0 < n := by dsimp [n]; positivity
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨q, η, hη, hsep⟩ := separated_powers n hn
  let ε : ℝ := min η (1 / (8 * (n:ℝ)))
  have hε : 0 < ε := lt_min hη (by positivity)
  have hsize : ε * (8 * (n:ℝ)) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hεsmall : ε ≤ 1/8 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hn1) hε.le]
  have hnε : (n:ℝ) * (2*ε) ≤ 1 := by nlinarith only [hsize]
  obtain ⟨s, hs, a, δ, hδ, hpeak, hbig, hsmall⟩ := local_poly E hbump ε hε
  have hδη : δ < η := hδ.trans_le (min_le_left _ _)
  have hmass (z : Circle) : mass (poly s a) q n z ≤ 3 := by
    apply (mass_le (poly s a) q n hn z δ (2*ε) (by positivity)
      (fun w => (hbig w).trans (by linarith)) hsmall
      (fun i j hi hj hne => lt_trans (by linarith only [hδη]) (hsep i j hi hj hne))).trans
    linarith
  let U (k : ℤ) := (weights q k m).1
  let V (k : ℤ) := (weights q k m).2
  have sidon_sum (W : ℤ → ℂ) (hW : ∀ z : Circle, ‖poly s (fun k => a k * W k) z‖ ≤ 3) :
      (∑ k ∈ s, ‖a k‖ * ‖W k‖) ≤ C*3 := by
    have norm_bound : ‖poly s (fun k => a k * W k)‖ ≤ 3 :=
      (ContinuousMap.norm_le _ (by norm_num)).mpr hW
    have hc := sidon s hs (fun k => a k * W k)
    change (∑ k ∈ s, ‖a k * W k‖) ≤ C * ‖poly s (fun k => a k * W k)‖ at hc
    simpa only [norm_mul] using hc.trans (mul_le_mul_of_nonneg_left norm_bound hC.le)
  have hu := sidon_sum U (fun z => (weighted_norms s a q m z).1.trans (hmass z))
  have hv := sidon_sum V (fun z => (weighted_norms s a q m z).2.trans (hmass z))
  have lower (k : ℤ) : 16*C ≤ ‖U k‖ + ‖V k‖ := by
    have energy := weights_energy q k m
    change ‖U k‖^2 + ‖V k‖^2 = 2*(2:ℝ)^m at energy
    by_contra! h
    have hsq : (‖U k‖ + ‖V k‖)^2 < (16*C)^2 :=
      (sq_lt_sq₀ (by positivity) (by positivity)).mpr h
    nlinarith [mul_nonneg (norm_nonneg (U k)) (norm_nonneg (V k)), pow_pos (by norm_num : (0:ℝ)<2) m]
  have total : (∑ k ∈ s, ‖a k‖) * (16*C) ≤ C*3 + C*3 := by
    calc
      _ = ∑ k ∈ s, ‖a k‖ * (16*C) := Finset.sum_mul _ _ _
      _ ≤ ∑ k ∈ s, ‖a k‖ * (‖U k‖ + ‖V k‖) := Finset.sum_le_sum
        fun k _ => mul_le_mul_of_nonneg_left (lower k) (norm_nonneg _)
      _ = (∑ k ∈ s, ‖a k‖ * ‖U k‖) + ∑ k ∈ s, ‖a k‖ * ‖V k‖ := by
        simp only [mul_add, Finset.sum_add_distrib]
      _ ≤ _ := add_le_add hu hv
  have half : (1/2 : ℝ) ≤ ∑ k ∈ s, ‖a k‖ := by
    apply le_trans _ (coeff_mass s a)
    linarith
  nlinarith [mul_le_mul_of_nonneg_right half (by linarith : 0 ≤ 16*C)]

end SidonBumps

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_393960.main) := by
  rintro ⟨E, hs, _, hb⟩
  exact SidonBumps.incompatible E hs hb
