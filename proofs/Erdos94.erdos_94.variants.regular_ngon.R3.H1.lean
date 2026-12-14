import OMAReductions.R_Erdos94_erdos_94_variants_regular_ngon_R3

/-!
# Proof of Erdos94.erdos_94.variants.regular_ngon.R3.H1 (cyclic convex n-gon case)

Credit: @bigdegenenergy

Strategy:
1. Circle-circle intersection in ℝ² (`eq_of_dist_eq_of_dist_eq_of_finrank_eq_two`)
   shows that on a circle each point has at most 2 points at any fixed distance d,
   yielding `distanceMultiplicity P d ≤ P.card`.
2. Discrete convexity (`q3`) shows that whenever `f i ≤ n` for all `i ∈ s`,
   `∑ i ∈ s, f i ^ 2 ≤ ((∑ i ∈ s, f i) / n) * n ^ 2 + ((∑ i ∈ s, f i) % n) ^ 2`.
   Applied to `f = distanceMultiplicity P` with `∑ f = n.choose 2`, this upper-bounds
   the cyclic sum of squares.
3. Direct chord-length counting on `Erdos94.regularNGon n` using the distinct lengths
   `2 * sin (π * m / n)` for `1 ≤ m ≤ n / 2` shows that `regularNGon n` achieves at
   least that exact bound for every `n : ℕ`.
-/

open EuclideanGeometry

namespace OMA.Erdos94_R3_H1

/- ### Step 1: Circle-circle intersection bound on distance multiplicities -/

private lemma q0 {P : Finset ℝ²} {c p : ℝ²} {r d : ℝ}
    (hcr : ∀ q ∈ P, dist q c = r) (hpc : p ≠ c) :
    (P.filter fun q => dist p q = d).card ≤ 2 := by
  by_contra h
  push Not at h
  obtain ⟨q₁, hq₁, q₂, hq₂, q₃, hq₃, h12, h13, h23⟩ := Finset.two_lt_card.mp h
  rw [Finset.mem_filter] at hq₁ hq₂ hq₃
  have h1c : dist q₁ c = r := hcr q₁ hq₁.1
  have h2c : dist q₂ c = r := hcr q₂ hq₂.1
  have h3c : dist q₃ c = r := hcr q₃ hq₃.1
  have h1p : dist q₁ p = d := by rw [dist_comm]; exact hq₁.2
  have h2p : dist q₂ p = d := by rw [dist_comm]; exact hq₂.2
  have h3p : dist q₃ p = d := by rw [dist_comm]; exact hq₃.2
  have hor := EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
    (V := ℝ²) (P := ℝ²) finrank_euclideanSpace_fin hpc.symm h12 h1c h2c h3c h1p h2p h3p
  rcases hor with rfl | rfl
  · exact h13 rfl
  · exact h23 rfl

private lemma q1 {P : Finset ℝ²}
    (hcosp : Cospherical (P : Set ℝ²)) (d : ℝ) :
    distanceMultiplicity P d ≤ P.card := by
  by_cases hcard : P.card ≤ 1
  · have hoff : P.offDiag = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      rintro ⟨a, b⟩ hab
      rw [Finset.mem_offDiag] at hab
      have h1 : 1 < P.card := Finset.one_lt_card.mpr ⟨a, hab.1, b, hab.2.1, hab.2.2⟩
      omega
    unfold distanceMultiplicity
    simp [hoff]
  · push Not at hcard
    obtain ⟨c, r, hcr⟩ := (EuclideanGeometry.cospherical_def (P : Set ℝ²)).mp hcosp
    have hcr' : ∀ q ∈ P, dist q c = r := fun q hq => hcr q hq
    have hne : ∀ p ∈ P, p ≠ c := by
      intro p hp hpc
      have hr0 : r = 0 := by
        have := hcr' p hp
        rw [hpc, dist_self] at this
        exact this.symm
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
      have hac : a = c := dist_eq_zero.mp (by rw [hcr' a ha, hr0])
      have hbc : b = c := dist_eq_zero.mp (by rw [hcr' b hb, hr0])
      exact hab (hac.trans hbc.symm)
    unfold distanceMultiplicity
    refine Nat.div_le_of_le_mul ?_
    have hsub : (P.offDiag.filter fun pair : ℝ² × ℝ² => dist pair.1 pair.2 = d) ⊆
        (P ×ˢ P).filter fun pair : ℝ² × ℝ² => dist pair.1 pair.2 = d := by
      intro pair hpair
      rw [Finset.mem_filter] at hpair ⊢
      exact ⟨Finset.mem_product.mpr ⟨(Finset.mem_offDiag.mp hpair.1).1,
        (Finset.mem_offDiag.mp hpair.1).2.1⟩, hpair.2⟩
    calc
      (P.offDiag.filter fun pair : ℝ² × ℝ² => dist pair.1 pair.2 = d).card
          ≤ ((P ×ˢ P).filter fun pair : ℝ² × ℝ² => dist pair.1 pair.2 = d).card :=
        Finset.card_le_card hsub
      _ = ∑ p ∈ P, (P.filter fun q => dist p q = d).card := by
        simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      _ ≤ ∑ _p ∈ P, 2 := by
        refine Finset.sum_le_sum fun p hp => ?_
        exact q0 hcr' (hne p hp)
      _ = 2 * P.card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]

/- ### Step 2: Discrete convexity upper bound -/

private lemma q2 {n S x : ℕ} (hn : 0 < n) (hx : x ≤ n) :
    (S / n) * n ^ 2 + (S % n) ^ 2 + x ^ 2 ≤ ((S + x) / n) * n ^ 2 + ((S + x) % n) ^ 2 := by
  set q := S / n
  set r := S % n
  have hS : S = q * n + r := by
    rw [mul_comm]
    exact (Nat.div_add_mod S n).symm
  have hr : r < n := Nat.mod_lt S hn
  by_cases hrx : r + x < n
  · have hdiv : (S + x) / n = q := by
      rw [hS, add_assoc, mul_comm q n, Nat.mul_add_div hn, Nat.div_eq_of_lt hrx, add_zero]
    have hmod : (S + x) % n = r + x := by
      rw [hS, add_assoc, mul_comm q n, Nat.mul_add_mod, Nat.mod_eq_of_lt hrx]
    rw [hdiv, hmod]
    nlinarith
  · push Not at hrx
    set t := r + x - n
    have ht_add : t + n = r + x := Nat.sub_add_cancel hrx
    have ht_lt : t < n := by omega
    have hSx : S + x = (q + 1) * n + t := by linarith
    have hdiv : (S + x) / n = q + 1 := by
      rw [hSx, mul_comm (q + 1) n, Nat.mul_add_div hn, Nat.div_eq_of_lt ht_lt, add_zero]
    have hmod : (S + x) % n = t := by
      rw [hSx, mul_comm (q + 1) n, Nat.mul_add_mod, Nat.mod_eq_of_lt ht_lt]
    rw [hdiv, hmod]
    zify at ht_add hr hx ⊢
    nlinarith

private lemma q3 {α : Type*} [DecidableEq α] {n : ℕ} (hn : 0 < n)
    (s : Finset α) (f : α → ℕ) (hf : ∀ i ∈ s, f i ≤ n) :
    ∑ i ∈ s, f i ^ 2 ≤ ((∑ i ∈ s, f i) / n) * n ^ 2 + ((∑ i ∈ s, f i) % n) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hfa : f a ≤ n := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, f i ≤ n := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih := ih hfs
    have hstep := q2 (S := ∑ i ∈ s, f i) hn hfa
    rw [add_comm (f a) (∑ i ∈ s, f i)]
    linarith

/- ### Step 3: Exact chord-multiplicity lower bound for `Erdos94.regularNGon n` -/

private noncomputable def q4 (n k : ℕ) : ℝ² :=
  !₂[Real.cos (2 * Real.pi * k / n), Real.sin (2 * Real.pi * k / n)]

private noncomputable def q5 (n m : ℕ) : ℝ :=
  2 * Real.sin (Real.pi * m / n)

private lemma q6 {n : ℕ} (hn : 0 < n) (k : ℕ) :
    q4 n (k % n) = q4 n k := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  have hk : (k : ℝ) = (k % n : ℕ) + (n : ℝ) * (k / n : ℕ) := by
    have := (Nat.mod_add_div k n).symm
    exact_mod_cast this
  have hang : 2 * Real.pi * (k : ℝ) / (n : ℝ) =
      2 * Real.pi * (k % n : ℕ) / (n : ℝ) + ((k / n : ℕ) : ℤ) * (2 * Real.pi) := by
    rw [hk, Int.cast_natCast]
    field_simp [hnR]
  unfold q4
  rw [hang, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

private lemma q7 {n : ℕ} (hn : 0 < n) :
    Set.InjOn (q4 n) (Finset.range n : Set ℕ) := by
  intro a ha b hb hab
  simp only [Finset.mem_coe, Finset.mem_range] at ha hb
  have h0 : (q4 n a) 0 = (q4 n b) 0 := congrArg (fun x => x 0) hab
  have h1 : (q4 n a) 1 = (q4 n b) 1 := congrArg (fun x => x 1) hab
  simp only [q4, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hang : ((2 * Real.pi * a / n : ℝ) : Real.Angle) = (2 * Real.pi * b / n : ℝ) :=
    Real.Angle.cos_sin_inj h0 h1
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hang
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdiff : (a : ℝ) - (b : ℝ) = (k : ℝ) * (n : ℝ) := by
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hnR
    field_simp [hn0, h2pi] at hk
    linarith
  have hdiffZ : (a : ℤ) - (b : ℤ) = k * (n : ℤ) := by exact_mod_cast hdiff
  have haZ : (a : ℤ) < (n : ℤ) := by exact_mod_cast ha
  have hbZ : (b : ℤ) < (n : ℤ) := by exact_mod_cast hb
  have hk0 : k = 0 := by nlinarith
  rw [hk0, zero_mul] at hdiffZ
  omega

private lemma q8 {n m : ℕ} (hn : 2 ≤ n) (hm1 : 1 ≤ m) (hm2 : m ≤ n / 2) (j : ℕ) :
    dist (q4 n j) (q4 n ((j + m) % n)) = q5 n m := by
  have hn0 : 0 < n := by omega
  rw [q6 hn0 (j + m)]
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set α : ℝ := 2 * Real.pi * j / n
  set θ : ℝ := Real.pi * m / n
  have hβ : 2 * Real.pi * ((j + m : ℕ) : ℝ) / n = α + 2 * θ := by
    simp only [α, θ]
    push_cast
    field_simp [hnR]
  have hsq : dist (q4 n j) (q4 n (j + m)) ^ 2 = (q5 n m) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp only [q4, q5, Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, sq_abs]
    rw [hβ]
    have hcos_sub : Real.cos (α + 2 * θ) * Real.cos α + Real.sin (α + 2 * θ) * Real.sin α =
        Real.cos (2 * θ) := by
      have := Real.cos_sub (α + 2 * θ) α
      rw [add_sub_cancel_left] at this
      exact this.symm
    have h1 := Real.sin_sq_add_cos_sq α
    have h2 := Real.sin_sq_add_cos_sq (α + 2 * θ)
    have h3 : Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := Real.cos_two_mul_eq_one_sub θ
    nlinarith
  have hθ0 : 0 ≤ θ := by
    simp only [θ]
    positivity
  have hθpi : θ ≤ Real.pi := by
    simp only [θ]
    have hm_le : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show m ≤ n by omega)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
    rw [div_le_iff₀ hn_pos]
    nlinarith [Real.pi_pos]
  have hcl_nonneg : 0 ≤ q5 n m := by
    unfold q5
    exact mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθpi)
  exact (sq_eq_sq₀ dist_nonneg hcl_nonneg).mp hsq

private lemma q9 {n : ℕ} (hn : 2 ≤ n) :
    Set.InjOn (q5 n) (Finset.Icc 1 (n / 2) : Set ℕ) := by
  intro m₁ hm₁ m₂ hm₂ heq
  simp only [Finset.mem_coe, Finset.mem_Icc] at hm₁ hm₂
  unfold q5 at heq
  have hsin : Real.sin (Real.pi * m₁ / n) = Real.sin (Real.pi * m₂ / n) := by linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hmem : ∀ m : ℕ, 1 ≤ m → m ≤ n / 2 →
      Real.pi * m / n ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    intro m hm1 hm2
    constructor
    · have : 0 ≤ Real.pi * m / n := by positivity
      linarith [Real.pi_pos]
    · have h2m : (2 : ℝ) * m ≤ n := by exact_mod_cast (show 2 * m ≤ n by omega)
      rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [Real.pi_pos]
  have hθeq := Real.injOn_sin (hmem m₁ hm₁.1 hm₁.2) (hmem m₂ hm₂.1 hm₂.2) hsin
  have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hpi0 : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp [hn0, hpi0] at hθeq
  exact_mod_cast hθeq

private lemma q10 {n m : ℕ} (hn : 2 ≤ n) (hm1 : 1 ≤ m) (hm2 : m ≤ n / 2) :
    q5 n m ∈ distanceSet (Erdos94.regularNGon n) := by
  have hn0 : 0 < n := by omega
  have hmn : m < n := by omega
  unfold distanceSet
  rw [Finset.mem_image]
  refine ⟨(q4 n 0, q4 n m), ?_, ?_⟩
  · rw [Finset.mem_offDiag]
    refine ⟨?_, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hn0, rfl⟩
    · exact Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hmn, rfl⟩
    · intro h
      have h0m : (0 : ℕ) = m := q7 hn0
        (Finset.mem_range.mpr hn0) (Finset.mem_range.mpr hmn) h
      omega
  · have h := q8 hn hm1 hm2 0
    rwa [zero_add, Nat.mod_eq_of_lt hmn] at h

private lemma q11 {n j m : ℕ} (hj : j < n) (hm1 : 1 ≤ m) (hmn : m < n) :
    (j + m) % n ≠ j := by
  by_cases hlt : j + m < n
  · rw [Nat.mod_eq_of_lt hlt]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

private lemma q12 {n m : ℕ} (hn : 2 ≤ n) (hm1 : 1 ≤ m) (hm2 : m ≤ n / 2) :
    n / 2 ≤ distanceMultiplicity (Erdos94.regularNGon n) (q5 n m) := by
  have hn0 : 0 < n := by omega
  unfold distanceMultiplicity
  refine Nat.div_le_div_right ?_
  let A : Finset (ℝ² × ℝ²) :=
    (Finset.range n).image fun j => (q4 n j, q4 n ((j + m) % n))
  have hA_card : A.card = n := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    exact q7 hn0 ha hb (Prod.ext_iff.mp hab).1
  have hA_sub : A ⊆ (Erdos94.regularNGon n).offDiag.filter
      (fun pair => dist pair.1 pair.2 = q5 n m) := by
    intro pair hpair
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hpair
    rw [Finset.mem_range] at hj
    have hj' : (j + m) % n < n := Nat.mod_lt (j + m) hn0
    rw [Finset.mem_filter, Finset.mem_offDiag]
    refine ⟨⟨?_, ?_, ?_⟩, q8 hn hm1 hm2 j⟩
    · exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
    · exact Finset.mem_image.mpr ⟨(j + m) % n, Finset.mem_range.mpr hj', rfl⟩
    · intro heq
      have hjeq : j = (j + m) % n := q7 hn0
        (Finset.mem_range.mpr hj) (Finset.mem_range.mpr hj') heq
      exact q11 hj hm1 (by omega) hjeq.symm
  calc
    n = A.card := hA_card.symm
    _ ≤ ((Erdos94.regularNGon n).offDiag.filter
          (fun pair => dist pair.1 pair.2 = q5 n m)).card :=
      Finset.card_le_card hA_sub

private lemma q13 {n m : ℕ} (hn : 2 ≤ n) (hm1 : 1 ≤ m) (h2m : 2 * m < n) :
    n ≤ distanceMultiplicity (Erdos94.regularNGon n) (q5 n m) := by
  have hn0 : 0 < n := by omega
  have hm2 : m ≤ n / 2 := by omega
  unfold distanceMultiplicity
  refine Nat.le_div_iff_mul_le (by norm_num) |>.mpr ?_
  let A : Finset (ℝ² × ℝ²) :=
    (Finset.range n).image fun j => (q4 n j, q4 n ((j + m) % n))
  let B : Finset (ℝ² × ℝ²) :=
    (Finset.range n).image fun j => (q4 n ((j + m) % n), q4 n j)
  have hA_card : A.card = n := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    exact q7 hn0 ha hb (Prod.ext_iff.mp hab).1
  have hB_card : B.card = n := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    exact q7 hn0 ha hb (Prod.ext_iff.mp hab).2
  have hA_sub : A ⊆ (Erdos94.regularNGon n).offDiag.filter
      (fun pair => dist pair.1 pair.2 = q5 n m) := by
    intro pair hpair
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hpair
    rw [Finset.mem_range] at hj
    have hj' : (j + m) % n < n := Nat.mod_lt (j + m) hn0
    rw [Finset.mem_filter, Finset.mem_offDiag]
    refine ⟨⟨?_, ?_, ?_⟩, q8 hn hm1 hm2 j⟩
    · exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
    · exact Finset.mem_image.mpr ⟨(j + m) % n, Finset.mem_range.mpr hj', rfl⟩
    · intro heq
      have hjeq : j = (j + m) % n := q7 hn0
        (Finset.mem_range.mpr hj) (Finset.mem_range.mpr hj') heq
      exact q11 hj hm1 (by omega) hjeq.symm
  have hB_sub : B ⊆ (Erdos94.regularNGon n).offDiag.filter
      (fun pair => dist pair.1 pair.2 = q5 n m) := by
    intro pair hpair
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hpair
    have hmemA : (q4 n j, q4 n ((j + m) % n)) ∈
        (Erdos94.regularNGon n).offDiag.filter (fun pair => dist pair.1 pair.2 = q5 n m) :=
      hA_sub (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
    rw [Finset.mem_filter, Finset.mem_offDiag] at hmemA ⊢
    exact ⟨⟨hmemA.1.2.1, hmemA.1.1, Ne.symm hmemA.1.2.2⟩, by rw [dist_comm]; exact hmemA.2⟩
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro pair hA hB
    obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨j₂, hj₂, heq⟩ := Finset.mem_image.mp hB
    rw [Finset.mem_range] at hj₁ hj₂
    have hj₁' : (j₁ + m) % n < n := Nat.mod_lt (j₁ + m) hn0
    have hj₂' : (j₂ + m) % n < n := Nat.mod_lt (j₂ + m) hn0
    have hfirst : (j₂ + m) % n = j₁ := q7 hn0
      (Finset.mem_range.mpr hj₂') (Finset.mem_range.mpr hj₁) (Prod.ext_iff.mp heq).1
    have hsecond : j₂ = (j₁ + m) % n := q7 hn0
      (Finset.mem_range.mpr hj₂) (Finset.mem_range.mpr hj₁') (Prod.ext_iff.mp heq).2
    by_cases h1 : j₂ + m < n
    · rw [Nat.mod_eq_of_lt h1] at hfirst
      by_cases h2 : j₁ + m < n
      · rw [Nat.mod_eq_of_lt h2] at hsecond
        omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hsecond
        omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hfirst
      by_cases h2 : j₁ + m < n
      · rw [Nat.mod_eq_of_lt h2] at hsecond
        omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hsecond
        omega
  calc
    n * 2 = A.card + B.card := by rw [hA_card, hB_card]; ring
    _ = (A ∪ B).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ ((Erdos94.regularNGon n).offDiag.filter
          (fun pair => dist pair.1 pair.2 = q5 n m)).card :=
      Finset.card_le_card (Finset.union_subset hA_sub hB_sub)

private lemma q14 {n : ℕ} (hn : 2 ≤ n) :
    ((n.choose 2) / n) * n ^ 2 + ((n.choose 2) % n) ^ 2 ≤
      ∑ u ∈ distanceSet (Erdos94.regularNGon n),
        distanceMultiplicity (Erdos94.regularNGon n) u ^ 2 := by
  have hsub : (Finset.Icc 1 (n / 2)).image (q5 n) ⊆
      distanceSet (Erdos94.regularNGon n) := by
    intro u hu
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hu
    rw [Finset.mem_Icc] at hm
    exact q10 hn hm.1 hm.2
  have hsum_ge : ∑ m ∈ Finset.Icc 1 (n / 2),
      distanceMultiplicity (Erdos94.regularNGon n) (q5 n m) ^ 2 ≤
      ∑ u ∈ distanceSet (Erdos94.regularNGon n),
        distanceMultiplicity (Erdos94.regularNGon n) u ^ 2 := by
    calc
      ∑ m ∈ Finset.Icc 1 (n / 2),
          distanceMultiplicity (Erdos94.regularNGon n) (q5 n m) ^ 2
          = ∑ u ∈ (Finset.Icc 1 (n / 2)).image (q5 n),
              distanceMultiplicity (Erdos94.regularNGon n) u ^ 2 := by
        rw [Finset.sum_image (q9 hn)]
      _ ≤ ∑ u ∈ distanceSet (Erdos94.regularNGon n),
            distanceMultiplicity (Erdos94.regularNGon n) u ^ 2 :=
        Finset.sum_le_sum_of_subset hsub
  refine le_trans ?_ hsum_ge
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · -- Even case: n = k + k, k ≥ 1
    have hk : 1 ≤ k := by omega
    have h2k1 : 1 ≤ k + k := by omega
    have hdiv2 : (k + k) / 2 = k := by omega
    have hchoose : (k + k).choose 2 = (k - 1) * (k + k) + k := by
      rw [Nat.choose_two_right]
      have : (k + k) * (k + k - 1) = 2 * ((k - 1) * (k + k) + k) := by
        zify [hk, h2k1]
        ring
      omega
    have hq : (k + k).choose 2 / (k + k) = k - 1 := by
      rw [hchoose, mul_comm (k - 1) (k + k), Nat.mul_add_div (by omega),
        Nat.div_eq_of_lt (by omega), add_zero]
    have hr : (k + k).choose 2 % (k + k) = k := by
      rw [hchoose, mul_comm (k - 1) (k + k), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hq, hr, hdiv2]
    have hsplit : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hk_notMem : k ∉ Finset.Icc 1 (k - 1) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert hk_notMem]
    have hlast : k ^ 2 ≤
        distanceMultiplicity (Erdos94.regularNGon (k + k)) (q5 (k + k) k) ^ 2 := by
      have hm := q12 hn hk (by omega)
      rw [hdiv2] at hm
      exact Nat.pow_le_pow_left hm 2
    have hrest : (k - 1) * (k + k) ^ 2 ≤ ∑ m ∈ Finset.Icc 1 (k - 1),
        distanceMultiplicity (Erdos94.regularNGon (k + k)) (q5 (k + k) m) ^ 2 := by
      calc
        (k - 1) * (k + k) ^ 2 = ∑ _m ∈ Finset.Icc 1 (k - 1), (k + k) ^ 2 := by
          rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
          have : k - 1 + 1 - 1 = k - 1 := by omega
          rw [this]
        _ ≤ ∑ m ∈ Finset.Icc 1 (k - 1),
              distanceMultiplicity (Erdos94.regularNGon (k + k)) (q5 (k + k) m) ^ 2 := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [Finset.mem_Icc] at hm
          exact Nat.pow_le_pow_left (q13 hn hm.1 (by omega)) 2
    linarith
  · -- Odd case: n = 2 * k + 1, k ≥ 1
    have hdiv2 : (2 * k + 1) / 2 = k := by omega
    have hchoose : (2 * k + 1).choose 2 = k * (2 * k + 1) := by
      rw [Nat.choose_two_right]
      have : (2 * k + 1) * (2 * k + 1 - 1) = 2 * (k * (2 * k + 1)) := by
        have : 2 * k + 1 - 1 = 2 * k := by omega
        rw [this]
        ring
      omega
    have hq : (2 * k + 1).choose 2 / (2 * k + 1) = k := by
      rw [hchoose, Nat.mul_div_cancel k (by omega)]
    have hr : (2 * k + 1).choose 2 % (2 * k + 1) = 0 := by
      rw [hchoose, Nat.mul_mod_left]
    rw [hq, hr, hdiv2]
    simp only [zero_pow (by norm_num : 2 ≠ 0), add_zero]
    calc
      k * (2 * k + 1) ^ 2 = ∑ _m ∈ Finset.Icc 1 k, (2 * k + 1) ^ 2 := by
        rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
        have : k + 1 - 1 = k := by omega
        rw [this]
      _ ≤ ∑ m ∈ Finset.Icc 1 k,
            distanceMultiplicity (Erdos94.regularNGon (2 * k + 1))
              (q5 (2 * k + 1) m) ^ 2 := by
        refine Finset.sum_le_sum fun m hm => ?_
        rw [Finset.mem_Icc] at hm
        exact Nat.pow_le_pow_left (q13 hn hm.1 (by omega)) 2

end OMA.Erdos94_R3_H1

theorem OMA.solution : OMA.R_Erdos94_erdos_94_variants_regular_ngon_R3.H1 := by
  intro n P hcard _hconv hcosp
  by_cases hn : n < 2
  · have hoff : P.offDiag = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      rintro ⟨a, b⟩ hab
      rw [Finset.mem_offDiag] at hab
      have h1 : 1 < P.card := Finset.one_lt_card.mpr ⟨a, hab.1, b, hab.2.1, hab.2.2⟩
      omega
    have hds : distanceSet P = ∅ := by
      unfold distanceSet
      simp [hoff]
    rw [hds, Finset.sum_empty]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · push Not at hn
    have hnat : ∑ u ∈ distanceSet P, distanceMultiplicity P u ^ 2 ≤
        ∑ u ∈ distanceSet (Erdos94.regularNGon n),
          distanceMultiplicity (Erdos94.regularNGon n) u ^ 2 := by
      have hbound : ∀ u ∈ distanceSet P, distanceMultiplicity P u ≤ n := fun u _ => by
        rw [← hcard]
        exact OMA.Erdos94_R3_H1.q1 hcosp u
      have hphi := OMA.Erdos94_R3_H1.q3 (by omega : 0 < n)
        (distanceSet P) (distanceMultiplicity P) hbound
      rw [sum_distanceMultiplicity P, hcard] at hphi
      exact le_trans hphi (OMA.Erdos94_R3_H1.q14 hn)
    exact_mod_cast hnat
