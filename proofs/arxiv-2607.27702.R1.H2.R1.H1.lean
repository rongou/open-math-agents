import OMAReductions.R_arxiv_2607_27702_R1_H2_R1

/- The Jacobi theta expansion of the MacMahon series (Andrews and Rose), proved from a finite form
of the Jacobi triple product.

Write q = X, V_k = prod_{l=1}^k (1 - q^l), x_m = q^m / (1 - q^m)^2 (the m-th MacMahon variable),
T_i = i (i + 1) / 2 and B_r(i) = binom(i + r, 2 r) + 2 binom(i + r, 2 r + 1).

Finite identity (`finite_theta`). For all n and r,
  (-1)^r V_n^2 e_r(x_1, ..., x_n) = sum_{i=0}^n (-1)^i q^(T_i) g_n(i) B_r(i),
  g_n(i) = V_(2n+1) / (V_(n+i+1) V_(n-i))   (a Gaussian binomial coefficient).
It is the coefficient of w^r in
  prod_{m=1}^n ((1 - q^m)^2 - w q^m) = sum_{i=0}^n (-1)^i q^(T_i) g_n(i) S_i(w),
where S_i(w) = z^(-i) + ... + z^i for w = z + 1/z - 2. The proof is an induction on n:
multiplying by (1 - q^(n+1))^2 - w q^(n+1) turns the coefficients a_n(i) = (-1)^i q^(T_i) g_n(i)
into a three-term combination (`step`), because w S_i = S_(i+1) - 2 S_i + S_(i-1), that is
B_(r+1)(i+2) + B_(r+1)(i) = B_r(i+1) + 2 B_(r+1)(i+1) (`Bn_diff`), and that combination is
a_(n+1) (`acoef_rec_zero`, `acoef_rec_succ`: a polynomial identity after clearing denominators).

Limit (`theta_limit`). Modulo q^(N+1) and for n = 2N+1: V_k is the Euler product U for k >= N
(pentagonal number theorem file of Mathlib), e_r(x_1, ..., x_n) is the MacMahon series A_r, and
g_n(i) is 1/U for i <= N, while q^(T_i) vanishes for i > N. Hence
  U^3 A_r = sum_i (-1)^(i+r) B_r(i) q^(T_i). -/

namespace JacobiTheta
open PowerSeries Finset OMA.S_arxiv_2607_27702

noncomputable section

theorem coeff_shift (k : ℕ) :
    coeff k (X * PowerSeries.mk fun n => (((1 + n).choose 1 : ℕ) : ℚ)) = (k : ℚ) := by
  cases k with
  | zero => simp
  | succ k =>
    rw [coeff_succ_X_mul, coeff_mk, Nat.choose_one_right]
    push_cast
    ring

theorem var_rel (m : ℕ) (hm : m ≠ 0) : (1 - X ^ m) ^ 2 * macMahonVariable m = X ^ m := by
  have hs : (1 - (X : PowerSeries ℚ)) ^ 2 *
      (X * PowerSeries.mk fun n => (((1 + n).choose 1 : ℕ) : ℚ)) = X := by
    have h := mk_add_choose_mul_one_sub_pow_eq_one ℚ 1
    calc (1 - (X : PowerSeries ℚ)) ^ 2 * (X * PowerSeries.mk fun n => (((1 + n).choose 1 : ℕ) : ℚ))
        = X * ((PowerSeries.mk fun n => (((1 + n).choose 1 : ℕ) : ℚ)) * (1 - X) ^ (1 + 1)) := by
          ring
      _ = X := by rw [h, mul_one]
  have hv : macMahonVariable m =
      expand m hm (X * PowerSeries.mk fun n => (((1 + n).choose 1 : ℕ) : ℚ)) := by
    ext n
    simp only [macMahonVariable, coeff_mk, coeff_expand, coeff_shift]
  rw [hv]
  have h2 := congrArg (expand m hm) hs
  simpa using h2

/-- Elementary symmetric functions of finitely many MacMahon variables. -/
def elem (s : Finset ℕ) (r : ℕ) : PowerSeries ℚ :=
  ∑ t ∈ s.powersetCard r, ∏ i ∈ t, macMahonVariable i

theorem elem_zero (s : Finset ℕ) : elem s 0 = 1 := by simp [elem]

theorem elem_empty_succ (r : ℕ) : elem ∅ (r + 1) = 0 := by
  have h : powersetCard (r + 1) (∅ : Finset ℕ) = ∅ :=
    Finset.powersetCard_eq_empty.mpr (by simp)
  simp [elem, h]

theorem elem_ins {i : ℕ} {s : Finset ℕ} (hi : i ∉ s) (r : ℕ) :
    elem (insert i s) (r + 1) = elem s (r + 1) + macMahonVariable i * elem s r := by
  simp only [elem, powersetCard_succ_insert hi, Finset.mul_sum]
  rw [sum_union, sum_image]
  · congr 1
    apply sum_congr rfl
    intro t ht
    exact prod_insert (fun hj => hi ((mem_powersetCard.mp ht).1 hj))
  · intro a ha b hb h
    have h₁ : i ∉ a := fun hj => hi ((mem_powersetCard.mp ha).1 hj)
    have h₂ : i ∉ b := fun hj => hi ((mem_powersetCard.mp hb).1 hj)
    simpa [h₁, h₂] using congrArg (fun z : Finset ℕ => z.erase i) h
  · rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨b, _, rfl⟩ := mem_image.mp hb
    exact hi ((mem_powersetCard.mp ha).1 (mem_insert_self ..))

theorem prod_high {j i : ℕ} {t : Finset ℕ} (hi : i ∈ t) (hj : j < i) :
    coeff j (∏ m ∈ t, macMahonVariable m) = 0 := by
  rw [← mul_prod_erase _ _ hi, coeff_mul]
  apply sum_eq_zero
  intro p hp
  have e := mem_antidiagonal.mp hp
  have hlt : p.1 < i := by omega
  simp [macMahonVariable, Nat.div_eq_of_lt hlt]

theorem trunc_elem {j n : ℕ} (h : j ≤ n) (r : ℕ) :
    coeff j (elem (Icc 1 n) r) = coeff j (macMahon r) := by
  simp only [elem, macMahon, coeff_mk, map_sum]
  symm
  refine sum_subset ?_ ?_
  · intro t ht
    obtain ⟨hs, hr⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨fun x hx => Icc_subset_Icc_right h (hs hx), hr⟩
  · intro t ht hj
    have ⟨hs, hr⟩ := mem_powersetCard.mp ht
    have hns : ¬ t ⊆ Icc 1 j := fun h' => hj (mem_powersetCard.mpr ⟨h', hr⟩)
    obtain ⟨i, hit, hij⟩ := Finset.not_subset.mp hns
    have hi := mem_Icc.mp (hs hit)
    exact prod_high hit (by simp only [mem_Icc, not_and] at hij; exact lt_of_not_ge (hij hi.1))

/-- The finite Euler product V_k. -/
def v (k : ℕ) : PowerSeries ℚ := ∏ l ∈ range k, (1 - X ^ (l + 1))

theorem v_succ (k : ℕ) : v (k + 1) = v k * (1 - X ^ (k + 1)) := by
  simp [v, Finset.prod_range_succ]

theorem v_const (k : ℕ) : constantCoeff (v k) = ((1 : ℚˣ) : ℚ) := by
  simp [v, map_prod]

/-- The inverse of the finite Euler product. -/
def w (k : ℕ) : PowerSeries ℚ := (v k).invOfUnit 1

theorem v_mul_w (k : ℕ) : v k * w k = 1 := mul_invOfUnit _ _ (v_const k)

theorem w_succ (k : ℕ) : w k = w (k + 1) * (1 - X ^ (k + 1)) := by
  have h1 := v_mul_w k
  have h2 := v_mul_w (k + 1)
  rw [v_succ] at h2
  calc w k = w k * (v k * (1 - X ^ (k + 1)) * w (k + 1)) := by rw [h2, mul_one]
    _ = (v k * w k) * (w (k + 1) * (1 - X ^ (k + 1))) := by ring
    _ = w (k + 1) * (1 - X ^ (k + 1)) := by rw [h1, one_mul]

/-- The inverse finite Euler product with index shifted by one and value 0 at 0. -/
def om : ℕ → PowerSeries ℚ
  | 0 => 0
  | d + 1 => w d

theorem om_rel (d : ℕ) : om d = om (d + 1) * (1 - X ^ d) := by
  cases d with
  | zero => simp [om]
  | succ d => exact w_succ d

/-- Triangular numbers. -/
def tri (i : ℕ) : ℕ := i * (i + 1) / 2

theorem tri_succ (i : ℕ) : tri (i + 1) = tri i + (i + 1) := by
  unfold tri
  have h : (i + 1) * (i + 1 + 1) = i * (i + 1) + 2 * (i + 1) := by ring
  rw [h, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]

theorem le_tri (i : ℕ) : i ≤ tri i := by
  induction i with
  | zero => simp [tri]
  | succ i ih =>
    rw [tri_succ]
    omega

/-- The coefficients (-1)^i q^(T_i) V_(2n+1) / (V_(n+i+1) V_(n-i)) of the finite theta expansion;
they vanish for i > n. -/
def acoef (n i : ℕ) : PowerSeries ℚ :=
  (-1) ^ i * X ^ tri i * (v (2 * n + 1) * w (n + i + 1) * om (n + 1 - i))

theorem acoef_zero_of_lt (n i : ℕ) (h : n + 1 ≤ i) : acoef n i = 0 := by
  have h0 : n + 1 - i = 0 := by omega
  simp [acoef, h0, om]

theorem acoef_rec_zero (n : ℕ) :
    acoef (n + 1) 0 =
      ((1 - X ^ (n + 1)) ^ 2 + 3 * X ^ (n + 1)) * acoef n 0 - X ^ (n + 1) * acoef n 1 := by
  have hv : v (2 * (n + 1) + 1) =
      v (2 * n + 1) * (1 - X ^ (2 * n + 2)) * (1 - X ^ (2 * n + 3)) := by
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, v_succ, v_succ]
  have hw : w (n + 1) = w (n + 1 + 1) * (1 - X ^ (n + 1 + 1)) := w_succ (n + 1)
  have ho1 : om (n + 1) = om (n + 1 + 1) * (1 - X ^ (n + 1)) := om_rel (n + 1)
  have ho0 : om n = om (n + 1) * (1 - X ^ n) := om_rel n
  have e0 : acoef (n + 1) 0 = v (2 * (n + 1) + 1) * w (n + 1 + 1) * om (n + 1 + 1) := by
    simp [acoef, tri]
  have e1 : acoef n 0 = v (2 * n + 1) * w (n + 1) * om (n + 1) := by
    simp [acoef, tri]
  have e2 : acoef n 1 = -(X * (v (2 * n + 1) * w (n + 1 + 1) * om n)) := by
    simp [acoef, tri]
  rw [e0, e1, e2, hv, hw, ho0, ho1]
  ring

theorem acoef_rec_succ (n j : ℕ) :
    acoef (n + 1) (j + 1) =
      ((1 - X ^ (n + 1)) ^ 2 + 2 * X ^ (n + 1)) * acoef n (j + 1) -
        X ^ (n + 1) * acoef n j - X ^ (n + 1) * acoef n (j + 1 + 1) := by
  by_cases hj : j ≤ n
  · obtain ⟨d, rfl⟩ : ∃ d, n = j + d := ⟨n - j, by omega⟩
    have hv : v (2 * (j + d + 1) + 1) =
        v (2 * (j + d) + 1) * (1 - X ^ (2 * (j + d) + 2)) * (1 - X ^ (2 * (j + d) + 3)) := by
      rw [show 2 * (j + d + 1) + 1 = 2 * (j + d) + 1 + 1 + 1 by ring, v_succ, v_succ]
    have hw1 : w (2 * j + d + 2) = w (2 * j + d + 3) * (1 - X ^ (2 * j + d + 3)) := w_succ _
    have hw2 : w (2 * j + d + 1) = w (2 * j + d + 2) * (1 - X ^ (2 * j + d + 2)) := w_succ _
    have ho : om d = om (d + 1) * (1 - X ^ d) := om_rel d
    have e1 : acoef (j + d + 1) (j + 1) = (-1) ^ (j + 1) * X ^ (tri j + (j + 1)) *
        (v (2 * (j + d + 1) + 1) * w (2 * j + d + 3) * om (d + 1)) := by
      unfold acoef
      rw [tri_succ, show j + d + 1 + (j + 1) + 1 = 2 * j + d + 3 by ring,
        show j + d + 1 + 1 - (j + 1) = d + 1 by omega]
    have e2 : acoef (j + d) (j + 1) = (-1) ^ (j + 1) * X ^ (tri j + (j + 1)) *
        (v (2 * (j + d) + 1) * w (2 * j + d + 2) * om d) := by
      unfold acoef
      rw [tri_succ, show j + d + (j + 1) + 1 = 2 * j + d + 2 by ring,
        show j + d + 1 - (j + 1) = d by omega]
    have e3 : acoef (j + d) j = (-1) ^ j * X ^ tri j *
        (v (2 * (j + d) + 1) * w (2 * j + d + 1) * om (d + 1)) := by
      unfold acoef
      rw [show j + d + j + 1 = 2 * j + d + 1 by ring, show j + d + 1 - j = d + 1 by omega]
    have e4 : acoef (j + d) (j + 1 + 1) =
        (-1) ^ (j + 1 + 1) * X ^ (tri j + (j + 1) + (j + 1 + 1)) *
          (v (2 * (j + d) + 1) * w (2 * j + d + 3) * om (d - 1)) := by
      unfold acoef
      rw [tri_succ, tri_succ, show j + d + (j + 1 + 1) + 1 = 2 * j + d + 3 by ring,
        show j + d + 1 - (j + 1 + 1) = d - 1 by omega]
    rw [e1, e2, e3, e4, hv, hw2, hw1, ho]
    cases d with
    | zero =>
      have h0 : om (0 - 1) = 0 := rfl
      rw [h0, pow_zero]
      ring
    | succ d =>
      rw [show d + 1 - 1 = d by omega, om_rel d, om_rel (d + 1)]
      ring
  · rw [acoef_zero_of_lt (n + 1) (j + 1) (by omega), acoef_zero_of_lt n (j + 1) (by omega),
      acoef_zero_of_lt n j (by omega), acoef_zero_of_lt n (j + 1 + 1) (by omega)]
    ring

/-- The kernels B_r(i) of the theta expansion. -/
def Bn (r i : ℕ) : ℕ := (i + r).choose (2 * r) + 2 * (i + r).choose (2 * r + 1)

theorem Bn_zero_right (r : ℕ) : Bn (r + 1) 0 = 0 := by
  have h1 : (0 + (r + 1)).choose (2 * (r + 1)) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  have h2 : (0 + (r + 1)).choose (2 * (r + 1) + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  unfold Bn
  rw [h1, h2]

theorem Bn_zero_left (i : ℕ) : Bn 0 i = 2 * i + 1 := by
  simp [Bn]
  ring

theorem Bn_diff (r i : ℕ) :
    Bn (r + 1) (i + 1 + 1) + Bn (r + 1) i = Bn r (i + 1) + 2 * Bn (r + 1) (i + 1) := by
  unfold Bn
  have e1 : i + 1 + 1 + (r + 1) = i + r + 1 + 1 + 1 := by ring
  have e2 : i + (r + 1) = i + r + 1 := by ring
  have e3 : i + 1 + (r + 1) = i + r + 1 + 1 := by ring
  have e4 : i + 1 + r = i + r + 1 := by ring
  have e5 : 2 * (r + 1) = 2 * r + 1 + 1 := by ring
  rw [e1, e2, e3, e4, e5]
  generalize i + r + 1 = M
  generalize 2 * r = k
  simp only [Nat.choose_succ_succ']
  ring

theorem Bn_bdry (r : ℕ) : Bn (r + 1) 1 = Bn r 0 + 3 * Bn (r + 1) 0 := by
  cases r with
  | zero => decide
  | succ r =>
    have h1 : (1 + (r + 1 + 1)).choose (2 * (r + 1 + 1)) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h2 : (1 + (r + 1 + 1)).choose (2 * (r + 1 + 1) + 1) = 0 :=
      Nat.choose_eq_zero_of_lt (by omega)
    rw [Bn_zero_right, Bn_zero_right]
    simp [Bn, h1, h2]

/-- One step of the induction: multiplying a finite theta expansion by a quadratic factor. -/
theorem step {K : Type*} [CommRing K] (al be : K) (n : ℕ) (a b b' : ℕ → K)
    (ha : ∀ i, n < i → a i = 0)
    (hb0 : b 1 = b' 0 + 3 * b 0)
    (hb : ∀ i, b (i + 1 + 1) + b i = b' (i + 1) + 2 * b (i + 1)) :
    al * ∑ i ∈ range (n + 1), a i * b i - be * ∑ i ∈ range (n + 1), a i * b' i =
      ∑ j ∈ range (n + 1),
          ((al + 2 * be) * a (j + 1) - be * a j - be * a (j + 1 + 1)) * b (j + 1) +
        ((al + 3 * be) * a 0 - be * a 1) * b 0 := by
  have hb' : ∀ i, b' (i + 1) = b (i + 1 + 1) + b i - 2 * b (i + 1) := fun i => by
    linear_combination (-1 : K) * hb i
  have hb0' : b' 0 = b 1 - 3 * b 0 := by linear_combination (-1 : K) * hb0
  have s1 := Finset.sum_range_succ' (fun i => a i * b i) n
  have s2 := Finset.sum_range_succ' (fun i => a i * b' i) n
  have s3 := Finset.sum_range_succ
    (fun j => ((al + 2 * be) * a (j + 1) - be * a j - be * a (j + 1 + 1)) * b (j + 1)) n
  have t1a := Finset.sum_range_succ' (fun j => a j * b (j + 1)) n
  have t1b := Finset.sum_range_succ (fun j => a j * b (j + 1)) n
  have t2a := Finset.sum_range_succ' (fun i => a (i + 1) * b i) n
  have t2b := Finset.sum_range_succ (fun i => a (i + 1) * b i) n
  have z1 : a (n + 1) = 0 := ha _ (by omega)
  have z2 : a (n + 1 + 1) = 0 := ha _ (by omega)
  have hS2 : ∑ i ∈ range n, a (i + 1) * b' (i + 1) =
      ∑ i ∈ range n, a (i + 1) * b (i + 1 + 1) + ∑ i ∈ range n, a (i + 1) * b i -
        2 * ∑ i ∈ range n, a (i + 1) * b (i + 1) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hb' i]
    ring
  have hR : ∑ j ∈ range n,
        ((al + 2 * be) * a (j + 1) - be * a j - be * a (j + 1 + 1)) * b (j + 1) =
      (al + 2 * be) * ∑ i ∈ range n, a (i + 1) * b (i + 1) -
        be * ∑ j ∈ range n, a j * b (j + 1) -
        be * ∑ i ∈ range n, a (i + 1 + 1) * b (i + 1) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  beta_reduce at s1 s2 s3 t1a t1b t2a t2b
  simp only [Nat.zero_add] at t1a t2a
  rw [s1, s2, s3, hS2, hR, hb0', z1, z2]
  rw [t1a] at t1b
  rw [t2a, z1] at t2b
  linear_combination (-be) * t1b + be * t2b

/-- The finite Jacobi theta expansion of the elementary symmetric functions of the first n
MacMahon variables. -/
theorem finite_theta (n : ℕ) : ∀ r : ℕ,
    (-1 : PowerSeries ℚ) ^ r * (v n ^ 2 * elem (Icc 1 n) r) =
      ∑ i ∈ range (n + 1), acoef n i * ((Bn r i : ℕ) : PowerSeries ℚ) := by
  induction n with
  | zero =>
    intro r
    have hv0 : v 0 = 1 := by simp [v]
    have hw0 : w 0 = 1 := by
      have h := v_mul_w 0
      rwa [hv0, one_mul] at h
    have ha : acoef 0 0 = 1 := by
      have h : acoef 0 0 = v 1 * w 1 * w 0 := by
        simp [acoef, tri, om]
      rw [h, v_mul_w, hw0, mul_one]
    have hI : Icc 1 0 = (∅ : Finset ℕ) := by simp
    simp only [zero_add, Finset.sum_range_one]
    rw [ha, hv0, hI]
    cases r with
    | zero => simp [elem_zero, Bn]
    | succ r => simp [elem_empty_succ, Bn_zero_right]
  | succ n ih =>
    intro r
    have hIcc : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
      ext x
      simp only [mem_Icc, mem_insert]
      omega
    have hnot : n + 1 ∉ Icc 1 n := by simp
    have hvar := var_rel (n + 1) (by omega)
    rw [Finset.sum_range_succ', acoef_rec_zero]
    simp_rw [acoef_rec_succ]
    cases r with
    | zero =>
      have h := step ((1 - X ^ (n + 1)) ^ 2) (X ^ (n + 1)) n (acoef n)
        (fun i => ((Bn 0 i : ℕ) : PowerSeries ℚ)) (fun _ => 0)
        (fun i hi => acoef_zero_of_lt n i (by omega))
        (by norm_num [Bn])
        (fun i => by
          simp only [Bn_zero_left]
          push_cast
          ring)
      beta_reduce at h
      simp only [mul_zero, Finset.sum_const_zero, sub_zero] at h
      rw [← ih 0, elem_zero] at h
      rw [elem_zero, v_succ]
      linear_combination h
    | succ r =>
      have h := step ((1 - X ^ (n + 1)) ^ 2) (X ^ (n + 1)) n (acoef n)
        (fun i => ((Bn (r + 1) i : ℕ) : PowerSeries ℚ))
        (fun i => ((Bn r i : ℕ) : PowerSeries ℚ))
        (fun i hi => acoef_zero_of_lt n i (by omega))
        (by
          show ((Bn (r + 1) 1 : ℕ) : PowerSeries ℚ) =
            ((Bn r 0 : ℕ) : PowerSeries ℚ) + 3 * ((Bn (r + 1) 0 : ℕ) : PowerSeries ℚ)
          have h := congrArg (Nat.cast : ℕ → PowerSeries ℚ) (Bn_bdry r)
          push_cast at h
          exact h)
        (fun i => by
          show ((Bn (r + 1) (i + 1 + 1) : ℕ) : PowerSeries ℚ) +
              ((Bn (r + 1) i : ℕ) : PowerSeries ℚ) =
            ((Bn r (i + 1) : ℕ) : PowerSeries ℚ) + 2 * ((Bn (r + 1) (i + 1) : ℕ) : PowerSeries ℚ)
          have h := congrArg (Nat.cast : ℕ → PowerSeries ℚ) (Bn_diff r i)
          push_cast at h
          exact h)
      beta_reduce at h
      rw [← ih (r + 1), ← ih r] at h
      rw [hIcc, elem_ins hnot, v_succ]
      linear_combination h + ((-1) ^ (r + 1) * v n ^ 2 * elem (Icc 1 n) r) * hvar

/-- Agreement of two series up to the coefficient of X^N. -/
def same (N : ℕ) (f g : PowerSeries ℚ) : Prop := ∀ k ≤ N, coeff k f = coeff k g

theorem same_refl (N : ℕ) (f : PowerSeries ℚ) : same N f f := fun _ _ => rfl

theorem same_symm {N : ℕ} {f g : PowerSeries ℚ} (h : same N f g) : same N g f :=
  fun k hk => (h k hk).symm

theorem same_trans {N : ℕ} {f g h : PowerSeries ℚ} (h1 : same N f g) (h2 : same N g h) :
    same N f h := fun k hk => (h1 k hk).trans (h2 k hk)

theorem same_mul {N : ℕ} {a b c d : PowerSeries ℚ} (ha : same N a b) (hc : same N c d) :
    same N (a * c) (b * d) := by
  intro j hj
  simp only [coeff_mul]
  apply sum_congr rfl
  intro p hp
  have he := mem_antidiagonal.mp hp
  rw [ha _ (by omega), hc _ (by omega)]

theorem same_pow {N : ℕ} {a b : PowerSeries ℚ} (ha : same N a b) (k : ℕ) :
    same N (a ^ k) (b ^ k) := by
  induction k with
  | zero => simp [same]
  | succ k ih => simpa [pow_succ] using same_mul ih ha

theorem same_sum (s : Finset ℕ) (N : ℕ) (f g : ℕ → PowerSeries ℚ)
    (h : ∀ i ∈ s, same N (f i) (g i)) : same N (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  intro k hk
  simp only [map_sum]
  exact sum_congr rfl fun i hi => h i hi k hk

theorem same_one_sub (N m : ℕ) (h : N < m) : same N (1 - X ^ m) 1 := by
  intro k hk
  rw [map_sub, coeff_X_pow, if_neg (by omega), sub_zero]

theorem same_prod_one (N : ℕ) (t : Finset ℕ) (f : ℕ → PowerSeries ℚ)
    (h : ∀ i ∈ t, same N (f i) 1) : same N (∏ i ∈ t, f i) 1 := by
  induction t using Finset.induction_on with
  | empty => simp [same]
  | @insert i s hi ih =>
    rw [prod_insert hi]
    have h1 := same_mul (h i (mem_insert_self i s)) (ih fun j hj => h j (mem_insert_of_mem hj))
    rwa [mul_one] at h1

theorem same_inv {N : ℕ} {f g f' g' : PowerSeries ℚ} (h : same N f g) (hf : f * f' = 1)
    (hg : g * g' = 1) : same N f' g' := by
  have e1 : f' * g * g' = f' := by rw [mul_assoc, hg, mul_one]
  have e2 : f' * f * g' = g' := by rw [mul_comm f' f, hf, one_mul]
  have key : same N (f' * g * g') (f' * f * g') :=
    same_mul (same_mul (same_refl N f') (same_symm h)) (same_refl N g')
  rwa [e1, e2] at key

theorem map_pent :
    PowerSeries.map (Int.castRingHom ℚ) (pentagonalSeries ℤ) = pentagonalSeries ℚ := by
  ext n
  rw [coeff_map]
  by_cases h : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := h
    rw [coeff_pentagonalSeries_pentagonal, coeff_pentagonalSeries_pentagonal]
    simp
  · rw [coeff_pentagonalSeries_eq_zero _ h, coeff_pentagonalSeries_eq_zero _ h]
    simp

/-- The finite Euler products agree with the Euler product to the order of their length. -/
theorem v_same (N n : ℕ) (h : N ≤ n) :
    same N (v n) (PowerSeries.map (Int.castRingHom ℚ) (pentagonalSeries ℤ)) := by
  intro k hk
  rw [map_pent]
  obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp (coeff_prod_one_sub_X_pow_eventually_eq ℚ k)
  have h1 := hs₀ (s₀ ∪ range n) Finset.subset_union_left
  have h2 : ∏ i ∈ s₀ ∪ range n, (1 - X ^ (i + 1) : PowerSeries ℚ) =
      v n * ∏ i ∈ s₀ \ range n, (1 - X ^ (i + 1)) := by
    rw [Finset.union_comm, ← Finset.union_sdiff_self_eq_union,
      Finset.prod_union Finset.disjoint_sdiff]
    rfl
  have h3 : same k (∏ i ∈ s₀ \ range n, (1 - X ^ (i + 1) : PowerSeries ℚ)) 1 := by
    apply same_prod_one
    intro i hi
    apply same_one_sub
    have h4 := (Finset.mem_sdiff.mp hi).2
    simp only [mem_range, not_lt] at h4
    omega
  have h5 := same_mul (same_refl k (v n)) h3 k le_rfl
  rw [mul_one] at h5
  rw [← h5, ← h2, h1]

theorem euler_mul :
    PowerSeries.map (Int.castRingHom ℚ) (pentagonalSeries ℤ) *
      PowerSeries.map (Int.castRingHom ℚ) ((pentagonalSeries ℤ).invOfUnit 1) = 1 := by
  rw [← map_mul, mul_invOfUnit _ _ OMA.R_arxiv_2607_27702_R1_H2_R1.euler_const, map_one]

theorem coeff_tri_zero (k m : ℕ) (c G : PowerSeries ℚ) (h : k < m) :
    coeff k (c * X ^ m * G) = 0 := by
  rw [show c * X ^ m * G = X ^ m * (c * G) by ring, coeff_X_pow_mul', if_neg (by omega)]

/-- Modulo X^(N+1) and for n at least 2N+1, the coefficients of the finite theta expansion are
those of the infinite one divided by the Euler product. -/
theorem acoef_same (N n i : ℕ) (hn : 2 * N + 1 ≤ n) :
    same N (acoef n i) ((-1) ^ i * X ^ tri i *
      PowerSeries.map (Int.castRingHom ℚ) ((pentagonalSeries ℤ).invOfUnit 1)) := by
  by_cases hi : i ≤ N
  · have h1 := v_same N (2 * n + 1) (by omega)
    have h2 := same_inv (v_same N (n + i + 1) (by omega)) (v_mul_w _) euler_mul
    have h3 : om (n + 1 - i) = w (n - i) := by
      rw [show n + 1 - i = n - i + 1 by omega]
      rfl
    have h4 := same_inv (v_same N (n - i) (by omega)) (v_mul_w _) euler_mul
    have h5 := same_mul (same_mul h1 h2) h4
    rw [euler_mul, one_mul] at h5
    unfold acoef
    rw [h3]
    exact same_mul (same_refl N _) h5
  · intro k hk
    have ht : k < tri i := by
      have := le_tri i
      omega
    unfold acoef
    rw [coeff_tri_zero k (tri i) _ _ ht, coeff_tri_zero k (tri i) _ _ ht]

/-- The Jacobi theta expansion, coefficient by coefficient. -/
theorem theta_limit (r N : ℕ) :
    coeff N ((PowerSeries.map (Int.castRingHom ℚ) (pentagonalSeries ℤ)) ^ 3 * macMahon r) =
      ∑ m ∈ Finset.range (N + 1),
        if m * (m + 1) / 2 = N then
          (-1 : ℚ) ^ (m + r) *
            (((m + r).choose (2 * r) : ℚ) + 2 * ((m + r).choose (2 * r + 1) : ℚ))
        else 0 := by
  have fi := finite_theta (2 * N + 1) r
  have hL : same N ((-1 : PowerSeries ℚ) ^ r * (v (2 * N + 1) ^ 2 * elem (Icc 1 (2 * N + 1)) r))
      ((-1 : PowerSeries ℚ) ^ r *
        ((PowerSeries.map (Int.castRingHom ℚ) (pentagonalSeries ℤ)) ^ 2 * macMahon r)) :=
    same_mul (same_refl N _) (same_mul (same_pow (v_same N (2 * N + 1) (by omega)) 2)
      (fun k hk => trunc_elem (by omega) r))
  have hR : same N (∑ i ∈ range (2 * N + 1 + 1),
        acoef (2 * N + 1) i * ((Bn r i : ℕ) : PowerSeries ℚ))
      (∑ i ∈ range (2 * N + 1 + 1), ((-1) ^ i * X ^ tri i *
        PowerSeries.map (Int.castRingHom ℚ) ((pentagonalSeries ℤ).invOfUnit 1)) *
          ((Bn r i : ℕ) : PowerSeries ℚ)) :=
    same_sum _ _ _ _ (fun i _ => same_mul (acoef_same N (2 * N + 1) i le_rfl) (same_refl N _))
  rw [fi] at hL
  have h1 := same_trans (same_symm hL) hR
  have h2 := same_mul (same_refl N ((-1 : PowerSeries ℚ) ^ r *
    PowerSeries.map (Int.castRingHom ℚ) (pentagonalSeries ℤ))) h1
  have hsq : ((-1 : PowerSeries ℚ) ^ r) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    simp
  have e1 : (-1 : PowerSeries ℚ) ^ r * PowerSeries.map (Int.castRingHom ℚ) (pentagonalSeries ℤ) *
      ((-1 : PowerSeries ℚ) ^ r *
        ((PowerSeries.map (Int.castRingHom ℚ) (pentagonalSeries ℤ)) ^ 2 * macMahon r)) =
      (PowerSeries.map (Int.castRingHom ℚ) (pentagonalSeries ℤ)) ^ 3 * macMahon r := by
    linear_combination ((PowerSeries.map (Int.castRingHom ℚ) (pentagonalSeries ℤ)) ^ 3 *
      macMahon r) * hsq
  have e2 : (-1 : PowerSeries ℚ) ^ r * PowerSeries.map (Int.castRingHom ℚ) (pentagonalSeries ℤ) *
      (∑ i ∈ range (2 * N + 1 + 1), ((-1) ^ i * X ^ tri i *
        PowerSeries.map (Int.castRingHom ℚ) ((pentagonalSeries ℤ).invOfUnit 1)) *
          ((Bn r i : ℕ) : PowerSeries ℚ)) =
      ∑ i ∈ range (2 * N + 1 + 1), C ((-1 : ℚ) ^ (i + r) * ((Bn r i : ℕ) : ℚ)) * X ^ tri i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hc : (C ((-1 : ℚ) ^ (i + r) * ((Bn r i : ℕ) : ℚ)) : PowerSeries ℚ) =
        (-1) ^ (i + r) * ((Bn r i : ℕ) : PowerSeries ℚ) := by
      simp
    rw [hc, pow_add]
    linear_combination ((-1 : PowerSeries ℚ) ^ r * (-1) ^ i * X ^ tri i *
      ((Bn r i : ℕ) : PowerSeries ℚ)) * euler_mul
  rw [e1, e2] at h2
  rw [h2 N le_rfl, map_sum]
  simp only [coeff_C_mul, coeff_X_pow]
  have hterm : ∀ i : ℕ, (-1 : ℚ) ^ (i + r) * ((Bn r i : ℕ) : ℚ) * (if N = tri i then 1 else 0) =
      if i * (i + 1) / 2 = N then
        (-1 : ℚ) ^ (i + r) * (((i + r).choose (2 * r) : ℚ) + 2 * ((i + r).choose (2 * r + 1) : ℚ))
      else 0 := by
    intro i
    by_cases h : i * (i + 1) / 2 = N
    · rw [if_pos h, if_pos (by rw [tri]; exact h.symm)]
      simp [Bn]
    · rw [if_neg h, if_neg (by rw [tri]; exact fun h' => h h'.symm)]
      simp
  simp_rw [hterm]
  symm
  apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega))
  intro i _ hi
  simp only [mem_range, not_lt] at hi
  have h3 : i ≤ tri i := le_tri i
  rw [if_neg]
  unfold tri at h3
  omega

end

end JacobiTheta

theorem OMA.solution : OMA.R_arxiv_2607_27702_R1_H2_R1.H1 := by
  intro r
  ext N
  rw [PowerSeries.coeff_mk]
  exact JacobiTheta.theta_limit r N
