import OMAStatements.S_oeis_a095280

/-!
Prime rotations along a subsequence of rational approximations.
We use an elementary form of Vaughan's identity. In the bilinear term
we average short translates of the smaller variable and use exact
orthogonality over periods of the larger one.
-/

noncomputable section
open Finset Filter
open scoped Topology ComplexConjugate

namespace PrimeRotation

/- Uniform bounds for the coefficients. -/

lemma powerCost (k : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ e : ℕ, (e + 1) ^ k ≤ C * 2 ^ e := by
  have h := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) k
    (show (1 : ℝ) < 2 by norm_num)).eventuallyLE
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  refine ⟨(N + 1) ^ k + 2, by omega, fun e ↦ ?_⟩
  by_cases he : N ≤ e + 1
  · have h' := hN (e + 1) he
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h'
    have hh : (e + 1) ^ k ≤ 2 ^ (e + 1) := by exact_mod_cast h'
    rw [pow_succ', mul_comm] at hh
    exact hh.trans (by rw [mul_comm]; gcongr; omega)
  · calc
      _ ≤ (N + 1) ^ k := Nat.pow_le_pow_left (by omega) _
      _ ≤ (N + 1) ^ k + 2 := by omega
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)

lemma divisorCost (k : ℕ) :
    ∃ C : ℕ, ∀ n : ℕ, n ≠ 0 → n.divisors.card ^ k ≤ C * n := by
  obtain ⟨C, hC, he⟩ := powerCost k
  refine ⟨C ^ (2 ^ k), fun n hn ↦ ?_⟩
  have hp : ∀ p ∈ n.primeFactors, (n.factorization p + 1) ^ k ≤
      (if p < 2 ^ k then C else 1) * p ^ n.factorization p := by
    intro p h
    split_ifs with hpk
    · exact (he _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.prime_of_mem_primeFactors h).two_le _))
    · rw [one_mul]
      refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := n.factorization p)) k).trans ?_
      rw [← pow_mul, mul_comm, pow_mul]
      exact Nat.pow_le_pow_left (le_of_not_gt hpk) _
  rw [Nat.card_divisors hn, ← prod_pow]
  refine (prod_le_prod (fun _ _ ↦ Nat.zero_le _) hp).trans ?_
  rw [prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hn, prod_ite]
  simp only [prod_const, one_pow, mul_one]
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_right hC
  exact (card_le_card (show n.primeFactors.filter (· < 2 ^ k) ⊆ range (2 ^ k)
    from fun _ h ↦ mem_range.2 (mem_filter.1 h).2)).trans (card_range _).le

lemma eventually_small :
    ∀ᶠ t : ℕ in atTop, ∀ n : ℕ, 0 < n → n ≤ t ^ 181 →
      n.divisors.card ≤ t ∧ Real.log n ≤ t := by
  obtain ⟨C, hC⟩ := divisorCost 182
  have hl := (Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / 181 by norm_num))
  filter_upwards [eventually_ge_atTop C, eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually hl] with t ht ht1 hlog
  intro n hn hnt
  constructor
  · apply (Nat.pow_le_pow_iff_left (show 182 ≠ 0 by decide)).mp
    calc
      _ ≤ C * n := hC n hn.ne'
      _ ≤ t * t ^ 181 := Nat.mul_le_mul ht hnt
      _ = _ := (pow_succ' t 181).symm
  · have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht1
    simp only [id_eq, Real.norm_of_nonneg (Real.log_nonneg ht'),
      Real.norm_of_nonneg (Nat.cast_nonneg t)] at hlog
    have hl' := Real.log_le_log (show (0 : ℝ) < n by positivity)
      (show (n : ℝ) ≤ (t : ℝ) ^ 181 by exact_mod_cast hnt)
    rw [Real.log_pow] at hl'
    norm_num at hl'
    linarith

lemma sum_div_le {X : ℕ} {B : ℝ}
    (hd : ∀ n : ℕ, 0 < n → n ≤ X → (n.divisors.card : ℝ) ≤ B) :
    (∑ n ∈ Ioc 0 X, ((X / n : ℕ) : ℝ)) ≤ X * B := by
  rw [← Nat.cast_sum, ← ArithmeticFunction.sum_Ioc_sigma0_eq_sum_div, Nat.cast_sum]
  calc
    _ ≤ ∑ _n ∈ Ioc 0 X, B := by
      apply sum_le_sum
      intro n hn
      rw [ArithmeticFunction.sigma_zero_apply]
      exact hd n (mem_Ioc.mp hn).1 (mem_Ioc.mp hn).2
    _ = _ := by simp

/- Elementary estimates for finite sums. -/

lemma norm_sum_bound {ι : Type*} {s : Finset ι} {f : ι → ℂ} {B : ℝ}
    (hf : ∀ i ∈ s, ‖f i‖ ≤ B) :
    ‖∑ i ∈ s, f i‖ ≤ s.card * B := by
  simpa only [sum_const, nsmul_eq_mul] using
    (norm_sum_le_of_le s (n := fun _ ↦ B) hf)

lemma sum_pos_range {A : Type*} [AddCommMonoid A] (f : ℕ → A) (N : ℕ) :
    ∑ m ∈ Ioc 0 N, f m = ∑ i ∈ range N, f (i + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_Ioc_succ_top (Nat.zero_le _), sum_range_succ, ih]

lemma sum_pos_add {A : Type*} [AddCommMonoid A] (f : ℕ → A) (M N : ℕ) :
    ∑ m ∈ Ioc 0 (M + N), f m =
      ∑ m ∈ Ioc 0 M, f m + ∑ m ∈ Ioc 0 N, f (m + M) := by
  simp only [sum_pos_range, sum_range_add]
  congr 1
  exact sum_congr rfl fun i _ ↦ congrArg f (by omega)

lemma shift_bound (f : ℕ → ℂ) (N j : ℕ) (B : ℝ)
    (hf : ∀ m, 0 < m → m ≤ N + j → ‖f m‖ ≤ B) :
    ‖∑ m ∈ Ioc 0 N, f m - ∑ m ∈ Ioc 0 N, f (m + j)‖ ≤ 2 * j * B := by
  have he : ∑ m ∈ Ioc 0 N, f m - ∑ m ∈ Ioc 0 N, f (m + j) =
      ∑ m ∈ Ioc 0 j, f m - ∑ m ∈ Ioc 0 j, f (m + N) := by
    have h := sum_pos_add f N j
    rw [add_comm N j, sum_pos_add f j N] at h
    linear_combination -h
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖∑ m ∈ Ioc 0 j, f m‖ ≤ j * B := by
    simpa using norm_sum_bound (s := Ioc 0 j) (f := f)
      (fun m hm ↦ hf m (mem_Ioc.mp hm).1 ((mem_Ioc.mp hm).2.trans (by omega)))
  have h2 : ‖∑ m ∈ Ioc 0 j, f (m + N)‖ ≤ j * B := by
    simpa using norm_sum_bound (s := Ioc 0 j) (f := fun m ↦ f (m + N))
      (fun m hm ↦ hf (m + N) (by have := mem_Ioc.mp hm; omega)
        (by have := mem_Ioc.mp hm; omega))
  linarith

lemma geom_pos (w : ℂ) (N : ℕ) :
    ∑ m ∈ Ioc 0 N, w ^ m = (∑ m ∈ range N, w ^ m) * w := by
  rw [sum_pos_range, sum_mul]
  simp only [pow_succ]

lemma geom_period {w : ℂ} {q : ℕ} (hw : w ≠ 1) (hq : w ^ q = 1) :
    ∑ m ∈ Ioc 0 q, w ^ m = 0 := by
  rw [geom_pos, geom_sum_eq hw, hq]
  simp

lemma geom_bound {w : ℂ} {q : ℕ} (h1 : ‖w‖ = 1) (hw : w ≠ 1)
    (hq : w ^ q = 1) (hq0 : 0 < q) (N : ℕ) :
    ‖∑ m ∈ Ioc 0 N, w ^ m‖ ≤ q := by
  have he : w ^ N = w ^ (N % q) := by
    calc
      _ = w ^ (N % q + q * (N / q)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add, pow_mul, hq, one_pow, mul_one]
  have hg : ∑ m ∈ Ioc 0 N, w ^ m = ∑ m ∈ Ioc 0 (N % q), w ^ m := by
    rw [geom_pos, geom_pos, geom_sum_eq hw, geom_sum_eq hw, he]
  rw [hg]
  have ha := norm_sum_bound (s := Ioc 0 (N % q)) (f := fun m ↦ w ^ m)
    (B := 1) (fun m _ ↦ by simp [norm_pow, h1])
  simp only [Nat.card_Ioc, Nat.sub_zero, mul_one] at ha
  exact ha.trans (Nat.cast_le.mpr (Nat.mod_lt _ hq0).le)

lemma geom_log_bound {w : ℂ} {q : ℕ} (h1 : ‖w‖ = 1) (hw : w ≠ 1)
    (hq : w ^ q = 1) (hq0 : 0 < q) (N : ℕ) :
    ‖∑ m ∈ Ioc 0 N, (Real.log m : ℂ) * w ^ m‖ ≤ 2 * Real.log N * q := by
  have hs : ‖∑ m ∈ Ioc 0 N, (Real.log m : ℂ) * w ^ m -
      (Real.log N : ℂ) * ∑ m ∈ Ioc 0 N, w ^ m‖ ≤ Real.log N * q := by
    induction N with
    | zero => simp
    | succ N ih =>
      have hm : Real.log N ≤ Real.log (↑(N + 1 : ℕ)) := by
        rcases Nat.eq_zero_or_pos N with h|h
        · simp [h]
        · exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ N)
      rw [sum_Ioc_succ_top (Nat.zero_le _), sum_Ioc_succ_top (Nat.zero_le _)]
      have hid (a b c d e : ℂ) : a + d * e - d * (b + e) =
          a - c * b - (d - c) * b := by ring
      rw [hid _ _ (Real.log N : ℂ)]
      refine (norm_sub_le _ _).trans ((add_le_add (d := (Real.log (↑(N + 1 : ℕ)) - Real.log N) * q) ih ?_).trans ?_)
      · rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_of_nonneg (sub_nonneg.mpr hm)]
        exact mul_le_mul_of_nonneg_left (geom_bound h1 hw hq hq0 N) (sub_nonneg.mpr hm)
      · exact le_of_eq (by ring)
  have ht := norm_sub_norm_le (∑ m ∈ Ioc 0 N, (Real.log m : ℂ) * w ^ m)
    ((Real.log N : ℂ) * ∑ m ∈ Ioc 0 N, w ^ m)
  have hl : 0 ≤ Real.log N := by
    rcases Nat.eq_zero_or_pos N with h|h
    · simp [h]
    · exact Real.log_nonneg (Nat.one_le_cast.mpr h)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hl] at ht
  linarith [mul_le_mul_of_nonneg_left (geom_bound h1 hw hq hq0 N) hl]

/- Exact orthogonality on periods. -/

lemma unit_conj {z : ℂ} (hz : ‖z‖ = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
  simp

lemma pow_unit_conj {z : ℂ} (hz : ‖z‖ = 1) (i : ℕ) : z ^ i * conj (z ^ i) = 1 :=
  unit_conj (by simp [norm_pow, hz])

lemma cross_pow {z : ℂ} (hz : ‖z‖ = 1) {i j : ℕ} (hij : j ≤ i) :
    z ^ i * conj (z ^ j) = z ^ (i - j) := by
  calc
    _ = z ^ (i - j) * (z ^ j * conj (z ^ j)) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hij]
    _ = _ := by rw [pow_unit_conj hz, mul_one]

lemma sq_expansion {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ((‖∑ i ∈ s, f i‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, f i * conj (f j) := by
  rw [Complex.sq_norm, ← Complex.mul_conj, map_sum, sum_mul_sum]

lemma cross_zero {q H : ℕ} {z : ℂ} (hz : ‖z‖ = 1) (hq : z ^ q = 1)
    (hsep : ∀ d, 0 < d → d ≤ H → z ^ d ≠ 1)
    {i j : ℕ} (hi : i < H) (hj : j < H) (hne : i ≠ j) :
    ∑ m ∈ Ioc 0 q, (z ^ i * conj (z ^ j)) ^ m = 0 := by
  apply geom_period
  · rcases lt_or_gt_of_ne hne with h|h
    · intro he
      have he' := congrArg (starRingEnd ℂ) he
      rw [map_mul, starRingEnd_self_apply, map_one, mul_comm, cross_pow hz h.le] at he'
      exact hsep _ (by omega) (by omega) he'
    · rw [cross_pow hz h.le]
      exact hsep _ (by omega) (by omega)
  · rw [mul_pow, ← map_pow, ← pow_mul, ← pow_mul, mul_comm i q, mul_comm j q,
      pow_mul, pow_mul, hq, one_pow, one_pow, map_one, mul_one]

lemma period_square {q H : ℕ} {z : ℂ} (hz : ‖z‖ = 1) (hq : z ^ q = 1)
    (hsep : ∀ d, 0 < d → d ≤ H → z ^ d ≠ 1) (b : ℕ → ℂ) :
    ∑ m ∈ Ioc 0 q, ‖∑ i ∈ range H, b i * (z ^ i) ^ m‖ ^ 2 =
      (q : ℝ) * ∑ i ∈ range H, ‖b i‖ ^ 2 := by
  apply Complex.ofReal_inj.mp
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum,
    mul_sum]
  simp_rw [sq_expansion]
  rw [sum_comm]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [sum_comm, sum_eq_single_of_mem i hi]
  · have hdiag (m : ℕ) :
        b i * (z ^ i) ^ m * conj (b i * (z ^ i) ^ m) = ((‖b i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_mul, norm_pow, norm_pow, hz,
        one_pow, one_pow, mul_one]
    simp only [hdiag, sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
  · intro j hj hji
    have hoff (m : ℕ) :
        b i * (z ^ i) ^ m * conj (b j * (z ^ j) ^ m) =
          (b i * conj (b j)) * (z ^ i * conj (z ^ j)) ^ m := by
      rw [map_mul, map_pow, mul_pow]
      ring
    simp only [hoff, ← mul_sum, cross_zero hz hq hsep (mem_range.mp hi)
      (mem_range.mp hj) (Ne.symm hji), mul_zero]

lemma periodic_bound {q : ℕ} (hq : 0 < q) (f : ℕ → ℝ)
    (hpos : ∀ i, 0 ≤ f i) (hp : ∀ i, f (i + q) = f i)
    {V : ℝ} (hv : 0 ≤ V) (hs : ∑ m ∈ Ioc 0 q, f m ≤ q * V) (M : ℕ) :
    ∑ m ∈ Ioc 0 M, f m ≤ ((M : ℝ) + q) * V := by
  induction M using Nat.strong_induction_on with
  | h M ih =>
    by_cases hm : M ≤ q
    · refine (sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc le_rfl hm)
        (fun i _ _ ↦ hpos i)).trans (hs.trans ?_)
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hv
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hm)
      have hkM : k < M := by omega
      rw [hk, sum_pos_add]
      simp_rw [hp]
      rw [Nat.cast_add]
      linarith [ih k hkM]

lemma short_energy {q H : ℕ} {z : ℂ} (hz : ‖z‖ = 1) (hq : z ^ q = 1)
    (hq0 : 0 < q) (hsep : ∀ d, 0 < d → d ≤ H → z ^ d ≠ 1)
    (b : ℕ → ℂ) {B : ℝ} (hb : ∀ i ∈ range H, ‖b i‖ ≤ B) (M : ℕ) :
    ∑ m ∈ Ioc 0 M, ‖∑ i ∈ range H, b i * (z ^ i) ^ m‖ ^ 2 ≤
      ((M : ℝ) + q) * (H * B ^ 2) := by
  refine periodic_bound hq0 _ (fun _ ↦ sq_nonneg _) ?_ (by positivity) ?_ M
  · intro m
    have hpow (i : ℕ) : (z ^ i) ^ (m + q) = (z ^ i) ^ m := by
      rw [pow_add, ← pow_mul z i q, mul_comm i q, pow_mul, hq, one_pow, mul_one]
    simp only [hpow]
  · rw [period_square hz hq hsep]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    simpa using sum_le_sum (s := range H) (f := fun i ↦ ‖b i‖ ^ 2)
      (g := fun _ ↦ B ^ 2) (fun i hi ↦ pow_le_pow_left₀ (norm_nonneg _) (hb i hi) _)

/- Summation domains for products of two positive integers. -/

def box (X : ℕ) : Finset (ℕ × ℕ) :=
  (Ioc 0 X ×ˢ Ioc 0 X).filter fun p ↦ p.1 * p.2 ≤ X

lemma mem_box {X : ℕ} {p : ℕ × ℕ} :
    p ∈ box X ↔ 0 < p.1 ∧ 0 < p.2 ∧ p.1 * p.2 ≤ X := by
  simp only [box, mem_filter, mem_product, mem_Ioc]
  exact ⟨fun h ↦ ⟨h.1.1.1, h.1.2.1, h.2⟩, fun h ↦
    ⟨⟨⟨h.1, (Nat.le_mul_of_pos_right _ h.2.1).trans h.2.2⟩,
       ⟨h.2.1, (Nat.le_mul_of_pos_left _ h.1).trans h.2.2⟩⟩, h.2.2⟩⟩

lemma sum_box {A : Type*} [AddCommMonoid A] (X : ℕ) (f : ℕ × ℕ → A) :
    ∑ p ∈ box X, f p = ∑ m ∈ Ioc 0 X, ∑ n ∈ Ioc 0 (X / m), f (m,n) := by
  rw [box, sum_filter, sum_product]
  refine sum_congr rfl fun m hm ↦ ?_
  have hm0 := (mem_Ioc.mp hm).1
  simp only
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ ↦ rfl
  ext n
  simp only [mem_filter, mem_Ioc, Nat.le_div_iff_mul_le hm0, mul_comm n m]
  exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦
    ⟨⟨h.1, (Nat.le_mul_of_pos_left n hm0).trans h.2⟩, h.2⟩⟩

lemma sum_box_swap {A : Type*} [AddCommMonoid A] (X : ℕ) (f : ℕ × ℕ → A) :
    ∑ p ∈ box X, f p = ∑ p ∈ box X, f (p.2,p.1) := by
  rw [box, sum_filter, sum_filter, sum_product, sum_product, sum_comm]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  simp only [mul_comm]

lemma sum_box_rows {A : Type*} [AddCommMonoid A] {X M : ℕ} (hM : M ≤ X)
    (f : ℕ × ℕ → A) :
    ∑ p ∈ box X with p.1 ≤ M, f p = ∑ m ∈ Ioc 0 M, ∑ n ∈ Ioc 0 (X / m), f (m,n) := by
  rw [sum_filter, sum_box]
  trans ∑ m ∈ Ioc 0 X, if m ≤ M then ∑ n ∈ Ioc 0 (X / m), f (m,n) else 0
  · refine sum_congr rfl fun m _ ↦ ?_
    by_cases hm : m ≤ M <;> simp [hm]
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ ↦ rfl
  ext
  simp only [mem_filter, mem_Ioc]
  omega

lemma card_box {X : ℕ} {B : ℝ}
    (hd : ∀ n : ℕ, 0 < n → n ≤ X → (n.divisors.card : ℝ) ≤ B) :
    ((box X).card : ℝ) ≤ X * B := by
  have he := sum_box X (fun _ ↦ (1 : ℝ))
  simp at he
  rw [he]
  exact sum_div_le hd

def wedge (X M δ : ℕ) : Finset (ℕ × ℕ) :=
  (box X).filter fun p ↦ p.2 + δ ≤ p.1 ∧ p.1 ≤ M

lemma wedge_sub (X M δ : ℕ) : wedge X M δ ⊆ box X := filter_subset _ _

lemma sum_wedge {A : Type*} [AddCommMonoid A] {X M : ℕ} (hM : M ≤ X) (δ : ℕ)
    (f : ℕ × ℕ → A) :
    ∑ p ∈ wedge X M δ, f p =
      ∑ m ∈ Ioc 0 M, ∑ n ∈ Ioc 0 (min (X / m) (m - δ)), f (m,n) := by
  have he : wedge X M δ =
      ((box X).filter fun p ↦ p.1 ≤ M).filter fun p ↦ p.2 + δ ≤ p.1 := by
    ext p
    simp only [wedge, mem_filter]
    tauto
  rw [he, sum_filter, sum_box_rows hM]
  refine sum_congr rfl fun m _ ↦ ?_
  simp only
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ ↦ rfl
  ext n
  simp only [mem_Ioc, mem_filter, le_min_iff]
  omega

lemma wedge_columns {X M δ S : ℕ} (hS : S ≤ X) (hX : X ≤ S ^ 2)
    (f : ℕ × ℕ → ℝ) (hf : ∀ p, 0 ≤ f p) :
    ∑ p ∈ wedge X M δ, f p ≤ ∑ n ∈ Ioc 0 S, ∑ m ∈ Ioc 0 (X / n), f (m,n) := by
  have hsub : wedge X M δ ⊆ (box X).filter (fun p ↦ p.2 ≤ S) := by
    intro p hp
    obtain ⟨hb, h, _⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨hb, ?_⟩
    apply (Nat.pow_le_pow_iff_left (show 2 ≠ 0 by decide)).mp
    rw [sq]
    exact (Nat.mul_le_mul_right p.2 (show p.2 ≤ p.1 by omega)).trans
      ((mem_box.mp hb).2.2.trans hX)
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ ↦ hf p)).trans_eq ?_
  rw [sum_filter, sum_box_swap]
  simpa only [sum_filter] using sum_box_rows hS (fun p ↦ f (p.2,p.1))

/- Short translates in the smaller variable.
The domain remains fixed. The two ends of each row give the error. -/

def term (a b : ℕ → ℂ) (z : ℂ) (p : ℕ × ℕ) :=
  a p.1 * (b p.2 * z ^ (p.1 * p.2))

def shifted (b : ℕ → ℂ) (z : ℂ) (H : ℕ) (p : ℕ × ℕ) :=
  ∑ j ∈ range H, b (p.2 + j) * z ^ (p.1 * (p.2 + j))

lemma translate_error {X M H : ℕ} (hM : M ≤ X) (δ : ℕ)
    {z : ℂ} (hz : ‖z‖ = 1) {a b : ℕ → ℂ} {B : ℝ}
    (ha : ∀ m, 0 < m → m ≤ X + H → ‖a m‖ ≤ B)
    (hb : ∀ n, 0 < n → n ≤ X + H → ‖b n‖ ≤ B)
    {j : ℕ} (hj : j < H) :
    ‖∑ p ∈ wedge X M δ, term a b z p -
      ∑ p ∈ wedge X M δ, term a b z (p.1,p.2 + j)‖ ≤ M * (2 * H * B ^ 2) := by
  rw [sum_wedge hM, sum_wedge hM, ← sum_sub_distrib]
  let g (m : ℕ) := min (X / m) (m - δ)
  have hr (m : ℕ) (hm : m ∈ Ioc 0 M) :
      ‖∑ n ∈ Ioc 0 (g m), term a b z (m,n) -
        ∑ n ∈ Ioc 0 (g m), term a b z (m,n+j)‖ ≤ 2 * H * B ^ 2 := by
    refine (shift_bound (fun n ↦ term a b z (m,n)) (g m) j (B ^ 2) ?_).trans ?_
    · intro n hn hn'
      have hle : g m ≤ X := (min_le_left _ _).trans (Nat.div_le_self _ _)
      obtain ⟨hm0, hm1⟩ := mem_Ioc.mp hm
      simp only [term, norm_mul, norm_pow, hz, one_pow, mul_one]
      rw [sq]
      have hma := ha m hm0 (by omega)
      exact mul_le_mul hma (hb n hn (by omega)) (norm_nonneg _) ((norm_nonneg _).trans hma)
    · gcongr
  simpa only [Nat.card_Ioc, Nat.sub_zero] using
    norm_sum_bound (s := Ioc 0 M) (f := fun m ↦
      ∑ n ∈ Ioc 0 (g m), term a b z (m,n) -
      ∑ n ∈ Ioc 0 (g m), term a b z (m,n+j)) hr

lemma average_error {X M H : ℕ} (hM : M ≤ X) (δ : ℕ)
    {z : ℂ} (hz : ‖z‖ = 1) {a b : ℕ → ℂ} {B : ℝ}
    (ha : ∀ m, 0 < m → m ≤ X + H → ‖a m‖ ≤ B)
    (hb : ∀ n, 0 < n → n ≤ X + H → ‖b n‖ ≤ B) :
    ‖(H : ℂ) * ∑ p ∈ wedge X M δ, term a b z p -
      ∑ p ∈ wedge X M δ, a p.1 * shifted b z H p‖ ≤ H * (M * (2 * H * B ^ 2)) := by
  have he : ∑ p ∈ wedge X M δ, a p.1 * shifted b z H p =
      ∑ j ∈ range H, ∑ p ∈ wedge X M δ, term a b z (p.1,p.2 + j) := by
    simp only [shifted, mul_sum, term]
    rw [sum_comm]
  rw [he]
  have hh := norm_sum_bound (s := range H)
    (f := fun j ↦ ∑ p ∈ wedge X M δ, term a b z p -
      ∑ p ∈ wedge X M δ, term a b z (p.1,p.2 + j))
    (fun j hj ↦ translate_error hM δ hz ha hb (mem_range.mp hj))
  simpa only [sum_sub_distrib, sum_const, nsmul_eq_mul, card_range] using hh

lemma shifted_norm (b : ℕ → ℂ) {z : ℂ} (hz : ‖z‖ = 1) (H m n : ℕ) :
    ‖shifted b z H (m,n)‖ = ‖∑ j ∈ range H, b (n+j) * (z ^ j) ^ m‖ := by
  have he : shifted b z H (m,n) =
      z ^ (m*n) * ∑ j ∈ range H, b (n+j) * (z ^ j) ^ m := by
    rw [shifted, mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [mul_add, pow_add, ← pow_mul, mul_comm j m]
    ring
  rw [he, norm_mul, norm_pow, hz, one_pow, one_mul]

lemma shifted_energy {X M δ S q H : ℕ} (hS : S ≤ X) (hX : X ≤ S ^ 2)
    {z : ℂ} (hz : ‖z‖ = 1) (hq : z ^ q = 1)
    (hq0 : 0 < q) (hsep : ∀ d, 0 < d → d ≤ H → z ^ d ≠ 1)
    {b : ℕ → ℂ} {B : ℝ}
    (hb : ∀ n, 0 < n → n ≤ X + H → ‖b n‖ ≤ B)
    (hd : ∀ n : ℕ, 0 < n → n ≤ X → (n.divisors.card : ℝ) ≤ B) :
    ∑ p ∈ wedge X M δ, ‖shifted b z H p‖ ^ 2 ≤
      (X * B + (S : ℝ) * q) * (H * B ^ 2) := by
  refine (wedge_columns hS hX (fun p ↦ ‖shifted b z H p‖ ^ 2)
    (fun _ ↦ sq_nonneg _)).trans ?_
  calc
    _ ≤ ∑ n ∈ Ioc 0 S, (((X / n : ℕ) : ℝ) + q) * (H * B ^ 2) := by
      refine sum_le_sum fun n hn ↦ ?_
      simp only [shifted_norm b hz]
      refine short_energy hz hq hq0 hsep (fun j ↦ b (n+j)) ?_ _
      intro j hj
      obtain ⟨hn0,hn1⟩ := mem_Ioc.mp hn
      have := mem_range.mp hj
      exact hb _ (by omega) (by omega)
    _ ≤ _ := by
      rw [← sum_mul, sum_add_distrib, sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right (add_le_add_left ?_ _) (by positivity)
      exact (sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc le_rfl hS)
        (fun i _ _ ↦ Nat.cast_nonneg _)).trans (sum_div_le hd)

lemma weighted_square {ι : Type*} {s : Finset ι} {a : ι → ℂ} (f : ι → ℂ) {B : ℝ}
    (ha : ∀ i ∈ s, ‖a i‖ ≤ B) :
    ‖∑ i ∈ s, a i * f i‖ ^ 2 ≤ (s.card * B ^ 2) * ∑ i ∈ s, ‖f i‖ ^ 2 := by
  have hu : ‖∑ i ∈ s, a i * f i‖ ≤ ∑ i ∈ s, B * ‖f i‖ := by
    refine norm_sum_le_of_le _ fun i hi ↦ ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (ha i hi) (norm_nonneg _)
  refine (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans ?_
  simpa only [sum_const, nsmul_eq_mul] using
    sum_mul_sq_le_sq_mul_sq s (fun _ ↦ B) (fun i ↦ ‖f i‖)

lemma average_square {X M δ S q H : ℕ} (hS : S ≤ X) (hX : X ≤ S ^ 2)
    {z : ℂ} (hz : ‖z‖ = 1) (hq : z ^ q = 1)
    (hq0 : 0 < q) (hsep : ∀ d, 0 < d → d ≤ H → z ^ d ≠ 1)
    {a b : ℕ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (ha : ∀ m, 0 < m → m ≤ X + H → ‖a m‖ ≤ B)
    (hb : ∀ n, 0 < n → n ≤ X + H → ‖b n‖ ≤ B)
    (hd : ∀ n : ℕ, 0 < n → n ≤ X → (n.divisors.card : ℝ) ≤ B) :
    ‖∑ p ∈ wedge X M δ, a p.1 * shifted b z H p‖ ^ 2 ≤
      (X * B * B ^ 2) * ((X * B + (S : ℝ) * q) * (H * B ^ 2)) := by
  refine (weighted_square (s := wedge X M δ) (a := fun p ↦ a p.1) (shifted b z H)
    (B := B) ?_).trans ?_
  · intro p hp
    obtain ⟨hm,hn,hp'⟩ := mem_box.mp (wedge_sub _ _ _ hp)
    exact ha _ hm (((Nat.le_mul_of_pos_right p.1 hn).trans hp').trans (by omega))
  · have hc : ((wedge X M δ).card : ℝ) ≤ X * B :=
      (Nat.cast_le.mpr (card_le_card (wedge_sub _ _ _))).trans (card_box hd)
    exact mul_le_mul (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
      (shifted_energy hS hX hz hq hq0 hsep hb hd) (sum_nonneg fun _ _ ↦ sq_nonneg _)
      (by positivity)

/- The rational approximation will have denominator between t^100 and t^101.
We sum to t^180 and apply the preceding bounds with H = t^24. -/

structure Sizes (t : ℕ) : Prop where
  large : 2 ≤ t
  small : ∀ n : ℕ, 0 < n → n ≤ t ^ 181 → n.divisors.card ≤ t ∧ Real.log n ≤ t

structure Phase (t q : ℕ) (z : ℂ) : Prop extends Sizes t where
  pos : 0 < q
  upper : q ≤ t ^ 101
  unit : ‖z‖ = 1
  period : z ^ q = 1
  sep : ∀ d, 0 < d → d ≤ t ^ 60 → z ^ d ≠ 1

variable {t q : ℕ} {z : ℂ}

lemma Sizes.posT (h : Sizes t) : 0 < t := lt_of_lt_of_le (by decide) h.large

lemma Sizes.one (h : Sizes t) : (1 : ℝ) ≤ t := by exact_mod_cast h.posT

lemma Sizes.pow (h : Sizes t) {i j : ℕ} (hij : i ≤ j) : t ^ i ≤ t ^ j :=
  Nat.pow_le_pow_right h.posT hij

lemma Sizes.scale (h : Sizes t) {i j : ℕ} (hij : i ≤ j) :
    (t : ℝ) ^ i ≤ (t : ℝ) ^ j := pow_le_pow_right₀ h.one hij

lemma Sizes.pad (h : Sizes t) : t ^ 180 + t ^ 24 ≤ t ^ 181 := by
  calc
    _ ≤ t ^ 180 + t ^ 180 := Nat.add_le_add_left (h.pow (by decide)) _
    _ = 2 * t ^ 180 := (two_mul _).symm
    _ ≤ t * t ^ 180 := Nat.mul_le_mul_right _ h.large
    _ = _ := (pow_succ' _ 180).symm

lemma Sizes.divs (h : Sizes t) (n : ℕ) (hn : 0 < n) (hu : n ≤ t ^ 180) :
    (n.divisors.card : ℝ) ≤ t :=
  Nat.cast_le.mpr (h.small n hn (hu.trans (h.pow (by decide)))).1

lemma Phase.wedge_average (h : Phase t q z) (δ : ℕ) {a b : ℕ → ℂ}
    (ha : ∀ m, 0 < m → m ≤ t ^ 180 + t ^ 24 → ‖a m‖ ≤ t)
    (hb : ∀ n, 0 < n → n ≤ t ^ 180 + t ^ 24 → ‖b n‖ ≤ t) :
    ‖∑ p ∈ wedge (t ^ 180) (t ^ 150) δ, a p.1 * shifted b z (t ^ 24) p‖ ≤
      2 * (t : ℝ) ^ 200 := by
  have hX : t ^ 180 ≤ (t ^ 90) ^ 2 := by rw [← pow_mul]
  have hsep := fun d hd (hu : d ≤ t ^ 24) ↦ h.sep d hd (hu.trans (h.pow (by decide)))
  apply le_of_sq_le_sq _ (by positivity)
  refine (average_square (h.pow (by decide : 90 ≤ 180)) hX h.unit h.period h.pos hsep
    (Nat.cast_nonneg t) ha hb h.divs).trans ?_
  push_cast
  have hq : (q : ℝ) ≤ (t : ℝ) ^ 101 := by exact_mod_cast h.upper
  have h1 : (t : ℝ) ^ 180 * t + (t : ℝ) ^ 90 * q ≤ 2 * (t : ℝ) ^ 191 := by
    rw [← pow_succ, two_mul]
    refine add_le_add (h.scale (by decide)) ?_
    exact (mul_le_mul_of_nonneg_left hq (pow_nonneg (Nat.cast_nonneg t) 90 : (0 : ℝ) ≤ (t : ℝ) ^ 90)).trans_eq
      (by ring)
  calc
    _ ≤ ((t : ℝ) ^ 180 * t * (t : ℝ) ^ 2) *
        ((2 * (t : ℝ) ^ 191) * ((t : ℝ) ^ 24 * (t : ℝ) ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg
        (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)) (sq_nonneg _))
      exact mul_le_mul_of_nonneg_right h1
        (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (sq_nonneg _))
    _ = 2 * (t : ℝ) ^ 400 := by ring
    _ ≤ 4 * (t : ℝ) ^ 400 := mul_le_mul_of_nonneg_right (by norm_num)
      (pow_nonneg (Nat.cast_nonneg _) _)
    _ = _ := by ring

lemma Phase.wedge_bound (h : Phase t q z) (δ : ℕ) {a b : ℕ → ℂ}
    (ha : ∀ m, 0 < m → m ≤ t ^ 180 + t ^ 24 → ‖a m‖ ≤ t)
    (hb : ∀ n, 0 < n → n ≤ t ^ 180 + t ^ 24 → ‖b n‖ ≤ t) :
    ‖∑ p ∈ wedge (t ^ 180) (t ^ 150) δ, term a b z p‖ ≤ 4 * (t : ℝ) ^ 176 := by
  have ht : (0 : ℝ) < t := Nat.cast_pos.mpr h.posT
  have he := average_error (h.pow (by decide : 150 ≤ 180)) δ h.unit ha hb
  have hu := h.wedge_average δ ha hb
  have hbnd := (norm_sub_norm_le _ _).trans he
  rw [norm_mul, Complex.norm_natCast] at hbnd
  push_cast at hbnd
  apply (mul_le_mul_iff_right₀ (pow_pos ht 24)).mp
  calc
    _ ≤ 2 * (t : ℝ) ^ 200 + 2 * (t : ℝ) ^ 200 := by
      refine (sub_le_iff_le_add.mp hbnd).trans (add_le_add ?_ hu)
      exact le_of_eq (by ring)
    _ = _ := by ring

lemma sum_wedge_full {X M U : ℕ} (hU : 0 < U) (hX : X ≤ M * U)
    (δ : ℕ) (a : ℕ → ℂ) {b : ℕ → ℂ} (hb : ∀ n ≤ U, b n = 0) (z : ℂ) :
    ∑ p ∈ wedge X M δ, term a b z p =
      ∑ p ∈ box X with p.2 + δ ≤ p.1, term a b z p := by
  apply sum_subset
  · intro p hp
    obtain ⟨h, h', _⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨h, h'⟩
  · intro p hp hn
    obtain ⟨h, h'⟩ := mem_filter.mp hp
    have hu : p.2 ≤ U := by
      by_contra! he
      have hmul := (Nat.mul_le_mul_left p.1 he.le).trans ((mem_box.mp h).2.2.trans hX)
      exact hn (mem_filter.mpr ⟨h, h', Nat.le_of_mul_le_mul_right hmul hU⟩)
    simp only [term, hb _ hu, zero_mul, mul_zero]

lemma split_box (X : ℕ) (a b : ℕ → ℂ) (z : ℂ) :
    ∑ p ∈ box X, term a b z p =
      ∑ p ∈ box X with p.2 + 0 ≤ p.1, term a b z p +
      ∑ p ∈ box X with p.2 + 1 ≤ p.1, term b a z p := by
  rw [← sum_filter_add_sum_filter_not (box X) (fun p ↦ p.2 + 0 ≤ p.1)]
  congr 1
  rw [sum_filter, sum_box_swap, sum_filter]
  refine sum_congr rfl fun p _ ↦ ?_
  simp only [Nat.add_zero, not_le, Nat.succ_le_iff, Nat.add_one, term, mul_comm,
    mul_left_comm]

lemma Phase.bilinear (h : Phase t q z) {a b : ℕ → ℂ}
    (ha : ∀ m, 0 < m → m ≤ t ^ 180 + t ^ 24 → ‖a m‖ ≤ t)
    (hb : ∀ n, 0 < n → n ≤ t ^ 180 + t ^ 24 → ‖b n‖ ≤ t)
    (ha0 : ∀ m ≤ t ^ 30, a m = 0) (hb0 : ∀ n ≤ t ^ 30, b n = 0) :
    ‖∑ p ∈ box (t ^ 180), term a b z p‖ ≤ 8 * (t : ℝ) ^ 176 := by
  have hU : 0 < t ^ 30 := pow_pos h.posT _
  have hX : t ^ 180 ≤ t ^ 150 * t ^ 30 := by rw [← pow_add]
  rw [split_box, ← sum_wedge_full hU hX 0 a hb0 z, ← sum_wedge_full hU hX 1 b ha0 z]
  exact (norm_add_le _ _).trans ((add_le_add (h.wedge_bound 0 ha hb)
    (h.wedge_bound 1 hb ha)).trans_eq (by ring))

/- Vaughan's decomposition in the Dirichlet convolution ring. -/

open ArithmeticFunction
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius

def low (U : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n ↦ if n ≤ U then f n else 0, by simp⟩

lemma low_apply (U : ℕ) (f : ArithmeticFunction ℝ) (n : ℕ) :
    low U f n = if n ≤ U then f n else 0 := rfl

lemma af_sub (f g : ArithmeticFunction ℝ) (n : ℕ) :
    (f - g) n = f n - g n := by
  rw [sub_eq_add_neg, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply, sub_eq_add_neg]

lemma high_apply (U : ℕ) (f : ArithmeticFunction ℝ) (n : ℕ) :
    (f - low U f) n = if n ≤ U then 0 else f n := by
  rw [af_sub, low_apply]
  split <;> simp

lemma vaughan (U : ℕ) :
    Λ = low U Λ + low U μ * ArithmeticFunction.log -
      (low U Λ * low U μ) * ζ +
      (((μ : ArithmeticFunction ℝ) - low U μ) * ζ) * (Λ - low U Λ) := by
  rw [sub_mul, coe_moebius_mul_coe_zeta, ← vonMangoldt_mul_zeta]
  ring

def twist (X : ℕ) (z : ℂ) (f : ArithmeticFunction ℝ) :=
  ∑ n ∈ Ioc 0 X, (f n : ℂ) * z ^ n

lemma twist_add (X : ℕ) (z : ℂ) (f g : ArithmeticFunction ℝ) :
    twist X z (f + g) = twist X z f + twist X z g := by
  simp only [twist, ArithmeticFunction.add_apply, Complex.ofReal_add, add_mul, sum_add_distrib]

lemma twist_sub (X : ℕ) (z : ℂ) (f g : ArithmeticFunction ℝ) :
    twist X z (f - g) = twist X z f - twist X z g := by
  simp only [twist, af_sub, Complex.ofReal_sub, sub_mul, sum_sub_distrib]

lemma twist_mul (X : ℕ) (z : ℂ) (f g : ArithmeticFunction ℝ) :
    twist X z (f * g) =
      ∑ p ∈ box X, term (fun i ↦ (f i : ℂ)) (fun j ↦ (g j : ℂ)) z p := by
  let G := term (fun i ↦ (f i : ℂ)) (fun j ↦ (g j : ℂ)) z
  trans ∑ n ∈ Ioc 0 X, ∑ p ∈ n.divisorsAntidiagonal, G p
  · refine sum_congr rfl fun n _ ↦ ?_
    rw [ArithmeticFunction.mul_apply, Complex.ofReal_sum, sum_mul]
    refine sum_congr rfl fun p hp ↦ ?_
    have he := (Nat.mem_divisorsAntidiagonal.mp hp).1
    simp only [G, term, he, Complex.ofReal_mul, mul_assoc]
  · trans ∑ n ∈ Ioc 0 X, ∑ p ∈ Ioc 0 X ×ˢ Ioc 0 X with p.1 * p.2 = n, G p
    · refine sum_congr rfl fun n hn ↦ ?_
      rw [Nat.divisorsAntidiagonal_eq_prod_filter_of_le (mem_Ioc.mp hn).1.ne'
        (mem_Ioc.mp hn).2]
    · change _ = ∑ p ∈ box X, G p
      simp only [box, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun p hp ↦ ?_
      obtain ⟨hm,hn⟩ := mem_product.mp hp
      have hpos := Nat.mul_pos (mem_Ioc.mp hm).1 (mem_Ioc.mp hn).1
      simp [hpos]

lemma twist_rows {X U : ℕ} (hu : U ≤ X) (z : ℂ) (f g : ArithmeticFunction ℝ)
    (hf : ∀ n, U < n → f n = 0) :
    twist X z (f * g) = ∑ m ∈ Ioc 0 U,
      (f m : ℂ) * ∑ n ∈ Ioc 0 (X / m), (g n : ℂ) * (z ^ m) ^ n := by
  rw [twist_mul, sum_box]
  symm
  simp only [term, mul_sum, pow_mul]
  apply sum_subset (Ioc_subset_Ioc le_rfl hu)
  intro m hm hmu
  have hgt : U < m := by simp only [mem_Ioc] at hm hmu; omega
  simp [hf _ hgt]

lemma abs_mu (n : ℕ) : |((μ : ArithmeticFunction ℝ) n)| ≤ 1 := by
  rw [intCoe_apply, ← Int.cast_abs]
  exact_mod_cast (abs_moebius_le_one (n := n))

lemma abs_low_mu (U n : ℕ) : |low U μ n| ≤ 1 := by
  rw [low_apply]
  split
  · exact abs_mu _
  · simp

lemma abs_low_lambda (U n : ℕ) : |low U Λ n| ≤ Λ n := by
  rw [low_apply]
  split
  · exact (abs_of_nonneg vonMangoldt_nonneg).le
  · rw [abs_zero]
    exact vonMangoldt_nonneg

lemma abs_short_coeff (U n : ℕ) : |(low U Λ * low U μ) n| ≤ Real.log n := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
    (fun i j ↦ low U Λ i * low U μ j), ← vonMangoldt_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul]
  exact (mul_le_mul (abs_low_lambda U i) (abs_low_mu U (n / i))
    (abs_nonneg _) vonMangoldt_nonneg).trans_eq (mul_one _)

lemma short_support {U n : ℕ} (hn : U * U < n) : (low U Λ * low U μ) n = 0 := by
  rw [ArithmeticFunction.mul_apply]
  refine sum_eq_zero fun p hp ↦ ?_
  have he := (Nat.mem_divisorsAntidiagonal.mp hp).1
  by_cases h : p.1 ≤ U
  · have h' : ¬p.2 ≤ U := fun hu ↦ hn.not_ge (he ▸ Nat.mul_le_mul h hu)
    rw [low_apply U _ p.2, if_neg h', mul_zero]
  · rw [low_apply U _ p.1, if_neg h, zero_mul]

lemma abs_long_coeff (U n : ℕ) :
    |((((μ : ArithmeticFunction ℝ) - low U μ) * ζ) n)| ≤ n.divisors.card := by
  rw [coe_mul_zeta_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h (i : ℕ) (_ : i ∈ n.divisors) :
      |((μ : ArithmeticFunction ℝ) - low U μ) i| ≤ 1 := by
    rw [high_apply]
    split
    · simp
    · exact abs_mu i
  simpa using sum_le_sum h

lemma long_support {U n : ℕ} (hn : n ≤ U) :
    (((μ : ArithmeticFunction ℝ) - low U μ) * ζ) n = 0 := by
  rw [coe_mul_zeta_apply]
  refine sum_eq_zero fun i hi ↦ ?_
  rw [high_apply, if_pos ((Nat.divisor_le hi).trans hn)]

lemma Phase.long_twist (h : Phase t q z) :
    ‖twist (t ^ 180) z ((((μ : ArithmeticFunction ℝ) - low (t ^ 30) μ) * ζ) *
      (Λ - low (t ^ 30) Λ))‖ ≤ 8 * (t : ℝ) ^ 176 := by
  rw [twist_mul]
  apply h.bilinear
  · intro m hm hu
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (abs_long_coeff _ _).trans (Nat.cast_le.mpr (h.small _ hm (hu.trans h.pad)).1)
  · intro n hn hu
    rw [Complex.norm_real, Real.norm_eq_abs, high_apply]
    split
    · simp
    · rw [abs_of_nonneg vonMangoldt_nonneg]
      exact vonMangoldt_le_log.trans (h.small _ hn (hu.trans h.pad)).2
  · intro m hm
    rw [long_support hm, Complex.ofReal_zero]
  · intro n hn
    rw [high_apply, if_pos hn, Complex.ofReal_zero]

lemma Sizes.log_le (h : Sizes t) (n : ℕ) (hn : n ≤ t ^ 180) : Real.log n ≤ t := by
  rcases Nat.eq_zero_or_pos n with he|he
  · simp [he]
  exact (h.small _ he (hn.trans (h.pow (by decide)))).2

lemma Phase.initial_twist (h : Phase t q z) :
    ‖twist (t ^ 180) z (low (t ^ 30) Λ)‖ ≤ (t : ℝ) ^ 176 := by
  have he : twist (t ^ 180) z (low (t ^ 30) Λ) =
      ∑ n ∈ Ioc 0 (t ^ 30), (Λ n : ℂ) * z ^ n := by
    unfold twist
    simp only [low_apply, apply_ite Complex.ofReal, Complex.ofReal_zero, ite_mul, zero_mul]
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ ↦ rfl
    have := h.pow (by decide : 30 ≤ 180)
    ext n
    simp only [mem_filter, mem_Ioc]
    omega
  rw [he]
  have hs (n : ℕ) (hn : n ∈ Ioc 0 (t ^ 30)) :
      ‖(Λ n : ℂ) * z ^ n‖ ≤ (t : ℝ) := by
    rw [norm_mul, norm_pow, h.unit, one_pow, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
    exact vonMangoldt_le_log.trans (h.log_le n ((mem_Ioc.mp hn).2.trans (h.pow (by decide))))
  refine (norm_sum_bound hs).trans ?_
  rw [Nat.card_Ioc, Nat.sub_zero, Nat.cast_pow, ← pow_succ]
  exact h.scale (by decide)

lemma Phase.short_twist (h : Phase t q z) {f g : ArithmeticFunction ℝ}
    (h0 : ∀ m, t ^ 60 < m → f m = 0)
    (hf : ∀ m, m ≤ t ^ 60 → |f m| ≤ t)
    (hg : ∀ w : ℂ, ‖w‖ = 1 → w ≠ 1 → w ^ q = 1 → ∀ N ≤ t ^ 180,
      ‖∑ n ∈ Ioc 0 N, (g n : ℂ) * w ^ n‖ ≤ 2 * (t : ℝ) * q) :
    ‖twist (t ^ 180) z (f * g)‖ ≤ 2 * (t : ℝ) ^ 176 := by
  rw [twist_rows (h.pow (by decide : 60 ≤ 180)) z f g h0]
  have hs (m : ℕ) (hm : m ∈ Ioc 0 (t ^ 60)) :
      ‖(f m : ℂ) * ∑ n ∈ Ioc 0 (t ^ 180 / m), (g n : ℂ) * (z ^ m) ^ n‖ ≤
        (t : ℝ) * (2 * t * q) := by
    obtain ⟨hm0, hm1⟩ := mem_Ioc.mp hm
    have hu : ‖z ^ m‖ = 1 := by rw [norm_pow, h.unit, one_pow]
    have hp : (z ^ m) ^ q = 1 := by rw [← pow_mul, mul_comm, pow_mul, h.period, one_pow]
    rw [norm_mul]
    refine mul_le_mul ?_ (hg _ hu (h.sep _ hm0 hm1) hp _ (Nat.div_le_self _ _))
      (norm_nonneg _) (Nat.cast_nonneg _)
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hf _ hm1
  refine (norm_sum_bound hs).trans ?_
  rw [Nat.card_Ioc, Nat.sub_zero, Nat.cast_pow]
  have hq : (q : ℝ) ≤ (t : ℝ) ^ 101 := by exact_mod_cast h.upper
  calc
    _ = 2 * (t : ℝ) ^ 62 * q := by ring
    _ ≤ 2 * (t : ℝ) ^ 62 * (t : ℝ) ^ 101 :=
      mul_le_mul_of_nonneg_left hq (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) _))
    _ = 2 * (t : ℝ) ^ 163 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.scale (by decide)) (by norm_num)

lemma Phase.log_twist (h : Phase t q z) :
    ‖twist (t ^ 180) z (low (t ^ 30) μ * ArithmeticFunction.log)‖ ≤
      2 * (t : ℝ) ^ 176 := by
  apply h.short_twist
  · intro m hm
    rw [low_apply, if_neg (not_le.mpr ((h.pow (by decide : 30 ≤ 60)).trans_lt hm))]
  · intro m _
    exact (abs_low_mu _ _).trans h.one
  · intro w hw hn hp N hN
    simp only [log_apply]
    exact (geom_log_bound hw hn hp h.pos N).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (h.log_le _ hN) (by norm_num)) (Nat.cast_nonneg q))

lemma Phase.zeta_twist (h : Phase t q z) :
    ‖twist (t ^ 180) z ((low (t ^ 30) Λ * low (t ^ 30) μ) * ζ)‖ ≤
      2 * (t : ℝ) ^ 176 := by
  apply h.short_twist
  · intro m hm
    exact short_support (by rw [← pow_add]; exact hm)
  · intro m hm
    exact (abs_short_coeff _ _).trans (h.log_le _ (hm.trans (h.pow (by decide))))
  · intro w hw hn hp N _
    have he : ∑ n ∈ Ioc 0 N, (((ζ : ArithmeticFunction ℝ) n : ℝ) : ℂ) * w ^ n =
        ∑ n ∈ Ioc 0 N, w ^ n := by
      refine sum_congr rfl fun n hmem ↦ ?_
      rw [natCoe_apply, zeta_apply_ne (mem_Ioc.mp hmem).1.ne', Nat.cast_one,
        Complex.ofReal_one, one_mul]
    rw [he]
    refine (geom_bound hw hn hp h.pos N).trans ?_
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith [h.one])

lemma Phase.mangoldt (h : Phase t q z) :
    ‖twist (t ^ 180) z Λ‖ ≤ 13 * (t : ℝ) ^ 176 := by
  rw [vaughan (t ^ 30), twist_add, twist_sub, twist_add]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((norm_sub_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add h.initial_twist h.log_twist)) h.zeta_twist))
    h.long_twist).trans_eq ?_
  ring

/- Passing from prime powers to primes greater than t. -/

def primes (t : ℕ) := (Ioc 0 (t ^ 180)).filter fun p ↦ p.Prime ∧ t < p

def rest (t : ℕ) := (Ioc 0 (t ^ 180)).filter fun p ↦ ¬ (p.Prime ∧ t < p)

lemma partition_sum {A : Type*} [AddCommMonoid A] (t : ℕ) (f : ℕ → A) :
    ∑ p ∈ primes t, f p + ∑ p ∈ rest t, f p = ∑ n ∈ Ioc 0 (t ^ 180), f n :=
  sum_filter_add_sum_filter_not _ _ _

lemma Sizes.powers (h : Sizes t) :
    ∑ n ∈ Ioc 0 (t ^ 180) with ¬n.Prime, Λ n ≤ 2 * (t : ℝ) ^ 176 := by
  have hx : (1 : ℝ) ≤ (↑(t ^ 180 : ℕ) : ℝ) :=
    Nat.one_le_cast.mpr (pow_pos h.posT _)
  have he := Chebyshev.psi_sub_theta_le hx
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast] at he
  refine he.trans ?_
  have hl := h.log_le (t ^ 180) le_rfl
  have hs : Real.sqrt (↑(t ^ 180 : ℕ)) = (t : ℝ) ^ 90 := by
    rw [Nat.cast_pow, show 180 = 90 * 2 from rfl, pow_mul, Real.sqrt_sq
      (pow_nonneg (Nat.cast_nonneg t) _)]
  rw [hs]
  calc
    _ ≤ 2 * (t : ℝ) ^ 90 * t :=
      mul_le_mul_of_nonneg_left hl (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) _))
    _ = 2 * (t : ℝ) ^ 91 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.scale (by decide)) (by norm_num)

lemma Sizes.rest_bound (h : Sizes t) : ∑ p ∈ rest t, Λ p ≤ 3 * (t : ℝ) ^ 176 := by
  have ht : t ≤ t ^ 180 := by simpa using h.pow (by decide : 1 ≤ 180)
  have hb : ∑ n ∈ Ioc 0 t, Λ n ≤ (t : ℝ) ^ 176 := by
    calc
      _ ≤ ∑ _n ∈ Ioc 0 t, (t : ℝ) := sum_le_sum fun n hn ↦
        vonMangoldt_le_log.trans (h.log_le n ((mem_Ioc.mp hn).2.trans ht))
      _ = (t : ℝ) ^ 2 := by simp [sq]
      _ ≤ _ := h.scale (by decide)
  rw [← sum_filter_add_sum_filter_not (rest t) Nat.Prime]
  have h1 : (rest t).filter Nat.Prime ⊆ Ioc 0 t := by
    intro p hp
    obtain ⟨hr, hpr⟩ := mem_filter.mp hp
    obtain ⟨hm, hnot⟩ := mem_filter.mp hr
    exact mem_Ioc.mpr ⟨(mem_Ioc.mp hm).1, le_of_not_gt fun hp' ↦ hnot ⟨hpr,hp'⟩⟩
  have h2 : (rest t).filter (fun p ↦ ¬p.Prime) ⊆
      (Ioc 0 (t ^ 180)).filter (fun p ↦ ¬p.Prime) :=
    filter_subset_filter _ (filter_subset _ _)
  have hnon (n : ℕ) : 0 ≤ Λ n := vonMangoldt_nonneg
  refine (add_le_add ((sum_le_sum_of_subset_of_nonneg h1
    (fun n _ _ ↦ hnon n)).trans hb) ((sum_le_sum_of_subset_of_nonneg h2
    (fun n _ _ ↦ hnon n)).trans h.powers)).trans_eq ?_
  ring

lemma Sizes.mass (h : Sizes t) :
    (t : ℝ) ^ 180 / 4 ≤ ∑ p ∈ primes t, Λ p := by
  have hp := Chebyshev.psi_ge (t ^ 180)
  rw [Chebyshev.psi, Nat.floor_natCast, ← partition_sum t] at hp
  have hpad : t ^ 180 + 1 ≤ t ^ 181 :=
    (Nat.add_le_add_left (show 1 ≤ t ^ 24 from pow_pos h.posT _) _).trans h.pad
  have hl := (h.small _ (by omega) hpad).2
  rw [Nat.cast_add, Nat.cast_one] at hl
  have hx : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hx' := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) (t ^ 180))
  have ht : (t : ℝ) ≤ (t : ℝ) ^ 176 := by simpa using h.scale (by decide : 1 ≤ 176)
  have ht2 : (2 : ℝ) ≤ t := by exact_mod_cast h.large
  have ht4 : (16 : ℝ) * (t : ℝ) ^ 176 ≤ (t : ℝ) ^ 180 := by
    have he : (2 : ℝ) ^ 4 ≤ (t : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) ht2 _
    norm_num at he
    exact (mul_le_mul_of_nonneg_right he (pow_nonneg (Nat.cast_nonneg t) 176)).trans_eq
      (by ring)
  rw [Nat.cast_pow] at hp hl hx'
  linarith only [hp, hl, hx', ht, ht4, h.rest_bound]

lemma Phase.prime_twist (h : Phase t q z) :
    ‖∑ p ∈ primes t, (Λ p : ℂ) * z ^ p‖ ≤ 16 * (t : ℝ) ^ 176 := by
  have hm := h.mangoldt
  rw [twist, ← partition_sum] at hm
  have hr : ‖∑ p ∈ rest t, (Λ p : ℂ) * z ^ p‖ ≤ 3 * (t : ℝ) ^ 176 := by
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul, norm_pow, h.unit, one_pow, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
    exact h.rest_bound
  have hh := (norm_sub_le _ _).trans (add_le_add hm hr)
  rw [add_sub_cancel_right] at hh
  exact hh.trans_eq (by ring)

/- A finite Fourier test. Subtract the K diagonal terms from the
squared geometric sum, and use the preceding estimate on each pair. -/

def kernel (K : ℕ) (w : ℂ) : ℝ := ‖∑ i ∈ range K, w ^ i‖ ^ 2

def off (w : ℂ) (i j : ℕ) : ℂ := w ^ i * conj (w ^ j) - if i = j then 1 else 0

lemma kernel_expand (K : ℕ) (w : ℂ) :
    ((kernel K w - K : ℝ) : ℂ) = ∑ i ∈ range K, ∑ j ∈ range K, off w i j := by
  rw [Complex.ofReal_sub, Complex.ofReal_natCast, kernel, sq_expansion]
  simp only [off, sum_sub_distrib]
  congr 1
  have he : ∑ i ∈ range K, ∑ j ∈ range K, (if i = j then (1 : ℂ) else 0) =
      ∑ _i ∈ range K, (1 : ℂ) := by
    refine sum_congr rfl fun i hi ↦ ?_
    simp [hi]
  rw [he]
  simp

lemma off_swap (w : ℂ) (i j : ℕ) : conj (off w i j) = off w j i := by
  by_cases h : i = j
  · subst i
    simp [off, mul_comm]
  · simp [off, h, Ne.symm h, mul_comm]

lemma kernel_pairs (K : ℕ) (s : Finset ℕ) (w : ℕ → ℂ) :
    ((∑ p ∈ s, Λ p * (kernel K (w p) - K) : ℝ) : ℂ) =
      ∑ i ∈ range K, ∑ j ∈ range K, ∑ p ∈ s, (Λ p : ℂ) * off (w p) i j := by
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, kernel_expand, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ ↦ ?_
  rw [sum_comm]

lemma off_bound {K : ℕ} {s : Finset ℕ} {w : ℕ → ℂ} {E : ℝ} (he : 0 ≤ E)
    (hw : ∀ p, ‖w p‖ = 1)
    (hm : ∀ k, 0 < k → k ≤ K → ‖∑ p ∈ s, (Λ p : ℂ) * w p ^ k‖ ≤ E)
    (i j : ℕ) (hi : i < K) (hj : j < K) :
    ‖∑ p ∈ s, (Λ p : ℂ) * off (w p) i j‖ ≤ E := by
  have aux (u v : ℕ) (hu : u < K) (hv : v < u) :
      ‖∑ p ∈ s, (Λ p : ℂ) * off (w p) u v‖ ≤ E := by
    have hcross (p : ℕ) : off (w p) u v = w p ^ (u-v) := by
      rw [off, if_neg hv.ne', sub_zero, cross_pow (hw p) hv.le]
    simp only [hcross]
    exact hm _ (by omega) (by omega)
  rcases lt_trichotomy i j with h|h|h
  · rw [← Complex.norm_conj]
    simp only [map_sum, map_mul, Complex.conj_ofReal, off_swap]
    exact aux j i hj h
  · subst j
    simpa only [off, if_true, pow_unit_conj (hw _), sub_self, mul_zero,
      sum_const_zero, norm_zero] using he
  · exact aux i j hi h

lemma kernel_error {K : ℕ} {s : Finset ℕ} {w : ℕ → ℂ} {E : ℝ} (he : 0 ≤ E)
    (hw : ∀ p, ‖w p‖ = 1)
    (hm : ∀ k, 0 < k → k ≤ K → ‖∑ p ∈ s, (Λ p : ℂ) * w p ^ k‖ ≤ E) :
    |∑ p ∈ s, Λ p * (kernel K (w p) - K)| ≤ K * ((K : ℝ) * E) := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, kernel_pairs]
  have hr (i : ℕ) (hi : i ∈ range K) :
      ‖∑ j ∈ range K, ∑ p ∈ s, (Λ p : ℂ) * off (w p) i j‖ ≤ (K : ℝ) * E := by
    simpa only [card_range] using norm_sum_bound (s := range K)
      (f := fun j ↦ ∑ p ∈ s, (Λ p : ℂ) * off (w p) i j)
      (fun j hj ↦ off_bound he hw hm i j (mem_range.mp hi) (mem_range.mp hj))
  simpa only [card_range] using norm_sum_bound hr

lemma kernel_hit {K : ℕ} {s : Finset ℕ} {w : ℕ → ℂ} {E : ℝ} (he : 0 ≤ E)
    (hw : ∀ p, ‖w p‖ = 1)
    (hm : ∀ k, 0 < k → k ≤ K → ‖∑ p ∈ s, (Λ p : ℂ) * w p ^ k‖ ≤ E)
    (hl : K * ((K : ℝ) * E) < ∑ p ∈ s, Λ p) :
    ∃ p ∈ s, (K : ℝ) - 1 < kernel K (w p) := by
  by_contra! hh
  have hu : ∑ p ∈ s, Λ p * (kernel K (w p) - K) ≤ -(∑ p ∈ s, Λ p) := by
    rw [← sum_neg_distrib]
    refine sum_le_sum fun p hp ↦ ?_
    have hle : kernel K (w p) - K ≤ -1 := by linarith [hh p hp]
    simpa using mul_le_mul_of_nonneg_left hle (vonMangoldt_nonneg (n := p))
  have he' := (abs_le.mp (kernel_error he hw hm)).1
  linarith only [he', hl, hu]

lemma Sizes.enough (h : Sizes t) {K : ℕ} (ht : 64 * K ^ 2 < t) :
    K * ((K : ℝ) * (16 * (t : ℝ) ^ 176)) < ∑ p ∈ primes t, Λ p := by
  have hk : 64 * (K : ℝ) ^ 2 < (t : ℝ) := by exact_mod_cast ht
  have hl : 64 * (K : ℝ) ^ 2 < (t : ℝ) ^ 4 :=
    hk.trans_le (by simpa using h.scale (by decide : 1 ≤ 4))
  apply lt_of_lt_of_le _ h.mass
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
  calc
    _ = 64 * (K : ℝ) ^ 2 * (t : ℝ) ^ 176 := by ring
    _ < (t : ℝ) ^ 4 * (t : ℝ) ^ 176 :=
      mul_lt_mul_of_pos_right hl (pow_pos (Nat.cast_pos.mpr h.posT) _)
    _ = _ := by ring

lemma Sizes.hit (h : Sizes t) {K : ℕ} (ht : 64 * K ^ 2 < t)
    {c : ℂ} (hc : ‖c‖ = 1) (hz : ‖z‖ = 1)
    (hp : ∀ k, 0 < k → k ≤ K → Phase t q (z ^ k)) :
    ∃ p ∈ primes t, (K : ℝ) - 1 < kernel K (c * z ^ p) := by
  apply kernel_hit (E := 16 * (t : ℝ) ^ 176) (w := fun p ↦ c * z ^ p)
    (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) _)) _ _ (h.enough ht)
  · intro p
    rw [norm_mul, hc, norm_pow, hz, one_pow, one_mul]
  · intro k hk hk'
    have he : ∑ p ∈ primes t, (Λ p : ℂ) * (c * z ^ p) ^ k =
        c ^ k * ∑ p ∈ primes t, (Λ p : ℂ) * (z ^ k) ^ p := by
      rw [mul_sum]
      refine sum_congr rfl fun p _ ↦ ?_
      rw [mul_pow, ← pow_mul, mul_comm p k, pow_mul, mul_left_comm]
    rw [he, norm_mul, norm_pow, hc, one_pow, one_mul]
    exact (hp k hk hk').prime_twist

/- Exponential parametrization. Jordan's inequality converts a large
geometric sum into a small distance to an integer. -/

def rot (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

lemma rot_unit (x : ℝ) : ‖rot x‖ = 1 := by
  have he : rot x = Complex.exp ((↑(2 * Real.pi * x) : ℂ) * Complex.I) := by
    unfold rot
    push_cast
    congr 1
    ring
  rw [he, Complex.norm_exp_ofReal_mul_I]

lemma rot_add (x y : ℝ) : rot (x + y) = rot x * rot y := by
  rw [rot, Complex.ofReal_add, mul_add, Complex.exp_add]
  rfl

lemma rot_int (m : ℤ) : rot m = 1 := by
  rw [rot, Complex.ofReal_intCast, Complex.exp_eq_one_iff]
  exact ⟨m, mul_comm _ _⟩

lemma rot_mul (p : ℕ) (x : ℝ) : rot (p * x) = rot x ^ p := by
  rw [rot, Complex.ofReal_mul, Complex.ofReal_natCast, mul_left_comm, Complex.exp_nat_mul]
  rfl

lemma rot_root (a : ℚ) : IsPrimitiveRoot (rot a) a.den := by
  rw [rot, Complex.ofReal_ratCast]
  exact Complex.isPrimitiveRoot_exp_rat a

lemma rot_dist (x : ℝ) : |x - round x| ≤ ‖rot x - 1‖ := by
  let y : ℝ := x - round x
  have hy : |y| ≤ 1 / 2 := abs_sub_round _
  have he : rot x = Complex.exp (Complex.I * (↑(2 * Real.pi * y) : ℂ)) := by
    calc
      _ = rot (y + (round x : ℝ)) := by simp [y]
      _ = rot y := by rw [rot_add, rot_int, mul_one]
      _ = _ := by
        unfold rot
        push_cast
        congr 1
        ring
  rw [he, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    show 2 * Real.pi * y / 2 = Real.pi * y by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hp := Real.pi_pos
  have hu : |Real.pi * y| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos hp]
    linarith only [mul_le_mul_of_nonneg_left hy hp.le]
  have hs := Real.mul_abs_le_abs_sin hu
  rw [abs_mul, abs_of_pos hp, ← mul_assoc, div_mul_cancel₀ _ hp.ne'] at hs
  change |y| ≤ _
  linarith only [hs, abs_nonneg y]

lemma kernel_dist {x ε : ℝ} (hε : 0 < ε) (h : ε ≤ |x - round x|) (K : ℕ) :
    kernel K (rot x) ≤ (2 / ε) ^ 2 := by
  have hl := h.trans (rot_dist x)
  have he : rot x ≠ 1 := sub_ne_zero.mp (norm_pos_iff.mp (hε.trans_le hl))
  unfold kernel
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [geom_sum_eq he, norm_div]
  refine div_le_div₀ (by norm_num) ?_ hε hl
  refine (norm_sub_le _ _).trans ?_
  rw [norm_pow, rot_unit, one_pow, norm_one]
  norm_num

/- Irrational numbers have good reduced approximations with arbitrarily
large denominator. We separate all small denominators at once. -/

lemma approximate {α : ℝ} (hα : Irrational α) (B : ℕ) :
    ∃ a : ℚ, B ≤ a.den ∧ |α - a| ≤ 1 / (a.den : ℝ) ^ 2 := by
  let D := Ioc 0 (B+1)
  let F (d : ℕ) := |(d : ℝ) * α - round (d * α)|
  have hd : D.Nonempty := ⟨1, mem_Ioc.mpr ⟨by decide, by omega⟩⟩
  obtain ⟨d, hdD, hmin⟩ := exists_min_image D F hd
  have hpos : 0 < F d := abs_pos.mpr (sub_ne_zero.mpr
    ((hα.natCast_mul (mem_Ioc.mp hdD).1.ne').ne_int _))
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / F d)
  have hn : (0 : ℝ) < N := (one_div_pos.mpr hpos).trans hN
  have hgap : 1 / ((N : ℝ) + 1) < F d :=
    (one_div_lt (by positivity) hpos).mpr (hN.trans (lt_add_one _))
  obtain ⟨a, ha, hden⟩ := Real.exists_rat_abs_sub_le_and_den_le α (Nat.cast_pos.mp hn)
  have hq : (0 : ℝ) < a.den := Nat.cast_pos.mpr a.pos
  refine ⟨a, ?_, ha.trans ?_⟩
  · by_contra! hu
    have hlow := hmin a.den (mem_Ioc.mpr ⟨a.pos, by omega⟩)
    have he : (a.den : ℝ) * α - a.num = (α - a) * (a.den : ℝ) := by
      rw [Rat.cast_def, sub_mul, div_mul_cancel₀ _ hq.ne', mul_comm]
    have hr : F a.den ≤ 1 / ((N : ℝ) + 1) := by
      refine (round_le _ a.num).trans ?_
      rw [he, abs_mul, abs_of_pos hq, ← le_div_iff₀ hq, div_div]
      exact ha
    exact hgap.not_ge (hlow.trans hr)
  · rw [sq]
    exact one_div_le_one_div_of_le (mul_pos hq hq)
      (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hden).trans (by linarith)) hq.le)

lemma choose_scale {α : ℝ} (hα : Irrational α) (B : ℕ) :
    ∃ (t : ℕ) (a : ℚ), B ≤ t ∧ Sizes t ∧ t ^ 100 ≤ a.den ∧ a.den ≤ t ^ 101 ∧
      |α - a| ≤ 1 / (a.den : ℝ) ^ 2 := by
  obtain ⟨L, hL⟩ := eventually_atTop.mp eventually_small
  obtain ⟨a, ha, hclose⟩ := approximate hα ((B + L + 2 ^ 100 + 2) ^ 100)
  let t := Nat.nthRoot 100 a.den
  have ht : B + L + 2 ^ 100 + 2 ≤ t := (Nat.le_nthRoot_iff (by decide : 100 ≠ 0)).mpr ha
  have ht2 : 2 ≤ t := by omega
  have hhi : a.den ≤ t ^ 101 := by
    calc
      _ ≤ (t + 1) ^ 100 := (Nat.lt_pow_nthRoot_add_one (by decide : 100 ≠ 0) a.den).le
      _ ≤ (2 * t) ^ 100 := Nat.pow_le_pow_left (by omega) _
      _ = 2 ^ 100 * t ^ 100 := mul_pow _ _ _
      _ ≤ t * t ^ 100 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := (pow_succ' _ 100).symm
  exact ⟨t, a, by omega, ⟨ht2, hL t (by omega)⟩, Nat.pow_nthRoot_le (.inl (by decide)),
    hhi, hclose⟩

lemma Sizes.phase (h : Sizes t) (a : ℚ) (hl : t ^ 100 ≤ a.den) (hu : a.den ≤ t ^ 101)
    {k : ℕ} (hk : 0 < k) (hkt : k ≤ t) : Phase t a.den (rot a ^ k) := by
  refine ⟨h, a.pos, hu, ?_, ?_, ?_⟩
  · rw [norm_pow, rot_unit, one_pow]
  · rw [← pow_mul, mul_comm, pow_mul, (rot_root a).pow_eq_one, one_pow]
  · intro d hd hd'
    rw [← pow_mul]
    apply (rot_root a).pow_ne_one_of_pos_of_lt (Nat.mul_pos hk hd).ne'
    calc
      k * d ≤ t * t ^ 60 := Nat.mul_le_mul hkt hd'
      _ = t ^ 61 := (pow_succ' _ 60).symm
      _ < t ^ 100 := Nat.pow_lt_pow_right h.large (by decide)
      _ ≤ _ := hl

lemma Sizes.approx_error (h : Sizes t) {α : ℝ} {a : ℚ} (hl : t ^ 100 ≤ a.den)
    (hclose : |α - a| ≤ 1 / (a.den : ℝ) ^ 2)
    {p : ℕ} (hp : p ≤ t ^ 180) : |(p : ℝ) * (α - a)| ≤ 1 / (t : ℝ) := by
  have ht : (0 : ℝ) < t := Nat.cast_pos.mpr h.posT
  have hq : (0 : ℝ) < a.den := Nat.cast_pos.mpr a.pos
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg p)]
  refine (mul_le_mul_of_nonneg_left hclose (Nat.cast_nonneg p)).trans ?_
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (pow_pos hq _) ht, one_mul]
  exact_mod_cast (show p * t ≤ a.den ^ 2 from calc
    _ ≤ t ^ 180 * t := Nat.mul_le_mul_right _ hp
    _ = t ^ 181 := (pow_succ _ 180).symm
    _ ≤ t ^ 200 := h.pow (by decide)
    _ = (t ^ 100) ^ 2 := pow_mul _ 100 2
    _ ≤ _ := Nat.pow_le_pow_left hl _)

/-- Prime multiples of an irrational meet every open arc arbitrarily late. -/
theorem arbitrarily_close {α : ℝ} (hα : Irrational α) (c : ℝ)
    {ε : ℝ} (hε : 0 < ε) (B : ℕ) :
    ∃ p : ℕ, p.Prime ∧ B < p ∧ ∃ n : ℤ, |c + p * α - n| < ε := by
  have hhalf : 0 < ε / 2 := half_pos hε
  obtain ⟨K, hK⟩ := exists_nat_gt ((2 / (ε / 2)) ^ 2 + 1)
  obtain ⟨L, hL⟩ := exists_nat_gt (1 / (ε / 2))
  obtain ⟨t, a, ht, hs, hl, hu, hclose⟩ :=
    choose_scale hα (B + L + K + 64 * K ^ 2 + 1)
  have hp : ∀ k, 0 < k → k ≤ K → Phase t a.den (rot a ^ k) :=
    fun k hk hk' ↦ hs.phase a hl hu hk (by omega)
  obtain ⟨p, hmem, hker⟩ := hs.hit (K := K) (by omega) (rot_unit c) (rot_unit a) hp
  obtain ⟨hm, hpr, hpt⟩ := mem_filter.mp hmem
  have hpt' := (mem_Ioc.mp hm).2
  let x := c + p * (a : ℝ)
  have hx : |x - round x| < ε / 2 := by
    by_contra! h
    have hbound := kernel_dist hhalf h K
    have he : rot x = rot c * rot a ^ p := by unfold x; rw [rot_add, rot_mul]
    rw [he] at hbound
    linarith only [hK, hbound, hker]
  have herr : |(p : ℝ) * (α - a)| < ε / 2 := by
    refine (hs.approx_error hl hclose hpt').trans_lt ?_
    apply (one_div_lt (Nat.cast_pos.mpr hs.posT) hhalf).mpr
    exact hL.trans_le (Nat.cast_le.mpr (by omega))
  refine ⟨p, hpr, by omega, round x, ?_⟩
  rw [show c + (p : ℝ) * α - round x =
      (x - round x) + (p : ℝ) * (α - a) from by dsimp [x]; ring]
  exact (abs_add_le _ _).trans_lt ((add_lt_add hx herr).trans_eq (add_halves _))

lemma near_prime {r : ℝ} (hir : Irrational r) (hr : 0 < r) (h : ℝ) (B : ℕ) :
    ∃ p : ℕ, p.Prime ∧ B < p ∧ ∃ n : ℕ, 1 ≤ n ∧ |(n : ℝ) * r + h - p| < 1 / 2 := by
  obtain ⟨L, hL⟩ := exists_nat_gt (h + 1)
  obtain ⟨p, hp, hbound, n, hn⟩ :=
    arbitrarily_close hir.inv (-h * r⁻¹) (show 0 < (1 / 2) / r by positivity) (B + L)
  have habs : |(n : ℝ) * r + h - p| < 1 / 2 := by
    rw [lt_div_iff₀ hr] at hn
    have he : (-h * r⁻¹ + (p : ℝ) * r⁻¹ - n) * r = -h + p - n * r := by
      rw [sub_mul, add_mul, mul_assoc, inv_mul_cancel₀ hr.ne',
        mul_one, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]
    have he' := congrArg abs he
    rw [abs_mul, abs_of_pos hr] at he'
    rw [he'] at hn
    rw [← abs_neg, show -((n : ℝ) * r + h - p) = -h + p - n * r by ring]
    exact hn
  have hpbig : h + 1 < (p : ℝ) := hL.trans_le (Nat.cast_le.mpr (by omega))
  have hnpos : (0 : ℝ) < n := by
    apply pos_of_mul_pos_left _ hr.le
    linarith only [(abs_lt.mp habs).1, hpbig]
  have hnpos' : 0 < n := Int.cast_pos.mp hnpos
  refine ⟨p, hp, by omega, n.toNat, by omega, ?_⟩
  rwa [← Int.cast_natCast, Int.toNat_of_nonneg hnpos'.le]

end PrimeRotation

theorem OMA.solution : type_of% @OMA.S_oeis_a095280.main := by
  intro r hir hr h
  refine ⟨Set.infinite_of_forall_exists_gt ?_, Set.infinite_of_forall_exists_gt ?_,
    Set.infinite_of_forall_exists_gt ?_⟩
  · intro B
    obtain ⟨p, hp, hB, n, hn, hx⟩ := PrimeRotation.near_prime hir hr (h - 1 / 2) B
    refine ⟨p, ⟨hp, n, hn, Int.floor_eq_iff.mpr ?_⟩, hB⟩
    rw [Int.cast_natCast]
    obtain ⟨hl, hu⟩ := abs_lt.mp hx
    constructor <;> linarith
  · intro B
    obtain ⟨p, hp, hB, n, hn, hx⟩ := PrimeRotation.near_prime hir hr h B
    refine ⟨p, ⟨hp, n, hn, round_eq_iff.mpr ?_⟩, hB⟩
    rw [Set.mem_Ico, Int.cast_natCast]
    obtain ⟨hl, hu⟩ := abs_lt.mp hx
    constructor <;> linarith
  · intro B
    obtain ⟨p, hp, hB, n, hn, hx⟩ := PrimeRotation.near_prime hir hr (h + 1 / 2) B
    refine ⟨p, ⟨hp, n, hn, Int.ceil_eq_iff.mpr ?_⟩, hB⟩
    rw [Int.cast_natCast]
    obtain ⟨hl, hu⟩ := abs_lt.mp hx
    constructor <;> linarith

end
