import OMAReductions.R_erdos_558_R3
import Mathlib

-- Step erdos-558.R3.H2: assembled from merged reduction erdos-558.R2 and its accepted proofs R2.H1, R2.H3, R2.H4.
-- All credit for the mathematics goes to the original authors.

section R2Def

/-!
The multicolor bipartite Ramsey problem splits into a uniform upper bound, the two sharp
asymptotics, and the lower bound in the factorial range. The first part proves finiteness as
well as the polynomial upper bound for every fixed pair of positive part sizes; the lower
bound no longer asks for a two-sided Θ estimate.
-/

-- Credit: @dogaozden

namespace OMA.R_erdos_558_R2

open Filter Asymptotics OMA.S_erdos_558

/-- Finite bipartite Ramsey and the polynomial upper bound, without a factorial restriction. -/
def H1 : Prop :=
  (∀ k s t : ℕ, 1 ≤ k → 1 ≤ s → 1 ≤ t → Forces k s t (R k s t)) ∧
  (∀ s t : ℕ, 1 ≤ s → 1 ≤ t →
    (fun k : ℕ => (R k s t : ℝ)) =O[atTop] (fun k : ℕ => (k : ℝ) ^ t))

/-- The sharp asymptotic for `K₂,₂`. -/
def H2 : Prop :=
  (fun k : ℕ => (R k 2 2 : ℝ)) ~[atTop] (fun k : ℕ => (k : ℝ) ^ 2)

/-- The sharp asymptotic for `K₃,₃`. -/
def H3 : Prop :=
  (fun k : ℕ => (R k 3 3 : ℝ)) ~[atTop] (fun k : ℕ => (k : ℝ) ^ 3)

/-- The lower bound in the factorial range. -/
def H4 : Prop :=
  ∀ s t : ℕ, 1 ≤ t → (t - 1).factorial + 1 ≤ s →
    (fun k : ℕ => (k : ℝ) ^ t) =O[atTop] (fun k : ℕ => (R k s t : ℝ))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_erdos_558.main := by
  intro h1 h2 h3 h4
  refine ⟨h1.1, h2, h3, ?_⟩
  intro s t ht hs
  exact ⟨h1.2 s t (by omega) ht, h4 s t ht hs⟩

end OMA.R_erdos_558_R2

end R2Def

section R2H1

/-!
Step erdos-558.R2.H1: finiteness of the multicolour Ramsey number R_k(K_{s,t}) and the
upper bound R_k(K_{s,t}) = O(k^t) for fixed s, t (Kovari-Sos-Turan counting).

In a k-colouring of K_m without a monochromatic K_{s,t}, every t-set T lies in the
colour-i neighbourhood of at most s - 1 vertices, so the sum over vertices v and colours i
of C(d_i(v), t) is at most k (s - 1) C(m, t). Since the colour degrees at v add up to m - 1,
the bound (d + 1 - t)^t <= t! C(d, t) and the power-mean inequality over the m k pairs give
(m - 1 - k (t - 1))^t <= (s - 1) k^t m^(t - 1), impossible for
m >= 2 k t + 2^t s k^t. Hence R_k(K_{s,t}) <= (2 t + 2^t s) k^t.
-/

namespace OMA.Erdos558R2H1

open Finset OMA.S_erdos_558

theorem few_common {m k s t : ℕ} (c : Sym2 (Fin m) → Fin k) (hno : ¬ HasMonoKst c s t)
    (i : Fin k) (T : Finset (Fin m)) (hT : T.card = t) :
    (univ.filter fun v : Fin m => T ⊆ univ.filter fun u => u ≠ v ∧ c s(v, u) = i).card
      ≤ s - 1 := by
  classical
  by_contra h
  rw [not_le] at h
  set A := (univ.filter fun v : Fin m => T ⊆ univ.filter fun u => u ≠ v ∧ c s(v, u) = i)
    with hA
  obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq (show s ≤ A.card by omega)
  have hSA : ∀ v ∈ S, T ⊆ univ.filter fun u => u ≠ v ∧ c s(v, u) = i := by
    intro v hv
    have := hS hv
    rw [hA, mem_filter] at this
    exact this.2
  apply hno
  refine ⟨i, S, T, ?_, hcard, hT, ?_⟩
  · rw [Finset.disjoint_left]
    intro v hv hvT
    have := hSA v hv hvT
    simp at this
  · intro u hu w hw
    have := hSA u hu hw
    simp only [mem_filter, mem_univ, true_and] at this
    exact this.2

theorem upper {m k s t : ℕ} (c : Sym2 (Fin m) → Fin k) (hno : ¬ HasMonoKst c s t) :
    ∑ v : Fin m, ∑ i : Fin k,
      ((univ.filter fun u => u ≠ v ∧ c s(v, u) = i).card).choose t
      ≤ k * (m.choose t * (s - 1)) := by
  classical
  have h1 : ∀ v : Fin m, ∀ i : Fin k,
      ((univ.filter fun u => u ≠ v ∧ c s(v, u) = i).card).choose t
      = ∑ T ∈ (univ : Finset (Fin m)).powersetCard t,
          if T ⊆ univ.filter (fun u => u ≠ v ∧ c s(v, u) = i) then 1 else 0 := by
    intro v i
    rw [← card_powersetCard, sum_boole]
    simp only [Nat.cast_id]
    congr 1
    ext T
    simp only [mem_powersetCard, mem_filter, subset_univ, true_and]
    tauto
  simp_rw [h1]
  rw [sum_comm]
  have h2 : ∀ i : Fin k, ∑ v : Fin m, ∑ T ∈ (univ : Finset (Fin m)).powersetCard t,
      (if T ⊆ univ.filter (fun u => u ≠ v ∧ c s(v, u) = i) then 1 else 0)
      ≤ m.choose t * (s - 1) := by
    intro i
    rw [sum_comm]
    calc _ ≤ ∑ T ∈ (univ : Finset (Fin m)).powersetCard t, (s - 1) := by
          apply sum_le_sum
          intro T hT
          rw [sum_boole]
          simp only [Nat.cast_id]
          exact few_common c hno i T (mem_powersetCard.mp hT).2
      _ = m.choose t * (s - 1) := by
          rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]
  calc _ ≤ ∑ i : Fin k, m.choose t * (s - 1) := sum_le_sum fun i _ => h2 i
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

theorem degsum {m k : ℕ} (c : Sym2 (Fin m) → Fin k) (v : Fin m) :
    ∑ i : Fin k, (univ.filter fun u => u ≠ v ∧ c s(v, u) = i).card = m - 1 := by
  classical
  have h := card_eq_sum_card_fiberwise (f := fun u => c s(v, u))
    (s := univ.filter fun u : Fin m => u ≠ v) (t := (univ : Finset (Fin k)))
    (fun x _ => mem_univ _)
  rw [filter_ne' univ v, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin] at h
  rw [h]
  apply sum_congr rfl
  intro i _
  congr 1
  ext u
  simp

theorem forces_of (k s n m : ℕ) (hk : 1 ≤ k) (hs : 1 ≤ s)
    (hm : 2 * k * (n + 1) + 2 ^ (n + 1) * s * k ^ (n + 1) ≤ m) :
    Forces k s (n + 1) m := by
  classical
  intro c
  by_contra hno
  set d : Fin m → Fin k → ℕ := fun v i => (univ.filter fun u => u ≠ v ∧ c s(v, u) = i).card
    with hd
  have hU : ∑ v : Fin m, ∑ i : Fin k, (d v i).choose (n + 1)
      ≤ k * (m.choose (n + 1) * (s - 1)) := upper c hno
  have hdeg : ∀ v, ∑ i : Fin k, d v i = m - 1 := fun v => degsum c v
  -- pointwise lower bound for binomials
  have hpt : ∀ v i, (d v i - n) ^ (n + 1) ≤ (n + 1).factorial * (d v i).choose (n + 1) := by
    intro v i
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    have := Nat.pow_sub_le_descFactorial (d v i) (n + 1)
    simpa [Nat.add_sub_add_right] using this
  set X := ∑ v : Fin m, ∑ i : Fin k, (d v i - n) with hX
  -- the sum of the shifted degrees
  have hXlow : m * (m - 1) ≤ X + m * (k * n) := by
    have hv : ∀ v : Fin m, m - 1 ≤ ∑ i : Fin k, (d v i - n) + k * n := by
      intro v
      rw [← hdeg v]
      calc ∑ i : Fin k, d v i ≤ ∑ i : Fin k, (d v i - n + n) :=
            sum_le_sum fun i _ => by omega
        _ = ∑ i : Fin k, (d v i - n) + k * n := by
            rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    calc m * (m - 1) = ∑ v : Fin m, (m - 1) := by
          rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ ∑ v : Fin m, (∑ i : Fin k, (d v i - n) + k * n) := sum_le_sum fun v _ => hv v
      _ = X + m * (k * n) := by
          rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  -- power mean over all pairs
  have hpm : X ^ (n + 1) ≤ (m * k) ^ n * ∑ v : Fin m, ∑ i : Fin k, (d v i - n) ^ (n + 1) := by
    have h := pow_sum_le_card_mul_sum_pow (s := (univ : Finset (Fin m × Fin k)))
      (f := fun p => d p.1 p.2 - n) (fun _ _ => Nat.zero_le _) n
    rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
    simp only [← Finset.univ_product_univ, Finset.sum_product] at h
    exact h
  have hsum : ∑ v : Fin m, ∑ i : Fin k, (d v i - n) ^ (n + 1)
      ≤ (n + 1).factorial * (k * (m.choose (n + 1) * (s - 1))) := by
    calc _ ≤ ∑ v : Fin m, ∑ i : Fin k, (n + 1).factorial * (d v i).choose (n + 1) :=
          sum_le_sum fun v _ => sum_le_sum fun i _ => hpt v i
      _ = (n + 1).factorial * ∑ v : Fin m, ∑ i : Fin k, (d v i).choose (n + 1) := by
          rw [mul_sum]; simp_rw [mul_sum]
      _ ≤ _ := Nat.mul_le_mul_left _ hU
  have hfac : (n + 1).factorial * m.choose (n + 1) ≤ m ^ (n + 1) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow m (n + 1)
  have hXup : X ^ (n + 1) ≤ (m * k) ^ n * (k * (m ^ (n + 1) * (s - 1))) := by
    calc X ^ (n + 1) ≤ (m * k) ^ n * ((n + 1).factorial * (k * (m.choose (n + 1) * (s - 1)))) :=
          hpm.trans (Nat.mul_le_mul_left _ hsum)
      _ = (m * k) ^ n * (k * (((n + 1).factorial * m.choose (n + 1)) * (s - 1))) := by ring
      _ ≤ _ := by gcongr
  -- size of m
  have hm2 : 2 * k * (n + 1) ≤ m := by omega
  have hmpos : 0 < m := by
    have : 0 < 2 * k * (n + 1) := by positivity
    omega
  have h2X : m * m ≤ 2 * X := by
    obtain ⟨q, hq⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
    rw [hq, show q + 1 - 1 = q by omega] at hXlow
    rw [hq] at hm2 ⊢
    nlinarith
  have hbig : m * (m ^ n * m ^ (n + 1)) ≤ (2 ^ (n + 1) * k ^ (n + 1) * (s - 1)) * (m ^ n * m ^ (n + 1)) := by
    calc m * (m ^ n * m ^ (n + 1)) = (m * m) ^ (n + 1) := by ring
      _ ≤ (2 * X) ^ (n + 1) := Nat.pow_le_pow_left h2X _
      _ = 2 ^ (n + 1) * X ^ (n + 1) := by ring
      _ ≤ 2 ^ (n + 1) * ((m * k) ^ n * (k * (m ^ (n + 1) * (s - 1)))) :=
          Nat.mul_le_mul_left _ hXup
      _ = _ := by ring
  have hle := Nat.le_of_mul_le_mul_right hbig (by positivity)
  have hkpos : 0 < 2 ^ (n + 1) * k ^ (n + 1) := by positivity
  have : 2 ^ (n + 1) * s * k ^ (n + 1) = 2 ^ (n + 1) * k ^ (n + 1) * (s - 1) + 2 ^ (n + 1) * k ^ (n + 1) := by
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  omega

theorem forces_bound (k s t : ℕ) (hk : 1 ≤ k) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    Forces k s t (2 * k * t + 2 ^ t * s * k ^ t) := by
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  exact forces_of k s n _ hk hs le_rfl

theorem R_le (k s t : ℕ) (hk : 1 ≤ k) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    R k s t ≤ (2 * t + 2 ^ t * s) * k ^ t := by
  have h1 : R k s t ≤ 2 * k * t + 2 ^ t * s * k ^ t := Nat.sInf_le (forces_bound k s t hk hs ht)
  have h2 : k ≤ k ^ t := Nat.le_self_pow (by omega) k
  calc R k s t ≤ 2 * k * t + 2 ^ t * s * k ^ t := h1
    _ ≤ 2 * k ^ t * t + 2 ^ t * s * k ^ t := by gcongr
    _ = (2 * t + 2 ^ t * s) * k ^ t := by ring

end OMA.Erdos558R2H1

open OMA.Erdos558R2H1

private theorem e558_r2_h1 : OMA.R_erdos_558_R2.H1 := by
  refine ⟨fun k s t hk hs ht => ?_, ?_⟩
  · exact Nat.sInf_mem (s := {m : ℕ | OMA.S_erdos_558.Forces k s t m})
      ⟨_, forces_bound k s t hk hs ht⟩
  intro s t hs ht
  refine Asymptotics.IsBigO.of_bound ((2 * t + 2 ^ t * s : ℕ) : ℝ) ?_
  rw [Filter.eventually_atTop]
  refine ⟨1, fun k hk => ?_⟩
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact_mod_cast R_le k s t hk hs ht

end R2H1

section R2H3
-- Adapted via wiki.lefttosolve.com/api/reuse from proofs/erdos-558.R1.H3.lean by dogaozden (bcee4fb8b9)

section PNTPorts

open Filter Set Real Complex MeasureTheory Function Asymptotics Finset
open scoped Topology ContDiff FourierTransform


theorem integrable_comp_exp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ → E) :
    Integrable (fun x ↦ Real.exp x • g (Real.exp x)) ↔ IntegrableOn g (Ioi 0) := by
  rw [← integrableOn_univ, ← Real.range_exp, ← image_univ]
  symm
  simpa using integrableOn_image_iff_integrableOn_abs_deriv_smul
    .univ (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn g

theorem intervalIntegrable_subset_of_integrableOn' {x₀ : ℝ} {a : ℕ} {f : ℝ → ℝ}
    (hfi : IntegrableOn f (Icc x₀ (x₀ + a)))
    (k : ℕ) (hk : k + 1 ≤ a) : IntervalIntegrable f volume (x₀ + k) (x₀ + ↑(k + 1)) := by
  refine (hfi.mono_set ?_).intervalIntegrable
  rw [Set.uIcc_of_le (by simp)]
  apply Set.Icc_subset_Icc <;> simp [-Nat.cast_add, hk]

theorem Finset.sum_range_by_parts'' {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (f : ℕ → R) (g : ℕ → M) (n : ℕ) :
    ∑ i ∈ range n, f i • g i =
      (∑ i ∈ range n, f i) • g (n - 1) -
        ∑ i ∈ range (n - 1), (∑ j ∈ range (i + 1), f j) • (g (i + 1) - g i) := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.add_sub_cancel]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ (f := fun i ↦ f i • g i), ih]
      simp only [sum_range_succ, smul_sub, add_smul]
      abel

theorem integrable_inv_one_add_mul_sq {b : ℝ} (hb : b ≠ 0) :
    Integrable fun x : ℝ ↦ (1 + (b * x) ^ 2)⁻¹ :=
  (integrable_inv_one_add_sq.comp_mul_left' hb).congr (by simp)

lemma HasCompactSupport.exists_bound_iteratedFDeriv {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F}
    (hf : HasCompactSupport f) (hf' : ContDiff 𝕜 ∞ f) (m : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ i ≤ m, ∀ y, ‖_root_.iteratedFDeriv 𝕜 i f y‖ ≤ C := by
  have key i : ∃ C, ∀ y, ‖_root_.iteratedFDeriv 𝕜 i f y‖ ≤ C :=
    (hf'.continuous_iteratedFDeriv (mod_cast le_top)).bounded_above_of_compact_support
      (hf.iteratedFDeriv i)
  choose A hA using key
  refine ⟨max 0 ((Finset.range (m + 1)).sup' ⟨0, by simp⟩ A), le_max_left _ _, fun i hi y ↦ ?_⟩
  grw [hA i y, ← le_max_right]
  exact Finset.le_sup' A (by grind)

theorem integrableOn_comp_log_Ioi_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) :
    IntegrableOn (fun x ↦ x⁻¹ • g (Real.log x)) (Ioi 0) ↔ Integrable g := by
  simpa using (integrable_comp_exp (fun x ↦ x⁻¹ • g (Real.log x))).symm

theorem AntitoneOn.sum_le_integral_of_integrableOn {x₀ : ℝ} {a : ℕ} {f : ℝ → ℝ}
    (hf : AntitoneOn f (Ioc x₀ (x₀ + a)))
    (hfi : IntegrableOn f (Icc x₀ (x₀ + a))) :
    ∑ i ∈ .range a, f (x₀ + ↑(i + 1)) ≤ ∫ x in x₀..x₀ + a, f x :=
  have hii := intervalIntegrable_subset_of_integrableOn' hfi
  calc
  _ = ∑ i ∈ .range a, ∫ _ in x₀ + i..x₀ + ↑(i + 1), f (x₀ + ↑(i + 1)) := by simp
  _ ≤ ∑ i ∈ .range a, ∫ x in x₀ + i..x₀ + ↑(i + 1), f x := by
    gcongr with i hi
    rw [Finset.mem_range, ← Nat.add_one_le_iff] at hi
    have := hii _ hi
    rify at hi this ⊢
    exact intervalIntegral.integral_mono_on_of_le_Ioo (by simp) (by simp) this
      fun _ _ ↦ by apply hf <;> grind
  _ = _ := by
    convert intervalIntegral.sum_integral_adjacent_intervals hii
    simp [-Nat.cast_add]

theorem LSeriesSummable_of_sum_range_le_and_nonneg {s : ℂ} {f : ℕ → ℝ} {C : ℝ}
    (hO : ∀ n, ∑ k ∈ range n, f k ≤ C * n) (hf : ∀ n, 0 ≤ f n) (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ f n) s := by
  refine LSeriesSummable_of_sum_norm_bigO_and_nonneg (r := 1) ?_ hf zero_le_one hs
  refine isBigO_of_le' (c := 2 * C) _ fun n ↦ ?_
  rw [Real.norm_of_nonneg (sum_nonneg fun k _ ↦ hf k), Real.rpow_one, Real.norm_natCast]
  calc
    _ ≤ ∑ k ∈ range (2 * n), f k := sum_le_sum_of_subset_of_nonneg (by grind) fun k _ _ ↦ hf k
    _ ≤ _ := (hO (2 * n)).trans_eq (by grind)

theorem Real.fourierChar_mul_log_div_two_pi {x : ℝ} (hx : 0 < x) (t : ℝ) :
    (𝐞 (t * Real.log x / (2 * π)) : ℂ) = (x : ℂ) ^ (t * I) := by
  rw [Real.fourierChar_apply, cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'),
    ← ofReal_log hx.le]
  congr 1
  push_cast
  field

lemma integral_cexp_neg_mul_Ioi_neg_log {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 0 < s.re) :
    ∫ u in Ioi (-Real.log x), Complex.exp (-s * u) = (x : ℂ) ^ s / s := by
  rw [integral_exp_mul_complex_Ioi (by simpa using hs), neg_div_neg_eq,
    Complex.cpow_def_of_ne_zero (mod_cast hx.ne'), Complex.ofReal_neg, neg_mul_neg,
    Complex.ofReal_log hx.le, mul_comm s]

theorem Finset.sum_mul_le_sum_mul_of_sum_range_le {R : Type*} {f c g : ℕ → R} {n : ℕ}
    [Ring R] [PartialOrder R] [IsOrderedRing R]
    (hfc : ∀ k ≤ n, ∑ i ∈ range k, f i ≤ ∑ i ∈ range k, c i) (hg₀ : 0 ≤ g)
    (hg : AntitoneOn g (Set.Iio n)) :
    ∑ i ∈ range n, f i * g i ≤ ∑ i ∈ range n, c i * g i := by
  rw [← sub_nonneg, ← sum_sub_distrib]
  have hD (k) (hk : k ≤ n) : 0 ≤ ∑ i ∈ range k, (c i - f i) := by simpa [sub_nonneg] using hfc k hk
  simp_rw [← sub_mul, ← smul_eq_mul, Finset.sum_range_by_parts'' (fun i ↦ c i - f i) g n, smul_eq_mul]
  rw [sub_nonneg]
  refine (sum_nonpos fun i hi ↦ ?_).trans (mul_nonneg (hD n le_rfl) (hg₀ (n - 1)))
  have hi' : i < n - 1 := mem_range.1 hi
  exact mul_nonpos_of_nonneg_of_nonpos (hD (i + 1) (by lia))
    (sub_nonpos.2 (hg (Set.mem_Iio.2 (by lia)) (Set.mem_Iio.2 (by lia)) (Nat.le_succ i)))

theorem Real.tendsto_integral_cpow_mul_I_smul_atTop {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (f : ℝ → E) :
    Tendsto (fun x : ℝ ↦ ∫ t : ℝ, (x : ℂ) ^ (t * I) • f t) atTop (𝓝 0) := by
  have h : Tendsto (fun x ↦ -(Real.log x / (2 * π))) atTop (cocompact ℝ) :=
    (tendsto_neg_atTop_atBot.comp
      (tendsto_log_atTop.atTop_div_const (by positivity))).mono_right atBot_le_cocompact
  refine ((Real.zero_at_infty_fourier f).comp h).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [Function.comp_apply, Real.fourier_real_eq]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp [← mul_div_assoc, Circle.smul_def, Real.fourierChar_mul_log_div_two_pi hx]

theorem FourierTransform.fourier_sub {E F : Type*} [AddCommGroup E] [AddCommGroup F]
    [FourierTransform E F] [FourierAdd E F] (f g : E) : 𝓕 (f - g) = 𝓕 f - 𝓕 g :=
  map_sub (AddMonoidHom.mk' 𝓕 FourierAdd.fourier_add) f g

theorem HasCompactSupport.comp_exp {E : Type*} [Zero E] {f : ℝ → E}
    (hf : HasCompactSupport f) (h : 0 ∉ tsupport f) : HasCompactSupport (f ∘ Real.exp) := by
  simp only [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact,
    cocompact_eq_atBot_atTop] at hf ⊢
  exact ⟨Real.tendsto_exp_atBot <| notMem_tsupport_iff_eventuallyEq.mp h,
    Real.tendsto_exp_atTop hf.2⟩

theorem Real.exists_contDiff_indicator_Icc_le_le_indicator_Ioo {a b c d : ℝ} (hab : a < b)
    (hbc : b ≤ c) (hcd : c < d) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ioo a d ∧
      (Icc b c).indicator 1 ≤ ψ ∧ ψ ≤ (Ioo a d).indicator 1 ∧
      ∫ x, ψ x ∈ Icc (c - b) (d - a) := by
  let ψ : ContDiffBump ((b + c) / 2) :=
    ⟨(c - b) / 2 + min (b - a) (d - c) / 3, (c - b) / 2 + 2 * min (b - a) (d - c) / 3,
      by grind, by grind⟩
  have hts : tsupport ψ ⊆ Ioo a d := by
    grind [ψ.tsupport_eq, Real.closedBall_eq_Icc]
  have hle : (Icc b c).indicator 1 ≤ ψ := fun x ↦ by
    by_cases hx : x ∈ Icc b c
    · rw [indicator_of_mem hx, Pi.one_apply, ψ.one_of_mem_closedBall ?h]
      case h => grind [Real.closedBall_eq_Icc]
    · simpa [indicator_of_notMem hx] using ψ.nonneg
  have hle' : ⇑ψ ≤ (Ioo a d).indicator 1 := fun x ↦ by
    by_cases hx : x ∈ Ioo a d
    · rw [indicator_of_mem hx, Pi.one_apply]
      exact ψ.le_one
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport fun h ↦ hx (hts h)]
  have hint : Integrable ψ := ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport
  have hind {s : Set ℝ} (hs : MeasurableSet s) (hs' : volume s ≠ ⊤) :
      Integrable (s.indicator (1 : ℝ → ℝ)) :=
    (integrable_indicator_iff hs).2 (integrableOn_const hs' (by simp))
  refine ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, hts, hle, hle', ?_, ?_⟩
  · rw [← Real.volume_real_Icc_of_le hbc, ← integral_indicator_one measurableSet_Icc]
    exact integral_mono (hind measurableSet_Icc (by simp)) hint hle
  · rw [← Real.volume_real_Ioo_of_le (by linarith), ← integral_indicator_one measurableSet_Ioo]
    exact integral_mono hint (hind measurableSet_Ioo (by simp)) hle'

theorem tsum_mul_indicator_Ico_natCast_div {R : Type*} [TopologicalSpace R] (u v : ℝ)
    (f : ℕ → R) {x : ℝ} [NonAssocSemiring R] (hx : 0 < x) :
    ∑' n : ℕ, f n * (Set.Ico u v).indicator 1 (n / x) = ∑ n ∈ Ico ⌈u * x⌉₊ ⌈v * x⌉₊, f n := by
  rw [tsum_eq_sum (s := Ico ⌈u * x⌉₊ ⌈v * x⌉₊)]
  · refine sum_congr rfl fun n hn ↦ ?_
    simp_all [Nat.ceil_le, Nat.lt_ceil, le_div_iff₀, div_lt_iff₀]
  · simp +contextual [Nat.ceil_le, Nat.lt_ceil, le_div_iff₀, div_lt_iff₀, hx]

theorem HasCompactSupport.summable_mul_natCast_div {R : Type*} [TopologicalSpace R]
    {g : ℝ → R} (f : ℕ → R) {x : ℝ} [NonUnitalNonAssocSemiring R]
    (hg : HasCompactSupport g) (hx : x ≠ 0) : Summable fun n : ℕ ↦ f n * g (n / x) := by
  obtain ⟨M, hM⟩ := hg.isCompact.isBounded.subset_closedBall 0
  refine summable_of_hasFiniteSupport <| (Set.finite_Iic ⌈M * |x|⌉₊).subset fun n hn ↦ ?_
  have := hM (subset_tsupport _ (right_ne_zero_of_mul hn))
  rw [Metric.mem_closedBall, Real.dist_0_eq_abs, abs_div, Nat.abs_cast,
    div_le_iff₀ (abs_pos.mpr hx)] at this
  exact Nat.cast_le.mp (this.trans (Nat.le_ceil _))

theorem hasCompactSupport_indicator {α β : Type*} [TopologicalSpace α] [Zero β] {f : α → β}
    {s : Set α} (hs : IsCompact (closure s)) :
    HasCompactSupport (s.indicator f) :=
  hs.of_isClosed_subset isClosed_closure (closure_mono support_indicator_subset)

theorem isLittleO_id_iff_tendsto {𝕜 : Type*} [NormedDivisionRing 𝕜] {l : Filter 𝕜} {f : 𝕜 → 𝕜}
    (hf : f 0 = 0) :
    f =o[l] id ↔ Tendsto (fun x ↦ f x / x) l (𝓝 0) :=
  isLittleO_iff_tendsto fun _ hx ↦ by simp_all

lemma HasSubset.Subset.eventuallySubset {α} {l : Filter α} {s t : Set α} (h : s ⊆ t) :
    s ≤ᶠ[l] t :=
  .of_forall h

theorem eventually_setIntegral_Ioi_eq_of_eventuallyEq_zero {α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder α] [TopologicalSpace α]
    [OrderTopology α] [OpensMeasurableSpace α] {f : α → E} {a : α} (hf : f =ᶠ[𝓝 a] 0) :
    ∀ᶠ b in 𝓝 a, ∫ x in Ioi b, f x ∂μ = ∫ x in Ioi a, f x ∂μ := by
  filter_upwards [tendsto_smallSets_iff.mp (tendsto_const_nhds.uIcc tendsto_id) _ hf] with b hb
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  congr 1 with x
  simp only [Set.indicator_apply, Set.mem_Ioi]
  by_cases hx : x ∈ uIcc a b
  · simp [show f x = 0 from hb hx]
  split_ifs with h₁ h₂ h₂ <;> first
    | rfl
    | exact (hx (mem_uIcc.mpr (.inr ⟨h₁.le, not_lt.mp h₂⟩))).elim
    | exact (hx (mem_uIcc.mpr (.inl ⟨h₂.le, not_lt.mp h₁⟩))).elim

end PNTPorts
noncomputable section

open scoped Topology ContDiff
open Filter Metric Real Finset Function

namespace SchwartzMap

variable {E} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F} [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφ1 : φ =ᶠ[𝓝 0] 1)
  (f : 𝓢(E, F))

include hφ hφc hφ1 in

lemma tendsto_seminorm_smulLeftCLM_comp_smul_sub (k n : ℕ) :
    Tendsto
      (fun ε : ℝ ↦ (smulLeftCLM F (fun x ↦ φ (ε • x)) f - f).seminorm ℝ k n) (𝓝 0) (𝓝 0) := by
  obtain ⟨r, hr, hφr⟩ := eventually_nhds_iff_ball.mp hφ1
  obtain ⟨A, hA0, hA⟩ := hφc.exists_bound_iteratedFDeriv hφ n
  have hψ : ∀ i ≤ n, ∀ y, ‖iteratedFDeriv ℝ i (fun z ↦ φ z - 1) y‖ ≤ A + 1 := by
    rintro (- | i) hi y
    · grind [norm_iteratedFDeriv_zero, norm_sub_le, norm_one, hA 0 hi y]
    · rw [fun_iteratedFDeriv_sub_apply (hφ.contDiffAt.of_le (mod_cast le_top)) contDiffAt_const,
        iteratedFDeriv_succ_const, Pi.zero_apply, sub_zero]
      linarith [hA _ hi y]
  refine squeeze_zero' (g := fun ε ↦
      ‖ε‖ * (∑ i ∈ range (n + 1), n.choose i * (A + 1) * f.seminorm ℝ (k + 1) (n - i)) / r)
    (.of_forall fun _ ↦ apply_nonneg _ _) ?_
    (by simpa only [zero_mul, zero_div] using (tendsto_norm_zero.mul_const _).div_const r)
  filter_upwards [closedBall_mem_nhds (0 : ℝ) one_pos] with ε hε
  have hg : ∀ i ≤ n, ∀ x, ‖iteratedFDeriv ℝ i (fun y ↦ φ (ε • y) - 1) x‖ ≤ A + 1 := by
    intro i hi x
    rw [iteratedFDeriv_comp_const_smul (f := fun z ↦ φ z - 1) _
      ((hφ.sub contDiff_const).of_le (mod_cast le_top)), norm_smul, norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hε))).trans (hψ i hi _)
  have hsmul : ⇑(smulLeftCLM F (fun x ↦ φ (ε • x)) f - f) = fun x ↦ (φ (ε • x) - 1) • f x := by
    ext x
    simp [show (fun x ↦ φ (ε • x)).HasTemperateGrowth by fun_prop, sub_smul]
  refine seminorm_le_bound ℝ k n _ (by positivity) fun x ↦ ?_
  rw [hsmul, le_div_iff₀ hr]
  rcases lt_or_ge ‖ε • x‖ r with hx | hx
  · have : (fun y ↦ (φ (ε • y) - 1) • f y) =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isOpen_ball.preimage (continuous_const_smul ε)).mem_nhds
        (mem_ball_zero_iff.mpr hx)] with y hy
      simp [hφr (ε • y) hy]
    calc
      _ = (0 : ℝ) := by simp [(this.iteratedFDeriv ℝ n).eq_of_nhds]
      _ ≤ _ := by positivity
  · rw [norm_smul] at hx
    calc
      _ ≤ ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun y ↦ (φ (ε • y) - 1) • f y) x‖ * (‖ε‖ * ‖x‖) := by
          gcongr
      _ ≤ ‖ε‖ * ∑ i ∈ range (n + 1), n.choose i *
            ‖iteratedFDeriv ℝ i (fun y ↦ φ (ε • y) - 1) x‖ *
            (‖x‖ ^ (k + 1) * ‖iteratedFDeriv ℝ (n - i) f x‖) := by
          grw [norm_iteratedFDeriv_smul_le (by fun_prop) (f.smooth ⊤) x (mod_cast le_top)]
          simp only [mul_sum, sum_mul]
          exact (sum_congr rfl fun _ _ ↦ by ring).le
      _ ≤ _ := by
          gcongr with i hi
          · exact hg i (by grind) x
          · exact le_seminorm ℝ _ _ f x

include hφ hφc hφ1 in

theorem tendsto_smulLeftCLM_comp_smul :
    Tendsto (fun ε : ℝ ↦ smulLeftCLM F (fun x ↦ φ (ε • x)) f) (𝓝 0) (𝓝 f) := by
  rw [(schwartz_withSeminorms ℝ E F).tendsto_nhds]
  rintro ⟨k, n⟩ δ hδ
  simpa using (tendsto_seminorm_smulLeftCLM_comp_smul_sub hφ hφc hφ1 f k n).eventually
    (isOpen_Iio.mem_nhds hδ)

theorem dense_hasCompactSupport [FiniteDimensional ℝ E] :
    Dense {f : 𝓢(E, F) | HasCompactSupport (f : E → F)} := by
  intro f
  set b : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩ with hb
  refine mem_closure_of_tendsto ((tendsto_smulLeftCLM_comp_smul b.contDiff b.hasCompactSupport
    b.eventuallyEq_one f).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hcs : HasCompactSupport (fun x ↦ b (ε • x)) := b.hasCompactSupport.comp_smul hε
  rw [smulLeftCLM_apply <| hcs.hasTemperateGrowth <| b.contDiff.comp <| contDiff_const_smul _]
  exact hcs.smul_right

end SchwartzMap

end
noncomputable section

open Complex hiding log
open Real MeasureTheory Filter Set FourierTransform LSeries Asymptotics SchwartzMap Function
open scoped Topology ContDiff ComplexConjugate

structure IsWienerIkehara (f : ℕ → ℝ) (C A : ℝ) (G : ℂ → ℂ) : Prop where
  
  nonneg : 0 ≤ f
  
  sum_range_le (n : ℕ) : ∑ i ∈ .range n, f i ≤ C * n
  
  continuousOn : ContinuousOn G {s | 1 ≤ s.re}
  
  eqOn : EqOn G (fun s ↦ LSeries (fun n : ℕ ↦ (f n : ℂ)) s - A / (s - 1)) {s | 1 < s.re}

namespace IsWienerIkehara

variable {f : ℕ → ℝ} {C A : ℝ} {G : ℂ → ℂ}

lemma C_nonneg (h : IsWienerIkehara f C A G) : 0 ≤ C :=
  (h.nonneg 0).trans (by simpa using h.sum_range_le 1)

end IsWienerIkehara

namespace WienerIkehara

section FourierSeminorm

variable (ψ : 𝓢(ℝ, ℂ)) (u : ℝ)

abbrev fourierSeminorm : ℝ := (𝓕 ψ).seminorm ℝ 0 0 + (𝓕 ψ).seminorm ℝ 2 0

lemma fourierSeminorm_nonneg : 0 ≤ fourierSeminorm ψ := by
  positivity

lemma continuous_fourierSeminorm : Continuous fourierSeminorm := by
  have h1 := (schwartz_withSeminorms ℝ ℝ ℂ).continuous_seminorm ⟨0, 0⟩
  have h2 := (schwartz_withSeminorms ℝ ℝ ℂ).continuous_seminorm ⟨2, 0⟩
  have hF : Continuous (𝓕 : 𝓢(ℝ, ℂ) → 𝓢(ℝ, ℂ)) := ContinuousFourier.continuous_fourier
  exact (h1.comp hF).add (h2.comp hF)

lemma norm_fourier_le_fourierSeminorm_mul : ‖𝓕 ψ u‖ ≤ fourierSeminorm ψ * (1 + u ^ 2)⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : (0 : ℝ) < 1 + u ^ 2), fourierSeminorm]
  have h := norm_pow_mul_le_seminorm ℝ (𝓕 ψ) 2 u
  rw [Real.norm_eq_abs, sq_abs] at h
  linarith [norm_le_seminorm ℝ (𝓕 ψ) u]

lemma norm_term_mul_le (x : ℝ) (f : ℕ → ℂ) (n : ℕ) :
    ‖term f 1 n * 𝓕 ψ ((2 * π)⁻¹ * log (n / x))‖ ≤
      fourierSeminorm ψ * (‖f n‖ / n * (1 + ((2 * π)⁻¹ * log (n / x)) ^ 2)⁻¹) := by
  have hF := norm_fourier_le_fourierSeminorm_mul ψ ((2 * π)⁻¹ * log (n / x))
  have hT : ‖term f 1 n‖ ≤ ‖f n‖ / n := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [term_of_ne_zero hn]
      simp [norm_div]
  rw [norm_mul]
  calc ‖term f 1 n‖ * ‖𝓕 ψ ((2 * π)⁻¹ * log (n / x))‖
      ≤ (‖f n‖ / n) * (fourierSeminorm ψ * (1 + ((2 * π)⁻¹ * log (n / x)) ^ 2)⁻¹) :=
        mul_le_mul hT hF (norm_nonneg _) (by positivity)
    _ = _ := by ring

lemma norm_setIntegral_fourier_le (x : ℝ) :
    ‖∫ u in Ici (-log x), 𝓕 ψ ((2 * π)⁻¹ * u)‖ ≤
      fourierSeminorm ψ * ∫ u, (1 + ((2 * π)⁻¹ * u) ^ 2)⁻¹ := by
  have hint : Integrable fun u : ℝ ↦ fourierSeminorm ψ * (1 + ((2 * π)⁻¹ * u) ^ 2)⁻¹ :=
    (integrable_inv_one_add_sq.comp_mul_left' (by positivity)).const_mul _
  rw [← integral_const_mul]
  exact (norm_integral_le_of_norm_le hint.integrableOn
    (.of_forall fun u ↦ norm_fourier_le_fourierSeminorm_mul ψ _)).trans
    (setIntegral_le_integral hint
      (.of_forall fun _ ↦ mul_nonneg (fourierSeminorm_nonneg ψ) (by positivity)))

end FourierSeminorm

section Weight

def weight (t : ℝ) : ℝ := (t * (1 + ((2 * π)⁻¹ * log t) ^ 2))⁻¹

variable {a c t x : ℝ} {n : ℕ}

lemma weight_nonneg (ht : 0 ≤ t) : 0 ≤ weight t := by rw [weight]; positivity

lemma hasDerivAt_weight (ht : t ≠ 0) : HasDerivAt weight
    (-((2 * π)⁻¹ ^ 2 * (log t + 1) ^ 2 + (1 - (2 * π)⁻¹) * (1 + (2 * π)⁻¹)) * weight t ^ 2) t := by
  have : HasDerivAt (fun t ↦ t * (1 + ((2 * π)⁻¹ * log t) ^ 2))
      (1 + 2 * (2 * π)⁻¹ ^ 2 * log t + ((2 * π)⁻¹ * log t) ^ 2) t := by
    have h2 : HasDerivAt (fun t ↦ 1 + ((2 * π)⁻¹ * log t) ^ 2)
        (2 * ((2 * π)⁻¹ * log t) * ((2 * π)⁻¹ * t⁻¹)) t := by
      have h1 := (((hasDerivAt_log ht).const_mul (2 * π)⁻¹).pow 2).const_add 1
      refine h1.congr_deriv ?_
      push_cast
      ring
    have h3 := (hasDerivAt_id t).mul h2
    refine h3.congr_deriv ?_
    simp only [id]
    field_simp
    ring
  have hne : t * (1 + ((2 * π)⁻¹ * log t) ^ 2) ≠ 0 := mul_ne_zero ht (by positivity)
  have h4 := this.inv hne
  unfold weight
  refine h4.congr_deriv ?_
  field_simp
  ring

lemma antitoneOn_weight : AntitoneOn weight (Ioi 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi _)
    (fun _ _ ↦ (hasDerivAt_weight (by grind)).continuousAt.continuousWithinAt)
    (fun _ _ ↦ (hasDerivAt_weight (fun _ ↦ by simp_all)).hasDerivWithinAt)
    fun x _ ↦ ?_
  have : 0 < 1 - (2 * π)⁻¹ := by grind [two_le_pi, inv_lt_one_of_one_lt₀]
  simp only [neg_mul, Left.neg_nonpos_iff]
  positivity

lemma integrableOn_mul_weight_div (hc : 0 < c) :
    IntegrableOn (fun t ↦ a * weight (t / c)) (Ici 0) := by
  have (t) (ht : 0 < t) :
      t⁻¹ • (a * c * (1 + ((2 * π)⁻¹ * (log t - log c)) ^ 2)⁻¹) = a * weight (t / c) := by
    simp [weight, log_div ht.ne' hc.ne', field]
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  exact ((integrableOn_comp_log_Ioi_zero _).2
    (((integrable_inv_one_add_mul_sq (by positivity)).comp_sub_right _).const_mul _)).congr_fun
    (fun t ht ↦ this t ht) measurableSet_Ioi

lemma antitoneOn_inv_mul_weight_div (hx : 0 < x) :
    AntitoneOn (fun t ↦ x⁻¹ * weight (t / x)) (Ioc 0 n) := by
  intro u hu v hv huv
  dsimp only
  gcongr
  exact antitoneOn_weight (div_pos hu.1 hx) (div_pos hv.1 hx) (by gcongr)

lemma integrableOn_inv_mul_weight_div (hx : 0 < x) :
    IntegrableOn (fun t ↦ x⁻¹ * weight (t / x)) (Icc 0 n) :=
  .mono_set (integrableOn_mul_weight_div (by positivity)) Icc_subset_Ici_self

lemma inv_mul_weight_div (hx : x ≠ 0) :
    x⁻¹ * weight (t / x) = (t * (1 + ((2 * π)⁻¹ * log (t / x)) ^ 2))⁻¹ := by
  grind [weight]

lemma inv_mul_weight_div_le_one (hx : x ≠ 0) (ht : 1 ≤ t) : x⁻¹ * weight (t / x) ≤ 1 := by
  rw [inv_mul_weight_div hx]
  exact inv_le_one_of_one_le₀ <| one_le_mul_of_one_le_of_one_le ht <|
    le_add_of_nonneg_right (sq_nonneg _)

lemma antitone_ite_weight (hx : 0 < x) :
    Antitone fun i : ℕ ↦ if i = 0 then (1 : ℝ) else x⁻¹ * weight (i / x) := by
  intro i j hij
  rcases eq_or_ne j 0 with rfl | hj
  · grind
  simp only [hj, ↓reduceIte]
  split_ifs with hi
  · exact inv_mul_weight_div_le_one hx.ne' (mod_cast by grind)
  · gcongr
    exact antitoneOn_weight (mem_Ioi.mpr (by positivity)) (mem_Ioi.mpr (by positivity)) (by gcongr)

lemma sum_range_ite_weight_le (hx : 1 ≤ x) :
    ∑ i ∈ .range n, (if i = 0 then 1 else x⁻¹ * weight (i / x)) ≤
      1 + ∫ t in Ioi 0, weight t := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  rcases n with _ | m
  · simpa using add_nonneg zero_le_one
      (setIntegral_nonneg measurableSet_Ioi fun t ht ↦ weight_nonneg ht.le)
  simp only [Finset.sum_range_succ', Nat.add_one_ne_zero, ↓reduceIte]
  rw [add_comm _ (1 : ℝ)]
  gcongr
  calc
    _ ≤ ∫ t in 0..m, x⁻¹ * weight (t / x) := by
      simpa using @AntitoneOn.sum_le_integral_of_integrableOn 0 m (fun t ↦ x⁻¹ * weight (t / x))
        (by simpa using antitoneOn_inv_mul_weight_div hx₀)
        (by simpa using integrableOn_inv_mul_weight_div hx₀)
    _ = ∫ t in 0..m / x, weight t := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div weight hx₀.ne',
        zero_div, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hx₀.ne', one_mul]
    _ ≤ ∫ t in Ioi 0, weight t := by
      rw [intervalIntegral.integral_of_le (by positivity)]
      exact setIntegral_mono_set
        (by simpa using
          (integrableOn_mul_weight_div (a := 1) zero_lt_one).mono_set Ioi_subset_Ici_self)
        (eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) fun t ht ↦ weight_nonneg ht.le)
        (Filter.Eventually.of_forall Ioc_subset_Ioi_self)

end Weight

section Statistics

variable (f : ℕ → ℝ) (A : ℝ) (σ : ℝ) (φ : 𝓢(ℝ, ℂ)) (x : ℝ)

def smoothedSum : ℂ := ∑' n, term (fun n : ℕ ↦ (f n : ℂ)) σ n * φ ((2 * π)⁻¹ * log (n / x))

def poleTerm : ℂ :=
  A * ↑(x ^ (1 - σ)) * ∫ u in Ici (-log x), rexp (-u * (σ - 1)) * φ ((2 * π)⁻¹ * u)

def remainder : ℂ := smoothedSum f σ φ x - poleTerm A σ φ x

lemma poleTerm_one : poleTerm A 1 φ x = A * ∫ u in Ici (-log x), φ ((2 * π)⁻¹ * u) := by
  simp [poleTerm]

end Statistics

variable {f : ℕ → ℝ} {C A : ℝ} {G : ℂ → ℂ} (h : IsWienerIkehara f C A G)

section FourierIdentities

variable {x σ : ℝ} (ψ : 𝓢(ℝ, ℂ)) (hx : 0 < x) (hσ : 1 < σ)

include h hx hσ in
lemma smoothedSum_fourier_eq :
    smoothedSum f σ (𝓕 ψ) x = ∫ t : ℝ, LSeries (fun n : ℕ ↦ (f n : ℂ)) (σ + t * I) * ψ t * x ^ (t * I) :=
  calc
    _ = ∑' n, ∫ t, term (fun n : ℕ ↦ (f n : ℂ)) σ n * 𝐞 (-((2 * π)⁻¹ * log (n / x) * t)) • ψ t := by
      simp [smoothedSum, fourier_coe, fourier_eq, integral_const_mul]
    _ = ∫ t, ∑' n, _ := by
      refine integral_tsum_of_summable_integral_norm (fun n ↦ ?_) ?_
      · exact (ψ.integrable.norm.const_mul ‖term (fun n : ℕ ↦ (f n : ℂ)) σ n‖).mono' (by fun_prop)
          (.of_forall fun t ↦ by simp)
      · simpa [integral_const_mul] using (LSeriesSummable_of_sum_range_le_and_nonneg
          h.sum_range_le h.nonneg (by simpa using hσ)).norm.mul_right (∫ t, ‖ψ t‖)
    _ = _ := by
      congr with t
      rw [LSeries, mul_assoc, ← tsum_mul_right]
      congr with n
      by_cases hn : n = 0
      · simp_all
      have hn' : (0 : ℝ) < n := by positivity
      have harg : -((2 * π)⁻¹ * log (n / x) * t) = t * log x / (2 * π) - t * log n / (2 * π) := by
        rw [log_div hn'.ne' hx.ne']
        ring
      rw [harg, AddChar.map_sub_eq_div, Circle.smul_def, Circle.coe_div,
        fourierChar_mul_log_div_two_pi hx, fourierChar_mul_log_div_two_pi hn']
      simp [cpow_add, field, *]

include hx hσ in
lemma poleTerm_fourier_eq :
    poleTerm A σ (𝓕 ψ) x = A * ∫ t, (1 / (σ + t * I - 1)) * ψ t * x ^ (t * I) := by
  have hint : IntegrableOn (fun u ↦ rexp (-u * (σ - 1))) (Ici (-log x)) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine (exp_neg_integrableOn_Ioi (-log x) (sub_pos.mpr hσ)).congr_fun
      (fun u _ ↦ by simp only; congr 1; ring) measurableSet_Ioi
  rw [poleTerm, mul_assoc]
  congr 1
  calc
    _ = ↑(x ^ (1 - σ)) * ∫ u in Ici (-log x),
        ∫ t, (rexp (-u * (σ - 1)) : ℂ) • 𝐞 (-(t * ((2 * π)⁻¹ * u))) • ψ t := by
      simp_rw [fourier_coe, fourier_real_eq, ← smul_eq_mul, ← integral_smul]
    _ = ↑(x ^ (1 - σ)) * ∫ t, ∫ u in Ici (-log x), _ :=
      congr(_ * $(integral_integral_swap ((Integrable.mul_prod hint ψ.integrable.norm).mono'
        (by fun_prop) (.of_forall fun ⟨u, t⟩ ↦ by simp [Complex.norm_exp]))))
    _ = _ := by
      rw [← integral_const_mul]
      congr with t
      simp_rw [Circle.smul_def, smul_smul, smul_eq_mul, integral_mul_const]
      have hI : ∫ u in Ici (-log x), (rexp (-u * (σ - 1)) : ℂ) * 𝐞 (-(t * ((2 * π)⁻¹ * u))) =
          ∫ u in Ioi (-log x), cexp (-(σ - 1 + t * I) * u) := by
        rw [integral_Ici_eq_integral_Ioi]
        congr with u
        push_cast [fourierChar_apply, ← Complex.exp_add]
        congr
        field
      have hx' : (x : ℂ) ≠ 0 := mod_cast hx.ne'
      rw [← mul_assoc, hI, integral_cexp_neg_mul_Ioi_neg_log hx (by simpa using hσ),
        ofReal_cpow hx.le, mul_div_assoc', ← cpow_add _ _ hx']
      push_cast
      rw [show 1 - (σ : ℂ) + (σ - 1 + t * I) = t * I by ring]
      ring

variable {ψ} in
include h hx hσ in

lemma remainder_fourier_eq (hψ : HasCompactSupport ψ) :
    remainder f A σ (𝓕 ψ) x = ∫ t : ℝ, G (σ + t * I) * ψ t * x ^ (t * I) := by
  have hσt (t : ℝ) : 1 < (σ + t * I).re := by simpa using hσ
  have (t : ℝ) : (σ : ℂ) + t * I - 1 ≠ 0 := ne_zero_of_re_pos (by simpa using hσ)
  have hcpow : Continuous fun t : ℝ ↦ (x : ℂ) ^ (t * I) :=
    (by fun_prop : Continuous fun t : ℝ ↦ (t : ℂ) * I).const_cpow (Or.inl (by simp [hx.ne']))
  have hGc : Continuous fun t : ℝ ↦ G (σ + t * I) :=
    h.continuousOn.comp_continuous (by fun_prop) fun t ↦ (hσt t).le
  have hint₁ : Integrable fun t : ℝ ↦ G (σ + t * I) * ψ t * x ^ (t * I) :=
    ((hGc.mul ψ.continuous).mul hcpow).integrable_of_hasCompactSupport hψ.mul_left.mul_right
  have hint₂ : Integrable fun t : ℝ ↦ A * (1 / (σ + t * I - 1) * ψ t * x ^ (t * I)) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) hψ.mul_left.mul_right.mul_left
  rw [remainder, smoothedSum_fourier_eq h ψ hx hσ, poleTerm_fourier_eq ψ hx hσ,
    sub_eq_iff_eq_add, ← integral_const_mul, ← integral_add hint₁ hint₂]
  exact integral_congr_ae (.of_forall fun t ↦ by grind [h.eqOn (hσt t)])

end FourierIdentities

section LimitingFourierIdentity

variable {x : ℝ} (Ψ : 𝓢(ℝ, ℂ)) (hx : 1 ≤ x)

include h hx in
lemma bound_sum_log_range (n : ℕ) :
    ∑ i ∈ .range n, ‖f i‖ / i * (1 + ((2 * π)⁻¹ * log (i / x)) ^ 2)⁻¹ ≤
      C * (1 + ∫ t in Ioi 0, weight t) := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have := h.C_nonneg
  calc
    _ ≤ ∑ i ∈ .range n, ‖f i‖ * (if i = 0 then 1 else x⁻¹ * weight (i / x)) := by
      gcongr 1 with i
      by_cases i = 0 <;> simp [*, weight, field]
    _ ≤ ∑ i ∈ .range n, C * (if i = 0 then 1 else x⁻¹ * weight (i / x)) :=
      Finset.sum_mul_le_sum_mul_of_sum_range_le
        (fun k _ ↦ by simpa [mul_comm, Real.norm_of_nonneg (h.nonneg _)] using h.sum_range_le k)
        (fun i ↦ by
          unfold weight
          simp only [Pi.zero_apply]
          positivity)
        ((antitone_ite_weight hx₀).antitoneOn _)
    _ ≤ C * (1 + ∫ t in Ioi 0, weight t) := by
      rw [← Finset.mul_sum]
      gcongr
      exact sum_range_ite_weight_le hx

include h hx in
lemma summable_sum_log_range :
    Summable fun n ↦ ‖f n‖ / n * (1 + ((2 * π)⁻¹ * log (n / x)) ^ 2)⁻¹ :=
  summable_of_sum_range_le (fun _ ↦ by positivity)
    fun n ↦ by simpa using bound_sum_log_range h hx n

include h hx in
lemma tendsto_smoothedSum :
    Tendsto (smoothedSum f · (𝓕 Ψ) x) (𝓝[>] 1) (𝓝 (smoothedSum f 1 (𝓕 Ψ) x)) := by
  simp only [smoothedSum]
  refine tendsto_tsum_of_dominated_convergence
    ((summable_sum_log_range h hx).mul_left (fourierSeminorm Ψ)) (fun n ↦ ?_) ?_
  · refine (Continuous.tendsto ?_ 1).mono_left nhdsWithin_le_nhds
    rcases eq_or_ne n 0 with rfl | hn
    · simpa [term] using continuous_const
    · simp only [term, hn, ↓reduceIte]
      exact (continuous_const.div ((by fun_prop : Continuous fun σ : ℝ ↦ (σ : ℂ)).const_cpow
        (Or.inl (by simp [hn]))) (fun σ ↦ by simp [hn])).mul continuous_const
  · refine eventually_nhdsWithin_of_forall fun σ (hσ : 1 < σ) n ↦ ?_
    refine le_trans ?_ ((norm_term_mul_le Ψ x (fun n : ℕ ↦ (f n : ℂ)) n).trans_eq (by simp))
    simp only [norm_mul]
    gcongr
    exact norm_term_le_of_re_le_re _ (by simpa using hσ.le) n

include hx in
lemma tendsto_poleTerm :
    Tendsto (poleTerm A · (𝓕 Ψ) x) (𝓝[>] 1) (𝓝 (poleTerm A 1 (𝓕 Ψ) x)) := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  apply Tendsto.mul
  · exact (Continuous.tendsto (by fun_prop (disch := simp [hx₀.ne'])) 1).mono_left
      nhdsWithin_le_nhds
  refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ x * ‖𝓕 Ψ ((2 * π)⁻¹ * t)‖)
    (.of_forall fun _ ↦ Continuous.aestronglyMeasurable (by fun_prop)) ?_
    (((𝓕 Ψ).integrable.comp_mul_left' (by positivity)).norm.const_mul x).restrict
    (.of_forall fun t ↦ (Continuous.tendsto (by fun_prop) 1).mono_left nhdsWithin_le_nhds)
  filter_upwards [Ioo_mem_nhdsGT one_lt_two] with σ ⟨hσ₁, hσ₂⟩
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t (ht : -log x ≤ t)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (exp_nonneg _)]
  gcongr
  calc
    rexp (-t * (σ - 1)) ≤ rexp (log x) := exp_le_exp.mpr (by nlinarith [log_nonneg hx])
    _ = x := exp_log hx₀

include h in
lemma tendsto_remainder_one_fourier_of_hasCompactSupport (hΨ : HasCompactSupport Ψ) :
    Tendsto (remainder f A 1 (𝓕 Ψ)) atTop (𝓝 0) := by
  refine (tendsto_integral_cpow_mul_I_smul_atTop fun t ↦ G (1 + t * I) * Ψ t).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with x hx
  have hcpow : Continuous fun t : ℝ ↦ (x : ℂ) ^ (t * I) :=
    (by fun_prop : Continuous fun t : ℝ ↦ (t : ℂ) * I).const_cpow
      (Or.inl (by simp [(zero_lt_one.trans_le hx).ne']))
  have hcont : ContinuousOn (fun σ : ℝ ↦ ∫ t : ℝ, G (σ + t * I) * Ψ t * x ^ (t * I)) (Ici 1) := by
    refine continuousOn_integral_of_compact_support hΨ.isCompact ?_ fun σ t _ ht ↦ by
      simp [image_eq_zero_of_notMem_tsupport ht]
    refine ((h.continuousOn.comp (by fun_prop) fun p hp ↦ ?_).mul
      (Ψ.continuous.comp continuous_snd).continuousOn).mul (hcpow.comp continuous_snd).continuousOn
    simpa using (mem_prod.mp hp).1
  rw [remainder, tendsto_nhds_unique_of_eventuallyEq
    ((tendsto_smoothedSum h Ψ hx).sub (tendsto_poleTerm Ψ hx))
    ((hcont 1 self_mem_Ici).tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self))
    (eventuallyEq_nhdsWithin_iff.mpr <| .of_forall fun σ hσ ↦
      remainder_fourier_eq h (by linarith) hσ hΨ)]
  simp only [ofReal_one, smul_eq_mul]
  congr with t
  ring

end LimitingFourierIdentity

section LimitingFourierIdentitySchwartz

variable (Ψ : 𝓢(ℝ, ℂ)) {x : ℝ} (hx : 1 ≤ x)

include h hx in
lemma summable_term_mul : Summable fun n ↦ ‖term (fun n : ℕ ↦ (f n : ℂ)) 1 n * 𝓕 Ψ ((2 * π)⁻¹ * log (n / x))‖ :=
  .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_term_mul_le Ψ x (fun n : ℕ ↦ (f n : ℂ)))
    (by simpa using (summable_sum_log_range h hx).const_smul (fourierSeminorm Ψ))

include h hx in

lemma remainder_one_fourier_sub (φ φ' : 𝓢(ℝ, ℂ)) :
    remainder f A 1 (𝓕 (φ - φ')) x = remainder f A 1 (𝓕 φ) x - remainder f A 1 (𝓕 φ') x := by
  have hs (ψ : 𝓢(ℝ, ℂ)) := (summable_term_mul h ψ hx).of_norm
  have hi (ψ : 𝓢(ℝ, ℂ)) : IntegrableOn (fun u ↦ 𝓕 ψ ((2 * π)⁻¹ * u)) (Ici (-log x)) :=
    ((𝓕 ψ).integrable.comp_mul_left' (by positivity)).integrableOn
  simp only [remainder, smoothedSum, poleTerm_one, fourier_sub, sub_apply, mul_sub, ofReal_one]
  rw [Summable.tsum_sub (hs φ) (hs φ'), integral_sub (hi φ) (hi φ')]
  ring

include h in

lemma exists_norm_remainder_one_le :
    ∃ K, ∀ (φ : 𝓢(ℝ, ℂ)) {x : ℝ}, 1 ≤ x → ‖remainder f A 1 (𝓕 φ) x‖ ≤ fourierSeminorm φ * K := by
  refine ⟨C * (1 + ∫ t in Ioi 0, weight t) + |A| * ∫ u, (1 + ((2 * π)⁻¹ * u) ^ 2)⁻¹,
    fun φ x hx ↦ ?_⟩
  have h₁ : ‖smoothedSum f 1 (𝓕 φ) x‖ ≤
      fourierSeminorm φ * (C * (1 + ∫ t in Ioi 0, weight t)) := by
    rw [smoothedSum, ofReal_one]
    refine (norm_tsum_le_tsum_norm (summable_term_mul h φ hx)).trans ?_
    calc
      _ ≤ ∑' n, fourierSeminorm φ * (‖f n‖ / n * (1 + ((2 * π)⁻¹ * log (n / x)) ^ 2)⁻¹) :=
        (summable_term_mul h φ hx).tsum_mono
          ((summable_sum_log_range h hx).mul_left _)
          fun n ↦ (norm_term_mul_le φ x (fun n : ℕ ↦ (f n : ℂ)) n).trans_eq (by simp)
      _ ≤ _ := by
        rw [tsum_mul_left]
        exact mul_le_mul_of_nonneg_left (tsum_le_of_sum_range_le (fun _ ↦ by positivity)
          (bound_sum_log_range h hx)) (fourierSeminorm_nonneg φ)
  have h₂ : ‖poleTerm A 1 (𝓕 φ) x‖ ≤
      fourierSeminorm φ * (|A| * ∫ u, (1 + ((2 * π)⁻¹ * u) ^ 2)⁻¹) := by
    simp only [poleTerm_one, norm_mul, norm_real, norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (norm_setIntegral_fourier_le φ x) (abs_nonneg A)).trans_eq
      (by ring)
  grind [remainder, norm_sub_le]

include h in
lemma tendsto_remainder_one_fourier : Tendsto (remainder f A 1 (𝓕 Ψ)) atTop (𝓝 0) := by
  obtain ⟨K, hK⟩ := exists_norm_remainder_one_le h
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨φ, hφQ : _ < ε / 2, hφcs⟩ := SchwartzMap.dense_hasCompactSupport.inter_open_nonempty
    {φ | fourierSeminorm (Ψ - φ) * K < ε / 2}
    (isOpen_lt ((continuous_fourierSeminorm.comp (by fun_prop)).mul continuous_const)
      continuous_const)
    ⟨Ψ, by simpa [fourierSeminorm] using half_pos hε⟩
  filter_upwards [eventually_ge_atTop 1, Metric.tendsto_nhds.mp
    (tendsto_remainder_one_fourier_of_hasCompactSupport h φ hφcs) (ε / 2)
    (half_pos hε)] with x hx hφ
  rw [dist_zero_right] at hφ ⊢
  grind [remainder_one_fourier_sub h hx Ψ φ, norm_sub_norm_le, hK (Ψ - φ) hx]

end LimitingFourierIdentitySchwartz

section Smooth

variable {ψ : ℝ → ℂ} (hsmooth : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ)
    (hplus : tsupport ψ ⊆ Ioi 0)

include hsmooth hsupp hplus in

lemma exists_fourier_eq : ∃ g : 𝓢(ℝ, ℂ), ∀ y > 0, 𝓕 g ((2 * π)⁻¹ * log y) = y * ψ y := by
  let k x := rexp (2 * π * x) * ψ (exp (2 * π * x))
  have hk : ContDiff ℝ ∞ k := by
    have : ContDiff ℝ ∞ fun x ↦ rexp (2 * π * x) := by fun_prop
    exact (ofRealCLM.contDiff.comp this).mul (hsmooth.comp this)
  have hk' : HasCompactSupport k := by
    have := (hsupp.comp_exp fun h₀ ↦ lt_irrefl (0:ℝ) (Set.mem_Ioi.mp (hplus h₀))).comp_smul two_pi_pos.ne'
    simpa using! this.mul_left
  refine ⟨𝓕⁻ (hk'.toSchwartzMap hk), fun y hy ↦ ?_⟩
  simp only [fourier_fourierInv_eq, HasCompactSupport.toSchwartzMap_toFun, k]
  field_simp
  simp [exp_log hy]

include h hsmooth hsupp hplus in

lemma tendsto_sum_div_smooth : Tendsto (fun x ↦ (∑' n, f n * ψ (n / x)) / x)
    atTop (𝓝 (A * ∫ y in Ioi 0, ψ y)) := by
  have hψ₀ : ψ =ᶠ[𝓝 0] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h₀ ↦ lt_irrefl (0:ℝ) (Set.mem_Ioi.mp (hplus h₀))
  obtain ⟨g, hg⟩ := exists_fourier_eq hsmooth hsupp hplus
  have key : ∀ᶠ x in atTop,
      remainder f A 1 (𝓕 g) x = ∑' n, f n * ψ (n / x) / x - A * ∫ y in Ioi 0, ψ y := by
    filter_upwards [eventually_gt_atTop 0, tendsto_inv_atTop_zero.eventually
      (eventually_setIntegral_Ioi_eq_of_eventuallyEq_zero (μ := volume) hψ₀)] with x hx hint
    simp only [remainder, smoothedSum, poleTerm_one, ← hint, ofReal_one]
    congr 1
    · refine tsum_congr fun n ↦ ?_
      rcases eq_or_ne n 0 with rfl | hn
      · simp [hψ₀.self_of_nhds]
      rw [hg _ (by positivity)]
      simp [term, hn, field]
    · rw [integral_Ici_eq_integral_Ioi, show x⁻¹ = rexp (-log x) by rw [Real.exp_neg, exp_log hx],
        ← integral_comp_exp_Ioi]
      exact congr(_ * $(setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
        rw [real_smul, ← hg _ (exp_pos u), Real.log_exp]))
  simpa [tendsto_sub_nhds_zero_iff, tsum_div_const] using
    (tendsto_remainder_one_fourier h g).congr' key

end Smooth

include h in

lemma tendsto_sum_div_smooth_real {Ψ : ℝ → ℝ} (hsmooth : ContDiff ℝ ∞ Ψ)
    (hsupp : HasCompactSupport Ψ) (hplus : tsupport Ψ ⊆ Ioi 0) :
    Tendsto (fun x ↦ (∑' n, f n * Ψ (n / x)) / x) atTop (𝓝 (A * ∫ y in Ioi 0, Ψ y)) := by
  have := (continuous_re.tendsto _).comp (tendsto_sum_div_smooth h
    (ofRealCLM.contDiff.comp hsmooth) (hsupp.comp_left rfl)
    (by rwa [tsupport, support_comp_eq]; simp))
  simp only [comp_apply, ofRealCLM_apply, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] at this
  exact_mod_cast this

lemma exists_cutoff {a b c d : ℝ} (ha : 0 ≤ a) (hab : a < b) (hbc : b ≤ c) (hcd : c < d) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ioi 0 ∧
      (Icc b c).indicator 1 ≤ ψ ∧ ψ ≤ (Ioo a d).indicator 1 ∧
      ∫ y in Ioi 0, ψ y ∈ Icc (c - b) (d - a) := by
  obtain ⟨ψ, hψ, hcs, hts, hle, hle', hint⟩ :=
    Real.exists_contDiff_indicator_Icc_le_le_indicator_Ioo hab hbc hcd
  have hts' : tsupport ψ ⊆ Ioi 0 := hts.trans fun y hy ↦ ha.trans_lt hy.1
  refine ⟨ψ, hψ, hcs, hts', hle, hle', ?_⟩
  rwa [setIntegral_eq_integral_of_forall_compl_eq_zero
    fun y hy ↦ image_eq_zero_of_notMem_tsupport fun h' ↦ hy (hts' h')]

include h in

theorem _root_.IsWienerIkehara.A_nonneg : 0 ≤ A := by
  obtain ⟨ψ, hψ, hcs, hts, hle, -, ⟨hint, -⟩⟩ :=
    exists_cutoff zero_le_one one_lt_two (by norm_num : (2 : ℝ) ≤ 3) (by norm_num : (3 : ℝ) < 4)
  have hψ₀ (y : ℝ) : 0 ≤ ψ y := (indicator_nonneg (fun _ _ ↦ zero_le_one) y).trans (hle y)
  refine nonneg_of_mul_nonneg_left (ge_of_tendsto
    (tendsto_sum_div_smooth_real h hψ hcs hts) ?_) (by linarith)
  filter_upwards [eventually_ge_atTop 0] with x hx
  exact div_nonneg (tsum_nonneg fun n ↦ mul_nonneg (h.nonneg n) (hψ₀ _)) hx

include h in
lemma eventually_lt_sum_range_div {c : ℝ} (hc : c < A) :
    ∀ᶠ N : ℕ in atTop, c < (∑ i ∈ .range N, f i) / N := by
  have hg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), c < A * (1 - 3 * ε) := by
    have : ContinuousWithinAt (fun ε ↦ A * (1 - 3 * ε)) (Ioi 0) 0 := by fun_prop
    exact this (Ioi_mem_nhds (by grind))
  obtain ⟨ε, hcε, hε, hε'⟩ := (hg.and (Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 3))).exists
  obtain ⟨ψ, hψ, hcs, hts, -, hle, ⟨hint, -⟩⟩ :=
    exists_cutoff hε.le (by linarith : ε < 2 * ε) (by linarith) (by linarith : 1 - ε < 1)
  filter_upwards [(tendsto_sum_div_smooth_real h hψ hcs hts).comp
    tendsto_natCast_atTop_atTop (Ioi_mem_nhds (by nlinarith [h.A_nonneg])
    (a := c)), eventually_gt_atTop 0] with N hN _
  have hN₀ : (0 : ℝ) < N := by norm_cast
  refine hN.trans_le ?_
  simp only [comp_apply]
  grw [(hle.trans (indicator_le_indicator_of_subset (by grind : Ioo ε 1 ⊆ Ico 0 1) (by simp))) _,
    tsum_mul_indicator_Ico_natCast_div (hx := hN₀), zero_mul, one_mul, Nat.ceil_zero,
    Nat.ceil_natCast, Nat.Ico_zero_eq_range]
  exacts [h.nonneg _, hcs.summable_mul_natCast_div f hN₀.ne', (hasCompactSupport_indicator
    (isCompact_Icc.closure_of_subset Ico_subset_Icc_self)).summable_mul_natCast_div f hN₀.ne']

include h in
lemma eventually_sum_range_div_lt {c : ℝ} (hc : A < c) :
    ∀ᶠ N : ℕ in atTop, (∑ i ∈ .range N, f i) / N < c := by
  have hg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), A + 2 * C * ε + ε < c := by
    have : ContinuousWithinAt (fun ε ↦ A + 2 * C * ε + ε) (Ioi 0) 0 := by fun_prop
    exact this (Iio_mem_nhds (by grind))
  obtain ⟨ε, hcε, hε, hε'⟩ := (hg.and (Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4))).exists
  obtain ⟨ψ, hψ, hcs, hts, hle, -, ⟨-, hint⟩⟩ :=
    exists_cutoff hε.le (by linarith : ε < 2 * ε) (by linarith) (by linarith : 1 < 1 + ε)
  have hcψ : A * ∫ y in Ioi 0, ψ y < c - 2 * C * ε - ε := by nlinarith [h.A_nonneg]
  filter_upwards [(tendsto_sum_div_smooth_real h hψ hcs hts).comp
    tendsto_natCast_atTop_atTop (Iio_mem_nhds hcψ), eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat C).eventually (gt_mem_nhds hε)] with N hN _ hN'
  have hN₀ : (0 : ℝ) < N := by norm_cast
  have hsum : ∑ i ∈ .Ico ⌈2 * ε * N⌉₊ N, f i = ∑' n, f n * indicator (Ico (2 * ε) 1) 1 (n / N) := by
    rw [tsum_mul_indicator_Ico_natCast_div (hx := hN₀), one_mul, Nat.ceil_natCast]
  grw [← Finset.sum_range_add_sum_Ico _ (by rw [Nat.ceil_le]; nlinarith : ⌈2 * ε * N⌉₊ ≤ N),
    add_div, hsum, ((indicator_le_indicator_of_subset Ico_subset_Icc_self
    (by simp)).trans hle) _, (by exact hN : (∑' n, f n * ψ (n / N)) / N < _),
    h.sum_range_le, Nat.ceil_lt_add_one, mul_add, add_div, mul_one, hN']
  · field_simp
    grind
  · exact h.C_nonneg
  · positivity
  exacts [h.nonneg _, (hasCompactSupport_indicator
    (isCompact_Icc.closure_of_subset Ico_subset_Icc_self)).summable_mul_natCast_div f hN₀.ne',
    hcs.summable_mul_natCast_div f hN₀.ne']

include h in

theorem tendsto_sum_range_div : Tendsto (fun N ↦ (∑ i ∈ .range N, f i) / N) atTop (𝓝 A) :=
  tendsto_order.mpr ⟨fun _ ↦ eventually_lt_sum_range_div h, fun _ ↦ eventually_sum_range_div_lt h⟩

include h in

theorem tendsto_sum_div : Tendsto (fun x ↦ (∑ n ∈ .Icc 0 ⌊x⌋₊, f n) / x) atTop (𝓝 A) := by
  have : Tendsto (fun x ↦ (∑ i ∈ .range (⌊x⌋₊ + 1), f i) / (⌊x⌋₊ + 1) * ((⌊x⌋₊ + 1) / x)) atTop
      (𝓝 A) := by
    rw [← mul_one A]
    apply Tendsto.mul
    · simpa [Function.comp_def] using (tendsto_sum_range_div h).comp
        ((tendsto_add_atTop_nat 1).comp tendsto_nat_floor_atTop)
    · convert (tendsto_nat_floor_div_atTop (R := ℝ)).add tendsto_inv_atTop_zero <;> grind
  apply this.congr'
  filter_upwards [eventually_gt_atTop 0] with x
  have : (⌊x⌋₊ : ℝ) + 1 ≠ 0 := by positivity
  rw [Nat.range_eq_Icc_zero_sub_one _ (by lia)]
  simp [field]

end WienerIkehara

end
namespace PNTAux

open Nat hiding log
open ArithmeticFunction.vonMangoldt Filter LSeries Chebyshev Real Finset ZMod Asymptotics
open scoped Topology ArithmeticFunction.vonMangoldt

theorem sum_range_vonMangoldt_le (N : ℕ) : ∑ i ∈ range N, Λ i ≤ (log 4 + 4) * N := by
  rcases eq_or_ne N 0 with rfl | h
  · simp
  grw [range_eq_Icc_zero_sub_one _ h, (by simp : N - 1 = ⌊(N : ℝ) - 1⌋₊), ← psi_eq_sum_Icc,
    psi_le_const_mul_self <| sub_nonneg_of_le <| one_le_cast_iff_ne_zero.mpr h,
    (by linarith : (N : ℝ) - 1 ≤ N)]

theorem isLittleO_psi_sub_theta_id : (ψ - θ) =o[atTop] id := by
  refine isBigO_psi_sub_theta_sqrt.trans_isLittleO ?_
  rw [isLittleO_id_iff_tendsto (by simp)]
  apply ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_sqrt_atTop).congr
  grind

theorem tendsto_sum_residueClass_div_atTop {q : ℕ} [NeZero q]
    {a : ZMod q} (ha : IsUnit a) :
    Tendsto (fun x : ℝ ↦ (∑ n ∈ Icc 0 ⌊x⌋₊, residueClass a n) / x) atTop (𝓝 (φ q)⁻¹) :=
  WienerIkehara.tendsto_sum_div (C := log 4 + 4) (G := LFunctionResidueClassAux a)
    { nonneg := residueClass_nonneg a
      sum_range_le N :=
        (sum_le_sum fun i _ ↦ residueClass_le a i).trans (sum_range_vonMangoldt_le N)
      continuousOn := continuousOn_LFunctionResidueClassAux a
      eqOn s hs := by rw [eqOn_LFunctionResidueClassAux ha hs]; push_cast; ring }

theorem tendsto_sum_modEq_div_atTop {q a : ℕ} [NeZero q]
    (ha : a.Coprime q) :
    Tendsto (fun x : ℝ ↦ (∑ n ∈ Icc 0 ⌊x⌋₊ with n ≡ a [MOD q], Λ n) / x) atTop (𝓝 (φ q)⁻¹) := by
  apply (tendsto_sum_residueClass_div_atTop ((isUnit_iff_coprime a q).mpr ha)).congr
  simp [residueClass, Set.indicator_apply, sum_filter, natCast_eq_natCast_iff]

theorem tendsto_psi_div_atTop : Tendsto (fun x ↦ ψ x / x) atTop (𝓝 1) := by
  simpa [Nat.modEq_one, totient_one, psi_eq_sum_Icc] using
    tendsto_sum_modEq_div_atTop (q := 1) (a := 0) (by simp)

theorem tendsto_theta_div_atTop : Tendsto (fun x ↦ θ x / x) atTop (𝓝 1) := by
  simpa using (tendsto_psi_div_atTop.sub isLittleO_psi_sub_theta_id.tendsto_div_nhds_zero).congr
    fun x ↦ by grind [Pi.sub_apply]

theorem exists_prime_of_theta_lt {a b} (hab : θ a < θ b) :
    ∃ p : ℕ, p.Prime ∧ ↑p ∈ Set.Ioc a b := by
  have : ⌊a⌋₊ ≤ ⌊b⌋₊ := by
    rw [theta_eq_theta_coe_floor a, theta_eq_theta_coe_floor b] at hab
    contrapose! hab
    exact theta_mono (mod_cast hab.le)
  have : θ b = ∑ p ∈ primesLE ⌊b⌋₊ \ primesLE ⌊a⌋₊, log (p : ℝ) + θ a := by
    simp_rw [theta_eq_sum_primesLE, sum_sdiff (primesLE_mono this)]
  obtain ⟨p, hp⟩ : ∃ p, p ∈ ⌊b⌋₊.primesLE \ ⌊a⌋₊.primesLE :=
    nonempty_of_sum_ne_zero <| by simpa [this] using hab.ne'
  simp_rw [Finset.mem_sdiff, mem_primesLE] at hp
  obtain ⟨⟨hpb, hpp⟩, _⟩ := hp
  refine ⟨p, hpp, ?_, ?_⟩
  · grw [lt_floor_add_one a]
    norm_cast
    grind
  · grind [le_floor_iff, one_le_floor_iff]

theorem eventually_exists_prime_mem_Ioc {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ ↑p ∈ Set.Ioc x ((1 + ε) * x) := by
  have : Tendsto (fun x ↦ θ ((1 + ε) * x) / ((1 + ε) * x)) atTop (𝓝 1) :=
    tendsto_theta_div_atTop.comp (tendsto_id.const_mul_atTop (by linarith))
  have : Tendsto (fun x ↦ θ ((1 + ε) * x) / x) atTop (𝓝 (1 + ε)) := by
    convert (this.mul_const (1 + ε)).congr' ?_
    · simp
    · filter_upwards [eventually_gt_atTop 0] with x hx; field_simp [hx.ne']
  have : Tendsto (fun x ↦ (θ ((1 + ε) * x) - θ x) / x) atTop (𝓝 ε) := by
    grind [this.sub tendsto_theta_div_atTop]
  filter_upwards [this.eventually_const_lt hε, eventually_gt_atTop 0] with x _ hx
  exact exists_prime_of_theta_lt (by grind [lt_div_iff₀ hx])

theorem eventually_exists_prime_mem_Ioc_sub {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ ↑p ∈ Set.Ioc ((1 - ε) * x) x := by
  wlog hε1 : ε < 1
  · filter_upwards [this (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num), eventually_ge_atTop 0]
      with x ⟨p, hp, h1, h2⟩ hx
    exact ⟨p, hp, by nlinarith, h2⟩
  filter_upwards [(tendsto_id.const_mul_atTop (by linarith : 0 < 1 - ε)).eventually
    (eventually_exists_prime_mem_Ioc hε), eventually_ge_atTop 0] with x ⟨p, hp, h1, h2⟩ hx
  exact ⟨p, hp, h1, h2.trans (by rw [id_eq]; nlinarith [mul_nonneg (sq_nonneg ε) hx])⟩

theorem isLittleO_sum_vonMangoldt_with_sum_prime_log_with (P : ℕ → Prop) [DecidablePred P] :
    (fun x : ℝ ↦ (∑ n ∈ Ioc 0 ⌊x⌋₊ with P n, Λ n) -
      ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime ∧ P p, log p) =o[atTop] id := by
  refine (IsBigO.of_bound' (.of_forall fun x ↦ ?_)).trans_isLittleO isLittleO_psi_sub_theta_id
  rw [Pi.sub_apply, norm_of_nonneg (sub_nonneg.mpr (theta_le_psi x)),
    psi_sub_theta_eq_sum_not_prime]
  simp_rw [sum_filter, ← sum_sub_distrib, ite_and]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n _ ↦ ?_)
  split_ifs <;> simp [*, ArithmeticFunction.vonMangoldt_apply_prime, abs_of_nonneg]

theorem isLittleO_primeCounting_mul_log_sub_theta :
    (fun x ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ) * log x - θ x) =o[atTop] id := by
  refine (integral_theta_div_log_sq_isLittleO.mul_isBigO (isBigO_refl log atTop)).congr' ?_ ?_
  · filter_upwards [eventually_ge_atTop 2]
    grind [primeCounting_eq_theta_div_log_add_integral, Real.log_pos]
  · filter_upwards [eventually_gt_atTop 1] with x hx
    grind [log_pos hx]

theorem isLittleO_card_prime_with_mul_log_sum_prime_log_with (P : ℕ → Prop) [DecidablePred P] :
    (fun x : ℝ ↦ (#{p ∈ Ioc 0 ⌊x⌋₊ | p.Prime ∧ P p} : ℝ) * log x -
      ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime ∧ P p, log p) =o[atTop] id := by
  refine (IsBigO.of_bound' ?_).trans_isLittleO isLittleO_primeCounting_mul_log_sub_theta
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hnonneg (n : ℕ) (hn : n ∈ Ioc 0 ⌊x⌋₊) : 0 ≤ log x - log n :=
    sub_nonneg.mpr (log_le_log (mod_cast (mem_Ioc.mp hn).1)
      ((Nat.le_floor_iff hx.le).mp (mem_Ioc.mp hn).2))
  rw [← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib, Real.norm_of_nonneg <| sum_nonneg <| by grind]
  calc
    _ ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, _ :=
      sum_le_sum_of_subset_of_nonneg (by grind) (by grind)
    _ = (Nat.primeCounting ⌊x⌋₊ : ℝ) * log x - θ x := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← primesLE_eq_filter_Ioc_zero,
        primesLE_card_eq_primeCounting, theta_eq_sum_primesLE]
    _ ≤ _ := le_norm_self _

theorem tendsto_sum_log_prime_modEq_div_atTop {q a : ℕ} [NeZero q] (ha : a.Coprime q) :
    Tendsto (fun x : ℝ ↦ (∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime ∧ p ≡ a [MOD q], log p) / x) atTop
      (𝓝 (φ q)⁻¹) := by
  have hψ : Tendsto (fun x : ℝ ↦ (∑ n ∈ Ioc 0 ⌊x⌋₊ with n ≡ a [MOD q], Λ n) / x) atTop
      (𝓝 (φ q)⁻¹) :=
    (tendsto_sum_modEq_div_atTop ha).congr fun x ↦ by
      rw [sum_filter, sum_filter, ← add_sum_Ioc_eq_sum_Icc] <;> simp
  simpa using (hψ.sub (isLittleO_sum_vonMangoldt_with_sum_prime_log_with
    (· ≡ a [MOD q])).tendsto_div_nhds_zero).congr <| by grind

theorem isEquivalent_primeCounting :
    (fun x : ℝ ↦ (primeCounting ⌊x⌋₊ : ℝ)) ~[atTop] fun x ↦ x / Real.log x := by
  have h := tendsto_theta_div_atTop.add
    isLittleO_primeCounting_mul_log_sub_theta.tendsto_div_nhds_zero
  rw [add_zero] at h
  rw [isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_gt_atTop 1]; grind [Real.log_pos])]
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1]
  grind [Pi.div_apply, Real.log_pos]

theorem tendsto_card_prime_modEq_mul_log_div_atTop {q a : ℕ} [NeZero q] (ha : a.Coprime q) :
    Tendsto (fun x : ℝ ↦ #{p ∈ Ioc 0 ⌊x⌋₊ | p.Prime ∧ p ≡ a [MOD q]} * Real.log x / x) atTop
      (𝓝 (φ q)⁻¹) := by
  simpa using ((tendsto_sum_log_prime_modEq_div_atTop ha).add
    (isLittleO_card_prime_with_mul_log_sum_prime_log_with
      (· ≡ a [MOD q])).tendsto_div_nhds_zero).congr fun x ↦ by grind

theorem isEquivalent_card_prime_modEq {q a : ℕ} [NeZero q] (ha : a.Coprime q) :
    (fun x : ℝ ↦ (#{p ∈ Ioc 0 ⌊x⌋₊ | p.Prime ∧ p ≡ a [MOD q]} : ℝ)) ~[atTop]
      fun x ↦ x / (φ q * Real.log x) := by
  have hφ : (φ q : ℝ) ≠ 0 := mod_cast (totient_pos.mpr (NeZero.pos q)).ne'
  rw [isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_gt_atTop 1] with x hx
    exact div_ne_zero (by linarith) (mul_ne_zero hφ (Real.log_pos hx).ne'))]
  convert ((tendsto_card_prime_modEq_mul_log_div_atTop ha).const_mul (φ q : ℝ)).congr' ?_
  · field_simp
  · filter_upwards [eventually_gt_atTop 1]
    grind [Pi.div_apply, Real.log_pos]

end PNTAux

namespace K33Up
open OMA.S_erdos_558 Finset

variable {n k : ℕ} (c : Sym2 (Fin n) → Fin k)

def nb (i : Fin k) (v : Fin n) : Finset (Fin n) := (univ.erase v).filter (fun u => c s(v, u) = i)

lemma mem_nb {i : Fin k} {v u : Fin n} : u ∈ nb c i v ↔ u ≠ v ∧ c s(v, u) = i := by
  simp [nb]

lemma col_of_mem {i : Fin k} {v u : Fin n} (h : u ∈ nb c i v) : c s(u, v) = i := by
  rw [Sym2.eq_swap]; exact ((mem_nb c).1 h).2

lemma mem_nb_comm {i : Fin k} {v u : Fin n} : u ∈ nb c i v ↔ v ∈ nb c i u := by
  rw [mem_nb, mem_nb, Sym2.eq_swap]
  exact ⟨fun h => ⟨h.1.symm, h.2⟩, fun h => ⟨h.1.symm, h.2⟩⟩

lemma tri (h : ¬ HasMonoKst c 3 3) (i : Fin k) (v : Fin n) :
    ∑ w ∈ univ.erase v, ((nb c i v ∩ nb c i w).card.choose 3) ≤ (nb c i v).card.choose 3 := by
  classical
  have hs : ∑ w ∈ univ.erase v, ((nb c i v ∩ nb c i w).card.choose 3)
      = ((univ.erase v).sigma fun w => powersetCard 3 (nb c i v ∩ nb c i w)).card := by
    rw [card_sigma]; simp [card_powersetCard]
  rw [hs, ← card_powersetCard]
  refine card_le_card_of_injOn (fun x => x.2) ?_ ?_
  · intro x hx
    simp only [mem_coe, mem_sigma, mem_powersetCard] at hx ⊢
    exact ⟨hx.2.1.trans inter_subset_left, hx.2.2⟩
  · rintro ⟨w, S⟩ hx ⟨w', S'⟩ hx' hS
    simp only at hS
    subst hS
    simp only [mem_coe, mem_sigma, mem_powersetCard, mem_erase, mem_univ, and_true] at hx hx'
    by_contra hne
    have hww : w ≠ w' := fun e => hne (by subst e; rfl)
    apply h
    refine ⟨i, S, {v, w, w'}, ?_, hx.2.2, ?_, ?_⟩
    · rw [disjoint_iff_ne]
      rintro a ha b hb rfl
      have h1 := hx.2.1 ha
      have h2 := hx'.2.1 ha
      simp only [mem_inter] at h1 h2
      simp only [mem_insert, mem_singleton] at hb
      rcases hb with rfl | rfl | rfl
      · exact ((mem_nb c).1 h1.1).1 rfl
      · exact ((mem_nb c).1 h1.2).1 rfl
      · exact ((mem_nb c).1 h2.2).1 rfl
    · have hv : v ∉ ({w, w'} : Finset (Fin n)) := by
        simp only [mem_insert, mem_singleton, not_or]; exact ⟨hx.1.symm, hx'.1.symm⟩
      rw [card_insert_of_notMem hv, card_pair hww]
    · intro u hu t ht
      have h1 := hx.2.1 hu
      have h2 := hx'.2.1 hu
      simp only [mem_inter] at h1 h2
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact col_of_mem c h1.1
      · exact col_of_mem c h1.2
      · exact col_of_mem c h2.2

lemma choose3_real (x : ℕ) : ((x.choose 3 : ℕ) : ℝ) * 6 = (x : ℝ) * (x - 1) * (x - 2) := by
  rcases x with _ | _ | _ | m
  · norm_num [Nat.choose]
  · norm_num [Nat.choose]
  · norm_num [Nat.choose]
  · have h1 := Nat.add_one_mul_choose_eq (m + 2) 2
    have h2 := Nat.add_one_mul_choose_eq (m + 1) 1
    simp only [Nat.choose_one_right] at h2
    have h1' : ((m + 2 + 1 : ℕ) : ℝ) * ((m + 2).choose 2 : ℕ) = ((m + 2 + 1).choose (2 + 1) : ℕ) * (2 + 1 : ℕ) := by
      exact_mod_cast h1
    have h2' : ((m + 1 + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) = ((m + 1 + 1).choose (1 + 1) : ℕ) * (1 + 1 : ℕ) := by
      exact_mod_cast h2
    push_cast at h1' h2' ⊢
    linear_combination (-2) * h1' - ((m:ℝ) + 3) * h2'

lemma ycube_le (x : ℕ) : (max ((x : ℝ) - 2) 0) ^ 3 ≤ ((x.choose 3 : ℕ) : ℝ) * 6 := by
  rw [choose3_real]
  rcases le_or_gt x 2 with hx | hx
  · have : (x : ℝ) - 2 ≤ 0 := by have : (x:ℝ) ≤ 2 := by exact_mod_cast hx
                                 linarith
    rw [max_eq_right this]
    interval_cases x <;> norm_num
  · have hx' : (3 : ℝ) ≤ x := by exact_mod_cast hx
    rw [max_eq_left (by linarith)]
    nlinarith [sq_nonneg ((x:ℝ) - 2)]

lemma cube_ge (d : ℕ) : ((d.choose 3 : ℕ) : ℝ) * 6 ≤ (d : ℝ) ^ 3 := by
  rw [choose3_real]
  rcases le_or_gt d 1 with hd | hd
  · interval_cases d <;> norm_num
  · have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith [sq_nonneg (d:ℝ)]

end K33Up
namespace K33Up
open OMA.S_erdos_558 Finset

variable {n k : ℕ} (c : Sym2 (Fin n) → Fin k)

lemma vertex_bound (h : ¬ HasMonoKst c 3 3) (i : Fin k) (v : Fin n) (s : ℝ) (hs0 : 0 ≤ s)
    (hs : s ^ 3 = n) :
    ∑ w ∈ univ.erase v, ((nb c i v ∩ nb c i w).card : ℝ) ≤ s ^ 2 * (nb c i v).card + 2 * n := by
  set E := univ.erase v with hEdef
  set y : Fin n → ℝ := fun w => max (((nb c i v ∩ nb c i w).card : ℝ) - 2) 0 with hydef
  have hy0 : ∀ w ∈ E, 0 ≤ y w := fun w _ => le_max_right _ _
  have hE : (E.card : ℝ) ≤ n := by
    have : E.card ≤ n := (card_le_univ E).trans (by simp)
    exact_mod_cast this
  have hxy : ∑ w ∈ E, ((nb c i v ∩ nb c i w).card : ℝ) ≤ ∑ w ∈ E, y w + 2 * n := by
    have h1 : ∑ w ∈ E, ((nb c i v ∩ nb c i w).card : ℝ) ≤ ∑ w ∈ E, (y w + 2) :=
      sum_le_sum fun w _ => by
        have := le_max_left (((nb c i v ∩ nb c i w).card : ℝ) - 2) 0
        simp only [hydef]; linarith
    rw [sum_add_distrib, sum_const, nsmul_eq_mul] at h1
    linarith
  have h2 : ∑ w ∈ E, y w ^ 3 ≤ ((nb c i v).card : ℝ) ^ 3 := by
    calc ∑ w ∈ E, y w ^ 3 ≤ ∑ w ∈ E, (((nb c i v ∩ nb c i w).card.choose 3 : ℕ) : ℝ) * 6 :=
          sum_le_sum fun w _ => ycube_le _
      _ = ((∑ w ∈ E, (nb c i v ∩ nb c i w).card.choose 3 : ℕ) : ℝ) * 6 := by
          push_cast; rw [sum_mul]
      _ ≤ (((nb c i v).card.choose 3 : ℕ) : ℝ) * 6 := by
          gcongr
          exact_mod_cast tri c h i v
      _ ≤ _ := cube_ge _
  have hsum3 : 0 ≤ ∑ w ∈ E, y w ^ 3 := sum_nonneg fun w hw => pow_nonneg (hy0 w hw) 3
  have hcube : (∑ w ∈ E, y w) ^ 3 ≤ (s ^ 2 * (nb c i v).card) ^ 3 := by
    calc (∑ w ∈ E, y w) ^ 3 ≤ (E.card : ℝ) ^ 2 * ∑ w ∈ E, y w ^ 3 :=
          pow_sum_le_card_mul_sum_pow hy0 2
      _ ≤ (n : ℝ) ^ 2 * ((nb c i v).card : ℝ) ^ 3 := by
          gcongr
      _ = _ := by rw [← hs]; ring
  have hY0 : 0 ≤ ∑ w ∈ E, y w := sum_nonneg hy0
  have hfin : ∑ w ∈ E, y w ≤ s ^ 2 * (nb c i v).card :=
    (pow_le_pow_iff_left₀ hY0 (by positivity) (by norm_num : (3:ℕ) ≠ 0)).1 hcube
  linarith

lemma paths (i : Fin k) :
    ∑ v, ∑ w ∈ univ.erase v, (nb c i v ∩ nb c i w).card =
      ∑ u, (nb c i u).card * ((nb c i u).card - 1) := by
  classical
  have e1 : ∀ v w : Fin n, (nb c i v ∩ nb c i w).card =
      ∑ u, if v ∈ nb c i u ∧ w ∈ nb c i u then 1 else 0 := by
    intro v w
    rw [← card_filter]
    congr 1
    ext u
    simp only [mem_inter, mem_filter, mem_univ, true_and]
    rw [mem_nb_comm c (v := v), mem_nb_comm c (v := w)]
  simp_rw [e1]
  rw [show (∑ v : Fin n, ∑ w ∈ univ.erase v, ∑ u : Fin n,
        (if v ∈ nb c i u ∧ w ∈ nb c i u then 1 else 0)) =
      ∑ v : Fin n, ∑ u : Fin n, ∑ w ∈ univ.erase v,
        (if v ∈ nb c i u ∧ w ∈ nb c i u then 1 else 0) from
      sum_congr rfl fun v _ => sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  have e2 : ∀ v : Fin n, (∑ w ∈ univ.erase v, if v ∈ nb c i u ∧ w ∈ nb c i u then 1 else 0) =
      if v ∈ nb c i u then (nb c i u).card - 1 else 0 := by
    intro v
    split_ifs with hv
    · simp only [hv, true_and]
      rw [← card_filter]
      have : (univ.erase v).filter (fun w => w ∈ nb c i u) = (nb c i u).erase v := by
        ext w; simp [and_comm]
      rw [this, card_erase_of_mem hv]
    · simp [hv]
  simp_rw [e2]
  rw [sum_ite_mem, univ_inter, sum_const, smul_eq_mul]

lemma color_sum (v : Fin n) : ∑ i, (nb c i v).card = n - 1 := by
  have := card_eq_sum_card_fiberwise (s := univ.erase v) (t := (univ : Finset (Fin k)))
    (f := fun u => c s(v, u)) (fun _ _ => mem_univ _)
  rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin] at this
  rw [this]
  rfl

lemma color_bound (h : ¬ HasMonoKst c 3 3) (i : Fin k) (s : ℝ) (hs0 : 0 ≤ s) (hs3 : s ^ 3 = n)
    (hspos : 0 < s) :
    (∑ v, ((nb c i v).card : ℝ)) ≤ s ^ 5 + 2 * s ^ 4 + s ^ 3 := by
  set D := ∑ v, ((nb c i v).card : ℝ) with hDdef
  have hD0 : 0 ≤ D := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hcast : (∑ v, ((nb c i v).card : ℝ) * (((nb c i v).card : ℝ) - 1)) =
      ∑ v, ∑ w ∈ univ.erase v, ((nb c i v ∩ nb c i w).card : ℝ) := by
    have hp := paths c i
    have : ((∑ v, ∑ w ∈ univ.erase v, (nb c i v ∩ nb c i w).card : ℕ) : ℝ) =
        ((∑ u, (nb c i u).card * ((nb c i u).card - 1) : ℕ) : ℝ) := by rw [hp]
    push_cast at this
    rw [this]
    refine sum_congr rfl fun u _ => ?_
    rcases Nat.eq_zero_or_pos (nb c i u).card with h0 | h0
    · rw [h0]; simp
    · rw [Nat.cast_sub h0]; simp
  have hP : ∑ v, ((nb c i v).card : ℝ) * (((nb c i v).card : ℝ) - 1) ≤
      s ^ 2 * D + 2 * n * n := by
    rw [hcast]
    calc _ ≤ ∑ v : Fin n, (s ^ 2 * ((nb c i v).card : ℝ) + 2 * n) :=
          sum_le_sum fun v _ => vertex_bound c h i v s hs0 hs3
      _ = _ := by rw [sum_add_distrib, ← mul_sum]; simp; ring
  have hCS : D ^ 2 ≤ n * ∑ v, ((nb c i v).card : ℝ) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin n)))
      (f := fun v => ((nb c i v).card : ℝ))
    simpa using this
  have hsq : ∑ v, ((nb c i v).card : ℝ) ^ 2 =
      ∑ v, ((nb c i v).card : ℝ) * (((nb c i v).card : ℝ) - 1) + D := by
    rw [hDdef, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => by ring
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have key : D ^ 2 ≤ n * (s ^ 2 * D + 2 * n * n + D) := by
    rw [hsq] at hCS
    exact hCS.trans (mul_le_mul_of_nonneg_left (by linarith) hn0)
  by_contra hlt
  push_neg at hlt
  rw [← hs3] at key
  have hDpos : 0 < D := lt_of_le_of_lt (by positivity) hlt
  have h1 : D * (2 * s ^ 4) < D * (D - s ^ 5 - s ^ 3) :=
    mul_lt_mul_of_pos_left (by linarith) hDpos
  have hs5 : s ^ 5 ≤ D := by linarith [pow_nonneg hs0 4, pow_nonneg hs0 3]
  have h2 : s ^ 5 * (2 * s ^ 4) ≤ D * (2 * s ^ 4) :=
    mul_le_mul_of_nonneg_right hs5 (by positivity)
  have e1 : s ^ 3 * (s ^ 2 * D + 2 * s ^ 3 * s ^ 3 + D) = s ^ 5 * D + s ^ 3 * D + 2 * (s ^ 5 * s ^ 4) := by ring
  have e2 : D * (D - s ^ 5 - s ^ 3) = D ^ 2 - s ^ 5 * D - s ^ 3 * D := by ring
  have e3 : s ^ 5 * (2 * s ^ 4) = 2 * (s ^ 5 * s ^ 4) := by ring
  rw [e1] at key
  rw [e2] at h1
  rw [e3] at h2
  linarith

theorem upper_forces (k n : ℕ) (hn : (k + 3) ^ 3 ≤ n) : Forces k 3 3 n := by
  intro c
  by_contra h
  set s : ℝ := (n : ℝ) ^ ((1:ℝ) / 3) with hsdef
  have hs0 : 0 ≤ s := by positivity
  have hs3 : s ^ 3 = n := by
    rw [hsdef, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hnpos' : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hspos : 0 < s := by
    rcases hs0.lt_or_eq with h' | h'
    · exact h'
    · have h0 : (n:ℝ) = 0 := by rw [← hs3, ← h']; norm_num
      exact absurd (by exact_mod_cast h0 : n = 0) hnpos'.ne'
  have htot : (∑ i : Fin k, ∑ v, ((nb c i v).card : ℝ)) = (n : ℝ) * ((n : ℝ) - 1) := by
    rw [sum_comm]
    have : ∀ v : Fin n, (∑ i : Fin k, ((nb c i v).card : ℝ)) = (n : ℝ) - 1 := by
      intro v
      have := color_sum c v
      have h' : ((∑ i, (nb c i v).card : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by rw [this]
      push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hnpos'.ne')] at h'
      exact h'
    rw [sum_congr rfl fun v _ => this v]
    simp; ring
  have hk : (n : ℝ) * ((n : ℝ) - 1) ≤ k * (s ^ 5 + 2 * s ^ 4 + s ^ 3) := by
    rw [← htot]
    calc _ ≤ ∑ _i : Fin k, (s ^ 5 + 2 * s ^ 4 + s ^ 3) :=
          sum_le_sum fun i _ => color_bound c h i s hs0 hs3 hspos
      _ = _ := by simp; ring
  rw [← hs3] at hk
  have hs3pos : 0 < s ^ 3 := by positivity
  have hk2 : s ^ 3 - 1 ≤ k * (s + 1) ^ 2 := by
    have e : s ^ 3 * (s ^ 3 - 1) ≤ s ^ 3 * (k * (s + 1) ^ 2) := by
      have : k * (s ^ 5 + 2 * s ^ 4 + s ^ 3) = s ^ 3 * (k * (s + 1) ^ 2) := by ring
      rw [this] at hk; exact hk
    exact le_of_mul_le_mul_left e hs3pos
  have hsk : (k : ℝ) + 3 ≤ s := by
    have : ((k : ℝ) + 3) ^ 3 ≤ s ^ 3 := by
      rw [hs3]; exact_mod_cast hn
    exact (pow_le_pow_iff_left₀ (by positivity) hs0 (by norm_num : (3:ℕ) ≠ 0)).1 this
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hks : (k : ℝ) ≤ s := by linarith
  have : s ^ 3 - 1 - k * (s + 1) ^ 2 ≥ (s - k) * s ^ 2 - 2 * k * s - k - 1 := by nlinarith
  nlinarith [mul_nonneg hk0 hs0, mul_le_mul_of_nonneg_right hks hs0]

end K33Up
namespace K33Low
open OMA.S_erdos_558 Finset

/-- Transfer a symmetric colouring of a finite type without monochromatic `K_{3,3}`
to a non-forcing colouring of `K_m`. -/
lemma not_forces_of {V C : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    (col : V → V → C) (hsym : ∀ x y, col x y = col y x)
    (hfree : ∀ (S T : Finset V), Disjoint S T → S.card = 3 → T.card = 3 →
      ∀ γ : C, ¬ (∀ u ∈ S, ∀ v ∈ T, col u v = γ))
    {K m : ℕ} (hK : Fintype.card C ≤ K) (hm : m ≤ Fintype.card V) : ¬ Forces K 3 3 m := by
  intro hF
  let e : Fin m ↪ V := (Fin.castLEEmb hm).trans (Fintype.equivFin V).symm.toEmbedding
  let g : C ↪ Fin K := (Fintype.equivFin C).toEmbedding.trans (Fin.castLEEmb hK)
  let c : Sym2 (Fin m) → Fin K :=
    Sym2.lift ⟨fun x y => g (col (e x) (e y)), fun x y => by dsimp only; rw [hsym]⟩
  obtain ⟨i, S, T, hST, hS, hT, hc⟩ := hF c
  obtain ⟨u0, hu0⟩ := card_pos.1 (by omega : 0 < S.card)
  obtain ⟨v0, hv0⟩ := card_pos.1 (by omega : 0 < T.card)
  refine hfree (S.map e) (T.map e) ?_ (by simp [hS]) (by simp [hT]) (col (e u0) (e v0)) ?_
  · rw [disjoint_map]; exact hST
  · intro u hu v hv
    simp only [mem_map] at hu hv
    obtain ⟨u', hu', rfl⟩ := hu
    obtain ⟨v', hv', rfl⟩ := hv
    apply g.injective
    have h1 := hc u' hu' v' hv'
    have h2 := hc u0 hu0 v0 hv0
    simp only [c, Sym2.lift_mk] at h1 h2
    rw [h1, h2]

/-- Three distinct roots of a quadratic with nonzero leading coefficient do not exist. -/
lemma quad_three {K : Type*} [Field K] (u b c y1 y2 y3 : K) (hu : u ≠ 0)
    (h12 : y1 ≠ y2) (h13 : y1 ≠ y3) (h23 : y2 ≠ y3)
    (e1 : u * y1 ^ 2 + b * y1 + c = 0) (e2 : u * y2 ^ 2 + b * y2 + c = 0)
    (e3 : u * y3 ^ 2 + b * y3 + c = 0) : False := by
  have f12 : (y1 - y2) * (u * (y1 + y2) + b) = 0 := by linear_combination e1 - e2
  have f13 : (y1 - y3) * (u * (y1 + y3) + b) = 0 := by linear_combination e1 - e3
  have g12 := (mul_eq_zero.1 f12).resolve_left (sub_ne_zero.2 h12)
  have g13 := (mul_eq_zero.1 f13).resolve_left (sub_ne_zero.2 h13)
  have : u * (y2 - y3) = 0 := by linear_combination g12 - g13
  exact h23 (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hu))

/-- Two "norm" equations with distinct shifts force a quadratic equation (Lemma 2 of ARS). -/
lemma two_norm {K : Type*} [Field K] (a1 a2 a1' a2' b1 b2 Y Z : K)
    (h1 : (Y + a1) * (Z + a1') = b1) (h2 : (Y + a2) * (Z + a2') = b2) :
    (-(a1' - a2')) * Y ^ 2 + ((b1 - b2 - a1 * a1' + a2 * a2') + a1' * (a1 - a2) - a1 * (a1' - a2')) * Y
      + (a1 * ((b1 - b2 - a1 * a1' + a2 * a2') + a1' * (a1 - a2)) - b1 * (a1 - a2)) = 0 := by
  linear_combination (a1 - a2) * h1 - (Y + a1) * h1 + (Y + a1) * h2

end K33Low
namespace K33Low
open Finset

section FieldAlg
variable {K : Type*} [Field K] (q : ℕ) [Fact q.Prime] [CharP K q]

lemma ne_zero_of_norm_eq {lam X x d : K} (hl : lam ≠ 0) (hx : x ≠ 0) (hd : d ≠ 0)
    (h : X ^ (q + 1) = lam * (x * d)) : X ≠ 0 := by
  rintro rfl
  rw [zero_pow (Nat.succ_ne_zero q)] at h
  exact (mul_ne_zero hl (mul_ne_zero hx hd)) h.symm

lemma shift_eq {lam X x Di D3 di d3 : K} (hl : lam ≠ 0) (hx : x ≠ 0) (hd3 : d3 ≠ 0)
    (hne : Di ≠ D3) (h3 : (X + D3) ^ (q + 1) = lam * (x * d3))
    (hi : (X + Di) ^ (q + 1) = lam * (x * di)) :
    ((X + D3)⁻¹ + (Di - D3)⁻¹) * ((X + D3)⁻¹ ^ q + (Di - D3)⁻¹ ^ q) =
      di / (d3 * (Di - D3) ^ (q + 1)) := by
  have hX3 : X + D3 ≠ 0 := ne_zero_of_norm_eq q hl hx hd3 h3
  have hD : Di - D3 ≠ 0 := sub_ne_zero.2 hne
  set Y := (X + D3)⁻¹ with hY
  set α := (Di - D3)⁻¹ with hα
  have key : X + Di = (X + D3) * (Di - D3) * (Y + α) := by
    rw [hY, hα]; field_simp; ring
  have hfrob : (Y + α) ^ (q + 1) = (Y + α) * (Y ^ q + α ^ q) := by
    rw [pow_succ, add_pow_char, mul_comm]
  rw [← hfrob]
  rw [key, mul_pow, mul_pow, h3] at hi
  have hpow : (Di - D3) ^ (q + 1) ≠ 0 := pow_ne_zero _ hD
  field_simp
  have hlx : lam * x ≠ 0 := mul_ne_zero hl hx
  apply mul_left_cancel₀ hlx
  linear_combination hi

lemma quad_of_norms {lam : K} {D1 D2 D3 d1 d2 d3 X x : K} (hl : lam ≠ 0) (hx : x ≠ 0)
    (hd3 : d3 ≠ 0) (h13 : D1 ≠ D3) (h23 : D2 ≠ D3)
    (e1 : (X + D1) ^ (q + 1) = lam * (x * d1)) (e2 : (X + D2) ^ (q + 1) = lam * (x * d2))
    (e3 : (X + D3) ^ (q + 1) = lam * (x * d3)) :
    let a1 := (D1 - D3)⁻¹
    let a2 := (D2 - D3)⁻¹
    let b1 := d1 / (d3 * (D1 - D3) ^ (q + 1))
    let b2 := d2 / (d3 * (D2 - D3) ^ (q + 1))
    let Y := (X + D3)⁻¹
    (-(a1 ^ q - a2 ^ q)) * Y ^ 2 + ((b1 - b2 - a1 * a1 ^ q + a2 * a2 ^ q) + a1 ^ q * (a1 - a2)
      - a1 * (a1 ^ q - a2 ^ q)) * Y
      + (a1 * ((b1 - b2 - a1 * a1 ^ q + a2 * a2 ^ q) + a1 ^ q * (a1 - a2)) - b1 * (a1 - a2)) = 0 := by
  intro a1 a2 b1 b2 Y
  exact two_norm a1 a2 (a1 ^ q) (a2 ^ q) b1 b2 Y (Y ^ q)
    (shift_eq q hl hx hd3 h13 e3 e1) (shift_eq q hl hx hd3 h23 e3 e2)

/-- Lemma 2 of Alon–Rónyai–Szabó: three distinct `(D_i,d_i)` have at most two common
solutions `(X,x)` of `N(X + D_i) = λ x d_i`, where `N(X) = X^(q+1)`. -/
lemma norm_three {lam : K} (hl : lam ≠ 0)
    {D1 D2 D3 d1 d2 d3 X1 X2 X3 x1 x2 x3 : K}
    (hd1 : d1 ≠ 0) (hd2 : d2 ≠ 0) (hd3 : d3 ≠ 0)
    (hx1 : x1 ≠ 0) (hx2 : x2 ≠ 0) (hx3 : x3 ≠ 0)
    (hS12 : D1 = D2 → d1 ≠ d2) (hS13 : D1 = D3 → d1 ≠ d3) (hS23 : D2 = D3 → d2 ≠ d3)
    (hT12 : X1 = X2 → x1 ≠ x2) (hT13 : X1 = X3 → x1 ≠ x3) (hT23 : X2 = X3 → x2 ≠ x3)
    (e11 : (X1 + D1) ^ (q + 1) = lam * (x1 * d1)) (e21 : (X1 + D2) ^ (q + 1) = lam * (x1 * d2))
    (e31 : (X1 + D3) ^ (q + 1) = lam * (x1 * d3))
    (e12 : (X2 + D1) ^ (q + 1) = lam * (x2 * d1)) (e22 : (X2 + D2) ^ (q + 1) = lam * (x2 * d2))
    (e32 : (X2 + D3) ^ (q + 1) = lam * (x2 * d3))
    (e13 : (X3 + D1) ^ (q + 1) = lam * (x3 * d1)) (e23 : (X3 + D2) ^ (q + 1) = lam * (x3 * d2))
    (e33 : (X3 + D3) ^ (q + 1) = lam * (x3 * d3)) : False := by
  have dist : ∀ {Da Db da db : K}, (Da = Db → da ≠ db) →
      (X1 + Da) ^ (q + 1) = lam * (x1 * da) → (X1 + Db) ^ (q + 1) = lam * (x1 * db) → Da ≠ Db := by
    intro Da Db da db hab ea eb hD
    apply hab hD
    rw [hD, eb] at ea
    exact (mul_left_cancel₀ hx1 (mul_left_cancel₀ hl ea)).symm
  have h12 : D1 ≠ D2 := dist hS12 e11 e21
  have h13 : D1 ≠ D3 := dist hS13 e11 e31
  have h23 : D2 ≠ D3 := dist hS23 e21 e31
  have q1 := quad_of_norms q hl hx1 hd3 h13 h23 e11 e21 e31
  have q2 := quad_of_norms q hl hx2 hd3 h13 h23 e12 e22 e32
  have q3 := quad_of_norms q hl hx3 hd3 h13 h23 e13 e23 e33
  simp only at q1 q2 q3
  have hu : -((D1 - D3)⁻¹ ^ q - (D2 - D3)⁻¹ ^ q) ≠ 0 := by
    rw [neg_ne_zero, sub_ne_zero]
    intro h
    have h' : frobenius K q (D1 - D3)⁻¹ = frobenius K q (D2 - D3)⁻¹ := by
      simpa [frobenius_def] using h
    have := frobenius_inj K q h'
    rw [inv_inj] at this
    exact h12 (sub_left_inj.1 this)
  have Ydist : ∀ {Xa Xb xa xb : K}, (Xa = Xb → xa ≠ xb) →
      (Xa + D1) ^ (q + 1) = lam * (xa * d1) → (Xb + D1) ^ (q + 1) = lam * (xb * d1) →
      (Xa + D3)⁻¹ ≠ (Xb + D3)⁻¹ := by
    intro Xa Xb xa xb hab ea eb hY
    rw [inv_inj, add_left_inj] at hY
    apply hab hY
    rw [hY, eb] at ea
    exact (mul_right_cancel₀ hd1 (mul_left_cancel₀ hl ea)).symm
  exact quad_three _ _ _ _ _ _ hu (Ydist hT12 e11 e12) (Ydist hT13 e11 e13) (Ydist hT23 e12 e13)
    q1 q2 q3

end FieldAlg
end K33Low
namespace K33Low
open OMA.S_erdos_558 Finset

section Constr
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] (p r : ℕ) [Fact p.Prime] [Fact r.Prime]
  [CharP F p]

/-- Two-digit base-`r` encoding of residues mod `p`. -/
def e1 (a : (ZMod p)ˣ) : ZMod r := (((a : ZMod p).val / r : ℕ) : ZMod r)
def e2 (a : (ZMod p)ˣ) : ZMod r := (((a : ZMod p).val % r : ℕ) : ZMod r)
def gcol (a b : (ZMod p)ˣ) : ZMod r := e1 p r a * e1 p r b - e2 p r a - e2 p r b

lemma enc_inj (hr : p ≤ r ^ 2) {a b : (ZMod p)ˣ} (h1 : e1 p r a = e1 p r b)
    (h2 : e2 p r a = e2 p r b) : a = b := by
  have hrpos : 0 < r := (Fact.out : r.Prime).pos
  have lt1 : ∀ x : (ZMod p)ˣ, (x : ZMod p).val / r < r := fun x => by
    rw [Nat.div_lt_iff_lt_mul hrpos]
    have := ZMod.val_lt (x : ZMod p)
    nlinarith
  unfold e1 at h1; unfold e2 at h2
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (lt1 a), Nat.mod_eq_of_lt (lt1 b)] at h1
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_mod, Nat.mod_mod] at h2
  apply Units.ext
  apply ZMod.val_injective
  rw [← Nat.div_add_mod (a : ZMod p).val r, ← Nat.div_add_mod (b : ZMod p).val r, h1, h2]

lemma gcol_c4 (hr : p ≤ r ^ 2) {a a' b b' : (ZMod p)ˣ} (ha : a ≠ a') (hb : b ≠ b') {z : ZMod r}
    (h1 : gcol p r a b = z) (h2 : gcol p r a b' = z) (h3 : gcol p r a' b = z)
    (h4 : gcol p r a' b' = z) : False := by
  unfold gcol at h1 h2 h3 h4
  have k : (e1 p r a - e1 p r a') * (e1 p r b - e1 p r b') = 0 := by
    linear_combination h1 - h2 - h3 + h4
  rcases mul_eq_zero.1 k with k | k
  · have k1 := sub_eq_zero.1 k
    have k2 : e2 p r a = e2 p r a' := by rw [k1] at h1; linear_combination h3 - h1
    exact ha (enc_inj p r hr k1 k2)
  · have k1 := sub_eq_zero.1 k
    have k2 : e2 p r b = e2 p r b' := by rw [k1] at h1; linear_combination h2 - h1
    exact hb (enc_inj p r hr k1 k2)

/-- The embedding `𝔽_p → F`. -/
abbrev ι : ZMod p →+* F := ZMod.castHom (dvd_refl p) F

lemma ι_inj : Function.Injective (ι (F := F) p) := (ι p).injective

lemma ι_ne (a : (ZMod p)ˣ) : ι (F := F) p a ≠ 0 := by
  rw [Ne, ← map_zero (ι (F := F) p)]
  exact fun h => a.ne_zero (ι_inj p h)

lemma ι_frob (a : ZMod p) : (ι (F := F) p a) ^ p = ι p a := by
  rw [← map_pow, ZMod.pow_card]

abbrev Lam := {y : F // y ≠ 0 ∧ y ^ p = y}

variable {p} in
lemma norm_mem (hF : Fintype.card F = p ^ 2) {Z : F} (hZ : Z ≠ 0) (a b : (ZMod p)ˣ) :
    Z ^ (p + 1) / (ι p a * ι p b) ≠ 0 ∧ (Z ^ (p + 1) / (ι p a * ι p b)) ^ p =
      Z ^ (p + 1) / (ι p a * ι p b) := by
  refine ⟨div_ne_zero (pow_ne_zero _ hZ) (mul_ne_zero (ι_ne p a) (ι_ne p b)), ?_⟩
  rw [div_pow, mul_pow, ι_frob, ι_frob, ← pow_mul]
  congr 1
  have hZ2 : Z ^ (p ^ 2) = Z := by rw [← hF]; exact FiniteField.pow_card Z
  calc Z ^ ((p + 1) * p) = Z ^ (p ^ 2) * Z ^ p := by rw [← pow_add]; ring_nf
    _ = Z ^ (p + 1) := by rw [hZ2, pow_succ, mul_comm]

variable {p} in
noncomputable def col (hF : Fintype.card F = p ^ 2) (u v : F × (ZMod p)ˣ) : Lam (F := F) p ⊕ ZMod r :=
  if h : u.1 + v.1 = 0 then Sum.inr (gcol p r u.2 v.2)
  else Sum.inl ⟨(u.1 + v.1) ^ (p + 1) / (ι p u.2 * ι p v.2), norm_mem hF h u.2 v.2⟩

variable {p}

lemma col_symm (hF : Fintype.card F = p ^ 2) (u v : F × (ZMod p)ˣ) :
    col r hF u v = col r hF v u := by
  unfold col
  by_cases h : u.1 + v.1 = 0
  · have h' : v.1 + u.1 = 0 := by rw [add_comm]; exact h
    rw [dif_pos h, dif_pos h']
    congr 1; unfold gcol; ring
  · have h' : ¬ v.1 + u.1 = 0 := by rw [add_comm]; exact h
    rw [dif_neg h, dif_neg h']
    congr 1; apply Subtype.ext; simp only; rw [add_comm, mul_comm]

lemma col_inl (hF : Fintype.card F = p ^ 2) {u v : F × (ZMod p)ˣ} {lam : Lam (F := F) p}
    (h : col r hF u v = Sum.inl lam) :
    (v.1 + u.1) ^ (p + 1) = lam.1 * (ι p v.2 * ι p u.2) := by
  unfold col at h
  by_cases h0 : u.1 + v.1 = 0
  · rw [dif_pos h0] at h; cases h
  · rw [dif_neg h0] at h
    have := congrArg Subtype.val (Sum.inl_injective h)
    simp only at this
    rw [← this, add_comm, mul_comm (ι p v.2), div_mul_cancel₀]
    exact mul_ne_zero (ι_ne p _) (ι_ne p _)

lemma col_inr (hF : Fintype.card F = p ^ 2) {u v : F × (ZMod p)ˣ} {z : ZMod r}
    (h : col r hF u v = Sum.inr z) : u.1 + v.1 = 0 ∧ gcol p r u.2 v.2 = z := by
  unfold col at h
  by_cases h0 : u.1 + v.1 = 0
  · rw [dif_pos h0] at h; exact ⟨h0, Sum.inr_injective h⟩
  · rw [dif_neg h0] at h; cases h

lemma snd_ne {u w : F × (ZMod p)ˣ} (h : u ≠ w) (h1 : u.1 = w.1) : ι (F := F) p u.2 ≠ ι p w.2 := by
  intro h2
  exact h (Prod.ext h1 (Units.ext (ι_inj p h2)))

lemma col_free (hF : Fintype.card F = p ^ 2) (hr : p ≤ r ^ 2) :
    ∀ (S T : Finset (F × (ZMod p)ˣ)), Disjoint S T → S.card = 3 → T.card = 3 →
      ∀ γ : Lam (F := F) p ⊕ ZMod r, ¬ (∀ u ∈ S, ∀ v ∈ T, col r hF u v = γ) := by
  intro S T _ hS hT γ hall
  obtain ⟨s1, s2, s3, h12, h13, h23, rfl⟩ := card_eq_three.1 hS
  obtain ⟨t1, t2, t3, g12, g13, g23, rfl⟩ := card_eq_three.1 hT
  have H : ∀ u ∈ ({s1, s2, s3} : Finset _), ∀ v ∈ ({t1, t2, t3} : Finset _),
      col r hF u v = γ := hall
  simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq] at H
  obtain ⟨⟨c11, c12, c13⟩, ⟨c21, c22, c23⟩, ⟨c31, c32, c33⟩⟩ := H
  rcases γ with lam | z
  · have dS : ∀ {u w : F × (ZMod p)ˣ}, u ≠ w → u.1 = w.1 → ι p u.2 ≠ ι p w.2 :=
      fun h h1 => snd_ne h h1
    exact norm_three p lam.2.1 (ι_ne p s1.2) (ι_ne p s2.2) (ι_ne p s3.2)
      (ι_ne p t1.2) (ι_ne p t2.2) (ι_ne p t3.2)
      (dS h12) (dS h13) (dS h23) (dS g12) (dS g13) (dS g23)
      (col_inl r hF c11) (col_inl r hF c21) (col_inl r hF c31)
      (col_inl r hF c12) (col_inl r hF c22) (col_inl r hF c32)
      (col_inl r hF c13) (col_inl r hF c23) (col_inl r hF c33)
  · obtain ⟨a11, b11⟩ := col_inr r hF c11
    obtain ⟨a12, b12⟩ := col_inr r hF c12
    obtain ⟨a21, b21⟩ := col_inr r hF c21
    obtain ⟨a22, b22⟩ := col_inr r hF c22
    have hs : s1.1 = s2.1 := by linear_combination a11 - a21
    have ht : t1.1 = t2.1 := by linear_combination a11 - a12
    have hs' : s1.2 ≠ s2.2 := fun h => h12 (Prod.ext hs h)
    have ht' : t1.2 ≠ t2.2 := fun h => g12 (Prod.ext ht h)
    exact gcol_c4 p r hr hs' ht' b11 b12 b21 b22

lemma card_lam (hp : 1 < p) : Fintype.card (Lam (F := F) p) ≤ p - 1 := by
  classical
  rw [Fintype.card_subtype]
  have hne := FiniteField.X_pow_card_sub_X_ne_zero F hp
  have hsub : (univ.filter fun y : F => y ≠ 0 ∧ y ^ p = y) ⊆
      ((Polynomial.X ^ p - Polynomial.X : Polynomial F).roots.toFinset).erase 0 := by
    intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy
    rw [mem_erase, Multiset.mem_toFinset, Polynomial.mem_roots hne]
    refine ⟨hy.1, ?_⟩
    simp [hy.2]
  have h0 : (0 : F) ∈ (Polynomial.X ^ p - Polynomial.X : Polynomial F).roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
    simp [zero_pow (by omega : p ≠ 0)]
  calc _ ≤ _ := card_le_card hsub
    _ = _ := card_erase_of_mem h0
    _ ≤ p - 1 := by
      apply Nat.sub_le_sub_right
      calc _ ≤ Multiset.card (Polynomial.X ^ p - Polynomial.X : Polynomial F).roots :=
            Multiset.toFinset_card_le _
        _ ≤ _ := Polynomial.card_roots' _
        _ = p := FiniteField.X_pow_card_sub_X_natDegree_eq F hp

theorem lower_generic (hF : Fintype.card F = p ^ 2) (hr : p ≤ r ^ 2) {k m : ℕ}
    (hk : p - 1 + r ≤ k) (hm : m ≤ p ^ 2 * (p - 1)) : ¬ Forces k 3 3 m := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  refine not_forces_of (col r hF) (col_symm r hF) (col_free r hF hr) ?_ ?_
  · rw [Fintype.card_sum, ZMod.card]
    have := card_lam (F := F) hp
    omega
  · rw [Fintype.card_prod, hF, ZMod.card_units]; exact hm

end Constr
end K33Low
namespace K33Asym
open OMA.S_erdos_558 Filter Asymptotics Topology

lemma R_le (k : ℕ) : R k 3 3 ≤ (k + 3) ^ 3 := Nat.sInf_le (K33Up.upper_forces k _ le_rfl)

lemma R_gt (k p r : ℕ) (hp : p.Prime) (hr' : r.Prime) (hr : p ≤ r ^ 2) (hk : p - 1 + r ≤ k) :
    p ^ 2 * (p - 1) < R k 3 3 := by
  haveI := Fact.mk hp; haveI := Fact.mk hr'
  by_contra h; push_neg at h
  have hmem : Forces k 3 3 (R k 3 3) :=
    Nat.sInf_mem (s := {m : ℕ | Forces k 3 3 m}) ⟨_, K33Up.upper_forces k _ le_rfl⟩
  classical
  letI : Fintype (GaloisField p 2) := Fintype.ofFinite _
  have hF : Fintype.card (GaloisField p 2) = p ^ 2 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p 2 two_ne_zero
  exact K33Low.lower_generic (F := GaloisField p 2) r hF hr hk h hmem

lemma upper_tend : ∀ b : ℝ, 1 < b → ∀ᶠ k : ℕ in atTop, (R k 3 3 : ℝ) / (k : ℝ) ^ 3 < b := by
  intro b hb
  have ht : Tendsto (fun k : ℕ => (1 + 3 / (k : ℝ)) ^ 3) atTop (𝓝 1) := by
    have := ((tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_const_div_atTop_nhds_zero_nat (3 : ℝ))).pow 3
    simpa using this
  filter_upwards [ht.eventually (gt_mem_nhds hb), eventually_ge_atTop 1] with k hk hk1
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  calc (R k 3 3 : ℝ) / (k : ℝ) ^ 3 ≤ ((k : ℝ) + 3) ^ 3 / (k : ℝ) ^ 3 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast R_le k
    _ = (1 + 3 / (k : ℝ)) ^ 3 := by field_simp
    _ < b := hk

lemma lower_tend : ∀ a : ℝ, a < 1 → ∀ᶠ k : ℕ in atTop, a < (R k 3 3 : ℝ) / (k : ℝ) ^ 3 := by
  intro a ha
  set δ : ℝ := min ((1 - a) / 18) (1 / 4) with hδdef
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ4 : δ ≤ 1 / 4 := min_le_right _ _
  have hδa : δ ≤ (1 - a) / 18 := min_le_left _ _
  have hx : Tendsto (fun k : ℕ => (1 - δ) * (k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by linarith)
  filter_upwards [hx.eventually (PNTAux.eventually_exists_prime_mem_Ioc_sub hδ),
    eventually_ge_atTop (⌈(4 / δ) ^ 2⌉₊ + 1)] with k ⟨p, hp, hp1, hp2⟩ hkN
  have hk2 : (4 / δ) ^ 2 ≤ (k : ℝ) := by
    have := Nat.le_ceil ((4 / δ) ^ 2)
    have : ((⌈(4 / δ) ^ 2⌉₊ : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : ⌈(4 / δ) ^ 2⌉₊ ≤ k)
    linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  set s := Real.sqrt k with hsdef
  have hs4 : 4 / δ ≤ s := by
    have := Real.sqrt_le_sqrt hk2
    rwa [Real.sqrt_sq (by positivity)] at this
  have hds : 4 ≤ s * δ := (div_le_iff₀ hδ).1 hs4
  have h16 : 16 ≤ 4 / δ := by rw [le_div_iff₀ hδ]; linarith
  have hss : s * s = k := Real.mul_self_sqrt hk0
  have hsq : (Nat.sqrt k : ℝ) ≤ s := Real.nat_sqrt_le_real_sqrt
  set m := Nat.sqrt k + 1 with hm
  have hm2 : 2 * (m : ℝ) ≤ δ * k := by
    have : (m : ℝ) = Nat.sqrt k + 1 := by rw [hm]; push_cast; ring
    rw [this, ← hss]; nlinarith
  have hdk : 1 ≤ δ * k := by rw [← hss]; nlinarith
  obtain ⟨r, hr, hmr, hr2⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  have hpk : (p : ℝ) ≤ k := by nlinarith
  have hpk' : p ≤ k := by exact_mod_cast hpk
  have hpr : p ≤ r ^ 2 := by
    have h1 : k < m ^ 2 := Nat.lt_succ_sqrt' k
    have h2 : m ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left hmr.le 2
    omega
  have hprk : p + r ≤ k := by
    have : (r : ℝ) ≤ 2 * m := by exact_mod_cast hr2
    have : (p : ℝ) + r ≤ k := by nlinarith
    exact_mod_cast this
  have hR := R_gt k p r hp hr hpr (by omega)
  have hp1' : 1 ≤ p := hp.one_lt.le
  have hRr : (p : ℝ) ^ 2 * ((p : ℝ) - 1) < (R k 3 3 : ℝ) := by
    have : ((p ^ 2 * (p - 1) : ℕ) : ℝ) < R k 3 3 := by exact_mod_cast hR
    rwa [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp1', Nat.cast_one] at this
  have hlow : (1 - 3 * δ) * k ≤ (p : ℝ) - 1 := by nlinarith
  have hnn : 0 ≤ (1 - 3 * δ) * (k : ℝ) := mul_nonneg (by linarith) hk0
  have hcube : ((1 - 3 * δ) * k) ^ 3 ≤ ((p : ℝ) - 1) ^ 3 := pow_le_pow_left₀ hnn hlow 3
  have hpm : ((p : ℝ) - 1) ^ 3 ≤ (p : ℝ) ^ 2 * ((p : ℝ) - 1) := by
    have h0 : (0 : ℝ) ≤ (p : ℝ) - 1 := by linarith [hlow]
    nlinarith [mul_nonneg h0 h0]
  have hbern : 1 - 9 * δ ≤ (1 - 3 * δ) ^ 3 := by nlinarith [sq_nonneg δ, mul_pos hδ hδ]
  have hkpos : (0 : ℝ) < k := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    linarith
  have hk3 : (0 : ℝ) < (k : ℝ) ^ 3 := by positivity
  rw [lt_div_iff₀ hk3]
  have : a * (k : ℝ) ^ 3 < (1 - 9 * δ) * (k : ℝ) ^ 3 := by
    apply mul_lt_mul_of_pos_right _ hk3; linarith
  calc a * (k : ℝ) ^ 3 < (1 - 9 * δ) * (k : ℝ) ^ 3 := this
    _ ≤ (1 - 3 * δ) ^ 3 * (k : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hbern hk3.le
    _ = ((1 - 3 * δ) * k) ^ 3 := by ring
    _ ≤ _ := hcube
    _ ≤ _ := hpm
    _ ≤ _ := hRr.le

theorem K33_equiv : (fun k : ℕ => (R k 3 3 : ℝ)) ~[atTop] (fun k : ℕ => (k : ℝ) ^ 3) := by
  apply isEquivalent_of_tendsto_one
  rw [tendsto_order]
  exact ⟨fun a ha => by simpa only [Pi.div_apply] using lower_tend a ha,
    fun b hb => by simpa only [Pi.div_apply] using upper_tend b hb⟩

end K33Asym

private theorem e558_r2_h3 : OMA.R_erdos_558_R2.H3 := K33Asym.K33_equiv

end R2H3

section R2H4

open scoped BigOperators Pointwise
open Filter Asymptotics OMA.S_erdos_558

namespace OMA.Erdos558H4

open MvPolynomial

/-- Each row must have a factor of valuation less than one if one variable has
valuation greater than one. Distinct rows would require distinct such variables. -/
private theorem mem_valuationSubring_of_products {F L : Type*} [Field F] [Field L]
    {n : ℕ} (a : Fin n → Fin n → F) (ha : ∀ j, Function.Injective (fun i => a i j))
    (c : F →+* L) (V : ValuationSubring L) (hc : ∀ v, c v ∈ V)
    (x : Fin n → L) (hx : ∀ i, (∏ j, (x j - c (a i j))) ∈ V) :
    ∀ j, x j ∈ V := by
  classical
  by_contra! h
  obtain ⟨j₀, hj₀⟩ := h
  have hlarge (i : Fin n) : 1 < V.valuation (x j₀ - c (a i j₀)) := by
    refine lt_of_not_ge (fun h => hj₀ ?_)
    have hm := (V.valuation_le_one_iff _).mp h
    simpa using V.add_mem _ _ hm (hc (a i j₀))
  have hsmall (i : Fin n) : ∃ j, (x j - c (a i j)) ∈ V.nonunits := by
    by_contra! h
    have hh : ∀ j, 1 ≤ V.valuation (x j - c (a i j)) :=
      fun j => le_of_not_gt (h j)
    have hprod := Finset.prod_lt_prod (f := fun _ : Fin n => (1 : V.ValueGroup))
      (fun _ _ => zero_lt_one) (fun j (_ : j ∈ Finset.univ) => hh j)
      ⟨j₀, Finset.mem_univ _, hlarge i⟩
    rw [Finset.prod_const_one, ← map_prod] at hprod
    exact hprod.not_ge ((V.valuation_le_one_iff _).mpr (hx i))
  choose j hj using hsmall
  have hinj : Function.Injective j := by
    intro i i' he
    by_contra hne
    have hcoeff : a i' (j i) - a i (j i) ≠ 0 :=
      sub_ne_zero.mpr (fun h => hne ((ha _ h).symm))
    have hm := V.nonunits.sub_mem (hj i) (show x (j i) - c (a i' (j i)) ∈ V.nonunits by
      rw [he]; exact hj i')
    have hmem : c (a i' (j i) - a i (j i)) ∈ V.nonunits := by
      rw [map_sub]
      rwa [sub_sub_sub_cancel_left] at hm
    rw [V.mem_nonunits_iff_or, map_eq_zero, ← map_inv₀] at hmem
    exact hmem.elim hcoeff (fun h => h (hc _))
  obtain ⟨i, hi⟩ := (Finite.injective_iff_surjective.mp hinj) j₀
  have hnot := hlarge i
  have hlt := V.mem_nonunits_iff.mp (hj i)
  rw [hi] at hlt
  exact hlt.not_ge hnot.le

private noncomputable def rowPolynomial {F : Type*} [Field F] {n : ℕ}
    (a : Fin n → Fin n → F) (i : Fin n) : MvPolynomial (Fin n) F :=
  ∏ j, (X j - C (a i j))

/-- The subalgebra generated by the row polynomials makes every variable integral. -/
private theorem rowIntegral {F : Type*} [Field F] {n : ℕ}
    (a : Fin n → Fin n → F) (ha : ∀ j, Function.Injective (fun i => a i j)) :
    Algebra.IsIntegral (Algebra.adjoin F (Set.range (rowPolynomial a))) (MvPolynomial (Fin n) F) := by
  let A := MvPolynomial (Fin n) F
  let B := Algebra.adjoin F (Set.range (rowPolynomial a))
  let L := FractionRing A
  let m := algebraMap A L
  let c : F →+* L := m.comp C
  have hX (j : Fin n) : IsIntegral B (X j : A) := by
    apply RingHom.IsIntegralElem.of_map (g := m) (IsFractionRing.injective A L)
    rw [← IsScalarTower.algebraMap_eq B A L]
    change m (X j) ∈ (integralClosure B L).toSubring
    rw [Subring.eq_iInf_of_isIntegrallyClosedIn (R := (integralClosure B L).toSubring),
      Subring.mem_iInf]
    rintro ⟨V, hV⟩
    have hB (r : B) : algebraMap B L r ∈ V :=
      hV (show algebraMap B L r ∈ (integralClosure B L).toSubring from isIntegral_algebraMap)
    refine mem_valuationSubring_of_products a ha c V (fun r => ?_) (fun j => m (X j))
      (fun i => ?_) j
    · exact hB (algebraMap F B r)
    · have h := hB ⟨rowPolynomial a i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
      rw [IsScalarTower.algebraMap_apply B A L] at h
      change m (rowPolynomial a i) ∈ V at h
      simpa only [c, rowPolynomial, map_prod, map_sub, RingHom.comp_apply] using h
  refine ⟨fun p => ?_⟩
  change p ∈ integralClosure B A
  induction p using MvPolynomial.induction_on with
  | C r => exact isIntegral_algebraMap (R := B) (A := A) (x := algebraMap F B r)
  | add p q hp hq => exact (integralClosure B A).add_mem hp hq
  | mul_X p j hp => exact (integralClosure B A).mul_mem hp (hX j)

private theorem eval_sub_mul_mem {F : Type*} [Field F] {n : ℕ}
    {I : Ideal (MvPolynomial (Fin n) F)} (g : MvPolynomial (Fin n) F)
    (z : Fin n → F) (hx : ∀ j, (X j - C (z j)) * g ∈ I)
    (p : MvPolynomial (Fin n) F) : (p - C (eval z p)) * g ∈ I := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    convert I.add_mem hp hq using 1
    simp only [map_add]
    ring
  | mul_X p j hp =>
    convert I.add_mem (I.mul_mem_left (X j) hp) (I.mul_mem_left (C (eval z p)) (hx j)) using 1
    simp only [map_mul, eval_X]
    ring

/-- The zero fiber is spanned by the products obtained by omitting one factor in
each row according to a permutation. -/
private theorem rowSpans {F : Type*} [Field F] {n : ℕ}
    (a : Fin n → Fin n → F) (ha : ∀ j, Function.Injective (fun i => a i j)) :
    let A := MvPolynomial (Fin n) F
    let B := Algebra.adjoin F (Set.range (rowPolynomial a))
    let f : Fin n → B := fun i => ⟨rowPolynomial a i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
    ∃ g : Equiv.Perm (Fin n) → A,
      (⊤ : Submodule B A) ≤ Submodule.span B (Set.range g) ⊔
        Ideal.span (Set.range f) • (⊤ : Submodule B A) := by
  classical
  dsimp only
  let A := MvPolynomial (Fin n) F
  let B := Algebra.adjoin F (Set.range (rowPolynomial a))
  let f : Fin n → B := fun i => ⟨rowPolynomial a i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  let l (i j : Fin n) : A := X j - C (a i j)
  let g (σ : Equiv.Perm (Fin n)) : A :=
    ∏ i, ∏ j ∈ Finset.univ.erase (σ i), l i j
  refine ⟨g, ?_⟩
  change (⊤ : Submodule B A) ≤ Submodule.span B (Set.range g) ⊔ Ideal.span (Set.range f) • ⊤
  rw [Ideal.smul_top_eq_map, Ideal.map_span, ← Set.range_comp]
  change (⊤ : Submodule B A) ≤ Submodule.span B (Set.range g) ⊔
    (Ideal.span (Set.range (rowPolynomial a))).restrictScalars B
  let I : Ideal A := Ideal.span (Set.range (rowPolynomial a))
  let N := Submodule.span B (Set.range g)
  have hspan : I ⊔ Ideal.span (Set.range g) = ⊤ := by
    by_contra ht
    obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ ht
    have : P.IsPrime := hP.isPrime
    have hrow (i : Fin n) : ∃ j, l i j ∈ P := by
      have h := (le_sup_left.trans hle) (Ideal.subset_span (Set.mem_range_self i))
      obtain ⟨j, -, hj⟩ := Ideal.IsPrime.prod_mem_iff.mp
        (show (∏ j, l i j) ∈ P from h)
      exact ⟨j, hj⟩
    have hcol {i i' j : Fin n} (hi : l i j ∈ P) (hi' : l i' j ∈ P) : i = i' := by
      by_contra hne
      have hm := P.sub_mem hi hi'
      have hu : IsUnit (C (a i' j - a i j) : A) :=
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (fun h => hne (ha j h).symm))).map C
      have hm' : C (a i' j - a i j) ∈ P := by
        simpa only [l, sub_sub_sub_cancel_left, map_sub] using hm
      exact hP.ne_top (P.eq_top_of_isUnit_mem hm' hu)
    choose σ hσ using hrow
    have hσi : Function.Injective σ := by
      intro i i' he
      exact hcol (hσ i) (he ▸ hσ i')
    let e := Equiv.ofBijective σ ⟨hσi, Finite.injective_iff_surjective.mp hσi⟩
    have hg : g e ∈ P := (le_sup_right.trans hle) (Ideal.subset_span (Set.mem_range_self e))
    obtain ⟨i, -, hi⟩ := Ideal.IsPrime.prod_mem_iff.mp (show
      (∏ i, ∏ j ∈ Finset.univ.erase (e i), l i j) ∈ P from hg)
    obtain ⟨j, hj, hjP⟩ := Ideal.IsPrime.prod_mem_iff.mp hi
    obtain ⟨i', rfl⟩ := e.surjective j
    have h : i = i' := hcol hjP (hσ i')
    exact (Finset.mem_erase.mp hj).1 (congrArg e h.symm)
  have hmul (σ : Equiv.Perm (Fin n)) (j : Fin n) :
      (X j - C (a (σ.symm j) j)) * g σ ∈ I := by
    apply I.mem_of_dvd _ (Ideal.subset_span (Set.mem_range_self (σ.symm j)))
    have hd := Finset.dvd_prod_of_mem
      (fun i => ∏ l' ∈ Finset.univ.erase (σ i), l i l') (Finset.mem_univ (σ.symm j))
    have he : rowPolynomial a (σ.symm j) =
        l (σ.symm j) j * ∏ l' ∈ Finset.univ.erase (σ (σ.symm j)), l (σ.symm j) l' := by
      rw [σ.apply_symm_apply]
      exact (Finset.mul_prod_erase Finset.univ (l (σ.symm j)) (Finset.mem_univ j)).symm
    rw [he]
    exact mul_dvd_mul_left _ hd
  change (⊤ : Submodule B A) ≤ N ⊔ I.restrictScalars B
  intro p _
  have hp : p ∈ Ideal.span (Set.range (rowPolynomial a) ∪ Set.range g) := by
    rw [Ideal.span_union]
    change p ∈ I ⊔ Ideal.span (Set.range g)
    rw [hspan]
    trivial
  have hmem : ∀ q : A, q * p ∈ N ⊔ I.restrictScalars B := by
    refine Submodule.span_induction (R := A) (p := fun v _ => ∀ q : A,
      q * v ∈ N ⊔ I.restrictScalars B) ?_ ?_ ?_ ?_ hp
    · rintro _ (⟨i, rfl⟩ | ⟨σ, rfl⟩) q
      · have hi : q * rowPolynomial a i ∈ I.restrictScalars B :=
          I.mul_mem_left _ (Ideal.subset_span (Set.mem_range_self i))
        exact (le_sup_right : I.restrictScalars B ≤ N ⊔ I.restrictScalars B) hi
      · have hq := eval_sub_mul_mem (I := I) (g σ) (fun j => a (σ.symm j) j) (hmul σ) q
        let b : B := algebraMap F B (eval (fun j => a (σ.symm j) j) q)
        have hb : b • g σ ∈ N := N.smul_mem _ (Submodule.subset_span ⟨σ, rfl⟩)
        refine Submodule.mem_sup.mpr ⟨_, hb, _, hq, ?_⟩
        change C (eval (fun j => a (σ.symm j) j) q) * g σ +
          (q - C (eval (fun j => a (σ.symm j) j) q)) * g σ = q * g σ
        ring
    · simp
    · intro v w _ _ hv hw q
      rw [mul_add]
      exact Submodule.add_mem _ (hv q) (hw q)
    · intro d v _ hv q
      exact (mul_assoc q d v) ▸ hv (q * d)
  simpa using hmem 1

private theorem degree_le_of_scaled_span {B A γ : Type*} [CommRing B] [IsDomain B]
    [IsIntegrallyClosed B] [CommRing A] [IsDomain A] [Algebra B A] [Module.IsTorsionFree B A]
    [Fintype γ] (g : γ → A) {x : A} (hx : IsIntegral B x) {r : B}
    (hr : algebraMap B A r ≠ 0)
    (hspan : r • (⊤ : Submodule B A) ≤ Submodule.span B (Set.range g)) :
    (minpoly B x).natDegree ≤ Fintype.card γ := by
  let J := Algebra.adjoin B ({x} : Set A)
  let pb : PowerBasis B J := Algebra.adjoin.powerBasis' hx
  let mult : A →ₗ[B] A := LinearMap.lsmul B A r
  let incl : J →ₗ[B] A := J.val.toLinearMap
  have hmult : Function.Injective mult := by
    intro a b hab
    simp only [mult, LinearMap.lsmul_apply, Algebra.smul_def] at hab
    exact mul_left_cancel₀ hr hab
  have hincl : Function.Injective incl := Subtype.val_injective
  have hli : LinearIndependent B (fun i : Fin pb.dim => mult (incl (pb.basis i))) :=
    pb.basis.linearIndependent.map' (mult.comp incl)
      (LinearMap.ker_eq_bot.mpr (hmult.comp hincl))
  have hle : Set.range (fun i => mult (incl (pb.basis i))) ≤
      Submodule.span B (Set.range g) := by
    rintro _ ⟨i, rfl⟩
    apply hspan
    exact Submodule.smul_mem_pointwise_smul _ r ⊤ Submodule.mem_top
  let : Fintype (Set.range g) := Fintype.ofFinite _
  have hcard := linearIndependent_le_span' _ hli (Set.range g) hle
  have hc : pb.dim ≤ Fintype.card (Set.range g) := by simpa using hcard
  exact hc.trans (Fintype.card_range_le g)

/-- Kollár, Rónyai and Szabó's product equations have at most factorially many
solutions with distinct values of a fixed coordinate. -/
private theorem card_product_solutions {F : Type*} [Field F] {n : ℕ}
    {ι : Type*} [Fintype ι] (a : Fin n → Fin n → F) (b : Fin n → F)
    (ha : ∀ j, Function.Injective (fun i => a i j))
    (u : ι → Fin n → F) (j : Fin n) (hu : Function.Injective (fun i => u i j))
    (he : ∀ v i, ∏ l, (u v l - a i l) = b i) :
    Fintype.card ι ≤ n.factorial := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl h => simp
  | inr h =>
    let A := MvPolynomial (Fin n) F
    let B := Algebra.adjoin F (Set.range (rowPolynomial a))
    let f : Fin n → B := fun i => ⟨rowPolynomial a i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
    have hInt : Algebra.IsIntegral B A := rowIntegral a ha
    have hF : Algebra.FiniteType B A := Algebra.FiniteType.of_restrictScalars_finiteType F B A
    have hFin : Module.Finite B A := Algebra.IsIntegral.finite
    have hind := (Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite F
      (rowPolynomial a) (by simp)).1
    have hNormal : IsIntegrallyClosed B := IsIntegrallyClosed.of_equiv hind.aevalEquiv.toRingEquiv
    obtain ⟨g, hg⟩ := rowSpans a ha
    let m : Ideal B := Ideal.span (Set.range f)
    obtain ⟨r, hr, hspan⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
      Module.Finite.fg_top le_rfl (show (⊤ : Submodule B A) ≤
        Submodule.span B (Set.range g) ⊔ m • ⊤ from hg)
    let ev0 : B →+* F := (eval (fun i => a i i)).comp (algebraMap B A)
    have hm : m ≤ RingHom.ker ev0 := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change eval (fun j => a j j) (rowPolynomial a i) = 0
      simp only [rowPolynomial, map_prod, map_sub, eval_X, eval_C]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
    have hr0 : r ≠ 0 := by
      intro hz
      have he : ev0 (r - 1) = 0 := hm hr
      simp [hz] at he
    let x : A := X j
    have hx : IsIntegral B x := hInt.1 _
    have hdegree : (minpoly B x).natDegree ≤ n.factorial := by
      have hr' : algebraMap B A r ≠ 0 := fun h => hr0 (Subtype.ext h)
      simpa only [Fintype.card_perm, Fintype.card_fin] using degree_le_of_scaled_span g hx hr' hspan
    let v₀ : ι := Classical.choice h
    let d : B →+* F := (eval (u v₀)).comp (algebraMap B A)
    have hev (v : ι) : (eval (u v)).comp (algebraMap B A) = d := by
      apply RingHom.ext
      intro z
      change eval (u v) z.1 = eval (u v₀) z.1
      refine Algebra.adjoin_induction (s := Set.range (rowPolynomial a)) ?_ ?_ ?_ ?_ z.2
      · rintro _ ⟨i, rfl⟩
        simpa only [rowPolynomial, map_prod, map_sub, eval_X, eval_C] using
          (he v i).trans (he v₀ i).symm
      · intro r
        simp
      · intro p q _ _ hp hq
        simp only [map_add, hp, hq]
      · intro p q _ _ hp hq
        simp only [map_mul, hp, hq]
    let P := (minpoly B x).map d
    have hp : P.Monic := (minpoly.monic hx).map d
    have hroot (v : ι) : u v j ∈ P.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp.ne_zero, Polynomial.IsRoot,
        Polynomial.eval_map]
      have hv := congrArg (eval (u v)) (minpoly.aeval B x)
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂, map_zero, hev v] at hv
      simpa only [x, eval_X] using hv
    let v' (v : ι) : P.roots.toFinset := ⟨u v j, hroot v⟩
    calc
      Fintype.card ι ≤ P.roots.toFinset.card := by
        simpa using Fintype.card_le_of_injective v' (fun _ _ h => hu (congrArg Subtype.val h))
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' _
      _ ≤ n.factorial := (Polynomial.natDegree_map_le).trans hdegree

private theorem ramsey_forces {k s t : ℕ} (hk : 0 < k) : Forces k s t (R k s t) := by
  classical
  change sInf {m : ℕ | Forces k s t m} ∈ {m : ℕ | Forces k s t m}
  apply Nat.sInf_mem
  let l := k * s
  let r := k ^ l * t
  refine ⟨l + r, ?_⟩
  intro c
  let L : Fin l ↪ Fin (l + r) := ⟨Fin.castAdd r, Fin.castAdd_injective l r⟩
  let U : Fin r ↪ Fin (l + r) := ⟨Fin.natAdd l, Fin.natAdd_injective r l⟩
  let prof (j : Fin r) (i : Fin l) := c s(L i, U j)
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨f, hf⟩ := Fintype.exists_le_card_fiber_of_mul_le_card prof
    (n := t) (by simp [r])
  obtain ⟨d, hd⟩ := Fintype.exists_le_card_fiber_of_mul_le_card f
    (n := s) (by simp [l])
  obtain ⟨S, hS, hSc⟩ := Finset.exists_subset_card_eq hd
  obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq hf
  refine ⟨d, S.map L, T.map U, Finset.disjoint_left.mpr ?_, by simpa, by simpa, ?_⟩
  · intro z hz h'z
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp h'z
    have hj' : l + j.val = i.val := congrArg Fin.val hj
    omega
  · intro u hu v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hv
    have hj' : prof j = f := (Finset.mem_filter.mp (hT hj)).2
    exact (congrFun hj' i).trans (Finset.mem_filter.mp (hS hi)).2

private theorem ramsey_lower {A B : Type*} [Fintype A] [Fintype B] {k s t : ℕ}
    (hk : 0 < k) (hs : 0 < s) (ht : 0 < t) (hB : Fintype.card B ≤ k) (col : A → A → B)
    (hsymm : ∀ a b, col a b = col b a)
    (hfree : ∀ (u : Fin s ↪ A) (v : Fin t ↪ A) (i : B),
      (∀ a b, col (u a) (v b) = i) → False) :
    Fintype.card A < R k s t := by
  classical
  by_contra! h
  let e : Fin (R k s t) ↪ A :=
    (Fin.castLEEmb h).trans (Fintype.equivFin A).symm.toEmbedding
  let d : B ↪ Fin k :=
    (Fintype.equivFin B).toEmbedding.trans (Fin.castLEEmb hB)
  let c : Sym2 (Fin (R k s t)) → Fin k :=
    Sym2.lift ⟨fun x y => d (col (e x) (e y)), fun x y => congrArg d (hsymm _ _)⟩
  obtain ⟨i, S, T, _, hS, hT, hc⟩ := ramsey_forces (s := s) (t := t) hk c
  let S' : Fin s ≃ S := S.equivFinOfCardEq hS |>.symm
  let T' : Fin t ≃ T := T.equivFinOfCardEq hT |>.symm
  let u := S'.toEmbedding.trans ((Function.Embedding.subtype _).trans e)
  let v := T'.toEmbedding.trans ((Function.Embedding.subtype _).trans e)
  let a₀ : Fin s := ⟨0, hs⟩
  let b₀ : Fin t := ⟨0, ht⟩
  apply hfree u v (col (u a₀) (v b₀))
  intro a b
  apply d.injective
  exact (hc _ (S' a).property _ (T' b).property).trans
    (hc _ (S' a₀).property _ (T' b₀).property).symm

private theorem star_lower {k s : ℕ} (hk : 0 < k) (hs : 2 ≤ s) : k < R k s 1 := by
  simpa using (ramsey_lower (A := Fin k) (B := Fin k) (s := s) (t := 1) hk (by omega) (by omega)
    (by simp) (· + ·) add_comm (fun u v c h => by
      have h' := (h ⟨0, by omega⟩ 0).trans (h ⟨1, by omega⟩ 0).symm
      have he := u.injective (add_right_cancel h')
      exact zero_ne_one (congrArg Fin.val he)))

/-- The projective norm coloring of Alon, Rónyai and Szabó, with a second
palette for pairs whose first coordinates sum to zero. -/
private theorem norm_lower {p n k s : ℕ} [Fact p.Prime] (hn : 0 < n) (hk : 2 * p ≤ k)
    (hs : n.factorial + 1 ≤ s) :
    p ^ n * (p - 1) < R k s (n + 1) := by
  classical
  let F := ZMod p
  let L := GaloisField p n
  let : Fintype L := Fintype.ofFinite L
  let V := L × Fˣ
  let N := Algebra.norm F (S := L)
  let w (a : V) : F := a.2
  have hw (a : V) : w a ≠ 0 := Units.ne_zero _
  let col (a b : V) : F ⊕ F :=
    if a.1 + b.1 = 0 then Sum.inl (w a + w b) else Sum.inr (N (a.1 + b.1) / (w a * w b))
  have hL : Fintype.card L = p ^ n := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p n hn.ne']
  have hcard : Fintype.card V = p ^ n * (p - 1) := by
    exact (Fintype.card_prod L Fˣ).trans (congrArg₂ (· * ·) hL (ZMod.card_units p))
  rw [← hcard]
  have hp := (Fact.out : p.Prime).two_le
  have hs₂ : 2 ≤ s := by have := Nat.factorial_pos n; omega
  refine ramsey_lower (by omega) (by omega) (by omega) ?_ col ?_ ?_
  · have hF : Fintype.card F = p := ZMod.card p
    rw [Fintype.card_sum, hF]
    omega
  · intro a b
    unfold col
    rw [add_comm a.1 b.1, add_comm (w a) (w b), mul_comm (w a) (w b)]
  · intro u v d hc
    let i₀ : Fin s := ⟨0, by omega⟩
    let j₀ : Fin (n + 1) := 0
    cases d with
    | inl d =>
      have he (i : Fin s) : (u i).1 + (v j₀).1 = 0 ∧ w (u i) + w (v j₀) = d := by
        have h := hc i j₀
        by_cases hz : (u i).1 + (v j₀).1 = 0
        · exact ⟨hz, by simpa only [col, if_pos hz, Sum.inl.injEq] using h⟩
        · simp [col, hz] at h
      let i₁ : Fin s := ⟨1, by omega⟩
      have hfirst := add_right_cancel ((he i₀).1.trans (he i₁).1.symm)
      have hsecond := add_right_cancel ((he i₀).2.trans (he i₁).2.symm)
      have hi := u.injective (Prod.ext hfirst (Units.ext hsecond))
      exact zero_ne_one (congrArg Fin.val hi)
    | inr d =>
      have he (i : Fin s) (j : Fin (n + 1)) :
          (u i).1 + (v j).1 ≠ 0 ∧ N ((u i).1 + (v j).1) = d * (w (u i) * w (v j)) := by
        have h := hc i j
        by_cases hz : (u i).1 + (v j).1 = 0
        · simp [col, hz] at h
        · refine ⟨hz, (div_eq_iff (mul_ne_zero (hw _) (hw _))).mp ?_⟩
          simpa only [col, if_neg hz, Sum.inr.injEq] using h
      have hd : d ≠ 0 := by
        intro hz
        have h := (he i₀ j₀).2
        rw [hz, zero_mul, Algebra.norm_eq_zero_iff] at h
        exact (he i₀ j₀).1 h
      have hu : Function.Injective (fun i => (u i).1) := by
        intro i i' h
        change (u i).1 = (u i').1 at h
        apply u.injective
        refine Prod.ext h (Units.ext ?_)
        have heq : d * (w (u i) * w (v j₀)) = d * (w (u i') * w (v j₀)) := by
          rw [← (he i j₀).2, ← (he i' j₀).2, h]
        exact mul_right_cancel₀ (hw _) (mul_left_cancel₀ hd heq)
      have hv : Function.Injective (fun j => (v j).1) := by
        intro j j' h
        change (v j).1 = (v j').1 at h
        apply v.injective
        refine Prod.ext h (Units.ext ?_)
        have heq : d * (w (u i₀) * w (v j)) = d * (w (u i₀) * w (v j')) := by
          rw [← (he i₀ j).2, ← (he i₀ j').2, h]
        exact mul_left_cancel₀ (hw _) (mul_left_cancel₀ hd heq)
      let y (i : Fin s) : L := ((u i).1 + (v j₀).1)⁻¹
      let D (j : Fin n) : L := (v j.succ).1 - (v j₀).1
      let a (j : Fin n) : L := (D j)⁻¹
      let b (j : Fin n) : F := w (v j.succ) / (w (v j₀) * N (D j))
      have hD (j : Fin n) : D j ≠ 0 := sub_ne_zero.mpr fun h =>
        Fin.succ_ne_zero j (hv h)
      have hnorm (i : Fin s) (j : Fin n) : N (y i + a j) = b j := by
        have hcalc : (y i + a j) * ((u i).1 + (v j₀).1) * D j = (u i).1 + (v j.succ).1 := by
          let z : L := (u i).1 + (v j₀).1
          have hz : z ≠ 0 := (he i j₀).1
          calc
            (y i + a j) * z * D j = (z⁻¹ * z) * D j + ((D j)⁻¹ * D j) * z := by
              change (z⁻¹ + (D j)⁻¹) * z * D j = _
              ring
            _ = D j + z := by simp only [inv_mul_cancel₀ hz, inv_mul_cancel₀ (hD j), one_mul]
            _ = (u i).1 + (v j.succ).1 := by dsimp only [D, z]; ring
        have hcalc' := congrArg N hcalc
        simp only [map_mul, (he i j₀).2, (he i j.succ).2] at hcalc'
        have hND : N (D j) ≠ 0 := Algebra.norm_ne_zero_iff.mpr (hD j)
        change N (y i + a j) = w (v j.succ) / _
        apply (eq_div_iff (mul_ne_zero (hw _) hND)).mpr
        apply mul_right_cancel₀ (mul_ne_zero hd (hw (u i)))
        calc
          N (y i + a j) * (w (v j₀) * N (D j)) * (d * w (u i)) =
              N (y i + a j) * (d * (w (u i) * w (v j₀))) * N (D j) := by ac_rfl
          _ = d * (w (u i) * w (v j.succ)) := hcalc'
          _ = w (v j.succ) * (d * w (u i)) := by ac_rfl
      let φ (j : Fin n) : L →+* L := iterateFrobenius L p j.val
      have hN (z : L) : algebraMap F L (N z) = ∏ j : Fin n, φ j z := by
        change algebraMap (ZMod p) (GaloisField p n) (Algebra.norm (ZMod p) z) = _
        rw [FiniteField.algebraMap_norm_eq_prod_pow, GaloisField.finrank p hn.ne',
          Nat.card_zmod, Finset.prod_range]
        rfl
      let coeff (i j : Fin n) : L := -φ j (a i)
      let sol (i : Fin s) (j : Fin n) : L := φ j (y i)
      have hcoeff (j : Fin n) : Function.Injective (fun i => coeff i j) := by
        intro i i' h
        have h' := inv_injective ((φ j).injective (neg_inj.mp h))
        exact Fin.succ_injective _ (hv (by simpa [D] using h'))
      let j' : Fin n := ⟨0, hn⟩
      have hsol : Function.Injective (fun i => sol i j') := by
        intro i i' h
        have h' := inv_injective ((φ j').injective h)
        exact hu (by simpa [y] using h')
      have hsys (i : Fin s) (l : Fin n) :
          (∏ j, (sol i j - coeff l j)) = algebraMap F L (b l) := by
        calc
          _ = ∏ j : Fin n, φ j (y i + a l) := by simp [sol, coeff, map_add]
          _ = _ := by rw [← hN, hnorm]
      have hle := card_product_solutions coeff (fun l => algebraMap F L (b l))
        hcoeff sol j' hsol hsys
      rw [Fintype.card_fin] at hle
      omega

end OMA.Erdos558H4

open OMA.Erdos558H4 in
private theorem e558_r2_h4 : OMA.R_erdos_558_R2.H4 := by
  intro s t ht hs
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at hs ⊢
  cases n with
  | zero =>
    apply IsBigO.of_bound (1 : ℝ)
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    have h := star_lower (k := k) (s := s) (by omega) (by simpa using hs)
    have h' : (k : ℝ) ≤ (R k s 1 : ℝ) := by exact_mod_cast h.le
    simpa [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using h'
  | succ n =>
    apply IsBigO.of_bound ((4 : ℝ) ^ (n + 1 + 1) * 2)
    filter_upwards [eventually_ge_atTop (4 : ℕ)] with k hk
    obtain ⟨p, hp, hkp, hpk⟩ :=
      Nat.exists_prime_lt_and_le_two_mul (k / 4) (by omega)
    have : Fact p.Prime := ⟨hp⟩
    have hR := norm_lower (p := p) (n := n + 1) (k := k) (s := s)
      (by omega) (by omega) hs
    have hkp' : k ≤ 4 * p := by omega
    have hp' : p ≤ 2 * (p - 1) := by have := hp.two_le; omega
    have h : k ^ (n + 1 + 1) ≤ (4 ^ (n + 1 + 1) * 2) * R k s (n + 1 + 1) := by
      calc
        k ^ (n + 1 + 1) ≤ (4 * p) ^ (n + 1 + 1) := Nat.pow_le_pow_left hkp' _
        _ = 4 ^ (n + 1 + 1) * (p ^ (n + 1) * p) := by rw [mul_pow, pow_succ p]
        _ ≤ 4 ^ (n + 1 + 1) * (p ^ (n + 1) * (2 * (p - 1))) := by gcongr
        _ = (4 ^ (n + 1 + 1) * 2) * (p ^ (n + 1) * (p - 1)) := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul_left _ hR.le
    have h' : (k : ℝ) ^ (n + 1 + 1) ≤
        (4 ^ (n + 1 + 1) * 2 : ℝ) * (R k s (n + 1 + 1) : ℝ) := by exact_mod_cast h
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
      abs_of_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) _) _)] using h'

end R2H4

theorem OMA.solution : OMA.R_erdos_558_R3.H2 :=
  ⟨e558_r2_h1.1, e558_r2_h3, fun s t ht hs => ⟨e558_r2_h1.2 s t (by omega) ht, e558_r2_h4 s t ht hs⟩⟩
