import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R1
import Mathlib

-- Reduction DensityHypothesis.guth_maynard_zero_density.R1.H2.R2 of step DensityHypothesis.guth_maynard_zero_density.R1.H2
-- Credit: @jarrettbranch

/-!
# Huxley's zero-density estimate via a short mollifier

Zeros in a dyadic band are grouped into unit boxes; a logarithmic local count controls multiplicity.
A short mollifier `M_X`, `X = T^{o(1)}`, detects one zero per occupied box: either a Dirichlet polynomial of
length at most `Y^{1+η}`, `Y = T^{3/(4(3σ-1))}`, is large at the zero (Type I), or `ζ` has large `L¹` mass
nearby on the critical line (Type II). Type I zeros are counted by Huxley's large-values estimate on dyadic
blocks. Type II zeros are counted by the fourth moment when `σ ≤ 5/6 + κ` and do not exist when
`σ ≥ 5/6 + κ`, by the Weyl bound `ζ(1/2+it) ≪ t^{1/6+ε}`.

The zero-counting bookkeeping (`bx_bdd`, `zc_le_boxes`, `count_split`, `band_occ`, `dyadic`, ...) and the
window/Type II machinery (`window_cover`, `typeII_count`) are copied and adapted from our Ingham reduction
`reductions/DensityHypothesis.guth_maynard_zero_density.R1.H1.R1.lean` (itself adapting
`reductions/DensityHypothesis.guth_maynard_zero_density.R1.lean`; credit to their authors).
-/

open Complex

namespace OMA.R_DensityHypothesis_guth_maynard_zero_density_R1_H2_R2

open DensityHypothesis

/-- Local zero count with multiplicity in unit boxes (Riemann–von Mangoldt local form). -/
def H1 : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ k : ℕ,
    (Complex.zeroCountOn riemannZeta
      {z : ℂ | 1/2 ≤ z.re ∧ z.re ≤ 1 ∧ (k : ℝ) < z.im ∧ z.im ≤ k+1} : ℝ)
      ≤ A * Real.log (k+3)

/-- Critical-line input: Ingham's fourth-moment bound and the Weyl–Hardy–Littlewood bound
`ζ(1/2+it) ≪ t^{1/6+ε}`. -/
def H2 : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
    ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + Complex.I * t)‖ ^ 4 ≤ C * T * Real.log T ^ 4) ∧
  (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 2 ≤ t →
    ‖riemannZeta (1 / 2 + Complex.I * t)‖ ≤ C * t ^ (1 / 6 + ε))

/-- Zero detection with the mollifier `M_X(s) = ∑_{n ≤ X} μ(n) n^{-s}` (as in the Ingham reduction). -/
def H3 : Prop :=
  ∀ η : ℝ, 0 < η → η ≤ 1 / 4 → ∃ C T₀ : ℝ, 0 < C ∧ ∀ X Y : ℝ, T₀ ≤ X → X ≤ Y →
    ∃ c : ℕ → ℂ, (∀ n, ‖c n‖ ≤ C * (ArithmeticFunction.sigma 0 n : ℝ)) ∧
    ∀ ρ : ℂ, riemannZeta ρ = 0 → 1 / 2 + η ≤ ρ.re → X ≤ ρ.im → Y ≤ ρ.im ^ 2 →
      1 ≤ ‖∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊Y ^ (1 + η)⌋₊, c n * (n : ℂ) ^ (-ρ)‖ +
        C * Y ^ (1 / 2 - ρ.re) *
          ∫ t in (ρ.im - Real.log ρ.im)..(ρ.im + Real.log ρ.im),
            ‖riemannZeta (1 / 2 + Complex.I * t) *
              ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
                ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (n : ℂ) ^ (-(1 / 2 + Complex.I * t))‖

/-- Huxley's large-values estimate in zero-counting form: a dyadic Dirichlet polynomial with divisor-bounded
coefficients and length `T^ν ≤ N ≤ T` is at least `T^{-δ}` at few points `ρ` with `Re ρ ≥ σ` and
1-separated ordinates in `[T, 2T]`. -/
def H4 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ ν : ℝ, 0 < ν → ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
    ∀ (σ T : ℝ) (N : ℕ) (a : ℕ → ℂ) (P : Finset ℂ),
      4 / 5 ≤ σ → σ ≤ 1 → 2 ≤ T → T ^ ν ≤ (N : ℝ) → (N : ℝ) ≤ T →
      (∀ n, ‖a n‖ ≤ (ArithmeticFunction.sigma 0 n : ℝ)) →
      (∀ ρ ∈ P, σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ T ≤ ρ.im ∧ ρ.im ≤ 2 * T) →
      (∀ ρ ∈ P, ∀ ρ' ∈ P, ρ ≠ ρ' → 1 ≤ |ρ.im - ρ'.im|) →
      (∀ ρ ∈ P, T ^ (-δ) ≤ ‖∑ n ∈ Finset.Ioc N (2 * N), a n * (n : ℂ) ^ (-ρ)‖) →
      (P.card : ℝ) ≤ C * T ^ ε * (T ^ (3 * (1 - σ) / (3 * σ - 1)) + (N : ℝ) ^ (4 * (1 - σ)))

/-! ### Zero counting bookkeeping (copied from the Ingham reduction) -/

lemma bx_bdd (σ a b : ℝ) :
    Bornology.IsBounded {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨|σ| + 1 + (|a| + |b|), fun z hz => ?_⟩
  simp only [Metric.mem_closedBall, dist_zero_right]
  obtain ⟨h1, h2, h3, h4⟩ := hz
  have e := Complex.norm_le_abs_re_add_abs_im z
  have e1 : |z.re| ≤ |σ| + 1 := abs_le.2 ⟨by linarith [neg_abs_le σ, abs_nonneg σ], by
    linarith [abs_nonneg σ]⟩
  have e2 : |z.im| ≤ |a| + |b| := abs_le.2 ⟨by linarith [neg_abs_le a, abs_nonneg b], by
    linarith [le_abs_self b, abs_nonneg a]⟩
  linarith

lemma fin_supp {S : Set ℂ} (hS : Bornology.IsBounded S) :
    (S ∩ Function.support (analyticOrderNatAt riemannZeta)).Finite :=
  hS.finite_riemannZeta_zeros.subset fun z hz => ⟨hz.1, by
    by_contra hn; exact hz.2 (Complex.analyticOrderNatAt_eq_zero_of_ne_zero hn)⟩

lemma zc_mono {S S' : Set ℂ} (h : S ⊆ S') (hS' : Bornology.IsBounded S') :
    Complex.zeroCountOn riemannZeta S ≤ Complex.zeroCountOn riemannZeta S' := by
  unfold Complex.zeroCountOn
  rw [finsum_mem_eq_sum _ (fin_supp (hS'.subset h)), finsum_mem_eq_sum _ (fin_supp hS')]
  apply Finset.sum_le_sum_of_subset
  intro z hz
  rw [Set.Finite.mem_toFinset] at hz ⊢
  exact ⟨h hz.1, hz.2⟩

lemma exists_zero {S : Set ℂ} (h : Complex.zeroCountOn riemannZeta S ≠ 0) :
    ∃ ρ ∈ S, riemannZeta ρ = 0 := by
  by_contra hne
  push Not at hne
  exact h (Complex.zeroCountOn_eq_zero_of_forall_ne_zero hne)

/-- union bound over unit boxes. -/
lemma zc_le_boxes {S : Set ℂ} {a b : ℝ} (ha : 0 ≤ a) (hS : Bornology.IsBounded S)
    (hSab : ∀ z ∈ S, a < z.im ∧ z.im ≤ b) :
    Complex.zeroCountOn riemannZeta S ≤ ∑ k ∈ Finset.Icc ⌊a⌋₊ ⌊b⌋₊,
      Complex.zeroCountOn riemannZeta (S ∩ {z : ℂ | (k : ℝ) < z.im ∧ z.im ≤ k + 1}) := by
  set B : ℕ → Set ℂ := fun k => S ∩ {z : ℂ | (k : ℝ) < z.im ∧ z.im ≤ k + 1} with hB
  set sp := Function.support (analyticOrderNatAt riemannZeta)
  set B' : ℕ → Set ℂ := fun k => B k ∩ sp with hB'
  have hcov : S ∩ sp ⊆ ⋃ k ∈ ((Finset.Icc ⌊a⌋₊ ⌊b⌋₊ : Finset ℕ) : Set ℕ), B' k := by
    intro z hz
    obtain ⟨h1, h2⟩ := hSab z hz.1
    have him : 0 < z.im := lt_of_le_of_lt ha h1
    have hc1 : 1 ≤ ⌈z.im⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 him).ne'
    have hcast : ((⌈z.im⌉₊ - 1 : ℕ) : ℝ) = (⌈z.im⌉₊ : ℝ) - 1 := by
      rw [Nat.cast_sub hc1, Nat.cast_one]
    have hlt : ((⌈z.im⌉₊ - 1 : ℕ) : ℝ) < z.im := by
      rw [hcast]; linarith [Nat.ceil_lt_add_one him.le]
    have hle : z.im ≤ ((⌈z.im⌉₊ - 1 : ℕ) : ℝ) + 1 := by
      rw [hcast]; linarith [Nat.le_ceil z.im]
    refine Set.mem_iUnion₂.2 ⟨⌈z.im⌉₊ - 1, ?_, ⟨hz.1, hlt, hle⟩, hz.2⟩
    simp only [Finset.coe_Icc, Set.mem_Icc]
    constructor
    · have : (⌊a⌋₊ : ℝ) < ⌈z.im⌉₊ := by linarith [Nat.floor_le ha, Nat.le_ceil z.im]
      have : ⌊a⌋₊ < ⌈z.im⌉₊ := by exact_mod_cast this
      omega
    · exact Nat.le_floor (by linarith)
  have hU : ⋃ k ∈ ((Finset.Icc ⌊a⌋₊ ⌊b⌋₊ : Finset ℕ) : Set ℕ), B' k ⊆ S :=
    Set.iUnion₂_subset fun k _ => fun z hz => hz.1.1
  have hdisj : ((Finset.Icc ⌊a⌋₊ ⌊b⌋₊ : Finset ℕ) : Set ℕ).PairwiseDisjoint B' := by
    intro i _ j _ hij
    refine Set.disjoint_left.2 fun z hzi hzj => ?_
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      linarith [hzi.1.2.2, hzj.1.2.1]
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      linarith [hzj.1.2.2, hzi.1.2.1]
  calc Complex.zeroCountOn riemannZeta S = Complex.zeroCountOn riemannZeta (S ∩ sp) :=
        (finsum_mem_inter_support _ _).symm
    _ ≤ Complex.zeroCountOn riemannZeta
          (⋃ k ∈ ((Finset.Icc ⌊a⌋₊ ⌊b⌋₊ : Finset ℕ) : Set ℕ), B' k) :=
        zc_mono hcov (hS.subset hU)
    _ = ∑ k ∈ Finset.Icc ⌊a⌋₊ ⌊b⌋₊, Complex.zeroCountOn riemannZeta (B' k) := by
      unfold Complex.zeroCountOn
      rw [finsum_mem_biUnion hdisj (Finset.finite_toSet _)
        (fun k _ => (fin_supp hS).subset fun z hz => ⟨hz.1.1, hz.2⟩), finsum_mem_coe_finset]
    _ = ∑ k ∈ Finset.Icc ⌊a⌋₊ ⌊b⌋₊, Complex.zeroCountOn riemannZeta (B k) :=
      Finset.sum_congr rfl fun k _ => finsum_mem_inter_support _ _

lemma count_split (σ T : ℝ) (hT : 0 ≤ T) :
    zetaZeroCount σ (2 * T) = zetaZeroCount σ T +
      Complex.zeroCountOn riemannZeta {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T} := by
  let A := {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ 0 < z.im ∧ z.im ≤ T}
  let B := {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T}
  let C := {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ 0 < z.im ∧ z.im ≤ 2 * T}
  have hC : C = A ∪ B := by
    ext z
    constructor
    · intro hz
      by_cases hzT : z.im ≤ T
      · exact Or.inl ⟨hz.1, hz.2.1, hz.2.2.1, hzT⟩
      · exact Or.inr ⟨hz.1, hz.2.1, lt_of_not_ge hzT, hz.2.2.2⟩
    · rintro (hz | hz)
      · exact ⟨hz.1, hz.2.1, hz.2.2.1, by linarith [hz.2.2.2]⟩
      · exact ⟨hz.1, hz.2.1, hT.trans_lt hz.2.2.1, hz.2.2.2⟩
  have hAB : Disjoint A B := Set.disjoint_left.mpr fun z ha hb =>
    (not_lt_of_ge ha.2.2.2) hb.2.2.1
  change Complex.zeroCountOn riemannZeta C =
    Complex.zeroCountOn riemannZeta A + Complex.zeroCountOn riemannZeta B
  unfold Complex.zeroCountOn
  rw [hC, finsum_mem_union' hAB (fin_supp (bx_bdd σ 0 T)) (fin_supp (bx_bdd σ T (2 * T)))]

lemma count_mono {σ τ T U : ℝ} (hσ : σ ≤ τ) (hT : T ≤ U) :
    zetaZeroCount τ T ≤ zetaZeroCount σ U :=
  zc_mono (S' := {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ 0 < z.im ∧ z.im ≤ U})
    (fun _ hz => ⟨hσ.trans hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.trans hT⟩) (bx_bdd σ 0 U)

lemma band_occ {A : ℝ}
    (hA1 : ∀ k : ℕ, (Complex.zeroCountOn riemannZeta
      {z : ℂ | 1/2 ≤ z.re ∧ z.re ≤ 1 ∧ (k : ℝ) < z.im ∧ z.im ≤ k+1} : ℝ) ≤ A * Real.log (k+3))
    (hA : 0 < A) {σ T : ℝ} (hσ : 1 / 2 ≤ σ) (hT : 1 ≤ T) :
    (Complex.zeroCountOn riemannZeta {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T} : ℝ) ≤
      A * Real.log (2 * T + 3) * ((Finset.Icc ⌊T⌋₊ ⌊2 * T⌋₊).filter (fun k : ℕ =>
        Complex.zeroCountOn riemannZeta ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T} ∩
          {z : ℂ | (k : ℝ) < z.im ∧ z.im ≤ k + 1}) ≠ 0)).card := by
  have h1 := zc_le_boxes (S := {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T})
    (a := T) (b := 2 * T) (by linarith) (bx_bdd _ _ _) (fun z hz => ⟨hz.2.2.1, hz.2.2.2⟩)
  rw [← Finset.sum_filter_ne_zero] at h1
  refine (Nat.cast_le.2 h1).trans ?_
  push_cast
  have hb : ∀ k ∈ (Finset.Icc ⌊T⌋₊ ⌊2 * T⌋₊).filter (fun k : ℕ =>
      Complex.zeroCountOn riemannZeta ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T} ∩
        {z : ℂ | (k : ℝ) < z.im ∧ z.im ≤ k + 1}) ≠ 0),
      (Complex.zeroCountOn riemannZeta
        ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T} ∩
          {z : ℂ | (k : ℝ) < z.im ∧ z.im ≤ k + 1}) : ℝ) ≤ A * Real.log (2 * T + 3) := by
    intro k hk
    have hkT : (k : ℝ) ≤ 2 * T := by
      have := (Finset.mem_Icc.1 (Finset.mem_filter.1 hk).1).2
      exact (Nat.cast_le.2 this).trans (Nat.floor_le (by linarith))
    have hm : (Complex.zeroCountOn riemannZeta
        ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T} ∩
          {z : ℂ | (k : ℝ) < z.im ∧ z.im ≤ k + 1}) : ℝ) ≤
        Complex.zeroCountOn riemannZeta
          {z : ℂ | 1 / 2 ≤ z.re ∧ z.re ≤ 1 ∧ (k : ℝ) < z.im ∧ z.im ≤ k + 1} := by
      exact_mod_cast zc_mono
        (S := {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T} ∩
          {z : ℂ | (k : ℝ) < z.im ∧ z.im ≤ k + 1})
        (S' := {z : ℂ | 1 / 2 ≤ z.re ∧ z.re ≤ 1 ∧ (k : ℝ) < z.im ∧ z.im ≤ k + 1})
        (fun z hz => ⟨le_trans hσ hz.1.1, hz.1.2.1, hz.2.1, hz.2.2⟩)
        (bx_bdd _ _ _)
    refine hm.trans ((hA1 k).trans ?_)
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith)) hA.le
  refine (Finset.sum_le_sum hb).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul]; ring

/-! ### Elementary inequalities -/

/-- Young's inequality with integer powers: `a ≤ q³a⁴/4 + 3/(4q)`. -/
lemma young4 {q a : ℝ} (hq : 0 < q) (ha : 0 ≤ a) : a ≤ q ^ 3 * a ^ 4 / 4 + 3 / (4 * q) := by
  have hu : 0 ≤ q * a := mul_nonneg hq.le ha
  have key : 4 * (q * a) ≤ (q * a) ^ 4 + 3 := by
    nlinarith [mul_nonneg (sq_nonneg (q * a - 1))
      (by positivity : 0 ≤ (q * a) ^ 2 + 2 * (q * a) + 3)]
  rw [show q ^ 3 * a ^ 4 / 4 + 3 / (4 * q) = ((q * a) ^ 4 + 3) / (4 * q) by field_simp]
  rw [le_div_iff₀ (by positivity)]
  nlinarith

lemma sep_aux {γ : ℕ → ℝ} {k k' : ℕ} (hk : (k : ℝ) < γ k ∧ γ k ≤ k + 1)
    (hk' : (k' : ℝ) < γ k' ∧ γ k' ≤ k' + 1) (hne : k ≠ k') (hpar : k % 2 = k' % 2) :
    1 ≤ |γ k - γ k'| := by
  rcases (by omega : k + 2 ≤ k' ∨ k' + 2 ≤ k) with h | h
  · have : (k : ℝ) + 2 ≤ k' := by exact_mod_cast h
    rw [abs_sub_comm]; exact le_abs.2 (Or.inl (by linarith))
  · have : (k' : ℝ) + 2 ≤ k := by exact_mod_cast h
    exact le_abs.2 (Or.inl (by linarith))

lemma sum_Ioc_split (h : ℕ → ℂ) (N : ℕ → ℕ) (hN : Monotone N) (J : ℕ) :
    ∑ n ∈ Finset.Ioc (N 0) (N J), h n =
      ∑ j ∈ Finset.range J, ∑ n ∈ Finset.Ioc (N j) (N (j + 1)), h n := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, ← ih,
      Finset.sum_Ioc_consecutive _ (hN (Nat.zero_le _)) (hN (Nat.le_succ _))]

lemma cont_dir (b : ℕ → ℂ) (N : ℕ) (s : ℝ → ℂ) (hs : Continuous s) :
    Continuous fun t => ∑ n ∈ Finset.Icc 1 N, b n * (n : ℂ) ^ (s t) :=
  continuous_finsetSum _ fun n hn => continuous_const.mul (hs.const_cpow (Or.inl (by
    have := (Finset.mem_Icc.1 hn).1; exact_mod_cast (by omega : n ≠ 0))))

lemma cont_zeta_half : Continuous fun t : ℝ => riemannZeta (1 / 2 + Complex.I * t) := by
  rw [continuous_iff_continuousAt]; intro t
  have hne : (1 / 2 + Complex.I * t : ℂ) ≠ 1 := by
    intro h; have := congrArg Complex.re h; norm_num at this
  exact ContinuousAt.comp (g := riemannZeta) (f := fun t : ℝ => (1 / 2 + Complex.I * t : ℂ)) (x := t)
    (differentiableAt_riemannZeta hne).continuousAt
    (by fun_prop : Continuous fun t : ℝ => (1 / 2 + Complex.I * t : ℂ)).continuousAt

/-- trivial bound for the mollifier on the critical line. -/
lemma moll_le (K : ℕ) (t : ℝ) :
    ‖∑ n ∈ Finset.Icc 1 K,
      ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (n : ℂ) ^ (-(1 / 2 + Complex.I * t))‖ ≤ K := by
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ n ∈ Finset.Icc 1 K,
      ‖((ArithmeticFunction.moebius n : ℤ) : ℂ) * (n : ℂ) ^ (-(1 / 2 + Complex.I * t))‖ ≤ 1 := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos (by omega), Complex.norm_intCast]
    have hmu : |((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    have hre : (-(1 / 2 + Complex.I * t)).re = -(1 / 2) := by simp
    rw [hre]
    have h1 : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1) (by norm_num)
    have h0 : 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
    calc |((ArithmeticFunction.moebius n : ℤ) : ℝ)| * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 * 1 :=
          mul_le_mul hmu h1 h0 zero_le_one
      _ = 1 := by ring
  refine (Finset.sum_le_sum hterm).trans ?_
  simp

/-! ### Windows on the critical line (copied from the Ingham reduction) -/

lemma adj (g : ℝ → ℝ) (hg : Continuous g) (c : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, ∫ t in c + k..c + k + 1, g t = ∫ t in c..c + n, g t := by
  have := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => c + k) (n := n)
    (f := g) (μ := MeasureTheory.volume) (fun k _ => hg.intervalIntegrable _ _)
  simpa [add_assoc] using this

lemma window_cover {g : ℝ → ℝ} (hg : Continuous g) (hg0 : ∀ t, 0 ≤ g t) (c : ℝ) (n m : ℕ) :
    ∑ i ∈ Finset.range n, ∫ t in c + i..c + i + m, g t ≤ m * ∫ t in c..c + m + n, g t := by
  have h1 : ∀ i : ℕ, ∫ t in c + i..c + i + m, g t =
      ∑ j ∈ Finset.range m, ∫ t in (c + j) + i..(c + j) + i + 1, g t := by
    intro i
    rw [← adj g hg (c + i) m]
    refine Finset.sum_congr rfl fun j _ => by ring_nf
  simp_rw [h1]
  rw [Finset.sum_comm]
  calc ∑ j ∈ Finset.range m, ∑ i ∈ Finset.range n, ∫ t in c + j + i..c + j + i + 1, g t
      = ∑ j ∈ Finset.range m, ∫ t in c + j..c + j + n, g t :=
        Finset.sum_congr rfl fun j _ => adj g hg (c + j) n
    _ ≤ ∑ j ∈ Finset.range m, ∫ t in c..c + m + n, g t := by
        refine Finset.sum_le_sum fun j hj => ?_
        have : (j : ℝ) + 1 ≤ m := by exact_mod_cast Finset.mem_range.1 hj
        exact intervalIntegral.integral_mono_interval
          (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)])
          (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]) (by linarith)
          (Filter.Eventually.of_forall fun t => hg0 t) (hg.intervalIntegrable _ _)
    _ = m * ∫ t in c..c + m + n, g t := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Type II counting (adapted from the Ingham reduction, with a general additive error `e`). -/
lemma typeII_count {C₃ W m e : ℝ} (hC3 : 0 < C₃) (hW : 0 ≤ W) (hm : 0 < m) (he : 0 ≤ e)
    {g h : ℝ → ℝ} (hg : Continuous g) (hg0 : ∀ t, 0 ≤ g t) (hh : Continuous h)
    (hamgm : ∀ t, h t ≤ m * g t + e)
    (S : Finset ℕ) (γ : ℕ → ℝ) (L₁ : ℝ) (L : ℕ) (hL : L₁ ≤ L)
    (hsm : C₃ * W * (2 * L₁ * e) ≤ 1 / 4)
    (K0 n : ℕ) (hS : ∀ k ∈ S, K0 ≤ k ∧ k < K0 + n)
    (hγ : ∀ k ∈ S, (k : ℝ) < γ k ∧ γ k ≤ k + 1 ∧ 0 ≤ Real.log (γ k) ∧ Real.log (γ k) ≤ L₁)
    (hdet : ∀ k ∈ S,
      1 / 2 ≤ C₃ * W * ∫ t in (γ k - Real.log (γ k))..(γ k + Real.log (γ k)), h t) :
    (S.card : ℝ) ≤ 4 * C₃ * W * m * (((2 * L + 1 : ℕ) : ℝ) *
      ∫ t in ((K0 : ℝ) - L)..((K0 : ℝ) - L + ((2 * L + 1 : ℕ) : ℝ) + n), g t) := by
  set m' : ℕ := 2 * L + 1 with hm'
  have hm'c : (m' : ℝ) = 2 * L + 1 := by simp [m']
  set f : ℕ → ℝ := fun k => ∫ t in ((k : ℝ) - L)..((k : ℝ) - L + m'), g t
  have hf0 : ∀ k, 0 ≤ f k := fun k => intervalIntegral.integral_nonneg
    (le_add_of_nonneg_right (Nat.cast_nonneg _)) (fun t _ => hg0 t)
  have hCW : 0 ≤ C₃ * W := mul_nonneg hC3.le hW
  have hk : ∀ k ∈ S, 1 / 4 ≤ C₃ * W * m * f k := by
    intro k hkS
    obtain ⟨g1, g2, g3, g4⟩ := hγ k hkS
    have hwin_le : γ k - Real.log (γ k) ≤ γ k + Real.log (γ k) := by linarith
    have hwin : ∫ t in (γ k - Real.log (γ k))..(γ k + Real.log (γ k)), g t ≤ f k :=
      intervalIntegral.integral_mono_interval (by linarith) hwin_le (by rw [hm'c]; linarith)
        (Filter.Eventually.of_forall fun t => hg0 t) (hg.intervalIntegrable _ _)
    have hI : ∫ t in (γ k - Real.log (γ k))..(γ k + Real.log (γ k)), h t ≤
        m * f k + 2 * L₁ * e := by
      calc ∫ t in (γ k - Real.log (γ k))..(γ k + Real.log (γ k)), h t
          ≤ ∫ t in (γ k - Real.log (γ k))..(γ k + Real.log (γ k)), (m * g t + e) :=
            intervalIntegral.integral_mono_on hwin_le (hh.intervalIntegrable _ _)
              (((continuous_const.mul hg).add continuous_const).intervalIntegrable _ _)
              fun t _ => hamgm t
        _ = m * (∫ t in (γ k - Real.log (γ k))..(γ k + Real.log (γ k)), g t) +
              2 * Real.log (γ k) * e := by
            rw [intervalIntegral.integral_add (f := fun t => m * g t) (g := fun _ => e)
              ((continuous_const.mul hg).intervalIntegrable _ _)
              intervalIntegrable_const, intervalIntegral.integral_const_mul,
              intervalIntegral.integral_const, smul_eq_mul]; ring
        _ ≤ m * f k + 2 * L₁ * e :=
            add_le_add (mul_le_mul_of_nonneg_left hwin hm.le)
              (mul_le_mul_of_nonneg_right (show 2 * Real.log (γ k) ≤ 2 * L₁ by linarith) he)
    have h2 := mul_le_mul_of_nonneg_left hI hCW
    have e' : C₃ * W * (m * f k + 2 * L₁ * e) =
        C₃ * W * m * f k + C₃ * W * (2 * L₁ * e) := by ring
    linarith [hdet k hkS]
  have hsum : (S.card : ℝ) * (1 / 4) ≤ C₃ * W * m * ∑ k ∈ S, f k := by
    rw [Finset.mul_sum, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun k hkS => by simpa using hk k hkS
  have hsub : ∑ k ∈ S, f k ≤ ∑ i ∈ Finset.range n, f (K0 + i) := by
    calc ∑ k ∈ S, f k ≤ ∑ k ∈ Finset.Ico K0 (K0 + n), f k :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => Finset.mem_Ico.2 (hS k hk))
            (fun k _ _ => hf0 k)
      _ = _ := by rw [Finset.sum_Ico_eq_sum_range]; simp
  have hfi : ∀ i, f (K0 + i) = ∫ t in ((K0 : ℝ) - L) + i..((K0 : ℝ) - L) + i + m', g t := by
    intro i; simp only [f]; push_cast; ring_nf
  rw [Finset.sum_congr rfl (fun i _ => hfi i)] at hsub
  have hwc := window_cover hg hg0 ((K0 : ℝ) - L) n m'
  have hCWm : 0 ≤ C₃ * W * m := mul_nonneg hCW hm.le
  have := mul_le_mul_of_nonneg_left (hsub.trans hwc) hCWm
  linarith

/-- an `L¹` window bound from a pointwise bound. -/
lemma window_bound {γ B : ℝ} (hγ : 25 ≤ γ) {h : ℝ → ℝ} (hh : Continuous h)
    (hb : ∀ t, 3 * γ / 5 ≤ t → t ≤ 7 * γ / 5 → h t ≤ B) :
    ∫ t in (γ - Real.log γ)..(γ + Real.log γ), h t ≤ 2 * Real.log γ * B := by
  have hl : Real.log γ ≤ 2 * γ / 5 := by
    have h1 := Real.log_le_rpow_div (x := γ) (by linarith) (by norm_num : (0:ℝ) < 1 / 2)
    have hs : γ ^ (1 / 2 : ℝ) * γ ^ (1 / 2 : ℝ) = γ := by
      rw [← Real.rpow_add (by linarith)]; norm_num
    have hs5 : 5 ≤ γ ^ (1 / 2 : ℝ) := by
      have : (25:ℝ) ^ (1 / 2 : ℝ) = 5 := by
        rw [show (25:ℝ) = 5 ^ 2 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [← this]; exact Real.rpow_le_rpow (by norm_num) hγ (by norm_num)
    have h1' : Real.log γ ≤ 2 * γ ^ (1 / 2 : ℝ) := by
      linarith [h1, show γ ^ (1 / 2 : ℝ) / (1 / 2) = 2 * γ ^ (1 / 2 : ℝ) by ring]
    nlinarith
  have hl0 : 0 ≤ Real.log γ := Real.log_nonneg (by linarith)
  calc ∫ t in (γ - Real.log γ)..(γ + Real.log γ), h t
      ≤ ∫ t in (γ - Real.log γ)..(γ + Real.log γ), B :=
        intervalIntegral.integral_mono_on (by linarith) (hh.intervalIntegrable _ _)
          intervalIntegrable_const fun t ht => hb t (by linarith [ht.1]) (by linarith [ht.2])
    _ = 2 * Real.log γ * B := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

/-! ### Real-variable estimates -/

lemma one_le_log {T : ℝ} (hT : 3 ≤ T) : 1 ≤ Real.log T := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9; linarith

lemma log_le_two_fifths {T : ℝ} (hT : 25 ≤ T) : Real.log T ≤ 2 * T / 5 := by
  have h1 := Real.log_le_rpow_div (x := T) (by linarith) (by norm_num : (0:ℝ) < 1 / 2)
  have hs : T ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ) = T := by
    rw [← Real.rpow_add (by linarith)]; norm_num
  have hs5 : 5 ≤ T ^ (1 / 2 : ℝ) := by
    have : (25:ℝ) ^ (1 / 2 : ℝ) = 5 := by
      rw [show (25:ℝ) = 5 ^ 2 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [← this]; exact Real.rpow_le_rpow (by norm_num) hT (by norm_num)
  have h1' : Real.log T ≤ 2 * T ^ (1 / 2 : ℝ) := by
    linarith [h1, show T ^ (1 / 2 : ℝ) / (1 / 2) = 2 * T ^ (1 / 2 : ℝ) by ring]
  nlinarith

lemma log_pow_le {T δ : ℝ} (hT : 1 ≤ T) (hδ : 0 < δ) (p : ℕ) (hp : 0 < p) :
    Real.log T ^ p ≤ (p / δ) ^ p * T ^ δ := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have h := Real.log_le_rpow_div (x := T) (by linarith) (by positivity : 0 < δ / p)
  have h0 : 0 ≤ Real.log T := Real.log_nonneg hT
  calc Real.log T ^ p ≤ (T ^ (δ / p) / (δ / p)) ^ p := pow_le_pow_left₀ h0 h p
    _ = (p / δ) ^ p * T ^ δ := by
      rw [div_pow, ← Real.rpow_natCast (T ^ (δ / p)), ← Real.rpow_mul (by linarith)]
      have : δ / p * (p : ℝ) = δ := by field_simp
      rw [this, div_pow, div_pow]; field_simp

lemma natlog_le {Z : ℕ} (hZ : 1 ≤ Z) : ((Nat.log 2 Z : ℕ) : ℝ) ≤ 2 * Real.log Z := by
  have h1 : (2:ℝ) ^ (Nat.log 2 Z) ≤ Z := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_pow] at h2
  have h3 := Real.log_two_gt_d9
  have h0 : (0:ℝ) ≤ Nat.log 2 Z := Nat.cast_nonneg _
  nlinarith

lemma le_sq_of {T x : ℝ} (hT : 25 ≤ T) (hx : x ≤ 3 * T + 2) : x ≤ T ^ 2 := by nlinarith

/-- `K log T ≤ T^a` eventually. -/
lemma ev_log {a : ℝ} (ha : 0 < a) (K : ℝ) :
    ∀ᶠ T in Filter.atTop, K * Real.log T ≤ T ^ a := by
  have h := (isLittleO_log_rpow_atTop ha).bound (show (0:ℝ) < 1 / (|K| + 1) by positivity)
  filter_upwards [h, Filter.eventually_ge_atTop 1] with T hT hT1
  have hl : 0 ≤ Real.log T := Real.log_nonneg hT1
  have hp : 0 ≤ T ^ a := Real.rpow_nonneg (by linarith) _
  rw [Real.norm_of_nonneg hl, Real.norm_of_nonneg hp] at hT
  have hK : K * Real.log T ≤ |K| * Real.log T := mul_le_mul_of_nonneg_right (le_abs_self K) hl
  have h2 : |K| * Real.log T ≤ |K| * (1 / (|K| + 1) * T ^ a) :=
    mul_le_mul_of_nonneg_left hT (abs_nonneg K)
  have h3 : |K| * (1 / (|K| + 1) * T ^ a) ≤ T ^ a := by
    rw [← mul_assoc, mul_one_div]
    have : |K| / (|K| + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    calc |K| / (|K| + 1) * T ^ a ≤ 1 * T ^ a := mul_le_mul_of_nonneg_right this hp
      _ = T ^ a := one_mul _
  linarith

/-! ### Exponent algebra -/

lemma hux_exp {σ θ a0 : ℝ} (hθ : θ = 3 / (4 * (3 * σ - 1))) (ha0 : a0 = 3 * (1 - σ) / (3 * σ - 1))
    (hσ : 4 / 5 ≤ σ) (hσ1 : σ ≤ 1) :
    θ * (4 * (1 - σ)) = a0 ∧ 0 ≤ a0 ∧ a0 ≤ 1 ∧ 3 / 8 ≤ θ ∧ θ ≤ 15 / 28 := by
  have h : 0 < 3 * σ - 1 := by linarith
  have h' : 3 * σ - 1 ≠ 0 := h.ne'
  subst hθ ha0
  refine ⟨by field_simp, div_nonneg (by linarith) h.le, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ h]; linarith
  · rw [le_div_iff₀ (by linarith)]; linarith
  · rw [div_le_iff₀ (by linarith)]; linarith

lemma moment_exp {σ θ a0 κ : ℝ} (hθ : θ = 3 / (4 * (3 * σ - 1)))
    (ha0 : a0 = 3 * (1 - σ) / (3 * σ - 1)) (hσ : 4 / 5 ≤ σ) (hσ1 : σ ≤ 5 / 6 + κ) (hκ : 0 ≤ κ) :
    θ * (4 * (1 / 2 - σ)) + 1 ≤ a0 + 3 * κ := by
  have h : 0 < 3 * σ - 1 := by linarith
  have h' : 3 * σ - 1 ≠ 0 := h.ne'
  subst hθ ha0
  have e : 3 / (4 * (3 * σ - 1)) * (4 * (1 / 2 - σ)) + 1 - 3 * (1 - σ) / (3 * σ - 1) =
      (6 * σ - 5) / (2 * (3 * σ - 1)) := by field_simp; ring
  have : (6 * σ - 5) / (2 * (3 * σ - 1)) ≤ 3 * κ := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  linarith

lemma weyl_exp {σ θ κ : ℝ} (hθ : θ = 3 / (4 * (3 * σ - 1))) (hσ1 : σ ≤ 1)
    (hσ : 5 / 6 + κ ≤ σ) (hκ : 0 ≤ κ) :
    θ * (1 / 2 - σ) ≤ -(1 / 6) - κ / 8 := by
  have h : 0 < 3 * σ - 1 := by linarith
  have h' : 3 * σ - 1 ≠ 0 := h.ne'
  subst hθ
  have e : 3 / (4 * (3 * σ - 1)) * (1 / 2 - σ) + 1 / 6 = -((6 * σ - 5) / (24 * (3 * σ - 1))) := by
    field_simp; ring
  have : κ / 8 ≤ (6 * σ - 5) / (24 * (3 * σ - 1)) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith
  linarith

/-! ### Type I count via Huxley's large-values estimate -/

lemma typeI_count {σ T ν δ4 C4 ε4 C₃ : ℝ}
    (hH : ∀ (N : ℕ) (a : ℕ → ℂ) (P : Finset ℂ), T ^ ν ≤ (N : ℝ) → (N : ℝ) ≤ T →
      (∀ n, ‖a n‖ ≤ (ArithmeticFunction.sigma 0 n : ℝ)) →
      (∀ ρ ∈ P, σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ T ≤ ρ.im ∧ ρ.im ≤ 2 * T) →
      (∀ ρ ∈ P, ∀ ρ' ∈ P, ρ ≠ ρ' → 1 ≤ |ρ.im - ρ'.im|) →
      (∀ ρ ∈ P, T ^ (-δ4) ≤ ‖∑ n ∈ Finset.Ioc N (2 * N), a n * (n : ℂ) ^ (-ρ)‖) →
      (P.card : ℝ) ≤ C4 * T ^ ε4 * (T ^ (3 * (1 - σ) / (3 * σ - 1)) + (N : ℝ) ^ (4 * (1 - σ))))
    (hσ1 : σ ≤ 1) (hT : 0 < T) (hC4 : 0 < C4) (hC₃ : 0 < C₃) (c : ℕ → ℂ)
    (hc : ∀ n, ‖c n‖ ≤ C₃ * (ArithmeticFunction.sigma 0 n : ℝ))
    {X0 Zn : ℕ} (hX0 : 1 ≤ X0) (hν : T ^ ν ≤ X0) (hZT : (Zn : ℝ) ≤ T)
    (hthr : 2 * C₃ * ((Nat.log 2 Zn + 1 : ℕ) : ℝ) * T ^ (-δ4) ≤ 1)
    (S : Finset ℕ) (ρ : ℕ → ℂ)
    (hρ : ∀ k ∈ S, σ ≤ (ρ k).re ∧ (ρ k).re ≤ 1 ∧ T < (ρ k).im ∧ (ρ k).im ≤ 2 * T ∧
      (k : ℝ) < (ρ k).im ∧ (ρ k).im ≤ k + 1)
    (hbig : ∀ k ∈ S, 1 / 2 ≤ ‖∑ n ∈ Finset.Ioc X0 Zn, c n * (n : ℂ) ^ (-ρ k)‖) :
    (S.card : ℝ) ≤ 2 * ((Nat.log 2 Zn + 1 : ℕ) : ℝ) *
      (C4 * T ^ ε4 * (T ^ (3 * (1 - σ) / (3 * σ - 1)) + (Zn : ℝ) ^ (4 * (1 - σ)))) := by
  set J := Nat.log 2 Zn + 1 with hJ
  set B := C4 * T ^ ε4 * (T ^ (3 * (1 - σ) / (3 * σ - 1)) + (Zn : ℝ) ^ (4 * (1 - σ))) with hB
  have hB0 : 0 ≤ B := by positivity
  have hC : (C₃ : ℂ) ≠ 0 := by exact_mod_cast hC₃.ne'
  set a : ℕ → ℂ := fun n => if n ≤ Zn then c n / (C₃ : ℂ) else 0 with ha
  have ha_le : ∀ n, ‖a n‖ ≤ (ArithmeticFunction.sigma 0 n : ℝ) := by
    intro n
    simp only [a]
    split_ifs
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hC₃.le, div_le_iff₀ hC₃]
      linarith [hc n]
    · simp
  set G : ℕ → ℂ → ℂ := fun j s =>
    ∑ n ∈ Finset.Ioc (X0 * 2 ^ j) (2 * (X0 * 2 ^ j)), a n * (n : ℂ) ^ (-s) with hG
  have hsplit : ∀ s, ∑ n ∈ Finset.Ioc X0 Zn, c n * (n : ℂ) ^ (-s) =
      C₃ * ∑ j ∈ Finset.range J, G j s := by
    intro s
    have hZJ : Zn ≤ X0 * 2 ^ J := by
      have h1 : Zn < 2 ^ J := Nat.lt_pow_succ_log_self (by norm_num) Zn
      have h2 : 2 ^ J ≤ X0 * 2 ^ J := Nat.le_mul_of_pos_left _ hX0
      omega
    have hz : ∀ n ∈ Finset.Ioc X0 (X0 * 2 ^ J), n ∉ Finset.Ioc X0 Zn →
        (C₃ : ℂ) * (a n * (n : ℂ) ^ (-s)) = 0 := by
      intro n hn hn'
      have : ¬ n ≤ Zn := fun h => hn' (Finset.mem_Ioc.2 ⟨(Finset.mem_Ioc.1 hn).1, h⟩)
      simp only [a, if_neg this]; ring
    have e1 : ∑ n ∈ Finset.Ioc X0 Zn, c n * (n : ℂ) ^ (-s) =
        ∑ n ∈ Finset.Ioc X0 (X0 * 2 ^ J), (C₃ : ℂ) * (a n * (n : ℂ) ^ (-s)) := by
      rw [← Finset.sum_subset (Finset.Ioc_subset_Ioc_right hZJ) hz]
      refine Finset.sum_congr rfl fun n hn => ?_
      have : n ≤ Zn := (Finset.mem_Ioc.1 hn).2
      simp only [a, if_pos this]; field_simp
    have hmono : Monotone fun j : ℕ => X0 * 2 ^ j := fun i j hij =>
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hij)
    have e2 := sum_Ioc_split (fun n => (C₃ : ℂ) * (a n * (n : ℂ) ^ (-s)))
      (fun j : ℕ => X0 * 2 ^ j) hmono J
    simp only [pow_zero, mul_one] at e2
    rw [e1, e2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, show X0 * 2 ^ (j + 1) = 2 * (X0 * 2 ^ j) by ring]
  have hexists : ∀ k ∈ S, ∃ j ∈ Finset.range J, T ^ (-δ4) ≤ ‖G j (ρ k)‖ := by
    intro k hk
    by_contra hne
    push Not at hne
    have h1 := hbig k hk
    rw [hsplit] at h1
    have h2 : ‖(C₃ : ℂ) * ∑ j ∈ Finset.range J, G j (ρ k)‖ ≤
        C₃ * ∑ j ∈ Finset.range J, ‖G j (ρ k)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hC₃.le]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) hC₃.le
    have h3 : ∑ j ∈ Finset.range J, ‖G j (ρ k)‖ < ∑ j ∈ Finset.range J, T ^ (-δ4) :=
      Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩ hne
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h3
    have h4 := mul_lt_mul_of_pos_left h3 hC₃
    linarith
  have hcov : S ⊆ (Finset.range J).biUnion (fun j => (Finset.range 2).biUnion
      (fun p => S.filter (fun k => k % 2 = p ∧ T ^ (-δ4) ≤ ‖G j (ρ k)‖))) := by
    intro k hk
    obtain ⟨j, hj, hjk⟩ := hexists k hk
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range]
    exact ⟨j, Finset.mem_range.1 hj, k % 2, Nat.mod_lt _ (by norm_num), hk, rfl, hjk⟩
  have hpart : ∀ j p, ((S.filter (fun k => k % 2 = p ∧ T ^ (-δ4) ≤ ‖G j (ρ k)‖)).card : ℝ) ≤ B := by
    intro j p
    set S' := S.filter (fun k => k % 2 = p ∧ T ^ (-δ4) ≤ ‖G j (ρ k)‖) with hS'
    rcases S'.eq_empty_or_nonempty with he | ⟨k0, hk0⟩
    · rw [he]; simpa using hB0
    have hk0' := Finset.mem_filter.1 hk0
    have hpos : 0 < ‖G j (ρ k0)‖ := lt_of_lt_of_le (Real.rpow_pos_of_pos hT _) hk0'.2.2
    have hne : G j (ρ k0) ≠ 0 := norm_pos_iff.1 hpos
    obtain ⟨n, hn, hn0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hnZ : n ≤ Zn := by
      by_contra h
      apply hn0
      simp only [a, if_neg h, zero_mul]
    have hNZ : X0 * 2 ^ j ≤ Zn := le_trans (Finset.mem_Ioc.1 hn).1.le hnZ
    have hNT : ((X0 * 2 ^ j : ℕ) : ℝ) ≤ T := (Nat.cast_le.2 hNZ).trans hZT
    have hNν : T ^ ν ≤ ((X0 * 2 ^ j : ℕ) : ℝ) :=
      hν.trans (Nat.cast_le.2 (Nat.le_mul_of_pos_right _ (by positivity)))
    have hinj : Set.InjOn ρ S' := by
      intro k hk k' hk' hkk
      have h1 := hρ k (Finset.mem_filter.1 hk).1
      have h2 := hρ k' (Finset.mem_filter.1 hk').1
      have him : (ρ k).im = (ρ k').im := by rw [hkk]
      have e1 : (k : ℝ) < k' + 1 := by linarith [h1.2.2.2.2.1, h2.2.2.2.2.2]
      have e2 : (k' : ℝ) < k + 1 := by linarith [h2.2.2.2.2.1, h1.2.2.2.2.2]
      have e1' : k < k' + 1 := by exact_mod_cast e1
      have e2' : k' < k + 1 := by exact_mod_cast e2
      omega
    have hcard := Finset.card_image_of_injOn hinj
    have hH' := hH (X0 * 2 ^ j) a (S'.image ρ) hNν hNT ha_le
      (fun r hr => by
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hr
        obtain ⟨h1, h2, h3, h4, -, -⟩ := hρ k (Finset.mem_filter.1 hk).1
        exact ⟨h1, h2, h3.le, h4⟩)
      (fun r hr r' hr' hrr => by
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hr
        obtain ⟨k', hk', rfl⟩ := Finset.mem_image.1 hr'
        have hkk : k ≠ k' := fun h => hrr (h ▸ rfl)
        have hp : k % 2 = k' % 2 := by
          rw [(Finset.mem_filter.1 hk).2.1, (Finset.mem_filter.1 hk').2.1]
        obtain ⟨-, -, -, -, a1, a2⟩ := hρ k (Finset.mem_filter.1 hk).1
        obtain ⟨-, -, -, -, b1, b2⟩ := hρ k' (Finset.mem_filter.1 hk').1
        exact sep_aux (γ := fun k => (ρ k).im) ⟨a1, a2⟩ ⟨b1, b2⟩ hkk hp)
      (fun r hr => by
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hr
        exact (Finset.mem_filter.1 hk).2.2)
    rw [hcard] at hH'
    refine hH'.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity))
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.2 hNZ) (by linarith)
  have hnat : S.card ≤ ∑ j ∈ Finset.range J, ∑ p ∈ Finset.range 2,
      (S.filter (fun k => k % 2 = p ∧ T ^ (-δ4) ≤ ‖G j (ρ k)‖)).card :=
    (Finset.card_le_card hcov).trans (Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun j _ => Finset.card_biUnion_le))
  calc (S.card : ℝ) ≤ ∑ j ∈ Finset.range J, ∑ p ∈ Finset.range 2,
        ((S.filter (fun k => k % 2 = p ∧ T ^ (-δ4) ≤ ‖G j (ρ k)‖)).card : ℝ) := by
        exact_mod_cast hnat
    _ ≤ ∑ j ∈ Finset.range J, ∑ p ∈ Finset.range 2, B :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun p _ => hpart j p
    _ = 2 * (J : ℝ) * B := by
        rw [Finset.sum_const, Finset.sum_const, Finset.card_range, Finset.card_range,
          nsmul_eq_mul, nsmul_eq_mul]; push_cast; ring

/-! ### Type II count via the fourth moment -/

lemma typeII_moment {C₂ C₃ W T : ℝ} (hC₂ : 0 < C₂) (hC3 : 0 < C₃) (hW : 0 < W) (hT : 25 ≤ T)
    (hC2 : ∫ t in (0:ℝ)..3 * T, ‖riemannZeta (1 / 2 + Complex.I * t)‖ ^ 4 ≤
      C₂ * (3 * T) * Real.log (3 * T) ^ 4)
    (Xn : ℕ) (hXn : 1 ≤ Xn) (S : Finset ℕ) (γ : ℕ → ℝ)
    (hS : ∀ k ∈ S, ⌊T⌋₊ ≤ k ∧ k ≤ ⌊2 * T⌋₊)
    (hγ : ∀ k ∈ S, (k : ℝ) < γ k ∧ γ k ≤ k + 1 ∧ T < γ k ∧ γ k ≤ 2 * T)
    (hdet : ∀ k ∈ S, 1 / 2 ≤ C₃ * W *
      ∫ t in (γ k - Real.log (γ k))..(γ k + Real.log (γ k)),
        ‖riemannZeta (1 / 2 + Complex.I * t) * ∑ n ∈ Finset.Icc 1 Xn,
          ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (n : ℂ) ^ (-(1 / 2 + Complex.I * t))‖) :
    (S.card : ℝ) ≤ 2 ^ 20 * C₂ * C₃ ^ 4 * Real.log T ^ 8 * (T * W ^ 4 * (Xn : ℝ) ^ 4) := by
  set ℓ := Real.log T with hℓ
  have hT0 : 0 < T := by linarith
  have hℓ1 : 1 ≤ ℓ := one_le_log (by linarith)
  have hℓT : ℓ ≤ 2 * T / 5 := log_le_two_fifths hT
  have hXn' : (1:ℝ) ≤ Xn := by exact_mod_cast hXn
  set Zt : ℝ → ℂ := fun t => riemannZeta (1 / 2 + Complex.I * t) with hZt
  set M : ℝ → ℂ := fun t => ∑ n ∈ Finset.Icc 1 Xn,
    ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (n : ℂ) ^ (-(1 / 2 + Complex.I * t)) with hM
  have hZc : Continuous Zt := cont_zeta_half
  have hMc : Continuous M := cont_dir _ Xn _ (by fun_prop)
  set g : ℝ → ℝ := fun t => ‖Zt t‖ ^ 4 with hg
  set h : ℝ → ℝ := fun t => ‖Zt t * M t‖ with hh
  have hgc : Continuous g := hZc.norm.pow 4
  have hg0 : ∀ t, 0 ≤ g t := fun t => by simp only [g]; positivity
  have hhc : Continuous h := (hZc.mul hMc).norm
  set L₁ := 2 * ℓ with hL₁
  have hL₁0 : 0 < L₁ := by linarith
  set q := 6 * C₃ * W * L₁ * Xn with hq
  have hq0 : 0 < q := by positivity
  set m := (Xn : ℝ) * q ^ 3 / 4 with hm
  have hm0 : 0 < m := by positivity
  set e := 3 * (Xn : ℝ) / (4 * q) with he
  have he0 : 0 ≤ e := by positivity
  have hamgm : ∀ t, h t ≤ m * g t + e := fun t => by
    have h1 : h t ≤ Xn * ‖Zt t‖ := by
      simp only [h]
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (moll_le Xn t) (norm_nonneg _)
    have h2 := young4 hq0 (norm_nonneg (Zt t))
    calc h t ≤ Xn * ‖Zt t‖ := h1
      _ ≤ Xn * (q ^ 3 * ‖Zt t‖ ^ 4 / 4 + 3 / (4 * q)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = m * g t + e := by simp only [m, g, e]; ring
  have hsm : C₃ * W * (2 * L₁ * e) ≤ 1 / 4 := by
    have hXn0 : (Xn : ℝ) ≠ 0 := by positivity
    have hC30 : C₃ ≠ 0 := hC3.ne'
    have hW0 : W ≠ 0 := hW.ne'
    have hL0 : L₁ ≠ 0 := hL₁0.ne'
    have : C₃ * W * (2 * L₁ * e) = 1 / 4 := by
      simp only [e, q]; field_simp; ring
    linarith
  set K0 := ⌊T⌋₊ with hK0
  set K1 := ⌊2 * T⌋₊ with hK1
  have hK0T : (K0 : ℝ) ≤ T := Nat.floor_le hT0.le
  have hK0l : T - 1 < K0 := by have := Nat.lt_floor_add_one T; linarith
  have hK1T : (K1 : ℝ) ≤ 2 * T := Nat.floor_le (by linarith)
  have hK01' : K0 ≤ K1 := Nat.floor_le_floor (by linarith)
  have hII := typeII_count hC3 hW.le hm0 he0 hgc hg0 hhc hamgm S γ L₁ ⌈L₁⌉₊ (Nat.le_ceil _) hsm
    K0 (K1 + 1 - K0) (fun k hk => by have := hS k hk; omega)
    (fun k hk => by
      obtain ⟨c1, c2, c3, c4⟩ := hγ k hk
      refine ⟨c1, c2, Real.log_nonneg (by linarith), ?_⟩
      have h1 : γ k ≤ T ^ 2 := le_sq_of hT (by linarith)
      have h2 := Real.log_le_log (by linarith) h1
      rw [Real.log_pow] at h2; push_cast at h2; exact h2)
    hdet
  set L' := ⌈L₁⌉₊ with hL'
  have hL'1 : (L' : ℝ) < L₁ + 1 := Nat.ceil_lt_add_one (by linarith)
  have hL'0 : (0:ℝ) ≤ L' := Nat.cast_nonneg _
  have hncast : ((K1 + 1 - K0 : ℕ) : ℝ) = K1 + 1 - K0 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hm'cast : ((2 * L' + 1 : ℕ) : ℝ) = 2 * L' + 1 := by push_cast; ring
  rw [hncast, hm'cast] at hII
  have hint1 : ∫ t in ((K0 : ℝ) - L')..((K0 : ℝ) - L' + (2 * L' + 1) + (K1 + 1 - K0)), g t ≤
      ∫ t in (0:ℝ)..3 * T, g t :=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (Filter.Eventually.of_forall fun t => hg0 t) (hgc.intervalIntegrable _ _)
  have hlog3 : Real.log (3 * T) ≤ 2 * ℓ := by
    have h1 : 3 * T ≤ T ^ 2 := le_sq_of hT (by linarith)
    have := Real.log_le_log (by linarith) h1; rw [Real.log_pow] at this; push_cast at this
    exact this
  have hlog30 : 0 ≤ Real.log (3 * T) := Real.log_nonneg (by linarith)
  have hgI : ∫ t in (0:ℝ)..3 * T, g t ≤ C₂ * (3 * T) * (2 * ℓ) ^ 4 :=
    hC2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog30 hlog3 4) (by positivity))
  have hint0 : 0 ≤ ∫ t in ((K0 : ℝ) - L')..((K0 : ℝ) - L' + (2 * L' + 1) + (K1 + 1 - K0)), g t :=
    intervalIntegral.integral_nonneg (by linarith) (fun t _ => hg0 t)
  have hL'7 : 2 * (L' : ℝ) + 1 ≤ 7 * ℓ := by linarith
  have hfac : 4 * C₃ * W * m = 1728 * C₃ ^ 4 * W ^ 4 * ℓ ^ 3 * (Xn : ℝ) ^ 4 := by
    simp only [m, q, L₁]; ring
  have step : (2 * (L' : ℝ) + 1) *
      ∫ t in ((K0 : ℝ) - L')..((K0 : ℝ) - L' + (2 * L' + 1) + (K1 + 1 - K0)), g t ≤
      (7 * ℓ) * (C₂ * (3 * T) * (2 * ℓ) ^ 4) :=
    mul_le_mul hL'7 (hint1.trans hgI) hint0 (by positivity)
  calc (S.card : ℝ) ≤ 4 * C₃ * W * m * ((2 * (L' : ℝ) + 1) *
        ∫ t in ((K0 : ℝ) - L')..((K0 : ℝ) - L' + (2 * L' + 1) + (K1 + 1 - K0)), g t) := hII
    _ ≤ 4 * C₃ * W * m * ((7 * ℓ) * (C₂ * (3 * T) * (2 * ℓ) ^ 4)) :=
        mul_le_mul_of_nonneg_left step (by positivity)
    _ = 580608 * C₂ * C₃ ^ 4 * ℓ ^ 8 * (T * W ^ 4 * (Xn : ℝ) ^ 4) := by rw [hfac]; ring
    _ ≤ 2 ^ 20 * C₂ * C₃ ^ 4 * ℓ ^ 8 * (T * W ^ 4 * (Xn : ℝ) ^ 4) := by gcongr; norm_num

/-! ### The band estimate -/

set_option maxHeartbeats 2000000 in
lemma band_bound (hH1 : H1) (hH2 : H2) (hH3 : H3) (hH4 : H4) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ D T₁ : ℝ, 0 < D ∧ ∀ σ T : ℝ, 4 / 5 ≤ σ → σ ≤ 1 → T₁ ≤ T →
      (Complex.zeroCountOn riemannZeta {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T} : ℝ) ≤
        D * T ^ (3 * (1 - σ) / (3 * σ - 1) + ε) := by
  obtain ⟨A, hA, hA1⟩ := hH1
  obtain ⟨⟨C₂, hC₂, hC2⟩, hWeyl⟩ := hH2
  obtain ⟨CW, hCW, hCW1⟩ := hWeyl (ε / 400) (by positivity)
  obtain ⟨C₃, T₀, hC₃, hC3⟩ := hH3 (ε / 8) (by positivity) (by linarith)
  obtain ⟨δ4, C4, hδ4, hC4, hH⟩ := hH4 (ε / 8) (by positivity) (ε / 800) (by positivity)
  have ev : ∀ᶠ T in Filter.atTop, 25 ≤ T ∧ T₀ ≤ T ^ (ε / 400) ∧ 2 ≤ T ^ (ε / 800) ∧
      6 * C₃ * Real.log T ≤ T ^ δ4 ∧ 48 * C₃ * CW * Real.log T ≤ T ^ (ε / 200) :=
    (Filter.eventually_ge_atTop 25).and
      (((tendsto_rpow_atTop (by positivity)).eventually_ge_atTop T₀).and
        (((tendsto_rpow_atTop (by positivity)).eventually_ge_atTop 2).and
          ((ev_log hδ4 _).and (ev_log (by positivity) _))))
  obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.1 ev
  refine ⟨2 * A * (12 * C4 + 2 ^ 20 * C₂ * C₃ ^ 4) * (18 / ε) ^ 9, T₁, by positivity, ?_⟩
  intro σ T hσ hσ1 hT
  obtain ⟨hT25, hTT₀, hX2, hthr, hweyl⟩ := hT₁ T hT
  have hT0 : 0 < T := by linarith
  have hσh : 1 / 2 ≤ σ := by linarith
  set a0 := 3 * (1 - σ) / (3 * σ - 1) with ha0
  set θ := 3 / (4 * (3 * σ - 1)) with hθ
  obtain ⟨e1, e2, e3, e4, e5⟩ := hux_exp hθ ha0 hσ hσ1
  set ℓ := Real.log T with hℓ
  have hℓ1 : 1 ≤ ℓ := one_le_log (by linarith)
  set η := ε / 8 with hη
  set X := T ^ (ε / 400) with hX
  set Y := T ^ θ with hY
  have hXT : X ≤ T := by
    calc X ≤ T ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = T := Real.rpow_one T
  have hXY : X ≤ Y := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hYT : Y ≤ T := by
    calc Y ≤ T ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = T := Real.rpow_one T
  have hY1 : 1 ≤ Y := Real.one_le_rpow (by linarith) (by linarith)
  have hYη : Y ^ (1 + η) = T ^ (θ * (1 + η)) := by rw [hY, ← Real.rpow_mul hT0.le]
  have hYηT : Y ^ (1 + η) ≤ T := by
    rw [hYη]
    calc T ^ (θ * (1 + η)) ≤ T ^ (1:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
      _ = T := Real.rpow_one T
  have hYYη : Y ≤ Y ^ (1 + η) := by
    calc Y = Y ^ (1:ℝ) := (Real.rpow_one Y).symm
      _ ≤ Y ^ (1 + η) := Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
  have hXsq : X = T ^ (ε / 800) * T ^ (ε / 800) := by
    rw [hX, ← Real.rpow_add hT0]; congr 1; ring
  obtain ⟨c, hc, hdet⟩ := hC3 X Y hTT₀ hXY
  set X0 := ⌊X⌋₊ with hX0def
  set Zn := ⌊Y ^ (1 + η)⌋₊ with hZndef
  have hX4 : 4 ≤ X := by rw [hXsq]; nlinarith
  have hX0 : 1 ≤ X0 := Nat.le_floor (by norm_num; linarith)
  have hX0X : (X0 : ℝ) ≤ X := Nat.floor_le (by linarith)
  have hX0l : X - 1 < X0 := by have := Nat.lt_floor_add_one X; linarith
  have hν : T ^ (ε / 800) ≤ X0 := by nlinarith
  have hX0Z : X0 ≤ Zn := Nat.floor_le_floor (hXY.trans hYYη)
  have hZnY : (Zn : ℝ) ≤ Y ^ (1 + η) := Nat.floor_le (by linarith)
  have hZnT : (Zn : ℝ) ≤ T := hZnY.trans hYηT
  -- occupied boxes
  have hocc := band_occ hA1 hA hσh (by linarith : (1:ℝ) ≤ T)
  set O := (Finset.Icc ⌊T⌋₊ ⌊2 * T⌋₊).filter (fun k : ℕ =>
    Complex.zeroCountOn riemannZeta ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T} ∩
      {z : ℂ | (k : ℝ) < z.im ∧ z.im ≤ k + 1}) ≠ 0) with hO
  have hex : ∀ k ∈ O, ∃ ρ ∈ ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T} ∩
      {z : ℂ | (k : ℝ) < z.im ∧ z.im ≤ k + 1}), riemannZeta ρ = 0 := fun k hk =>
    exists_zero (Finset.mem_filter.1 hk).2
  choose! ρ hρB hρz using hex
  have hP : ∀ k ∈ O, σ ≤ (ρ k).re ∧ (ρ k).re ≤ 1 ∧ T < (ρ k).im ∧ (ρ k).im ≤ 2 * T ∧
      (k : ℝ) < (ρ k).im ∧ (ρ k).im ≤ k + 1 := fun k hk => by
    obtain ⟨⟨a, b, c', d⟩, e, f⟩ := hρB k hk; exact ⟨a, b, c', d, e, f⟩
  have hOK : ∀ k ∈ O, ⌊T⌋₊ ≤ k ∧ k ≤ ⌊2 * T⌋₊ := fun k hk =>
    Finset.mem_Icc.1 (Finset.mem_filter.1 hk).1
  set F : ℂ → ℂ := fun s => ∑ n ∈ Finset.Ioc X0 Zn, c n * (n : ℂ) ^ (-s) with hF
  set O₁ := O.filter (fun k => 1 / 2 ≤ ‖F (ρ k)‖) with hO₁
  set O₂ := O.filter (fun k => ¬ 1 / 2 ≤ ‖F (ρ k)‖) with hO₂
  have hcard : (O.card : ℝ) = O₁.card + O₂.card := by
    rw [← Nat.cast_add, Finset.card_filter_add_card_filter_not]
  set E := T ^ (a0 + ε / 2) with hE
  -- Type I
  have hJ : ((Nat.log 2 Zn + 1 : ℕ) : ℝ) ≤ 3 * ℓ := by
    have h1 := natlog_le (le_trans hX0 hX0Z)
    have h2 : Real.log Zn ≤ ℓ := Real.log_le_log (by exact_mod_cast le_trans hX0 hX0Z) hZnT
    push_cast; linarith
  have hthr' : 2 * C₃ * ((Nat.log 2 Zn + 1 : ℕ) : ℝ) * T ^ (-δ4) ≤ 1 := by
    rw [Real.rpow_neg hT0.le]
    have hTd : 0 < T ^ δ4 := Real.rpow_pos_of_pos hT0 _
    rw [← div_eq_mul_inv, div_le_one hTd]
    nlinarith
  have hI := typeI_count (fun N a P => hH σ T N a P hσ hσ1 (by linarith)) hσ1 hT0 hC4 hC₃ c hc
    hX0 hν hZnT hthr' O₁ ρ (fun k hk => hP k (Finset.mem_filter.1 hk).1)
    (fun k hk => (Finset.mem_filter.1 hk).2)
  have hZp : (Zn : ℝ) ^ (4 * (1 - σ)) ≤ T ^ (a0 + ε / 8) := by
    calc (Zn : ℝ) ^ (4 * (1 - σ)) ≤ (Y ^ (1 + η)) ^ (4 * (1 - σ)) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hZnY (by linarith)
      _ = T ^ (a0 * (1 + η)) := by
          rw [hYη, ← Real.rpow_mul hT0.le, ← e1]; congr 1; ring
      _ ≤ T ^ (a0 + ε / 8) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
  have hE1 : T ^ (ε / 8) * (T ^ a0 + (Zn : ℝ) ^ (4 * (1 - σ))) ≤ 2 * E := by
    have h1 : T ^ a0 ≤ T ^ (a0 + ε / 8) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h2 : T ^ (ε / 8) * T ^ (a0 + ε / 8) = T ^ (a0 + ε / 4) := by
      rw [← Real.rpow_add hT0]; congr 1; ring
    have h3 : T ^ (a0 + ε / 4) ≤ E := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h4 : 0 ≤ T ^ (ε / 8) := Real.rpow_nonneg hT0.le _
    nlinarith
  have hO₁c : (O₁.card : ℝ) ≤ 12 * C4 * ℓ * E := by
    refine hI.trans ?_
    calc 2 * ((Nat.log 2 Zn + 1 : ℕ) : ℝ) * (C4 * T ^ (ε / 8) * (T ^ a0 + (Zn : ℝ) ^ (4 * (1 - σ))))
        = 2 * ((Nat.log 2 Zn + 1 : ℕ) : ℝ) * C4 *
            (T ^ (ε / 8) * (T ^ a0 + (Zn : ℝ) ^ (4 * (1 - σ)))) := by ring
      _ ≤ 2 * (3 * ℓ) * C4 * (2 * E) := by gcongr
      _ = 12 * C4 * ℓ * E := by ring
  -- Type II
  set W := T ^ (θ * (1 / 2 - σ)) with hWdef
  have hW0 : 0 < W := Real.rpow_pos_of_pos hT0 _
  have hdet2 : ∀ k ∈ O₂, 1 / 2 ≤ C₃ * W *
      ∫ t in ((ρ k).im - Real.log (ρ k).im)..((ρ k).im + Real.log (ρ k).im),
        ‖riemannZeta (1 / 2 + Complex.I * t) * ∑ n ∈ Finset.Icc 1 X0,
          ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (n : ℂ) ^ (-(1 / 2 + Complex.I * t))‖ := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_filter.1 hk
    obtain ⟨a, b, c', d, -, -⟩ := hP k hk1
    have hd' : 1 ≤ ‖F (ρ k)‖ + C₃ * Y ^ (1 / 2 - (ρ k).re) *
        ∫ t in ((ρ k).im - Real.log (ρ k).im)..((ρ k).im + Real.log (ρ k).im),
          ‖riemannZeta (1 / 2 + Complex.I * t) * ∑ n ∈ Finset.Icc 1 X0,
            ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (n : ℂ) ^ (-(1 / 2 + Complex.I * t))‖ :=
      hdet (ρ k) (hρz k hk1) (by linarith) (by linarith)
        (hYT.trans ((le_sq_of hT25 (by linarith)).trans (pow_le_pow_left₀ hT0.le c'.le 2)))
    have hI0 : 0 ≤ ∫ t in ((ρ k).im - Real.log (ρ k).im)..((ρ k).im + Real.log (ρ k).im),
        ‖riemannZeta (1 / 2 + Complex.I * t) * ∑ n ∈ Finset.Icc 1 X0,
          ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (n : ℂ) ^ (-(1 / 2 + Complex.I * t))‖ :=
      intervalIntegral.integral_nonneg (by
        have := Real.log_nonneg (show (1:ℝ) ≤ (ρ k).im by linarith); linarith)
        (fun t _ => norm_nonneg _)
    have hYW : Y ^ (1 / 2 - (ρ k).re) ≤ W := by
      rw [hY, ← Real.rpow_mul hT0.le]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hYW hC₃.le) hI0
    push Not at hk2
    linarith
  have hO₂c : (O₂.card : ℝ) ≤ 2 ^ 20 * C₂ * C₃ ^ 4 * ℓ ^ 8 * E := by
    by_cases hcase : σ ≤ 5 / 6 + ε / 8
    · have h1 := typeII_moment hC₂ hC₃ hW0 hT25 (hC2 (3 * T) (by linarith)) X0 hX0 O₂
        (fun k => (ρ k).im) (fun k hk => hOK k (Finset.mem_filter.1 hk).1)
        (fun k hk => by
          obtain ⟨-, -, a, b, c', d⟩ := hP k (Finset.mem_filter.1 hk).1; exact ⟨c', d, a, b⟩)
        hdet2
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have hX4' : (X0 : ℝ) ^ 4 ≤ T ^ (ε / 100) := by
        calc (X0 : ℝ) ^ 4 ≤ X ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hX0X 4
          _ = T ^ (ε / 100) := by
              rw [hX, ← Real.rpow_natCast, ← Real.rpow_mul hT0.le]; congr 1; push_cast; ring
      have hm := moment_exp hθ ha0 hσ hcase (by positivity)
      have hTW : T * W ^ 4 ≤ T ^ (a0 + 3 * (ε / 8)) := by
        calc T * W ^ 4 = T ^ (θ * (4 * (1 / 2 - σ)) + 1) := by
              rw [Real.rpow_add hT0, Real.rpow_one, hWdef, ← Real.rpow_natCast,
                ← Real.rpow_mul hT0.le,
                show θ * (1 / 2 - σ) * ((4 : ℕ) : ℝ) = θ * (4 * (1 / 2 - σ)) by push_cast; ring]
              ring
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) hm
      calc T * W ^ 4 * (X0 : ℝ) ^ 4 ≤ T ^ (a0 + 3 * (ε / 8)) * T ^ (ε / 100) :=
            mul_le_mul hTW hX4' (by positivity) (Real.rpow_nonneg hT0.le _)
        _ = T ^ (a0 + 3 * (ε / 8) + ε / 100) := (Real.rpow_add hT0 _ _).symm
        _ ≤ E := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    · push Not at hcase
      have hwe := weyl_exp hθ hσ1 hcase.le (by positivity : 0 ≤ ε / 8)
      have hempty : ∀ k ∈ O₂, False := by
        intro k hk
        have hd := hdet2 k hk
        obtain ⟨-, -, a, b, -, -⟩ := hP k (Finset.mem_filter.1 hk).1
        have hγ25 : 25 ≤ (ρ k).im := by linarith
        have hbound : ∫ t in ((ρ k).im - Real.log (ρ k).im)..((ρ k).im + Real.log (ρ k).im),
            ‖riemannZeta (1 / 2 + Complex.I * t) * ∑ n ∈ Finset.Icc 1 X0,
              ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (n : ℂ) ^ (-(1 / 2 + Complex.I * t))‖ ≤
            2 * Real.log (ρ k).im * (X0 * (CW * (3 * T) ^ (1 / 6 + ε / 400))) := by
          refine window_bound hγ25 (cont_zeta_half.mul (cont_dir _ X0 _ (by fun_prop))).norm
            (fun t ht1 ht2 => ?_)
          have ht2' : 2 ≤ t := by linarith
          have ht3 : t ≤ 3 * T := by linarith
          rw [norm_mul]
          have hz := hCW1 t ht2'
          have hz' : CW * t ^ (1 / 6 + ε / 400) ≤ CW * (3 * T) ^ (1 / 6 + ε / 400) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) ht3 (by positivity)) hCW.le
          have hmo := moll_le X0 t
          calc _ ≤ (CW * (3 * T) ^ (1 / 6 + ε / 400)) * X0 :=
                mul_le_mul (hz.trans hz') hmo (norm_nonneg _) (by positivity)
            _ = X0 * (CW * (3 * T) ^ (1 / 6 + ε / 400)) := by ring
        have hlogγ : Real.log (ρ k).im ≤ 2 * ℓ := by
          have h1 : (ρ k).im ≤ T ^ 2 := le_sq_of hT25 (by linarith)
          have h2 := Real.log_le_log (by linarith) h1
          rw [Real.log_pow] at h2; push_cast at h2; exact h2
        have hlogγ0 : 0 ≤ Real.log (ρ k).im := Real.log_nonneg (by linarith)
        have h3p : (3 * T) ^ (1 / 6 + ε / 400) ≤ 3 * T ^ (1 / 6 + ε / 400) := by
          rw [Real.mul_rpow (by norm_num) hT0.le]
          have : (3:ℝ) ^ (1 / 6 + ε / 400) ≤ 3 := by
            calc (3:ℝ) ^ (1 / 6 + ε / 400) ≤ 3 ^ (1:ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
              _ = 3 := Real.rpow_one 3
          exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hT0.le _)
        have hWXT : W * X * T ^ (1 / 6 + ε / 400) ≤ T ^ (-(ε / 200)) := by
          rw [hWdef, hX, ← Real.rpow_add hT0, ← Real.rpow_add hT0]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        have hP0 : 0 ≤ T ^ (1 / 6 + ε / 400) := Real.rpow_nonneg hT0.le _
        have hchain : C₃ * W * (2 * Real.log (ρ k).im * (X0 * (CW * (3 * T) ^ (1 / 6 + ε / 400)))) ≤
            C₃ * W * (2 * (2 * ℓ) * (X * (CW * (3 * T ^ (1 / 6 + ε / 400))))) := by
          gcongr
        have hp1 : T ^ (-(ε / 200)) * T ^ (ε / 200) = 1 := by
          rw [← Real.rpow_add hT0]; simp
        have hneg0 : 0 ≤ T ^ (-(ε / 200)) := Real.rpow_nonneg hT0.le _
        have hw2 := mul_le_mul_of_nonneg_right hweyl hneg0
        have hw3 : 12 * C₃ * CW * ℓ * (W * X * T ^ (1 / 6 + ε / 400)) ≤
            12 * C₃ * CW * ℓ * T ^ (-(ε / 200)) :=
          mul_le_mul_of_nonneg_left hWXT (by positivity)
        have hint := mul_le_mul_of_nonneg_left hbound (mul_nonneg hC₃.le hW0.le)
        nlinarith
      have hO₂0 : O₂ = ∅ := Finset.eq_empty_of_forall_notMem fun k hk => hempty k hk
      rw [hO₂0, Finset.card_empty, Nat.cast_zero]
      positivity
  -- conclusion
  have hlog23 : Real.log (2 * T + 3) ≤ 2 * ℓ := by
    have h1 : 2 * T + 3 ≤ T ^ 2 := le_sq_of hT25 (by linarith)
    have := Real.log_le_log (by linarith) h1; rw [Real.log_pow] at this; push_cast at this
    exact this
  have hE0 : 0 ≤ E := Real.rpow_nonneg hT0.le _
  set K := 12 * C4 + 2 ^ 20 * C₂ * C₃ ^ 4 with hK
  have hcount : (O.card : ℝ) ≤ K * ℓ ^ 8 * E := by
    have hℓ8 : ℓ ≤ ℓ ^ 8 := le_self_pow₀ hℓ1 (by norm_num)
    have := mul_le_mul_of_nonneg_left hℓ8 (by positivity : 0 ≤ 12 * C4 * E)
    rw [hcard]; nlinarith
  have hℓ9 := log_pow_le (T := T) (δ := ε / 2) (by linarith) (by positivity) 9 (by norm_num)
  rw [← hℓ, show ((9:ℕ) : ℝ) / (ε / 2) = 18 / ε by field_simp; norm_num] at hℓ9
  have hexp : T ^ (ε / 2) * E = T ^ (a0 + ε) := by
    rw [hE, ← Real.rpow_add hT0]; congr 1; ring
  have hlog230 : 0 ≤ Real.log (2 * T + 3) := Real.log_nonneg (by linarith)
  calc (Complex.zeroCountOn riemannZeta {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T} : ℝ)
      ≤ A * Real.log (2 * T + 3) * O.card := hocc
    _ ≤ A * (2 * ℓ) * (K * ℓ ^ 8 * E) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hlog23 hA.le) hcount (Nat.cast_nonneg _)
          (by positivity)
    _ = 2 * A * K * E * ℓ ^ 9 := by ring
    _ ≤ 2 * A * K * E * ((18 / ε) ^ 9 * T ^ (ε / 2)) :=
        mul_le_mul_of_nonneg_left hℓ9 (by positivity)
    _ = 2 * A * K * (18 / ε) ^ 9 * (T ^ (ε / 2) * E) := by ring
    _ = 2 * A * K * (18 / ε) ^ 9 * T ^ (a0 + ε) := by rw [hexp]

lemma band_all (hH1 : H1) (hH2 : H2) (hH3 : H3) (hH4 : H4) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ σ T : ℝ, 4 / 5 ≤ σ → σ ≤ 1 → 2 ≤ T →
      (Complex.zeroCountOn riemannZeta {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T} : ℝ) ≤
        D * T ^ (3 * (1 - σ) / (3 * σ - 1) + ε) := by
  obtain ⟨D, T₁, hD, hB⟩ := band_bound hH1 hH2 hH3 hH4 hε hε1
  refine ⟨D + Complex.zeroCountOn riemannZeta
    {z : ℂ | 1 / 2 ≤ z.re ∧ z.re ≤ 1 ∧ 0 < z.im ∧ z.im ≤ 2 * T₁}, by positivity,
    fun σ T hσ1 hσ2 hT => ?_⟩
  have ha : 0 ≤ 3 * (1 - σ) / (3 * σ - 1) := div_nonneg (by linarith) (by linarith)
  have hT1 : 1 ≤ T ^ (3 * (1 - σ) / (3 * σ - 1) + ε) := Real.one_le_rpow (by linarith) (by linarith)
  have hN0 : (0:ℝ) ≤ Complex.zeroCountOn riemannZeta
      {z : ℂ | 1 / 2 ≤ z.re ∧ z.re ≤ 1 ∧ 0 < z.im ∧ z.im ≤ 2 * T₁} := Nat.cast_nonneg _
  by_cases h : T₁ ≤ T
  · calc _ ≤ D * T ^ (3 * (1 - σ) / (3 * σ - 1) + ε) := hB σ T hσ1 hσ2 h
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · have hle : (Complex.zeroCountOn riemannZeta
        {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T} : ℝ) ≤
        Complex.zeroCountOn riemannZeta
          {z : ℂ | 1 / 2 ≤ z.re ∧ z.re ≤ 1 ∧ 0 < z.im ∧ z.im ≤ 2 * T₁} := by
      exact_mod_cast zc_mono
        (S := {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T})
        (S' := {z : ℂ | 1 / 2 ≤ z.re ∧ z.re ≤ 1 ∧ 0 < z.im ∧ z.im ≤ 2 * T₁})
        (fun z hz => ⟨by linarith [hz.1], hz.2.1, by linarith [hz.2.2.1],
        by linarith [hz.2.2.2]⟩) (bx_bdd _ _ _)
    calc _ ≤ (Complex.zeroCountOn riemannZeta
          {z : ℂ | 1 / 2 ≤ z.re ∧ z.re ≤ 1 ∧ 0 < z.im ∧ z.im ≤ 2 * T₁} : ℝ) := hle
      _ ≤ (D + Complex.zeroCountOn riemannZeta
          {z : ℂ | 1 / 2 ≤ z.re ∧ z.re ≤ 1 ∧ 0 < z.im ∧ z.im ≤ 2 * T₁}) * 1 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hT1 (by positivity)

/-! ### Dyadic summation (copied from the Ingham reduction) -/

lemma power_two_bounds {T : ℝ} (hT : 2 ≤ T) :
    ∃ k : ℕ, 2 ≤ (2 : ℝ) ^ (k + 1) ∧ T ≤ (2 : ℝ) ^ (k + 1) ∧ (2 : ℝ) ^ (k + 1) ≤ 2 * T := by
  let P (k : ℕ) := T ≤ (2 : ℝ) ^ (k + 1)
  have hP : ∃ k, P k := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt T (by norm_num : (1 : ℝ) < 2)
    exact ⟨k, hk.le.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k))⟩
  let k := Nat.find hP
  have hk : P k := Nat.find_spec hP
  refine ⟨k, ?_, hk, ?_⟩
  · simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (show 1 ≤ k + 1 by omega))
  · by_cases hk0 : k = 0
    · rw [hk0]
      norm_num
      linarith
    · have hSmall := Nat.find_min hP
        (show k - 1 < Nat.find hP from Nat.sub_lt (Nat.pos_of_ne_zero hk0) (by decide))
      change ¬T ≤ (2 : ℝ) ^ ((k - 1) + 1) at hSmall
      rw [show k - 1 + 1 = k by omega] at hSmall
      rw [pow_succ, mul_comm]
      exact mul_le_mul_of_nonneg_left (lt_of_not_ge hSmall).le (by norm_num)

lemma dyadic {ε C amax : ℝ} (hε : 0 < ε) (hC : 0 < C) (P : ℝ → Prop) (a : ℝ → ℝ)
    (ha : ∀ σ, P σ → ε ≤ a σ ∧ a σ ≤ amax ∧ 1 / 2 ≤ σ)
    (hBand : ∀ σ T, P σ → 2 ≤ T → (Complex.zeroCountOn riemannZeta
      {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T} : ℝ) ≤ C * T ^ a σ) :
    ∃ D, 0 < D ∧ ∀ σ T, P σ → 2 ≤ T → (zetaZeroCount σ T : ℝ) ≤ D * T ^ a σ := by
  let base := (zetaZeroCount (1 / 2) 2 : ℝ)
  let K := base + C / ((2 : ℝ) ^ ε - 1)
  have hε2 : 1 < (2 : ℝ) ^ ε := Real.one_lt_rpow (by norm_num) hε
  have hε2' : 0 < (2 : ℝ) ^ ε - 1 := sub_pos.mpr hε2
  have hK : 0 < K := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (div_pos hC hε2')
  refine ⟨K * (2 : ℝ) ^ amax, by positivity, ?_⟩
  intro σ T hσ hT
  obtain ⟨hεa, hUp, hσh⟩ := ha σ hσ
  have ha0 : 0 < a σ := hε.trans_le hεa
  have hGa : (2 : ℝ) ^ ε ≤ (2 : ℝ) ^ a σ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hεa
  have hRec : K + C ≤ K * (2 : ℝ) ^ a σ := by
    have hbase : 0 ≤ base := by positivity
    have hQuot : C / ((2 : ℝ) ^ ε - 1) ≤ K := le_add_of_nonneg_left hbase
    have hQ := (div_le_iff₀ hε2').mp hQuot
    have hdiff := mul_le_mul_of_nonneg_left hGa hK.le
    linarith
  have hDyadic (k : ℕ) :
      (zetaZeroCount σ ((2 : ℝ) ^ (k + 1)) : ℝ) ≤ K * ((2 : ℝ) ^ (k + 1)) ^ a σ := by
    induction k with
    | zero =>
      norm_num only [zero_add, pow_one]
      have hb : (zetaZeroCount σ 2 : ℝ) ≤ base := by
        change (zetaZeroCount σ 2 : ℝ) ≤ (zetaZeroCount (1 / 2) 2 : ℝ)
        exact_mod_cast count_mono (σ := 1 / 2) (τ := σ) hσh (le_refl (2 : ℝ))
      have hbaseK : base ≤ K := le_add_of_nonneg_right (div_pos hC hε2').le
      exact hb.trans (hbaseK.trans
        (le_mul_of_one_le_right hK.le (Real.one_le_rpow (by norm_num) ha0.le)))
    | succ k ih =>
      let s := (2 : ℝ) ^ (k + 1)
      have hs : 2 ≤ s := by
        change 2 ≤ (2 : ℝ) ^ (k + 1)
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 1 ≤ k + 1 by omega)
      have he : (2 : ℝ) ^ (k.succ + 1) = 2 * s := by
        change (2 : ℝ) ^ (k + 1 + 1) = 2 * (2 : ℝ) ^ (k + 1)
        rw [pow_succ, mul_comm]
      rw [he, count_split σ s (by linarith), Nat.cast_add]
      calc
        _ ≤ K * s ^ a σ + C * s ^ a σ := add_le_add ih (hBand σ s hσ hs)
        _ = (K + C) * s ^ a σ := (add_mul _ _ _).symm
        _ ≤ (K * (2 : ℝ) ^ a σ) * s ^ a σ := mul_le_mul_of_nonneg_right hRec (by positivity)
        _ = _ := by rw [Real.mul_rpow (by norm_num) (by positivity), mul_assoc]
  obtain ⟨k, _, hk, hk'⟩ := power_two_bounds hT
  have hTP : 0 ≤ T := by linarith
  have hcount : (zetaZeroCount σ T : ℝ) ≤ (zetaZeroCount σ ((2 : ℝ) ^ (k + 1)) : ℝ) :=
    by exact_mod_cast count_mono (le_refl σ) hk
  calc
    _ ≤ K * ((2 : ℝ) ^ (k + 1)) ^ a σ := hcount.trans (hDyadic k)
    _ ≤ K * (2 * T) ^ a σ :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hk' ha0.le) hK.le
    _ = K * (2 : ℝ) ^ a σ * T ^ a σ := by rw [Real.mul_rpow (by norm_num) hTP, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hUp) hK.le)
      (by positivity)

/-! ### Main theorem -/

theorem main : H1 → H2 → H3 → H4 → OMA.R_DensityHypothesis_guth_maynard_zero_density_R1.H2 := by
  intro hH1 hH2 hH3 hH4 ε hε
  set ε' := min ε 1 with hε'def
  have hε' : 0 < ε' := lt_min hε one_pos
  have hε'1 : ε' ≤ 1 := min_le_right _ _
  have hε'e : ε' ≤ ε := min_le_left _ _
  obtain ⟨Cb, hCb, hband⟩ := band_all hH1 hH2 hH3 hH4 hε' hε'1
  obtain ⟨D, hD, hdy⟩ := dyadic (ε := ε') (amax := 1 + ε') hε' hCb
    (fun σ => 4 / 5 ≤ σ ∧ σ ≤ 1) (fun σ => 3 * (1 - σ) / (3 * σ - 1) + ε')
    (fun σ hσ => by
      have h0 : 0 ≤ 3 * (1 - σ) / (3 * σ - 1) :=
        div_nonneg (by linarith [hσ.2]) (by linarith [hσ.1])
      have h1 : 3 * (1 - σ) / (3 * σ - 1) ≤ 1 := by
        rw [div_le_iff₀ (by linarith [hσ.1])]; linarith [hσ.1]
      exact ⟨by linarith, by linarith, by linarith [hσ.1]⟩)
    (fun σ T hσ hT => hband σ T hσ.1 hσ.2 hT)
  refine ⟨D, hD, fun σ T hσ1 hσ2 hT => ?_⟩
  have ha : 0 ≤ 3 * (1 - σ) / (3 * σ - 1) := div_nonneg (by linarith) (by linarith)
  have hTe : T ^ (3 * (1 - σ) / (3 * σ - 1) + ε') ≤ T ^ (3 * (1 - σ) / (3 * σ - 1) + ε) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  exact (hdy σ T ⟨hσ1, hσ2⟩ hT).trans (mul_le_mul_of_nonneg_left hTe hD.le)

end OMA.R_DensityHypothesis_guth_maynard_zero_density_R1_H2_R2
