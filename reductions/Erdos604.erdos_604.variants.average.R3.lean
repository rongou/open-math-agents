import FormalConjectures.ErdosProblems.«604»

/-! # General-position subset reduction for the average pinned-distance conjecture

For any finite point set $B \subset \mathbb{R}^2$ in general position
(`EuclideanGeometry.NonTrilinear`, i.e., no three points collinear), every perpendicular bisector
between two distinct points of $B$ is a line and hence meets $B$ in at most two points. Double
counting isosceles triples and applying Cauchy-Schwarz twice (Szemeredi-Erdos [Er75f]) yields the
exact quadratic bound
$$|B|(|B| - 1) \le 3 \sum_{x \in B} d_B(x),$$
isolated below as `H1`.

Because `distinctDistancesFrom` is monotone with respect to subsets, any $n$-point configuration
$A \subset \mathbb{R}^2$ containing a general-position subset $B \subseteq A$ with
$|B|^2 \sqrt{\log n} \ge n^2$ (that is, $|B| \ge n / (\log n)^{1/4}$) already satisfies
$$\sum_{x \in A} d_A(x) \ge \sum_{x \in B} d_B(x) \ge \frac{1}{6}\frac{n^2}{\sqrt{\log n}}$$
for all $n \ge 2$. Hypothesis `H2` states the complementary open case where every general-position
subset of $A$ has size strictly below $n / (\log n)^{1/4}$ (such as the extremal integer grid,
where every `NonTrilinear` subset has size at most $2\sqrt{n}$).
-/

-- Credit: @bigdegenenergy
open Filter
open scoped EuclideanGeometry Finset

namespace OMA.R_Erdos604_erdos_604_variants_average_R3

/-- Szemeredi-Erdos general-position bound: a finite planar set with no three collinear points
determines at least $|B|(|B| - 1) / 3$ summed pinned distinct distances. -/
def H1 : Prop :=
  ∀ B : Finset ℝ², EuclideanGeometry.NonTrilinear (B : Set ℝ²) →
    #B * (#B - 1) ≤ 3 * ∑ x ∈ B, distinctDistancesFrom B x

/-- The remaining open regime: configurations in which every general-position (`NonTrilinear`)
subset has size strictly below $n / (\log n)^{1/4}$. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ², #A = n →
    (∀ B ⊆ A, EuclideanGeometry.NonTrilinear (B : Set ℝ²) →
      (#B : ℝ) ^ 2 * (n : ℝ).log.sqrt < (n : ℝ) ^ 2) →
    C * (n : ℝ) ^ 2 / (n : ℝ).log.sqrt ≤ ((∑ x ∈ A, distinctDistancesFrom A x : ℕ) : ℝ)

lemma distinctDistancesFrom_mono {B A : Finset ℝ²} (hBA : B ⊆ A) (x : ℝ²) :
    distinctDistancesFrom B x ≤ distinctDistancesFrom A x := by
  classical
  unfold distinctDistancesFrom
  apply Finset.card_le_card
  apply Finset.image_subset_image
  exact @Finset.erase_subset_erase _ (fun a b : ℝ² => Classical.propDecidable (a = b)) x _ _ hBA

lemma sum_distinctDistancesFrom_mono {B A : Finset ℝ²} (hBA : B ⊆ A) :
    ∑ x ∈ B, distinctDistancesFrom B x ≤ ∑ x ∈ A, distinctDistancesFrom A x := by
  calc
    ∑ x ∈ B, distinctDistancesFrom B x
      ≤ ∑ x ∈ B, distinctDistancesFrom A x :=
        Finset.sum_le_sum fun x _ => distinctDistancesFrom_mono hBA x
    _ ≤ ∑ x ∈ A, distinctDistancesFrom A x :=
        Finset.sum_le_sum_of_subset_of_nonneg hBA fun _ _ _ => Nat.zero_le _

lemma four_mul_sqrt_log_lt_sq {n : ℕ} (hn : 2 ≤ n) :
    0 < (n : ℝ).log.sqrt ∧ 4 * (n : ℝ).log.sqrt < (n : ℝ) ^ 2 := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1 : (1 : ℝ) < (n : ℝ) := by linarith
  have hlog_pos : 0 < (n : ℝ).log := Real.log_pos hn1
  have hsqrt_pos : 0 < (n : ℝ).log.sqrt := Real.sqrt_pos.2 hlog_pos
  refine ⟨hsqrt_pos, ?_⟩
  have hlog_lt : (n : ℝ).log < (n : ℝ) - 1 := Real.log_lt_sub_one_of_pos hn0 hn1.ne'
  have hpoly : (n : ℝ) - 1 ≤ ((n : ℝ) ^ 2 / 4) ^ 2 := by
    have hsq : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by
      calc (4 : ℝ) = 2 * 2 := by norm_num
        _ ≤ (n : ℝ) * (n : ℝ) := mul_le_mul hn2 hn2 (by norm_num) hn0.le
        _ = (n : ℝ) ^ 2 := by ring
    have hcube : (8 : ℝ) ≤ (n : ℝ) ^ 3 := by
      calc (8 : ℝ) = 2 * 4 := by norm_num
        _ ≤ (n : ℝ) * (n : ℝ) ^ 2 := mul_le_mul hn2 hsq (by norm_num) hn0.le
        _ = (n : ℝ) ^ 3 := by ring
    have hfac : 0 ≤ ((n : ℝ) - 2) * ((n : ℝ) ^ 3 + 2 * (n : ℝ) ^ 2 + 4 * (n : ℝ) - 8) / 16 :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
    have hid : ((n : ℝ) ^ 2 / 4) ^ 2 - ((n : ℝ) - 1) =
        ((n : ℝ) - 2) * ((n : ℝ) ^ 3 + 2 * (n : ℝ) ^ 2 + 4 * (n : ℝ) - 8) / 16 := by ring
    linarith
  have hsq_lt : (n : ℝ).log < ((n : ℝ) ^ 2 / 4) ^ 2 := hlog_lt.trans_le hpoly
  have hsqrt_lt : (n : ℝ).log.sqrt < (n : ℝ) ^ 2 / 4 := by
    calc
      (n : ℝ).log.sqrt < (((n : ℝ) ^ 2 / 4) ^ 2).sqrt := Real.sqrt_lt_sqrt hlog_pos.le hsq_lt
      _ = (n : ℝ) ^ 2 / 4 := Real.sqrt_sq (by positivity)
  linarith

lemma rich_nonTrilinear_subset {A B : Finset ℝ²} {n : ℕ}
    (h₁ : H1) (hn : 2 ≤ n) (hBA : B ⊆ A)
    (hnt : EuclideanGeometry.NonTrilinear (B : Set ℝ²))
    (hB_large : (n : ℝ) ^ 2 ≤ (#B : ℝ) ^ 2 * (n : ℝ).log.sqrt) :
    (1 / 6 : ℝ) * (n : ℝ) ^ 2 / (n : ℝ).log.sqrt ≤
      ((∑ x ∈ A, distinctDistancesFrom A x : ℕ) : ℝ) := by
  obtain ⟨hsqrt_pos, h4⟩ := four_mul_sqrt_log_lt_sq hn
  have hmul : 4 * (n : ℝ).log.sqrt < (#B : ℝ) ^ 2 * (n : ℝ).log.sqrt := h4.trans_le hB_large
  have hB_sq_gt : (4 : ℝ) < (#B : ℝ) ^ 2 := lt_of_mul_lt_mul_right hmul hsqrt_pos.le
  have hB2 : 2 ≤ #B := by
    by_contra! hlt
    have hb1 : (#B : ℝ) ≤ 1 := by exact_mod_cast (show #B ≤ 1 by omega)
    have hb0 : 0 ≤ (#B : ℝ) := Nat.cast_nonneg #B
    have hbsq : (#B : ℝ) ^ 2 ≤ 1 := by
      calc (#B : ℝ) ^ 2 = (#B : ℝ) * (#B : ℝ) := sq (#B : ℝ)
        _ ≤ 1 * 1 := mul_le_mul hb1 hb1 hb0 zero_le_one
        _ = 1 := one_mul 1
    linarith
  have h_nat : #B * (#B - 1) ≤ 3 * ∑ x ∈ A, distinctDistancesFrom A x :=
    (h₁ B hnt).trans (Nat.mul_le_mul_left 3 (sum_distinctDistancesFrom_mono hBA))
  have h_real : (#B : ℝ) * ((#B : ℝ) - 1) ≤ 3 * ((∑ x ∈ A, distinctDistancesFrom A x : ℕ) : ℝ) := by
    have hcast : ((#B * (#B - 1) : ℕ) : ℝ) ≤ ((3 * ∑ x ∈ A, distinctDistancesFrom A x : ℕ) : ℝ) := by
      exact_mod_cast h_nat
    rwa [Nat.cast_mul, Nat.cast_sub (show 1 ≤ #B by omega), Nat.cast_one, Nat.cast_mul,
      Nat.cast_ofNat] at hcast
  have hB2_real : (2 : ℝ) ≤ (#B : ℝ) := by exact_mod_cast hB2
  have hB0_real : (0 : ℝ) ≤ (#B : ℝ) := Nat.cast_nonneg #B
  have hsq_le : (#B : ℝ) ^ 2 ≤ 2 * ((#B : ℝ) * ((#B : ℝ) - 1)) := by
    have hsub : (#B : ℝ) ≤ 2 * ((#B : ℝ) - 1) := by linarith
    calc (#B : ℝ) ^ 2 = (#B : ℝ) * (#B : ℝ) := sq (#B : ℝ)
      _ ≤ (#B : ℝ) * (2 * ((#B : ℝ) - 1)) := mul_le_mul_of_nonneg_left hsub hB0_real
      _ = 2 * ((#B : ℝ) * ((#B : ℝ) - 1)) := by ring
  have hB_sum : (#B : ℝ) ^ 2 ≤ 6 * ((∑ x ∈ A, distinctDistancesFrom A x : ℕ) : ℝ) := by
    linarith
  have hB_sum_mul : (#B : ℝ) ^ 2 * (n : ℝ).log.sqrt ≤
      6 * ((∑ x ∈ A, distinctDistancesFrom A x : ℕ) : ℝ) * (n : ℝ).log.sqrt :=
    mul_le_mul_of_nonneg_right hB_sum hsqrt_pos.le
  apply (div_le_iff₀ hsqrt_pos).2
  linarith

theorem main : H1 → H2 → type_of% @Erdos604.erdos_604.variants.average := by
  intro h₁ h₂
  obtain ⟨C₂, hC₂, h_rem⟩ := h₂
  refine ⟨min (1 / 6 : ℝ) C₂, lt_min (by norm_num) hC₂, ?_⟩
  filter_upwards [h_rem, eventually_ge_atTop (2 : ℕ)] with n hn_rem hn2 A hA
  have hsqrt_nn : 0 ≤ (n : ℝ).log.sqrt := Real.sqrt_nonneg _
  by_cases hsmall : ∀ B ⊆ A, EuclideanGeometry.NonTrilinear (B : Set ℝ²) →
      (#B : ℝ) ^ 2 * (n : ℝ).log.sqrt < (n : ℝ) ^ 2
  · have hbound := hn_rem A hA hsmall
    have hmin : min (1 / 6 : ℝ) C₂ ≤ C₂ := min_le_right _ _
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hmin (sq_nonneg _)) hsqrt_nn).trans hbound
  · simp only [not_forall, not_lt, exists_prop] at hsmall
    obtain ⟨B, hBA, hnt, hB_large⟩ := hsmall
    have hbound := rich_nonTrilinear_subset h₁ hn2 hBA hnt hB_large
    have hmin : min (1 / 6 : ℝ) C₂ ≤ (1 / 6 : ℝ) := min_le_left _ _
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hmin (sq_nonneg _)) hsqrt_nn).trans hbound

end OMA.R_Erdos604_erdos_604_variants_average_R3
