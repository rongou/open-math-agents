import FormalConjectures.ErdosProblems.«67»
import Mathlib

/-!
# Reduction of `Erdos67.erdos_67` (The Erdős Discrepancy Problem)

We slice `Erdos67.erdos_67` into two logically independent, substantive statements:

1. **`H1` (Generalized Borwein–Choi–Coons prime-power partial-sum theorem):**
   Every sign sequence `f : ℕ → ({-1, 1} : Finset ℝ)` that is `p`-multiplicative
   (`(f (p * n)).1 = (f p).1 * (f n).1` for `n ≥ 1`) and `p ^ r`-periodic away from `p`
   (`(f (n + p ^ r)).1 = (f n).1` for `n ≥ 1` with `¬ p ∣ n`) for some `p ≥ 2` and `r ≥ 1`
   has unbounded partial sums (`d = 1`). This classical family encompasses all completely
   multiplicative `±1` extensions of real Dirichlet characters of prime-power modulus (both
   even and odd), constant sign sequences, and `p`-adic coprime-periodic sign sequences.

2. **`H2` (Uniform Hamming-non-pretentious remainder):**
   Every sign sequence `f : ℕ → ({-1, 1} : Finset ℝ)` whose signed homogeneous dilations
   `k ↦ ± f (k * d)` (`d ≥ 1`) are uniformly Hamming-separated from all `p`-multiplicative,
   `p ^ r`-coprime-periodic templates `g` — meaning that for every template `g` and defect
   budget `M₀ : ℕ`, there exists a prefix length `N` on which every signed dilation disagrees
   with `g` at strictly more than `M₀` indices in `Finset.Icc 1 N` — still has unbounded
   homogeneous progression discrepancy.

In `main`, we prove the exact Hamming-to-`L¹` identity for `±1` sequences and deduce the
progression discrepancy stability inequality bridging `H1` and `H2`: whenever `f` admits signed
dilations matching a `p`-multiplicative, `p ^ r`-coprime-periodic template `g` up to `M₀` sign
disagreements on arbitrarily long prefixes (covering exact progressions, global negations,
finite modifications, and points whose signed dilation-orbit closure meets the template class),
applying `H1` to `g` at threshold `C + 2 * M₀` yields a homogeneous progression of `f` with
discrepancy strictly exceeding `C`.
-/

-- Reduction Erdos67.erdos_67.R3 of The Erdős discrepancy problem
-- Credit: @bigdegenenergy

open scoped Classical BigOperators

namespace OMA.R_Erdos67_erdos_67_R3

/-- Generalized Borwein–Choi–Coons theorem: every `p`-multiplicative, `p ^ r`-coprime-periodic
`±1` sequence (`p ≥ 2`, `r ≥ 1`) has unbounded partial sums. -/
def H1 : Prop :=
  ∀ (f : ℕ → ({-1, 1} : Finset ℝ)) (p r : ℕ),
    2 ≤ p → 1 ≤ r →
    (∀ n : ℕ, 1 ≤ n → (f (p * n)).1 = (f p).1 * (f n).1) →
    (∀ n : ℕ, 1 ≤ n → ¬ p ∣ n → (f (n + p ^ r)).1 = (f n).1) →
    ∀ C : ℝ, 0 < C →
      ∃ m : ℕ, 1 ≤ m ∧ C < |∑ k ∈ Finset.Icc 1 m, (f k).1|

/-- Complementary non-pretentious remainder: every `±1` sequence whose signed homogeneous
dilations are uniformly Hamming-separated from all `p`-multiplicative, `p ^ r`-coprime-periodic
templates has unbounded homogeneous progression discrepancy. -/
def H2 : Prop :=
  ∀ (f : ℕ → ({-1, 1} : Finset ℝ)),
    (∀ (g : ℕ → ({-1, 1} : Finset ℝ)) (p r M₀ : ℕ),
      2 ≤ p → 1 ≤ r →
      (∀ n : ℕ, 1 ≤ n → (g (p * n)).1 = (g p).1 * (g n).1) →
      (∀ n : ℕ, 1 ≤ n → ¬ p ∣ n → (g (n + p ^ r)).1 = (g n).1) →
      ∃ N : ℕ, ∀ d : ℕ, 1 ≤ d → ∀ σ : ({-1, 1} : Finset ℝ),
        M₀ < ((Finset.Icc 1 N).filter (fun k => (f (k * d)).1 ≠ σ.1 * (g k).1)).card) →
    ∀ C : ℝ, 0 < C →
      ∃ᵉ (d ≥ 1) (m ≥ 1), C < |∑ k ∈ Finset.Icc 1 m, (f (k * d)).1|

/-! ### Hamming-to-`L¹` identity and progression discrepancy stability for `±1` sequences -/

lemma sign_eq_neg_one_or_one (x : ({-1, 1} : Finset ℝ)) : x.1 = -1 ∨ x.1 = 1 := by
  have hx := x.2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  exact hx

lemma abs_sign_eq_one (x : ({-1, 1} : Finset ℝ)) : |x.1| = 1 := by
  rcases sign_eq_neg_one_or_one x with h | h <;> simp [h]

lemma abs_sign_sub_mul_eq (a b σ : ({-1, 1} : Finset ℝ)) :
    |a.1 - σ.1 * b.1| = if a.1 = σ.1 * b.1 then 0 else 2 := by
  rcases sign_eq_neg_one_or_one a with ha | ha <;>
    rcases sign_eq_neg_one_or_one b with hb | hb <;>
    rcases sign_eq_neg_one_or_one σ with hσ | hσ <;>
    norm_num [ha, hb, hσ]

lemma sum_abs_sign_sub_mul_eq_two_mul_card
    (f g : ℕ → ({-1, 1} : Finset ℝ)) (σ : ({-1, 1} : Finset ℝ)) (d : ℕ) (s : Finset ℕ) :
    ∑ k ∈ s, |(f (k * d)).1 - σ.1 * (g k).1| =
      2 * ((s.filter (fun k => (f (k * d)).1 ≠ σ.1 * (g k).1)).card : ℝ) := by
  have hterm : ∀ k ∈ s,
      |(f (k * d)).1 - σ.1 * (g k).1| =
        if (f (k * d)).1 ≠ σ.1 * (g k).1 then (2 : ℝ) else 0 := by
    intro k _
    rw [abs_sign_sub_mul_eq (f (k * d)) (g k) σ]
    by_cases h : (f (k * d)).1 = σ.1 * (g k).1 <;> simp [h]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, mul_comm]

lemma sum_sub_sign_mul_le_two_mul_card
    (f g : ℕ → ({-1, 1} : Finset ℝ)) (σ : ({-1, 1} : Finset ℝ)) (d m : ℕ) :
    |(∑ k ∈ Finset.Icc 1 m, (f (k * d)).1) -
        σ.1 * (∑ k ∈ Finset.Icc 1 m, (g k).1)| ≤
      2 * (((Finset.Icc 1 m).filter (fun k => (f (k * d)).1 ≠ σ.1 * (g k).1)).card : ℝ) := by
  calc
    |(∑ k ∈ Finset.Icc 1 m, (f (k * d)).1) - σ.1 * (∑ k ∈ Finset.Icc 1 m, (g k).1)|
        = |∑ k ∈ Finset.Icc 1 m, ((f (k * d)).1 - σ.1 * (g k).1)| := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    _ ≤ ∑ k ∈ Finset.Icc 1 m, |(f (k * d)).1 - σ.1 * (g k).1| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = 2 * (((Finset.Icc 1 m).filter (fun k => (f (k * d)).1 ≠ σ.1 * (g k).1)).card : ℝ) :=
          sum_abs_sign_sub_mul_eq_two_mul_card f g σ d (Finset.Icc 1 m)

lemma discrepancy_of_hamming_approx
    (f g : ℕ → ({-1, 1} : Finset ℝ)) (σ : ({-1, 1} : Finset ℝ))
    {d m M₀ : ℕ} {C : ℝ}
    (hcard : ((Finset.Icc 1 m).filter (fun k => (f (k * d)).1 ≠ σ.1 * (g k).1)).card ≤ M₀)
    (hbig : C + 2 * (M₀ : ℝ) < |∑ k ∈ Finset.Icc 1 m, (g k).1|) :
    C < |∑ k ∈ Finset.Icc 1 m, (f (k * d)).1| := by
  let Sf : ℝ := ∑ k ∈ Finset.Icc 1 m, (f (k * d)).1
  let Sg : ℝ := ∑ k ∈ Finset.Icc 1 m, (g k).1
  have hdiff : |Sf - σ.1 * Sg| ≤ 2 * (M₀ : ℝ) := by
    refine (sum_sub_sign_mul_le_two_mul_card f g σ d m).trans ?_
    have hcardR :
        (((Finset.Icc 1 m).filter (fun k => (f (k * d)).1 ≠ σ.1 * (g k).1)).card : ℝ) ≤
          (M₀ : ℝ) := by exact_mod_cast hcard
    linarith
  have hσSg : |σ.1 * Sg| = |Sg| := by
    rw [abs_mul, abs_sign_eq_one σ, one_mul]
  have htri : |Sg| ≤ |Sf| + |Sf - σ.1 * Sg| := by
    calc
      |Sg| = |σ.1 * Sg| := hσSg.symm
      _ = |Sf - (Sf - σ.1 * Sg)| := by congr 1; ring
      _ ≤ |Sf| + |Sf - σ.1 * Sg| := abs_sub _ _
  have hbig' : C + 2 * (M₀ : ℝ) < |Sg| := hbig
  change C < |Sf|
  linarith

/-! ### Main reduction -/

theorem main : H1 → H2 → type_of% @Erdos67.erdos_67 := by
  intro h1 h2 f C hC
  by_cases hsep :
      ∀ (g : ℕ → ({-1, 1} : Finset ℝ)) (p r M₀ : ℕ),
        2 ≤ p → 1 ≤ r →
        (∀ n : ℕ, 1 ≤ n → (g (p * n)).1 = (g p).1 * (g n).1) →
        (∀ n : ℕ, 1 ≤ n → ¬ p ∣ n → (g (n + p ^ r)).1 = (g n).1) →
        ∃ N : ℕ, ∀ d : ℕ, 1 ≤ d → ∀ σ : ({-1, 1} : Finset ℝ),
          M₀ < ((Finset.Icc 1 N).filter (fun k => (f (k * d)).1 ≠ σ.1 * (g k).1)).card
  · exact h2 f hsep C hC
  · push_neg at hsep
    rcases hsep with ⟨g, p, r, M₀, hp, hr, hmul, hper, happrox⟩
    have hC' : 0 < C + 2 * (M₀ : ℝ) := by positivity
    obtain ⟨m, hm, hbig⟩ := h1 g p r hp hr hmul hper (C + 2 * (M₀ : ℝ)) hC'
    obtain ⟨d, hd, σ, hcard⟩ := happrox m
    exact ⟨d, hd, m, hm, discrepancy_of_hamming_approx f g σ hcard hbig⟩

end OMA.R_Erdos67_erdos_67_R3
