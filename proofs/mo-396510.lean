import OMAStatements.S_mo_396510
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.Deriv.Inv

open scoped ContDiff

private lemma contDiffAt_linear_mul (c d : ℝ) (z : ℝ) :
    ContDiffAt ℝ ⊤ (fun w : ℝ => c * w + d) z :=
  ((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const)

private lemma hasDerivAt_linear (c d z : ℝ) :
    HasDerivAt (fun w : ℝ => c * w + d) c z := by
  have h1 : HasDerivAt (fun w : ℝ => c * w) (c * 1) z := (hasDerivAt_id z).const_mul c
  simpa using h1.add_const d

private lemma hasDerivAt_mobius {a b c d z : ℝ} (hdet : a * d - b * c = 1) (hz : c * z + d ≠ 0) :
    HasDerivAt (fun w : ℝ => (a * w + b) / (c * w + d)) ((c * z + d) ^ (-2 : ℤ)) z := by
  have hnum := hasDerivAt_linear a b z
  have hden := hasDerivAt_linear c d z
  have hdiv := hnum.div hden hz
  have hval : (a * (c * z + d) - (a * z + b) * c) / (c * z + d) ^ 2 = (c * z + d) ^ (-2 : ℤ) := by
    rw [zpow_neg, zpow_ofNat]
    have : a * (c * z + d) - (a * z + b) * c = 1 := by linarith
    rw [this, one_div]
  exact hval ▸ hdiv

private lemma contDiffAt_zpow_mul_mobius {a b c d : ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f)
    (k : ℤ) {z : ℝ} (hz : c * z + d ≠ 0) :
    ContDiffAt ℝ ⊤ (fun w : ℝ => (c * w + d) ^ k * f ((a * w + b) / (c * w + d))) z := by
  have hlin1 : ContDiffAt ℝ ⊤ (fun w : ℝ => a * w + b) z := contDiffAt_linear_mul a b z
  have hlin2 : ContDiffAt ℝ ⊤ (fun w : ℝ => c * w + d) z := contDiffAt_linear_mul c d z
  have hmob : ContDiffAt ℝ ⊤ (fun w : ℝ => (a * w + b) / (c * w + d)) z := hlin1.div hlin2 hz
  have hfcomp : ContDiffAt ℝ ⊤ (fun w : ℝ => f ((a * w + b) / (c * w + d))) z :=
    (hf.contDiffAt).comp z hmob
  have hzpow : ContDiffAt ℝ ⊤ (fun w : ℝ => (c * w + d) ^ k) z := by
    cases k with
    | ofNat m => simpa using hlin2.pow m
    | negSucc m =>
      have : (fun w : ℝ => (c * w + d) ^ (Int.negSucc m)) =
          fun w => ((c * w + d) ^ (m + 1))⁻¹ := by
        ext w; rw [zpow_negSucc]
      rw [this]
      exact (hlin2.pow (m + 1)).inv (pow_ne_zero _ hz)
  exact hzpow.mul hfcomp

private lemma iteratedDeriv_linear_mul_of_open {U : Set ℝ} (hU : IsOpen U) (c d : ℝ)
    {g : ℝ → ℝ} (hg : ContDiffOn ℝ ⊤ g U) :
    ∀ (m : ℕ) {z : ℝ}, z ∈ U →
      iteratedDeriv (m + 1) (fun w => (c * w + d) * g w) z =
        (c * z + d) * iteratedDeriv (m + 1) g z + (m + 1 : ℝ) * c * iteratedDeriv m g z := by
  intro m
  induction m with
  | zero =>
    intro z hz
    simp only [iteratedDeriv_succ, iteratedDeriv_zero, Nat.cast_zero, zero_add, one_mul]
    have hgdiff : DifferentiableAt ℝ g z :=
      ((hg.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))
    have hmul : HasDerivAt (fun w => (c * w + d) * g w)
        (c * g z + (c * z + d) * deriv g z) z :=
      (hasDerivAt_linear c d z).mul hgdiff.hasDerivAt
    rw [hmul.deriv]; ring
  | succ m ih =>
    intro z hz
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv (m + 1) (fun w => (c * w + d) * g w) =ᶠ[nhds z]
        fun w => (c * w + d) * iteratedDeriv (m + 1) g w +
          ((m : ℝ) + 1) * c * iteratedDeriv m g w := by
      filter_upwards [hU.mem_nhds hz] with w hw
      exact ih hw
    rw [hev.deriv_eq]
    have hdiff : ∀ k : ℕ, DifferentiableAt ℝ (iteratedDeriv k g) z := fun k => by
      have hd : DifferentiableAt ℝ (iteratedDerivWithin k g U) z :=
        (hg.differentiableOn_iteratedDerivWithin (by simp) hU.uniqueDiffOn).differentiableAt
          (hU.mem_nhds hz)
      exact hd.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw => (iteratedDerivWithin_of_isOpen hU hw).symm)
    have hg1 : DifferentiableAt ℝ (iteratedDeriv (m + 1) g) z := hdiff (m + 1)
    have hg0 : DifferentiableAt ℝ (iteratedDeriv m g) z := hdiff m
    have h1 : HasDerivAt (fun w => (c * w + d) * iteratedDeriv (m + 1) g w)
        (c * iteratedDeriv (m + 1) g z + (c * z + d) * deriv (iteratedDeriv (m + 1) g) z) z :=
      (hasDerivAt_linear c d z).fun_mul hg1.hasDerivAt
    have h2 : HasDerivAt (fun w => ((m : ℝ) + 1) * c * iteratedDeriv m g w)
        (((m : ℝ) + 1) * c * deriv (iteratedDeriv m g) z) z :=
      hg0.hasDerivAt.const_mul (((m : ℝ) + 1) * c)
    rw [(h1.fun_add h2).deriv, ← iteratedDeriv_succ, ← iteratedDeriv_succ]
    push_cast; ring

theorem OMA.solution : type_of% @OMA.S_mo_396510.main := by
  intro a b c d hdet f hf n
  let U : Set ℝ := {w | c * w + d ≠ 0}
  have hU : IsOpen U :=
    isOpen_ne.preimage ((continuous_const.mul continuous_id).add continuous_const)
  induction n with
  | zero =>
    intro z _
    simp
  | succ n ih =>
    intro z hz
    have hzU : z ∈ U := hz
    let h : ℝ → ℝ := fun w => (c * w + d) ^ ((n : ℤ) - 1) * f ((a * w + b) / (c * w + d))
    have hev1 : (fun w => (c * w + d) ^ (((n + 1 : ℕ) : ℤ) - 1) * f ((a * w + b) / (c * w + d))) =ᶠ[nhds z]
        fun w => (c * w + d) * h w := by
      filter_upwards [hU.mem_nhds hzU] with w hw
      simp only [h]
      have hexp : (c * w + d) ^ (((n + 1 : ℕ) : ℤ) - 1) = (c * w + d) * (c * w + d) ^ ((n : ℤ) - 1) := by
        have : (((n + 1 : ℕ) : ℤ) - 1) = 1 + ((n : ℤ) - 1) := by omega
        rw [this, zpow_add₀ hw, zpow_one]
      rw [hexp, mul_assoc]
    rw [hev1.iteratedDeriv_eq]
    have hh_smooth : ContDiffOn ℝ ⊤ h U := fun w hw =>
      (contDiffAt_zpow_mul_mobius hf ((n : ℤ) - 1) hw).contDiffWithinAt
    rw [iteratedDeriv_linear_mul_of_open hU c d hh_smooth n hzU]
    have hev2 : iteratedDeriv n h =ᶠ[nhds z]
        fun w => (c * w + d) ^ (-(n : ℤ) - 1) * iteratedDeriv n f ((a * w + b) / (c * w + d)) := by
      filter_upwards [hU.mem_nhds hzU] with w hw
      exact ih w hw
    have hdh : iteratedDeriv (n + 1) h z =
        deriv (fun w => (c * w + d) ^ (-(n : ℤ) - 1) * iteratedDeriv n f ((a * w + b) / (c * w + d))) z := by
      rw [iteratedDeriv_succ, hev2.deriv_eq]
    have hfn_diff : DifferentiableAt ℝ (iteratedDeriv n f) ((a * z + b) / (c * z + d)) := by
      have hdon := (hf.contDiffOn (s := Set.univ)).differentiableOn_iteratedDerivWithin
        (m := n) (by simp) uniqueDiffOn_univ
      rw [iteratedDerivWithin_univ] at hdon
      exact hdon.differentiableAt Filter.univ_mem
    have hcomp : HasDerivAt (fun w => iteratedDeriv n f ((a * w + b) / (c * w + d)))
        (deriv (iteratedDeriv n f) ((a * z + b) / (c * z + d)) * (c * z + d) ^ (-2 : ℤ)) z := by
      simpa [Function.comp_def] using
        HasDerivAt.comp z hfn_diff.hasDerivAt (hasDerivAt_mobius hdet hz)
    have hzpow : HasDerivAt (fun w => (c * w + d) ^ (-(n : ℤ) - 1))
        (((-(n : ℤ) - 1 : ℤ) : ℝ) * (c * z + d) ^ (-(n : ℤ) - 1 - 1) * c) z := by
      have h1 := hasDerivAt_zpow (-(n : ℤ) - 1) (c * z + d) (Or.inl hz)
      exact HasDerivAt.comp z h1 (hasDerivAt_linear c d z)
    have hprod := hzpow.fun_mul hcomp
    rw [hdh, hprod.deriv, ih z hz, ← iteratedDeriv_succ]
    have hp1 : (c * z + d) * (c * z + d) ^ (-(n : ℤ) - 1 - 1) = (c * z + d) ^ (-(n : ℤ) - 1) := by
      have : (-(n : ℤ) - 1) = 1 + (-(n : ℤ) - 1 - 1) := by omega
      conv_rhs => rw [this, zpow_add₀ hz, zpow_one]
    have hp2 : (c * z + d) * ((c * z + d) ^ (-(n : ℤ) - 1) * (c * z + d) ^ (-2 : ℤ)) =
        (c * z + d) ^ (-((n + 1 : ℕ) : ℤ) - 1) := by
      have : (-((n + 1 : ℕ) : ℤ) - 1) = 1 + ((-(n : ℤ) - 1) + (-2 : ℤ)) := by omega
      rw [this, zpow_add₀ hz, zpow_add₀ hz, zpow_one]
    push_cast at hp2 ⊢
    linear_combination
      (-(n : ℝ) - 1) * c * iteratedDeriv n f ((a * z + b) / (c * z + d)) * hp1 +
      iteratedDeriv (n + 1) f ((a * z + b) / (c * z + d)) * hp2
