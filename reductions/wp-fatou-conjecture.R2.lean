import OMAStatements.S_wp_fatou_conjecture

/-!
# Fatou conjecture — Reduction R2

Credit: @bigdegenenergy

This reduction decomposes the complex Fatou conjecture for the quadratic family
`quadMap c z = z ^ 2 + c` into two independent hypotheses:

* `H1`: openness of the hyperbolic parameter locus `{c : ℂ | IsHyperbolicParam c}` (a classical
  theorem of complex dynamics, proved via persistence of escape past the escape radius and
  contraction-mapping persistence of attracting cycles);
* `H2`: density of hyperbolic parameters in the interior of the Mandelbrot set
  `{c : ℂ | IsBounded (Set.range fun k => (quadMap c)^[k] 0)}` (the open Douady–Hubbard
  no-queer-components conjecture).

To combine `H1` and `H2` into `IsOpen {c | IsHyperbolicParam c} ∧ Dense {c | IsHyperbolicParam c}`,
we prove the classical escape-radius dichotomy for quadratic polynomials: every parameter `c`
outside the Mandelbrot set (whose critical orbit `k ↦ (quadMap c)^[k] 0` is unbounded) exceeds
the escape radius `‖c‖ + 2` at some iterate and thereafter diverges to `cobounded ℂ`, so the
complement of the Mandelbrot set is contained in `{c | IsHyperbolicParam c}`. By `closure_compl`,
every parameter outside `interior M`—including the entire boundary `∂M`—lies in `closure Mᶜ` and
hence in `closure {c | IsHyperbolicParam c}`. Combining this with `H2` covers `ℂ`.
-/

namespace OMA.R_wp_fatou_conjecture_R2

open OMA.S_wp_fatou_conjecture
open Filter Topology Bornology

/-- Openness of the hyperbolic parameter locus for the quadratic family `z ↦ z ^ 2 + c`. -/
def H1 : Prop :=
  IsOpen {c : ℂ | IsHyperbolicParam c}

/-- Density of hyperbolic parameters in the interior of the Mandelbrot set
(the set of parameters `c : ℂ` whose critical orbit `k ↦ (quadMap c)^[k] 0` is bounded). -/
def H2 : Prop :=
  interior {c : ℂ | IsBounded (Set.range fun k => (quadMap c)^[k] 0)} ⊆
    closure {c : ℂ | IsHyperbolicParam c}

/-- One-step escape estimate: once `‖z‖ ≥ ‖c‖ + 2`, applying `quadMap c` increases the norm
by at least `2`. -/
lemma norm_quadMap_ge_of_ge {c z : ℂ} (hz : ‖c‖ + 2 ≤ ‖z‖) :
    ‖z‖ + 2 ≤ ‖quadMap c z‖ := by
  have hc : 0 ≤ ‖c‖ := norm_nonneg c
  have hsub : ‖z‖ ^ 2 ≤ ‖quadMap c z‖ + ‖c‖ := by
    calc
      ‖z‖ ^ 2 = ‖z ^ 2‖ := (norm_pow z 2).symm
      _ = ‖quadMap c z - c‖ := by
        unfold quadMap
        ring_nf
      _ ≤ ‖quadMap c z‖ + ‖c‖ := norm_sub_le (quadMap c z) c
  have hsq : 2 * ‖z‖ ≤ ‖z‖ ^ 2 := by nlinarith
  linarith

/-- Iterated escape estimate: once `‖z‖ ≥ ‖c‖ + 2`, the `m`-th iterate `(quadMap c)^[m] z` has
norm at least `‖c‖ + 2 + 2 * m`. -/
lemma norm_iterate_quadMap_ge {c z : ℂ} (hz : ‖c‖ + 2 ≤ ‖z‖) (m : ℕ) :
    ‖c‖ + 2 + 2 * (m : ℝ) ≤ ‖(quadMap c)^[m] z‖ := by
  induction m with
  | zero =>
    simpa using hz
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    have hstep : ‖(quadMap c)^[m] z‖ + 2 ≤ ‖quadMap c ((quadMap c)^[m] z)‖ :=
      norm_quadMap_ge_of_ge (by linarith)
    push_cast
    linarith

/-- Escape criterion: if some iterate `(quadMap c)^[n] 0` has norm at least `‖c‖ + 2`, then the
critical orbit escapes to infinity (`cobounded ℂ`). -/
lemma tendsto_cobounded_of_norm_iterate_ge {c : ℂ} {n : ℕ}
    (hn : ‖c‖ + 2 ≤ ‖(quadMap c)^[n] 0‖) :
    Tendsto (fun k => (quadMap c)^[k] 0) atTop (cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded, Filter.tendsto_atTop]
  intro b
  rw [Filter.eventually_atTop]
  refine ⟨n + Nat.ceil b, fun k hk => ?_⟩
  have hkn : (k - n) + n = k := Nat.sub_add_cancel (by omega)
  have hiter : ‖c‖ + 2 + 2 * ((k - n : ℕ) : ℝ) ≤ ‖(quadMap c)^[k] 0‖ := by
    calc
      ‖c‖ + 2 + 2 * ((k - n : ℕ) : ℝ) ≤ ‖(quadMap c)^[k - n] ((quadMap c)^[n] 0)‖ :=
        norm_iterate_quadMap_ge hn (k - n)
      _ = ‖(quadMap c)^[(k - n) + n] 0‖ := by rw [Function.iterate_add_apply]
      _ = ‖(quadMap c)^[k] 0‖ := by rw [hkn]
  have hceil : b ≤ (Nat.ceil b : ℝ) := Nat.le_ceil b
  have hsub_ge : (Nat.ceil b : ℝ) ≤ ((k - n : ℕ) : ℝ) := by
    exact_mod_cast (by omega : Nat.ceil b ≤ k - n)
  have hc : 0 ≤ ‖c‖ := norm_nonneg c
  have hsub_nonneg : 0 ≤ ((k - n : ℕ) : ℝ) := Nat.cast_nonneg (k - n)
  linarith

/-- Escape-radius dichotomy for the Mandelbrot set: if the critical orbit of `quadMap c` is not
bounded, then it diverges to `cobounded ℂ`. -/
lemma tendsto_cobounded_of_not_isBounded {c : ℂ}
    (hb : ¬ IsBounded (Set.range fun k => (quadMap c)^[k] 0)) :
    Tendsto (fun k => (quadMap c)^[k] 0) atTop (cobounded ℂ) := by
  have hex : ∃ n : ℕ, ‖c‖ + 2 ≤ ‖(quadMap c)^[n] 0‖ := by
    by_contra! hlt
    apply hb
    rw [isBounded_iff_forall_norm_le]
    refine ⟨‖c‖ + 2, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (hlt n).le
  rcases hex with ⟨n, hn⟩
  exact tendsto_cobounded_of_norm_iterate_ge hn

/-- Every parameter outside the Mandelbrot set is hyperbolic (its critical orbit escapes). -/
lemma isHyperbolicParam_of_not_isBounded {c : ℂ}
    (hb : ¬ IsBounded (Set.range fun k => (quadMap c)^[k] 0)) :
    IsHyperbolicParam c :=
  Or.inl (tendsto_cobounded_of_not_isBounded hb)

theorem main : H1 → H2 → type_of% @OMA.S_wp_fatou_conjecture.main := by
  intro h1 h2
  refine ⟨h1, fun c => ?_⟩
  by_cases hc : c ∈ interior {c' : ℂ | IsBounded (Set.range fun k => (quadMap c')^[k] 0)}
  · exact h2 hc
  · have hc' : c ∈ closure {c' : ℂ | IsBounded (Set.range fun k => (quadMap c')^[k] 0)}ᶜ := by
      rwa [closure_compl]
    exact closure_mono (fun c' hc'' => isHyperbolicParam_of_not_isBounded hc'') hc'

end OMA.R_wp_fatou_conjecture_R2
