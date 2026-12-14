import OMAStatements.S_mo_374425

open Finset

namespace MO374425

/-!
## Proof of MathOverflow 374425 (`OMA.S_mo_374425.main`)

We show `∃ c > 0, ∀ k : ℕ, c ^ k ≤ beta k` with `c = 3 / 80`.

Key structural observation:
1. Notice `lapAdj u = -lap u`. Under the unitary diagonal q19
   `q7 y = if Even y then 1 else I`, `lap` conjugates to the purely real operator
   `(q13 v)(x, y) = (v(x+1, y) - v(x-1, y)) + (-1)^(y+1) (v(x, y+1) - v(x, y-1))`,
   whose horizontal and vertical parts satisfy `q11^q15 = -q11`, `q12^q15 = q12`, and `q11 q12 = q12 q11`,
   so `q11 v ⊥ q12 v` and `‖q13 v‖₂ ≤ √8 ‖v‖₂`.
2. Setting `q0 n = √(n.1² + n.2²) + 1`, `q14 v n = v n / √(q0 n)`, `q15 v n = v n / q0 n`,
   and `q17 v = -(q14 ∘ q13 ∘ q15 ∘ q13 ∘ q14) v`, we have `q43^[k] delta0 = q19 (q14 (q17^[k] q20))` and
   `q17² = q14 ∘ q13 ∘ q15 ∘ q13 ∘ q15 ∘ q13 ∘ q15 ∘ q13 ∘ q14` satisfies `q16-symmetry` `⟨u, q17² v⟩ = ⟨q16 q17² q16 u, v⟩`
   where `q16 v (x, y) = (-1)^y v(x, y)`.
3. Every even iterate `v_{2m} = (q17²)^[m] q20` is finitely supported and lies in the signed `D₄`
   symmetry subspace `q106`. We decompose `v = α ŵ + r` (`r ⊥ w`) around the 3-orbit rational
   vector `w = 42 E₀ - 7 E₁ + 3 E₂` (`‖w‖² = 1996`, supported on `y`-even points so `q16 w = w`).
4. Splitting `r = r_core + r_tail` at `x² + y² < 25` (just 6 `D₄` orbits):
   - On `r_tail` (`x² + y² ≥ 25`), five steps of `‖q13‖ ≤ √8` and radial shift `|n ± eᵢ| ≥ |n| - 1`
     give `‖q17² r_tail‖₂ ≤ (31/100) ‖r_tail‖₂`.
   - On `r_core`, approximating `q14` and `q15` on `x² + y² ≤ 68` to accuracy `1/8192` via `D = 4096`
     integer tables gives telescoping error `≤ 160/4096`, and exact integer arithmetic on a `17×17`
     grid certifies `|μ| ≥ 1.71`, `e₁ = e₂ ≤ 0.53`, and `‖P q17² P‖_sym ≤ 0.38`.
5. Thus the cone `‖r‖₂ ≤ 0.55 |α|` is invariant under `q17²` with `|α_{m+1}| ≥ 1.4 |α_m|`, yielding
   `beta (2m) ≥ |v_{2m}(0,0)| ≥ 3/10` and `beta (2m+1) ≥ beta (2m+2) / 8 ≥ 3/80`.
-/

/-! ### 1. Real q19 reduction -/

private noncomputable def q0 (n : ℤ × ℤ) : ℝ :=
  Real.sqrt ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2) + 1

private lemma q1 (n : ℤ × ℤ) : 1 ≤ q0 n := by
  unfold q0
  linarith [Real.sqrt_nonneg ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2)]

private lemma q2 (n : ℤ × ℤ) : 0 < q0 n := by
  linarith [q1 n]

private lemma q3 : q0 (0, 0) = 1 := by
  simp [q0]

private lemma q4 (x y : ℤ) : q0 (-y, x) = q0 (x, y) := by
  unfold q0
  congr 2
  push_cast
  ring

private lemma q5 (x y : ℤ) : q0 (-x, y) = q0 (x, y) := by
  unfold q0
  congr 2
  push_cast
  ring

private lemma q6 (x y : ℤ) : q0 (x, -y) = q0 (x, y) := by
  unfold q0
  congr 2
  push_cast
  ring

private noncomputable def q7 (y : ℤ) : ℂ :=
  if Even y then 1 else Complex.I

private lemma q8 (y : ℤ) : ‖q7 y‖ = 1 := by
  unfold q7
  split_ifs <;> simp

private lemma q9 (y : ℤ) : Even (y + 1) ↔ ¬ Even y := by
  rw [Int.even_add_one]

private lemma q10 (y : ℤ) : Even (y - 1) ↔ ¬ Even y := by
  have h : y - 1 = y + (-1) := sub_eq_add_neg y 1
  rw [h, Int.even_add]
  have h1 : ¬ Even (-1 : ℤ) := by decide
  simp [h1]

private def q11 (v : ℤ × ℤ → ℝ) (n : ℤ × ℤ) : ℝ :=
  v (n.1 + 1, n.2) - v (n.1 - 1, n.2)

private def q12 (v : ℤ × ℤ → ℝ) (n : ℤ × ℤ) : ℝ :=
  (if Even n.2 then (-1 : ℝ) else 1) * (v (n.1, n.2 + 1) - v (n.1, n.2 - 1))

private def q13 (v : ℤ × ℤ → ℝ) (n : ℤ × ℤ) : ℝ :=
  q11 v n + q12 v n

private noncomputable def q14 (v : ℤ × ℤ → ℝ) (n : ℤ × ℤ) : ℝ :=
  v n / Real.sqrt (q0 n)

private noncomputable def q15 (v : ℤ × ℤ → ℝ) (n : ℤ × ℤ) : ℝ :=
  v n / q0 n

private def q16 (v : ℤ × ℤ → ℝ) (n : ℤ × ℤ) : ℝ :=
  (if Even n.2 then (1 : ℝ) else -1) * v n

private noncomputable def q17 (v : ℤ × ℤ → ℝ) (n : ℤ × ℤ) : ℝ :=
  -(q14 (q13 (q15 (q13 (q14 v)))) n)

private noncomputable def q18 (v : ℤ × ℤ → ℝ) : ℤ × ℤ → ℝ :=
  q17 (q17 v)

private noncomputable def q19 (v : ℤ × ℤ → ℝ) (n : ℤ × ℤ) : ℂ :=
  q7 n.2 * (v n : ℂ)

private def q20 (n : ℤ × ℤ) : ℝ :=
  if n = (0, 0) then 1 else 0

private lemma q21 (v : ℤ × ℤ → ℝ) : q14 (q14 v) = q15 v := by
  ext n
  simp only [q14, q15, div_div, Real.mul_self_sqrt (le_of_lt (q2 n))]

private lemma q22 (v : ℤ × ℤ → ℝ) : q13 (fun n => -v n) = fun n => -(q13 v n) := by
  ext n
  simp only [q13, q11, q12]
  ring

private lemma q23 (u v : ℤ × ℤ → ℝ) : q13 (fun n => u n + v n) = fun n => q13 u n + q13 v n := by
  ext n
  simp only [q13, q11, q12]
  ring

private lemma q24 (u v : ℤ × ℤ → ℝ) : q13 (fun n => u n - v n) = fun n => q13 u n - q13 v n := by
  ext n
  simp only [q13, q11, q12]
  ring

private lemma q25 (c : ℝ) (v : ℤ × ℤ → ℝ) : q13 (fun n => c * v n) = fun n => c * q13 v n := by
  ext n
  simp only [q13, q11, q12]
  ring

private lemma q26 (v : ℤ × ℤ → ℝ) : q14 (fun n => -v n) = fun n => -(q14 v n) := by
  ext n; simp [q14, neg_div]

private lemma q27 (u v : ℤ × ℤ → ℝ) : q14 (fun n => u n + v n) = fun n => q14 u n + q14 v n := by
  ext n; simp [q14, add_div]

private lemma q28 (u v : ℤ × ℤ → ℝ) : q14 (fun n => u n - v n) = fun n => q14 u n - q14 v n := by
  ext n; simp [q14, sub_div]

private lemma q29 (c : ℝ) (v : ℤ × ℤ → ℝ) : q14 (fun n => c * v n) = fun n => c * q14 v n := by
  ext n; simp [q14, mul_div_assoc]

private lemma q30 (v : ℤ × ℤ → ℝ) : q15 (fun n => -v n) = fun n => -(q15 v n) := by
  ext n; simp [q15, neg_div]

private lemma q31 (u v : ℤ × ℤ → ℝ) : q15 (fun n => u n + v n) = fun n => q15 u n + q15 v n := by
  ext n; simp [q15, add_div]

private lemma q32 (u v : ℤ × ℤ → ℝ) : q15 (fun n => u n - v n) = fun n => q15 u n - q15 v n := by
  ext n; simp [q15, sub_div]

private lemma q33 (c : ℝ) (v : ℤ × ℤ → ℝ) : q15 (fun n => c * v n) = fun n => c * q15 v n := by
  ext n; simp [q15, mul_div_assoc]

private lemma q34 (v : ℤ × ℤ → ℝ) :
    q18 v = q14 (q13 (q15 (q13 (q15 (q13 (q15 (q13 (q14 v)))))))) := by
  have hB : ∀ w : ℤ × ℤ → ℝ, q17 w = fun n => -(q14 (q13 (q15 (q13 (q14 w)))) n) := fun _ => rfl
  rw [q18, hB (q17 v), hB v, q26, q22, q30, q22, q26, q21]
  ext n; simp only [neg_neg]

private lemma q35 (u v : ℤ × ℤ → ℝ) :
    q18 (fun n => u n + v n) = fun n => q18 u n + q18 v n := by
  rw [q34, q34, q34, q27, q23, q31, q23, q31, q23, q31, q23, q27]

private lemma q36 (u v : ℤ × ℤ → ℝ) :
    q18 (fun n => u n - v n) = fun n => q18 u n - q18 v n := by
  rw [q34, q34, q34, q28, q24, q32, q24, q32, q24, q32, q24, q28]

private lemma q37 (c : ℝ) (v : ℤ × ℤ → ℝ) :
    q18 (fun n => c * v n) = fun n => c * q18 v n := by
  rw [q34, q34, q29, q25, q33, q25, q33, q25, q33, q25, q29]

private lemma q38 (u : ℤ × ℤ → ℂ) (n : ℤ × ℤ) :
    OMA.S_mo_374425.lapAdj u n = -(OMA.S_mo_374425.lap u n) := by
  unfold OMA.S_mo_374425.lapAdj OMA.S_mo_374425.lap
  ring

private lemma q39 (v : ℤ × ℤ → ℝ) :
    OMA.S_mo_374425.lap (q19 v) = q19 (q13 v) := by
  ext ⟨x, y⟩
  simp only [OMA.S_mo_374425.lap, q19, q13, q11, q12, q7]
  by_cases hy : Even y
  · have h1 : ¬ Even (y + 1) := by rwa [q9, not_not]
    have h2 : ¬ Even (y - 1) := by rwa [q10, not_not]
    simp only [hy, h1, h2, ↓reduceIte, one_mul, neg_one_mul]
    push_cast
    calc
      (v (x + 1, y) : ℂ) - v (x - 1, y) +
          Complex.I * (Complex.I * v (x, y + 1) - Complex.I * v (x, y - 1))
          = v (x + 1, y) - v (x - 1, y) + Complex.I ^ 2 * (v (x, y + 1) - v (x, y - 1)) := by ring
      _ = v (x + 1, y) - v (x - 1, y) + (-(v (x, y + 1) - v (x, y - 1))) := by
          rw [Complex.I_sq]; ring
  · have h1 : Even (y + 1) := (q9 y).mpr hy
    have h2 : Even (y - 1) := (q10 y).mpr hy
    simp only [hy, h1, h2, ↓reduceIte, one_mul]
    push_cast
    ring

private lemma q40 (v : ℤ × ℤ → ℝ) :
    OMA.S_mo_374425.reg (q19 v) = q19 (q15 v) := by
  ext n
  simp only [OMA.S_mo_374425.reg, q19, q15, q0]
  push_cast
  ring

private lemma q41 (u : ℤ × ℤ → ℂ) :
    OMA.S_mo_374425.reg (fun n => -u n) = fun n => -(OMA.S_mo_374425.reg u n) := by
  ext n
  simp [OMA.S_mo_374425.reg, neg_div]

private lemma q42 (v : ℤ × ℤ → ℝ) :
    q19 (fun n => -v n) = fun n => -(q19 v n) := by
  ext n
  simp [q19]

private noncomputable def q43 (u : ℤ × ℤ → ℂ) : ℤ × ℤ → ℂ :=
  OMA.S_mo_374425.reg (OMA.S_mo_374425.lapAdj (OMA.S_mo_374425.reg (OMA.S_mo_374425.lap u)))

private lemma q44 (v : ℤ × ℤ → ℝ) :
    q43 (q19 (q14 v)) = q19 (q14 (q17 v)) := by
  unfold q43
  rw [q39, q40]
  have h1 : OMA.S_mo_374425.lapAdj (q19 (q15 (q13 (q14 v)))) =
      fun n => -(q19 (q13 (q15 (q13 (q14 v)))) n) := by
    ext n
    rw [q38, q39]
  rw [h1, q41, q40, ← q42]
  congr 1
  have hB : q17 v = fun n => -(q14 (q13 (q15 (q13 (q14 v)))) n) := rfl
  rw [hB, q26, q21]

private lemma q45 : q19 (q14 q20) = OMA.S_mo_374425.delta0 := by
  ext n
  unfold q19 q14 q20 OMA.S_mo_374425.delta0
  by_cases hn : n = (0, 0)
  · subst hn
    simp [q7, q3]
  · simp [hn]

private lemma q46 (k : ℕ) :
    q43^[k] OMA.S_mo_374425.delta0 = q19 (q14 (q17^[k] q20)) := by
  induction k with
  | zero =>
    simp [q45]
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, q44]

private lemma q47 (m : ℕ) : q17^[2 * m] q20 = q18^[m] q20 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
      Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih]
    rfl

/-! ### 2. Finite support, inner product, `‖q13‖ ≤ √8`, and `q16`-adjointness -/

private noncomputable def q48 (N : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(N : ℤ)) N) ×ˢ (Finset.Icc (-(N : ℤ)) N)

private lemma q49 (N : ℕ) (p : ℤ × ℤ) :
    p ∈ q48 N ↔ (-(N : ℤ) ≤ p.1 ∧ p.1 ≤ N) ∧ (-(N : ℤ) ≤ p.2 ∧ p.2 ≤ N) := by
  simp [q48]

private def q50 (N : ℕ) (v : ℤ × ℤ → ℝ) : Prop :=
  ∀ p : ℤ × ℤ, p ∉ q48 N → v p = 0

private def q51 (v : ℤ × ℤ → ℝ) : Prop :=
  ∃ N : ℕ, q50 N v

private lemma q50.mono {N M : ℕ} (hNM : N ≤ M) {v : ℤ × ℤ → ℝ} (hv : q50 N v) :
    q50 M v := by
  intro p hp
  apply hv p
  intro hpN
  apply hp
  rw [q49] at hpN ⊢
  omega

private lemma q50.q13 {N : ℕ} {v : ℤ × ℤ → ℝ} (hv : q50 N v) :
    q50 (N + 1) (MO374425.q13 v) := by
  intro p hp
  rw [q49] at hp
  have h1 : v (p.1 + 1, p.2) = 0 := hv _ (by rw [q49]; omega)
  have h2 : v (p.1 - 1, p.2) = 0 := hv _ (by rw [q49]; omega)
  have h3 : v (p.1, p.2 + 1) = 0 := hv _ (by rw [q49]; omega)
  have h4 : v (p.1, p.2 - 1) = 0 := hv _ (by rw [q49]; omega)
  simp [MO374425.q13, MO374425.q11, MO374425.q12, h1, h2, h3, h4]

private lemma q50.q11 {N : ℕ} {v : ℤ × ℤ → ℝ} (hv : q50 N v) :
    q50 (N + 1) (MO374425.q11 v) := by
  intro p hp
  rw [q49] at hp
  have h1 : v (p.1 + 1, p.2) = 0 := hv _ (by rw [q49]; omega)
  have h2 : v (p.1 - 1, p.2) = 0 := hv _ (by rw [q49]; omega)
  simp [MO374425.q11, h1, h2]

private lemma q50.q12 {N : ℕ} {v : ℤ × ℤ → ℝ} (hv : q50 N v) :
    q50 (N + 1) (MO374425.q12 v) := by
  intro p hp
  rw [q49] at hp
  have h3 : v (p.1, p.2 + 1) = 0 := hv _ (by rw [q49]; omega)
  have h4 : v (p.1, p.2 - 1) = 0 := hv _ (by rw [q49]; omega)
  simp [MO374425.q12, h3, h4]

private lemma q50.mul_left {N : ℕ} (f : ℤ × ℤ → ℝ) {v : ℤ × ℤ → ℝ} (hv : q50 N v) :
    q50 N (fun p => f p * v p) := by
  intro p hp
  simp [hv p hp]

private lemma q50.q14 {N : ℕ} {v : ℤ × ℤ → ℝ} (hv : q50 N v) : q50 N (MO374425.q14 v) := by
  intro p hp; simp [MO374425.q14, hv p hp]

private lemma q50.q15 {N : ℕ} {v : ℤ × ℤ → ℝ} (hv : q50 N v) : q50 N (MO374425.q15 v) := by
  intro p hp; simp [MO374425.q15, hv p hp]

private lemma q50.q16 {N : ℕ} {v : ℤ × ℤ → ℝ} (hv : q50 N v) : q50 N (MO374425.q16 v) := by
  intro p hp; simp [MO374425.q16, hv p hp]

private lemma q50.neg {N : ℕ} {v : ℤ × ℤ → ℝ} (hv : q50 N v) :
    q50 N (fun p => -v p) := by
  intro p hp; simp [hv p hp]

private lemma q50.smul {N : ℕ} (c : ℝ) {v : ℤ × ℤ → ℝ} (hv : q50 N v) :
    q50 N (fun p => c * v p) :=
  hv.mul_left _

private lemma q50.add {N : ℕ} {u v : ℤ × ℤ → ℝ} (hu : q50 N u) (hv : q50 N v) :
    q50 N (fun p => u p + v p) := by
  intro p hp; simp [hu p hp, hv p hp]

private lemma q50.sub {N : ℕ} {u v : ℤ × ℤ → ℝ} (hu : q50 N u) (hv : q50 N v) :
    q50 N (fun p => u p - v p) := by
  intro p hp; simp [hu p hp, hv p hp]

private lemma q50.q17 {N : ℕ} {v : ℤ × ℤ → ℝ} (hv : q50 N v) :
    q50 (N + 2) (q17 v) :=
  hv.q14.q13.q15.q13.q14.neg

private lemma q50.q18 {N : ℕ} {v : ℤ × ℤ → ℝ} (hv : q50 N v) :
    q50 (N + 4) (q18 v) :=
  hv.q17.q17

private lemma q52 : q50 0 q20 := by
  intro p hp
  rw [q49] at hp
  unfold q20
  rw [if_neg]
  intro heq
  apply hp
  rw [heq]
  omega

private lemma q53 (k : ℕ) : q50 (2 * k) (q17^[k] q20) := by
  induction k with
  | zero => exact q52
  | succ k ih =>
    rw [Function.iterate_succ_apply', show 2 * (k + 1) = 2 * k + 2 by omega]
    exact ih.q17

private lemma q51.q13 {v : ℤ × ℤ → ℝ} (hv : q51 v) : q51 (q13 v) :=
  let ⟨N, hN⟩ := hv; ⟨N + 1, hN.q13⟩

private lemma q51.q11 {v : ℤ × ℤ → ℝ} (hv : q51 v) : q51 (q11 v) :=
  let ⟨N, hN⟩ := hv; ⟨N + 1, hN.q11⟩

private lemma q51.q12 {v : ℤ × ℤ → ℝ} (hv : q51 v) : q51 (q12 v) :=
  let ⟨N, hN⟩ := hv; ⟨N + 1, hN.q12⟩

private lemma q51.q14 {v : ℤ × ℤ → ℝ} (hv : q51 v) : q51 (q14 v) :=
  let ⟨N, hN⟩ := hv; ⟨N, hN.q14⟩

private lemma q51.q15 {v : ℤ × ℤ → ℝ} (hv : q51 v) : q51 (q15 v) :=
  let ⟨N, hN⟩ := hv; ⟨N, hN.q15⟩

private lemma q51.q16 {v : ℤ × ℤ → ℝ} (hv : q51 v) : q51 (q16 v) :=
  let ⟨N, hN⟩ := hv; ⟨N, hN.q16⟩

private lemma q51.q17 {v : ℤ × ℤ → ℝ} (hv : q51 v) : q51 (q17 v) :=
  let ⟨N, hN⟩ := hv; ⟨N + 2, hN.q17⟩

private lemma q51.q18 {v : ℤ × ℤ → ℝ} (hv : q51 v) : q51 (q18 v) :=
  let ⟨N, hN⟩ := hv; ⟨N + 4, hN.q18⟩

private lemma q51.smul (c : ℝ) {v : ℤ × ℤ → ℝ} (hv : q51 v) :
    q51 (fun p => c * v p) :=
  let ⟨N, hN⟩ := hv; ⟨N, hN.smul c⟩

private lemma q51.add {u v : ℤ × ℤ → ℝ} (hu : q51 u) (hv : q51 v) :
    q51 (fun p => u p + v p) := by
  rcases hu with ⟨N, hN⟩
  rcases hv with ⟨M, hM⟩
  exact ⟨max N M, (hN.mono (le_max_left N M)).add (hM.mono (le_max_right N M))⟩

private lemma q51.sub {u v : ℤ × ℤ → ℝ} (hu : q51 u) (hv : q51 v) :
    q51 (fun p => u p - v p) := by
  rcases hu with ⟨N, hN⟩
  rcases hv with ⟨M, hM⟩
  exact ⟨max N M, (hN.mono (le_max_left N M)).sub (hM.mono (le_max_right N M))⟩

private noncomputable def q54 (u v : ℤ × ℤ → ℝ) : ℝ :=
  ∑' p : ℤ × ℤ, u p * v p

private noncomputable def q55 (v : ℤ × ℤ → ℝ) : ℝ :=
  ∑' p : ℤ × ℤ, (v p) ^ 2

private noncomputable def q56 (v : ℤ × ℤ → ℝ) : ℝ :=
  Real.sqrt (q55 v)

private lemma q57 {N : ℕ} {u v : ℤ × ℤ → ℝ} (hu : q50 N u) :
    q54 u v = ∑ p ∈ q48 N, u p * v p :=
  tsum_eq_sum fun p hp => by simp [hu p hp]

private lemma q58 {N : ℕ} {u v : ℤ × ℤ → ℝ} (hv : q50 N v) :
    q54 u v = ∑ p ∈ q48 N, u p * v p :=
  tsum_eq_sum fun p hp => by simp [hv p hp]

private lemma q59 {N : ℕ} {v : ℤ × ℤ → ℝ} (hv : q50 N v) :
    q55 v = ∑ p ∈ q48 N, (v p) ^ 2 :=
  tsum_eq_sum fun p hp => by simp [hv p hp]

private lemma q60 (v : ℤ × ℤ → ℝ) : q54 v v = q55 v := by
  unfold q54 q55
  congr 1; ext p; ring

private lemma q61 (u v : ℤ × ℤ → ℝ) : q54 u v = q54 v u := by
  unfold q54
  congr 1; ext p; ring

private lemma q62 {v : ℤ × ℤ → ℝ} (hv : q51 v) : 0 ≤ q55 v := by
  rcases hv with ⟨N, hN⟩
  rw [q59 hN]
  exact Finset.sum_nonneg fun p _ => sq_nonneg _

private lemma q63 (v : ℤ × ℤ → ℝ) : 0 ≤ q56 v :=
  Real.sqrt_nonneg _

private lemma q64 {v : ℤ × ℤ → ℝ} (hv : q51 v) : (q56 v) ^ 2 = q55 v :=
  Real.sq_sqrt (q62 hv)

private lemma q65 {u₁ u₂ v : ℤ × ℤ → ℝ} (hv : q51 v) :
    q54 (fun p => u₁ p + u₂ p) v = q54 u₁ v + q54 u₂ v := by
  rcases hv with ⟨N, hN⟩
  rw [q58 hN, q58 hN, q58 hN, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => by ring

private lemma q66 {u v₁ v₂ : ℤ × ℤ → ℝ} (hu : q51 u) :
    q54 u (fun p => v₁ p + v₂ p) = q54 u v₁ + q54 u v₂ := by
  rw [q61, q65 hu, q61, q61 v₂ u]

private lemma q67 {u₁ u₂ v : ℤ × ℤ → ℝ} (hv : q51 v) :
    q54 (fun p => u₁ p - u₂ p) v = q54 u₁ v - q54 u₂ v := by
  rcases hv with ⟨N, hN⟩
  rw [q58 hN, q58 hN, q58 hN, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => by ring

private lemma q68 {u v₁ v₂ : ℤ × ℤ → ℝ} (hu : q51 u) :
    q54 u (fun p => v₁ p - v₂ p) = q54 u v₁ - q54 u v₂ := by
  rw [q61, q67 hu, q61, q61 v₂ u]

private lemma q69 (c : ℝ) {u v : ℤ × ℤ → ℝ} (hv : q51 v) :
    q54 (fun p => c * u p) v = c * q54 u v := by
  rcases hv with ⟨N, hN⟩
  rw [q58 hN, q58 hN, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => by ring

private lemma q70 (c : ℝ) {u v : ℤ × ℤ → ℝ} (hu : q51 u) :
    q54 u (fun p => c * v p) = c * q54 u v := by
  rw [q61, q69 c hu, q61]

private lemma q71 {u v : ℤ × ℤ → ℝ} (hu : q51 u) (hv : q51 v) :
    q55 (fun p => u p + v p) = q55 u + 2 * q54 u v + q55 v := by
  rcases hu with ⟨N, hN⟩
  rcases hv with ⟨M, hM⟩
  set K := max N M
  have hNK : q50 K u := hN.mono (le_max_left N M)
  have hMK : q50 K v := hM.mono (le_max_right N M)
  rw [q59 (hNK.add hMK), q59 hNK, q59 hMK, q57 hNK]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => by ring

private lemma q72 {u v : ℤ × ℤ → ℝ} (hu : q51 u) (hv : q51 v) :
    q55 (fun p => u p - v p) = q55 u - 2 * q54 u v + q55 v := by
  rcases hu with ⟨N, hN⟩
  rcases hv with ⟨M, hM⟩
  set K := max N M
  have hNK : q50 K u := hN.mono (le_max_left N M)
  have hMK : q50 K v := hM.mono (le_max_right N M)
  rw [q59 (hNK.sub hMK), q59 hNK, q59 hMK, q57 hNK]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => by ring

private lemma q73 (c : ℝ) {v : ℤ × ℤ → ℝ} (hv : q51 v) :
    q55 (fun p => c * v p) = c ^ 2 * q55 v := by
  rcases hv with ⟨N, hN⟩
  rw [q59 (hN.smul c), q59 hN, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => by ring

private lemma q74 (c : ℝ) {v : ℤ × ℤ → ℝ} (hv : q51 v) :
    q56 (fun p => c * v p) = |c| * q56 v := by
  unfold q56
  rw [q73 c hv, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma q75 {u v : ℤ × ℤ → ℝ} (hu : q51 u) (hv : q51 v) :
    |q54 u v| ≤ q56 u * q56 v := by
  rcases hu with ⟨N, hN⟩
  rcases hv with ⟨M, hM⟩
  set K := max N M
  have hNK : q50 K u := hN.mono (le_max_left N M)
  have hMK : q50 K v := hM.mono (le_max_right N M)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (q48 K) u v
  rw [← q57 hNK, ← q59 hNK, ← q59 hMK] at hcs
  have hsq : |q54 u v| ^ 2 ≤ (q56 u * q56 v) ^ 2 := by
    rw [sq_abs, mul_pow, q64 ⟨N, hN⟩, q64 ⟨M, hM⟩]
    exact hcs
  nlinarith [abs_nonneg (q54 u v), mul_nonneg (q63 u) (q63 v)]

private lemma q76 {u v : ℤ × ℤ → ℝ} (hu : q51 u) (hv : q51 v) :
    q56 (fun p => u p + v p) ≤ q56 u + q56 v := by
  have hsq : (q56 (fun p => u p + v p)) ^ 2 ≤ (q56 u + q56 v) ^ 2 := by
    rw [q64 (hu.add hv), q71 hu hv]
    have hcs := q75 hu hv
    have hle : q54 u v ≤ q56 u * q56 v := le_trans (le_abs_self _) hcs
    have h1 := q64 hu
    have h2 := q64 hv
    nlinarith
  nlinarith [q63 (fun p => u p + v p), q63 u, q63 v]

private lemma q77 {u v : ℤ × ℤ → ℝ} (hu : q51 u) (hv : q51 v) :
    q56 (fun p => u p - v p) ≤ q56 u + q56 v := by
  have hsq : (q56 (fun p => u p - v p)) ^ 2 ≤ (q56 u + q56 v) ^ 2 := by
    rw [q64 (hu.sub hv), q72 hu hv]
    have hcs := q75 hu hv
    have hle : -q54 u v ≤ q56 u * q56 v := le_trans (neg_le_abs _) hcs
    have h1 := q64 hu
    have h2 := q64 hv
    nlinarith
  nlinarith [q63 (fun p => u p - v p), q63 u, q63 v]

private lemma q78 {c : ℝ} (hc : 0 ≤ c) (f : ℤ × ℤ → ℝ) {v : ℤ × ℤ → ℝ}
    (hv : q51 v) (hf : ∀ p, v p ≠ 0 → |f p| ≤ c) :
    q56 (fun p => f p * v p) ≤ c * q56 v := by
  rcases hv with ⟨N, hN⟩
  have hnsq : q55 (fun p => f p * v p) ≤ c ^ 2 * q55 v := by
    rw [q59 (hN.mul_left f), q59 hN, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    by_cases hvp : v p = 0
    · simp [hvp]
    · have hfp : (f p) ^ 2 ≤ c ^ 2 := by
        have h := hf p hvp
        nlinarith [abs_nonneg (f p), sq_abs (f p)]
      calc
        (f p * v p) ^ 2 = (f p) ^ 2 * (v p) ^ 2 := by ring
        _ ≤ c ^ 2 * (v p) ^ 2 := mul_le_mul_of_nonneg_right hfp (sq_nonneg _)
  have hsq : (q56 (fun p => f p * v p)) ^ 2 ≤ (c * q56 v) ^ 2 := by
    rw [q64 ⟨N, hN.mul_left f⟩, mul_pow, q64 ⟨N, hN⟩]
    exact hnsq
  nlinarith [q63 (fun p => f p * v p), mul_nonneg hc (q63 v)]

private lemma q79 {v : ℤ × ℤ → ℝ} (hv : q51 v) (p : ℤ × ℤ) :
    |v p| ≤ q56 v := by
  rcases hv with ⟨N, hN⟩
  by_cases hp : p ∈ q48 N
  · have hle : (v p) ^ 2 ≤ q55 v := by
      rw [q59 hN]
      exact Finset.single_le_sum (f := fun q => (v q) ^ 2) (fun q _ => sq_nonneg _) hp
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hle
  · rw [hN p hp, abs_zero]
    exact q63 v

private lemma q80 (f : ℤ × ℤ → ℝ) (dx : ℤ) :
    (∑' p : ℤ × ℤ, f (p.1 + dx, p.2)) = ∑' p : ℤ × ℤ, f p := by
  exact Equiv.tsum_eq (Equiv.prodCongr (Equiv.addRight dx) (Equiv.refl ℤ)) f

private lemma q81 (f : ℤ × ℤ → ℝ) (dy : ℤ) :
    (∑' p : ℤ × ℤ, f (p.1, p.2 + dy)) = ∑' p : ℤ × ℤ, f p := by
  exact Equiv.tsum_eq (Equiv.prodCongr (Equiv.refl ℤ) (Equiv.addRight dy)) f

private lemma q82 {N : ℕ} {f : ℤ × ℤ → ℝ} (hf : q50 N f) :
    Summable f := by
  apply summable_of_ne_finset_zero (s := q48 N)
  intro p hp
  exact hf p hp

private lemma q83 {u v : ℤ × ℤ → ℝ} (hu : q51 u) (hv : q51 v) :
    q54 (q11 u) v = -q54 u (q11 v) := by
  rcases hu with ⟨N, hN⟩
  rcases hv with ⟨M, hM⟩
  have h1 : Summable (fun p : ℤ × ℤ => u (p.1 + 1, p.2) * v p) :=
    q82 (hM.mul_left _)
  have h2 : Summable (fun p : ℤ × ℤ => u (p.1 - 1, p.2) * v p) :=
    q82 (hM.mul_left _)
  have h3 : Summable (fun p : ℤ × ℤ => u p * v (p.1 + 1, p.2)) :=
    q82 (N := N) (fun p hp => by simp [hN p hp])
  have h4 : Summable (fun p : ℤ × ℤ => u p * v (p.1 - 1, p.2)) :=
    q82 (N := N) (fun p hp => by simp [hN p hp])
  have hs1 : (∑' p : ℤ × ℤ, u (p.1 + 1, p.2) * v p) = ∑' p : ℤ × ℤ, u p * v (p.1 - 1, p.2) := by
    have h := q80 (fun p => u p * v (p.1 - 1, p.2)) 1
    simpa [add_sub_cancel_right] using h
  have hs2 : (∑' p : ℤ × ℤ, u (p.1 - 1, p.2) * v p) = ∑' p : ℤ × ℤ, u p * v (p.1 + 1, p.2) := by
    have h := q80 (fun p => u p * v (p.1 + 1, p.2)) (-1)
    simpa [sub_eq_add_neg] using h
  unfold q54 q11
  have hlhs : (∑' p, (u (p.1 + 1, p.2) - u (p.1 - 1, p.2)) * v p) =
      (∑' p, u (p.1 + 1, p.2) * v p) - ∑' p, u (p.1 - 1, p.2) * v p := by
    rw [← h1.tsum_sub h2]
    congr 1; ext p; ring
  have hrhs : (∑' p, u p * (v (p.1 + 1, p.2) - v (p.1 - 1, p.2))) =
      (∑' p, u p * v (p.1 + 1, p.2)) - ∑' p, u p * v (p.1 - 1, p.2) := by
    rw [← h3.tsum_sub h4]
    congr 1; ext p; ring
  rw [hlhs, hrhs, hs1, hs2]
  ring

private lemma q84 {u v : ℤ × ℤ → ℝ} (hu : q51 u) (hv : q51 v) :
    q54 (q12 u) v = q54 u (q12 v) := by
  rcases hu with ⟨N, hN⟩
  rcases hv with ⟨M, hM⟩
  let sg : ℤ → ℝ := fun y => if Even y then -1 else 1
  have hsg_add : ∀ y : ℤ, sg (y + 1) = -sg y := by
    intro y
    simp only [sg, q9]
    split_ifs <;> norm_num
  have hsg_sub : ∀ y : ℤ, sg (y - 1) = -sg y := by
    intro y
    simp only [sg, q10]
    split_ifs <;> norm_num
  have h1 : Summable (fun p : ℤ × ℤ => sg p.2 * u (p.1, p.2 + 1) * v p) :=
    q82 (hM.mul_left _)
  have h2 : Summable (fun p : ℤ × ℤ => sg p.2 * u (p.1, p.2 - 1) * v p) :=
    q82 (hM.mul_left _)
  have h3 : Summable (fun p : ℤ × ℤ => u p * (sg p.2 * v (p.1, p.2 + 1))) :=
    q82 (N := N) (fun p hp => by simp [hN p hp])
  have h4 : Summable (fun p : ℤ × ℤ => u p * (sg p.2 * v (p.1, p.2 - 1))) :=
    q82 (N := N) (fun p hp => by simp [hN p hp])
  have hs1 : (∑' p : ℤ × ℤ, sg p.2 * u (p.1, p.2 + 1) * v p) =
      -(∑' p : ℤ × ℤ, u p * (sg p.2 * v (p.1, p.2 - 1))) := by
    rw [← tsum_neg, ← q81 (fun p => -(u p * (sg p.2 * v (p.1, p.2 - 1)))) 1]
    refine tsum_congr fun ⟨x, y⟩ => ?_
    dsimp only
    simp only [add_sub_cancel_right, hsg_add]
    ring
  have hs2 : (∑' p : ℤ × ℤ, sg p.2 * u (p.1, p.2 - 1) * v p) =
      -(∑' p : ℤ × ℤ, u p * (sg p.2 * v (p.1, p.2 + 1))) := by
    rw [← tsum_neg, ← q81 (fun p => -(u p * (sg p.2 * v (p.1, p.2 + 1)))) (-1)]
    refine tsum_congr fun ⟨x, y⟩ => ?_
    dsimp only
    have hsub : y + (-1) = y - 1 := (sub_eq_add_neg y 1).symm
    have hback : y + (-1) + 1 = y := by ring
    rw [hback, hsub, hsg_sub]
    ring
  unfold q54 q12
  have hlhs : (∑' p : ℤ × ℤ, sg p.2 * (u (p.1, p.2 + 1) - u (p.1, p.2 - 1)) * v p) =
      (∑' p, sg p.2 * u (p.1, p.2 + 1) * v p) - ∑' p, sg p.2 * u (p.1, p.2 - 1) * v p := by
    rw [← h1.tsum_sub h2]
    congr 1; ext p; ring
  have hrhs : (∑' p : ℤ × ℤ, u p * (sg p.2 * (v (p.1, p.2 + 1) - v (p.1, p.2 - 1)))) =
      (∑' p, u p * (sg p.2 * v (p.1, p.2 + 1))) - ∑' p, u p * (sg p.2 * v (p.1, p.2 - 1)) := by
    rw [← h3.tsum_sub h4]
    congr 1; ext p; ring
  change (∑' p : ℤ × ℤ, sg p.2 * (u (p.1, p.2 + 1) - u (p.1, p.2 - 1)) * v p) =
      ∑' p : ℤ × ℤ, u p * (sg p.2 * (v (p.1, p.2 + 1) - v (p.1, p.2 - 1)))
  rw [hlhs, hrhs, hs1, hs2]
  ring

private lemma q85 (v : ℤ × ℤ → ℝ) : q11 (q12 v) = q12 (q11 v) := by
  ext ⟨x, y⟩
  simp only [q11, q12]
  ring

private lemma q86 {v : ℤ × ℤ → ℝ} (hv : q51 v) :
    q54 (q11 v) (q12 v) = 0 := by
  have h1 : q54 (q11 v) (q12 v) = -q54 v (q11 (q12 v)) := q83 hv hv.q12
  have h2 : q54 v (q12 (q11 v)) = q54 (q12 v) (q11 v) := (q84 hv hv.q11).symm
  rw [q85, h2, q61 (q12 v) (q11 v)] at h1
  linarith

private lemma q87 {v : ℤ × ℤ → ℝ} (hv : q51 v) :
    q55 (q11 v) ≤ 4 * q55 v := by
  rcases hv with ⟨N, hN⟩
  have h1 : Summable (fun p : ℤ × ℤ => (v (p.1 + 1, p.2)) ^ 2) :=
    q82 (N := N + 1) fun p hp => by
      rw [q49] at hp
      have := hN (p.1 + 1, p.2) (by rw [q49]; omega)
      simp [this]
  have h2 : Summable (fun p : ℤ × ℤ => (v (p.1 - 1, p.2)) ^ 2) :=
    q82 (N := N + 1) fun p hp => by
      rw [q49] at hp
      have := hN (p.1 - 1, p.2) (by rw [q49]; omega)
      simp [this]
  have hle : q55 (q11 v) ≤ ∑' p : ℤ × ℤ, (2 * (v (p.1 + 1, p.2)) ^ 2 + 2 * (v (p.1 - 1, p.2)) ^ 2) := by
    apply Summable.tsum_le_tsum _ (q82 (N := N + 1) fun p hp => by simp [hN.q11 p hp])
      ((h1.mul_left 2).add (h2.mul_left 2))
    intro p
    unfold q11
    nlinarith [sq_nonneg (v (p.1 + 1, p.2) + v (p.1 - 1, p.2))]
  rw [(h1.mul_left 2).tsum_add (h2.mul_left 2), tsum_mul_left, tsum_mul_left,
    q80 (fun p => (v p) ^ 2) 1,
    show (∑' p : ℤ × ℤ, (v (p.1 - 1, p.2)) ^ 2) = ∑' p : ℤ × ℤ, (v (p.1 + (-1), p.2)) ^ 2 by
      exact tsum_congr fun p => by rw [sub_eq_add_neg],
    q80 (fun p => (v p) ^ 2) (-1)] at hle
  unfold q55 at hle ⊢
  linarith

private lemma q88 {v : ℤ × ℤ → ℝ} (hv : q51 v) :
    q55 (q12 v) ≤ 4 * q55 v := by
  rcases hv with ⟨N, hN⟩
  have h1 : Summable (fun p : ℤ × ℤ => (v (p.1, p.2 + 1)) ^ 2) :=
    q82 (N := N + 1) fun p hp => by
      rw [q49] at hp
      have := hN (p.1, p.2 + 1) (by rw [q49]; omega)
      simp [this]
  have h2 : Summable (fun p : ℤ × ℤ => (v (p.1, p.2 - 1)) ^ 2) :=
    q82 (N := N + 1) fun p hp => by
      rw [q49] at hp
      have := hN (p.1, p.2 - 1) (by rw [q49]; omega)
      simp [this]
  have hle : q55 (q12 v) ≤ ∑' p : ℤ × ℤ, (2 * (v (p.1, p.2 + 1)) ^ 2 + 2 * (v (p.1, p.2 - 1)) ^ 2) := by
    apply Summable.tsum_le_tsum _ (q82 (N := N + 1) fun p hp => by simp [hN.q12 p hp])
      ((h1.mul_left 2).add (h2.mul_left 2))
    intro p
    unfold q12
    have hsg : (if Even p.2 then (-1 : ℝ) else 1) ^ 2 = 1 := by split_ifs <;> norm_num
    nlinarith [sq_nonneg (v (p.1, p.2 + 1) + v (p.1, p.2 - 1)), hsg]
  rw [(h1.mul_left 2).tsum_add (h2.mul_left 2), tsum_mul_left, tsum_mul_left,
    q81 (fun p => (v p) ^ 2) 1,
    show (∑' p : ℤ × ℤ, (v (p.1, p.2 - 1)) ^ 2) = ∑' p : ℤ × ℤ, (v (p.1, p.2 + (-1))) ^ 2 by
      exact tsum_congr fun p => by rw [sub_eq_add_neg],
    q81 (fun p => (v p) ^ 2) (-1)] at hle
  unfold q55 at hle ⊢
  linarith

private lemma q89 {v : ℤ × ℤ → ℝ} (hv : q51 v) :
    q56 (q13 v) ≤ Real.sqrt 8 * q56 v := by
  have hnsq : q55 (q13 v) ≤ 8 * q55 v := by
    change q55 (fun p => q11 v p + q12 v p) ≤ 8 * q55 v
    rw [q71 hv.q11 hv.q12, q86 hv]
    linarith [q87 hv, q88 hv]
  have hsq : (q56 (q13 v)) ^ 2 ≤ (Real.sqrt 8 * q56 v) ^ 2 := by
    rw [q64 hv.q13, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8), q64 hv]
    exact hnsq
  nlinarith [q63 (q13 v), mul_nonneg (Real.sqrt_nonneg 8) (q63 v)]

private lemma q90 (v : ℤ × ℤ → ℝ) : q16 (q16 v) = v := by
  ext n; unfold q16; split_ifs <;> ring

private lemma q91 (v : ℤ × ℤ → ℝ) : q16 (q14 v) = q14 (q16 v) := by
  ext n; unfold q16 q14; ring

private lemma q92 (v : ℤ × ℤ → ℝ) : q16 (q15 v) = q15 (q16 v) := by
  ext n; unfold q16 q15; ring

private lemma q93 (v : ℤ × ℤ → ℝ) : q16 (q13 (q16 v)) = fun n => q11 v n - q12 v n := by
  ext ⟨x, y⟩
  unfold q16 q13 q11 q12
  by_cases hy : Even y
  · have h1 : ¬ Even (y + 1) := by rwa [q9, not_not]
    have h2 : ¬ Even (y - 1) := by rwa [q10, not_not]
    simp only [hy, h1, h2, ↓reduceIte]
    ring
  · have h1 : Even (y + 1) := (q9 y).mpr hy
    have h2 : Even (y - 1) := (q10 y).mpr hy
    simp only [hy, h1, h2, ↓reduceIte]
    ring

private lemma q94 (u v : ℤ × ℤ → ℝ) : q54 u (q14 v) = q54 (q14 u) v := by
  unfold q54 q14; congr 1; ext p; ring

private lemma q95 (u v : ℤ × ℤ → ℝ) : q54 u (q15 v) = q54 (q15 u) v := by
  unfold q54 q15; congr 1; ext p; ring

private lemma q96 (u v : ℤ × ℤ → ℝ) : q54 u (q16 v) = q54 (q16 u) v := by
  unfold q54 q16; congr 1; ext p; ring

private lemma q97 {u v : ℤ × ℤ → ℝ} (hu : q51 u) (hv : q51 v) :
    q54 u (q13 v) = -q54 (q16 (q13 (q16 u))) v := by
  change q54 u (fun p => q11 v p + q12 v p) = -q54 (q16 (q13 (q16 u))) v
  rw [q66 hu, q93, q67 hv]
  have hx := q83 hu hv
  have hy := q84 hu hv
  linarith

private lemma q98 {u v : ℤ × ℤ → ℝ} (hu : q51 u) (hv : q51 v) :
    q54 u (q18 v) = q54 (q16 (q18 (q16 u))) v := by
  rw [q34, q34]
  rw [q94, q97 hu.q14 hv.q14.q13.q15.q13.q15.q13.q15]
  rw [q95, q97 hu.q14.q16.q13.q16.q15 hv.q14.q13.q15.q13.q15]
  rw [q95, q97 hu.q14.q16.q13.q16.q15.q16.q13.q16.q15 hv.q14.q13.q15]
  rw [q95, q97 hu.q14.q16.q13.q16.q15.q16.q13.q16.q15.q16.q13.q16.q15 hv.q14]
  rw [q94]
  simp only [neg_neg, q92, q91, q90]

private lemma q99 (v : ℤ × ℤ → ℝ) : q55 (q16 v) = q55 v := by
  unfold q55 q16
  congr 1; ext p
  split_ifs <;> ring

private lemma q100 (v : ℤ × ℤ → ℝ) : q56 (q16 v) = q56 v := by
  unfold q56; rw [q99]

private lemma q101 {v : ℤ × ℤ → ℝ} (hv : q51 v) : q56 (q15 v) ≤ q56 v := by
  have h : q15 v = fun p => (1 / q0 p) * v p := by ext p; simp [q15, div_eq_mul_inv, mul_comm]
  rw [h]
  simpa using q78 zero_le_one (fun p => 1 / q0 p) hv fun p _ => by
    rw [abs_of_pos (div_pos one_pos (q2 p))]
    exact (div_le_one (q2 p)).mpr (q1 p)

private lemma q102 {v : ℤ × ℤ → ℝ} (hv : q51 v) : q56 (q14 v) ≤ q56 v := by
  have h : q14 v = fun p => (1 / Real.sqrt (q0 p)) * v p := by
    ext p; simp [q14, div_eq_mul_inv, mul_comm]
  rw [h]
  simpa using q78 zero_le_one (fun p => 1 / Real.sqrt (q0 p)) hv fun p _ => by
    have hs : 1 ≤ Real.sqrt (q0 p) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (q1 p)
    have hsp : 0 < Real.sqrt (q0 p) := by linarith
    rw [abs_of_pos (div_pos one_pos hsp)]
    exact (div_le_one hsp).mpr hs

private lemma q103 (k : ℕ) :
    OMA.S_mo_374425.beta k = q56 (q14 (q17^[k] q20)) := by
  unfold OMA.S_mo_374425.beta OMA.S_mo_374425.l2norm q56 q55
  rw [show (fun u => OMA.S_mo_374425.reg (OMA.S_mo_374425.lapAdj (OMA.S_mo_374425.reg
    (OMA.S_mo_374425.lap u)))) = q43 from rfl]
  rw [q46]
  congr 1; congr 1; ext n
  simp only [q19, norm_mul, q8, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private lemma q104 (k : ℕ) :
    OMA.S_mo_374425.beta (k + 1) ≤ 8 * OMA.S_mo_374425.beta k := by
  rw [q103, q103, Function.iterate_succ_apply']
  set v := q17^[k] q20
  have hv : q51 v := ⟨2 * k, q53 k⟩
  have hSB : q14 (q17 v) = fun n => -(q15 (q13 (q15 (q13 (q14 v)))) n) := by
    have hB : q17 v = fun n => -(q14 (q13 (q15 (q13 (q14 v)))) n) := rfl
    rw [hB, q26, q21]
  rw [hSB]
  have hneg : q56 (fun n => -(q15 (q13 (q15 (q13 (q14 v)))) n)) = q56 (q15 (q13 (q15 (q13 (q14 v))))) := by
    unfold q56 q55; congr 1; congr 1; ext p; ring
  rw [hneg]
  calc
    q56 (q15 (q13 (q15 (q13 (q14 v))))) ≤ q56 (q13 (q15 (q13 (q14 v)))) := q101 hv.q14.q13.q15.q13
    _ ≤ Real.sqrt 8 * q56 (q15 (q13 (q14 v))) := q89 hv.q14.q13.q15
    _ ≤ Real.sqrt 8 * q56 (q13 (q14 v)) :=
        mul_le_mul_of_nonneg_left (q101 hv.q14.q13) (Real.sqrt_nonneg 8)
    _ ≤ Real.sqrt 8 * (Real.sqrt 8 * q56 (q14 v)) :=
        mul_le_mul_of_nonneg_left (q89 hv.q14) (Real.sqrt_nonneg 8)
    _ = 8 * q56 (q14 v) := by
        rw [← mul_assoc, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 8)]

private lemma q105 (k : ℕ) :
    |(q17^[k] q20) (0, 0)| ≤ OMA.S_mo_374425.beta k := by
  rw [q103]
  have hv : q51 (q14 (q17^[k] q20)) := ⟨2 * k, (q53 k).q14⟩
  have h := q79 hv (0, 0)
  simpa [q14, q3] using h

/-! ### 3. `D₄` symmetry invariance and tail bound (`x² + y² ≥ 25`) -/

private def q106 (v : ℤ × ℤ → ℝ) : Prop :=
  (∀ x y, ¬ Even (x + y) → v (x, y) = 0) ∧
  (∀ x y, v (-y, x) = v (x, y)) ∧
  (∀ x y, v (-x, y) = (if Even y then 1 else -1) * v (x, y)) ∧
  (∀ x y, v (x, -y) = (if Even y then 1 else -1) * v (x, y))

private def q107 (v : ℤ × ℤ → ℝ) : Prop :=
  (∀ x y, ¬ Even (x + y) → v (x, y) = 0) ∧
  (∀ x y, v (-y, x) = -v (x, y)) ∧
  (∀ x y, v (-x, y) = (if Even y then 1 else -1) * v (x, y)) ∧
  (∀ x y, v (x, -y) = (if Even y then 1 else -1) * v (x, y))

private lemma q108 : q106 q20 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y hodd
    unfold q20
    rw [if_neg]
    intro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact hodd (by decide)
  · intro x y; unfold q20
    by_cases h : (x, y) = (0, 0)
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp
    · have h' : (-y, x) ≠ (0, 0) := fun h1 => h (by rcases Prod.mk.inj h1 with ⟨h1a, h1b⟩; ext <;> omega)
      simp [h, h']
  · intro x y; unfold q20
    by_cases h : (x, y) = (0, 0)
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp
    · have h' : (-x, y) ≠ (0, 0) := fun h1 => h (by rcases Prod.mk.inj h1 with ⟨h1a, h1b⟩; ext <;> omega)
      simp [h, h']
  · intro x y; unfold q20
    by_cases h : (x, y) = (0, 0)
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp
    · have h' : (x, -y) ≠ (0, 0) := fun h1 => h (by rcases Prod.mk.inj h1 with ⟨h1a, h1b⟩; ext <;> omega)
      simp [h, h']

private lemma q109 {v : ℤ × ℤ → ℝ} (hv : ∀ x y, ¬ Even (x + y) → v (x, y) = 0) :
    ∀ x y, Even (x + y) → q13 v (x, y) = 0 := by
  intro x y hev
  have h1 : ¬ Even (x + 1 + y) := by
    rw [show x + 1 + y = (x + y) + 1 by ring, q9]; exact not_not.mpr hev
  have h2 : ¬ Even (x - 1 + y) := by
    rw [show x - 1 + y = (x + y) - 1 by ring, q10]; exact not_not.mpr hev
  have h3 : ¬ Even (x + (y + 1)) := by
    rw [show x + (y + 1) = (x + y) + 1 by ring, q9]; exact not_not.mpr hev
  have h4 : ¬ Even (x + (y - 1)) := by
    rw [show x + (y - 1) = (x + y) - 1 by ring, q10]; exact not_not.mpr hev
  simp [q13, q11, q12, hv _ _ h1, hv _ _ h2, hv _ _ h3, hv _ _ h4]

private lemma q110 {v : ℤ × ℤ → ℝ} (hv : ∀ x y, Even (x + y) → v (x, y) = 0) :
    ∀ x y, ¬ Even (x + y) → q13 v (x, y) = 0 := by
  intro x y hodd
  have h1 : Even (x + 1 + y) := by
    rw [show x + 1 + y = (x + y) + 1 by ring, q9]; exact hodd
  have h2 : Even (x - 1 + y) := by
    rw [show x - 1 + y = (x + y) - 1 by ring, q10]; exact hodd
  have h3 : Even (x + (y + 1)) := by
    rw [show x + (y + 1) = (x + y) + 1 by ring, q9]; exact hodd
  have h4 : Even (x + (y - 1)) := by
    rw [show x + (y - 1) = (x + y) - 1 by ring, q10]; exact hodd
  simp [q13, q11, q12, hv _ _ h1, hv _ _ h2, hv _ _ h3, hv _ _ h4]

private lemma q111 {v : ℤ × ℤ → ℝ} {c : ℝ}
    (hv : ∀ x y, v (-x, y) = c * (if Even y then 1 else -1) * v (x, y)) :
    ∀ x y, q13 v (-x, y) = (-c) * (if Even y then 1 else -1) * q13 v (x, y) := by
  intro x y
  unfold q13 q11 q12
  have h1 : v (-x + 1, y) = c * (if Even y then 1 else -1) * v (x - 1, y) := by
    have := hv (x - 1) y; rwa [show -(x - 1) = -x + 1 by ring] at this
  have h2 : v (-x - 1, y) = c * (if Even y then 1 else -1) * v (x + 1, y) := by
    have := hv (x + 1) y; rwa [show -(x + 1) = -x - 1 by ring] at this
  have h3 := hv x (y + 1)
  have h4 := hv x (y - 1)
  rw [h1, h2, h3, h4]
  simp only [q9, q10]
  split_ifs <;> ring

private lemma q112 {v : ℤ × ℤ → ℝ} {c : ℝ}
    (hv : ∀ x y, v (x, -y) = c * (if Even y then 1 else -1) * v (x, y)) :
    ∀ x y, q13 v (x, -y) = c * (if Even y then 1 else -1) * q13 v (x, y) := by
  intro x y
  unfold q13 q11 q12
  have h1 := hv (x + 1) y
  have h2 := hv (x - 1) y
  have h3 : v (x, -y + 1) = c * (if Even (y - 1) then 1 else -1) * v (x, y - 1) := by
    have := hv x (y - 1); rwa [show -(y - 1) = -y + 1 by ring] at this
  have h4 : v (x, -y - 1) = c * (if Even (y + 1) then 1 else -1) * v (x, y + 1) := by
    have := hv x (y + 1); rwa [show -(y + 1) = -y - 1 by ring] at this
  rw [h1, h2, h3, h4]
  simp only [even_neg, q9, q10]
  split_ifs <;> ring

private lemma q113 {v : ℤ × ℤ → ℝ} {c : ℝ}
    (hpar : ∀ x y, ¬ Even (x + y) → v (x, y) = 0)
    (hrot : ∀ x y, v (-y, x) = c * v (x, y)) :
    ∀ x y, q13 v (-y, x) = c * (if Even x then -1 else 1) * q13 v (x, y) := by
  intro x y
  by_cases hev : Even (x + y)
  · have h0 := q109 hpar x y hev
    have h0' := q109 hpar (-y) x (by
      rw [Int.even_add] at hev ⊢; rw [even_neg]; tauto)
    rw [h0, h0', mul_zero]
  · have hxy : Even x ↔ ¬ Even y := by
      rw [Int.even_add] at hev
      tauto
    unfold q13 q11 q12
    have h1 : v (-y + 1, x) = c * v (x, y - 1) := by
      have := hrot x (y - 1); rwa [show -(y - 1) = -y + 1 by ring] at this
    have h2 : v (-y - 1, x) = c * v (x, y + 1) := by
      have := hrot x (y + 1); rwa [show -(y + 1) = -y - 1 by ring] at this
    have h3 : v (-y, x + 1) = c * v (x + 1, y) := hrot (x + 1) y
    have h4 : v (-y, x - 1) = c * v (x - 1, y) := hrot (x - 1) y
    rw [h1, h2, h3, h4]
    by_cases hx : Even x
    · have hy : ¬ Even y := hxy.mp hx
      simp only [hx, hy, ↓reduceIte]; ring
    · have hy : Even y := not_not.mp (mt hxy.mpr hx)
      simp only [hx, hy, ↓reduceIte]; ring

private lemma q114 {v : ℤ × ℤ → ℝ} {c : ℝ}
    (hpar : ∀ x y, Even (x + y) → v (x, y) = 0)
    (hrot : ∀ x y, v (-y, x) = c * (if Even x then -1 else 1) * v (x, y)) :
    ∀ x y, q13 v (-y, x) = (-c) * q13 v (x, y) := by
  intro x y
  by_cases hodd : ¬ Even (x + y)
  · have h0 := q110 hpar x y hodd
    have h0' := q110 hpar (-y) x (by
      rw [Int.even_add] at hodd ⊢; rw [even_neg]; tauto)
    rw [h0, h0', mul_zero]
  · have hev : Even (x + y) := not_not.mp hodd
    have hxy : Even x ↔ Even y := by
      rw [Int.even_add] at hev; exact hev
    unfold q13 q11 q12
    have h1 : v (-y + 1, x) = c * (if Even x then -1 else 1) * v (x, y - 1) := by
      have := hrot x (y - 1); rwa [show -(y - 1) = -y + 1 by ring] at this
    have h2 : v (-y - 1, x) = c * (if Even x then -1 else 1) * v (x, y + 1) := by
      have := hrot x (y + 1); rwa [show -(y + 1) = -y - 1 by ring] at this
    have h3 : v (-y, x + 1) = c * (if Even (x + 1) then -1 else 1) * v (x + 1, y) :=
      hrot (x + 1) y
    have h4 : v (-y, x - 1) = c * (if Even (x - 1) then -1 else 1) * v (x - 1, y) :=
      hrot (x - 1) y
    rw [h1, h2, h3, h4]
    simp only [q9, q10]
    by_cases hx : Even x
    · have hy : Even y := hxy.mp hx
      simp only [hx, hy, not_true_eq_false, ↓reduceIte]; ring
    · have hy : ¬ Even y := mt hxy.mpr hx
      simp only [hx, hy, not_false_eq_true, ↓reduceIte]; ring

private lemma q115 {v : ℤ × ℤ → ℝ} {c : ℝ}
    (hpar : ∀ x y, ¬ Even (x + y) → v (x, y) = 0)
    (hrot : ∀ x y, v (-y, x) = c * v (x, y))
    (hK : ∀ x y, v (-x, y) = (if Even y then 1 else -1) * v (x, y))
    (hJ : ∀ x y, v (x, -y) = (if Even y then 1 else -1) * v (x, y)) :
    (∀ x y, ¬ Even (x + y) → q17 v (x, y) = 0) ∧
    (∀ x y, q17 v (-y, x) = (-c) * q17 v (x, y)) ∧
    (∀ x y, q17 v (-x, y) = (if Even y then 1 else -1) * q17 v (x, y)) ∧
    (∀ x y, q17 v (x, -y) = (if Even y then 1 else -1) * q17 v (x, y)) := by
  have hSv_par : ∀ x y, ¬ Even (x + y) → q14 v (x, y) = 0 := fun x y h => by simp [q14, hpar x y h]
  have hSv_rot : ∀ x y, q14 v (-y, x) = c * q14 v (x, y) := fun x y => by
    simp only [q14, q4, hrot x y, mul_div_assoc]
  have hSv_K : ∀ x y, q14 v (-x, y) = 1 * (if Even y then 1 else -1) * q14 v (x, y) := fun x y => by
    simp only [q14, q5, hK x y, one_mul, mul_div_assoc]
  have hSv_J : ∀ x y, q14 v (x, -y) = 1 * (if Even y then 1 else -1) * q14 v (x, y) := fun x y => by
    simp only [q14, q6, hJ x y, one_mul, mul_div_assoc]
  have h1_par := q109 hSv_par
  have h1_rot := q113 hSv_par hSv_rot
  have h1_K := q111 hSv_K
  have h1_J := q112 hSv_J
  have hT_par : ∀ x y, Even (x + y) → q15 (q13 (q14 v)) (x, y) = 0 := fun x y h => by
    simp [q15, h1_par x y h]
  have hT_rot : ∀ x y, q15 (q13 (q14 v)) (-y, x) = c * (if Even x then -1 else 1) * q15 (q13 (q14 v)) (x, y) :=
    fun x y => by simp only [q15, q4, h1_rot x y, mul_div_assoc]
  have hT_K : ∀ x y, q15 (q13 (q14 v)) (-x, y) = (-1) * (if Even y then 1 else -1) * q15 (q13 (q14 v)) (x, y) :=
    fun x y => by simp only [q15, q5, h1_K x y, mul_div_assoc]
  have hT_J : ∀ x y, q15 (q13 (q14 v)) (x, -y) = 1 * (if Even y then 1 else -1) * q15 (q13 (q14 v)) (x, y) :=
    fun x y => by simp only [q15, q6, h1_J x y, mul_div_assoc]
  have h2_par := q110 hT_par
  have h2_rot := q114 hT_par hT_rot
  have h2_K := q111 hT_K
  have h2_J := q112 hT_J
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y h; simp [q17, q14, h2_par x y h]
  · intro x y; simp only [q17, q14, q4, h2_rot x y]; ring
  · intro x y; simp only [q17, q14, q5, h2_K x y]; ring
  · intro x y; simp only [q17, q14, q6, h2_J x y]; ring

private lemma q106.q17 {v : ℤ × ℤ → ℝ} (hv : q106 v) : q107 (MO374425.q17 v) := by
  have h := q115 (c := 1) hv.1 (fun x y => by rw [one_mul]; exact hv.2.1 x y) hv.2.2.1 hv.2.2.2
  exact ⟨h.1, fun x y => by simpa using h.2.1 x y, h.2.2.1, h.2.2.2⟩

private lemma q107.q17 {v : ℤ × ℤ → ℝ} (hv : q107 v) : q106 (MO374425.q17 v) := by
  have h := q115 (c := -1) hv.1 (fun x y => by rw [neg_one_mul]; exact hv.2.1 x y) hv.2.2.1 hv.2.2.2
  exact ⟨h.1, fun x y => by simpa using h.2.1 x y, h.2.2.1, h.2.2.2⟩

private lemma q106.q18 {v : ℤ × ℤ → ℝ} (hv : q106 v) : q106 (q18 v) :=
  hv.q17.q17

private lemma q116 (m : ℕ) : q106 (q18^[m] q20) := by
  induction m with
  | zero => exact q108
  | succ m ih => rw [Function.iterate_succ_apply']; exact ih.q18

private lemma q117 (x y dx : ℤ) (hdx : dx = 1 ∨ dx = -1) :
    Real.sqrt ((x : ℝ) ^ 2 + (y : ℝ) ^ 2) ≤
      Real.sqrt (((x + dx : ℤ) : ℝ) ^ 2 + (y : ℝ) ^ 2) + 1 := by
  have h0 : 0 ≤ (x : ℝ) ^ 2 + (y : ℝ) ^ 2 := by positivity
  have h1 : 0 ≤ ((x + dx : ℤ) : ℝ) ^ 2 + (y : ℝ) ^ 2 := by positivity
  have hdx2 : (dx : ℝ) ^ 2 = 1 := by rcases hdx with rfl | rfl <;> norm_num
  have habs : -((x + dx : ℤ) : ℝ) * (dx : ℝ) ≤ Real.sqrt (((x + dx : ℤ) : ℝ) ^ 2 + (y : ℝ) ^ 2) := by
    have hsq : (-((x + dx : ℤ) : ℝ) * (dx : ℝ)) ^ 2 ≤ ((x + dx : ℤ) : ℝ) ^ 2 + (y : ℝ) ^ 2 := by
      rw [mul_pow, neg_sq, hdx2, mul_one]; nlinarith [sq_nonneg (y : ℝ)]
    nlinarith [Real.sq_sqrt h1, Real.sqrt_nonneg (((x + dx : ℤ) : ℝ) ^ 2 + (y : ℝ) ^ 2)]
  have hsq : (x : ℝ) ^ 2 + (y : ℝ) ^ 2 ≤
      (Real.sqrt (((x + dx : ℤ) : ℝ) ^ 2 + (y : ℝ) ^ 2) + 1) ^ 2 := by
    have hx : (x : ℝ) = ((x + dx : ℤ) : ℝ) - (dx : ℝ) := by push_cast; ring
    rw [hx]
    nlinarith [Real.sq_sqrt h1, hdx2, habs]
  have hr : 0 ≤ Real.sqrt (((x + dx : ℤ) : ℝ) ^ 2 + (y : ℝ) ^ 2) + 1 := by
    linarith [Real.sqrt_nonneg (((x + dx : ℤ) : ℝ) ^ 2 + (y : ℝ) ^ 2)]
  nlinarith [Real.sq_sqrt h0, Real.sqrt_nonneg ((x : ℝ) ^ 2 + (y : ℝ) ^ 2), hr, hsq]

private lemma q118 (x y dy : ℤ) (hdy : dy = 1 ∨ dy = -1) :
    Real.sqrt ((x : ℝ) ^ 2 + (y : ℝ) ^ 2) ≤
      Real.sqrt ((x : ℝ) ^ 2 + ((y + dy : ℤ) : ℝ) ^ 2) + 1 := by
  have h := q117 y x dy hdy
  simpa [add_comm] using h

private lemma q119 {R : ℝ} {v : ℤ × ℤ → ℝ}
    (hv : ∀ p : ℤ × ℤ, Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) < R → v p = 0) :
    ∀ p : ℤ × ℤ, Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) < R - 1 → q13 v p = 0 := by
  intro ⟨x, y⟩ hp
  have h1 : v (x + 1, y) = 0 := by
    apply hv; have := q117 (x + 1) y (-1) (Or.inr rfl)
    simp only [show x + 1 + -1 = x by ring] at this; linarith
  have h2 : v (x - 1, y) = 0 := by
    apply hv; have := q117 (x - 1) y 1 (Or.inl rfl)
    simp only [show x - 1 + 1 = x by ring] at this; linarith
  have h3 : v (x, y + 1) = 0 := by
    apply hv; have := q118 x (y + 1) (-1) (Or.inr rfl)
    simp only [show y + 1 + -1 = y by ring] at this; linarith
  have h4 : v (x, y - 1) = 0 := by
    apply hv; have := q118 x (y - 1) 1 (Or.inl rfl)
    simp only [show y - 1 + 1 = y by ring] at this; linarith
  simp [q13, q11, q12, h1, h2, h3, h4]

private lemma q120 {R : ℝ} (hR : 0 ≤ R) {v : ℤ × ℤ → ℝ} (hv : q51 v)
    (hrad : ∀ p : ℤ × ℤ, Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) < R → v p = 0) :
    q56 (q14 v) ≤ (1 / Real.sqrt (R + 1)) * q56 v := by
  have h : q14 v = fun p => (1 / Real.sqrt (q0 p)) * v p := by
    ext p; simp [q14, div_eq_mul_inv, mul_comm]
  rw [h]
  refine q78 (by positivity) _ hv fun p hp => ?_
  have hrp : R ≤ Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := by
    by_contra hlt; exact hp (hrad p (lt_of_not_ge hlt))
  have hw : R + 1 ≤ q0 p := by unfold q0; linarith
  have hs : Real.sqrt (R + 1) ≤ Real.sqrt (q0 p) := Real.sqrt_le_sqrt hw
  have hpos : 0 < Real.sqrt (R + 1) := Real.sqrt_pos.mpr (by linarith)
  rw [abs_of_pos (div_pos one_pos (lt_of_lt_of_le hpos hs))]
  exact one_div_le_one_div_of_le hpos hs

private lemma q121 {R : ℝ} (hR : 0 ≤ R) {v : ℤ × ℤ → ℝ} (hv : q51 v)
    (hrad : ∀ p : ℤ × ℤ, Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) < R → v p = 0) :
    q56 (q15 v) ≤ (1 / (R + 1)) * q56 v := by
  have h : q15 v = fun p => (1 / q0 p) * v p := by
    ext p; simp [q15, div_eq_mul_inv, mul_comm]
  rw [h]
  refine q78 (by positivity) _ hv fun p hp => ?_
  have hrp : R ≤ Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := by
    by_contra hlt; exact hp (hrad p (lt_of_not_ge hlt))
  have hw : R + 1 ≤ q0 p := by unfold q0; linarith
  have hpos : (0 : ℝ) < R + 1 := by linarith
  rw [abs_of_pos (div_pos one_pos (lt_of_lt_of_le hpos hw))]
  exact one_div_le_one_div_of_le hpos hw

private lemma q122 {v : ℤ × ℤ → ℝ} (hv : q51 v)
    (htail : ∀ p : ℤ × ℤ, p.1 ^ 2 + p.2 ^ 2 < 25 → v p = 0) :
    q56 (q18 v) ≤ (31 / 100 : ℝ) * q56 v := by
  have hrad5 : ∀ p : ℤ × ℤ, Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) < 5 → v p = 0 := by
    intro p hp
    apply htail p
    have hsq : (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 < 25 := by
      nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2),
        Real.sqrt_nonneg ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)]
    exact_mod_cast hsq
  have h0 : ∀ p, Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) < 5 → q14 v p = 0 :=
    fun p hp => by simp [q14, hrad5 p hp]
  have h1 := q119 h0
  have h1' : ∀ p, Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) < 4 → q15 (q13 (q14 v)) p = 0 :=
    fun p hp => by simp [q15, h1 p (by linarith)]
  have h2 := q119 h1'
  have h2' : ∀ p, Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) < 3 → q15 (q13 (q15 (q13 (q14 v)))) p = 0 :=
    fun p hp => by simp [q15, h2 p (by linarith)]
  have h3 := q119 h2'
  have h3' : ∀ p, Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) < 2 →
      q15 (q13 (q15 (q13 (q15 (q13 (q14 v)))))) p = 0 :=
    fun p hp => by simp [q15, h3 p (by linarith)]
  have h4 := q119 h3'
  have h4' : ∀ p, Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) < 1 →
      q13 (q15 (q13 (q15 (q13 (q15 (q13 (q14 v))))))) p = 0 :=
    fun p hp => h4 p (by linarith)
  have hb1 : q56 (q14 v) ≤ (1 / Real.sqrt 6) * q56 v := by
    simpa [show (5 : ℝ) + 1 = 6 by norm_num] using q120 (by norm_num : (0 : ℝ) ≤ 5) hv hrad5
  have hb2 : q56 (q13 (q14 v)) ≤ Real.sqrt 8 * q56 (q14 v) := q89 hv.q14
  have hb3 : q56 (q15 (q13 (q14 v))) ≤ (1 / 5) * q56 (q13 (q14 v)) := by
    simpa [show (4 : ℝ) + 1 = 5 by norm_num] using
      q121 (by norm_num : (0 : ℝ) ≤ 4) hv.q14.q13 (fun p hp => h1 p (by linarith))
  have hb4 : q56 (q13 (q15 (q13 (q14 v)))) ≤ Real.sqrt 8 * q56 (q15 (q13 (q14 v))) := q89 hv.q14.q13.q15
  have hb5 : q56 (q15 (q13 (q15 (q13 (q14 v))))) ≤ (1 / 4) * q56 (q13 (q15 (q13 (q14 v)))) := by
    simpa [show (3 : ℝ) + 1 = 4 by norm_num] using
      q121 (by norm_num : (0 : ℝ) ≤ 3) hv.q14.q13.q15.q13 (fun p hp => h2 p (by linarith))
  have hb6 : q56 (q13 (q15 (q13 (q15 (q13 (q14 v)))))) ≤ Real.sqrt 8 * q56 (q15 (q13 (q15 (q13 (q14 v))))) :=
    q89 hv.q14.q13.q15.q13.q15
  have hb7 : q56 (q15 (q13 (q15 (q13 (q15 (q13 (q14 v))))))) ≤ (1 / 3) * q56 (q13 (q15 (q13 (q15 (q13 (q14 v)))))) := by
    simpa [show (2 : ℝ) + 1 = 3 by norm_num] using
      q121 (by norm_num : (0 : ℝ) ≤ 2) hv.q14.q13.q15.q13.q15.q13 (fun p hp => h3 p (by linarith))
  have hb8 : q56 (q13 (q15 (q13 (q15 (q13 (q15 (q13 (q14 v)))))))) ≤
      Real.sqrt 8 * q56 (q15 (q13 (q15 (q13 (q15 (q13 (q14 v))))))) :=
    q89 hv.q14.q13.q15.q13.q15.q13.q15
  have hb9 : q56 (q14 (q13 (q15 (q13 (q15 (q13 (q15 (q13 (q14 v))))))))) ≤
      (1 / Real.sqrt 2) * q56 (q13 (q15 (q13 (q15 (q13 (q15 (q13 (q14 v)))))))) := by
    simpa [show (1 : ℝ) + 1 = 2 by norm_num] using
      q120 (by norm_num : (0 : ℝ) ≤ 1) hv.q14.q13.q15.q13.q15.q13.q15.q13 h4'
  have hconst : (1 / Real.sqrt 2) * Real.sqrt 8 * (1 / 3) * Real.sqrt 8 * (1 / 4) *
      Real.sqrt 8 * (1 / 5) * Real.sqrt 8 * (1 / Real.sqrt 6) ≤ 31 / 100 := by
    have h8 : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
    have hprod : (1 / Real.sqrt 2) * Real.sqrt 8 * (1 / 3) * Real.sqrt 8 * (1 / 4) *
        Real.sqrt 8 * (1 / 5) * Real.sqrt 8 * (1 / Real.sqrt 6) =
        64 / (60 * (Real.sqrt 2 * Real.sqrt 6)) := by
      have : Real.sqrt 8 * Real.sqrt 8 * (Real.sqrt 8 * Real.sqrt 8) = 64 := by
        rw [h8]; norm_num
      field_simp
      linarith
    rw [hprod]
    have hpos : 0 < 60 * (Real.sqrt 2 * Real.sqrt 6) := by positivity
    rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 100)]
    have hsq : (64 * 100 : ℝ) ^ 2 ≤ (31 * (60 * (Real.sqrt 2 * Real.sqrt 6))) ^ 2 := by
      have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h6 : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
      calc
        (64 * 100 : ℝ) ^ 2 = 40960000 := by norm_num
        _ ≤ 41515200 := by norm_num
        _ = 31 ^ 2 * 60 ^ 2 * 2 * 6 := by norm_num
        _ = 31 ^ 2 * 60 ^ 2 * (Real.sqrt 2) ^ 2 * (Real.sqrt 6) ^ 2 := by rw [h2, h6]
        _ = (31 * (60 * (Real.sqrt 2 * Real.sqrt 6))) ^ 2 := by ring
    nlinarith [hpos, hsq]
  rw [q34]
  have hchain : q56 (q14 (q13 (q15 (q13 (q15 (q13 (q15 (q13 (q14 v))))))))) ≤
      ((1 / Real.sqrt 2) * Real.sqrt 8 * (1 / 3) * Real.sqrt 8 * (1 / 4) *
        Real.sqrt 8 * (1 / 5) * Real.sqrt 8 * (1 / Real.sqrt 6)) * q56 v := by
    calc q56 (q14 (q13 (q15 (q13 (q15 (q13 (q15 (q13 (q14 v)))))))))
        ≤ (1 / Real.sqrt 2) * q56 (q13 (q15 (q13 (q15 (q13 (q15 (q13 (q14 v)))))))) := hb9
      _ ≤ (1 / Real.sqrt 2) * (Real.sqrt 8 * q56 (q15 (q13 (q15 (q13 (q15 (q13 (q14 v)))))))) :=
          mul_le_mul_of_nonneg_left hb8 (by positivity)
      _ = ((1 / Real.sqrt 2) * Real.sqrt 8) * q56 (q15 (q13 (q15 (q13 (q15 (q13 (q14 v))))))) := by ring
      _ ≤ ((1 / Real.sqrt 2) * Real.sqrt 8) * ((1 / 3) * q56 (q13 (q15 (q13 (q15 (q13 (q14 v))))))) :=
          mul_le_mul_of_nonneg_left hb7 (by positivity)
      _ = ((1 / Real.sqrt 2) * Real.sqrt 8 * (1 / 3)) * q56 (q13 (q15 (q13 (q15 (q13 (q14 v)))))) := by ring
      _ ≤ ((1 / Real.sqrt 2) * Real.sqrt 8 * (1 / 3)) * (Real.sqrt 8 * q56 (q15 (q13 (q15 (q13 (q14 v)))))) :=
          mul_le_mul_of_nonneg_left hb6 (by positivity)
      _ = ((1 / Real.sqrt 2) * Real.sqrt 8 * (1 / 3) * Real.sqrt 8) * q56 (q15 (q13 (q15 (q13 (q14 v))))) := by ring
      _ ≤ ((1 / Real.sqrt 2) * Real.sqrt 8 * (1 / 3) * Real.sqrt 8) * ((1 / 4) * q56 (q13 (q15 (q13 (q14 v))))) :=
          mul_le_mul_of_nonneg_left hb5 (by positivity)
      _ = ((1 / Real.sqrt 2) * Real.sqrt 8 * (1 / 3) * Real.sqrt 8 * (1 / 4)) * q56 (q13 (q15 (q13 (q14 v)))) := by ring
      _ ≤ ((1 / Real.sqrt 2) * Real.sqrt 8 * (1 / 3) * Real.sqrt 8 * (1 / 4)) * (Real.sqrt 8 * q56 (q15 (q13 (q14 v)))) :=
          mul_le_mul_of_nonneg_left hb4 (by positivity)
      _ = ((1 / Real.sqrt 2) * Real.sqrt 8 * (1 / 3) * Real.sqrt 8 * (1 / 4) * Real.sqrt 8) * q56 (q15 (q13 (q14 v))) := by ring
      _ ≤ ((1 / Real.sqrt 2) * Real.sqrt 8 * (1 / 3) * Real.sqrt 8 * (1 / 4) * Real.sqrt 8) * ((1 / 5) * q56 (q13 (q14 v))) :=
          mul_le_mul_of_nonneg_left hb3 (by positivity)
      _ = ((1 / Real.sqrt 2) * Real.sqrt 8 * (1 / 3) * Real.sqrt 8 * (1 / 4) * Real.sqrt 8 * (1 / 5)) * q56 (q13 (q14 v)) := by ring
      _ ≤ ((1 / Real.sqrt 2) * Real.sqrt 8 * (1 / 3) * Real.sqrt 8 * (1 / 4) * Real.sqrt 8 * (1 / 5)) * (Real.sqrt 8 * q56 (q14 v)) :=
          mul_le_mul_of_nonneg_left hb2 (by positivity)
      _ = ((1 / Real.sqrt 2) * Real.sqrt 8 * (1 / 3) * Real.sqrt 8 * (1 / 4) * Real.sqrt 8 * (1 / 5) * Real.sqrt 8) * q56 (q14 v) := by ring
      _ ≤ ((1 / Real.sqrt 2) * Real.sqrt 8 * (1 / 3) * Real.sqrt 8 * (1 / 4) * Real.sqrt 8 * (1 / 5) * Real.sqrt 8) * ((1 / Real.sqrt 6) * q56 v) :=
          mul_le_mul_of_nonneg_left hb1 (by positivity)
      _ = ((1 / Real.sqrt 2) * Real.sqrt 8 * (1 / 3) * Real.sqrt 8 * (1 / 4) * Real.sqrt 8 * (1 / 5) * Real.sqrt 8 * (1 / Real.sqrt 6)) * q56 v := by ring
  exact le_trans hchain (mul_le_mul_of_nonneg_right hconst (q63 v))

/-! ### 4. Integer tables (`D = 4096`) and telescoping error bound on `x² + y² < 25` -/

private def q123 (d : ℕ) : ℤ :=
  match d with
  | 0 => 4096 | 1 => 2896 | 2 => 2636 | 3 => 2478 | 4 => 2365 | 5 => 2277 | 6 => 2205
  | 7 => 2145 | 8 => 2093 | 9 => 2048 | 10 => 2008 | 11 => 1971 | 12 => 1939 | 13 => 1909
  | 14 => 1881 | 15 => 1856 | 16 => 1832 | 17 => 1810 | 18 => 1789 | 19 => 1769 | 20 => 1751
  | 21 => 1734 | 22 => 1717 | 23 => 1701 | 24 => 1686 | 25 => 1672 | 26 => 1659 | 27 => 1646
  | 28 => 1633 | 29 => 1621 | 30 => 1609 | 31 => 1598 | 32 => 1588 | 33 => 1577 | 34 => 1567
  | 35 => 1558 | 36 => 1548 | 37 => 1539 | 38 => 1530 | 39 => 1522 | 40 => 1513 | 41 => 1505
  | 42 => 1498 | 43 => 1490 | 44 => 1483 | 45 => 1475 | 46 => 1468 | 47 => 1461 | 48 => 1455
  | 49 => 1448 | 50 => 1442 | 51 => 1436 | 52 => 1429 | 53 => 1423 | 54 => 1418 | 55 => 1412
  | 56 => 1406 | 57 => 1401 | 58 => 1395 | 59 => 1390 | 60 => 1385 | 61 => 1380 | 62 => 1375
  | 63 => 1370 | 64 => 1365 | 65 => 1361 | 66 => 1356 | 67 => 1351 | 68 => 1347
  | _ => 0

private def q124 (d : ℕ) : ℤ :=
  match d with
  | 0 => 4096 | 1 => 2048 | 2 => 1697 | 3 => 1499 | 4 => 1365 | 5 => 1266 | 6 => 1187
  | 7 => 1123 | 8 => 1070 | 9 => 1024 | 10 => 984 | 11 => 949 | 12 => 918 | 13 => 889
  | 14 => 864 | 15 => 841 | 16 => 819 | 17 => 800 | 18 => 781 | 19 => 764 | 20 => 749
  | 21 => 734 | 22 => 720 | 23 => 707 | 24 => 694 | 25 => 683 | 26 => 672 | 27 => 661
  | 28 => 651 | 29 => 641 | 30 => 632 | 31 => 624 | 32 => 615 | 33 => 607 | 34 => 600
  | 35 => 592 | 36 => 585 | 37 => 578 | 38 => 572 | 39 => 565 | 40 => 559 | 41 => 553
  | 42 => 548 | 43 => 542 | 44 => 537 | 45 => 531 | 46 => 526 | 47 => 521 | 48 => 517
  | 49 => 512 | 50 => 507 | 51 => 503 | 52 => 499 | 53 => 495 | 54 => 491 | 55 => 487
  | 56 => 483 | 57 => 479 | 58 => 475 | 59 => 472 | 60 => 468 | 61 => 465 | 62 => 462
  | 63 => 458 | 64 => 455 | 65 => 452 | 66 => 449 | 67 => 446 | 68 => 443
  | _ => 0

private lemma q125 :
    ∀ d : Fin 69, d.1 ≠ 0 →
      0 < 2 * q124 d.1 - 1 ∧ 2 * q124 d.1 + 1 < 8192 ∧
      (2 * q124 d.1 - 1) ^ 2 * (d.1 : ℤ) ≤ (8192 - (2 * q124 d.1 - 1)) ^ 2 ∧
      (8192 - (2 * q124 d.1 + 1)) ^ 2 ≤ (2 * q124 d.1 + 1) ^ 2 * (d.1 : ℤ) := by
  decide

private lemma q126 :
    ∀ d : Fin 69, d.1 ≠ 0 →
      0 < 2 * q123 d.1 - 1 ∧ 2 * q123 d.1 + 1 < 8192 ∧
      (2 * q123 d.1 - 1) ^ 4 * (d.1 : ℤ) ≤ (8192 ^ 2 - (2 * q123 d.1 - 1) ^ 2) ^ 2 ∧
      (8192 ^ 2 - (2 * q123 d.1 + 1) ^ 2) ^ 2 ≤ (2 * q123 d.1 + 1) ^ 4 * (d.1 : ℤ) := by
  decide

private lemma q127 : ∀ d : Fin 69, 0 ≤ q123 d.1 ∧ q123 d.1 ≤ 4096 := by
  decide

private lemma q128 : ∀ d : Fin 69, 0 ≤ q124 d.1 ∧ q124 d.1 ≤ 4096 := by
  decide

private def q129 (p : ℤ × ℤ) : ℤ :=
  q123 (p.1 * p.1 + p.2 * p.2).toNat

private def q130 (p : ℤ × ℤ) : ℤ :=
  q124 (p.1 * p.1 + p.2 * p.2).toNat

private lemma q131 (p : ℤ × ℤ) (hp : p.1 ^ 2 + p.2 ^ 2 ≤ 68) :
    |1 / q0 p - (q130 p : ℝ) / 4096| ≤ 1 / 8192 := by
  set d : ℕ := (p.1 * p.1 + p.2 * p.2).toNat
  have hd_cast : (d : ℝ) = (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
    have hnn : 0 ≤ p.1 * p.1 + p.2 * p.2 := by nlinarith
    have : (d : ℤ) = p.1 * p.1 + p.2 * p.2 := Int.toNat_of_nonneg hnn
    have hr : (d : ℝ) = ((p.1 * p.1 + p.2 * p.2 : ℤ) : ℝ) := by exact_mod_cast this
    push_cast at hr
    linarith
  have hd_lt : d < 69 := by
    have hnn : 0 ≤ p.1 * p.1 + p.2 * p.2 := by nlinarith
    have : (d : ℤ) = p.1 * p.1 + p.2 * p.2 := Int.toNat_of_nonneg hnn
    rw [sq, sq] at hp
    omega
  have hw : q0 p = Real.sqrt (d : ℝ) + 1 := by unfold q0; rw [hd_cast]
  change |1 / q0 p - (q124 d : ℝ) / 4096| ≤ 1 / 8192
  rw [hw]
  by_cases hd0 : d = 0
  · rw [hd0]; simp [q124]
  · obtain ⟨h1, h2, h3, h4⟩ := q125 ⟨d, hd_lt⟩ hd0
    have h1r : (0 : ℝ) < 2 * (q124 d : ℝ) - 1 := by exact_mod_cast h1
    have h2r : 2 * (q124 d : ℝ) + 1 < 8192 := by exact_mod_cast h2
    have h3r : (2 * (q124 d : ℝ) - 1) ^ 2 * (d : ℝ) ≤ (8192 - (2 * (q124 d : ℝ) - 1)) ^ 2 := by
      exact_mod_cast h3
    have h4r : (8192 - (2 * (q124 d : ℝ) + 1)) ^ 2 ≤ (2 * (q124 d : ℝ) + 1) ^ 2 * (d : ℝ) := by
      exact_mod_cast h4
    have hsq : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
    have hs0 : 0 ≤ Real.sqrt (d : ℝ) := Real.sqrt_nonneg _
    have hlo_mul : (2 * (q124 d : ℝ) - 1) * (Real.sqrt (d : ℝ) + 1) ≤ 8192 := by
      have hsq1 : ((2 * (q124 d : ℝ) - 1) * Real.sqrt (d : ℝ)) ^ 2 ≤
          (8192 - (2 * (q124 d : ℝ) - 1)) ^ 2 := by
        rw [mul_pow, hsq]; exact h3r
      have hle := (abs_le.mp (abs_le_of_sq_le_sq hsq1 (by linarith))).2
      have hdist : (2 * (q124 d : ℝ) - 1) * (Real.sqrt (d : ℝ) + 1) =
          (2 * (q124 d : ℝ) - 1) * Real.sqrt (d : ℝ) + (2 * (q124 d : ℝ) - 1) := by ring
      linarith
    have hhi_mul : 8192 ≤ (2 * (q124 d : ℝ) + 1) * (Real.sqrt (d : ℝ) + 1) := by
      have hsq2 : (8192 - (2 * (q124 d : ℝ) + 1)) ^ 2 ≤
          ((2 * (q124 d : ℝ) + 1) * Real.sqrt (d : ℝ)) ^ 2 := by
        rw [mul_pow, hsq]; exact h4r
      have hle := (abs_le.mp (abs_le_of_sq_le_sq hsq2 (mul_nonneg (by linarith) hs0))).2
      have hdist : (2 * (q124 d : ℝ) + 1) * (Real.sqrt (d : ℝ) + 1) =
          (2 * (q124 d : ℝ) + 1) * Real.sqrt (d : ℝ) + (2 * (q124 d : ℝ) + 1) := by ring
      linarith
    have hwp : 0 < Real.sqrt (d : ℝ) + 1 := by linarith
    have hlo : (2 * (q124 d : ℝ) - 1) / 8192 ≤ 1 / (Real.sqrt (d : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 8192) hwp]; linarith
    have hhi : 1 / (Real.sqrt (d : ℝ) + 1) ≤ (2 * (q124 d : ℝ) + 1) / 8192 := by
      rw [div_le_div_iff₀ hwp (by norm_num : (0 : ℝ) < 8192)]; linarith
    rw [abs_le]
    constructor <;> linarith

private lemma q132 (p : ℤ × ℤ) (hp : p.1 ^ 2 + p.2 ^ 2 ≤ 68) :
    |1 / Real.sqrt (q0 p) - (q129 p : ℝ) / 4096| ≤ 1 / 8192 := by
  set d : ℕ := (p.1 * p.1 + p.2 * p.2).toNat
  have hd_cast : (d : ℝ) = (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
    have hnn : 0 ≤ p.1 * p.1 + p.2 * p.2 := by nlinarith
    have : (d : ℤ) = p.1 * p.1 + p.2 * p.2 := Int.toNat_of_nonneg hnn
    have hr : (d : ℝ) = ((p.1 * p.1 + p.2 * p.2 : ℤ) : ℝ) := by exact_mod_cast this
    push_cast at hr
    linarith
  have hd_lt : d < 69 := by
    have hnn : 0 ≤ p.1 * p.1 + p.2 * p.2 := by nlinarith
    have : (d : ℤ) = p.1 * p.1 + p.2 * p.2 := Int.toNat_of_nonneg hnn
    rw [sq, sq] at hp
    omega
  have hw : q0 p = Real.sqrt (d : ℝ) + 1 := by unfold q0; rw [hd_cast]
  change |1 / Real.sqrt (q0 p) - (q123 d : ℝ) / 4096| ≤ 1 / 8192
  rw [hw]
  by_cases hd0 : d = 0
  · rw [hd0]; simp [q123]
  · obtain ⟨h1, h2, h3, h4⟩ := q126 ⟨d, hd_lt⟩ hd0
    have h1r : (0 : ℝ) < 2 * (q123 d : ℝ) - 1 := by exact_mod_cast h1
    have h2r : 2 * (q123 d : ℝ) + 1 < 8192 := by exact_mod_cast h2
    have h3r : (2 * (q123 d : ℝ) - 1) ^ 4 * (d : ℝ) ≤
        (8192 ^ 2 - (2 * (q123 d : ℝ) - 1) ^ 2) ^ 2 := by exact_mod_cast h3
    have h4r : (8192 ^ 2 - (2 * (q123 d : ℝ) + 1) ^ 2) ^ 2 ≤
        (2 * (q123 d : ℝ) + 1) ^ 4 * (d : ℝ) := by exact_mod_cast h4
    set a : ℝ := 2 * (q123 d : ℝ) - 1
    set b : ℝ := 2 * (q123 d : ℝ) + 1
    have hsq : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
    have hs0 : 0 ≤ Real.sqrt (d : ℝ) := Real.sqrt_nonneg _
    have hwp : 0 < Real.sqrt (d : ℝ) + 1 := by linarith
    have hrwp : 0 < Real.sqrt (Real.sqrt (d : ℝ) + 1) := Real.sqrt_pos.mpr hwp
    have hrwsq : Real.sqrt (Real.sqrt (d : ℝ) + 1) ^ 2 = Real.sqrt (d : ℝ) + 1 :=
      Real.sq_sqrt (le_of_lt hwp)
    have ha_lt : a < 8192 := by linarith
    have ha2_lt : a ^ 2 < 8192 ^ 2 := by nlinarith only [h1r, ha_lt]
    have hb_pos : 0 < b := by linarith
    have hlo_sq : a ^ 2 * (Real.sqrt (d : ℝ) + 1) ≤ 8192 ^ 2 := by
      have hq : (a ^ 2 * Real.sqrt (d : ℝ)) ^ 2 ≤ (8192 ^ 2 - a ^ 2) ^ 2 := by
        calc
          (a ^ 2 * Real.sqrt (d : ℝ)) ^ 2 = a ^ 4 * (Real.sqrt (d : ℝ) ^ 2) := by ring
          _ = a ^ 4 * (d : ℝ) := by rw [hsq]
          _ ≤ (8192 ^ 2 - a ^ 2) ^ 2 := h3r
      have hle := (abs_le.mp (abs_le_of_sq_le_sq hq (by linarith))).2
      have hdist : a ^ 2 * (Real.sqrt (d : ℝ) + 1) = a ^ 2 * Real.sqrt (d : ℝ) + a ^ 2 := by ring
      linarith
    have hhi_sq : 8192 ^ 2 ≤ b ^ 2 * (Real.sqrt (d : ℝ) + 1) := by
      have hq : (8192 ^ 2 - b ^ 2) ^ 2 ≤ (b ^ 2 * Real.sqrt (d : ℝ)) ^ 2 := by
        calc
          (8192 ^ 2 - b ^ 2) ^ 2 ≤ b ^ 4 * (d : ℝ) := h4r
          _ = b ^ 4 * (Real.sqrt (d : ℝ) ^ 2) := by rw [hsq]
          _ = (b ^ 2 * Real.sqrt (d : ℝ)) ^ 2 := by ring
      have hle := (abs_le.mp (abs_le_of_sq_le_sq hq (by positivity))).2
      have hdist : b ^ 2 * (Real.sqrt (d : ℝ) + 1) = b ^ 2 * Real.sqrt (d : ℝ) + b ^ 2 := by ring
      linarith
    have hlo_mul : a * Real.sqrt (Real.sqrt (d : ℝ) + 1) ≤ 8192 := by
      have hq : (a * Real.sqrt (Real.sqrt (d : ℝ) + 1)) ^ 2 ≤ 8192 ^ 2 := by
        rw [mul_pow, hrwsq]; exact hlo_sq
      exact (abs_le.mp (abs_le_of_sq_le_sq hq (by norm_num))).2
    have hhi_mul : 8192 ≤ b * Real.sqrt (Real.sqrt (d : ℝ) + 1) := by
      have hq : 8192 ^ 2 ≤ (b * Real.sqrt (Real.sqrt (d : ℝ) + 1)) ^ 2 := by
        rw [mul_pow, hrwsq]; exact hhi_sq
      exact (abs_le.mp (abs_le_of_sq_le_sq hq (by positivity))).2
    have hlo : a / 8192 ≤ 1 / Real.sqrt (Real.sqrt (d : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 8192) hrwp]; linarith
    have hhi : 1 / Real.sqrt (Real.sqrt (d : ℝ) + 1) ≤ b / 8192 := by
      rw [div_le_div_iff₀ hrwp (by norm_num : (0 : ℝ) < 8192)]; linarith
    rw [abs_le]
    constructor <;> linarith

private noncomputable def q133 (v : ℤ × ℤ → ℝ) (p : ℤ × ℤ) : ℝ :=
  ((q129 p : ℝ) / 4096) * v p

private noncomputable def q134 (v : ℤ × ℤ → ℝ) (p : ℤ × ℤ) : ℝ :=
  ((q130 p : ℝ) / 4096) * v p

private noncomputable def q135 (v : ℤ × ℤ → ℝ) : ℤ × ℤ → ℝ :=
  q133 (q13 (q134 (q13 (q134 (q13 (q134 (q13 (q133 v))))))))

private lemma q50.q133 {N : ℕ} {v : ℤ × ℤ → ℝ} (hv : q50 N v) :
    q50 N (q133 v) :=
  hv.mul_left _

private lemma q50.q134 {N : ℕ} {v : ℤ × ℤ → ℝ} (hv : q50 N v) :
    q50 N (q134 v) :=
  hv.mul_left _

private lemma q51.q133 {v : ℤ × ℤ → ℝ} (hv : q51 v) : q51 (q133 v) :=
  let ⟨N, hN⟩ := hv; ⟨N, hN.q133⟩

private lemma q51.q134 {v : ℤ × ℤ → ℝ} (hv : q51 v) : q51 (q134 v) :=
  let ⟨N, hN⟩ := hv; ⟨N, hN.q134⟩

private lemma q51.q135 {v : ℤ × ℤ → ℝ} (hv : q51 v) : q51 (q135 v) :=
  hv.q133.q13.q134.q13.q134.q13.q134.q13.q133

private lemma q136 : ∀ n : ℕ, 69 ≤ n → q123 n = 0 := by
  intro n hn; unfold q123; split <;> omega

private lemma q137 : ∀ n : ℕ, 69 ≤ n → q124 n = 0 := by
  intro n hn; unfold q124; split <;> omega

private lemma q138 {v : ℤ × ℤ → ℝ} (hv : q51 v) :
    q56 (q133 v) ≤ q56 v := by
  change q56 (fun p => ((q129 p : ℝ) / 4096) * v p) ≤ q56 v
  simpa using q78 zero_le_one (fun p => (q129 p : ℝ) / 4096) hv fun p _ => by
    unfold q129
    set d := (p.1 * p.1 + p.2 * p.2).toNat
    by_cases hd : d < 69
    · obtain ⟨h0, h1⟩ := q127 ⟨d, hd⟩
      have h0r : (0 : ℝ) ≤ q123 d := by exact_mod_cast h0
      have h1r : (q123 d : ℝ) ≤ 4096 := by exact_mod_cast h1
      rw [abs_of_nonneg (by positivity)]
      linarith
    · rw [q136 d (by omega)]; norm_num

private lemma q139 {v : ℤ × ℤ → ℝ} (hv : q51 v) :
    q56 (q134 v) ≤ q56 v := by
  change q56 (fun p => ((q130 p : ℝ) / 4096) * v p) ≤ q56 v
  simpa using q78 zero_le_one (fun p => (q130 p : ℝ) / 4096) hv fun p _ => by
    unfold q130
    set d := (p.1 * p.1 + p.2 * p.2).toNat
    by_cases hd : d < 69
    · obtain ⟨h0, h1⟩ := q128 ⟨d, hd⟩
      have h0r : (0 : ℝ) ≤ q124 d := by exact_mod_cast h0
      have h1r : (q124 d : ℝ) ≤ 4096 := by exact_mod_cast h1
      rw [abs_of_nonneg (by positivity)]
      linarith
    · rw [q137 d (by omega)]; norm_num

private lemma q140 {v : ℤ × ℤ → ℝ} (hv : q51 v)
    (hsupp : ∀ p : ℤ × ℤ, 68 < p.1 ^ 2 + p.2 ^ 2 → v p = 0) :
    q56 (fun p => q14 v p - q133 v p) ≤ (1 / 8192 : ℝ) * q56 v := by
  have heq : (fun p => q14 v p - q133 v p) =
      fun p => (1 / Real.sqrt (q0 p) - (q129 p : ℝ) / 4096) * v p := by
    ext p; unfold q14 q133; ring
  rw [heq]
  refine q78 (by norm_num) _ hv fun p hp => ?_
  have hle : p.1 ^ 2 + p.2 ^ 2 ≤ 68 := by
    by_contra hgt; exact hp (hsupp p (lt_of_not_ge hgt))
  exact q132 p hle

private lemma q141 {v : ℤ × ℤ → ℝ} (hv : q51 v)
    (hsupp : ∀ p : ℤ × ℤ, 68 < p.1 ^ 2 + p.2 ^ 2 → v p = 0) :
    q56 (fun p => q15 v p - q134 v p) ≤ (1 / 8192 : ℝ) * q56 v := by
  have heq : (fun p => q15 v p - q134 v p) =
      fun p => (1 / q0 p - (q130 p : ℝ) / 4096) * v p := by
    ext p; unfold q15 q134; ring
  rw [heq]
  refine q78 (by norm_num) _ hv fun p hp => ?_
  have hle : p.1 ^ 2 + p.2 ^ 2 ≤ 68 := by
    by_contra hgt; exact hp (hsupp p (lt_of_not_ge hgt))
  exact q131 p hle

private lemma q142 :
    ∀ x : ℤ, ∀ y : ℤ, x ^ 2 + y ^ 2 < 25 →
      |x| + |y| ≤ 6 ∧ |x| ≤ 4 ∧ |y| ≤ 4 := by
  intro x y h
  have hx : -4 ≤ x ∧ x ≤ 4 := by constructor <;> nlinarith
  have hy : -4 ≤ y ∧ y ≤ 4 := by constructor <;> nlinarith
  have h1 : |x| ≤ 4 := abs_le.mpr hx
  have h2 : |y| ≤ 4 := abs_le.mpr hy
  have h3 : |x| + |y| ≤ 6 := by
    rcases le_or_gt 0 x with hx0 | hx0 <;> rcases le_or_gt 0 y with hy0 | hy0
    · rw [abs_of_nonneg hx0, abs_of_nonneg hy0]; nlinarith [sq_nonneg (x - y)]
    · rw [abs_of_nonneg hx0, abs_of_neg hy0]; nlinarith [sq_nonneg (x + y)]
    · rw [abs_of_neg hx0, abs_of_nonneg hy0]; nlinarith [sq_nonneg (x + y)]
    · rw [abs_of_neg hx0, abs_of_neg hy0]; nlinarith [sq_nonneg (x - y)]
  exact ⟨h3, h1, h2⟩

private lemma q143 {k : ℕ} (hk : k ≤ 4) {v : ℤ × ℤ → ℝ}
    (hv : ∀ p : ℤ × ℤ, 6 + (k : ℤ) < |p.1| + |p.2| ∨ 4 + (k : ℤ) < |p.1| ∨ 4 + (k : ℤ) < |p.2| →
      v p = 0) :
    ∀ p : ℤ × ℤ, 68 < p.1 ^ 2 + p.2 ^ 2 → v p = 0 := by
  intro p hp
  apply hv p
  by_contra h
  push Not at h
  obtain ⟨hsum, hx, hy⟩ := h
  have h1 : |p.1| ≤ 8 := by omega
  have h2 : |p.2| ≤ 8 := by omega
  have h3 : |p.1| + |p.2| ≤ 10 := by omega
  have hsq : p.1 ^ 2 + p.2 ^ 2 = |p.1| ^ 2 + |p.2| ^ 2 := by rw [sq_abs, sq_abs]
  have hle : |p.1| ^ 2 + |p.2| ^ 2 ≤ 68 := by
    have ha : 0 ≤ |p.1| := abs_nonneg _
    have hb : 0 ≤ |p.2| := abs_nonneg _
    have h4 : (|p.1| - 8) * (|p.1| - 2) ≤ 0 ∨ |p.1| ≤ 2 := by
      rcases le_or_gt |p.1| 2 with h' | h'
      · exact Or.inr h'
      · exact Or.inl (by nlinarith)
    have h5 : (|p.2| - 8) * (|p.2| - 2) ≤ 0 ∨ |p.2| ≤ 2 := by
      rcases le_or_gt |p.2| 2 with h' | h'
      · exact Or.inr h'
      · exact Or.inl (by nlinarith)
    rcases h4 with h4 | h4 <;> rcases h5 with h5 | h5 <;> nlinarith
  linarith

private lemma q144 {k : ℕ} {v : ℤ × ℤ → ℝ}
    (hv : ∀ p : ℤ × ℤ, 6 + (k : ℤ) < |p.1| + |p.2| ∨ 4 + (k : ℤ) < |p.1| ∨ 4 + (k : ℤ) < |p.2| →
      v p = 0) :
    ∀ p : ℤ × ℤ, 6 + ((k + 1 : ℕ) : ℤ) < |p.1| + |p.2| ∨
      4 + ((k + 1 : ℕ) : ℤ) < |p.1| ∨ 4 + ((k + 1 : ℕ) : ℤ) < |p.2| → q13 v p = 0 := by
  intro ⟨x, y⟩ hp
  have hn : ∀ dx dy : ℤ, |dx| + |dy| = 1 → v (x + dx, y + dy) = 0 := by
    intro dx dy hd
    apply hv (x + dx, y + dy)
    have h1 : |x| ≤ |x + dx| + |dx| := by
      have := abs_add_le (x + dx) (-dx); simpa using this
    have h2 : |y| ≤ |y + dy| + |dy| := by
      have := abs_add_le (y + dy) (-dy); simpa using this
    push_cast at hp
    dsimp only
    rcases hp with h | h | h
    · left; linarith
    · right; left
      have hdx : |dx| ≤ 1 := by linarith [abs_nonneg dy]
      linarith
    · right; right
      have hdy : |dy| ≤ 1 := by linarith [abs_nonneg dx]
      linarith
  have h1 := hn 1 0 (by norm_num)
  have h2 := hn (-1) 0 (by norm_num)
  have h3 := hn 0 1 (by norm_num)
  have h4 := hn 0 (-1) (by norm_num)
  simp only [q13, q11, q12]
  simp only [add_zero] at h1 h2 h3 h4
  have h2' : v (x - 1, y) = 0 := by simpa [sub_eq_add_neg] using h2
  have h4' : v (x, y - 1) = 0 := by simpa [sub_eq_add_neg] using h4
  simp [h1, h2', h3, h4']

private lemma q145 {v : ℤ × ℤ → ℝ}
    (hcore : ∀ p : ℤ × ℤ, 25 ≤ p.1 ^ 2 + p.2 ^ 2 → v p = 0) :
    q56 (fun p => q18 v p - q135 v p) ≤ (160 / 4096 : ℝ) * q56 v := by
  have h0_l1 : ∀ p : ℤ × ℤ, 6 + ((0 : ℕ) : ℤ) < |p.1| + |p.2| ∨
      4 + ((0 : ℕ) : ℤ) < |p.1| ∨ 4 + ((0 : ℕ) : ℤ) < |p.2| → v p = 0 := by
    intro p hp
    apply hcore p
    by_contra hlt
    have ⟨a, b, c⟩ := q142 p.1 p.2 (lt_of_not_ge hlt)
    push_cast at hp
    rcases hp with h | h | h <;> linarith
  have hv : q51 v := ⟨4, fun p hp => by
    apply h0_l1 p
    rw [q49] at hp
    by_contra h; push Not at h
    have ⟨_, hx, hy⟩ := h
    rw [abs_le] at hx hy
    apply hp; push_cast at hx hy ⊢; omega⟩
  have h0_68 := q143 (by omega : 0 ≤ 4) h0_l1
  have h1_l1 := q144 (k := 0) (v := q133 v) (fun p hp => by simp [q133, h0_l1 p hp])
  have h1_68 := q143 (by omega : 1 ≤ 4) h1_l1
  have h2_l1 := q144 (k := 1) (v := q134 (q13 (q133 v))) (fun p hp => by simp [q134, h1_l1 p hp])
  have h2_68 := q143 (by omega : 2 ≤ 4) h2_l1
  have h3_l1 := q144 (k := 2) (v := q134 (q13 (q134 (q13 (q133 v)))))
    (fun p hp => by simp [q134, h2_l1 p hp])
  have h3_68 := q143 (by omega : 3 ≤ 4) h3_l1
  have h4_l1 := q144 (k := 3) (v := q134 (q13 (q134 (q13 (q134 (q13 (q133 v)))))))
    (fun p hp => by simp [q134, h3_l1 p hp])
  have h4_68 := q143 (by omega : 4 ≤ 4) h4_l1
  -- 5-step telescoping:
  set a0 := q133 v
  set a1 := q13 a0
  set a2 := q134 a1
  set a3 := q13 a2
  set a4 := q134 a3
  set a5 := q13 a4
  set a6 := q134 a5
  set a7 := q13 a6
  have ha0 : q51 a0 := hv.q133
  have ha1 : q51 a1 := ha0.q13
  have ha2 : q51 a2 := ha1.q134
  have ha3 : q51 a3 := ha2.q13
  have ha4 : q51 a4 := ha3.q134
  have ha5 : q51 a5 := ha4.q13
  have ha6 : q51 a6 := ha5.q134
  have ha7 : q51 a7 := ha6.q13
  have hn0 : q56 a0 ≤ q56 v := q138 hv
  have hn1 : q56 a1 ≤ Real.sqrt 8 * q56 v :=
    le_trans (q89 ha0) (mul_le_mul_of_nonneg_left hn0 (Real.sqrt_nonneg 8))
  have hn2 : q56 a2 ≤ Real.sqrt 8 * q56 v := le_trans (q139 ha1) hn1
  have hn3 : q56 a3 ≤ 8 * q56 v := by
    calc q56 a3 ≤ Real.sqrt 8 * q56 a2 := q89 ha2
      _ ≤ Real.sqrt 8 * (Real.sqrt 8 * q56 v) := mul_le_mul_of_nonneg_left hn2 (Real.sqrt_nonneg 8)
      _ = 8 * q56 v := by rw [← mul_assoc, Real.mul_self_sqrt (by norm_num)]
  have hn4 : q56 a4 ≤ 8 * q56 v := le_trans (q139 ha3) hn3
  have hn5 : q56 a5 ≤ 8 * Real.sqrt 8 * q56 v := by
    calc q56 a5 ≤ Real.sqrt 8 * q56 a4 := q89 ha4
      _ ≤ Real.sqrt 8 * (8 * q56 v) := mul_le_mul_of_nonneg_left hn4 (Real.sqrt_nonneg 8)
      _ = 8 * Real.sqrt 8 * q56 v := by ring
  have hn6 : q56 a6 ≤ 8 * Real.sqrt 8 * q56 v := le_trans (q139 ha5) hn5
  have hn7 : q56 a7 ≤ 64 * q56 v := by
    calc q56 a7 ≤ Real.sqrt 8 * q56 a6 := q89 ha6
      _ ≤ Real.sqrt 8 * (8 * Real.sqrt 8 * q56 v) :=
          mul_le_mul_of_nonneg_left hn6 (Real.sqrt_nonneg 8)
      _ = 8 * (Real.sqrt 8 * Real.sqrt 8) * q56 v := by ring
      _ = 64 * q56 v := by rw [Real.mul_self_sqrt (by norm_num)]; norm_num
  -- Propagate differences step by step:
  have q20 : q56 (fun p => q14 v p - a0 p) ≤ (1 / 8192) * q56 v :=
    q140 hv h0_68
  have d1 : q56 (fun p => q13 (q14 v) p - a1 p) ≤ (Real.sqrt 8 / 8192) * q56 v := by
    rw [show (fun p => q13 (q14 v) p - a1 p) = q13 (fun p => q14 v p - a0 p) by rw [q24]]
    calc q56 (q13 (fun p => q14 v p - a0 p)) ≤ Real.sqrt 8 * q56 (fun p => q14 v p - a0 p) :=
          q89 (hv.q14.sub ha0)
      _ ≤ Real.sqrt 8 * ((1 / 8192) * q56 v) := mul_le_mul_of_nonneg_left q20 (Real.sqrt_nonneg 8)
      _ = (Real.sqrt 8 / 8192) * q56 v := by ring
  have d2 : q56 (fun p => q15 (q13 (q14 v)) p - a2 p) ≤ (2 * Real.sqrt 8 / 8192) * q56 v := by
    have hsplit : (fun p => q15 (q13 (q14 v)) p - a2 p) =
        fun p => q15 (fun q => q13 (q14 v) q - a1 q) p + (q15 a1 p - q134 a1 p) := by
      ext p; simp only [q32]; ring
    rw [hsplit]
    have hA : q56 (q15 (fun q => q13 (q14 v) q - a1 q)) ≤ (Real.sqrt 8 / 8192) * q56 v :=
      le_trans (q101 (hv.q14.q13.sub ha1)) d1
    have hB : q56 (fun p => q15 a1 p - q134 a1 p) ≤ (Real.sqrt 8 / 8192) * q56 v := by
      calc q56 (fun p => q15 a1 p - q134 a1 p) ≤ (1 / 8192) * q56 a1 :=
            q141 ha1 h1_68
        _ ≤ (1 / 8192) * (Real.sqrt 8 * q56 v) := by linarith [hn1]
        _ = (Real.sqrt 8 / 8192) * q56 v := by ring
    have := q76 (hv.q14.q13.sub ha1).q15 (ha1.q15.sub ha1.q134)
    linarith
  have d3 : q56 (fun p => q13 (q15 (q13 (q14 v))) p - a3 p) ≤ (16 / 8192) * q56 v := by
    rw [show (fun p => q13 (q15 (q13 (q14 v))) p - a3 p) = q13 (fun p => q15 (q13 (q14 v)) p - a2 p) by rw [q24]]
    calc q56 (q13 (fun p => q15 (q13 (q14 v)) p - a2 p)) ≤
          Real.sqrt 8 * q56 (fun p => q15 (q13 (q14 v)) p - a2 p) := q89 (hv.q14.q13.q15.sub ha2)
      _ ≤ Real.sqrt 8 * ((2 * Real.sqrt 8 / 8192) * q56 v) :=
          mul_le_mul_of_nonneg_left d2 (Real.sqrt_nonneg 8)
      _ = 2 * (Real.sqrt 8 * Real.sqrt 8) / 8192 * q56 v := by ring
      _ = (16 / 8192) * q56 v := by rw [Real.mul_self_sqrt (by norm_num)]; norm_num
  have d4 : q56 (fun p => q15 (q13 (q15 (q13 (q14 v)))) p - a4 p) ≤ (24 / 8192) * q56 v := by
    have hsplit : (fun p => q15 (q13 (q15 (q13 (q14 v)))) p - a4 p) =
        fun p => q15 (fun q => q13 (q15 (q13 (q14 v))) q - a3 q) p + (q15 a3 p - q134 a3 p) := by
      ext p; simp only [q32]; ring
    rw [hsplit]
    have hA : q56 (q15 (fun q => q13 (q15 (q13 (q14 v))) q - a3 q)) ≤ (16 / 8192) * q56 v :=
      le_trans (q101 (hv.q14.q13.q15.q13.sub ha3)) d3
    have hB : q56 (fun p => q15 a3 p - q134 a3 p) ≤ (8 / 8192) * q56 v := by
      calc q56 (fun p => q15 a3 p - q134 a3 p) ≤ (1 / 8192) * q56 a3 :=
            q141 ha3 h2_68
        _ ≤ (1 / 8192) * (8 * q56 v) := by linarith [hn3]
        _ = (8 / 8192) * q56 v := by ring
    have := q76 (hv.q14.q13.q15.q13.sub ha3).q15 (ha3.q15.sub ha3.q134)
    linarith
  have d5 : q56 (fun p => q13 (q15 (q13 (q15 (q13 (q14 v))))) p - a5 p) ≤ (24 * Real.sqrt 8 / 8192) * q56 v := by
    rw [show (fun p => q13 (q15 (q13 (q15 (q13 (q14 v))))) p - a5 p) =
        q13 (fun p => q15 (q13 (q15 (q13 (q14 v)))) p - a4 p) by rw [q24]]
    calc q56 (q13 (fun p => q15 (q13 (q15 (q13 (q14 v)))) p - a4 p)) ≤
          Real.sqrt 8 * q56 (fun p => q15 (q13 (q15 (q13 (q14 v)))) p - a4 p) :=
            q89 (hv.q14.q13.q15.q13.q15.sub ha4)
      _ ≤ Real.sqrt 8 * ((24 / 8192) * q56 v) :=
          mul_le_mul_of_nonneg_left d4 (Real.sqrt_nonneg 8)
      _ = (24 * Real.sqrt 8 / 8192) * q56 v := by ring
  have d6 : q56 (fun p => q15 (q13 (q15 (q13 (q15 (q13 (q14 v)))))) p - a6 p) ≤
      (32 * Real.sqrt 8 / 8192) * q56 v := by
    have hsplit : (fun p => q15 (q13 (q15 (q13 (q15 (q13 (q14 v)))))) p - a6 p) =
        fun p => q15 (fun q => q13 (q15 (q13 (q15 (q13 (q14 v))))) q - a5 q) p + (q15 a5 p - q134 a5 p) := by
      ext p; simp only [q32]; ring
    rw [hsplit]
    have hA : q56 (q15 (fun q => q13 (q15 (q13 (q15 (q13 (q14 v))))) q - a5 q)) ≤
        (24 * Real.sqrt 8 / 8192) * q56 v :=
      le_trans (q101 (hv.q14.q13.q15.q13.q15.q13.sub ha5)) d5
    have hB : q56 (fun p => q15 a5 p - q134 a5 p) ≤ (8 * Real.sqrt 8 / 8192) * q56 v := by
      calc q56 (fun p => q15 a5 p - q134 a5 p) ≤ (1 / 8192) * q56 a5 :=
            q141 ha5 h3_68
        _ ≤ (1 / 8192) * (8 * Real.sqrt 8 * q56 v) := by linarith [hn5]
        _ = (8 * Real.sqrt 8 / 8192) * q56 v := by ring
    have := q76 (hv.q14.q13.q15.q13.q15.q13.sub ha5).q15 (ha5.q15.sub ha5.q134)
    linarith
  have d7 : q56 (fun p => q13 (q15 (q13 (q15 (q13 (q15 (q13 (q14 v))))))) p - a7 p) ≤ (256 / 8192) * q56 v := by
    rw [show (fun p => q13 (q15 (q13 (q15 (q13 (q15 (q13 (q14 v))))))) p - a7 p) =
        q13 (fun p => q15 (q13 (q15 (q13 (q15 (q13 (q14 v)))))) p - a6 p) by rw [q24]]
    calc q56 (q13 (fun p => q15 (q13 (q15 (q13 (q15 (q13 (q14 v)))))) p - a6 p)) ≤
          Real.sqrt 8 * q56 (fun p => q15 (q13 (q15 (q13 (q15 (q13 (q14 v)))))) p - a6 p) :=
            q89 (hv.q14.q13.q15.q13.q15.q13.q15.sub ha6)
      _ ≤ Real.sqrt 8 * ((32 * Real.sqrt 8 / 8192) * q56 v) :=
          mul_le_mul_of_nonneg_left d6 (Real.sqrt_nonneg 8)
      _ = 32 * (Real.sqrt 8 * Real.sqrt 8) / 8192 * q56 v := by ring
      _ = (256 / 8192) * q56 v := by rw [Real.mul_self_sqrt (by norm_num)]; norm_num
  have hsplit : (fun p => q18 v p - q135 v p) =
      fun p => q14 (fun q => q13 (q15 (q13 (q15 (q13 (q15 (q13 (q14 v))))))) q - a7 q) p +
        (q14 a7 p - q133 a7 p) := by
    ext p; rw [q34]; unfold q135; simp only [q28]; ring
  rw [hsplit]
  have hA : q56 (q14 (fun q => q13 (q15 (q13 (q15 (q13 (q15 (q13 (q14 v))))))) q - a7 q)) ≤
      (256 / 8192) * q56 v :=
    le_trans (q102 (hv.q14.q13.q15.q13.q15.q13.q15.q13.sub ha7)) d7
  have hB : q56 (fun p => q14 a7 p - q133 a7 p) ≤ (64 / 8192) * q56 v := by
    calc q56 (fun p => q14 a7 p - q133 a7 p) ≤ (1 / 8192) * q56 a7 :=
          q140 ha7 h4_68
      _ ≤ (1 / 8192) * (64 * q56 v) := by linarith [hn7]
      _ = (64 / 8192) * q56 v := by ring
  have hadd := q76 (hv.q14.q13.q15.q13.q15.q13.q15.q13.sub ha7).q14 (ha7.q14.sub ha7.q133)
  linarith

/-! ### 5. Fast `17 × 17` integer grid (`Vec17`) and certified core inequalities -/

private structure Vec17 (α : Type) where
  v0 : α
  v1 : α
  v2 : α
  v3 : α
  v4 : α
  v5 : α
  v6 : α
  v7 : α
  v8 : α
  v9 : α
  v10 : α
  v11 : α
  v12 : α
  v13 : α
  v14 : α
  v15 : α
  v16 : α

private abbrev q146 : Type := Vec17 (Vec17 ℤ)

private def q147 {α : Type} (f : ℤ → α) : Vec17 α :=
  ⟨f (-8), f (-7), f (-6), f (-5), f (-4), f (-3), f (-2), f (-1), f 0,
   f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8⟩

private def q148 {α : Type} [Inhabited α] (v : Vec17 α) (k : ℤ) : α :=
  match k with
  | -8 => v.v0 | -7 => v.v1 | -6 => v.v2 | -5 => v.v3 | -4 => v.v4
  | -3 => v.v5 | -2 => v.v6 | -1 => v.v7 | 0 => v.v8 | 1 => v.v9
  | 2 => v.v10 | 3 => v.v11 | 4 => v.v12 | 5 => v.v13 | 6 => v.v14
  | 7 => v.v15 | 8 => v.v16 | _ => default

private def q149 : Vec17 ℤ := q147 (fun _ => 0)

private instance : Inhabited (Vec17 ℤ) := ⟨q149⟩

private def q150 (g : q146) (p : ℤ × ℤ) : ℤ :=
  if -8 ≤ p.2 ∧ p.2 ≤ 8 then q148 (q148 g p.2) p.1 else 0

private def q151 {α β γ : Type} (f : α → β → γ) (a : Vec17 α) (b : Vec17 β) : Vec17 γ :=
  ⟨f a.v0 b.v0, f a.v1 b.v1, f a.v2 b.v2, f a.v3 b.v3, f a.v4 b.v4, f a.v5 b.v5,
   f a.v6 b.v6, f a.v7 b.v7, f a.v8 b.v8, f a.v9 b.v9, f a.v10 b.v10, f a.v11 b.v11,
   f a.v12 b.v12, f a.v13 b.v13, f a.v14 b.v14, f a.v15 b.v15, f a.v16 b.v16⟩

private def q152 (a b : Vec17 ℤ) : Vec17 ℤ := q151 (· + ·) a b
private def q153 (a b : Vec17 ℤ) : Vec17 ℤ := q151 (· - ·) a b
private def q154 (a b : Vec17 ℤ) : Vec17 ℤ := q151 (· * ·) a b
private def q155 (c : ℤ) (a : Vec17 ℤ) : Vec17 ℤ :=
  ⟨c * a.v0, c * a.v1, c * a.v2, c * a.v3, c * a.v4, c * a.v5, c * a.v6, c * a.v7, c * a.v8,
   c * a.v9, c * a.v10, c * a.v11, c * a.v12, c * a.v13, c * a.v14, c * a.v15, c * a.v16⟩

private def q156 (r : Vec17 ℤ) : Vec17 ℤ :=
  ⟨r.v1, r.v2 - r.v0, r.v3 - r.v1, r.v4 - r.v2, r.v5 - r.v3, r.v6 - r.v4, r.v7 - r.v5,
   r.v8 - r.v6, r.v9 - r.v7, r.v10 - r.v8, r.v11 - r.v9, r.v12 - r.v10, r.v13 - r.v11,
   r.v14 - r.v12, r.v15 - r.v13, r.v16 - r.v14, -r.v15⟩

private def q157 (g : q146) : q146 :=
  ⟨q153 (q156 g.v0) g.v1,
   q152 (q156 g.v1) (q153 g.v2 g.v0),
   q152 (q156 g.v2) (q153 g.v1 g.v3),
   q152 (q156 g.v3) (q153 g.v4 g.v2),
   q152 (q156 g.v4) (q153 g.v3 g.v5),
   q152 (q156 g.v5) (q153 g.v6 g.v4),
   q152 (q156 g.v6) (q153 g.v5 g.v7),
   q152 (q156 g.v7) (q153 g.v8 g.v6),
   q152 (q156 g.v8) (q153 g.v7 g.v9),
   q152 (q156 g.v9) (q153 g.v10 g.v8),
   q152 (q156 g.v10) (q153 g.v9 g.v11),
   q152 (q156 g.v11) (q153 g.v12 g.v10),
   q152 (q156 g.v12) (q153 g.v11 g.v13),
   q152 (q156 g.v13) (q153 g.v14 g.v12),
   q152 (q156 g.v14) (q153 g.v13 g.v15),
   q152 (q156 g.v15) (q153 g.v16 g.v14),
   q152 (q156 g.v16) g.v15⟩

private def q158 (a b : q146) : q146 := q151 q154 a b
private def q159 (a b : q146) : q146 := q151 q153 a b
private def q160 (c : ℤ) (a : q146) : q146 :=
  ⟨q155 c a.v0, q155 c a.v1, q155 c a.v2, q155 c a.v3, q155 c a.v4,
   q155 c a.v5, q155 c a.v6, q155 c a.v7, q155 c a.v8, q155 c a.v9,
   q155 c a.v10, q155 c a.v11, q155 c a.v12, q155 c a.v13, q155 c a.v14,
   q155 c a.v15, q155 c a.v16⟩

private def q161 (f : ℤ × ℤ → ℤ) : q146 :=
  q147 fun y => q147 fun x => f (x, y)

private def q162 : q146 := q161 q129
private def q163 : q146 := q161 q130

private def q164 (g : q146) : q146 :=
  q158 q162 (q157 (q158 q163 (q157 (q158 q163
    (q157 (q158 q163 (q157 (q158 q162 g))))))))

private def q165 (r : Vec17 ℤ) : ℤ :=
  r.v0 + r.v1 + r.v2 + r.v3 + r.v4 + r.v5 + r.v6 + r.v7 + r.v8 +
  r.v9 + r.v10 + r.v11 + r.v12 + r.v13 + r.v14 + r.v15 + r.v16

private def q166 (g : q146) : ℤ :=
  q165 g.v0 + q165 g.v1 + q165 g.v2 + q165 g.v3 + q165 g.v4 +
  q165 g.v5 + q165 g.v6 + q165 g.v7 + q165 g.v8 + q165 g.v9 +
  q165 g.v10 + q165 g.v11 + q165 g.v12 + q165 g.v13 + q165 g.v14 +
  q165 g.v15 + q165 g.v16

private def q167 (a b : q146) : ℤ := q166 (q158 a b)
private def q168 (a : q146) : ℤ := q167 a a

private lemma q169 {α : Type} [Inhabited α] (f : ℤ → α) (k : ℤ)
    (hk : -8 ≤ k ∧ k ≤ 8) : q148 (q147 f) k = f k := by
  rcases hk with ⟨hk1, hk2⟩
  interval_cases k <;> rfl

private lemma q170 {α : Type} [Inhabited α] (v : Vec17 α) (k : ℤ)
    (hk : k < -8 ∨ 8 < k) : q148 v k = default := by
  unfold q148
  split <;> first | omega | rfl

private lemma q171 {α β γ : Type} [Inhabited α] [Inhabited β] [Inhabited γ]
    (f : α → β → γ) (a : Vec17 α) (b : Vec17 β) (k : ℤ) (hk : -8 ≤ k ∧ k ≤ 8) :
    q148 (q151 f a b) k = f (q148 a k) (q148 b k) := by
  rcases hk with ⟨hk1, hk2⟩
  interval_cases k <;> rfl

private lemma q172 (c : ℤ) (a : Vec17 ℤ) (k : ℤ) :
    q148 (q155 c a) k = c * q148 a k := by
  by_cases hk : -8 ≤ k ∧ k ≤ 8
  · rcases hk with ⟨hk1, hk2⟩
    interval_cases k <;> rfl
  · have h : k < -8 ∨ 8 < k := by omega
    rw [q170 _ _ h, q170 _ _ h]; simp

private lemma q173 : (default : ℤ) = 0 := rfl
private lemma q174 {α : Type} [Inhabited α] (v : Vec17 α) : q148 v (-9) = default := rfl
private lemma q175 {α : Type} [Inhabited α] (v : Vec17 α) : q148 v (-8) = v.v0 := rfl
private lemma q176 {α : Type} [Inhabited α] (v : Vec17 α) : q148 v (-7) = v.v1 := rfl
private lemma q177 {α : Type} [Inhabited α] (v : Vec17 α) : q148 v (-6) = v.v2 := rfl
private lemma q178 {α : Type} [Inhabited α] (v : Vec17 α) : q148 v (-5) = v.v3 := rfl
private lemma q179 {α : Type} [Inhabited α] (v : Vec17 α) : q148 v (-4) = v.v4 := rfl
private lemma q180 {α : Type} [Inhabited α] (v : Vec17 α) : q148 v (-3) = v.v5 := rfl
private lemma q181 {α : Type} [Inhabited α] (v : Vec17 α) : q148 v (-2) = v.v6 := rfl
private lemma q182 {α : Type} [Inhabited α] (v : Vec17 α) : q148 v (-1) = v.v7 := rfl
private lemma q183  {α : Type} [Inhabited α] (v : Vec17 α) : q148 v 0 = v.v8 := rfl
private lemma q184  {α : Type} [Inhabited α] (v : Vec17 α) : q148 v 1 = v.v9 := rfl
private lemma q185  {α : Type} [Inhabited α] (v : Vec17 α) : q148 v 2 = v.v10 := rfl
private lemma q186  {α : Type} [Inhabited α] (v : Vec17 α) : q148 v 3 = v.v11 := rfl
private lemma q187  {α : Type} [Inhabited α] (v : Vec17 α) : q148 v 4 = v.v12 := rfl
private lemma q188  {α : Type} [Inhabited α] (v : Vec17 α) : q148 v 5 = v.v13 := rfl
private lemma q189  {α : Type} [Inhabited α] (v : Vec17 α) : q148 v 6 = v.v14 := rfl
private lemma q190  {α : Type} [Inhabited α] (v : Vec17 α) : q148 v 7 = v.v15 := rfl
private lemma q191  {α : Type} [Inhabited α] (v : Vec17 α) : q148 v 8 = v.v16 := rfl
private lemma q192  {α : Type} [Inhabited α] (v : Vec17 α) : q148 v 9 = default := rfl

private lemma q193 (r : Vec17 ℤ) (x : ℤ) (hx : -8 ≤ x ∧ x ≤ 8) :
    q148 (q156 r) x = q148 r (x + 1) - q148 r (x - 1) := by
  rcases hx with ⟨hx1, hx2⟩
  interval_cases x <;> norm_num <;>
    simp only [q156, q174, q175, q176, q177, q178, q179,
      q180, q181, q182, q183, q184, q185, q186, q187,
      q188, q189, q190, q191, q192, q173] <;>
    ring

private lemma q194 (f : ℤ × ℤ → ℤ) (p : ℤ × ℤ) (hp : p ∈ q48 8) :
    q150 (q161 f) p = f p := by
  rw [q49] at hp; norm_num at hp
  simp only [q150, q161, hp.2, and_self, ↓reduceIte]
  rw [q169 _ p.2 hp.2, q169 _ p.1 hp.1]

private lemma q195 (g : q146) (p : ℤ × ℤ) (hp : p ∉ q48 8) :
    q150 g p = 0 := by
  rw [q49] at hp
  unfold q150
  by_cases hy : -8 ≤ p.2 ∧ p.2 ≤ 8
  · rw [if_pos hy]
    have hx : p.1 < -8 ∨ 8 < p.1 := by omega
    exact q170 _ _ hx
  · rw [if_neg hy]

private lemma q196 (a b : q146) (p : ℤ × ℤ) :
    q150 (q158 a b) p = q150 a p * q150 b p := by
  by_cases hp : p ∈ q48 8
  · rw [q49] at hp; norm_num at hp
    simp only [q150, q158, hp.2, and_self, ↓reduceIte]
    rw [q171 _ a b p.2 hp.2]
    exact q171 _ _ _ p.1 hp.1
  · rw [q195 _ _ hp, q195 _ _ hp, zero_mul]

private lemma q197 (a b : q146) (p : ℤ × ℤ) :
    q150 (q159 a b) p = q150 a p - q150 b p := by
  by_cases hp : p ∈ q48 8
  · rw [q49] at hp; norm_num at hp
    simp only [q150, q159, hp.2, and_self, ↓reduceIte]
    rw [q171 _ a b p.2 hp.2]
    exact q171 _ _ _ p.1 hp.1
  · rw [q195 _ _ hp, q195 _ _ hp, q195 _ _ hp, sub_self]

private lemma q198 (c : ℤ) (a : q146) (p : ℤ × ℤ) :
    q150 (q160 c a) p = c * q150 a p := by
  by_cases hp : p ∈ q48 8
  · rw [q49] at hp; norm_num at hp
    have hrow : q148 (q160 c a) p.2 = q155 c (q148 a p.2) := by
      rcases p with ⟨x, y⟩; rcases hp with ⟨_, ⟨hy1, hy2⟩⟩; dsimp only at hy1 hy2 ⊢
      interval_cases y <;> rfl
    simp only [q150, hp.2, and_self, ↓reduceIte]
    rw [hrow, q172]
  · rw [q195 _ _ hp, q195 _ _ hp, mul_zero]

private lemma q199 (g : q146)
    (hbdr : ∀ p : ℤ × ℤ, p ∉ q48 7 → q150 g p = 0) (p : ℤ × ℤ) :
    (q150 (q157 g) p : ℝ) = q13 (fun q => (q150 g q : ℝ)) p := by
  by_cases hp : p ∈ q48 8
  · rw [q49] at hp; norm_num at hp
    rcases p with ⟨x, y⟩
    dsimp only at hp ⊢
    have hgx : ∀ r : Vec17 ℤ, ((q148 (q156 r) x : ℤ) : ℝ) =
        ((q148 r (x + 1) : ℤ) : ℝ) - ((q148 r (x - 1) : ℤ) : ℝ) := fun r => by
      exact_mod_cast q193 r x hp.1
    have hadd : ∀ r₁ r₂ : Vec17 ℤ, ((q148 (q152 r₁ r₂) x : ℤ) : ℝ) =
        ((q148 r₁ x : ℤ) : ℝ) + ((q148 r₂ x : ℤ) : ℝ) := fun r₁ r₂ => by
      exact_mod_cast q171 (· + ·) r₁ r₂ x hp.1
    have hsub : ∀ r₁ r₂ : Vec17 ℤ, ((q148 (q153 r₁ r₂) x : ℤ) : ℝ) =
        ((q148 r₁ x : ℤ) : ℝ) - ((q148 r₂ x : ℤ) : ℝ) := fun r₁ r₂ => by
      exact_mod_cast q171 (· - ·) r₁ r₂ x hp.1
    simp only [q150, q13, q11, q12, hp.2, and_self, ↓reduceIte]
    rcases hp with ⟨hx, ⟨hy1, hy2⟩⟩
    interval_cases y
    all_goals
      norm_num
      simp only [q157, q175, q176, q177, q178, q179,
        q180, q181, q182, q183, q184, q185, q186, q187,
        q188, q189, q190, q191, hadd, hsub, hgx]
      try ring
  · rw [q195 _ _ hp]
    rw [q49] at hp
    have h1 : q150 g (p.1 + 1, p.2) = 0 := hbdr _ (by rw [q49]; omega)
    have h2 : q150 g (p.1 - 1, p.2) = 0 := hbdr _ (by rw [q49]; omega)
    have h3 : q150 g (p.1, p.2 + 1) = 0 := hbdr _ (by rw [q49]; omega)
    have h4 : q150 g (p.1, p.2 - 1) = 0 := hbdr _ (by rw [q49]; omega)
    simp [q13, q11, q12, h1, h2, h3, h4]

private lemma q200 {N : ℕ} (g : q146) (hN : ∀ p, p ∉ q48 N → q150 g p = 0) :
    q50 N (fun p => (q150 g p : ℝ)) := by
  intro p hp; simp [hN p hp]

private lemma q201 (g : q146)
    (hg : ∀ p : ℤ × ℤ, p ∉ q48 4 → q150 g p = 0) :
    (fun p => (q150 (q164 g) p : ℝ)) =
      fun p => (4096 : ℝ) ^ 5 * q135 (fun q => (q150 g q : ℝ)) p := by
  have hmS : ∀ a : q146, (fun p => (q150 (q158 q162 a) p : ℝ)) =
      fun p => (4096 : ℝ) * q133 (fun q => (q150 a q : ℝ)) p := by
    intro a; ext p
    rw [q196]
    by_cases hp : p ∈ q48 8
    · rw [q162, q194 _ p hp]; unfold q133; push_cast; ring
    · unfold q133; simp [q195 a p hp]
  have hmT : ∀ a : q146, (fun p => (q150 (q158 q163 a) p : ℝ)) =
      fun p => (4096 : ℝ) * q134 (fun q => (q150 a q : ℝ)) p := by
    intro a; ext p
    rw [q196]
    by_cases hp : p ∈ q48 8
    · rw [q163, q194 _ p hp]; unfold q134; push_cast; ring
    · unfold q134; simp [q195 a p hp]
  have hSuppMul : ∀ {N : ℕ} (m a : q146), (∀ p, p ∉ q48 N → q150 a p = 0) →
      ∀ p, p ∉ q48 N → q150 (q158 m a) p = 0 := fun m a ha p hp => by
    rw [q196, ha p hp, mul_zero]
  have hSuppL : ∀ {N : ℕ} (a : q146), N ≤ 7 → (∀ p, p ∉ q48 N → q150 a p = 0) →
      ∀ p, p ∉ q48 (N + 1) → q150 (q157 a) p = 0 := by
    intro N a hN ha p hp
    have hbdr : ∀ q, q ∉ q48 7 → q150 a q = 0 := fun q hq =>
      ha q (fun hqN => hq (by rw [q49] at hqN ⊢; omega))
    have hreal := q199 a hbdr p
    have hzero : q13 (fun q => (q150 a q : ℝ)) p = 0 :=
      (q200 a ha).q13 p hp
    rw [hzero] at hreal
    exact_mod_cast hreal
  set g0 := q158 q162 g
  have h0 : ∀ p, p ∉ q48 4 → q150 g0 p = 0 := hSuppMul q162 g hg
  set g1 := q157 g0
  have h1 : ∀ p, p ∉ q48 5 → q150 g1 p = 0 := hSuppL g0 (by omega) h0
  set g2 := q158 q163 g1
  have h2 : ∀ p, p ∉ q48 5 → q150 g2 p = 0 := hSuppMul q163 g1 h1
  set g3 := q157 g2
  have h3 : ∀ p, p ∉ q48 6 → q150 g3 p = 0 := hSuppL g2 (by omega) h2
  set g4 := q158 q163 g3
  have h4 : ∀ p, p ∉ q48 6 → q150 g4 p = 0 := hSuppMul q163 g3 h3
  set g5 := q157 g4
  have h5 : ∀ p, p ∉ q48 7 → q150 g5 p = 0 := hSuppL g4 (by omega) h4
  set g6 := q158 q163 g5
  have h6 : ∀ p, p ∉ q48 7 → q150 g6 p = 0 := hSuppMul q163 g5 h5
  set g7 := q157 g6
  have e0 : (fun p => (q150 g0 p : ℝ)) =
      fun p => 4096 * q133 (fun q => (q150 g q : ℝ)) p := hmS g
  have e1 : (fun p => (q150 g1 p : ℝ)) =
      fun p => 4096 * q13 (q133 (fun q => (q150 g q : ℝ))) p := by
    ext p
    change (q150 (q157 g0) p : ℝ) = _
    rw [q199 g0 (fun q hq => h0 q (fun hq4 => hq (by rw [q49] at hq4 ⊢; omega))),
      e0, q25]
  have e2 : (fun p => (q150 g2 p : ℝ)) =
      fun p => 4096 ^ 2 * q134 (q13 (q133 (fun q => (q150 g q : ℝ)))) p := by
    ext p
    change (q150 (q158 q163 g1) p : ℝ) = _
    rw [congrFun (hmT g1) p, e1]
    dsimp only [q134]; ring
  have e3 : (fun p => (q150 g3 p : ℝ)) =
      fun p => 4096 ^ 2 * q13 (q134 (q13 (q133 (fun q => (q150 g q : ℝ))))) p := by
    ext p
    change (q150 (q157 g2) p : ℝ) = _
    rw [q199 g2 (fun q hq => h2 q (fun hq5 => hq (by rw [q49] at hq5 ⊢; omega))),
      e2, q25]
  have e4 : (fun p => (q150 g4 p : ℝ)) =
      fun p => 4096 ^ 3 * q134 (q13 (q134 (q13 (q133 (fun q => (q150 g q : ℝ)))))) p := by
    ext p
    change (q150 (q158 q163 g3) p : ℝ) = _
    rw [congrFun (hmT g3) p, e3]
    dsimp only [q134]; ring
  have e5 : (fun p => (q150 g5 p : ℝ)) =
      fun p => 4096 ^ 3 * q13 (q134 (q13 (q134 (q13 (q133 (fun q => (q150 g q : ℝ))))))) p := by
    ext p
    change (q150 (q157 g4) p : ℝ) = _
    rw [q199 g4 (fun q hq => h4 q (fun hq6 => hq (by rw [q49] at hq6 ⊢; omega))),
      e4, q25]
  have e6 : (fun p => (q150 g6 p : ℝ)) =
      fun p => 4096 ^ 4 * q134 (q13 (q134 (q13 (q134 (q13 (q133
        (fun q => (q150 g q : ℝ)))))))) p := by
    ext p
    change (q150 (q158 q163 g5) p : ℝ) = _
    rw [congrFun (hmT g5) p, e5]
    dsimp only [q134]; ring
  have e7 : (fun p => (q150 g7 p : ℝ)) =
      fun p => 4096 ^ 4 * q13 (q134 (q13 (q134 (q13 (q134 (q13 (q133
        (fun q => (q150 g q : ℝ))))))))) p := by
    ext p
    change (q150 (q157 g6) p : ℝ) = _
    rw [q199 g6 h6, e6, q25]
  ext p
  change (q150 (q158 q162 g7) p : ℝ) = _
  rw [congrFun (hmS g7) p, e7]
  dsimp only [q135, q133]
  ring

private lemma q202 :
    Finset.Icc (-8 : ℤ) 8 = {-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8} := by
  decide

private lemma q203 (f : ℤ → ℤ) :
    ∑ x ∈ Finset.Icc (-8 : ℤ) 8, f x =
      f (-8) + f (-7) + f (-6) + f (-5) + f (-4) + f (-3) + f (-2) + f (-1) +
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  rw [q202]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  ring

private lemma q204 (r : Vec17 ℤ) :
    q165 r = ∑ x ∈ Finset.Icc (-8 : ℤ) 8, q148 r x := by
  rw [q203]
  simp only [q175, q176, q177, q178, q179, q180, q181,
    q182, q183, q184, q185, q186, q187, q188, q189, q190,
    q191, q165]

private lemma q205 (g : q146) :
    q166 g = ∑ p ∈ q48 8, q150 g p := by
  unfold q48
  rw [Finset.sum_product_right]
  change q166 g = ∑ y ∈ Finset.Icc (-8 : ℤ) 8, ∑ x ∈ Finset.Icc (-8 : ℤ) 8, q150 g (x, y)
  have hy : ∀ y ∈ Finset.Icc (-8 : ℤ) 8,
      (∑ x ∈ Finset.Icc (-8 : ℤ) 8, q150 g (x, y)) = q165 (q148 g y) := by
    intro y hy
    rw [Finset.mem_Icc] at hy
    rw [q204]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [q150, hy]
  rw [Finset.sum_congr rfl hy, q203]
  simp only [q175, q176, q177, q178, q179, q180, q181,
    q182, q183, q184, q185, q186, q187, q188, q189, q190,
    q191, q166]

private lemma q206 (a b : q146) :
    (q167 a b : ℝ) = q54 (fun p => (q150 a p : ℝ)) (fun p => (q150 b p : ℝ)) := by
  have ha : q50 8 (fun p => (q150 a p : ℝ)) := fun p hp => by simp [q195 a p hp]
  rw [q57 ha]
  unfold q167
  rw [q205]
  push_cast
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [q196]; push_cast; rfl

private lemma q207 (a : q146) :
    (q168 a : ℝ) = q55 (fun p => (q150 a p : ℝ)) := by
  rw [← q60, ← q206]; rfl

-- The 6 core `D₄` orbits (x² + y² < 25) and the 3-orbit reference vector `W`:
private def q208 (j : Fin 6) (p : ℤ × ℤ) : ℤ :=
  match j.1 with
  | 0 => if p = (0, 0) then 1 else 0
  | 1 => if p = (2, 0) ∨ p = (-2, 0) ∨ p = (0, 2) ∨ p = (0, -2) then 1 else 0
  | 2 => if p = (2, 2) ∨ p = (-2, 2) ∨ p = (2, -2) ∨ p = (-2, -2) then 1 else 0
  | 3 =>
      if p = (3, 1) ∨ p = (-1, 3) ∨ p = (-3, -1) ∨ p = (1, -3) then 1
      else if p = (-3, 1) ∨ p = (1, 3) ∨ p = (3, -1) ∨ p = (-1, -3) then -1
      else 0
  | 4 => if p = (4, 0) ∨ p = (-4, 0) ∨ p = (0, 4) ∨ p = (0, -4) then 1 else 0
  | _ =>
      if p = (4, 2) ∨ p = (-2, 4) ∨ p = (-4, -2) ∨ p = (2, -4) ∨
         p = (-4, 2) ∨ p = (2, 4) ∨ p = (4, -2) ∨ p = (-2, -4) then 1 else 0

private def q209 (j : Fin 6) : q146 := q161 (q208 j)

private def q210 (p : ℤ × ℤ) : ℤ :=
  42 * q208 0 p - 7 * q208 1 p + 3 * q208 2 p

private def q211 : q146 := q161 q210

private def q212 (j : Fin 6) : q146 :=
  q159 (q160 1996 (q209 j)) (q160 (q167 q211 (q209 j)) q211)

private lemma q213 : q168 q211 = 1996 := by decide

private lemma q214 :
    100 * q167 q211 (q164 q211) ≤ -175 * 1996 * (4096 : ℤ) ^ 5 := by
  decide

private lemma q215 :
    10000 * (1996 * q168 (q164 q211) - (q167 q211 (q164 q211)) ^ 2) ≤
      49 ^ 2 * 1996 ^ 2 * (4096 : ℤ) ^ 10 := by
  decide

private def q216 (j : Fin 6) : ℤ :=
  let Y := q164 (q212 j)
  1996 * q168 Y - (q167 q211 Y) ^ 2

set_option maxRecDepth 200000 in
private lemma q217 :
    q216 0 = 8902616435657794990679872177322507312488576 := by decide

set_option maxRecDepth 200000 in
private lemma q218 :
    q216 1 = 163833935212954576455563673917090874592473600 := by decide

set_option maxRecDepth 200000 in
private lemma q219 :
    q216 2 = 332133787398080001941393305716712496102524928 := by decide

set_option maxRecDepth 200000 in
private lemma q220 :
    q216 3 = 656033725445761111933076708631140282333429760 := by decide

set_option maxRecDepth 200000 in
private lemma q221 :
    q216 4 = 181651149541919374808468488826869069774061568 := by decide

set_option maxRecDepth 200000 in
private lemma q222 :
    q216 5 = 190892498718610022700663247546935115103966208 := by decide

private lemma q223 :
    10000 * (8 * q216 0 + 2 * q216 1 + 2 * q216 2 +
        q216 3 + 2 * q216 4 + q216 5) ≤
      17 ^ 2 * 8 * 1996 ^ 3 * (4096 : ℤ) ^ 10 := by
  rw [q217, q218, q219, q220, q221, q222]
  norm_num

/-! ### 6. Core + tail operator bound, cone invariance, and final proof -/

private noncomputable def q224 (p : ℤ × ℤ) : ℝ := (q150 q211 p : ℝ)
private noncomputable def q225 (j : Fin 6) (p : ℤ × ℤ) : ℝ := (q150 (q209 j) p : ℝ)

private lemma q226 (p : ℤ × ℤ) (hp : p ∉ q48 4) : q150 q211 p = 0 := by
  by_cases h8 : p ∈ q48 8
  · rw [q211, q194 _ p h8]
    rw [q49] at hp
    unfold q210 q208
    have h0 : p ≠ (0, 0) := by rintro rfl; apply hp; omega
    have h1 : ¬ (p = (2, 0) ∨ p = (-2, 0) ∨ p = (0, 2) ∨ p = (0, -2)) := by
      rintro (rfl | rfl | rfl | rfl) <;> apply hp <;> omega
    have h2 : ¬ (p = (2, 2) ∨ p = (-2, 2) ∨ p = (2, -2) ∨ p = (-2, -2)) := by
      rintro (rfl | rfl | rfl | rfl) <;> apply hp <;> omega
    simp [h0, h1, h2]
  · exact q195 _ _ h8

private lemma q227 (j : Fin 6) (p : ℤ × ℤ) (hp : p ∉ q48 4) :
    q150 (q209 j) p = 0 := by
  by_cases h8 : p ∈ q48 8
  · rw [q209, q194 _ p h8]
    rw [q49] at hp
    fin_cases j <;> simp only [q208]
    · split_ifs with h
      · exfalso; apply hp; subst h; omega
      · rfl
    · split_ifs with h
      · exfalso; apply hp; rcases h with rfl | rfl | rfl | rfl <;> omega
      · rfl
    · split_ifs with h
      · exfalso; apply hp; rcases h with rfl | rfl | rfl | rfl <;> omega
      · rfl
    · split_ifs with h1 h2
      · exfalso; apply hp; rcases h1 with rfl | rfl | rfl | rfl <;> omega
      · exfalso; apply hp; rcases h2 with rfl | rfl | rfl | rfl <;> omega
      · rfl
    · split_ifs with h
      · exfalso; apply hp; rcases h with rfl | rfl | rfl | rfl <;> omega
      · rfl
    · split_ifs with h
      · exfalso; apply hp
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      · rfl
  · exact q195 _ _ h8

private lemma q228 (j : Fin 6) (p : ℤ × ℤ) (hp : p ∉ q48 4) :
    q150 (q212 j) p = 0 := by
  unfold q212
  rw [q197, q198, q198, q227 j p hp, q226 p hp]
  ring

private lemma q229 : q50 4 q224 := q200 q211 q226

private lemma q230 (j : Fin 6) : q50 4 (q225 j) :=
  q200 (q209 j) (q227 j)

private lemma q231 : q51 q224 := ⟨4, q229⟩

private lemma q232 (j : Fin 6) : q51 (q225 j) :=
  ⟨4, q230 j⟩

private lemma q233 (p : ℤ × ℤ) (hp : 25 ≤ p.1 ^ 2 + p.2 ^ 2) : q224 p = 0 := by
  by_cases h4 : p ∈ q48 4
  · have h8 : p ∈ q48 8 := by rw [q49] at h4 ⊢; omega
    unfold q224 q211
    rw [q194 _ p h8]
    unfold q210 q208
    have h0 : p ≠ (0, 0) := by rintro rfl; norm_num at hp
    have h1 : ¬ (p = (2, 0) ∨ p = (-2, 0) ∨ p = (0, 2) ∨ p = (0, -2)) := by
      rintro (rfl | rfl | rfl | rfl) <;> norm_num at hp
    have h2 : ¬ (p = (2, 2) ∨ p = (-2, 2) ∨ p = (2, -2) ∨ p = (-2, -2)) := by
      rintro (rfl | rfl | rfl | rfl) <;> norm_num at hp
    simp [h0, h1, h2]
  · simp [q224, q226 p h4]

private lemma q234 : q16 q224 = q224 := by
  ext p
  unfold q16
  by_cases h4 : p ∈ q48 4
  · have h8 : p ∈ q48 8 := by rw [q49] at h4 ⊢; omega
    unfold q224 q211
    rw [q194 _ p h8]
    by_cases hy : Even p.2
    · simp [hy]
    · simp only [hy, ↓reduceIte]
      unfold q210 q208
      have h0 : p ≠ (0, 0) := by rintro rfl; exact hy (by decide)
      have h1 : ¬ (p = (2, 0) ∨ p = (-2, 0) ∨ p = (0, 2) ∨ p = (0, -2)) := by
        rintro (rfl | rfl | rfl | rfl) <;> exact hy (by decide)
      have h2 : ¬ (p = (2, 2) ∨ p = (-2, 2) ∨ p = (2, -2) ∨ p = (-2, -2)) := by
        rintro (rfl | rfl | rfl | rfl) <;> exact hy (by decide)
      simp [h0, h1, h2]
  · simp [q224, q226 p h4]

private lemma q235 : q55 q224 = 1996 := by
  unfold q224
  rw [← q207, q213]
  norm_num

private lemma q236 : q56 q224 = Real.sqrt 1996 := by
  unfold q56; rw [q235]

private noncomputable def q237 (v : ℤ × ℤ → ℝ) (p : ℤ × ℤ) : ℝ :=
  v p - (q54 q224 v / 1996) * q224 p

private lemma q51.q237 {v : ℤ × ℤ → ℝ} (hv : q51 v) : q51 (q237 v) :=
  hv.sub (q231.smul _)

private lemma q238 {v : ℤ × ℤ → ℝ} (_hv : q51 v) :
    q54 q224 (q237 v) = 0 := by
  unfold q237
  rw [q68 q231, q70 _ q231, q60, q235]
  ring

private lemma q239 {v : ℤ × ℤ → ℝ} (hv : q51 v) :
    q55 (q237 v) = q55 v - (q54 q224 v) ^ 2 / 1996 := by
  unfold q237
  rw [q72 hv (q231.smul _), q70 _ hv, q61 v q224,
    q73 _ q231, q235]
  ring

private lemma q240 {v : ℤ × ℤ → ℝ} (hv : q51 v) :
    q56 (q237 v) ≤ q56 v := by
  unfold q56
  apply Real.sqrt_le_sqrt
  rw [q239 hv]
  have : 0 ≤ (q54 q224 v) ^ 2 / 1996 := by positivity
  linarith

private lemma q241 {u v : ℤ × ℤ → ℝ} (_hu : q51 u) (_hv : q51 v) :
    q237 (fun p => u p + v p) = fun p => q237 u p + q237 v p := by
  ext p; unfold q237; rw [q66 q231]; ring

private lemma q242 {u v : ℤ × ℤ → ℝ} (_hu : q51 u) (_hv : q51 v) :
    q237 (fun p => u p - v p) = fun p => q237 u p - q237 v p := by
  ext p; unfold q237; rw [q68 q231]; ring

private lemma q243 (c : ℝ) {v : ℤ × ℤ → ℝ} (_hv : q51 v) :
    q237 (fun p => c * v p) = fun p => c * q237 v p := by
  ext p; unfold q237; rw [q70 c q231]; ring

private lemma q244 : q54 q224 (q18 q224) / 1996 ≤ -(171 / 100 : ℝ) := by
  have hgrid : q54 q224 (q135 q224) ≤ -(175 / 100 : ℝ) * 1996 := by
    have h1 := q201 q211 q226
    have hip : (q167 q211 (q164 q211) : ℝ) = (4096 : ℝ) ^ 5 * q54 q224 (q135 q224) := by
      rw [q206, h1]
      change q54 q224 (fun p => (4096 : ℝ) ^ 5 * q135 q224 p) = _
      rw [q70 _ q231]
    have hcert : 100 * (q167 q211 (q164 q211) : ℝ) ≤ -175 * 1996 * (4096 : ℝ) ^ 5 := by
      exact_mod_cast q214
    rw [hip] at hcert
    have hpos : (0 : ℝ) < (4096 : ℝ) ^ 5 := by positivity
    nlinarith
  have herr : |q54 q224 (fun p => q18 q224 p - q135 q224 p)| ≤ (160 / 4096 : ℝ) * 1996 := by
    calc
      |q54 q224 (fun p => q18 q224 p - q135 q224 p)|
          ≤ q56 q224 * q56 (fun p => q18 q224 p - q135 q224 p) :=
            q75 q231 (q231.q18.sub q231.q135)
      _ ≤ q56 q224 * ((160 / 4096 : ℝ) * q56 q224) :=
            mul_le_mul_of_nonneg_left (q145 q233) (q63 q224)
      _ = (160 / 4096 : ℝ) * q55 q224 := by
            rw [show q56 q224 * ((160 / 4096 : ℝ) * q56 q224) =
              (160 / 4096 : ℝ) * (q56 q224) ^ 2 by ring, q64 q231]
      _ = (160 / 4096 : ℝ) * 1996 := by rw [q235]
  have hdiff : q54 q224 (q18 q224) - q54 q224 (q135 q224) =
      q54 q224 (fun p => q18 q224 p - q135 q224 p) :=
    (q68 q231).symm
  have hle := (abs_le.mp herr).2
  linarith

private lemma q245 : q56 (q237 (q18 q224)) ≤ (53 / 100 : ℝ) * q56 q224 := by
  have happrox : q56 (q237 (q135 q224)) ≤ (49 / 100 : ℝ) * q56 q224 := by
    have h1 := q201 q211 q226
    have hip : (q167 q211 (q164 q211) : ℝ) = (4096 : ℝ) ^ 5 * q54 q224 (q135 q224) := by
      rw [q206, h1]
      change q54 q224 (fun p => (4096 : ℝ) ^ 5 * q135 q224 p) = _
      rw [q70 _ q231]
    have hnsq : (q168 (q164 q211) : ℝ) = (4096 : ℝ) ^ 10 * q55 (q135 q224) := by
      rw [q207, h1]
      change q55 (fun p => (4096 : ℝ) ^ 5 * q135 q224 p) = _
      rw [q73 _ q231.q135]; ring
    have hcert : 10000 * (1996 * (q168 (q164 q211) : ℝ) -
        (q167 q211 (q164 q211) : ℝ) ^ 2) ≤ 49 ^ 2 * 1996 ^ 2 * (4096 : ℝ) ^ 10 := by
      exact_mod_cast q215
    rw [hip, hnsq] at hcert
    have hpos : (0 : ℝ) < (4096 : ℝ) ^ 10 := by positivity
    have hsq : q55 (q237 (q135 q224)) ≤ ((49 / 100 : ℝ) * q56 q224) ^ 2 := by
      rw [q239 q231.q135, mul_pow, q64 q231, q235]
      have hdiv : 1996 * q55 (q135 q224) - (q54 q224 (q135 q224)) ^ 2 ≤
          49 ^ 2 / 10000 * 1996 ^ 2 := by
        nlinarith [show (4096 : ℝ) ^ 10 = ((4096 : ℝ) ^ 5) ^ 2 by ring]
      linarith
    have hsq' : (q56 (q237 (q135 q224))) ^ 2 ≤ ((49 / 100 : ℝ) * q56 q224) ^ 2 := by
      rw [q64 q231.q135.q237]; exact hsq
    nlinarith [q63 (q237 (q135 q224)), q63 q224]
  have hsplit : q237 (q18 q224) =
      fun p => q237 (q135 q224) p + q237 (fun q => q18 q224 q - q135 q224 q) p := by
    rw [← q241 q231.q135 (q231.q18.sub q231.q135)]
    congr 1; ext p; ring
  rw [hsplit]
  calc
    q56 (fun p => q237 (q135 q224) p + q237 (fun q => q18 q224 q - q135 q224 q) p)
        ≤ q56 (q237 (q135 q224)) + q56 (q237 (fun q => q18 q224 q - q135 q224 q)) :=
          q76 q231.q135.q237 (q231.q18.sub q231.q135).q237
    _ ≤ (49 / 100 : ℝ) * q56 q224 + q56 (fun q => q18 q224 q - q135 q224 q) :=
          add_le_add happrox (q240 (q231.q18.sub q231.q135))
    _ ≤ (49 / 100 : ℝ) * q56 q224 + (160 / 4096 : ℝ) * q56 q224 :=
          add_le_add le_rfl (q145 q233)
    _ ≤ (53 / 100 : ℝ) * q56 q224 := by linarith [q63 q224]

private lemma q246 {r : ℤ × ℤ → ℝ} (hr : q51 r) (horth : q54 q224 r = 0) :
    |q54 q224 (q18 r)| ≤ (53 / 100 : ℝ) * q56 q224 * q56 r := by
  have hadj : q54 q224 (q18 r) = q54 (q16 (q18 q224)) r := by
    rw [q98 q231 hr, q234]
  have hproj : q54 (q16 (q18 q224)) r = q54 (q16 (q237 (q18 q224))) r := by
    have hQ : q16 (q237 (q18 q224)) = fun p => q16 (q18 q224) p - (q54 q224 (q18 q224) / 1996) * q224 p := by
      ext p
      have hqw := congrFun q234 p
      unfold q237 q16 at hqw ⊢
      dsimp only at hqw ⊢
      split_ifs at hqw ⊢
      · ring
      · have hw0 : q224 p = 0 := by linarith
        simp [hw0]
    rw [hQ, q67 hr, q69 _ hr, horth, mul_zero, sub_zero]
  rw [hadj, hproj]
  calc
    |q54 (q16 (q237 (q18 q224))) r| ≤ q56 (q16 (q237 (q18 q224))) * q56 r :=
      q75 q231.q18.q237.q16 hr
    _ = q56 (q237 (q18 q224)) * q56 r := by rw [q100]
    _ ≤ ((53 / 100 : ℝ) * q56 q224) * q56 r :=
      mul_le_mul_of_nonneg_right q245 (q63 r)

-- Orbit decomposition on `x² + y² < 25` for `q106 v`:
private def q247 (j : Fin 6) : ℤ × ℤ :=
  match j.1 with
  | 0 => (0, 0) | 1 => (2, 0) | 2 => (2, 2) | 3 => (3, 1) | 4 => (4, 0) | _ => (4, 2)

private def q248 (j : Fin 6) : ℝ :=
  match j.1 with | 0 => 1 | 1 => 4 | 2 => 4 | 3 => 8 | 4 => 4 | _ => 8

private def q249 (v : ℤ × ℤ → ℝ) (p : ℤ × ℤ) : ℝ :=
  if p.1 ^ 2 + p.2 ^ 2 < 25 then v p else 0

private def q250 (p : ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ :=
  (q208 0 p, q208 1 p, q208 2 p, q208 3 p, q208 4 p, q208 5 p)

private lemma q251 : q250 (0, 0) = (1, 0, 0, 0, 0, 0) := rfl

private lemma q252 : ∀ p ∈ ([(2, 0), (-2, 0), (0, 2), (0, -2)] : List (ℤ × ℤ)),
    q250 p = (0, 1, 0, 0, 0, 0) := by
  intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> rfl

private lemma q253 : ∀ p ∈ ([(2, 2), (-2, 2), (2, -2), (-2, -2)] : List (ℤ × ℤ)),
    q250 p = (0, 0, 1, 0, 0, 0) := by
  intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> rfl

private lemma q254 : ∀ p ∈ ([(3, 1), (-1, 3), (-3, -1), (1, -3)] : List (ℤ × ℤ)),
    q250 p = (0, 0, 0, 1, 0, 0) := by
  intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> rfl

private lemma q255 : ∀ p ∈ ([(-3, 1), (1, 3), (3, -1), (-1, -3)] : List (ℤ × ℤ)),
    q250 p = (0, 0, 0, -1, 0, 0) := by
  intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> rfl

private lemma q256 : ∀ p ∈ ([(4, 0), (-4, 0), (0, 4), (0, -4)] : List (ℤ × ℤ)),
    q250 p = (0, 0, 0, 0, 1, 0) := by
  intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> rfl

private lemma q257 :
    ∀ p ∈ ([(4, 2), (-2, 4), (-4, -2), (2, -4), (-4, 2), (2, 4), (4, -2), (-2, -4)] : List (ℤ × ℤ)),
      q250 p = (0, 0, 0, 0, 0, 1) := by
  intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private lemma q258 :
    ∀ p ∈ ([(1, 1), (-1, 1), (1, -1), (-1, -1), (3, 3), (-3, 3), (3, -3), (-3, -3)] : List (ℤ × ℤ)),
      q250 p = (0, 0, 0, 0, 0, 0) := by
  intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private lemma q259 (j : Fin 6) (x y : ℤ) (h : ¬ Even (x + y)) :
    q208 j (x, y) = 0 := by
  fin_cases j
  · simp only [q208]
    split_ifs with h1
    · exfalso; rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; exact h (Int.even_iff.mpr (by omega))
    · rfl
  · simp only [q208]
    split_ifs with h1
    · exfalso; rcases h1 with h1 | h1 | h1 | h1 <;>
        (rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; exact h (Int.even_iff.mpr (by omega)))
    · rfl
  · simp only [q208]
    split_ifs with h1
    · exfalso; rcases h1 with h1 | h1 | h1 | h1 <;>
        (rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; exact h (Int.even_iff.mpr (by omega)))
    · rfl
  · simp only [q208]
    split_ifs with h1 h2
    · exfalso; rcases h1 with h1 | h1 | h1 | h1 <;>
        (rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; exact h (Int.even_iff.mpr (by omega)))
    · exfalso; rcases h2 with h2 | h2 | h2 | h2 <;>
        (rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; exact h (Int.even_iff.mpr (by omega)))
    · rfl
  · simp only [q208]
    split_ifs with h1
    · exfalso; rcases h1 with h1 | h1 | h1 | h1 <;>
        (rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; exact h (Int.even_iff.mpr (by omega)))
    · rfl
  · simp only [q208]
    split_ifs with h1
    · exfalso; rcases h1 with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;>
        (rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; exact h (Int.even_iff.mpr (by omega)))
    · rfl

private lemma q260 (p : ℤ × ℤ) (h : p.1 ^ 2 + p.2 ^ 2 < 25) (he : Even (p.1 + p.2)) :
    p = (0, 0) ∨
    p ∈ ([(2, 0), (-2, 0), (0, 2), (0, -2)] : List (ℤ × ℤ)) ∨
    p ∈ ([(2, 2), (-2, 2), (2, -2), (-2, -2)] : List (ℤ × ℤ)) ∨
    p ∈ ([(3, 1), (-1, 3), (-3, -1), (1, -3)] : List (ℤ × ℤ)) ∨
    p ∈ ([(-3, 1), (1, 3), (3, -1), (-1, -3)] : List (ℤ × ℤ)) ∨
    p ∈ ([(4, 0), (-4, 0), (0, 4), (0, -4)] : List (ℤ × ℤ)) ∨
    p ∈ ([(4, 2), (-2, 4), (-4, -2), (2, -4), (-4, 2), (2, 4), (4, -2), (-2, -4)] : List (ℤ × ℤ)) ∨
    p ∈ ([(1, 1), (-1, 1), (1, -1), (-1, -1), (3, 3), (-3, 3), (3, -3), (-3, -3)] : List (ℤ × ℤ)) := by
  rcases p with ⟨x, y⟩
  dsimp only at h he
  obtain ⟨k, hk⟩ := he
  have ⟨_, hx, hy⟩ := q142 x y h
  rw [abs_le] at hx hy
  have hxs : x = -4 ∨ x = -3 ∨ x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
  have hys : y = -4 ∨ y = -3 ∨ y = -2 ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 := by omega
  rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hys with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first | (simp; done) | (exfalso; omega)

private lemma q261 {v : ℤ × ℤ → ℝ} (hv : q106 v) (p : ℤ × ℤ) :
    q249 v p = ∑ j : Fin 6, v (q247 j) * q225 j p := by
  obtain ⟨hpar, hR, hK, hJ⟩ := hv
  have hdiag : ∀ a : ℤ, ¬ Even a → v (a, a) = 0 ∧ v (-a, a) = 0 ∧ v (a, -a) = 0 ∧ v (-a, -a) = 0 := by
    intro a ha
    have h1 : v (-a, a) = v (a, a) := hR a a
    have h2 : v (-a, a) = -v (a, a) := by simpa [ha] using hK a a
    have haa : v (a, a) = 0 := by linarith
    have hma : v (-a, a) = 0 := by linarith
    have ham : v (a, -a) = 0 := by have := hJ a a; simp [ha, haa] at this; exact this
    have hmm : v (-a, -a) = 0 := by have := hR (-a) a; simpa [hma] using this
    exact ⟨haa, hma, ham, hmm⟩
  by_cases hp : p.1 ^ 2 + p.2 ^ 2 < 25
  · have ⟨_, hx, hy⟩ := q142 p.1 p.2 hp
    rw [abs_le] at hx hy
    have h8 : p ∈ q48 8 := by rw [q49]; omega
    simp only [q249, hp, ↓reduceIte, q225, q209, q194 _ p h8]
    rw [Fin.sum_univ_six]
    simp only [q247]
    -- Helper identities from D4 symmetries for the 6 orbits
    have o1_a : v (-2, 0) = v (2, 0) := by simpa using hK 2 0
    have o1_b : v (0, 2) = v (2, 0) := by simpa using hR 2 0
    have o1_c : v (0, -2) = v (2, 0) := by
      have := hR (-2) 0; simpa [o1_a] using this
    have o2_a : v (-2, 2) = v (2, 2) := hR 2 2
    have o2_b : v (-2, -2) = v (2, 2) := by rw [← o2_a]; exact hR (-2) 2
    have o2_c : v (2, -2) = v (2, 2) := by
      have := hJ 2 2; simpa using this
    have o3_a : v (-1, 3) = v (3, 1) := hR 3 1
    have o3_b : v (-3, -1) = v (3, 1) := by rw [← o3_a]; exact hR (-1) 3
    have o3_c : v (1, -3) = v (3, 1) := by
      have := hR (-3) (-1); simpa [o3_b] using this
    have o3_d : v (-3, 1) = -v (3, 1) := by
      have := hK 3 1; simp [show ¬ Even (1 : ℤ) by decide] at this; exact this
    have o3_e : v (1, 3) = -v (3, 1) := by
      have := hK (-1) 3; simp [show ¬ Even (3 : ℤ) by decide, o3_a] at this; exact this
    have o3_f : v (3, -1) = -v (3, 1) := by
      have := hJ 3 1; simp [show ¬ Even (1 : ℤ) by decide] at this; exact this
    have o3_g : v (-1, -3) = -v (3, 1) := by
      have := hJ (-1) 3; simp [show ¬ Even (3 : ℤ) by decide, o3_a] at this; exact this
    have o4_a : v (-4, 0) = v (4, 0) := by simpa using hK 4 0
    have o4_b : v (0, 4) = v (4, 0) := by simpa using hR 4 0
    have o4_c : v (0, -4) = v (4, 0) := by
      have := hR (-4) 0; simpa [o4_a] using this
    have o5_a : v (-2, 4) = v (4, 2) := hR 4 2
    have o5_b : v (-4, -2) = v (4, 2) := by rw [← o5_a]; exact hR (-2) 4
    have o5_c : v (2, -4) = v (4, 2) := by
      have := hR (-4) (-2); simpa [o5_b] using this
    have o5_d : v (-4, 2) = v (4, 2) := by simpa using hK 4 2
    have o5_e : v (2, 4) = v (4, 2) := by
      have := hK (-2) 4; simp [show Even (4 : ℤ) by decide, o5_a] at this; exact this
    have o5_f : v (4, -2) = v (4, 2) := by simpa using hJ 4 2
    have o5_g : v (-2, -4) = v (4, 2) := by
      have := hJ (-2) 4; simp [show Even (4 : ℤ) by decide, o5_a] at this; exact this
    have d1 := hdiag 1 (by decide)
    have d3 := hdiag 3 (by decide)
    by_cases he : Even (p.1 + p.2)
    · rcases q260 p hp he with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
      · subst h0
        have hvec := q251
        simp only [q250, Prod.mk.injEq] at hvec
        rcases hvec with ⟨e0, e1, e2, e3, e4, e5⟩
        rw [e0, e1, e2, e3, e4, e5]
        simp only [Int.cast_zero, Int.cast_one, mul_zero, mul_one, add_zero]
        rfl
      · have hvec := q252 p h1
        simp only [q250, Prod.mk.injEq] at hvec
        rcases hvec with ⟨e0, e1, e2, e3, e4, e5⟩
        rw [e0, e1, e2, e3, e4, e5]
        simp only [Int.cast_zero, Int.cast_one, mul_zero, mul_one, add_zero, zero_add]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl | rfl <;> simp [o1_a, o1_b, o1_c]
      · have hvec := q253 p h2
        simp only [q250, Prod.mk.injEq] at hvec
        rcases hvec with ⟨e0, e1, e2, e3, e4, e5⟩
        rw [e0, e1, e2, e3, e4, e5]
        simp only [Int.cast_zero, Int.cast_one, mul_zero, mul_one, add_zero, zero_add]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl | rfl | rfl <;> simp [o2_a, o2_b, o2_c]
      · have hvec := q254 p h3
        simp only [q250, Prod.mk.injEq] at hvec
        rcases hvec with ⟨e0, e1, e2, e3, e4, e5⟩
        rw [e0, e1, e2, e3, e4, e5]
        simp only [Int.cast_zero, Int.cast_one, mul_zero, mul_one, add_zero, zero_add]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
        rcases h3 with rfl | rfl | rfl | rfl <;> simp [o3_a, o3_b, o3_c]
      · have hvec := q255 p h4
        simp only [q250, Prod.mk.injEq] at hvec
        rcases hvec with ⟨e0, e1, e2, e3, e4, e5⟩
        rw [e0, e1, e2, e3, e4, e5]
        simp only [Int.cast_zero, Int.cast_one, Int.cast_neg, mul_zero, mul_one, mul_neg,
          add_zero, zero_add]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h4
        rcases h4 with rfl | rfl | rfl | rfl <;> simp [o3_d, o3_e, o3_f, o3_g]
      · have hvec := q256 p h5
        simp only [q250, Prod.mk.injEq] at hvec
        rcases hvec with ⟨e0, e1, e2, e3, e4, e5⟩
        rw [e0, e1, e2, e3, e4, e5]
        simp only [Int.cast_zero, Int.cast_one, mul_zero, mul_one, add_zero, zero_add]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h5
        rcases h5 with rfl | rfl | rfl | rfl <;> simp [o4_a, o4_b, o4_c]
      · have hvec := q257 p h6
        simp only [q250, Prod.mk.injEq] at hvec
        rcases hvec with ⟨e0, e1, e2, e3, e4, e5⟩
        rw [e0, e1, e2, e3, e4, e5]
        simp only [Int.cast_zero, Int.cast_one, mul_zero, mul_one, add_zero, zero_add]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h6
        rcases h6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [o5_a, o5_b, o5_c, o5_d, o5_e, o5_f, o5_g]
      · have hvec := q258 p h7
        simp only [q250, Prod.mk.injEq] at hvec
        rcases hvec with ⟨e0, e1, e2, e3, e4, e5⟩
        rw [e0, e1, e2, e3, e4, e5]
        simp only [Int.cast_zero, mul_zero, add_zero]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h7
        rcases h7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact d1.1
        · exact d1.2.1
        · exact d1.2.2.1
        · exact d1.2.2.2
        · exact d3.1
        · exact d3.2.1
        · exact d3.2.2.1
        · exact d3.2.2.2
    · rcases p with ⟨x, y⟩
      dsimp only at he
      rw [hpar x y he,
        q259 0 x y he, q259 1 x y he,
        q259 2 x y he, q259 3 x y he,
        q259 4 x y he, q259 5 x y he]
      simp only [Int.cast_zero, mul_zero, add_zero]
  · simp only [q249, hp, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    have hE0 : q225 j p = 0 := by
      by_cases h8 : p ∈ q48 8
      · unfold q225 q209; rw [q194 _ p h8]
        have hzero : q208 j p = 0 := by
          fin_cases j <;> simp only [q208]
          · split_ifs with h
            · exfalso; apply hp; subst h; norm_num
            · rfl
          · split_ifs with h
            · exfalso; apply hp; rcases h with rfl | rfl | rfl | rfl <;> norm_num
            · rfl
          · split_ifs with h
            · exfalso; apply hp; rcases h with rfl | rfl | rfl | rfl <;> norm_num
            · rfl
          · split_ifs with h1 h2
            · exfalso; apply hp; rcases h1 with rfl | rfl | rfl | rfl <;> norm_num
            · exfalso; apply hp; rcases h2 with rfl | rfl | rfl | rfl <;> norm_num
            · rfl
          · split_ifs with h
            · exfalso; apply hp; rcases h with rfl | rfl | rfl | rfl <;> norm_num
            · rfl
          · split_ifs with h
            · exfalso; apply hp
              rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
            · rfl
        rw [hzero]; simp
      · simp [q225, q195 _ _ h8]
    rw [hE0, mul_zero]

private lemma q262 : ∀ i j : Fin 6, i ≠ j → q54 (q225 i) (q225 j) = 0 := by
  intro i j hij
  have hgrid : ∀ a b : Fin 6, a ≠ b → q167 (q209 a) (q209 b) = 0 := by decide
  unfold q225
  rw [← q206, hgrid i j hij]; norm_num

private lemma q263 (j : Fin 6) : q55 (q225 j) = q248 j := by
  have hgrid : q168 (q209 0) = 1 ∧ q168 (q209 1) = 4 ∧ q168 (q209 2) = 4 ∧
      q168 (q209 3) = 8 ∧ q168 (q209 4) = 4 ∧ q168 (q209 5) = 8 := by decide
  fin_cases j <;> unfold q225 <;> rw [← q207] <;> simp [q248, hgrid]

private lemma q264 {v : ℤ × ℤ → ℝ} (hv : q106 v) :
    q55 (q249 v) = ∑ j : Fin 6, (v (q247 j)) ^ 2 * q248 j := by
  have heq : q249 v = fun p => ∑ j : Fin 6, v (q247 j) * q225 j p :=
    funext (q261 hv)
  have hsupp : q50 4 (q249 v) := fun p hp => by
    unfold q249; rw [if_neg]; intro hlt
    have ⟨_, hx, hy⟩ := q142 p.1 p.2 hlt
    rw [abs_le] at hx hy; apply hp; rw [q49]; omega
  rw [q59 hsupp, heq]
  calc
    ∑ p ∈ q48 4, (∑ j : Fin 6, v (q247 j) * q225 j p) ^ 2
        = ∑ p ∈ q48 4, ∑ i : Fin 6, ∑ j : Fin 6,
            (v (q247 i) * v (q247 j)) * (q225 i p * q225 j p) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ i : Fin 6, ∑ j : Fin 6, (v (q247 i) * v (q247 j)) * q54 (q225 i) (q225 j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.mul_sum, q57 (q230 i)]
    _ = ∑ j : Fin 6, (v (q247 j)) ^ 2 * q248 j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single i]
          · rw [q60, q263]; ring
          · intro j _ hji; rw [q262 i j (Ne.symm hji), mul_zero]
          · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma q265 {v : ℤ × ℤ → ℝ} (hv : q106 v)
    (horth : q54 q224 (q249 v) = 0) :
    q56 (q237 (q135 (q249 v))) ≤ (17 / 100 : ℝ) * q56 (q249 v) := by
  have hcore_supp : q50 4 (q249 v) := fun p hp => by
    unfold q249; rw [if_neg]; intro hlt
    have ⟨_, hx, hy⟩ := q142 p.1 p.2 hlt
    rw [abs_le] at hx hy; apply hp; rw [q49]; omega
  have hcore_fs : q51 (q249 v) := ⟨4, hcore_supp⟩
  have hpe : ∀ j : Fin 6, (fun p => (q150 (q212 j) p : ℝ)) =
      fun p => 1996 * q237 (q225 j) p := by
    intro j; ext p
    unfold q212 q237
    rw [q197, q198, q198]
    push_cast
    rw [q206]
    change 1996 * q225 j p - q54 q224 (q225 j) * q224 p =
      1996 * (q225 j p - q54 q224 (q225 j) / 1996 * q224 p)
    ring
  have hB2_lin : q135 (q249 v) =
      fun p => ∑ j : Fin 6, v (q247 j) * q135 (q237 (q225 j)) p := by
    have hcp : q249 v = fun p => ∑ j : Fin 6, v (q247 j) * q237 (q225 j) p := by
      have h1 : q249 v = q237 (q249 v) := by
        ext p; unfold q237; rw [horth]; ring
      rw [h1]
      have h2 : q249 v = fun p => ∑ j : Fin 6, v (q247 j) * q225 j p :=
        funext (q261 hv)
      ext p
      unfold q237
      rw [h2]
      have hip_sum : q54 q224 (fun q => ∑ j : Fin 6, v (q247 j) * q225 j q) =
          ∑ j : Fin 6, v (q247 j) * q54 q224 (q225 j) := by
        rw [q57 q229]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [q57 q229, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => by ring
      rw [hip_sum, Finset.sum_div, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    -- Linearity of q135 on finite sums:
    have hL_sum : ∀ (f : Fin 6 → ℤ × ℤ → ℝ),
        q13 (fun p => ∑ j : Fin 6, f j p) = fun p => ∑ j : Fin 6, q13 (f j) p := by
      intro f; ext p; simp only [q13, q11, q12]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum,
        ← Finset.sum_add_distrib]
    have hS_sum : ∀ (f : Fin 6 → ℤ × ℤ → ℝ),
        q133 (fun p => ∑ j : Fin 6, f j p) = fun p => ∑ j : Fin 6, q133 (f j) p := by
      intro f; ext p; simp only [q133, Finset.mul_sum]
    have hT_sum : ∀ (f : Fin 6 → ℤ × ℤ → ℝ),
        q134 (fun p => ∑ j : Fin 6, f j p) = fun p => ∑ j : Fin 6, q134 (f j) p := by
      intro f; ext p; simp only [q134, Finset.mul_sum]
    have hS_sm : ∀ (c : ℝ) (g : ℤ × ℤ → ℝ),
        q133 (fun p => c * g p) = fun p => c * q133 g p := by
      intro c g; ext p; simp only [q133]; ring
    have hT_sm : ∀ (c : ℝ) (g : ℤ × ℤ → ℝ),
        q134 (fun p => c * g p) = fun p => c * q134 g p := by
      intro c g; ext p; simp only [q134]; ring
    rw [hcp]
    unfold q135
    rw [hS_sum, hL_sum, hT_sum, hL_sum, hT_sum, hL_sum, hT_sum, hL_sum, hS_sum]
    ext p
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hS_sm, q25, hT_sm, q25, hT_sm, q25, hT_sm, q25, hS_sm]
  set Y : Fin 6 → ℤ × ℤ → ℝ := fun j => q237 (q135 (q237 (q225 j)))
  have hY_fs : ∀ j, q51 (Y j) := fun j => (q232 j).q237.q135.q237
  have hproj_sum : q237 (q135 (q249 v)) = fun p => ∑ j : Fin 6, v (q247 j) * Y j p := by
    ext p
    rw [hB2_lin]
    dsimp only [Y]
    change (∑ j : Fin 6, v (q247 j) * q135 (q237 (q225 j)) p) -
        q54 q224 (fun q => ∑ j : Fin 6, v (q247 j) * q135 (q237 (q225 j)) q) / 1996 * q224 p =
      ∑ j : Fin 6, v (q247 j) * (q135 (q237 (q225 j)) p -
        q54 q224 (q135 (q237 (q225 j))) / 1996 * q224 p)
    have hip_sum : q54 q224 (fun q => ∑ j : Fin 6, v (q247 j) * q135 (q237 (q225 j)) q) =
        ∑ j : Fin 6, v (q247 j) * q54 q224 (q135 (q237 (q225 j))) := by
      rw [q57 q229]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [q57 q229, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => by ring
    rw [hip_sum, Finset.sum_div, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  -- Triangle inequality + Cauchy-Schwarz on Fin 6:
  have htri : q56 (fun p => ∑ j : Fin 6, v (q247 j) * Y j p) ≤
      ∑ j : Fin 6, |v (q247 j)| * q56 (Y j) := by
    have haux : ∀ (s : Finset (Fin 6)),
        q56 (fun p => ∑ j ∈ s, v (q247 j) * Y j p) ≤ ∑ j ∈ s, |v (q247 j)| * q56 (Y j) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        unfold q56 q55; simp
      | @insert a s ha ih =>
        have hfs_s : q51 (fun p => ∑ j ∈ s, v (q247 j) * Y j p) := by
          refine ⟨8, fun p hp => Finset.sum_eq_zero fun j _ => ?_⟩
          have hE4 := q227 j
          have hPE4 : q50 4 (q237 (q225 j)) := by
            have := q200 (q212 j) (q228 j)
            intro q hq; have hq0 := this q hq; rw [hpe j] at hq0; linarith
          have hY8 : q50 8 (Y j) := by
            have h8 := hPE4.q133.q13.q134.q13.q134.q13.q134.q13.q133
            have hw8 : q50 8 q224 := (q200 q211 q226).mono (by omega)
            exact h8.sub (hw8.smul _)
          simp [hY8 p hp]
        have hsum_eq : (fun p => ∑ j ∈ insert a s, v (q247 j) * Y j p) =
            fun p => (v (q247 a) * Y a p) + (∑ j ∈ s, v (q247 j) * Y j p) := by
          ext p; exact Finset.sum_insert ha
        rw [hsum_eq, Finset.sum_insert ha]
        calc
          q56 (fun p => v (q247 a) * Y a p + ∑ j ∈ s, v (q247 j) * Y j p)
              ≤ q56 (fun p => v (q247 a) * Y a p) + q56 (fun p => ∑ j ∈ s, v (q247 j) * Y j p) :=
                q76 ((hY_fs a).smul _) hfs_s
          _ ≤ |v (q247 a)| * q56 (Y a) + ∑ j ∈ s, |v (q247 j)| * q56 (Y j) := by
                rw [q74 _ (hY_fs a)]; linarith
    exact haux Finset.univ
  -- Connect `q55 (Y j)` to `q216 j`:
  have hY_eq : ∀ j : Fin 6, (q216 j : ℝ) =
      1996 ^ 3 * (4096 : ℝ) ^ 10 * q55 (Y j) := by
    intro j
    have hgrid := q201 (q212 j) (q228 j)
    have hB2_sm : q135 (fun p => 1996 * q237 (q225 j) p) =
        fun p => 1996 * q135 (q237 (q225 j)) p := by
      unfold q135
      have hS_sm : ∀ (g : ℤ × ℤ → ℝ), q133 (fun p => 1996 * g p) = fun p => 1996 * q133 g p :=
        fun g => by ext p; simp only [q133]; ring
      have hT_sm : ∀ (g : ℤ × ℤ → ℝ), q134 (fun p => 1996 * g p) = fun p => 1996 * q134 g p :=
        fun g => by ext p; simp only [q134]; ring
      rw [hS_sm, q25, hT_sm, q25, hT_sm, q25, hT_sm, q25, hS_sm]
    have hYgrid : (fun p => (q150 (q164 (q212 j)) p : ℝ)) =
        fun p => ((4096 : ℝ) ^ 5 * 1996) * q135 (q237 (q225 j)) p := by
      rw [hgrid, hpe j, hB2_sm]; ext p; ring
    have hfs : q51 (q135 (q237 (q225 j))) := (q232 j).q237.q135
    unfold q216
    push_cast
    rw [q207, q206, hYgrid]
    change 1996 * q55 (fun p => ((4096 : ℝ) ^ 5 * 1996) * q135 (q237 (q225 j)) p) -
        (q54 q224 (fun p => ((4096 : ℝ) ^ 5 * 1996) * q135 (q237 (q225 j)) p)) ^ 2 = _
    rw [q73 _ hfs, q70 _ q231]
    rw [show q55 (Y j) = q55 (q135 (q237 (q225 j))) -
        (q54 q224 (q135 (q237 (q225 j)))) ^ 2 / 1996 from q239 hfs]
    ring
  have hhs : (∑ j : Fin 6, q55 (Y j) / q248 j) ≤ (17 / 100 : ℝ) ^ 2 := by
    have hcert : 10000 * (8 * (q216 0 : ℝ) + 2 * (q216 1 : ℝ) + 2 * (q216 2 : ℝ) +
        (q216 3 : ℝ) + 2 * (q216 4 : ℝ) + (q216 5 : ℝ)) ≤
        17 ^ 2 * 8 * 1996 ^ 3 * (4096 : ℝ) ^ 10 := by
      exact_mod_cast q223
    simp_rw [hY_eq] at hcert
    rw [Fin.sum_univ_six]
    change q55 (Y 0) / 1 + q55 (Y 1) / 4 + q55 (Y 2) / 4 + q55 (Y 3) / 8 + q55 (Y 4) / 4 +
      q55 (Y 5) / 8 ≤ (17 / 100 : ℝ) ^ 2
    have hpos : (0 : ℝ) < 1996 ^ 3 * (4096 : ℝ) ^ 10 := by positivity
    nlinarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun j : Fin 6 => |v (q247 j)| * Real.sqrt (q248 j))
    (fun j : Fin 6 => q56 (Y j) / Real.sqrt (q248 j))
  have hprod : (∑ j : Fin 6, |v (q247 j)| * q56 (Y j)) =
      ∑ j : Fin 6, (|v (q247 j)| * Real.sqrt (q248 j)) * (q56 (Y j) / Real.sqrt (q248 j)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have ho : 0 < Real.sqrt (q248 j) := by
      fin_cases j <;> simp only [q248] <;> positivity
    field_simp
  have hleft : (∑ j : Fin 6, (|v (q247 j)| * Real.sqrt (q248 j)) ^ 2) = q55 (q249 v) := by
    rw [q264 hv]
    refine Finset.sum_congr rfl fun j _ => ?_
    have ho : 0 ≤ q248 j := by fin_cases j <;> simp only [q248] <;> positivity
    rw [mul_pow, sq_abs, Real.sq_sqrt ho]
  have hright : (∑ j : Fin 6, (q56 (Y j) / Real.sqrt (q248 j)) ^ 2) =
      ∑ j : Fin 6, q55 (Y j) / q248 j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have ho : 0 ≤ q248 j := by fin_cases j <;> simp only [q248] <;> positivity
    rw [div_pow, q64 (hY_fs j), Real.sq_sqrt ho]
  rw [hproj_sum]
  have hsq_le : (∑ j : Fin 6, |v (q247 j)| * q56 (Y j)) ^ 2 ≤
      ((17 / 100 : ℝ) * q56 (q249 v)) ^ 2 := by
    rw [hprod]
    calc
      (∑ j : Fin 6, (|v (q247 j)| * Real.sqrt (q248 j)) * (q56 (Y j) / Real.sqrt (q248 j))) ^ 2
          ≤ q55 (q249 v) * (∑ j : Fin 6, q55 (Y j) / q248 j) := by
            rw [← hleft, ← hright]; exact hcs
      _ ≤ q55 (q249 v) * (17 / 100 : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hhs (q62 hcore_fs)
      _ = ((17 / 100 : ℝ) * q56 (q249 v)) ^ 2 := by
            rw [mul_pow, q64 hcore_fs]; ring
  have hsum_nn : 0 ≤ ∑ j : Fin 6, |v (q247 j)| * q56 (Y j) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (q63 _)
  have hsum_le : (∑ j : Fin 6, |v (q247 j)| * q56 (Y j)) ≤ (17 / 100 : ℝ) * q56 (q249 v) := by
    nlinarith [q63 (q249 v)]
  exact le_trans htri hsum_le

private lemma q266 {r : ℤ × ℤ → ℝ} (hr : q51 r) (hsym : q106 r)
    (horth : q54 q224 r = 0) :
    q56 (q237 (q18 r)) ≤ (38 / 100 : ℝ) * q56 r := by
  set rc := q249 r
  set rt : ℤ × ℤ → ℝ := fun p => r p - rc p
  have hrc_core : ∀ p, 25 ≤ p.1 ^ 2 + p.2 ^ 2 → rc p = 0 := fun p hp => by
    unfold rc q249; rw [if_neg (not_lt_of_ge hp)]
  have hrc_supp : q50 4 rc := fun p hp => by
    apply hrc_core p; by_contra hlt
    have ⟨_, hx, hy⟩ := q142 p.1 p.2 (lt_of_not_ge hlt)
    rw [abs_le] at hx hy; apply hp; rw [q49]; omega
  have hrc_fs : q51 rc := ⟨4, hrc_supp⟩
  have hrt_fs : q51 rt := hr.sub hrc_fs
  have hrt_tail : ∀ p, p.1 ^ 2 + p.2 ^ 2 < 25 → rt p = 0 := fun p hp => by
    simp [rt, rc, q249, hp]
  have horth_rt : q54 q224 rt = 0 := by
    rw [q57 q229]
    refine Finset.sum_eq_zero fun p _ => ?_
    by_cases hp : p.1 ^ 2 + p.2 ^ 2 < 25
    · rw [hrt_tail p hp, mul_zero]
    · rw [q233 p (le_of_not_gt hp), zero_mul]
  have horth_rc : q54 q224 rc = 0 := by
    have hsplit : r = fun p => rc p + rt p := by ext p; simp [rt]
    have := q66 (u := q224) (v₁ := rc) (v₂ := rt) q231
    rw [← hsplit, horth, horth_rt, add_zero] at this
    exact this.symm
  have hpyth : q55 r = q55 rc + q55 rt := by
    have hsplit : r = fun p => rc p + rt p := by ext p; simp [rt]
    have hcr : q54 rc rt = 0 := by
      rw [q57 hrc_supp]
      refine Finset.sum_eq_zero fun p _ => ?_
      by_cases hp : p.1 ^ 2 + p.2 ^ 2 < 25
      · rw [hrt_tail p hp, mul_zero]
      · rw [hrc_core p (le_of_not_gt hp), zero_mul]
    rw [hsplit, q71 hrc_fs hrt_fs, hcr]; ring
  have hcore_bd : q56 (q237 (q18 rc)) ≤ (21 / 100 : ℝ) * q56 rc := by
    have hsplit : q237 (q18 rc) =
        fun p => q237 (q135 rc) p + q237 (fun q => q18 rc q - q135 rc q) p := by
      rw [← q241 hrc_fs.q135 (hrc_fs.q18.sub hrc_fs.q135)]
      congr 1; ext p; ring
    rw [hsplit]
    calc
      q56 (fun p => q237 (q135 rc) p + q237 (fun q => q18 rc q - q135 rc q) p)
          ≤ q56 (q237 (q135 rc)) + q56 (q237 (fun q => q18 rc q - q135 rc q)) :=
            q76 hrc_fs.q135.q237 (hrc_fs.q18.sub hrc_fs.q135).q237
      _ ≤ (17 / 100 : ℝ) * q56 rc + q56 (fun q => q18 rc q - q135 rc q) :=
            add_le_add (q265 hsym horth_rc)
              (q240 (hrc_fs.q18.sub hrc_fs.q135))
      _ ≤ (17 / 100 : ℝ) * q56 rc + (160 / 4096 : ℝ) * q56 rc :=
            add_le_add le_rfl (q145 hrc_core)
      _ ≤ (21 / 100 : ℝ) * q56 rc := by linarith [q63 rc]
  have htail_bd : q56 (q237 (q18 rt)) ≤ (31 / 100 : ℝ) * q56 rt :=
    le_trans (q240 hrt_fs.q18) (q122 hrt_fs hrt_tail)
  have hr_split : q237 (q18 r) = fun p => q237 (q18 rc) p + q237 (q18 rt) p := by
    have h1 : r = fun p => rc p + rt p := by ext p; simp [rt]
    rw [h1, q35, q241 hrc_fs.q18 hrt_fs.q18]
  rw [hr_split]
  have hsum := le_trans (q76 hrc_fs.q18.q237 hrt_fs.q18.q237) (add_le_add hcore_bd htail_bd)
  have hcs : ((21 / 100 : ℝ) * q56 rc + (31 / 100 : ℝ) * q56 rt) ^ 2 ≤
      ((38 / 100 : ℝ) * q56 r) ^ 2 := by
    rw [mul_pow, q64 hr, hpyth]
    have hc := q64 hrc_fs
    have ht := q64 hrt_fs
    nlinarith [sq_nonneg ((31 / 100 : ℝ) * q56 rc - (21 / 100 : ℝ) * q56 rt)]
  have hfinal : (21 / 100 : ℝ) * q56 rc + (31 / 100 : ℝ) * q56 rt ≤ (38 / 100 : ℝ) * q56 r := by
    nlinarith [q63 rc, q63 rt, q63 r]
  exact le_trans hsum hfinal

private lemma q267 : q106 q224 := by
  have h0 : ∀ j : Fin 6, q106 (q225 j) := by
    intro j
    have h1 : ∀ p ∈ q48 4, (¬ Even (p.1 + p.2) → q150 (q209 j) p = 0) ∧
        q150 (q209 j) (-p.2, p.1) = q150 (q209 j) p ∧
        q150 (q209 j) (-p.1, p.2) = (if Even p.2 then 1 else -1) * q150 (q209 j) p ∧
        q150 (q209 j) (p.1, -p.2) = (if Even p.2 then 1 else -1) * q150 (q209 j) p := by
      revert j; decide
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x y hodd
      by_cases h4 : (x, y) ∈ q48 4
      · simp [q225, (h1 (x, y) h4).1 hodd]
      · simp [q225, q227 j (x, y) h4]
    · intro x y
      by_cases h4 : (x, y) ∈ q48 4
      · unfold q225; exact_mod_cast (h1 (x, y) h4).2.1
      · have h4' : (-y, x) ∉ q48 4 := fun h => h4 (by rw [q49] at h ⊢; omega)
        simp [q225, q227 j (x, y) h4, q227 j (-y, x) h4']
    · intro x y
      by_cases h4 : (x, y) ∈ q48 4
      · have := (h1 (x, y) h4).2.2.1
        unfold q225; split_ifs with hy
        · simp only [hy, ↓reduceIte, one_mul] at this ⊢; exact_mod_cast this
        · simp only [hy, ↓reduceIte, neg_one_mul] at this ⊢; exact_mod_cast this
      · have h4' : (-x, y) ∉ q48 4 := fun h => h4 (by rw [q49] at h ⊢; omega)
        simp [q225, q227 j (x, y) h4, q227 j (-x, y) h4']
    · intro x y
      by_cases h4 : (x, y) ∈ q48 4
      · have := (h1 (x, y) h4).2.2.2
        unfold q225; split_ifs with hy
        · simp only [hy, ↓reduceIte, one_mul] at this ⊢; exact_mod_cast this
        · simp only [hy, ↓reduceIte, neg_one_mul] at this ⊢; exact_mod_cast this
      · have h4' : (x, -y) ∉ q48 4 := fun h => h4 (by rw [q49] at h ⊢; omega)
        simp [q225, q227 j (x, y) h4, q227 j (x, -y) h4']
  have hw : ∀ p, q224 p = 42 * q225 0 p - 7 * q225 1 p + 3 * q225 2 p := by
    intro p
    by_cases h8 : p ∈ q48 8
    · simp only [q224, q225, q211, q209, q194 _ p h8, q210]; push_cast; ring
    · simp [q224, q225, q195 _ p h8]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y hodd; rw [hw, (h0 0).1 x y hodd, (h0 1).1 x y hodd, (h0 2).1 x y hodd]; ring
  · intro x y; rw [hw, hw, (h0 0).2.1 x y, (h0 1).2.1 x y, (h0 2).2.1 x y]
  · intro x y; rw [hw, hw, (h0 0).2.2.1 x y, (h0 1).2.2.1 x y, (h0 2).2.2.1 x y]; split_ifs <;> ring
  · intro x y; rw [hw, hw, (h0 0).2.2.2 x y, (h0 1).2.2.2 x y, (h0 2).2.2.2 x y]; split_ifs <;> ring

private lemma q268 {v : ℤ × ℤ → ℝ} (hv : q106 v) : q106 (q237 v) := by
  have hw := q267
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y h; unfold q237; rw [hv.1 x y h, hw.1 x y h]; ring
  · intro x y; unfold q237; rw [hv.2.1 x y, hw.2.1 x y]
  · intro x y; unfold q237; rw [hv.2.2.1 x y, hw.2.2.1 x y]; split_ifs <;> ring
  · intro x y; unfold q237; rw [hv.2.2.2 x y, hw.2.2.2 x y]; split_ifs <;> ring

private noncomputable def q269 (v : ℤ × ℤ → ℝ) : ℝ :=
  q54 q224 v / Real.sqrt 1996

private lemma q270 {v : ℤ × ℤ → ℝ} (hv : q51 v) (hsym : q106 v)
    (hcone : q56 (q237 v) ≤ (55 / 100 : ℝ) * |q269 v|) :
    (14 / 10 : ℝ) * |q269 v| ≤ |q269 (q18 v)| ∧
      q56 (q237 (q18 v)) ≤ (55 / 100 : ℝ) * |q269 (q18 v)| := by
  set a : ℝ := q54 q224 v / 1996
  set r := q237 v
  have hr : q51 r := hv.q237
  have hr_sym : q106 r := q268 hsym
  have hr_orth : q54 q224 r = 0 := q238 hv
  have hv_eq : v = fun p => a * q224 p + r p := by ext p; simp [r, q237, a]
  have hB2_eq : q18 v = fun p => a * q18 q224 p + q18 r p := by
    rw [hv_eq, q35, q37]
  have hsqrt : Real.sqrt 1996 > 0 := Real.sqrt_pos.mpr (by norm_num)
  have hsq1996 : Real.sqrt 1996 ^ 2 = 1996 := Real.sq_sqrt (by norm_num)
  have halpha_eq : q269 v = a * Real.sqrt 1996 := by
    unfold q269; simp only [a]
    field_simp
    rw [hsq1996]
  have ha_abs : |a| * q56 q224 = |q269 v| := by
    rw [halpha_eq, abs_mul, abs_of_pos hsqrt, q236]
  have halpha' : q269 (q18 v) =
      (q54 q224 (q18 q224) / 1996) * q269 v + q54 q224 (q18 r) / Real.sqrt 1996 := by
    unfold q269
    rw [hB2_eq, q66 q231, q70 a q231]
    simp only [a]
    ring
  have hterm1 : (171 / 100 : ℝ) * |q269 v| ≤ |(q54 q224 (q18 q224) / 1996) * q269 v| := by
    rw [abs_mul]
    have hmu : (171 / 100 : ℝ) ≤ |q54 q224 (q18 q224) / 1996| := by
      have := q244
      rw [abs_of_nonpos (by linarith)]
      linarith
    exact mul_le_mul_of_nonneg_right hmu (abs_nonneg _)
  have hterm2 : |q54 q224 (q18 r) / Real.sqrt 1996| ≤ (53 / 100 : ℝ) * q56 r := by
    rw [abs_div, abs_of_pos hsqrt]
    have he2 := q246 hr hr_orth
    rw [q236] at he2
    rw [div_le_iff₀ hsqrt]
    linarith
  have halpha_lo : (14 / 10 : ℝ) * |q269 v| ≤ |q269 (q18 v)| := by
    have htri : |(q54 q224 (q18 q224) / 1996) * q269 v| -
        |q54 q224 (q18 r) / Real.sqrt 1996| ≤ |q269 (q18 v)| := by
      have h1 := abs_add_le (q269 (q18 v)) (-(q54 q224 (q18 r) / Real.sqrt 1996))
      have hsum : q269 (q18 v) + -(q54 q224 (q18 r) / Real.sqrt 1996) =
          (q54 q224 (q18 q224) / 1996) * q269 v := by linarith [halpha']
      rw [hsum, abs_neg] at h1
      linarith
    linarith [hcone, hterm1, hterm2, abs_nonneg (q269 v)]
  have hr'_eq : q237 (q18 v) = fun p => a * q237 (q18 q224) p + q237 (q18 r) p := by
    rw [hB2_eq, q241 (q231.q18.smul a) hr.q18, q243 a q231.q18]
  have hr'_bd : q56 (q237 (q18 v)) ≤ (53 / 100 : ℝ) * |q269 v| + (38 / 100 : ℝ) * q56 r := by
    rw [hr'_eq]
    have h1 := q76 (q231.q18.q237.smul a) hr.q18.q237
    rw [q74 a q231.q18.q237] at h1
    have h2 : |a| * q56 (q237 (q18 q224)) ≤ (53 / 100 : ℝ) * |q269 v| := by
      calc |a| * q56 (q237 (q18 q224)) ≤ |a| * ((53 / 100 : ℝ) * q56 q224) :=
            mul_le_mul_of_nonneg_left q245 (abs_nonneg a)
        _ = (53 / 100 : ℝ) * (|a| * q56 q224) := by ring
        _ = (53 / 100 : ℝ) * |q269 v| := by rw [ha_abs]
    have h3 := q266 hr hr_sym hr_orth
    linarith
  refine ⟨halpha_lo, ?_⟩
  linarith [hcone, hr'_bd, halpha_lo, abs_nonneg (q269 v)]

private lemma q271 :
    (9 / 10 : ℝ) ≤ |q269 q20| ∧ q56 (q237 q20) ≤ (55 / 100 : ℝ) * |q269 q20| := by
  have hfs : q51 q20 := ⟨0, q52⟩
  have hip : q54 q224 q20 = 42 := by
    rw [q58 q52]
    have hbox0 : q48 0 = {(0, 0)} := by decide
    rw [hbox0, Finset.sum_singleton]
    have hw0 : q224 (0, 0) = 42 := by
      unfold q224 q211
      rw [q194 _ (0, 0) (by rw [q49]; omega)]
      have hw0_int : q210 (0, 0) = 42 := by decide
      rw [hw0_int]; norm_num
    rw [hw0]; simp [q20]
  have hnsq_d0 : q55 q20 = 1 := by
    rw [q59 q52]
    have hbox0 : q48 0 = {(0, 0)} := by decide
    rw [hbox0, Finset.sum_singleton]; simp [q20]
  have hsqrt : Real.sqrt 1996 > 0 := Real.sqrt_pos.mpr (by norm_num)
  have hsq1996 : Real.sqrt 1996 ^ 2 = 1996 := Real.sq_sqrt (by norm_num)
  have halpha : q269 q20 = 42 / Real.sqrt 1996 := by unfold q269; rw [hip]
  have halpha_pos : 0 < q269 q20 := by rw [halpha]; positivity
  have halpha_lo : (9 / 10 : ℝ) ≤ |q269 q20| := by
    rw [abs_of_pos halpha_pos, halpha, le_div_iff₀ hsqrt]
    nlinarith [hsq1996, hsqrt]
  have hr_sq : q55 (q237 q20) = 232 / 1996 := by
    rw [q239 hfs, hnsq_d0, hip]; norm_num
  have hcone : q56 (q237 q20) ≤ (55 / 100 : ℝ) * |q269 q20| := by
    rw [abs_of_pos halpha_pos]
    have hsq : (q56 (q237 q20)) ^ 2 ≤ ((55 / 100 : ℝ) * q269 q20) ^ 2 := by
      rw [q64 hfs.q237, hr_sq, halpha, mul_pow, div_pow, div_pow, hsq1996]
      norm_num
    nlinarith [q63 (q237 q20), halpha_pos]
  exact ⟨halpha_lo, hcone⟩

private lemma q272 (m : ℕ) :
    (9 / 10 : ℝ) ≤ |q269 (q18^[m] q20)| ∧
      q56 (q237 (q18^[m] q20)) ≤ (55 / 100 : ℝ) * |q269 (q18^[m] q20)| := by
  induction m with
  | zero => exact q271
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hfs : q51 (q18^[m] q20) := by
      rw [← q47]; exact ⟨2 * (2 * m), q53 (2 * m)⟩
    have hstep := q270 hfs (q116 m) ih.2
    exact ⟨by linarith [ih.1, hstep.1], hstep.2⟩

private lemma q273 (m : ℕ) :
    (3 / 10 : ℝ) ≤ OMA.S_mo_374425.beta (2 * m) := by
  have hle := q105 (2 * m)
  rw [q47] at hle
  set v := q18^[m] q20
  have hfs : q51 v := by
    change q51 (q18^[m] q20)
    rw [← q47]; exact ⟨2 * (2 * m), q53 (2 * m)⟩
  obtain ⟨ha, hr⟩ := q272 m
  have hw0 : q224 (0, 0) = 42 := by
    unfold q224 q211
    rw [q194 _ (0, 0) (by rw [q49]; omega)]
    have hw0_int : q210 (0, 0) = 42 := by decide
    rw [hw0_int]; norm_num
  have hsqrt : Real.sqrt 1996 > 0 := Real.sqrt_pos.mpr (by norm_num)
  have hsq1996 : Real.sqrt 1996 ^ 2 = 1996 := Real.sq_sqrt (by norm_num)
  have hv0 : v (0, 0) = (42 / Real.sqrt 1996) * q269 v + q237 v (0, 0) := by
    unfold q237 q269
    rw [hw0]
    field_simp
    rw [hsq1996]
    ring
  have hr0 : |q237 v (0, 0)| ≤ q56 (q237 v) := q79 hfs.q237 (0, 0)
  have htri : (42 / Real.sqrt 1996) * |q269 v| - |q237 v (0, 0)| ≤ |v (0, 0)| := by
    have h1 := abs_add_le (v (0, 0)) (-(q237 v (0, 0)))
    have hsum : v (0, 0) + -(q237 v (0, 0)) = (42 / Real.sqrt 1996) * q269 v := by
      linarith [hv0]
    rw [hsum, abs_neg, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 42 / Real.sqrt 1996)] at h1
    linarith
  have h42 : (9 / 10 : ℝ) ≤ 42 / Real.sqrt 1996 := by
    rw [le_div_iff₀ hsqrt]
    nlinarith [hsq1996, hsqrt]
  have hbd : (3 / 10 : ℝ) ≤ |v (0, 0)| := by
    nlinarith [h42, hr, hr0, ha, htri, abs_nonneg (q269 v)]
  linarith

private lemma q274 : OMA.S_mo_374425.beta 0 = 1 := by
  rw [q103]
  simp only [Function.iterate_zero, id_eq]
  have hS : q14 q20 = q20 := by
    ext p; unfold q14 q20; split_ifs with hp
    · subst hp; simp [q3]
    · simp
  rw [hS]
  unfold q56
  rw [q59 q52]
  have hbox0 : q48 0 = {(0, 0)} := by decide
  rw [hbox0, Finset.sum_singleton]
  simp [q20]

end MO374425

theorem OMA.solution : type_of% @OMA.S_mo_374425.main := by
  refine ⟨3 / 80, by norm_num, fun k => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [pow_zero, MO374425.q274]
  · have hpow : (3 / 80 : ℝ) ^ k ≤ 3 / 80 := by
      have hk1 : k = (k - 1) + 1 := by omega
      rw [hk1, pow_succ]
      have hle1 : (3 / 80 : ℝ) ^ (k - 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hk2 : k = 2 * m := by omega
      rw [hk2] at hpow ⊢
      have := MO374425.q273 m
      linarith
    · rw [hm] at hpow ⊢
      have hsucc := MO374425.q104 (2 * m + 1)
      have hev := MO374425.q273 (m + 1)
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega] at hsucc
      linarith
