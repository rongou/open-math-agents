import Mathlib

/-!
# Constructing hard inputs for the complement of bounded halting

Question URL: https://mathoverflow.net/questions/36812
Answer URL: https://mathoverflow.net/questions/200591
Asker: Hunter Monroe
Answerer: Joe Bebel

Suppose that for every deterministic Turing machine `M` accepting `coBHP`,
there exists a non-halting pair `(N', x')` such that `t ↦ T_M(N', x', 1^t)`
is not bounded by any polynomial in `t`. The question asks whether `(N', x')`
can be constructed from `M` by a polynomial-time deterministic Turing machine.

Joe Bebel's answer shows that no such constructor can exist at all, even without
the polynomial-time restriction, via Kleene's recursion theorem: given a
decider `M` for `coBHP` and a purported constructor `CONSTRUCT` outputting
non-halting pairs, one builds a self-referential machine `M'` that computes
`(N', x') = CONSTRUCT(M')`, immediately accepts if `(N, x) = (N', x')`, and
otherwise simulates `M`. Since `(N', x')` is non-halting, `M'` still decides
`coBHP`, yet `M'` runs in polynomial time on `(N', x', 1^t)`, a contradiction.
-/

namespace OMA.S_mo_36812

/-- A model of deterministic machines deciding `coBHP` with a runtime measure
and Kleene recursion with polynomial-time self-override. -/
structure CoBHPModel where
  /-- Deterministic machines. -/
  DM : Type
  /-- `HaltsWithin N x t` means nondeterministic machine `N` halts on input `x` within `t` steps. -/
  HaltsWithin : ℕ → ℕ → ℕ → Prop
  /-- `accepts M N x t` means deterministic machine `M` accepts `(N, x, 1^t)`. -/
  accepts : DM → ℕ → ℕ → ℕ → Prop
  /-- `time M N x t` is the running time `T_M(N, x, 1^t)`. -/
  time : DM → ℕ → ℕ → ℕ → ℕ
  /-- Predicate picking out computable constructors `DM → ℕ × ℕ`. -/
  ComputableConstructor : (DM → ℕ × ℕ) → Prop
  /-- There exists at least one deterministic machine deciding `coBHP`. -/
  exists_decider : ∃ M : DM, ∀ N x t, accepts M N x t ↔ ¬ HaltsWithin N x t
  /-- Kleene's recursion theorem with polynomial-time override: given a machine `M` and a
  computable constructor `c`, there is a machine `M'` that on input `(N, x, 1^t)` checks whether
  `(N, x) = c M'`; if so, it accepts in time bounded by a polynomial in `t`, and otherwise
  it agrees with `M`. -/
  kleene_override :
    ∀ (M : DM) (c : DM → ℕ × ℕ), ComputableConstructor c →
      ∃ (M' : DM) (C d : ℕ),
        (∀ t, accepts M' (c M').1 (c M').2 t) ∧
        (∀ t, time M' (c M').1 (c M').2 t ≤ C * (t + 1) ^ d) ∧
        (∀ N x t, (N, x) ≠ c M' → (accepts M' N x t ↔ accepts M N x t))

/-- No computable constructor outputting non-halting pairs can take every deterministic
machine `M` deciding `coBHP` to a pair `(N', x')` on which `t ↦ T_M(N', x', 1^t)` is
not bounded by any polynomial. -/
theorem main :
    ∀ (Mdl : CoBHPModel) (c : Mdl.DM → ℕ × ℕ),
      Mdl.ComputableConstructor c →
      (∀ M t, ¬ Mdl.HaltsWithin (c M).1 (c M).2 t) →
      ¬ (∀ M : Mdl.DM,
          (∀ N x t, Mdl.accepts M N x t ↔ ¬ Mdl.HaltsWithin N x t) →
          ¬ ∃ C d : ℕ, ∀ t, Mdl.time M (c M).1 (c M).2 t ≤ C * (t + 1) ^ d) := by
  sorry

end OMA.S_mo_36812
