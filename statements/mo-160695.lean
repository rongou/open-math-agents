import Mathlib

/-!
# Question related to the number of rational curves on a hypersurface

Source: https://mathoverflow.net/questions/160695
Credit: @bufoproover

Let `k` be a finite field of order `q`, let `n ≥ 0` and `d ≥ 1`, and let
`X ⊆ ℙⁿ_k` be defined by `x₀^d + ⋯ + xₙ^d = 0`. For each `r ≥ 0`, let
`P_r` be the space of degree `r` homogeneous binary forms, including zero.
Let `M_r` consist of the tuples of forms in `P_r`, indexed from `0` through
`n`, that satisfy the equation as a polynomial identity. The zero tuple
belongs to `M_r`. The `k`-points of `𝓜_r` are degree `r` parametrized maps
from `ℙ¹_k` to `X`: they are the tuples in `M_r` with no common nonunit
polynomial divisor, taken up to simultaneous multiplication by a nonzero
scalar. There is no quotient by reparametrization of the source, and
degree zero includes constant maps.

The post writes `[V]_R` for the number of `R`-points divided by `|R|` to
the expected dimension of `V`, with the subscript omitted for `R = k`.
It gives `E_r = (r+1)(n+1) − (rd+1)` as the expected dimension of `M_r`
and asks for the expected dimension used in `[𝓜_r]`. Expected dimension
here is ambient dimension minus the number of coefficient equations,
not the actual dimension of the solution space. Projectivizing the
coefficient space gives `E_r − 1`.

The second question asks how the reported divisor sum
`[M_r] = (1 − q⁻¹) ∑_{deg D ≤ r} [𝓜_{r − deg D}]`
leads to the estimate on page 28 of Thibaut Pugin's thesis:
`[M_r] = (1 − q⁻¹)[𝓜_r] ζ_{ℙ¹}(q^(d−n)) + O(q^(r(d−n−1)))`.
Big O is as `r` tends to infinity with `k`, `n`, and `d` fixed.

The corrected divisor-to-Euler-product step is as follows. Put
`A_r = [M_r]`, `B_r = [𝓜_r]`, and `t = q^(d−n−1)`. An effective divisor
of degree `e` on `ℙ¹_k` is represented by a nonzero degree `e` binary
form up to scalar. Write `N_e` for their number, including the one
divisor of degree zero. Factoring out the common divisor of a nonzero
tuple gives
`A_r = q^(−E_r) + (1 − q⁻¹) ∑_{e=0}^r N_e t^e B_{r−e}`.
The separate first term counts the zero tuple. The weighted divisor
series is `ζ_{ℙ¹}(t z) = 1 / ((1−t z)(1−q t z))`, where `z` marks
degree and the reciprocal identity is formal. This multiplication of
series retains the shifted counts `B_{r−e}`; it does not replace them
by `B_r`. The printed estimate is not valid in general, even in the
range `d + 1 < n` where the Euler product at its printed argument
converges.
-/

namespace OMA.S_mo_160695

variable (k : Type*) [Field k]

abbrev BinaryForms (r : ℕ) :=
  ↥(MvPolynomial.homogeneousSubmodule (Fin 2) k r)

abbrev CoefficientTuples (n r : ℕ) :=
  Fin (n + 1) → BinaryForms k r

def FermatEquation {n r : ℕ} (d : ℕ) (x : CoefficientTuples k n r) : Prop :=
  Finset.univ.sum
    (fun i : Fin (n + 1) => (x i : MvPolynomial (Fin 2) k) ^ d) = 0

def AffinePoints (n d r : ℕ) :=
  {x : CoefficientTuples k n r // FermatEquation k (n := n) (r := r) d x}

noncomputable def MapPoints (n d r : ℕ) :=
  {L : Projectivization k (CoefficientTuples k n r) //
    FermatEquation k (n := n) (r := r) d L.rep ∧
      ∀ g : MvPolynomial (Fin 2) k,
        (∀ i : Fin (n + 1), g ∣ (L.rep i : MvPolynomial (Fin 2) k)) → IsUnit g}

def affineExpectedDimension (n d r : ℕ) : ℤ :=
  ((r : ℤ) + 1) * ((n : ℤ) + 1) - ((r : ℤ) * (d : ℤ) + 1)

noncomputable def mapExpectedDimension (n d r : ℕ) : ℤ :=
  (Module.finrank k (CoefficientTuples k n r) : ℤ) - 1 -
    (Module.finrank k (BinaryForms k (r * d)) : ℤ)

noncomputable def normalizedAffineCount (n d r : ℕ) : ℝ :=
  (Nat.card (AffinePoints k n d r) : ℝ) /
    (Nat.card k : ℝ) ^ affineExpectedDimension n d r

noncomputable def normalizedMapCount (n d r : ℕ) : ℝ :=
  (Nat.card (MapPoints k n d r) : ℝ) /
    (Nat.card k : ℝ) ^ mapExpectedDimension k n d r

theorem main : ∀ (k : Type*) [Field k] [Finite k],
    let q : ℝ := Nat.card k
    (∀ n d : ℕ, 0 < d →
      let t : ℝ := q ^ ((d : ℤ) - (n : ℤ) - 1)
      let W : ℕ → ℝ := fun e =>
        (Nat.card (Projectivization k (BinaryForms k e)) : ℝ) * t ^ e
      (∀ r : ℕ, mapExpectedDimension k n d r = affineExpectedDimension n d r - 1) ∧
      (∀ r : ℕ, normalizedAffineCount k n d r =
        q ^ (-(affineExpectedDimension n d r)) +
          (1 - q⁻¹) * (Finset.range (r + 1)).sum
            (fun e => W e * normalizedMapCount k n d (r - e))) ∧
      ((1 - PowerSeries.monomial 1 t) * (1 - PowerSeries.monomial 1 (q * t)) *
        PowerSeries.mk W = 1)) ∧
    ¬ (∀ n d : ℕ, 0 < d → d + 1 < n →
      let z : ℝ := q ^ ((d : ℤ) - (n : ℤ))
      Asymptotics.IsBigO Filter.atTop
        (fun r : ℕ => normalizedAffineCount k n d r -
          (1 - q⁻¹) * normalizedMapCount k n d r * (1 / ((1 - z) * (1 - q * z))))
        (fun r : ℕ => q ^ ((r : ℤ) * ((d : ℤ) - (n : ℤ) - 1)))) := by
  sorry

end OMA.S_mo_160695
