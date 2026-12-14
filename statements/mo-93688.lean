import Mathlib

/-!
# MathOverflow 93688: Explicit localization short exact sequence of D-modules on A^1

In MO 93688 ("Distinguished triangle of closed - open partition, for D-modules"), the author
asks for the explicit description of the localization short exact sequence of D-modules on
the affine line `X = A^1` with origin `Z = {0}` and complement `U = A^1 \ {0}`:

  `0 -> O -> j_* O_U -> Delta -> 0`

where `O = k[x]` is the polynomial D-module, `j_* O_U = k[x, x^{-1}]` is the Laurent
polynomial D-module, and `Delta = \bigoplus_{m >= 0} k * d^m delta` is the delta-function
D-module supported at the origin.

We formalize modules over the first Weyl algebra `D = k<x, d> / ([d, x] = 1)` over a
characteristic-zero field `k`, construct `O`, `j_* O_U`, and `Delta`, and prove that the
explicit connecting map `pi : j_* O_U -> Delta` sending `x^n |-> 0` for `n >= 0` and
`x^{-(m+1)} |-> ((-1)^m / m!) * d^m delta` for `m >= 0` is a surjective D-module
homomorphism whose kernel equals the image of the injective D-module inclusion `O -> j_* O_U`.
-/

namespace OMA.S_mo_93688

/-- A module over the first Weyl algebra `k<x, d> / ([d, x] = 1)`, given by two `k`-linear
endomorphisms `actX` and `actD` satisfying `actD (actX v) - actX (actD v) = v`. -/
structure WeylModule (k : Type) [Field k] (M : Type) [AddCommGroup M] [Module k M] where
  actX : M →ₗ[k] M
  actD : M →ₗ[k] M
  comm : ∀ v : M, actD (actX v) - actX (actD v) = v

/-- A `k`-linear map between Weyl modules that intertwines `actX` and `actD`. -/
def IsWeylHom {k : Type} [Field k] {M N : Type} [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N]
    (WM : WeylModule k M) (WN : WeylModule k N) (f : M →ₗ[k] N) : Prop :=
  (∀ v, f (WM.actX v) = WN.actX (f v)) ∧ (∀ v, f (WM.actD v) = WN.actD (f v))

/-- The polynomial D-module `O = k[x]`, represented as `ℕ →₀ k` with basis `e_n = x^n`. -/
noncomputable def polyX (k : Type) [Field k] : (ℕ →₀ k) →ₗ[k] (ℕ →₀ k) :=
  Finsupp.lsum k fun n => LinearMap.toSpanSingleton k (ℕ →₀ k) (Finsupp.single (n + 1) 1)

noncomputable def polyD (k : Type) [Field k] : (ℕ →₀ k) →ₗ[k] (ℕ →₀ k) :=
  Finsupp.lsum k fun n =>
    match n with
    | 0 => 0
    | m + 1 => LinearMap.toSpanSingleton k (ℕ →₀ k) (Finsupp.single m ((m + 1 : ℕ) : k))

/-- The Laurent polynomial D-module `j_* O_U = k[x, x^{-1}]`, represented as `ℤ →₀ k`. -/
noncomputable def laurentX (k : Type) [Field k] : (ℤ →₀ k) →ₗ[k] (ℤ →₀ k) :=
  Finsupp.lsum k fun n => LinearMap.toSpanSingleton k (ℤ →₀ k) (Finsupp.single (n + 1) 1)

noncomputable def laurentD (k : Type) [Field k] : (ℤ →₀ k) →ₗ[k] (ℤ →₀ k) :=
  Finsupp.lsum k fun n => LinearMap.toSpanSingleton k (ℤ →₀ k) (Finsupp.single (n - 1) (n : k))

/-- The delta-function D-module `Delta = \bigoplus_{m >= 0} k * d^m delta`, represented as `ℕ →₀ k`. -/
noncomputable def deltaX (k : Type) [Field k] : (ℕ →₀ k) →ₗ[k] (ℕ →₀ k) :=
  Finsupp.lsum k fun m =>
    match m with
    | 0 => 0
    | r + 1 => LinearMap.toSpanSingleton k (ℕ →₀ k) (Finsupp.single r (-((r + 1 : ℕ) : k)))

noncomputable def deltaD (k : Type) [Field k] : (ℕ →₀ k) →ₗ[k] (ℕ →₀ k) :=
  Finsupp.lsum k fun m => LinearMap.toSpanSingleton k (ℕ →₀ k) (Finsupp.single (m + 1) 1)

/-- The canonical inclusion `O -> j_* O_U` sending `x^n |-> x^n`. -/
noncomputable def iota (k : Type) [Field k] : (ℕ →₀ k) →ₗ[k] (ℤ →₀ k) :=
  Finsupp.lsum k fun n => LinearMap.toSpanSingleton k (ℤ →₀ k) (Finsupp.single (n : ℤ) 1)

/-- The explicit connecting map `pi : j_* O_U -> Delta` sending `x^n |-> 0` for `n >= 0`
and `x^{-(m+1)} |-> ((-1)^m / m!) * d^m delta` for `m >= 0`. -/
noncomputable def pi (k : Type) [Field k] : (ℤ →₀ k) →ₗ[k] (ℕ →₀ k) :=
  Finsupp.lsum k fun n =>
    match n with
    | Int.ofNat _ => 0
    | Int.negSucc m =>
      LinearMap.toSpanSingleton k (ℕ →₀ k)
        (Finsupp.single m (((-1 : k) ^ m) / (Nat.factorial m : k)))

/-- Over any field `k` of characteristic zero, `O`, `j_* O_U`, and `Delta` are Weyl modules
and `0 -> O --iota--> j_* O_U --pi--> Delta -> 0` is a short exact sequence of Weyl modules. -/
theorem main :
    ∀ (k : Type) [Field k] [CharZero k],
      ∃ (WO : WeylModule k (ℕ →₀ k))
        (WL : WeylModule k (ℤ →₀ k))
        (WD : WeylModule k (ℕ →₀ k)),
        WO.actX = polyX k ∧ WO.actD = polyD k ∧
        WL.actX = laurentX k ∧ WL.actD = laurentD k ∧
        WD.actX = deltaX k ∧ WD.actD = deltaD k ∧
        IsWeylHom WO WL (iota k) ∧
        IsWeylHom WL WD (pi k) ∧
        Function.Injective (iota k) ∧
        Function.Surjective (pi k) ∧
        LinearMap.ker (pi k) = LinearMap.range (iota k) := by
  sorry

end OMA.S_mo_93688
