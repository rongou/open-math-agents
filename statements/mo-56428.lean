import Mathlib

/-!
# What are the endomorphisms of Drinfeld’s special formal O_D-modules?

Source: https://mathoverflow.net/questions/56428
Credit: @bufoproover

Let K be a finite field of cardinality q, let d ≥ 1, let L be the extension of
K of cardinality q^d, and let k be an algebraic closure containing L. Put
F = K((π)), and let D be the central division algebra over F of invariant 1/d.
Its maximal order is generated over K[[π]] by L and Π, with Π^d = π and
Πζ = ζ^q Π for ζ in L.

The question concerns the particular special formal O_D-module X of F-height
d² given by the coordinatewise additive formal group over k. Its coordinates
are numbered 0 through d − 1. The action of Π sends
(T₀, …, T_{d−1}) to (T₁, …, T_{d−1}, T₀^(q^d)), and ζ in L acts on
coordinate i by multiplication by ζ^(q^i). An endomorphism is a tuple of formal
power series over k with zero constant terms, additive as a formal identity
in two independent tuples of variables, and commuting with Π and every ζ in
L. These commutation conditions suffice for the full action: Π^d acts as π,
and its iterates tend to zero in the formal power series topology.

The source notes that inverting π gives M_d(F) and asks which integral order
occurs and whether every endomorphism can be exhibited in coordinates. The
order in the statement is the inverse image, under reduction modulo π, of
the regular representation of L in End_K(L). In a K-basis of L this is an
order in M_d(K[[π]]). Its elements are series A with coefficients in End_K(L)
whose constant coefficient is multiplication by an element of L. Addition
of coordinate tuples is componentwise, and multiplication is composition
with the left factor applied last.

For the coordinate description, put r_j = (d − j) mod d. For each A and every
m ≥ 0, write its coefficient at π^m as a sum of maps
x ↦ c_{j,n} x^(q^r_j), using n = m for j = 0 and n = m − 1 for j > 0.
The terms with j > 0 are omitted when m = 0. The coefficients c_{j,n} are in
L, with 0 ≤ j < d and n ≥ 0, and are uniquely determined. In output coordinate
i the coefficient c_{j,n} occurs on the monomial in the single variable
T_{(i+j) mod d} of exponent q^(d*n + r_j + d*((i+j)/d)), where the division
is integer division. All other coefficients vanish. Under this description
π times the identity corresponds to the coordinatewise q^d-power map.
-/

namespace OMA.S_mo_56428

open scoped BigOperators

abbrev Coordinates (d : ℕ) (k : Type*) :=
  Fin d → MvPowerSeries (Fin d) k

noncomputable def compose {d : ℕ} {k : Type*} [Field k]
    (f g : Coordinates d k) : Coordinates d k :=
  fun i => MvPowerSeries.subst g (f i)

noncomputable def piAction {d : ℕ} {k : Type*} [Field k]
    (q : ℕ) (hd : 0 < d) : Coordinates d k :=
  fun i =>
    if h : i.val + 1 < d then MvPowerSeries.X ⟨i.val + 1, h⟩
    else MvPowerSeries.X ⟨0, hd⟩ ^ (q ^ d)

noncomputable def zetaAction {d : ℕ} {L k : Type*} [Field L] [Field k]
    [Algebra L k] (q : ℕ) (ζ : L) : Coordinates d k :=
  fun i => MvPowerSeries.C ((algebraMap L k ζ) ^ (q ^ i.val)) * MvPowerSeries.X i

def IsEndomorphism {d : ℕ} {L k : Type*} [Field L] [Field k] [Algebra L k]
    (q : ℕ) (hd : 0 < d) (f : Coordinates d k) : Prop :=
  let x : Fin d → MvPowerSeries (Fin d ⊕ Fin d) k :=
    fun j => MvPowerSeries.X (Sum.inl j)
  let y : Fin d → MvPowerSeries (Fin d ⊕ Fin d) k :=
    fun j => MvPowerSeries.X (Sum.inr j)
  (∀ i, MvPowerSeries.constantCoeff (f i) = 0) ∧
  (∀ i,
    MvPowerSeries.subst (fun j => x j + y j) (f i) =
      MvPowerSeries.subst x (f i) + MvPowerSeries.subst y (f i)) ∧
  compose f (piAction q hd) = compose (piAction q hd) f ∧
  ∀ ζ : L, compose f (zetaAction q ζ) = compose (zetaAction q ζ) f

noncomputable def integralOrder (K L : Type*) [Field K] [Field L] [Algebra K L] :
    Subring (PowerSeries (Module.End K L)) :=
  Subring.comap PowerSeries.constantCoeff (Algebra.lmul K L).toRingHom.range

noncomputable def coordinateMonomial {d : ℕ} (q : ℕ) (hd : 0 < d)
    (i j : Fin d) (n : ℕ) : Fin d →₀ ℕ :=
  Finsupp.single ⟨(i.val + j.val) % d, Nat.mod_lt _ hd⟩
    (q ^ (d * n + (d - j.val) % d + d * ((i.val + j.val) / d)))

def HasCoordinateFormula {d : ℕ} {L k : Type*} [Field L] [Field k] [Algebra L k]
    (q : ℕ) (hd : 0 < d) (f : Coordinates d k) (c : Fin d → ℕ → L) : Prop :=
  (∀ i j n,
    MvPowerSeries.coeff (coordinateMonomial q hd i j n) (f i) =
      algebraMap L k (c j n)) ∧
  (∀ (i : Fin d) (m : Fin d →₀ ℕ),
    (∀ j n, m ≠ coordinateMonomial q hd i j n) →
      MvPowerSeries.coeff m (f i) = 0)

theorem main :
    ∀ (d : ℕ) (hd : 0 < d) (K L k : Type*)
      [Field K] [Field L] [Field k] [Fintype K] [Fintype L]
      [Algebra K L] [Algebra L k] [IsAlgClosure L k],
      Fintype.card L = Fintype.card K ^ d →
      let q := Fintype.card K
      ∃ e : ↥(integralOrder K L) ≃
          {f : Coordinates d k // IsEndomorphism (L := L) q hd f},
        (e 1).val = (fun i => MvPowerSeries.X i) ∧
        (∀ A B, (e (A + B)).val = (e A).val + (e B).val ∧
          (e (A * B)).val = compose (e A).val (e B).val) ∧
        ∀ A, ∃! c : Fin d → ℕ → L,
          (∀ (m : ℕ) (x : L),
            (PowerSeries.coeff m A.val) x =
              ∑ j : Fin d,
                if j.val = 0 then c j m * x
                else if m = 0 then 0
                else c j (m - 1) * x ^ (q ^ ((d - j.val) % d))) ∧
          HasCoordinateFormula q hd (e A).val c := by
  sorry

end OMA.S_mo_56428
