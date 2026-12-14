import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Formality of the Symplectic de Rham DGLA (MO 162335)

On a `2n`-dimensional symplectic manifold `(M, ω)`, the de Rham differential `d` and the
Koszul-Brylinski symplectic codifferential `Δ = (-1)^(k+1) * d *` equip `(Ω*(M), d, Δ)` with
the structure of a differential Gerstenhaber-Batalin-Vilkovisky (dGBV) algebra, inducing a
differential graded Lie algebra (DGLA) bracket `[a, b] = (-1)^|a| (Δ(ab) - (Δa)b - (-1)^|a| a(Δb))`.

We formalize the Merkulov / Barannikov-Kontsevich formality criterion and the Kodaira-Thurston
obstruction answering MathOverflow 162335:
1. **Induced DGLA structure**: For any dGBV algebra `(A, d, Δ, ε)`, `d` is a graded derivation
   of the Gerstenhaber bracket, and `ker Δ` is a `d`-invariant DG Lie subalgebra whose bracket
   lands inside `im Δ`.
2. **`dΔ`-Lemma implies DGLA Formality (Merkulov / Barannikov-Kontsevich)**: Whenever
   `im d ∩ ker Δ = ker d ∩ im Δ = im (d ∘ Δ)` (equivalent to the Hard Lefschetz property on
   a compact symplectic manifold by Mathieu-Yan-Merkulov), the two-step zig-zag
   `(A, d, [·,·]) ← (ker Δ, d, [·,·]) → (H(A, Δ), 0, 0)` consists of strict DGLA
   quasi-isomorphisms, establishing DGLA formality and `H(A, d) ≃ H(A, Δ)`.
3. **Kodaira-Thurston Symplectic 4-Manifold Counterexample**: On the 16-dimensional exterior
   algebra model `Λ*(e₁, e₂, e₃, e₄)` with `d e₃ = e₁ ∧ e₂` and symplectic form
   `ω = e₁ ∧ e₄ + e₂ ∧ e₃`, the symplectic Hodge star `*` and `Δ = (-1)^(k+1) * d *` satisfy
   `d² = Δ² = dΔ + Δd = 0` and `dω = 0`, `ω ∧ ω ≠ 0`, while both Hard Lefschetz (`[e₂] ≠ 0`
   but `[ω ∧ e₂] = 0`) and the `dΔ`-lemma (`d ∘ Δ = 0` yet `e₁ ∧ e₂ ∈ im d ∩ im Δ`) fail.
-/

namespace OMA.S_mo_162335

/-- A differential Gerstenhaber-Batalin-Vilkovisky (dGBV) algebra `(A, d, Δ)` over `R`, encoded
via the grading parity involution `ε(a) = (-1)^|a| a`. -/
structure DGBVAlgebra (R A : Type*) [CommRing R] [Ring A] [Algebra R A] where
  d : A →ₗ[R] A
  Δ : A →ₗ[R] A
  ε : A →ₗ[R] A
  d_sq : ∀ a, d (d a) = 0
  Δ_sq : ∀ a, Δ (Δ a) = 0
  d_Δ_anticomm : ∀ a, d (Δ a) + Δ (d a) = 0
  ε_invol : ∀ a, ε (ε a) = a
  ε_mul : ∀ a b, ε (a * b) = ε a * ε b
  ε_d : ∀ a, ε (d a) = -d (ε a)
  ε_Δ : ∀ a, ε (Δ a) = -Δ (ε a)
  d_leibniz : ∀ a b, d (a * b) = d a * b + ε a * d b

/-- The Gerstenhaber-Koszul DGLA bracket induced by a dGBV algebra `(A, d, Δ, ε)`:
for homogeneous `a`, `[a, b] = Δ(ε(a) b) - Δ(ε(a)) b - a Δ(b)`. -/
def dgbvBracket {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (G : DGBVAlgebra R A) (a b : A) : A :=
  G.Δ (G.ε a * b) - G.Δ (G.ε a) * b - a * G.Δ b

/-- The `dΔ`-lemma (symplectic `dd^Λ`-lemma): `im d ∩ ker Δ = ker d ∩ im Δ = im (d ∘ Δ)`. -/
def SatisfiesDDLambdaLemma {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (G : DGBVAlgebra R A) : Prop :=
  LinearMap.range G.d ⊓ LinearMap.ker G.Δ = LinearMap.range (G.d.comp G.Δ) ∧
  LinearMap.ker G.d ⊓ LinearMap.range G.Δ = LinearMap.range (G.d.comp G.Δ)

/-- The `d`-cohomology `H(A, d) = ker d / im d` of a dGBV algebra. -/
abbrev dgbvCohomologyD {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (G : DGBVAlgebra R A) : Type _ :=
  LinearMap.ker G.d ⧸ (LinearMap.range G.d).comap (LinearMap.ker G.d).subtype

/-- The `Δ`-cohomology `H(A, Δ) = ker Δ / im Δ` of a dGBV algebra. -/
abbrev dgbvCohomologyΔ {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (G : DGBVAlgebra R A) : Type _ :=
  LinearMap.ker G.Δ ⧸ (LinearMap.range G.Δ).comap (LinearMap.ker G.Δ).subtype

/-- The `d`-cohomology `H(ker Δ, d)` of the DG Lie subalgebra `ker Δ`. -/
abbrev dgbvKerΔCohomologyD {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (G : DGBVAlgebra R A) : Type _ :=
  ↥(LinearMap.ker G.d ⊓ LinearMap.ker G.Δ) ⧸
    (LinearMap.range (G.d.domRestrict (LinearMap.ker G.Δ))).comap
      (LinearMap.ker G.d ⊓ LinearMap.ker G.Δ).subtype

/-- Popcount of a 4-bit mask representing a basis element of `Λ*(K^4)`. -/
def maskDeg (m : Fin 16) : ℕ :=
  (if (m.val / 1) % 2 = 1 then 1 else 0) +
  (if (m.val / 2) % 2 = 1 then 1 else 0) +
  (if (m.val / 4) % 2 = 1 then 1 else 0) +
  (if (m.val / 8) % 2 = 1 then 1 else 0)

/-- Sign of the exterior wedge product `e_a ∧ e_b` in `Λ*(K^4)` (`0` if overlapping). -/
def ktWedgeSign (a b : Fin 16) : ℤ :=
  if (a.val &&& b.val) ≠ 0 then 0
  else
    let inv :=
      (if (a.val / 2) % 2 = 1 ∧ (b.val / 1) % 2 = 1 then 1 else 0) +
      (if (a.val / 4) % 2 = 1 ∧ (b.val / 1) % 2 = 1 then 1 else 0) +
      (if (a.val / 4) % 2 = 1 ∧ (b.val / 2) % 2 = 1 then 1 else 0) +
      (if (a.val / 8) % 2 = 1 ∧ (b.val / 1) % 2 = 1 then 1 else 0) +
      (if (a.val / 8) % 2 = 1 ∧ (b.val / 2) % 2 = 1 then 1 else 0) +
      (if (a.val / 8) % 2 = 1 ∧ (b.val / 4) % 2 = 1 then 1 else 0)
    if inv % 2 = 0 then 1 else -1

/-- Exterior wedge product on `Λ*(K^4) ≅ (Fin 16 → K)`. -/
def ktWedge {K : Type*} [CommRing K] (u v : Fin 16 → K) : Fin 16 → K :=
  fun m => ∑ a : Fin 16, ∑ b : Fin 16,
    if (a.val ||| b.val) = m.val then (ktWedgeSign a b : K) * u a * v b else 0

/-- The Kodaira-Thurston differential `d` on `Λ*(K^4)` (`d e₃ = e₁ ∧ e₂`, `d(e₃ ∧ e₄) = e₁ ∧ e₂ ∧ e₄`). -/
def ktD {K : Type*} [CommRing K] (u : Fin 16 → K) : Fin 16 → K :=
  fun m =>
    if m.val = 3 then u ⟨4, by omega⟩
    else if m.val = 11 then u ⟨12, by omega⟩
    else 0

/-- The symplectic Hodge star `*` on `Λ*(K^4)` with respect to `ω = e₁ ∧ e₄ + e₂ ∧ e₃`. -/
def ktStar {K : Type*} [CommRing K] (u : Fin 16 → K) : Fin 16 → K :=
  fun m => match m.val with
    | 0 => u ⟨15, by omega⟩
    | 1 => -u ⟨11, by omega⟩
    | 2 => u ⟨7, by omega⟩
    | 3 => -u ⟨3, by omega⟩
    | 4 => -u ⟨13, by omega⟩
    | 5 => u ⟨5, by omega⟩
    | 6 => u ⟨9, by omega⟩
    | 7 => u ⟨2, by omega⟩
    | 8 => u ⟨14, by omega⟩
    | 9 => u ⟨6, by omega⟩
    | 10 => u ⟨10, by omega⟩
    | 11 => -u ⟨1, by omega⟩
    | 12 => -u ⟨12, by omega⟩
    | 13 => -u ⟨4, by omega⟩
    | 14 => u ⟨8, by omega⟩
    | 15 => u ⟨0, by omega⟩
    | _ => 0

/-- The Koszul-Brylinski symplectic codifferential `Δ = (-1)^(k+1) * d *` on `Λ*(K^4)`. -/
def ktDelta {K : Type*} [CommRing K] (u : Fin 16 → K) : Fin 16 → K :=
  ktStar (ktD (ktStar (fun m => if (maskDeg m + 1) % 2 = 0 then u m else -u m)))

/-- The symplectic 2-form `ω = e₁ ∧ e₄ + e₂ ∧ e₃` on the Kodaira-Thurston minimal model. -/
def ktOmega (K : Type*) [CommRing K] : Fin 16 → K :=
  fun m => if m.val = 9 ∨ m.val = 6 then 1 else 0

/-- Basis element `e_m` in `Λ*(K^4)`. -/
def ktBasis (K : Type*) [CommRing K] (m : Fin 16) : Fin 16 → K :=
  fun i => if i = m then 1 else 0

/-- Main theorem for MO 162335:
1. Induced DGLA structure on any dGBV algebra `(A, d, Δ, ε)` and on its subalgebra `ker Δ`.
2. Merkulov / Barannikov-Kontsevich formality theorem: the `dΔ`-lemma yields a two-step zig-zag
   of strict DGLA quasi-isomorphisms `(A, d, [·,·]) ← (ker Δ, d, [·,·]) → (H(A, Δ), 0, 0)`.
3. Kodaira-Thurston symplectic 4-manifold counterexample: `d² = Δ² = dΔ + Δd = 0`, `dω = 0`,
   `ω ∧ ω ≠ 0`, while both Hard Lefschetz and the `dΔ`-lemma fail explicitly. -/
theorem main :
    (∀ (R A : Type) [CommRing R] [Ring A] [Algebra R A] (G : DGBVAlgebra R A),
      (∀ a b : A, G.d (dgbvBracket G a b) =
        dgbvBracket G (G.d a) b - dgbvBracket G (G.ε a) (G.d b)) ∧
      (∀ a ∈ LinearMap.ker G.Δ, G.d a ∈ LinearMap.ker G.Δ ∧ G.ε a ∈ LinearMap.ker G.Δ) ∧
      (∀ a ∈ LinearMap.ker G.Δ, ∀ b ∈ LinearMap.ker G.Δ,
        dgbvBracket G a b = G.Δ (G.ε a * b) ∧ dgbvBracket G a b ∈ LinearMap.ker G.Δ)) ∧
    (∀ (R A : Type) [CommRing R] [Ring A] [Algebra R A] (G : DGBVAlgebra R A),
      SatisfiesDDLambdaLemma G →
      (∃ H_ι : dgbvKerΔCohomologyD G ≃ₗ[R] dgbvCohomologyD G,
        ∀ x : ↥(LinearMap.ker G.d ⊓ LinearMap.ker G.Δ),
          H_ι (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨x.1, x.2.1⟩) ∧
      (let q : LinearMap.ker G.Δ →ₗ[R] dgbvCohomologyΔ G :=
          Submodule.mkQ ((LinearMap.range G.Δ).comap (LinearMap.ker G.Δ).subtype);
        (∀ (x : LinearMap.ker G.Δ) (hx : G.d x.1 ∈ LinearMap.ker G.Δ),
          q ⟨G.d x.1, hx⟩ = 0) ∧
        (∀ (x y : LinearMap.ker G.Δ) (hxy : dgbvBracket G x.1 y.1 ∈ LinearMap.ker G.Δ),
          q ⟨dgbvBracket G x.1 y.1, hxy⟩ = 0) ∧
        ∃ H_q : dgbvKerΔCohomologyD G ≃ₗ[R] dgbvCohomologyΔ G,
          ∀ x : ↥(LinearMap.ker G.d ⊓ LinearMap.ker G.Δ),
            H_q (Submodule.Quotient.mk x) = q ⟨x.1, x.2.2⟩)) ∧
    (∀ (K : Type) [CommRing K], (2 : K) ≠ 0 →
      (∀ u : Fin 16 → K, ktD (ktD u) = 0 ∧ ktStar (ktStar u) = u ∧
        ktDelta (ktDelta u) = 0 ∧ ktD (ktDelta u) + ktDelta (ktD u) = 0 ∧
        ktD (ktDelta u) = 0) ∧
      (ktD (ktOmega K) = 0 ∧ ktWedge (ktOmega K) (ktOmega K) ≠ 0) ∧
      (ktD (ktBasis K ⟨2, by omega⟩) = 0 ∧
        (∀ u : Fin 16 → K, ktD u ≠ ktBasis K ⟨2, by omega⟩) ∧
        ktWedge (ktOmega K) (ktBasis K ⟨2, by omega⟩) = ktD (fun m => -ktBasis K ⟨12, by omega⟩ m)) ∧
      (ktBasis K ⟨3, by omega⟩ ≠ 0 ∧
        ktBasis K ⟨3, by omega⟩ = ktD (ktBasis K ⟨4, by omega⟩) ∧
        ktBasis K ⟨3, by omega⟩ = ktDelta (ktBasis K ⟨13, by omega⟩) ∧
        ktDelta (ktBasis K ⟨3, by omega⟩) = 0 ∧
        ∀ u : Fin 16 → K, ktD (ktDelta u) ≠ ktBasis K ⟨3, by omega⟩)) := by
  sorry

end OMA.S_mo_162335
