import Mathlib

namespace OMA.S_mo_91683

open scoped TensorProduct

/-- The coordinate Hopf algebra of the group scheme `mu_n` over a commutative ring `R`,
modeled as the group algebra `R[ZMod n]`, canonically isomorphic to `R[T]/(T^n - 1)`. -/
abbrev muAlg (R : Type) [CommRing R] (n : ℕ) : Type :=
  AddMonoidAlgebra R (ZMod n)

/-- The canonical group-like generator corresponding to the residue class of `T`
in `R[T]/(T^n - 1)`. -/
noncomputable def muGen (R : Type) [CommRing R] (n : ℕ) : muAlg R n :=
  AddMonoidAlgebra.single (1 : ZMod n) (1 : R)

/-- The comultiplication `Delta : O(mu_n) -> O(mu_n) tensor O(mu_n)` dual to multiplication
on `mu_n`, sending each group-like basis element `e_m` to `e_m tensor e_m`. -/
noncomputable def muComul (R : Type) [CommRing R] (n : ℕ) :
    muAlg R n →ₐ[R] muAlg R n ⊗[R] muAlg R n :=
  AddMonoidAlgebra.lift R (muAlg R n ⊗[R] muAlg R n) (ZMod n)
    (((Algebra.TensorProduct.includeLeft :
          muAlg R n →ₐ[R] muAlg R n ⊗[R] muAlg R n).toMonoidHom.comp
        (AddMonoidAlgebra.of R (ZMod n))) *
      ((Algebra.TensorProduct.includeRight :
          muAlg R n →ₐ[R] muAlg R n ⊗[R] muAlg R n).toMonoidHom.comp
        (AddMonoidAlgebra.of R (ZMod n))))

/-- The counit `epsilon : O(mu_n) -> R` dual to the identity section of `mu_n`,
sending each group-like basis element `e_m` to `1`. -/
noncomputable def muCounit (R : Type) [CommRing R] (n : ℕ) : muAlg R n →ₐ[R] R :=
  AddMonoidAlgebra.lift R R (ZMod n) (1 : Multiplicative (ZMod n) →* R)

/-- An affine `mu_n`-torsor `Spec B -> Spec R` for the flat (fpqc) topology:
a faithfully flat `R`-algebra `B` equipped with a coassociative, counital `O(mu_n)`-coaction
whose shear map `B tensor_R B -> B tensor_R O(mu_n)`, `b1 tensor b2 |-> (b1 tensor 1) * coact b2`,
is an `R`-algebra isomorphism. -/
structure MuTorsor (R : Type) [CommRing R] (n : ℕ) (B : Type) [CommRing B] [Algebra R B] where
  faithfullyFlat : Module.FaithfullyFlat R B
  coact : B →ₐ[R] B ⊗[R] muAlg R n
  coassoc :
    (Algebra.TensorProduct.assoc R R R B (muAlg R n) (muAlg R n)).toAlgHom.comp
      ((Algebra.TensorProduct.map coact (AlgHom.id R (muAlg R n))).comp coact) =
    (Algebra.TensorProduct.map (AlgHom.id R B) (muComul R n)).comp coact
  counit :
    (Algebra.TensorProduct.rid R R B).toAlgHom.comp
      ((Algebra.TensorProduct.map (AlgHom.id R B) (muCounit R n)).comp coact) =
    AlgHom.id R B
  shearEquiv : (B ⊗[R] B) ≃ₐ[R] (B ⊗[R] muAlg R n)
  shearEquiv_tmul : ∀ b₁ b₂ : B,
    shearEquiv (b₁ ⊗ₜ[R] b₂) = (b₁ ⊗ₜ[R] (1 : muAlg R n)) * coact b₂

/-- Pullback `p12^* : O(P x_X P) -> O(P x_X P x_X P)`, sending `x tensor y` to `(x tensor y) tensor 1`. -/
noncomputable def p12Star (R B : Type) [CommRing R] [CommRing B] [Algebra R B] :
    (B ⊗[R] B) →ₐ[R] ((B ⊗[R] B) ⊗[R] B) :=
  Algebra.TensorProduct.includeLeft

/-- Pullback `p23^* : O(P x_X P) -> O(P x_X P x_X P)`, sending `x tensor y` to `(1 tensor x) tensor y`. -/
noncomputable def p23Star (R B : Type) [CommRing R] [CommRing B] [Algebra R B] :
    (B ⊗[R] B) →ₐ[R] ((B ⊗[R] B) ⊗[R] B) :=
  (Algebra.TensorProduct.assoc R R R B B B).symm.toAlgHom.comp
    Algebra.TensorProduct.includeRight

/-- Pullback `p13^* : O(P x_X P) -> O(P x_X P x_X P)`, sending `x tensor y` to `(x tensor 1) tensor y`. -/
noncomputable def p13Star (R B : Type) [CommRing R] [CommRing B] [Algebra R B] :
    (B ⊗[R] B) →ₐ[R] ((B ⊗[R] B) ⊗[R] B) :=
  Algebra.TensorProduct.map
    (Algebra.TensorProduct.includeLeft : B →ₐ[R] B ⊗[R] B) (AlgHom.id R B)

/-- The canonical element `a in B tensor_R B = O(P x_X P)` obtained as the image of `T`
under the torsor isomorphism `P x_X P ~ P x_X mu_n`. -/
noncomputable def torsorCocycle {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    {n : ℕ} (T : MuTorsor R n B) : B ⊗[R] B :=
  T.shearEquiv.symm ((1 : B) ⊗ₜ[R] muGen R n)

/-- The `R`-module obtained via fpqc descent from the automorphism of `O_{P x_X P}`
given by multiplication with `a = torsorCocycle T`:
`L_a = { b in B | 1 tensor b = a * (b tensor 1) in B tensor_R B }`. -/
noncomputable def descendedLineBundle {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    {n : ℕ} (T : MuTorsor R n B) : Submodule R B :=
  LinearMap.ker
    ((Algebra.TensorProduct.includeRight : B →ₐ[R] B ⊗[R] B).toLinearMap -
      (LinearMap.mulLeft R (torsorCocycle T)).comp
        (Algebra.TensorProduct.includeLeft : B →ₐ[R] B ⊗[R] B).toLinearMap)

/-- The Kummer `R`-algebra `R[T]/(T^n - u)` attached to a unit `u in R^x`. -/
abbrev kummerAlg (R : Type) [CommRing R] (n : ℕ) (u : Rˣ) : Type :=
  AdjoinRoot (Polynomial.X ^ n - Polynomial.C (u : R))

/-- Classification of affine `mu_n`-torsors and verification of the fpqc descent cocycle
(Milne, Etale Cohomology, III.4, p. 125; MathOverflow 91683).

For every commutative ring `R` and every positive integer `n`:
1. The Hopf algebra `muAlg R n = R[ZMod n]` is canonically isomorphic as an `R`-algebra
   to `R[T]/(T^n - 1)`.
2. For every affine `mu_n`-torsor `T` on `Spec B -> Spec R`, the element `a = torsorCocycle T`
   in `B tensor_R B` is an `n`-th root of unity (`a^n = 1`) satisfying the fpqc 1-cocycle
   condition `p12^*(a) * p23^*(a) = p13^*(a)` in `(B tensor_R B) tensor_R B`; its descended
   `R`-module `L = descendedLineBundle T` coincides with the weight-1 eigenspace
   `{ b in B | coact b = b tensor T }`, is locally trivial of rank 1 over the fpqc cover `B`
   (`B tensor_R L ~ B` via multiplication), and carries a canonical trivialization
   `phi : L^{tensor n} ~ R` induced from `n`-fold multiplication in `B`.
3. Conversely, for every unit `u in R^x`, the Kummer algebra `R[T]/(T^n - u)` carries a
   `mu_n`-torsor structure whose descended line bundle contains the root generator `alpha`
   with `alpha^n = u`, and whose canonical trivialization `L^{tensor n} ~ R` sends
   `alpha^{tensor n}` to `u`. -/
theorem main :
    ∀ (R : Type) [CommRing R] (n : ℕ) [NeZero n],
      Nonempty (muAlg R n ≃ₐ[R] AdjoinRoot (Polynomial.X ^ n - (1 : Polynomial R))) ∧
      (∀ (B : Type) [CommRing B] [Algebra R B] (T : MuTorsor R n B),
        (torsorCocycle T) ^ n = 1 ∧
        p12Star R B (torsorCocycle T) * p23Star R B (torsorCocycle T) =
          p13Star R B (torsorCocycle T) ∧
        (∀ b : B, b ∈ descendedLineBundle T ↔ T.coact b = b ⊗ₜ[R] muGen R n) ∧
        (∃ e : (B ⊗[R] descendedLineBundle T) ≃ₗ[B] B,
          ∀ (b : B) (x : descendedLineBundle T), e (b ⊗ₜ[R] x) = b * x.1) ∧
        (∃ phi : (PiTensorProduct R (fun _ : Fin n => descendedLineBundle T)) ≃ₗ[R] R,
          ∀ f : Fin n → descendedLineBundle T,
            algebraMap R B (phi (PiTensorProduct.tprod R f)) = ∏ i : Fin n, (f i).1)) ∧
      (∀ (u : Rˣ),
        ∃ (T : MuTorsor R n (kummerAlg R n u))
          (hmem : AdjoinRoot.root (Polynomial.X ^ n - Polynomial.C (u : R)) ∈
            descendedLineBundle T)
          (phi : (PiTensorProduct R (fun _ : Fin n => descendedLineBundle T)) ≃ₗ[R] R),
          (∀ f : Fin n → descendedLineBundle T,
            algebraMap R (kummerAlg R n u) (phi (PiTensorProduct.tprod R f)) =
              ∏ i : Fin n, (f i).1) ∧
          phi (PiTensorProduct.tprod R
            (fun _ : Fin n =>
              ⟨AdjoinRoot.root (Polynomial.X ^ n - Polynomial.C (u : R)), hmem⟩)) = (u : R)) := by
  sorry

end OMA.S_mo_91683
