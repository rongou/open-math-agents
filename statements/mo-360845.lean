import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Kaehler.Basic

namespace OMA.S_mo_360845

open MvPolynomial

/-- The free `S`-module `⨁_{a ∈ S} S[a]` with relations of the Kähler differential coequalizer:
`[a + b] - [a] - [b]`, `[f * g] - f • [g] - g • [f]`, and `[algebraMap R S r]`. -/
noncomputable def coeqRel (R S : Type) [CommRing R] [CommRing S] [Algebra R S] :
    Submodule S (S →₀ S) :=
  Submodule.span S
    (Set.range (fun p : S × S =>
        Finsupp.single (p.1 + p.2) (1 : S) - Finsupp.single p.1 1 - Finsupp.single p.2 1) ∪
     Set.range (fun p : S × S =>
        Finsupp.single (p.1 * p.2) (1 : S) - p.1 • Finsupp.single p.2 1 - p.2 • Finsupp.single p.1 1) ∪
     Set.range (fun r : R =>
        Finsupp.single (algebraMap R S r) (1 : S)))

/-- The coequalizer presentation of `Ω_{S/R}` given in the problem statement. -/
abbrev coeqKaehler (R S : Type) [CommRing R] [CommRing S] [Algebra R S] : Type :=
  (S →₀ S) ⧸ coeqRel R S

/-- The `R`-module profunctor `P(m, n) = ⨁_{φ : R[x₁,…,xₘ] →ₐ[R] S} (Fin n → R[x₁,…,xₙ])`
on the category of finitely generated polynomial `R`-algebras, defined without referencing
`KaehlerDifferential R S`. -/
abbrev PolyProfunctor (R S : Type) [CommRing R] [CommRing S] [Algebra R S] (m n : ℕ) : Type :=
  (MvPolynomial (Fin m) R →ₐ[R] S) →₀ (Fin n → MvPolynomial (Fin n) R)

/-- Contravariant action of an `R`-algebra map `f : R[x₁,…,xₙ] →ₐ[R] R[y₁,…,yₘ]` on the first
variable of `PolyProfunctor R S` by precomposition. -/
noncomputable def polyMapLeft {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    {n m k : ℕ} (f : MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin m) R) :
    PolyProfunctor R S m k →ₗ[R] PolyProfunctor R S n k :=
  Finsupp.lmapDomain (Fin k → MvPolynomial (Fin k) R) R
    (fun ψ : MvPolynomial (Fin m) R →ₐ[R] S => ψ.comp f)

/-- Formal Jacobian pushforward on polynomial `1`-forms `Fin n → R[x₁,…,xₙ]` induced by
`f : R[x₁,…,xₙ] →ₐ[R] R[y₁,…,yₘ]` via formal partial derivatives `MvPolynomial.pderiv`. -/
noncomputable def polyJacobian {R : Type} [CommRing R] {n m : ℕ}
    (f : MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin m) R) :
    (Fin n → MvPolynomial (Fin n) R) →ₗ[R] (Fin m → MvPolynomial (Fin m) R) where
  toFun v j := ∑ i : Fin n, f (v i) * MvPolynomial.pderiv j (f (X i))
  map_add' u v := by
    ext j
    simp [map_add, add_mul, Finset.sum_add_distrib]
  map_smul' r v := by
    ext j
    simp [Finset.mul_sum, Algebra.smul_def, mul_assoc]

/-- Covariant action of `f : R[x₁,…,xₙ] →ₐ[R] R[y₁,…,yₘ]` on the second variable of
`PolyProfunctor R S` via `polyJacobian f`. -/
noncomputable def polyMapRight {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    {k n m : ℕ} (f : MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin m) R) :
    PolyProfunctor R S k n →ₗ[R] PolyProfunctor R S k m :=
  Finsupp.mapRange.linearMap (polyJacobian f)

/-- The canonical evaluation wedge `P(n, n) →ₗ[R] Ω_{S/R}` sending `(φ, v)` to
`∑ i, φ (v i) • D (φ (X i))`. -/
noncomputable def polyCoendWedge (R S : Type) [CommRing R] [CommRing S] [Algebra R S] (n : ℕ) :
    PolyProfunctor R S n n →ₗ[R] KaehlerDifferential R S :=
  Finsupp.lsum R fun φ =>
    { toFun := fun v => ∑ i : Fin n, φ (v i) • KaehlerDifferential.D R S (φ (X i))
      map_add' := fun u v => by
        simp [map_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        simp [Finset.smul_sum, Algebra.smul_def, mul_smul] }

/-- Elements of the end `∫_{M ∈ Mod_S} Hom_S(Der_R(S, M), M)`: natural transformations
`Der_R(S, -) ⇒ Id_{Mod_S}` defined purely in terms of `Derivation R S -`. -/
structure DerNatTrans (R S : Type) [CommRing R] [CommRing S] [Algebra R S] : Type 1 where
  app : ∀ (M : Type) [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M],
    Derivation R S M → M
  naturality : ∀ {M N : Type} [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]
    (f : M →ₗ[S] N) (D : Derivation R S M),
    app N (f.compDer D) = f (app M D)

instance {R S : Type} [CommRing R] [CommRing S] [Algebra R S] :
    AddCommGroup (DerNatTrans R S) where
  add η θ :=
    { app := fun M _ _ _ _ D => η.app M D + θ.app M D
      naturality := fun {M N} _ _ _ _ _ _ _ _ f D => by
        rw [η.naturality f D, θ.naturality f D, map_add] }
  zero :=
    { app := fun _ _ _ _ _ _ => 0
      naturality := fun {M N} _ _ _ _ _ _ _ _ f _ => by rw [map_zero] }
  neg η :=
    { app := fun M _ _ _ _ D => -(η.app M D)
      naturality := fun {M N} _ _ _ _ _ _ _ _ f D => by rw [η.naturality f D, map_neg] }
  nsmul n η :=
    { app := fun M _ _ _ _ D => n • η.app M D
      naturality := fun {M N} _ _ _ _ _ _ _ _ f D => by rw [η.naturality f D, map_nsmul] }
  zsmul n η :=
    { app := fun M _ _ _ _ D => n • η.app M D
      naturality := fun {M N} _ _ _ _ _ _ _ _ f D => by rw [η.naturality f D, map_zsmul] }
  add_assoc a b c := by
    have hext : ∀ x y : DerNatTrans R S, x.app = y.app → x = y := fun x y h => by
      cases x; cases y; cases h; rfl
    apply hext; funext M _ _ _ _ D; exact add_assoc _ _ _
  zero_add a := by
    have hext : ∀ x y : DerNatTrans R S, x.app = y.app → x = y := fun x y h => by
      cases x; cases y; cases h; rfl
    apply hext; funext M _ _ _ _ D; exact zero_add _
  add_zero a := by
    have hext : ∀ x y : DerNatTrans R S, x.app = y.app → x = y := fun x y h => by
      cases x; cases y; cases h; rfl
    apply hext; funext M _ _ _ _ D; exact add_zero _
  neg_add_cancel a := by
    have hext : ∀ x y : DerNatTrans R S, x.app = y.app → x = y := fun x y h => by
      cases x; cases y; cases h; rfl
    apply hext; funext M _ _ _ _ D; exact neg_add_cancel _
  add_comm a b := by
    have hext : ∀ x y : DerNatTrans R S, x.app = y.app → x = y := fun x y h => by
      cases x; cases y; cases h; rfl
    apply hext; funext M _ _ _ _ D; exact add_comm _ _
  nsmul_zero a := by
    have hext : ∀ x y : DerNatTrans R S, x.app = y.app → x = y := fun x y h => by
      cases x; cases y; cases h; rfl
    apply hext; funext M _ _ _ _ D; exact zero_nsmul _
  nsmul_succ n a := by
    have hext : ∀ x y : DerNatTrans R S, x.app = y.app → x = y := fun x y h => by
      cases x; cases y; cases h; rfl
    apply hext; funext M _ _ _ _ D; exact succ_nsmul _ _
  zsmul_zero' a := by
    have hext : ∀ x y : DerNatTrans R S, x.app = y.app → x = y := fun x y h => by
      cases x; cases y; cases h; rfl
    apply hext; funext M _ _ _ _ D; exact zero_zsmul _
  zsmul_succ' n a := by
    have hext : ∀ x y : DerNatTrans R S, x.app = y.app → x = y := fun x y h => by
      cases x; cases y; cases h; rfl
    apply hext; funext M _ _ _ _ D; exact SubNegMonoid.zsmul_succ' n (a.app M D)
  zsmul_neg' n a := by
    have hext : ∀ x y : DerNatTrans R S, x.app = y.app → x = y := fun x y h => by
      cases x; cases y; cases h; rfl
    apply hext; funext M _ _ _ _ D; exact SubNegMonoid.zsmul_neg' n (a.app M D)


instance {R S : Type} [CommRing R] [CommRing S] [Algebra R S] :
    Module S (DerNatTrans R S) where
  smul s η :=
    { app := fun M _ _ _ _ D => s • η.app M D
      naturality := fun {M N} _ _ _ _ _ _ _ _ f D => by rw [η.naturality f D, map_smul] }
  one_smul a := by
    have hext : ∀ x y : DerNatTrans R S, x.app = y.app → x = y := fun x y h => by
      cases x; cases y; cases h; rfl
    apply hext; funext M _ _ _ _ D; exact one_smul S _
  mul_smul s t a := by
    have hext : ∀ x y : DerNatTrans R S, x.app = y.app → x = y := fun x y h => by
      cases x; cases y; cases h; rfl
    apply hext; funext M _ _ _ _ D; exact mul_smul _ _ _
  smul_zero s := by
    have hext : ∀ x y : DerNatTrans R S, x.app = y.app → x = y := fun x y h => by
      cases x; cases y; cases h; rfl
    apply hext; funext M _ _ _ _ D; exact smul_zero _
  smul_add s a b := by
    have hext : ∀ x y : DerNatTrans R S, x.app = y.app → x = y := fun x y h => by
      cases x; cases y; cases h; rfl
    apply hext; funext M _ _ _ _ D; exact smul_add _ _ _
  add_smul s t a := by
    have hext : ∀ x y : DerNatTrans R S, x.app = y.app → x = y := fun x y h => by
      cases x; cases y; cases h; rfl
    apply hext; funext M _ _ _ _ D; exact add_smul _ _ _
  zero_smul a := by
    have hext : ∀ x y : DerNatTrans R S, x.app = y.app → x = y := fun x y h => by
      cases x; cases y; cases h; rfl
    apply hext; funext M _ _ _ _ D; exact zero_smul S _

/-- Complete resolution of the coend and end characterizations of the module of Kähler
differentials `Ω_{S/R}` for any commutative `R`-algebra `S`:
1. The explicit coequalizer `coeqKaehler R S` from the question is canonically `S`-linearly
   isomorphic to `KaehlerDifferential R S`, sending `[a]` to `D a`.
2. `PolyProfunctor R S` is a genuine profunctor `Poly_R^op × Poly_R → Mod_R` (functorial in both
   arguments with commuting left and right actions), and `(KaehlerDifferential R S, polyCoendWedge R S)`
   is its coend `∫^{n ∈ Poly_R} PolyProfunctor R S n n` in `Mod_R`: the wedge is dinatural and
   satisfies the universal property of the coend for every `R`-module `M`.
3. Using the derivation functor `Derivation R S -` directly, `KaehlerDifferential R S` is
   canonically `S`-linearly isomorphic to the end `DerNatTrans R S = Nat(Der_R(S, -), Id)`,
   sending `ω` to `D ↦ D.liftKaehlerDifferential ω`. -/
theorem main :
    ∀ (R S : Type) [CommRing R] [CommRing S] [Algebra R S],
      (∃ e : coeqKaehler R S ≃ₗ[S] KaehlerDifferential R S,
        ∀ a : S, e (Submodule.Quotient.mk (Finsupp.single a (1 : S))) =
          KaehlerDifferential.D R S a) ∧
      ((∀ n k : ℕ, polyMapLeft (R := R) (S := S) (k := k) (AlgHom.id R (MvPolynomial (Fin n) R)) =
          LinearMap.id) ∧
       (∀ {n m l k : ℕ}
          (f : MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin m) R)
          (g : MvPolynomial (Fin m) R →ₐ[R] MvPolynomial (Fin l) R),
          polyMapLeft (S := S) (k := k) (g.comp f) =
            (polyMapLeft (S := S) (k := k) f).comp (polyMapLeft (S := S) (k := k) g)) ∧
       (∀ k n : ℕ, polyMapRight (R := R) (S := S) (k := k) (AlgHom.id R (MvPolynomial (Fin n) R)) =
          LinearMap.id) ∧
       (∀ {k n m l : ℕ}
          (f : MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin m) R)
          (g : MvPolynomial (Fin m) R →ₐ[R] MvPolynomial (Fin l) R),
          polyMapRight (S := S) (k := k) (g.comp f) =
            (polyMapRight (S := S) (k := k) g).comp (polyMapRight (S := S) (k := k) f)) ∧
       (∀ {n₁ n₂ m₁ m₂ : ℕ}
          (f : MvPolynomial (Fin n₁) R →ₐ[R] MvPolynomial (Fin n₂) R)
          (g : MvPolynomial (Fin m₁) R →ₐ[R] MvPolynomial (Fin m₂) R),
          (polyMapLeft (S := S) (k := m₂) f).comp (polyMapRight (S := S) (k := n₂) g) =
            (polyMapRight (S := S) (k := n₁) g).comp (polyMapLeft (S := S) (k := m₁) f)) ∧
       (∀ {n m : ℕ} (f : MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin m) R),
          (polyCoendWedge R S n).comp (polyMapLeft f) =
            (polyCoendWedge R S m).comp (polyMapRight f)) ∧
       (∀ (M : Type) [AddCommGroup M] [Module R M]
          (κ : ∀ n : ℕ, PolyProfunctor R S n n →ₗ[R] M),
          (∀ {n m : ℕ} (f : MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin m) R),
            (κ n).comp (polyMapLeft f) = (κ m).comp (polyMapRight f)) →
          ∃! u : KaehlerDifferential R S →ₗ[R] M,
            ∀ n : ℕ, u.comp (polyCoendWedge R S n) = κ n)) ∧
      (∃ e : KaehlerDifferential R S ≃ₗ[S] DerNatTrans R S,
        ∀ (ω : KaehlerDifferential R S)
          (M : Type) [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
          (D : Derivation R S M),
          (e ω).app M D = D.liftKaehlerDifferential ω) := by
  sorry

end OMA.S_mo_360845
