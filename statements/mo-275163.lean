import Mathlib.GroupTheory.QuotientGroup.Defs

/-! # Distributional de Rham cohomology via de Rham smoothing cochain homotopy
Source: https://mathoverflow.net/questions/275163
Credit: @yhay81

The question asks whether de Rham cohomology can be defined using
distributional differential forms (de Rham currents `D'^•(M)`), i.e. whether
the canonical inclusion `i : Ω^•(M) → D'^•(M)` of smooth forms into currents
induces an isomorphism `H^p(Ω^•(M), d) ≅ H^p(D'^•(M), d)` in every degree `p`.

As noted in the comments (de Rham's regularization theorem), there exists a
smoothing chain map `R : D'^•(M) → Ω^•(M)` and cochain homotopies
`A_D : D'^{p+1} → D'^p` and `A_Ω : Ω^{p+1} → Ω^p` satisfying
`id - i ∘ R = d ∘ A_D + A_D ∘ d` and `id - R ∘ i = d ∘ A_Ω + A_Ω ∘ d`.

We formalize this cochain-homotopy quasi-isomorphism theorem for any two
`ℤ`-graded cochain complexes `(Ω, d_Ω)` and `(D', d_D)` of abelian groups:
constructing the cohomology groups `Cohom d p := ker(d (p + 1)) ⧸ im(d p)`,
the chain map `i` induces an explicit additive group isomorphism
`Cohom d_Ω p ≃+ Cohom d_D p` in every degree `p + 1` (`p : ℤ`).
-/

namespace OMA.S_mo_275163

/-- Subgroup of `(p + 1)`-coboundaries inside the `(p + 1)`-cocycles
`ker (d (p + 1))` of a `ℤ`-graded cochain complex `(C, d)`. -/
def coboundarySubgroup {C : ℤ → Type*} [∀ p, AddCommGroup (C p)]
    (d : ∀ p : ℤ, C p →+ C (p + 1)) (p : ℤ) : AddSubgroup (d (p + 1)).ker where
  carrier := {z : (d (p + 1)).ker | ∃ y : C p, d p y = z.1}
  zero_mem' := ⟨0, map_zero _⟩
  add_mem' := by
    rintro a b ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩
    exact ⟨y₁ + y₂, by rw [map_add, hy₁, hy₂]; rfl⟩
  neg_mem' := by
    rintro a ⟨y, hy⟩
    exact ⟨-y, by rw [map_neg, hy]; rfl⟩

/-- Degree-`(p + 1)` cohomology group `ker(d (p + 1)) ⧸ im(d p)`. -/
abbrev Cohom {C : ℤ → Type*} [∀ p, AddCommGroup (C p)]
    (d : ∀ p : ℤ, C p →+ C (p + 1)) (p : ℤ) : Type _ :=
  (d (p + 1)).ker ⧸ coboundarySubgroup d p

theorem main :
    ∀ {Ω D : ℤ → Type*} [∀ p, AddCommGroup (Ω p)] [∀ p, AddCommGroup (D p)]
      (dΩ : ∀ p : ℤ, Ω p →+ Ω (p + 1))
      (dD : ∀ p : ℤ, D p →+ D (p + 1))
      (i : ∀ p : ℤ, Ω p →+ D p)
      (R : ∀ p : ℤ, D p →+ Ω p)
      (AΩ : ∀ p : ℤ, Ω (p + 1) →+ Ω p)
      (AD : ∀ p : ℤ, D (p + 1) →+ D p)
      (hi : ∀ (p : ℤ) (x : Ω p), dD p (i p x) = i (p + 1) (dΩ p x))
      (hR : ∀ (p : ℤ) (x : D p), dΩ p (R p x) = R (p + 1) (dD p x)),
      (∀ (p : ℤ) (x : Ω (p + 1)),
        x - R (p + 1) (i (p + 1) x) = dΩ p (AΩ p x) + AΩ (p + 1) (dΩ (p + 1) x)) →
      (∀ (p : ℤ) (x : D (p + 1)),
        x - i (p + 1) (R (p + 1) x) = dD p (AD p x) + AD (p + 1) (dD (p + 1) x)) →
      ∀ p : ℤ,
        ∃ e : Cohom dΩ p ≃+ Cohom dD p,
          ∀ z : (dΩ (p + 1)).ker,
            e (QuotientAddGroup.mk z) =
              QuotientAddGroup.mk ⟨i (p + 1) z.1, by
                show dD (p + 1) (i (p + 1) z.1) = 0
                rw [hi (p + 1) z.1, z.2, map_zero]⟩ := by
  sorry

end OMA.S_mo_275163
