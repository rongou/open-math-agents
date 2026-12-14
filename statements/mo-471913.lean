import Mathlib

/-!
# Central averages of unsigned and signed Young subgroup products

Source: https://mathoverflow.net/questions/471913
Credit: @romechenko

Use arbitrary row and column subgroups, so the coefficient formula
applies to every tableau. The multiplicity in the generated left ideal
is the rank of the representing operator. For the tableau of shape
(2,1), unsigned and signed products both give counterexamples to the
proposed proportionality with the character.
-/

namespace OMA.S_mo_471913

abbrev Sym (n : ℕ) := Equiv.Perm (Fin n)
abbrev Alg (n : ℕ) := MonoidAlgebra ℂ (Sym n)

noncomputable def elt {n : ℕ} (g : Sym n) : Alg n :=
  MonoidAlgebra.of ℂ (Sym n) g

noncomputable def weight {n : ℕ} (signed : Bool) (g : Sym n) : ℂ :=
  if signed then ((Equiv.Perm.sign g : ℤ) : ℂ) else 1

noncomputable def subgroupSum {n : ℕ} (S : Subgroup (Sym n)) (signed : Bool) : Alg n := by
  classical
  letI := Fintype.ofFinite S
  exact ∑ g : S, weight signed g.val • elt g.val

noncomputable def average {n : ℕ} (x : Alg n) : Alg n :=
  (Fintype.card (Sym n) : ℂ)⁻¹ • ∑ h : Sym n, elt h * x * elt h⁻¹

noncomputable def conjugators {n : ℕ} (u g : Sym n) : ℕ := by
  classical
  exact (Finset.univ.filter fun h : Sym n => h * u * h⁻¹ = g).card

noncomputable def coeffFormula {n : ℕ} (R C : Subgroup (Sym n)) (signed : Bool)
    (g : Sym n) : ℂ := by
  classical
  letI := Fintype.ofFinite R
  letI := Fintype.ofFinite C
  exact (∑ r : R, ∑ c : C,
    weight signed (r.val * c.val) * (conjugators (r.val * c.val) g : ℂ)) /
      (Fintype.card (Sym n) : ℂ)

noncomputable def leftIdeal {n : ℕ} (x : Alg n) : Submodule ℂ (Alg n) :=
  (LinearMap.mulRight ℂ x).range

noncomputable def action {n : ℕ} (x : Alg n) (g : Sym n) : leftIdeal x →ₗ[ℂ] leftIdeal x :=
  (LinearMap.mulLeft ℂ (elt g)).restrict (by
    rintro z ⟨w, rfl⟩
    exact ⟨elt g * w, by simp [mul_assoc]⟩)

noncomputable def leftRep {n : ℕ} (x : Alg n) : Representation ℂ (Sym n) (leftIdeal x) where
  toFun := action x
  map_one' := by
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    change elt (1 : Sym n) * z.val = z.val
    rw [show elt (1 : Sym n) = 1 from (MonoidAlgebra.of ℂ (Sym n)).map_one, one_mul]
  map_mul' g h := by
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    change elt (g * h) * z.val = elt g * (elt h * z.val)
    rw [show elt (g * h) = elt g * elt h from (MonoidAlgebra.of ℂ (Sym n)).map_mul g h,
      mul_assoc]

noncomputable def exampleProduct (signed : Bool) : Alg 3 :=
  let r := Equiv.swap (0 : Fin 3) 1
  let c := Equiv.swap (0 : Fin 3) 2
  (1 + weight signed r • elt r) * (1 + weight signed c • elt c)

theorem main :
    (∀ (n : ℕ) (R C : Subgroup (Sym n)) (signed : Bool) (g : Sym n),
      (average (subgroupSum R signed * subgroupSum C signed)).coeff g =
        coeffFormula R C signed g) ∧
    (∀ (n : ℕ) (x : Alg n) (V : Type) [AddCommGroup V] [Module ℂ V]
      [FiniteDimensional ℂ V] (ρ : Representation ℂ (Sym n) V), ρ.IsIrreducible →
      Module.finrank ℂ (ρ.IntertwiningMap (leftRep x)) =
        Module.finrank ℂ (ρ.asAlgebraHom x).range) ∧
    (∀ signed : Bool, ¬ ∃ z : ℂ, ∀ g : Sym 3,
      (average (exampleProduct signed)).coeff g = z * (leftRep (exampleProduct signed)).character g) := by
  sorry

end OMA.S_mo_471913
