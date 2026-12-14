import OMAStatements.S_mo_206188

/-!
# MO 206188, reduction R2: case split on normality of `H`

Credit: @bigdegenenergy

* H1 (special case, provable now): `H` is normal in `G`. Subgroups `K ≥ H` correspond to
  subgroups of `G ⧸ H`, and `Nat.card K = Nat.card H * Nat.card (K ⧸ H)`. So `G ⧸ H` has at most
  one subgroup of each order, which makes it cyclic by the classical theorem. Lifting a generator
  `gH` gives `H ⊔ zpowers g = ⊤`.
* H2 (open remainder): the same statement when `H` is not normal in `G`.

Combination: given `G` and `H`, either `H.Normal` holds (use H1) or it fails (use H2).
-/

namespace OMA.R_mo_206188_R2

/-- Normal case: the quotient `G ⧸ H` is then cyclic. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G), H.Normal →
    (∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L) →
    ∃ g : G, H ⊔ Subgroup.zpowers g = ⊤

/-- Non-normal case: the open remainder. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G), ¬ H.Normal →
    (∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L) →
    ∃ g : G, H ⊔ Subgroup.zpowers g = ⊤

theorem main : H1 → H2 → type_of% @OMA.S_mo_206188.main := by
  intro h1 h2 G _ _ H hyp
  by_cases hn : H.Normal
  · exact h1 G H hn hyp
  · exact h2 G H hn hyp

end OMA.R_mo_206188_R2
