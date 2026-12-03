import Mathlib

/-!
# Adjoint formulas for the Chevalley maps on invariant spaces

Dinakar Muthiah, *Weyl group action on weight zero Mirković-Vilonen basis
and equivariant multiplicities*, Proposition 5.22, equations (5.23)–(5.24).
https://arxiv.org/abs/1811.04524

Use the canonical identification of each invariant dual with functionals
fixed by the Young subgroup, via the averaging map (5.2). The Chevalley
maps are the scaled averages of Proposition 5.9, applied on the
representation or its contragredient. The adjoint identity works for
arbitrary subgroups, so the three Young subgroups are left as parameters.
-/

open scoped BigOperators

namespace OMA.S_arxiv_1811_04524

noncomputable def average {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (H : Subgroup G) [Fintype H] (v : V) : V :=
  (Fintype.card H : ℂ)⁻¹ • ∑ g : H, ρ g.1 v

noncomputable def dualAverage {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (H : Subgroup G) [Fintype H]
    (φ : Module.Dual ℂ V) (v : V) : ℂ :=
  (Fintype.card H : ℂ)⁻¹ * ∑ g : H, φ (ρ (g.1⁻¹) v)

theorem main : ∀ {d : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (Equiv.Perm (Fin d)) V)
    (H Hup Hdown : Subgroup (Equiv.Perm (Fin d)))
    [Fintype H] [Fintype Hup] [Fintype Hdown]
    (da db : ℕ) (φ : Module.Dual ℂ V)
    (hφ : ∀ (g : H) (v : V), φ (ρ g.1 v) = φ v),
    (0 < db → ∀ v : V, (∀ g : Hup, ρ g.1 v = v) →
      (db : ℂ) * dualAverage ρ Hup φ v =
        ((db : ℂ) / ((da : ℂ) + 1)) * φ (((da : ℂ) + 1) • average ρ H v)) ∧
    (0 < da → ∀ v : V, (∀ g : Hdown, ρ g.1 v = v) →
      (da : ℂ) * dualAverage ρ Hdown φ v =
        ((da : ℂ) / ((db : ℂ) + 1)) * φ (((db : ℂ) + 1) • average ρ H v)) := by
  sorry

end OMA.S_arxiv_1811_04524
