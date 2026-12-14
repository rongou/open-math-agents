import OMAStatements.S_mo_327987

/-!
Credit: @bigdegenenergy

The solved case is abelian-by-Z: the normal subgroup is abelian, and the
quotient is a Z-group (all its Sylow subgroups are cyclic). The character-degree
question remains for groups with no such normal subgroup.
-/

namespace OMA.R_mo_327987_R1

/-- The abelian-by-Z case needs neither solvability nor character-degree assumptions. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G],
    (∃ (N : Subgroup G) (_ : N.Normal), IsMulCommutative N ∧ IsZGroup (G ⧸ N)) →
    derivedSeries G 3 = ⊥

/-- Open remainder: show that the second derived subgroup is abelian when
there is no abelian normal subgroup with a Z-group quotient. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], Group.IsSolvable G →
    ∀ p q r : ℕ, p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
      OMA.S_mo_327987.cd G = {1, p * q, p * r, q * r} →
      (¬ ∃ (N : Subgroup G) (_ : N.Normal), IsMulCommutative N ∧ IsZGroup (G ⧸ N)) →
      IsMulCommutative (derivedSeries G 2)

/-- A finite Z-group has cyclic commutator subgroup, so the second derived
subgroup of the extension is contained in the abelian kernel. -/
theorem abelian_by_z : H1 := by
  intro G _ _
  rintro ⟨N, hN, hab, hz⟩
  have : N.Normal := hN
  have : IsZGroup (G ⧸ N) := hz
  have : IsCyclic (commutator (G ⧸ N)) := IsZGroup.isCyclic_commutator (G ⧸ N)
  have hquot : derivedSeries (G ⧸ N) 2 = ⊥ := by
    rw [derivedSeries_succ (G ⧸ N) 1, derivedSeries_one]
    exact Subgroup.commutator_self_eq_bot_iff.mpr IsCyclic.isMulCommutative
  have hmap : (derivedSeries G 2).map (QuotientGroup.mk' N) = ⊥ :=
    (map_derivedSeries_eq (QuotientGroup.mk'_surjective N) 2).trans hquot
  have hle : derivedSeries G 2 ≤ N := by
    simpa only [QuotientGroup.ker_mk'] using
      (Subgroup.map_eq_bot_iff (derivedSeries G 2)).mp hmap
  rw [derivedSeries_succ G 2]
  exact le_antisymm ((Subgroup.commutator_mono hle hle).trans
    (Subgroup.commutator_self_eq_bot_iff.mpr hab).le) bot_le

theorem main : H1 → H2 → type_of% @OMA.S_mo_327987.main := by
  intro h1 h2 G _ _ hsol p q r hp hq hr hpq hpr hqr hcd
  by_cases h : ∃ (N : Subgroup G) (_ : N.Normal), IsMulCommutative N ∧ IsZGroup (G ⧸ N)
  · exact h1 G h
  · rw [derivedSeries_succ G 2]
    exact Subgroup.commutator_self_eq_bot_iff.mpr
      (h2 G hsol p q r hp hq hr hpq hpr hqr hcd h)

end OMA.R_mo_327987_R1
