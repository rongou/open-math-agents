import FormalConjectures.Arxiv.«2504.17644».Margulis

-- Reduction Margulis.conjecture_1_1.R1 of A conjecture by Margulis on matrix groups
-- Credit: @green-notes
-- Splits Margulis's bounded diagonal orbit conjecture into (H1) rigidity of minimal compact D-invariant sets (every minimal compact D-invariant subset is a single D-orbit) and (H2) isolation of closed D-orbits among bounded D-orbit closures (no non-closed bounded D-orbit accumulates on a closed D-orbit).

namespace OMA.R_Margulis_conjecture_1_1_R1

open Matrix SpecialLinearGroup
open scoped MatrixGroups

def H1 : Prop :=
  ∀ {n : ℕ}, 3 ≤ n →
    ∀ K : Set (SL(n, ℝ) ⧸ Subgroup.map (map (Int.castRingHom ℝ)) ⊤),
      K.Nonempty → IsCompact K →
      (∀ d : diagonalSubgroup (Fin n) ℝ, ∀ x ∈ K, d • x ∈ K) →
      (∀ y ∈ K, closure (MulAction.orbit (diagonalSubgroup (Fin n) ℝ) y) = K) →
      ∃ y ∈ K, K = MulAction.orbit (diagonalSubgroup (Fin n) ℝ) y

def H2 : Prop :=
  ∀ {n : ℕ}, 3 ≤ n →
    ∀ g : SL(n, ℝ) ⧸ Subgroup.map (map (Int.castRingHom ℝ)) ⊤,
      IsCompact (closure (MulAction.orbit (diagonalSubgroup (Fin n) ℝ) g)) →
      ∀ y ∈ closure (MulAction.orbit (diagonalSubgroup (Fin n) ℝ) g),
        IsClosed (MulAction.orbit (diagonalSubgroup (Fin n) ℝ) y) →
        g ∈ MulAction.orbit (diagonalSubgroup (Fin n) ℝ) y

theorem main : H1 → H2 → type_of% @Margulis.conjecture_1_1 := by
  intro h1 h2 n hn g hg
  let D : Subgroup SL(n, ℝ) := diagonalSubgroup (Fin n) ℝ
  let Γ : Subgroup SL(n, ℝ) := Subgroup.map (map (Int.castRingHom ℝ)) ⊤
  let K₀ : Set (SL(n, ℝ) ⧸ Γ) := closure (MulAction.orbit D g)
  let S : Set (Set (SL(n, ℝ) ⧸ Γ)) :=
    { K | K.Nonempty ∧ IsClosed K ∧ K ⊆ K₀ ∧ ∀ d : D, ∀ x ∈ K, d • x ∈ K }
  have hmaps_orb : ∀ (d : D) (x : SL(n, ℝ) ⧸ Γ),
      Set.MapsTo (fun z : SL(n, ℝ) ⧸ Γ => (d : SL(n, ℝ)) • z)
        (MulAction.orbit D x) (MulAction.orbit D x) := by
    intro d x z hz
    obtain ⟨e, rfl⟩ := hz
    exact ⟨d * e, mul_smul (d : SL(n, ℝ)) (e : SL(n, ℝ)) x⟩
  have hK₀_in : K₀ ∈ S := by
    refine ⟨⟨g, subset_closure (MulAction.mem_orbit_self g)⟩, isClosed_closure, Set.Subset.rfl, ?_⟩
    intro d x hx
    exact (hmaps_orb d g).closure (continuous_const_smul (d : SL(n, ℝ))) hx
  have hzorn : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ lb ∈ S, ∀ s ∈ c, lb ⊆ s := by
    intro c hcS hchain hc_ne
    refine ⟨⋂₀ c, ⟨?_, ?_, ?_, ?_⟩, fun s hs => Set.sInter_subset_of_mem hs⟩
    · have : Nonempty c := hc_ne.to_subtype
      refine IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
        ?_ (fun U hU => (hcS hU).1) ?_ (fun U hU => (hcS hU).2.1)
      · intro U hU V hV
        by_cases hUV : U = V
        · subst hUV
          exact ⟨U, hU, Set.Subset.rfl, Set.Subset.rfl⟩
        · rcases hchain hU hV hUV with h | h
          · exact ⟨U, hU, Set.Subset.rfl, h⟩
          · exact ⟨V, hV, h, Set.Subset.rfl⟩
      · intro U hU
        exact hg.of_isClosed_subset (hcS hU).2.1 (hcS hU).2.2.1
    · exact isClosed_sInter fun U hU => (hcS hU).2.1
    · obtain ⟨U₀, hU₀⟩ := hc_ne
      exact (Set.sInter_subset_of_mem hU₀).trans (hcS hU₀).2.2.1
    · intro d x hx
      rw [Set.mem_sInter] at hx ⊢
      intro U hU
      exact (hcS hU).2.2.2 d x (hx U hU)
  obtain ⟨M, hMK₀, hM_min⟩ := zorn_superset_nonempty S hzorn K₀ hK₀_in
  obtain ⟨hM_ne, hM_closed, _, hM_inv⟩ := hM_min.prop
  have hM_comp : IsCompact M := hg.of_isClosed_subset hM_closed hMK₀
  have hM_orb_eq : ∀ y ∈ M, closure (MulAction.orbit D y) = M := by
    intro y hy
    have hsub : closure (MulAction.orbit D y) ⊆ M := by
      refine closure_minimal ?_ hM_closed
      rintro z ⟨d, rfl⟩
      exact hM_inv d y hy
    have hin : closure (MulAction.orbit D y) ∈ S := by
      refine ⟨⟨y, subset_closure (MulAction.mem_orbit_self y)⟩, isClosed_closure,
        hsub.trans hMK₀, ?_⟩
      intro d x hx
      exact (hmaps_orb d y).closure (continuous_const_smul (d : SL(n, ℝ))) hx
    exact Set.Subset.antisymm hsub (hM_min.le_of_le hin hsub)
  obtain ⟨y, hyM, hM_eq⟩ := h1 hn M hM_ne hM_comp hM_inv hM_orb_eq
  have hy_cl : IsClosed (MulAction.orbit D y) := by
    rw [← hM_eq]
    exact hM_closed
  have hg_mem : g ∈ MulAction.orbit D y := h2 hn g hg y (hMK₀ hyM) hy_cl
  have horb_eq : MulAction.orbit D g = MulAction.orbit D y :=
    MulAction.orbit_eq_iff.mpr hg_mem
  rw [horb_eq]
  exact hy_cl

end OMA.R_Margulis_conjecture_1_1_R1
