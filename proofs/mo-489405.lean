import OMAStatements.S_mo_489405
import Mathlib

namespace OMA.MO489405

open OMA.S_mo_489405

open OMA.S_mo_489405

theorem main' : 
    ∀ (P : Type) [Preorder P],
      IsCountablyClosed P ↔ IsCountablyDirectedClosed P
    := by
  intro P _
  unfold IsCountablyClosed IsCountablyDirectedClosed
  constructor
  · intro h D hne hcount hdir
    obtain ⟨d, hd⟩ := hcount.exists_eq_range hne
    have hmem : ∀ n, d n ∈ D := by
      intro n
      rw [hd]
      exact Set.mem_range_self n
    have hch : ∀ a b : P, a ∈ D → b ∈ D → ∃ c, c ∈ D ∧ c ≤ a ∧ c ≤ b := by
      intro a b ha hb
      obtain ⟨c, hc, k1, k2⟩ := hdir a ha b hb
      exact ⟨c, hc, k1, k2⟩
    choose! c hcD hca hcb using hch
    obtain ⟨g, hg0, hgs⟩ : ∃ g : ℕ → P, g 0 = d 0 ∧ ∀ n, g (n + 1) = c (g n) (d (n + 1)) :=
      ⟨fun n => Nat.rec (motive := fun _ => P) (d 0) (fun n gn => c gn (d (n + 1))) n,
        rfl, fun _ => rfl⟩
    have hgD : ∀ n, g n ∈ D := by
      intro n
      induction n with
      | zero =>
        rw [hg0]
        exact hmem 0
      | succ n ih =>
        rw [hgs]
        exact hcD _ _ ih (hmem _)
    have hanti : Antitone g := by
      apply antitone_nat_of_succ_le
      intro n
      rw [hgs]
      exact hca _ _ (hgD n) (hmem _)
    have hgd : ∀ n, g n ≤ d n := by
      intro n
      cases n with
      | zero => exact hg0.le
      | succ n =>
        rw [hgs]
        exact hcb _ _ (hgD n) (hmem _)
    obtain ⟨q, hq⟩ := h g hanti
    refine ⟨q, fun x hx => ?_⟩
    rw [hd] at hx
    obtain ⟨n, rfl⟩ := hx
    exact (hq n).trans (hgd n)
  · intro h f hf
    have hdir : DirectedOn (· ≥ ·) (Set.range f) := by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
      exact ⟨f (max a b), Set.mem_range_self _, hf (le_max_left a b), hf (le_max_right a b)⟩
    obtain ⟨q, hq⟩ := h (Set.range f) (Set.range_nonempty f) (Set.countable_range f) hdir
    exact ⟨q, fun n => hq (f n) (Set.mem_range_self n)⟩

end OMA.MO489405

theorem OMA.solution : type_of% @OMA.S_mo_489405.main := by
  exact OMA.MO489405.main'
