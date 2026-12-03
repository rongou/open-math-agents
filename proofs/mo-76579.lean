import OMAStatements.S_mo_76579
import Mathlib
open OMA.S_mo_76579
private theorem down {P : Type*} [PartialOrder P] {U : Set P} (h : Regular U) {p q : P} (hp : p ∈ U) (hq : q ≤ p) : q ∈ U := by
  change dn U = U at h
  rw [← h] at hp ⊢
  intro r hr
  exact hp r (hr.trans hq)
private theorem commutes {P Q : Type*} [PartialOrder P] [PartialOrder Q] (f : P →o Q)
    (lift : ∀ p q, q ≤ f p → ∃ r ≤ p, f r ≤ q) (U : Set Q)
    (closed : ∀ {a b}, a ∈ U → b ≤ a → b ∈ U) : f ⁻¹' dn U = dn (f ⁻¹' U) := by
  ext p
  constructor
  · intro h s hs
    obtain ⟨t, ht, hu⟩ := h (f s) (f.monotone hs)
    obtain ⟨r, hr, hr'⟩ := lift s t ht
    exact ⟨r, hr, closed hu hr'⟩
  · intro h t ht
    obtain ⟨s, hs, hs'⟩ := lift p t ht
    obtain ⟨r, hr, hu⟩ := h s hs
    exact ⟨f r, (f.monotone hr).trans hs', hu⟩
theorem OMA.solution : type_of% @OMA.S_mo_76579.main := by
  intro P Q _ _ f lift
  refine ⟨?_, rfl, fun _ _ => rfl, ?_⟩
  · intro U h
    change dn (f ⁻¹' U) = f ⁻¹' U
    rw [← commutes f lift U (fun hu hb => down h hu hb), show dn U = U from h]
  · intro S hS
    have hc : ∀ {a b : Q}, a ∈ ⋃₀ S → b ≤ a → b ∈ ⋃₀ S := by
      rintro a b ⟨U,hU,ha⟩ hb
      exact ⟨U,hU,down (hS U hU) ha hb⟩
    rw [commutes f lift _ hc]
    congr 1
    ext p
    simp
