import OMAStatements.S_mo_234413
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_234413

theorem x5_le {G : Type} [Group G] (S : Set G) (g : G) (l : List G) (hl : ∀ x ∈ l, x ∈ S)
    (hp : l.prod = g) : wordNorm S g ≤ l.length :=
  Nat.sInf_le ⟨l, rfl, hl, hp⟩

theorem x5_mem {G : Type} [Group G] (S : Set G) (g : G)
    (hgen : ∀ g : G, ∃ l : List G, (∀ x ∈ l, x ∈ S) ∧ l.prod = g) :
    ∃ l : List G, l.length = wordNorm S g ∧ (∀ x ∈ l, x ∈ S) ∧ l.prod = g := by
  obtain ⟨l, hl, hp⟩ := hgen g
  exact Nat.sInf_mem (s := {n : ℕ | ∃ l : List G, l.length = n ∧ (∀ x ∈ l, x ∈ S) ∧ l.prod = g})
    ⟨l.length, l, rfl, hl, hp⟩

theorem x5_conj_prod {G : Type} [Group G] (h : G) (l : List G) :
    (l.map (fun x => h * x * h⁻¹)).prod = h * l.prod * h⁻¹ := by
  induction l with
  | nil => simp
  | cons a t ih => rw [List.map_cons, List.prod_cons, ih, List.prod_cons]; group

theorem x5_inv_le {G : Type} [Group G] (S : Set G) (hinv : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : ∀ g : G, ∃ l : List G, (∀ x ∈ l, x ∈ S) ∧ l.prod = g) (g : G) :
    wordNorm S g⁻¹ ≤ wordNorm S g := by
  obtain ⟨l, hlen, hl, hp⟩ := x5_mem S g hgen
  have := x5_le S g⁻¹ (l.map (fun x => x⁻¹)).reverse (by
    intro x hx
    rw [List.mem_reverse, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact hinv y (hl y hy)) (by rw [← List.prod_inv_reverse, hp])
  simpa [hlen] using this

theorem x5_conj_le {G : Type} [Group G] (S : Set G) (hc : ∀ s ∈ S, ∀ h : G, h * s * h⁻¹ ∈ S)
    (hgen : ∀ g : G, ∃ l : List G, (∀ x ∈ l, x ∈ S) ∧ l.prod = g) (g h : G) :
    wordNorm S (h * g * h⁻¹) ≤ wordNorm S g := by
  obtain ⟨l, hlen, hl, hp⟩ := x5_mem S g hgen
  have := x5_le S (h * g * h⁻¹) (l.map (fun x => h * x * h⁻¹)) (by
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact hc y (hl y hy) h) (by rw [x5_conj_prod, hp])
  simpa [hlen] using this

theorem x5_all : ∀ (G : Type) [Group G] (S : Set G),
      (∀ s ∈ S, s⁻¹ ∈ S) →
      (∀ s ∈ S, ∀ h : G, h * s * h⁻¹ ∈ S) →
      (∀ g : G, ∃ l : List G, (∀ x ∈ l, x ∈ S) ∧ l.prod = g) →
      (∀ g : G, wordNorm S g = 0 ↔ g = 1) ∧
      (∀ g : G, wordNorm S g⁻¹ = wordNorm S g) ∧
      (∀ g h : G, wordNorm S (g * h) ≤ wordNorm S g + wordNorm S h) ∧
      (∀ g h : G, wordNorm S (h * g * h⁻¹) = wordNorm S g) := by
  intro G _ S hinv hc hgen
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g
    constructor
    · intro h0
      obtain ⟨l, hlen, _, hp⟩ := x5_mem S g hgen
      rw [h0, List.length_eq_zero_iff] at hlen
      subst hlen
      simpa using hp.symm
    · rintro rfl
      have := x5_le S 1 [] (by simp) (by simp)
      simpa using this
  · intro g
    apply le_antisymm (x5_inv_le S hinv hgen g)
    have := x5_inv_le S hinv hgen g⁻¹
    rwa [inv_inv] at this
  · intro g h
    obtain ⟨l1, hlen1, hl1, hp1⟩ := x5_mem S g hgen
    obtain ⟨l2, hlen2, hl2, hp2⟩ := x5_mem S h hgen
    have := x5_le S (g * h) (l1 ++ l2) (by
      intro x hx
      rw [List.mem_append] at hx
      rcases hx with hx | hx
      · exact hl1 x hx
      · exact hl2 x hx) (by rw [List.prod_append, hp1, hp2])
    rw [List.length_append, hlen1, hlen2] at this
    exact this
  · intro g h
    apply le_antisymm (x5_conj_le S hc hgen g h)
    have := x5_conj_le S hc hgen (h * g * h⁻¹) h⁻¹
    have e : h⁻¹ * (h * g * h⁻¹) * h⁻¹⁻¹ = g := by group
    rwa [e] at this

theorem OMA.solution : type_of% @OMA.S_mo_234413.main := x5_all
