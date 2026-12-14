import OMAStatements.S_mo_394791
import Mathlib

/-!
Write a point of the translated lattice as `a + l` with `l ∈ L`. Bilinearity and symmetry give
`B (a + l) y = B a y + B l y` and `B (a + l) (a + l) - B a a = 2 B a l + B l l`, from which the two
characterisations of dual shifts follow. Two translates agree iff the shifts differ by a lattice
vector, and a lattice-preserving linear equivalence maps translates to translates.
-/

theorem OMA.solution : type_of% @OMA.S_mo_394791.main := by
  intro V _ _ B L hs hL hE a
  have hmem : ∀ x, x ∈ OMA.S_mo_394791.translated L a → ∃ l ∈ L, x = a + l := by
    intro x hx
    exact ⟨x - a, hx, by abel⟩
  have e2 : ∀ l, B (a + l) (a + l) - B a a = 2 * B a l + B l l := by
    intro l
    simp only [map_add, LinearMap.add_apply]
    rw [hs l a]
    ring
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro h x hx y hy
    obtain ⟨l, hl, rfl⟩ := hmem x hx
    obtain ⟨z1, h1⟩ := h y hy
    obtain ⟨z2, h2⟩ := hL l hl y hy
    refine Exists.intro (z1 + z2) ?_
    rw [map_add, LinearMap.add_apply, h1, h2]
    push_cast
    ring
  · intro h y hy
    exact h a (by simp [OMA.S_mo_394791.translated]) y hy
  · intro h x hx
    obtain ⟨l, hl, rfl⟩ := hmem x hx
    rw [e2 l]
    obtain ⟨z, hz⟩ := h l hl
    obtain ⟨w, hw⟩ := hE l hl
    refine Exists.intro (z + w) ?_
    rw [hz, hw]
    push_cast
    ring
  · intro h y hy
    have h' := h (a + y) (by simp [OMA.S_mo_394791.translated, hy])
    rw [e2 y] at h'
    obtain ⟨z, hz⟩ := h'
    obtain ⟨w, hw⟩ := hE y hy
    refine Exists.intro (z - w) ?_
    push_cast
    linarith
  · intro b
    constructor
    · intro h
      have hb : b ∈ OMA.S_mo_394791.translated L b := by
        simp [OMA.S_mo_394791.translated]
      rw [← h] at hb
      exact hb
    · intro h
      ext x
      constructor
      · intro hx
        have hx' : x - a ∈ L := hx
        show x - b ∈ L
        have e : x - b = (x - a) - (b - a) := by abel
        rw [e]
        exact L.sub_mem hx' h
      · intro hx
        have hx' : x - b ∈ L := hx
        show x - a ∈ L
        have e : x - a = (x - b) + (b - a) := by abel
        rw [e]
        exact L.add_mem hx' h
  · intro T hT
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : x - a ∈ L := hx
      show T x - T a ∈ L
      rw [← map_sub]
      exact (hT _).2 hx'
    · intro hy
      have hy' : y - T a ∈ L := hy
      refine ⟨T.symm y, ?_, T.apply_symm_apply y⟩
      show T.symm y - a ∈ L
      rw [← hT, map_sub, T.apply_symm_apply]
      exact hy'
