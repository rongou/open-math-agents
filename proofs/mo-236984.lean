import OMAStatements.S_mo_236984

open OMA.S_mo_236984

theorem OMA.solution : type_of% @OMA.S_mo_236984.main := by
  intro V W _ _ _ _ E C H d P L L₂ closed pe pc ph comm cartan ψ h s hψ hh hs
  have hH : ∀ x ∈ H, d x = 0 := by
    intro x hx
    have : x ∈ LinearMap.ker d := by
      rw [closed]
      exact Submodule.mem_sup_right hx
    exact this
  have hE : ∀ x ∈ E, d x = 0 := by
    intro x hx
    have : x ∈ LinearMap.ker d := by
      rw [closed]
      exact Submodule.mem_sup_left hx
    exact this
  have part1 : ∀ k ∈ H, d (s + k + L (ψ + h)) = d s + L₂ (d ψ) := by
    intro k hk
    rw [map_add, map_add, map_add, map_add, hH k hk, hE _ (cartan h hh), comm]
    abel
  have hP : ∀ k ∈ H, P (s + k + L (ψ + h)) = k + P (L ψ) := by
    intro k hk
    rw [map_add, map_add, map_add, map_add, pc s hs, ph k hk, pe _ (cartan h hh)]
    abel
  refine ⟨part1, ?_⟩
  intro k hk
  constructor
  · intro hx
    refine ⟨?_, ?_⟩
    · rw [← part1 k hk]
      exact hE _ hx
    · have h1 := hP k hk
      rw [pe _ hx] at h1
      exact eq_neg_of_add_eq_zero_left h1.symm
  · rintro ⟨hd, hk2⟩
    have hker : s + k + L (ψ + h) ∈ LinearMap.ker d := by
      rw [LinearMap.mem_ker, part1 k hk, hd]
    rw [closed] at hker
    obtain ⟨e, he, h', hh', hsum⟩ := Submodule.mem_sup.mp hker
    have h1 := hP k hk
    rw [← hsum, map_add, pe e he, ph h' hh', hk2] at h1
    have h0 : h' = 0 := by
      rw [zero_add, neg_add_cancel] at h1
      exact h1
    rw [← hsum, h0, add_zero]
    exact he
