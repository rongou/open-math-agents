import OMAStatements.S_mo_485341
import Mathlib

/-!
False as stated: pick `x ≠ y` in `X`. The set of maps sending both `x` and `y` to `x`
is open in the product topology (discrete `X`), nonempty (the constant map), and contains
no bijection, so the bijections are not dense.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_485341.main) := by
  rintro ⟨X, _, _, _, hD⟩
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  have hU : IsOpen ((fun g : X → X => g x) ⁻¹' {x} ∩ (fun g : X → X => g y) ⁻¹' {x}) :=
    ((isOpen_discrete _).preimage (continuous_apply x)).inter
      ((isOpen_discrete _).preimage (continuous_apply y))
  obtain ⟨g, ⟨hgx, hgy⟩, hg⟩ := hD.inter_open_nonempty _ hU ⟨fun _ => x, rfl, rfl⟩
  have h1 : g x = x := hgx
  have h2 : g y = x := hgy
  have h3 : Function.Bijective g := hg
  exact hxy (h3.1 (h1.trans h2.symm))
