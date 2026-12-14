import OMAStatements.S_mo_86665
import Mathlib

-- p : ℤ → ZMod 2. If F is bijective on homs then 𝟙 X + 𝟙 X = 0, since F sends it to 1 + 1 = 0 in
-- ZMod 2. A lift G would then send it to 1 + 1 = 2 ≠ 0 in ℤ. Same argument as the merged proof.

open CategoryTheory OMA.S_mo_86665

theorem OMA.solution : type_of% @OMA.S_mo_86665.main :=
  ⟨ZMod 2, ℤ, _, _, Int.castRingHom _, ZMod.intCast_surjective, fun C _ _ ⟨X⟩ F hf ⟨G, _⟩ => by
    have := congrArg (G.map X X) ((hf X X).1 (by simp [F.unit]; decide : F.map X X (𝟙 X + 𝟙 X) = F.map X X 0))
    simp [G.unit] at this⟩
