import OMAStatements.S_mo_129414

-- First Lean proof by @Genbox, Left to Solve PR #44131.

open OMA.S_mo_129414

private abbrev C4 := Multiplicative (ZMod 4)
private abbrev C2 := Multiplicative (ZMod 2)
private abbrev S3 := Equiv.Perm (Fin 3)
private def reduction : C4 →* C2 :=
  (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom.toMultiplicative
private def projection : S3 × C4 →* C2 := reduction.comp (MonoidHom.snd S3 C4)

-- A conjugator can drop its central C4 coordinate. The nonidentity element of
-- C2 has no involutive lift, since each lift has an odd C4 coordinate.
theorem OMA.solution : type_of% @OMA.S_mo_129414.main := by
  refine ⟨S3 × C4, C2, inferInstance, inferInstance, projection, ?_, ?_, ?_, ?_⟩
  · change ∀ g : C2, ∃ e : S3 × C4, projection e = g
    decide +kernel
  · intro e
    refine ⟨(e.1, 1), by simp [projection], fun n _ => ?_⟩
    ext i <;> simp [mul_assoc]
  · change ¬ ∀ n : S3 × C4, projection n = 1 → ∀ e : S3 × C4, n * e = e * n
    decide +kernel
  · rintro ⟨s, hs⟩
    let g : C2 := Multiplicative.ofAdd 1
    have noLift : ∀ v : C4, v * v = 1 → reduction v ≠ g := by decide
    have h : s g * s g = 1 := by rw [← map_mul, show g * g = 1 by decide, map_one]
    exact noLift (s g).2 (congrArg Prod.snd h) (hs g)
