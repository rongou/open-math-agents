import OMAStatements.S_mse_1558028
import Mathlib

theorem OMA.W2652.face.{u} (H G : Type u) [Group H] [Group G] (f : H →* G) (n : ℕ)
    (k : Fin (n + 2)) (x : OMA.S_mse_1558028.BarSimplex H (n + 1)) :
    OMA.S_mse_1558028.barMap f (OMA.S_mse_1558028.barFace k x)
      = OMA.S_mse_1558028.barFace k (OMA.S_mse_1558028.barMap f x) := by
  funext i
  simp only [OMA.S_mse_1558028.barMap, OMA.S_mse_1558028.barFace]
  split_ifs <;> simp

theorem OMA.W2652.degen.{u} (H G : Type u) [Group H] [Group G] (f : H →* G) (n : ℕ)
    (k : Fin (n + 1)) (x : OMA.S_mse_1558028.BarSimplex H n) :
    OMA.S_mse_1558028.barMap f (OMA.S_mse_1558028.barDegen k x)
      = OMA.S_mse_1558028.barDegen k (OMA.S_mse_1558028.barMap f x) := by
  funext i
  simp only [OMA.S_mse_1558028.barMap, OMA.S_mse_1558028.barDegen]
  split_ifs <;> simp

theorem OMA.W2652.aux : type_of% @OMA.S_mse_1558028.main := by
  refine ⟨fun H G _ _ f n => ⟨OMA.W2652.face H G f n, OMA.W2652.degen H G f n⟩, ?_, ?_, ?_⟩
  · intro H G _ _ f hf
    exact ⟨MonoidHom.mk' f hf, fun x => rfl, fun n k x => OMA.W2652.face H G _ n k x⟩
  · refine ⟨fun _ _ => false, fun a b => a && b, ?_, ?_, ?_⟩
    · intro a b c; rfl
    · intro a b c; revert a b c; decide
    · rintro ⟨h, hh⟩
      have h1 := hh true true
      have h2 := hh false false
      simp only [OMA.S_mse_1558028.z2Add, Bool.xor_self, Bool.xor_false, Bool.false_xor, Bool.xor_true, Bool.true_xor, Bool.not_true, Bool.not_false] at h1 h2
      revert h1 h2
      generalize h true = p
      generalize h false = q
      revert p q; decide
  · refine ⟨fun a b c => a && b && c, ?_, ?_⟩
    · intro a b c d; revert a b c d; decide
    · rintro ⟨μ, hμ⟩
      have h1 := hμ true true true
      have h2 := hμ true true false
      have h3 := hμ true false true
      have h4 := hμ true false false
      have h5 := hμ false true true
      have h6 := hμ false true false
      have h7 := hμ false false true
      have h8 := hμ false false false
      simp only [OMA.S_mse_1558028.z2Add, Bool.xor_self, Bool.xor_false, Bool.false_xor, Bool.xor_true, Bool.true_xor, Bool.not_true, Bool.not_false] at h1 h2 h3 h4 h5 h6 h7 h8
      revert h1 h2 h3 h4 h5 h6 h7 h8
      generalize μ true true = p
      generalize μ true false = q
      generalize μ false true = r
      generalize μ false false = s
      revert p q r s; decide

theorem OMA.solution : type_of% @OMA.S_mse_1558028.main := OMA.W2652.aux
