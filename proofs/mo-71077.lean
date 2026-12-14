import OMAStatements.S_mo_71077
import Mathlib
open OMA.S_mo_71077

private abbrev line : Model where
  H := fun _ _ => ℚ
  i := fun _ => 1
  c := fun f g => f*g
  t := fun f g => f*g
  br := fun _ _ => 1
  inv := fun _ _ => 1
  m := 2
  d := 2
  cup := 1
  cap := 1
  lid := by intros; ring
  rid := by intros; ring
  ca := by intros; ring
  ti := by intros; norm_num
  tc := by intros; ring
  ta := by intros; apply heq_of_eq; ring
  tl := by intros; apply heq_of_eq; ring
  tr := by intros; ring
  bi := by intros; norm_num
  ib := by intros; norm_num
  natBr := by intros; ring
  hexL := by intros; apply heq_of_eq; norm_num
  hexR := by intros; apply heq_of_eq; norm_num
  snakeL := by norm_num
  snakeR := by norm_num
  assocM := by norm_num
  assocD := by norm_num
  frobL := by norm_num
  frobR := by norm_num
  mateL := by norm_num
  mateR := by norm_num

private theorem lower {a b} (w : Word a b) : (1:ℚ) ≤ ev line w := by
  induction w with
  | c f g hf hg | t f g hf hg => exact one_le_mul_of_one_le_of_one_le hf hg
  | _ => first | exact le_rfl | exact (by norm_num : (1:ℚ) ≤ 2)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_71077.main) := by
  rintro ⟨u,e,h,-⟩
  obtain ⟨U,hu,-⟩ := h line
  have hl := U.left
  change (U.u : ℚ) * 1 * 2 = 1 at hl
  rw [hu] at hl
  linarith [lower u]
