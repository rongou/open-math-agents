import OMAStatements.S_mo_468153
import Mathlib
open Algebra Matrix RingQuot OMA.S_mo_468153
private abbrev M := Matrix (Fin 4) (Fin 4) ℚ
private def mts : Fin 3 → M := ![!![0,1,0,0;0,0,0,0;0,0,0,0;0,0,0,0], !![0,0,0,1;0,0,1,0;0,0,0,0;0,0,0,0], !![0,0,0,0;0,0,0,0;0,0,0,0;0,0,-1,0]]
private noncomputable def rp : A →ₐ[ℚ] M := liftAlgHom ℚ ⟨FreeAlgebra.lift ℚ mts, by
 intro u v h
 cases h with
 | sq i => simp [x]; revert i; decide +kernel
 | pos => simp [x]; decide +kernel
 | neg => simp [x]; decide +kernel⟩
private lemma rg (i) : rp (g i) = mts i := by simp [rp,g,x]
private lemma fo : ∀ i j k l : Fin 3, (mts i * mts j * mts k * mts l) 0 2 = 0 := by decide +kernel
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_468153.main) := by
 intro h
 have rel {u v} (r : OMA.S_mo_468153.Rel u v) := mkAlgHom_rel ℚ r
 have s (i) : g i * g i = 0 := by simpa [g] using rel (.sq i)
 have p : g 0 * g 1 + g 1 * g 2 + g 2 * g 0 = 0 := by simpa [g] using rel .pos
 have n : g 1 * g 0 + g 2 * g 1 + g 0 * g 2 = 0 := by simpa [g] using rel .neg
 let z := g 0 * g 1 + g 1 * g 0
 have cg (i) : z * g i = g i * z := by
  dsimp [z]; fin_cases i
  · linear_combination (norm := noncomm_ring <;> simp <;> abel) g 1 * s 0 - s 0 * g 1
  · linear_combination (norm := noncomm_ring <;> simp <;> abel) g 0 * s 1 - s 1 * g 0
  · linear_combination (norm := noncomm_ring <;> simp <;> abel) p * g 2 - g 2 * p + n * g 2 - g 2 * n - g 1 * s 2 + s 2 * g 0 - g 0 * s 2 + s 2 * g 1
 obtain ⟨q,hq⟩ := h z (by
  intro y
  obtain ⟨u,rfl⟩ := mkAlgHom_surjective ℚ OMA.S_mo_468153.Rel y
  induction u using FreeAlgebra.induction with
  | grade0 r => simp [commutes]
  | grade1 i => exact cg i
  | add a b ha hb => simp [mul_add,add_mul,ha,hb]
  | mul a b ha hb => rw [map_mul]; exact Commute.mul_right ha hb)
 have vn (t : A) (ht : t ∈ top) : rp t 0 2 = 0 := by
  induction ht using Submodule.span_induction with
  | mem u hu => obtain ⟨w,rfl⟩ := hu; simp only [map_mul,rg]; exact fo _ _ _ _
  | zero => simp
  | add a b ha hb ia ib => simp [Matrix.add_apply,ia,ib]
  | smul r a ha ia => simp [ia]
 have hz := vn _ hq
 simp [z,rg,Matrix.sub_apply,algebraMap_eq_smul_one] at hz
 norm_num [mts,mul_apply,Fin.sum_univ_succ] at hz
 exact absurd hz (by decide +kernel)

