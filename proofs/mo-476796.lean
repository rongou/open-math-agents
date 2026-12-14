import OMAStatements.S_mo_476796
import Mathlib

namespace OMA.MO476796

open OMA.S_mo_476796

open OMA.S_mo_476796

theorem rel_k_kinv : gen .k * gen .kinv = (1 : QuantumGroup) := by
  have h := RingQuot.mkAlgHom_rel ℚ Relations.k_kinv
  rw [map_mul, map_one] at h
  exact h

theorem rel_kinv_k : gen .kinv * gen .k = (1 : QuantumGroup) := by
  have h := RingQuot.mkAlgHom_rel ℚ Relations.kinv_k
  rw [map_mul, map_one] at h
  exact h

theorem rel_k_e : gen .k * gen .e = (9 : ℚ) • (gen .e * gen .k) := by
  have h := RingQuot.mkAlgHom_rel ℚ Relations.k_e
  rw [map_mul, map_nsmul, map_mul, ← Nat.cast_smul_eq_nsmul ℚ] at h
  have e9 : ((9 : ℕ) : ℚ) = 9 := by norm_num
  rw [e9] at h
  exact h

theorem rel_k_f : gen .k * gen .f = (1 / 9 : ℚ) • (gen .f * gen .k) := by
  have h := RingQuot.mkAlgHom_rel ℚ Relations.k_f
  rw [map_mul, map_smul, map_mul] at h
  exact h

theorem rel_e_f : gen .e * gen .f = gen .f * gen .e + (3 / 8 : ℚ) • (gen .k - gen .kinv) := by
  have h := RingQuot.mkAlgHom_rel ℚ Relations.e_f
  rw [map_sub, map_mul, map_mul, map_smul, map_sub] at h
  exact sub_eq_iff_eq_add'.mp h

theorem rel_kinv_e : gen .kinv * gen .e = (1 / 9 : ℚ) • (gen .e * gen .kinv) := by
  have h1 : gen .e * gen .k = (1 / 9 : ℚ) • (gen .k * gen .e) := by
    rw [rel_k_e, smul_smul]
    norm_num
  calc gen .kinv * gen .e = gen .kinv * (gen .e * gen .k) * gen .kinv := by
        rw [mul_assoc, mul_assoc, rel_k_kinv, mul_one]
    _ = (1 / 9 : ℚ) • (gen .kinv * gen .k * gen .e * gen .kinv) := by
        rw [h1]
        simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
    _ = (1 / 9 : ℚ) • (gen .e * gen .kinv) := by
        rw [rel_kinv_k, one_mul]

theorem rel_kinv_f : gen .kinv * gen .f = (9 : ℚ) • (gen .f * gen .kinv) := by
  have h1 : gen .f * gen .k = (9 : ℚ) • (gen .k * gen .f) := by
    rw [rel_k_f, smul_smul]
    norm_num
  calc gen .kinv * gen .f = gen .kinv * (gen .f * gen .k) * gen .kinv := by
        rw [mul_assoc, mul_assoc, rel_k_kinv, mul_one]
    _ = (9 : ℚ) • (gen .kinv * gen .k * gen .f * gen .kinv) := by
        rw [h1]
        simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
    _ = (9 : ℚ) • (gen .f * gen .kinv) := by
        rw [rel_kinv_k, one_mul]

theorem rel_k_kinv' (x : QuantumGroup) : gen .k * (gen .kinv * x) = x := by
  rw [← mul_assoc, rel_k_kinv, one_mul]

theorem rel_kinv_k' (x : QuantumGroup) : gen .kinv * (gen .k * x) = x := by
  rw [← mul_assoc, rel_kinv_k, one_mul]

theorem rel_k_e' (x : QuantumGroup) :
    gen .k * (gen .e * x) = (9 : ℚ) • (gen .e * (gen .k * x)) := by
  rw [← mul_assoc, rel_k_e, smul_mul_assoc, mul_assoc]

theorem rel_k_f' (x : QuantumGroup) :
    gen .k * (gen .f * x) = (1 / 9 : ℚ) • (gen .f * (gen .k * x)) := by
  rw [← mul_assoc, rel_k_f, smul_mul_assoc, mul_assoc]

theorem rel_kinv_e' (x : QuantumGroup) :
    gen .kinv * (gen .e * x) = (1 / 9 : ℚ) • (gen .e * (gen .kinv * x)) := by
  rw [← mul_assoc, rel_kinv_e, smul_mul_assoc, mul_assoc]

theorem rel_kinv_f' (x : QuantumGroup) :
    gen .kinv * (gen .f * x) = (9 : ℚ) • (gen .f * (gen .kinv * x)) := by
  rw [← mul_assoc, rel_kinv_f, smul_mul_assoc, mul_assoc]

theorem rel_e_f' (x : QuantumGroup) :
    gen .e * (gen .f * x) =
      gen .f * (gen .e * x) + (3 / 8 : ℚ) • (gen .k * x - gen .kinv * x) := by
  rw [← mul_assoc, rel_e_f, add_mul, mul_assoc, smul_mul_assoc, sub_mul]

noncomputable abbrev b4 : QuantumGroup :=
  gen .f * gen .e + (27 / 64 : ℚ) • (gen .k - gen .kinv)

theorem closure_facts :
    (adj .e (gen .kinv) = (8 / 9 : ℚ) • (gen .e * gen .kinv) ∧
     adj .f (gen .kinv) = (-8 : ℚ) • gen .f ∧
     adj .k (gen .kinv) = gen .kinv ∧
     adj .kinv (gen .kinv) = gen .kinv) ∧
    (adj .e (gen .e * gen .kinv) = 0 ∧
     adj .f (gen .e * gen .kinv) = (-8 : ℚ) • b4 ∧
     adj .k (gen .e * gen .kinv) = (9 : ℚ) • (gen .e * gen .kinv) ∧
     adj .kinv (gen .e * gen .kinv) = (1 / 9 : ℚ) • (gen .e * gen .kinv)) ∧
    (adj .e (gen .f) = (8 / 9 : ℚ) • b4 ∧
     adj .f (gen .f) = 0 ∧
     adj .k (gen .f) = (1 / 9 : ℚ) • gen .f ∧
     adj .kinv (gen .f) = (9 : ℚ) • gen .f) ∧
    (adj .e b4 = (-(5 / 12) : ℚ) • (gen .e * gen .kinv) ∧
     adj .f b4 = (15 / 4 : ℚ) • gen .f ∧
     adj .k b4 = b4 ∧
     adj .kinv b4 = b4) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    (simp only [adj, b4, mul_assoc, rel_k_kinv, rel_kinv_k, rel_k_e,
      rel_k_e', rel_k_f, rel_k_f', rel_kinv_e, rel_kinv_e', rel_kinv_f, rel_kinv_f', rel_e_f,
      rel_e_f', smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul, smul_add,
      smul_sub, smul_smul, mul_one, one_mul] <;> module)

noncomputable abbrev W : Submodule ℚ QuantumGroup :=
  Submodule.span ℚ {gen .kinv, gen .e * gen .kinv, gen .f, b4}

theorem m1 : gen .kinv ∈ W := Submodule.subset_span (by simp)

theorem m2 : gen .e * gen .kinv ∈ W := Submodule.subset_span (by simp)

theorem m3 : gen .f ∈ W := Submodule.subset_span (by simp)

theorem m4 : b4 ∈ W := Submodule.subset_span (by simp)

theorem adj_add (g : Generator) (y z : QuantumGroup) : adj g (y + z) = adj g y + adj g z := by
  cases g <;> simp only [adj, mul_add, add_mul, sub_mul] <;> abel

theorem adj_smul (g : Generator) (a : ℚ) (y : QuantumGroup) : adj g (a • y) = a • adj g y := by
  cases g <;> simp only [adj, mul_smul_comm, smul_mul_assoc, sub_mul, smul_sub]

theorem adj_zero (g : Generator) : adj g 0 = 0 := by
  cases g <;> simp [adj]

theorem adj_mem_W : ∀ (g : Generator) (x : QuantumGroup), x ∈ W → adj g x ∈ W := by
  intro g x hx
  obtain ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4'⟩, ⟨c1, c2, c3, c4⟩, ⟨d1, d2, d3, d4⟩⟩ := closure_facts
  induction hx using Submodule.span_induction with
  | mem y hy =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · cases g
      · rw [a1]; exact W.smul_mem _ m2
      · rw [a2]; exact W.smul_mem _ m3
      · rw [a3]; exact m1
      · rw [a4]; exact m1
    · cases g
      · rw [b1]; exact W.zero_mem
      · rw [b2]; exact W.smul_mem _ m4
      · rw [b3]; exact W.smul_mem _ m2
      · rw [b4']; exact W.smul_mem _ m2
    · cases g
      · rw [c1]; exact W.smul_mem _ m4
      · rw [c2]; exact W.zero_mem
      · rw [c3]; exact W.smul_mem _ m3
      · rw [c4]; exact W.smul_mem _ m3
    · cases g
      · rw [d1]; exact W.smul_mem _ m2
      · rw [d2]; exact W.smul_mem _ m3
      · rw [d3]; exact m4
      · rw [d4]; exact m4
  | zero =>
    rw [adj_zero]
    exact W.zero_mem
  | add y z _ _ hy hz =>
    rw [adj_add]
    exact W.add_mem hy hz
  | smul a y _ hy =>
    rw [adj_smul]
    exact W.smul_mem a hy

theorem cyclic_le : Cyclic ≤ W :=
  sInf_le (show W ∈ {V : Submodule ℚ QuantumGroup |
    gen .kinv ∈ V ∧ ∀ g x, x ∈ V → adj g x ∈ V} from ⟨m1, adj_mem_W⟩)

def gmat : Generator → Matrix (Fin 3) (Fin 3) ℚ
  | .e => !![0, 0, 0; 0, 0, 1; 0, 0, 0]
  | .f => !![0, 0, 0; 0, 0, 0; 0, 1, 0]
  | .k => !![1, 0, 0; 0, 3, 0; 0, 0, 1 / 3]
  | .kinv => !![1, 0, 0; 0, 1 / 3, 0; 0, 0, 3]

theorem gmat_rel : ∀ ⦃x y : Free⦄, Relations x y →
    FreeAlgebra.lift ℚ gmat x = FreeAlgebra.lift ℚ gmat y := by
  intro x y hxy
  cases hxy <;>
    simp only [freeGen, map_mul, map_sub, map_smul, map_nsmul, map_one,
      FreeAlgebra.lift_ι_apply, gmat] <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

noncomputable def rep : QuantumGroup →ₐ[ℚ] Matrix (Fin 3) (Fin 3) ℚ :=
  RingQuot.liftAlgHom ℚ ⟨FreeAlgebra.lift ℚ gmat, gmat_rel⟩

theorem rep_gen (g : Generator) : rep (gen g) = gmat g := by
  unfold rep gen freeGen
  rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

noncomputable def Vsub : Submodule ℚ QuantumGroup where
  carrier := {x | -82 * rep x 0 0 + 3 * rep x 1 1 + 27 * rep x 2 2 = 0}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, map_add, Matrix.add_apply] at *
    linarith
  zero_mem' := by
    simp
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_ofPred_eq, map_smul, Matrix.smul_apply, smul_eq_mul] at *
    linear_combination c * hx

theorem W_le : W ≤ Vsub := by
  apply Submodule.span_le.mpr
  intro y hy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
  rcases hy with rfl | rfl | rfl | rfl <;>
    show -82 * rep _ 0 0 + 3 * rep _ 1 1 + 27 * rep _ 2 2 = 0 <;>
    simp [map_mul, map_add, map_sub, map_smul, rep_gen, gmat, Matrix.mul_apply,
      Fin.sum_univ_three] <;> norm_num

theorem main' : Module.Finite ℚ Cyclic ∧ gen .k ∉ Cyclic := by
  constructor
  · have hW : FiniteDimensional ℚ W := FiniteDimensional.span_of_finite ℚ (Set.toFinite _)
    exact Submodule.finiteDimensional_of_le cyclic_le
  · intro hk
    have h1 : gen .k ∈ Vsub := W_le (cyclic_le hk)
    have h2 : -82 * rep (gen .k) 0 0 + 3 * rep (gen .k) 1 1 + 27 * rep (gen .k) 2 2 = 0 := h1
    simp [rep_gen, gmat] at h2
    norm_num at h2

end OMA.MO476796

theorem OMA.solution : type_of% @OMA.S_mo_476796.main := by
  exact OMA.MO476796.main'
