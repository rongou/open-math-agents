import OMAStatements.S_mo_474866
import Mathlib

namespace W208

open OMA.S_mo_474866

def scale {n : ℕ} (c : ℝ) (a : Coeff n) : Coeff n :=
  ⟨c • a.val, fun i j => by simp [a.2 i j]⟩

def zc (n : ℕ) : Coeff n := ⟨0, fun _ _ => rfl⟩

theorem lower_scale {n : ℕ} (c : ℝ) (a : Coeff n) : lower (scale c a) = c • lower a := by
  simp [lower, scale, Matrix.fromBlocks_smul]

theorem upper_scale {n : ℕ} (c : ℝ) (a : Coeff n) : upper (scale c a) = c • upper a := by
  simp [upper, scale, Matrix.fromBlocks_smul]

theorem lower_zc (n : ℕ) : lower (zc n) = 0 := by simp [lower, zc]
theorem upper_zc (n : ℕ) : upper (zc n) = 0 := by simp [upper, zc]

theorem word_append {n : ℕ} (h : ℝ) (l1 l2 : List (Pair n)) :
    word h (l1 ++ l2) = word h l1 * word h l2 := by
  simp [word, List.map_append, List.prod_append]

theorem word_replicate {n : ℕ} (h : ℝ) (N : ℕ) (p : Pair n) :
    word h (List.replicate N p) =
      (NormedSpace.exp (h • lower p.1) * NormedSpace.exp (h • upper p.2)) ^ N := by
  simp [word, List.map_replicate, List.prod_replicate]

noncomputable def NN {n : ℕ} (ε : ℝ) (p : Pair n) : ℕ :=
  open scoped Matrix.Norms.Operator in
  ⌈(‖lower p.1‖ + ‖upper p.2‖) / ε⌉₊ + 1

noncomputable def blk {n : ℕ} (ε : ℝ) (p : Pair n) : List (Pair n) :=
  List.replicate (NN ε p) (scale (1 / (NN ε p : ℝ)) p.1, zc n) ++
    List.replicate (NN ε p) (zc n, scale (1 / (NN ε p : ℝ)) p.2)

theorem word_blk {n : ℕ} (h ε : ℝ) (p : Pair n) :
    word h (blk ε p) = word h [p] := by
  have hN : (NN ε p : ℝ) ≠ 0 := by unfold NN; positivity
  rw [blk, word_append, word_replicate, word_replicate]
  simp only [lower_zc, upper_zc, smul_zero, NormedSpace.exp_zero, mul_one, one_mul,
    lower_scale, upper_scale]
  rw [← Matrix.exp_nsmul, ← Matrix.exp_nsmul]
  have e1 : ∀ M : Big n, (NN ε p) • (h • ((1 / (NN ε p : ℝ)) • M)) = h • M := by
    intro M
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_comm, smul_smul, smul_smul, mul_assoc, mul_one_div_cancel hN, mul_one]
  rw [e1, e1]
  simp [word]

theorem word_flat {n : ℕ} (h ε : ℝ) (L : List (Pair n)) :
    word h (L.flatMap (blk ε)) = word h L := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rw [List.flatMap_cons, word_append, ih, word_blk]
    simp [word]

end W208

open OMA.S_mo_474866 W208 in
open scoped Matrix.Norms.Operator in
theorem OMA.solution : type_of% @OMA.S_mo_474866.main := by
  intro n _ A B C h _ _ L hf ε hε
  refine ⟨L.flatMap (blk ε), by rw [word_flat, hf], ?_⟩
  intro q hq
  rw [List.mem_flatMap] at hq
  obtain ⟨p, -, hq⟩ := hq
  have hNpos : (0 : ℝ) < NN ε p := by unfold NN; positivity
  have hbig : (‖lower p.1‖ + ‖upper p.2‖) / ε < NN ε p := by
    unfold NN
    push_cast
    linarith [Nat.le_ceil ((‖lower p.1‖ + ‖upper p.2‖) / ε)]
  have hsum : ‖lower p.1‖ + ‖upper p.2‖ < ε * NN ε p := by
    rwa [div_lt_iff₀ hε, mul_comm] at hbig
  have h1 : 0 ≤ ‖lower p.1‖ := norm_nonneg _
  have h2 : 0 ≤ ‖upper p.2‖ := norm_nonneg _
  have key : ∀ x : ℝ, 0 ≤ x → x < ε * NN ε p → ‖(1 / (NN ε p : ℝ))‖ * x < ε := by
    intro x _ hx
    rw [Real.norm_eq_abs, abs_of_pos (by positivity), one_div_mul_eq_div, div_lt_iff₀ hNpos]
    linarith
  rw [blk, List.mem_append, List.mem_replicate, List.mem_replicate] at hq
  rcases hq with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · simp only [lower_scale, upper_zc, norm_zero, norm_smul]
    exact ⟨key _ h1 (by linarith), hε⟩
  · simp only [upper_scale, lower_zc, norm_zero, norm_smul]
    exact ⟨hε, key _ h2 (by linarith)⟩
