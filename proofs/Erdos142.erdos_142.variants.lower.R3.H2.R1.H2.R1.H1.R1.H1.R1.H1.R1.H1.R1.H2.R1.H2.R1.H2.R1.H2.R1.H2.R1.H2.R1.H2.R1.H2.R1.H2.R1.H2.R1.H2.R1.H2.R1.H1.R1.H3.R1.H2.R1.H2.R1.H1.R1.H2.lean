import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
import Mathlib

namespace CoordGeometryExtraction

/-! Published progression mathematics by OpenAI. Registry port and source extraction
by Thomas Fredrickson with Codex. Registry reduction R3 by @mucoucah. -/

section
namespace OAI

section

namespace Erdos3.BohrLattice.MinkowskiSecondBox

open scoped BigOperators Matrix
open Set Module Submodule

noncomputable def q12 (n : ℕ) : ℝ :=
  (2 : ℝ) ^ (n * (n - 1) / 2)

end Erdos3.BohrLattice.MinkowskiSecondBox

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.BohrLattice.MinkowskiDiagonalNormalization

open scoped BigOperators Matrix
open Set Submodule Module

noncomputable section

def divideCoordinates {n : ℕ} (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) :
    (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) where
  toFun x i := x i / r i
  invFun x i := x i * r i
  left_inv x := by
    funext i
    exact div_mul_cancel₀ (x i) (hr i).ne'
  right_inv x := by
    funext i
    exact mul_div_cancel_right₀ (x i) (hr i).ne'
  map_add' x y := by
    funext i
    exact add_div (x i) (y i) (r i)
  map_smul' a x := by
    funext i
    simp [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_assoc]

def normalizedBasis {n : ℕ} (b : Basis (Fin n) ℝ (Fin n → ℝ))
    (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) :
    Basis (Fin n) ℝ (Fin n → ℝ) :=
  b.map (divideCoordinates r hr)

@[simp] theorem normalizedBasis_apply {n : ℕ}
    (b : Basis (Fin n) ℝ (Fin n → ℝ))
    (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) (j i : Fin n) :
    normalizedBasis b r hr j i = b j i / r i := by
  simp [normalizedBasis, divideCoordinates]

theorem abs_det_normalizedBasis {n : ℕ}
    (b : Basis (Fin n) ℝ (Fin n → ℝ))
    (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) :
    |(Matrix.of (normalizedBasis b r hr)).det| =
      |(Matrix.of b).det| * (∏ i, r i)⁻¹ := by
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun i ↦ (r i)⁻¹)
  have hmatrix : Matrix.of (normalizedBasis b r hr) = Matrix.of b * D := by
    ext j i
    change b j i / r i = ∑ k, b j k * D k i
    rw [Finset.sum_eq_single i]
    · simp [D, div_eq_mul_inv]
    · intro k _ hki
      simp [D, hki]
    · simp
  have hdetD : D.det = (∏ i, r i)⁻¹ := by
    simp [D, Finset.prod_inv_distrib]
  have hprod : 0 < ∏ i, r i := Finset.prod_pos fun i _ ↦ hr i
  rw [hmatrix, Matrix.det_mul, hdetD, abs_mul, abs_inv, abs_of_pos hprod]

end

end Erdos3.BohrLattice.MinkowskiDiagonalNormalization

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open AddChar Finset
open scoped BigOperators

namespace CyclicBohr

variable {N : ℕ} [NeZero N]

noncomputable def character (r : ZMod N) : AddChar (ZMod N) ℂ :=
  AddChar.zmodAddEquiv r

@[simp] lemma norm_character (r x : ZMod N) : ‖character r x‖ = 1 := by
  simp [character]

end CyclicBohr
end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.FreimanModel

open scoped Pointwise

theorem exists_nonempty_large_fiber {α β : Type*} [Fintype β] [Nonempty β] [DecidableEq β]
    (A : Finset α) (hA : A.Nonempty) (f : α → β) :
    ∃ b : β, (A.filter fun x => f x = b).Nonempty ∧
      A.card ≤ Fintype.card β * (A.filter fun x => f x = b).card := by
  classical
  let k := Fintype.card β
  have hk : 0 < k := Fintype.card_pos
  let n := (A.card - 1) / k
  have hApos := hA.card_pos
  have hkn : k * n < A.card := by
    have hle : k * n ≤ A.card - 1 := Nat.mul_div_le (A.card - 1) k
    omega
  obtain ⟨b, _, hcard⟩ :=
    Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := A) (t := Finset.univ) (f := f) (fun _ _ => Finset.mem_univ _)
      (by simpa only [Finset.card_univ] using hkn)
  refine ⟨b, Finset.card_pos.mp ((Nat.zero_le n).trans_lt hcard), ?_⟩
  have hceil : A.card - 1 < k * (n + 1) := Nat.lt_mul_div_succ (A.card - 1) hk
  have hmul : k * (n + 1) ≤ k * (A.filter fun x => f x = b).card :=
    Nat.mul_le_mul_left k (by omega)
  change A.card ≤ k * (A.filter fun x => f x = b).card
  omega

end Erdos3.FreimanModel

end

section

namespace Erdos3

noncomputable def q9 (C : ℝ) (q : ℕ) : ℕ := ⌊2 * q * C⌋₊ + 1

theorem realBoxCellCount_pos (C : ℝ) (q : ℕ) : 0 < q9 C q := by
  unfold q9
  omega

theorem realBoxCellCount_le {C : ℝ} (hC : 0 ≤ C) (q : ℕ) :
    (q9 C q : ℝ) ≤ 2 * q * C + 1 := by
  unfold q9
  push_cast
  exact add_le_add (Nat.floor_le (by positivity)) (le_refl 1)

theorem realBoxCell_floor_lt {C : ℝ} (q : ℕ) (y : ℝ) (hy : |y| ≤ C) :
    ⌊(q : ℝ) * (y + C)⌋₊ < q9 C q := by
  have hupper : (q : ℝ) * (y + C) ≤ 2 * q * C := by
    have h := mul_le_mul_of_nonneg_left (abs_le.mp hy).2 (Nat.cast_nonneg (α := ℝ) q)
    nlinarith
  exact Nat.lt_succ_of_le (Nat.floor_mono hupper)

noncomputable def realBoxCellCenter (C : ℝ) (q n : ℕ) : ℝ :=
  ((n : ℝ) + 1 / 2) / q - C

theorem realBoxCell_offset {C : ℝ} (q : ℕ) (hq : 0 < q) (y : ℝ) (hy : |y| ≤ C) :
    |y - realBoxCellCenter C q ⌊(q : ℝ) * (y + C)⌋₊| ≤ (1 / 2 : ℝ) / q := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hnonneg : 0 ≤ (q : ℝ) * (y + C) := by
    exact mul_nonneg hqR.le (by linarith [(abs_le.mp hy).1])
  have hlo := Nat.floor_le hnonneg
  have hhi := Nat.lt_floor_add_one ((q : ℝ) * (y + C))
  have he : (q : ℝ) * (y - realBoxCellCenter C q ⌊(q : ℝ) * (y + C)⌋₊) =
      (q : ℝ) * (y + C) - (⌊(q : ℝ) * (y + C)⌋₊ + (1 / 2 : ℝ)) := by
    unfold realBoxCellCenter
    field_simp
    ring
  apply (le_div_iff₀ hqR).mpr
  calc
    _ = |(q : ℝ) * (y - realBoxCellCenter C q ⌊(q : ℝ) * (y + C)⌋₊)| := by
      rw [abs_mul, abs_of_pos hqR]
      ring
    _ ≤ _ := by rw [he]; apply abs_le.mpr; constructor <;> linarith

theorem exists_dense_real_box_cell {ι α : Type} [Fintype ι]
    (S : Finset α) (hS : S.Nonempty) (y : α → ι → ℝ)
    {C : ℝ} (hbound : ∀ a ∈ S, ∀ i, |y a i| ≤ C)
    (q : ℕ) (hq : 0 < q) :
    ∃ T ⊆ S, T.Nonempty ∧ S.card ≤ q9 C q ^ Fintype.card ι * T.card ∧
      ∃ c : ι → ℝ, (∀ i, |c i| ≤ C + (1 / 2 : ℝ) / q) ∧
        ∀ a ∈ T, ∀ i, |y a i - c i| ≤ (1 / 2 : ℝ) / q := by
  classical
  let m := q9 C q
  have hm : 0 < m := realBoxCellCount_pos C q
  let : NeZero m := ⟨hm.ne'⟩
  let label (a : α) (i : ι) : Fin m :=
    ⟨⌊(q : ℝ) * (y a i + C)⌋₊ % m, Nat.mod_lt _ hm⟩
  obtain ⟨b, hT, hcard⟩ := FreimanModel.exists_nonempty_large_fiber S hS label
  let T := S.filter (fun a => label a = b)
  let c : ι → ℝ := fun i => realBoxCellCenter C q (b i).val
  have hclose : ∀ a ∈ T, ∀ i, |y a i - c i| ≤ (1 / 2 : ℝ) / q := by
    intro a ha i
    have haS := (Finset.mem_filter.mp ha).1
    have he := congrArg Fin.val (congrFun (Finset.mem_filter.mp ha).2 i)
    change ⌊(q : ℝ) * (y a i + C)⌋₊ % m = (b i).val at he
    rw [Nat.mod_eq_of_lt (realBoxCell_floor_lt q (y a i) (hbound a haS i))] at he
    dsimp only [c]
    rw [← he]
    exact realBoxCell_offset q hq (y a i) (hbound a haS i)
  refine ⟨T, Finset.filter_subset _ _, hT, ?_, c, ?_, hclose⟩
  · simpa only [Fintype.card_fun, Fintype.card_fin] using hcard
  · obtain ⟨a, ha⟩ := hT
    intro i
    calc
      |c i| = |y a i - (y a i - c i)| := by congr 1; ring
      _ ≤ |y a i| + |y a i - c i| := abs_sub _ _
      _ ≤ C + (1 / 2 : ℝ) / q := add_le_add
        (hbound a (Finset.mem_filter.mp ha).1 i) (hclose a ha i)

end Erdos3

end

end OAI
end

section
namespace OAI

section

open scoped BigOperators

namespace Erdos3

theorem expect_fin_cons {G M : Type*} [Fintype G] [AddCommMonoid M] [Module ℚ≥0 M]
    {n : ℕ} (F : (Fin (n + 1) → G) → M) :
    (𝔼 x, F x) = 𝔼 a : G, 𝔼 y : Fin n → G, F (Fin.cons a y) := by
  calc
    (𝔼 x, F x) = 𝔼 p : G × (Fin n → G), F (Fin.cons p.1 p.2) := by
      apply Fintype.expect_equiv (Fin.consEquiv (fun _ : Fin (n + 1) ↦ G)).symm
      intro x
      congr 1
      simp
    _ = _ := by
      simpa using (Finset.expect_product' (Finset.univ : Finset G)
        (Finset.univ : Finset (Fin n → G)) (fun a y ↦ F (Fin.cons a y)))

theorem prod_bool_tuple_succ {M : Type*} [CommMonoid M] {n : ℕ}
    (F : (Fin (n + 1) → Bool) → M) :
    (∏ ω, F ω) =
      (∏ ω : Fin n → Bool, F (Fin.cons false ω)) *
        (∏ ω : Fin n → Bool, F (Fin.cons true ω)) := by
  calc
    (∏ ω, F ω) = ∏ q : Bool × (Fin n → Bool), F (Fin.cons q.1 q.2) := by
      apply Fintype.prod_equiv (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Bool)).symm
      intro ω
      simp
    _ = _ := by rw [Fintype.prod_prod_type]; simp [mul_comm]

end Erdos3

end

end OAI
end

section
namespace OAI

section

open scoped BigOperators

namespace Erdos3

variable {H : Type*} [AddCommGroup H] [Fintype H]

def q13 (f : H → ℂ) (h : H) : H → ℂ :=
  fun x ↦ f x * star (f (x + h))

noncomputable def gowersMoment : ℕ → (H → ℂ) → ℂ
  | 0, f => 𝔼 x, f x
  | j + 1, f => 𝔼 h, gowersMoment j (q13 f h)

omit [AddCommGroup H] in
theorem expect_star (f : H → ℂ) : (𝔼 x, star (f x)) = star (𝔼 x, f x) := by
  simp [Fintype.expect_eq_sum_div_card]

omit [AddCommGroup H] in
theorem expect_re (f : H → ℂ) : (𝔼 x, f x).re = 𝔼 x, (f x).re := by
  simp [Fintype.expect_eq_sum_div_card]

theorem expect_translate (f : H → ℂ) (x : H) : (𝔼 h, f (x + h)) = 𝔼 h, f h := by
  exact Fintype.expect_equiv (Equiv.addLeft x) _ f (fun _ ↦ rfl)

theorem gowersMoment_one (f : H → ℂ) :
    gowersMoment 1 f = (𝔼 x, f x) * star (𝔼 x, f x) := by
  change (𝔼 h, 𝔼 x, f x * star (f (x + h))) = _
  rw [Finset.expect_comm]
  calc
    (𝔼 x, 𝔼 h, f x * star (f (x + h))) =
        𝔼 x, f x * star (𝔼 h, f h) := by
      apply Finset.expect_congr rfl
      intro x hx
      rw [← Finset.mul_expect, expect_translate (fun h ↦ star (f h)), expect_star]
    _ = _ := (Finset.expect_mul _ _ _).symm

theorem gowersMoment_re_nonneg (j : ℕ) (f : H → ℂ) :
    0 ≤ (gowersMoment (j + 1) f).re := by
  induction j generalizing f with
  | zero =>
    rw [gowersMoment_one]
    change 0 ≤ ((𝔼 x, f x) * starRingEnd ℂ (𝔼 x, f x)).re
    rw [Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  | succ j ih =>
    rw [gowersMoment, expect_re]
    exact Finset.expect_nonneg (fun h _ ↦ ih (q13 f h))

noncomputable def gowersNorm (j : ℕ) (f : H → ℂ) : ℝ :=
  (gowersMoment j f).re ^ (((2 ^ j : ℕ) : ℝ)⁻¹)

theorem gowersNorm_nonneg (j : ℕ) (f : H → ℂ) : 0 ≤ gowersNorm (j + 1) f :=
  Real.rpow_nonneg (gowersMoment_re_nonneg j f) _

theorem gowersNorm_pow (j : ℕ) (f : H → ℂ) :
    gowersNorm (j + 1) f ^ (2 ^ (j + 1)) = (gowersMoment (j + 1) f).re := by
  exact Real.rpow_inv_natCast_pow (n := 2 ^ (j + 1)) (gowersMoment_re_nonneg j f)
    (pow_ne_zero _ (by norm_num))

end Erdos3

end

section

open scoped BigOperators

namespace Erdos3

def q15 : ℕ → (ℂ →+* ℂ)
  | 0 => RingHom.id ℂ
  | n + 1 => (starRingEnd ℂ).comp (q15 n)

theorem conjugationPower_star (n : ℕ) (z : ℂ) :
    q15 n (star z) = star (q15 n z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change star (q15 n (star z)) = star (star (q15 n z))
    exact congrArg star ih

variable {H : Type*} [AddCommGroup H]

variable [Fintype H]

end Erdos3

end

section

open scoped BigOperators

namespace Erdos3

variable {H : Type*} [AddCommGroup H] [Fintype H]

def crossDerivative (f g : H → ℂ) (h : H) : H → ℂ :=
  fun x ↦ f x * star (g (x + h))

omit [Fintype H] in
@[simp] theorem crossDerivative_self (f : H → ℂ) (h : H) :
    crossDerivative f f h = q13 f h := rfl

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped Matrix

theorem factorial_le_exp_sq (r : ℕ) :
    (r.factorial : ℝ) ≤ Real.exp ((r : ℝ) ^ 2) := by
  calc
    (r.factorial : ℝ) ≤ (r : ℝ) ^ r := by exact_mod_cast Nat.factorial_le_pow r
    _ ≤ (Real.exp r) ^ r := pow_le_pow_left₀ (Nat.cast_nonneg _)
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp r)) r
    _ = Real.exp ((r : ℝ) ^ 2) := by rw [← Real.exp_nat_mul]; congr 1; ring

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open Topology

variable {ι : Type*}

def realIntegerGrid : Set (ι → ℝ) := Set.range (fun z : ι → ℤ => fun i => (z i : ℝ))

theorem isClosedEmbedding_integerVectors :
    IsClosedEmbedding (fun z : ι → ℤ => fun i => (z i : ℝ)) :=
  IsClosedEmbedding.piMap (fun _ => Real.isClosedEmbedding_intCast)

variable [Finite ι]

theorem isDiscrete_realIntegerGrid : IsDiscrete (realIntegerGrid : Set (ι → ℝ)) :=
  isClosedEmbedding_integerVectors.isEmbedding.isInducing.isDiscrete_range

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

theorem exists_natPolynomial_eval_budget (P : Polynomial ℕ) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ p : ℝ, 0 ≤ p →
      P.eval₂ (Nat.castRingHom ℝ) p ≤ (p + N) ^ N := by
  let N := P.eval 1 + P.natDegree + 2
  refine ⟨N, by dsimp [N]; omega, ?_⟩
  intro p hp
  have hN : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by dsimp [N]; omega)
  have ht : 1 ≤ p + N := by linarith
  have hcoeff : ((P.eval 1 : ℕ) : ℝ) ≤ p + N := by
    have h : P.eval 1 ≤ N := by dsimp [N]; omega
    exact (Nat.cast_le.mpr h).trans (le_add_of_nonneg_left hp)
  have hsum : (∑ n ∈ P.support, (P.coeff n : ℝ)) = ((P.eval 1 : ℕ) : ℝ) := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    simp only [one_pow, mul_one, Nat.cast_sum]
  calc
    P.eval₂ (Nat.castRingHom ℝ) p = ∑ n ∈ P.support, (P.coeff n : ℝ) * p ^ n := by
      rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
      rfl
    _ ≤ ∑ n ∈ P.support, (P.coeff n : ℝ) * (p + N) ^ P.natDegree := by
      apply Finset.sum_le_sum
      intro n hn
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply (pow_le_pow_left₀ hp (le_add_of_nonneg_right (Nat.cast_nonneg N)) n).trans
      exact pow_le_pow_right₀ ht (Polynomial.le_natDegree_of_mem_supp n hn)
    _ = ((P.eval 1 : ℕ) : ℝ) * (p + N) ^ P.natDegree := by rw [← Finset.sum_mul, hsum]
    _ ≤ (p + N) * (p + N) ^ P.natDegree :=
      mul_le_mul_of_nonneg_right hcoeff (pow_nonneg (by linarith) _)
    _ = (p + N) ^ (P.natDegree + 1) := (pow_succ' _ _).symm
    _ ≤ (p + N) ^ N := pow_le_pow_right₀ ht (by dsimp [N]; omega)

end Erdos3

end

end OAI
end

section
namespace OAI

section

open scoped BigOperators ComplexConjugate ENNReal Real

open Finset Function MeasureTheory Set

namespace Erdos3.CircleFourier

noncomputable section

abbrev Circle := UnitAddCircle

def character (x : Circle) : ℂ := AddCircle.toCircle x

@[simp]
theorem character_zero : character 0 = 1 := by
  simp [character]

@[simp]
theorem character_add (x y : Circle) : character (x + y) = character x * character y := by
  unfold character
  rw [AddCircle.toCircle_add]
  rfl

@[simp]
theorem character_nsmul (n : ℕ) (x : Circle) : character (n • x) = character x ^ n := by
  unfold character
  rw [AddCircle.toCircle_nsmul]
  rfl

@[simp]
theorem character_zsmul (n : ℤ) (x : Circle) : character (n • x) = character x ^ n := by
  unfold character
  rw [AddCircle.toCircle_zsmul]
  rfl

@[simp]
theorem character_finset_sum {I : Type*} (s : Finset I) (f : I → Circle) :
    character (∑ i ∈ s, f i) = ∏ i ∈ s, character (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, ih, character_add]

@[simp]
theorem character_fintype_sum {I : Type*} [Fintype I] (f : I → Circle) :
    character (∑ i, f i) = ∏ i, character (f i) := by
  simp

end
end Erdos3.CircleFourier

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem matrix_det_abs_le_row_bounds (A : Matrix ι ι ℝ) (H : ι → ℝ)
    (hA : ∀ i j, |A i j| ≤ H i) :
    |A.det| ≤ (Fintype.card ι).factorial * ∏ i, H i := by
  rw [Matrix.det_apply']
  calc
    _ ≤ ∑ σ : Equiv.Perm ι, |((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, A (σ i) i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm ι, ∏ i, H i := by
      apply Finset.sum_le_sum
      intro σ _
      have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
        rw [← Int.cast_abs, Equiv.Perm.sign_abs, Int.cast_one]
      rw [abs_mul, hsign, one_mul, Finset.abs_prod]
      calc
        _ ≤ ∏ i, H (σ i) :=
          Finset.prod_le_prod (fun i _ => abs_nonneg _) (fun i _ => hA (σ i) i)
        _ = ∏ i, H i := Equiv.prod_comp σ H
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

theorem matrix_adjugate_entry_abs_le (A : Matrix ι ι ℝ) {H : ℝ}
    (hA : ∀ i j, |A i j| ≤ H) (i j : ι) :
    |A.adjugate i j| ≤ (Fintype.card ι).factorial * H ^ (Fintype.card ι - 1) := by
  rw [Matrix.adjugate_apply]
  let K : ι → ℝ := fun k => if k = j then 1 else H
  have hentry : ∀ k l, |(A.updateRow j (Pi.single i 1)) k l| ≤ K k := by
    intro k l
    by_cases hk : k = j
    · subst k
      simp only [Matrix.updateRow_self, K, ite_true, Pi.single_apply]
      split_ifs <;> norm_num
    · simpa only [Matrix.updateRow_ne hk, K, hk, ite_false] using hA k l
  have hprod : (∏ k, K k) = H ^ (Fintype.card ι - 1) := by
    rw [← Finset.mul_prod_erase Finset.univ K (Finset.mem_univ j)]
    have hj : K j = 1 := by simp [K]
    rw [hj, one_mul]
    calc
      (∏ k ∈ Finset.univ.erase j, K k) = ∏ _k ∈ Finset.univ.erase j, H := by
        apply Finset.prod_congr rfl
        intro k hk
        simp only [K, Finset.ne_of_mem_erase hk, ite_false]
      _ = _ := by simp
  simpa only [hprod] using matrix_det_abs_le_row_bounds _ K hentry

theorem matrix_inverse_entry_abs_le (A : Matrix ι ι ℝ) {H κ : ℝ}
    (hA : ∀ i j, |A i j| ≤ H) (hκ : 0 < κ) (hdet : κ ≤ |A.det|)
    (i j : ι) :
    |A⁻¹ i j| ≤ ((Fintype.card ι).factorial * H ^ (Fintype.card ι - 1)) / κ := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_inv]
  have hcof := matrix_adjugate_entry_abs_le A hA i j
  have hinv : |A.det|⁻¹ ≤ κ⁻¹ := inv_anti₀ hκ hdet
  calc
    _ ≤ κ⁻¹ * ((Fintype.card ι).factorial * H ^ (Fintype.card ι - 1)) :=
      mul_le_mul hinv hcof (abs_nonneg _) (inv_nonneg.mpr hκ.le)
    _ = _ := by rw [div_eq_mul_inv]; ring

end Erdos3

end

end OAI
end

section
namespace OAI

section

open scoped BigOperators

namespace Erdos3

variable {H : Type*} [AddCommGroup H] [Fintype H]

noncomputable def q17 : (j : ℕ) → ((Fin j → Bool) → H → ℂ) → ℂ
  | 0, F => 𝔼 x, F default x
  | j + 1, F => 𝔼 h, q17 j
      (fun ω ↦ crossDerivative (F (Fin.cons false ω)) (F (Fin.cons true ω)) h)

theorem mixedGowersMoment_const (j : ℕ) (f : H → ℂ) :
    q17 j (fun _ ↦ f) = gowersMoment j f := by
  induction j generalizing f with
  | zero => rfl
  | succ j ih => simp only [q17, crossDerivative_self, ih, gowersMoment]

end Erdos3

end

section

open scoped BigOperators

namespace Erdos3

def q16 {j : ℕ} (ω : Fin j → Bool) : ℕ :=
  ∑ i, if ω i then 1 else 0

@[simp] theorem booleanWeight_cons_false {j : ℕ} (ω : Fin j → Bool) :
    q16 (Fin.cons false ω) = q16 ω := by
  unfold q16
  rw [Fin.sum_univ_succ]
  simp

@[simp] theorem booleanWeight_cons_true {j : ℕ} (ω : Fin j → Bool) :
    q16 (Fin.cons true ω) = q16 ω + 1 := by
  unfold q16
  rw [Fin.sum_univ_succ]
  simp [Nat.add_comm]

variable {H : Type*} [AddCommGroup H]

def cubeShift {j : ℕ} (hs : Fin j → H) (ω : Fin j → Bool) : H :=
  ∑ i, if ω i then hs i else 0

@[simp] theorem cubeShift_cons_false {j : ℕ} (h : H) (hs : Fin j → H)
    (ω : Fin j → Bool) : cubeShift (Fin.cons h hs) (Fin.cons false ω) = cubeShift hs ω := by
  simp [cubeShift, Fin.sum_univ_succ]

@[simp] theorem cubeShift_cons_true {j : ℕ} (h : H) (hs : Fin j → H)
    (ω : Fin j → Bool) : cubeShift (Fin.cons h hs) (Fin.cons true ω) = h + cubeShift hs ω := by
  simp [cubeShift, Fin.sum_univ_succ]

def q14 {j : ℕ} (F : (Fin j → Bool) → H → ℂ) (hs : Fin j → H) (x : H) : ℂ :=
  ∏ ω, q15 (q16 ω) (F ω (x + cubeShift hs ω))

@[simp] theorem mixedCubeProduct_zero (F : (Fin 0 → Bool) → H → ℂ)
    (hs : Fin 0 → H) (x : H) : q14 F hs x = F default x := by
  unfold q14
  rw [Fintype.prod_subsingleton _ (default : Fin 0 → Bool)]
  simp [q16, cubeShift, q15]

theorem mixedCubeProduct_cons {j : ℕ} (F : (Fin (j + 1) → Bool) → H → ℂ)
    (h : H) (hs : Fin j → H) (x : H) :
    q14 F (Fin.cons h hs) x =
      q14 (fun ω ↦ F (Fin.cons false ω)) hs x *
        star (q14 (fun ω ↦ F (Fin.cons true ω)) hs (x + h)) := by
  simp only [q14]
  rw [prod_bool_tuple_succ]
  simp only [booleanWeight_cons_false, booleanWeight_cons_true,
    cubeShift_cons_false, cubeShift_cons_true, q15, RingHom.comp_apply,
    starRingEnd_apply, ← add_assoc]
  change _ = _ * (starRingEnd ℂ) _
  rw [map_prod]
  simp only [starRingEnd_apply]

theorem mixedCubeProduct_crossDerivative {j : ℕ} (F G : (Fin j → Bool) → H → ℂ)
    (h : H) (hs : Fin j → H) (x : H) :
    q14 (fun ω ↦ crossDerivative (F ω) (G ω) h) hs x =
      q14 F hs x * star (q14 G hs (x + h)) := by
  simp only [q14, crossDerivative, map_mul, conjugationPower_star,
    Finset.prod_mul_distrib]
  change _ = _ * (starRingEnd ℂ) _
  rw [map_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro ω hω
  congr 3
  abel

variable [Fintype H]

theorem mixedGowersMoment_eq_expect_cube {j : ℕ} (F : (Fin j → Bool) → H → ℂ) :
    q17 j F = 𝔼 hs : Fin j → H, 𝔼 x, q14 F hs x := by
  induction j with
  | zero => simp [q17]
  | succ j ih =>
    rw [q17, expect_fin_cons]
    simp_rw [ih, mixedCubeProduct_crossDerivative, mixedCubeProduct_cons]

end Erdos3

end

end OAI
end

section
namespace OAI

section

open scoped BigOperators

namespace Erdos3

variable {H : Type*} [AddCommGroup H] [Fintype H]

noncomputable def finiteFourierCoeff (f : H → ℂ) (χ : AddChar H ℂ) : ℂ :=
  𝔼 x, f x * star (χ x)

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem conjugationPower_eq_if_mod (n : ℕ) (z : ℂ) :
    q15 n z = if n % 2 = 0 then z else star z := by
  induction n with
  | zero => simp [q15]
  | succ n ih =>
    have hn : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hn with hn | hn <;>
      simp [q15, ih, Nat.add_mod, hn]

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.CircleFourier

theorem exists_real_character_phase {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ r : ℝ, character (r : Circle) = z := by
  let c : _root_.Circle := ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩
  obtain ⟨t, ht⟩ := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).surjective c
  rw [AddCircle.homeomorphCircle_apply] at ht
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective t
  exact ⟨r, congrArg (fun c : _root_.Circle => (c : ℂ)) ht⟩

end Erdos3.CircleFourier

namespace Erdos3.CyclicBohr

variable {N : ℕ} [NeZero N]

theorem exists_real_frequency_phase (r : ZMod N) :
    ∃ theta : ℝ, ∀ x : ZMod N,
      CircleFourier.character (((x.val : ℝ) * theta : ℝ) : CircleFourier.Circle) = character r x := by
  obtain ⟨theta, htheta⟩ := CircleFourier.exists_real_character_phase (norm_character r 1)
  refine ⟨theta, ?_⟩
  intro x
  have hphase : (((x.val : ℝ) * theta : ℝ) : CircleFourier.Circle) =
      x.val • (theta : CircleFourier.Circle) := by
    simpa only [nsmul_eq_mul] using
      (AddCircle.coe_nsmul (p := (1 : ℝ)) (n := x.val) (x := theta))
  rw [hphase, CircleFourier.character_nsmul, htheta]
  calc
    _ = character r (x.val • (1 : ZMod N)) := (AddChar.map_nsmul_eq_pow _ _ _).symm
    _ = character r x := by simp

end Erdos3.CyclicBohr

end

section

namespace Erdos3

open scoped BigOperators

theorem CircleFourier.character_affine_integer_combination
    {I : Type*} [Fintype I] (a t : ℝ) (b : I → ℝ) (x : I → ℤ) :
    character ((t * (a + ∑ i, (x i : ℝ) * b i) : ℝ) : Circle) =
      character ((t * a : ℝ) : Circle) *
        ∏ i, character ((t * b i : ℝ) : Circle) ^ (x i) := by
  classical
  have hcoe (v : I → ℝ) : ((∑ i, v i : ℝ) : Circle) = ∑ i, (v i : Circle) :=
    map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) v Finset.univ
  rw [mul_add, Finset.mul_sum, AddCircle.coe_add, character_add, hcoe, character_fintype_sum]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [← character_zsmul, ← AddCircle.coe_zsmul]
  congr 1
  congr 1
  simp only [zsmul_eq_mul]
  ring

theorem exists_affine_cyclic_character_phase {I : Type*} [Fintype I]
    {N : ℕ} [NeZero N] (ξ : (I → ℤ) →+ ZMod N) (ξ₀ : ZMod N) :
    ∃ (a : ℝ) (b : I → ℝ), ∀ (x : I → ℤ) (n : ZMod N),
      CircleFourier.character
        (((n.val : ℝ) * (a + ∑ i, (x i : ℝ) * b i) : ℝ) : CircleFourier.Circle) =
          AddChar.zmodAddEquiv (ξ₀ + ξ x) n := by
  classical
  obtain ⟨a, ha⟩ := CyclicBohr.exists_real_frequency_phase ξ₀
  choose b hb using fun i => CyclicBohr.exists_real_frequency_phase (ξ (Pi.single i 1))
  simp only [CyclicBohr.character] at ha hb
  refine ⟨a, b, ?_⟩
  intro x n
  have hx : ξ x = ∑ i, (x i) • ξ (Pi.single i 1) := by
    conv_lhs => rw [pi_eq_sum_univ' x]
    rw [map_sum]
    simp only [map_zsmul]
  rw [CircleFourier.character_affine_integer_combination, ha n, hx]
  simp only [map_add, map_sum, map_zsmul, AddChar.add_apply, AddChar.sum_apply,
    AddChar.zsmul_apply]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [hb i n]

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

theorem exists_divisible_character_extension
    {A G Q : Type} [AddCommGroup A] [AddCommGroup G] [AddCommGroup Q]
    [DivisibleBy Q ℤ] (η : A →+ G) (φ : A →+ Q)
    (hker : ∀ x, η x = 0 → φ x = 0) :
    ∃ θ : G →+ Q, ∀ x, θ (η x) = φ x := by
  let : Module.Injective ℤ Q := (Module.Baer.of_divisible Q).injective
  let f := (QuotientAddGroup.kerLift η).toIntLinearMap
  let g := (QuotientAddGroup.lift η.ker φ (fun x hx => hker x hx)).toIntLinearMap
  obtain ⟨θ, hθ⟩ := Module.Injective.out f (QuotientAddGroup.kerLift_injective η) g
  exact ⟨θ.toAddMonoidHom, fun x => hθ (QuotientAddGroup.mk x)⟩

theorem exists_cyclic_real_character_lift
    {A : Type} [AddCommGroup A] {N : ℕ} [NeZero N]
    (η : A →+ ZMod N) (φ : A →+ AddCircle (1 : ℝ))
    (hker : ∀ x, η x = 0 → φ x = 0) :
    ∃ t ∈ Set.Ico (0 : ℝ) 1,
      (∃ k : ℤ, (N : ℝ) * t = (k : ℝ)) ∧
      ∀ (x : A) (n : ℤ), η x = (n : ZMod N) →
        φ x = (((n : ℝ) * t : ℝ) : AddCircle (1 : ℝ)) := by
  obtain ⟨χ, hχ⟩ := exists_divisible_character_extension η φ hker
  obtain ⟨t, ht, he⟩ := AddCircle.eq_coe_Ico (χ 1)
  have hN : N • χ 1 = 0 := by rw [← map_nsmul]; simp [nsmul_eq_mul]
  refine ⟨t, ht, ?_, ?_⟩
  · rw [← he, ← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at hN
    obtain ⟨k, hk⟩ := hN
    exact ⟨k, by simpa [nsmul_eq_mul] using hk.symm⟩
  · intro x n hn
    rw [← hχ x, hn]
    have hcast : (n : ZMod N) = n • (1 : ZMod N) := by simp [zsmul_eq_mul]
    rw [hcast, map_zsmul, ← he, ← AddCircle.coe_zsmul]
    congr 1
    simp [zsmul_eq_mul]

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped Matrix

theorem basis_coordinate_matrix_mulVec {K E ι : Type*} [Field K]
    [AddCommGroup E] [Module K E] {k : ℕ}
    (b : Module.Basis (Fin k) K E) (f : E →ₗ[K] (ι → K)) (x : E) :
    Matrix.of (fun i j => f (b j) i) *ᵥ (fun j => b.repr x j) = f x := by
  funext i
  have hs := congrArg (fun y => f y i) (b.sum_repr x)
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hs
  simpa only [Matrix.mulVec, dotProduct, Matrix.of_apply, mul_comm] using hs

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open Module MeasureTheory

variable {ι : Type*} [Fintype ι]

noncomputable def q7 : Submodule ℤ (ι → ℝ) :=
  Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι))

instance integerCoordinateLattice_discrete :
    DiscreteTopology (q7 (ι := ι)) :=
  inferInstanceAs (DiscreteTopology (Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι))))

instance integerCoordinateLattice_full : IsZLattice ℝ (q7 (ι := ι)) :=
  inferInstanceAs (IsZLattice ℝ (Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι))))

theorem mem_integerCoordinateLattice_iff (x : ι → ℝ) :
    x ∈ q7 ↔ x ∈ realIntegerGrid := by
  change x ∈ Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι)) ↔ _
  rw [(Pi.basisFun ℝ ι).mem_span_iff_repr_mem ℤ x]
  constructor
  · intro hx
    have h : ∀ i, ∃ n : ℤ, (n : ℝ) = x i := by
      intro i
      simpa using hx i
    choose z hz using h
    exact ⟨z, funext hz⟩
  · rintro ⟨z, hz⟩ i
    exact ⟨z i, by simpa using congrFun hz i⟩

theorem integerCoordinateLattice_covolume :
    ZLattice.covolume (q7 (ι := ι)) = 1 := by
  change ZLattice.covolume (Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι))) = 1
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume
    (ZSpan.isAddFundamentalDomain (Pi.basisFun ℝ ι) volume), measureReal_def]
  have hv : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ ι)) = 1 := by
    rw [ZSpan.fundamentalDomain_pi_basisFun, volume_pi, Measure.pi_pi]
    simp only [Real.volume_Ico, sub_zero, ENNReal.ofReal_one, Finset.prod_const_one]
  rw [hv]
  simp

theorem integer_lattice_covolume_eq_index
    (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L]
    (hL : L ≤ q7) :
    ZLattice.covolume L = L.toAddSubgroup.relIndex q7.toAddSubgroup := by
  have h := ZLattice.covolume_div_covolume_eq_relIndex L q7 hL
  simpa only [integerCoordinateLattice_covolume, div_one] using h

end Erdos3

end

section

namespace Erdos3

open Module

variable {ι : Type*}

def q4 : (ι → ℤ) →ₗ[ℤ] (ι → ℝ) where
  toFun x i := (x i : ℝ)
  map_add' x y := by ext i; simp
  map_smul' a x := by ext i; simp

theorem integerVectorRealMap_injective :
    Function.Injective (q4 (ι := ι)) := by
  intro x y h
  ext i
  exact Int.cast_injective (congrFun h i)

variable [Fintype ι] {N : ℕ}

noncomputable def integerVectorRealEquiv :
    (ι → ℤ) ≃ₗ[ℤ] (q7 (ι := ι)) :=
  LinearEquiv.ofBijective
    (q4.codRestrict q7 (fun x =>
      (mem_integerCoordinateLattice_iff _).mpr ⟨x, rfl⟩))
    ⟨fun _ _ h => integerVectorRealMap_injective (congrArg Subtype.val h), by
      intro y
      obtain ⟨x, hx⟩ := (mem_integerCoordinateLattice_iff _).mp y.property
      exact ⟨x, Subtype.ext hx⟩⟩

def q1 (η : (ι → ℤ) →+ ZMod N) : Submodule ℤ (ι → ℝ) :=
  (LinearMap.ker η.toIntLinearMap).map q4

omit [Fintype ι] in
theorem integerVectorRealMap_mem_cyclicIntegerKernel
    (η : (ι → ℤ) →+ ZMod N) (x : ι → ℤ) :
    q4 x ∈ q1 η ↔ η x = 0 := by
  constructor
  · rintro ⟨y, hy, he⟩
    exact integerVectorRealMap_injective he ▸ hy
  · intro hx
    exact ⟨x, hx, rfl⟩

theorem cyclicIntegerKernel_le_integerCoordinateLattice
    (η : (ι → ℤ) →+ ZMod N) : q1 η ≤ q7 := by
  rintro y ⟨x, _, rfl⟩
  exact (mem_integerCoordinateLattice_iff _).mpr ⟨x, rfl⟩

instance cyclicIntegerKernel_discrete (η : (ι → ℤ) →+ ZMod N) :
    DiscreteTopology (q1 η) := by
  apply isDiscrete_iff_discreteTopology.mp
  apply isDiscrete_realIntegerGrid.mono
  intro y hy
  exact (mem_integerCoordinateLattice_iff _).mp
    (cyclicIntegerKernel_le_integerCoordinateLattice η hy)

omit [Fintype ι] in
theorem nsmul_integerVectorRealMap_mem_cyclicIntegerKernel
    (η : (ι → ℤ) →+ ZMod N) (x : ι → ℤ) :
    N • q4 x ∈ q1 η := by
  rw [← map_nsmul, integerVectorRealMap_mem_cyclicIntegerKernel, map_nsmul]
  simp [nsmul_eq_mul]

instance cyclicIntegerKernel_full [NeZero N] (η : (ι → ℤ) →+ ZMod N) :
    IsZLattice ℝ (q1 η) := by
  classical
  constructor
  apply top_unique
  rw [← (Pi.basisFun ℝ ι).span_eq]
  apply Submodule.span_le.mpr
  rintro y ⟨i, rfl⟩
  have hmem := nsmul_integerVectorRealMap_mem_cyclicIntegerKernel η (Pi.single i 1)
  have hcast : q4 (Pi.single i (1 : ℤ)) = Pi.basisFun ℝ ι i := by
    ext j
    simp [q4, Pi.basisFun_apply, Pi.single_apply]
  rw [hcast] at hmem
  have hmemR : (N : ℝ) • Pi.basisFun ℝ ι i ∈ q1 η := by
    rw [Nat.cast_smul_eq_nsmul]
    exact hmem
  have hspan : (N : ℝ) • Pi.basisFun ℝ ι i ∈
      Submodule.span ℝ (q1 η : Set (ι → ℝ)) := Submodule.subset_span hmemR
  have hscale := (Submodule.span ℝ (q1 η : Set (ι → ℝ))).smul_mem
    ((N : ℝ)⁻¹) hspan
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [smul_smul, inv_mul_cancel₀ hN, one_smul] at hscale
  exact hscale

theorem cyclicIntegerKernel_covolume_eq_card_range [NeZero N]
    (η : (ι → ℤ) →+ ZMod N) :
    ZLattice.covolume (q1 η) = (Nat.card η.range : ℝ) := by
  classical
  rw [integer_lattice_covolume_eq_index _ (cyclicIntegerKernel_le_integerCoordinateLattice η)]
  have hindex : (q1 η).toAddSubgroup.relIndex
      q7.toAddSubgroup = Nat.card η.range := by
    let e := (integerVectorRealEquiv (ι := ι)).toAddEquiv.toAddMonoidHom
    let H := (q1 η).toAddSubgroup.addSubgroupOf
      (q7 (ι := ι)).toAddSubgroup
    have he : H.comap e = η.ker := by
      ext x
      exact integerVectorRealMap_mem_cyclicIntegerKernel η x
    change H.index = Nat.card η.range
    rw [← H.index_comap_of_surjective (f := e) (integerVectorRealEquiv (ι := ι)).surjective,
      he, AddSubgroup.index_ker]
  exact_mod_cast hindex

end Erdos3

end

section

namespace Erdos3

open Module BohrLattice.MinkowskiDiagonalNormalization
open scoped BigOperators Matrix

theorem lattice_basis_coordinates_bound
    {r : ℕ} (Λ : Submodule ℤ (Fin r → ℝ)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (b : Basis (Fin r) ℤ Λ) (ρ : Fin r → ℝ) (hρ : ∀ j, 0 < ρ j)
    {H : ℝ} (hH : 0 ≤ H) (hb : ∀ i j, |(b i : Fin r → ℝ) j| ≤ H * ρ j)
    (hcov : (∏ j, ρ j) ≤ ZLattice.covolume Λ)
    (x : Fin r → ℝ) (hx : ∀ j, |x j| ≤ ρ j) (i : Fin r) :
    |(b.ofZLatticeBasis ℝ Λ).equivFun x i| ≤
      (r : ℝ) * r.factorial * H ^ (r - 1) := by
  classical
  let B := b.ofZLatticeBasis ℝ Λ
  let M : Matrix (Fin r) (Fin r) ℝ := fun i j => B j i / ρ i
  have hM : M = (Matrix.of (normalizedBasis B ρ hρ))ᵀ := by
    ext i j
    simp [M]
  have hB : |(Matrix.of B).det| = ZLattice.covolume Λ := by
    have he : (B : Fin r → Fin r → ℝ) = fun j => (b j : Fin r → ℝ) :=
      funext (fun j => Basis.ofZLatticeBasis_apply ℝ Λ b j)
    rw [he]
    exact (ZLattice.covolume_eq_det Λ b).symm
  have hprod : 0 < ∏ j, ρ j := Finset.prod_pos (fun j _ => hρ j)
  have hdet : 1 ≤ |M.det| := by
    rw [hM, Matrix.det_transpose, abs_det_normalizedBasis, hB, ← div_eq_mul_inv]
    exact (le_div_iff₀ hprod).mpr (by simpa using hcov)
  have hentry : ∀ j k, |M j k| ≤ H := by
    intro j k
    change |B k j / ρ j| ≤ H
    rw [abs_div, abs_of_pos (hρ j)]
    apply (div_le_iff₀ (hρ j)).mpr
    simpa only [B, Basis.ofZLatticeBasis_apply] using hb k j
  have hinv : ∀ j k, |M⁻¹ j k| ≤ (r.factorial : ℝ) * H ^ (r - 1) := by
    intro j k
    simpa only [Fintype.card_fin, div_one] using
      matrix_inverse_entry_abs_le M hentry (by norm_num : (0 : ℝ) < 1) hdet j k
  have hMx : M.mulVec (B.equivFun x) = fun j => x j / ρ j := by
    exact basis_coordinate_matrix_mulVec B (divideCoordinates ρ hρ).toLinearMap x
  have hback : M⁻¹.mulVec (fun j => x j / ρ j) = B.equivFun x := by
    rw [← hMx, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
      (isUnit_iff_ne_zero.mpr (abs_pos.mp (lt_of_lt_of_le zero_lt_one hdet))), Matrix.one_mulVec]
  have hsmall (j) : |x j / ρ j| ≤ 1 := by
    rw [abs_div, abs_of_pos (hρ j)]
    exact (div_le_one (hρ j)).mpr (hx j)
  change |B.equivFun x i| ≤ _
  rw [← hback]
  change |∑ j, M⁻¹ i j * (x j / ρ j)| ≤ _
  calc
    _ ≤ ∑ j, |M⁻¹ i j * (x j / ρ j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin r, (r.factorial : ℝ) * H ^ (r - 1) := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      have h := mul_le_mul (hinv i j) (hsmall j) (abs_nonneg _) (by positivity)
      simpa only [mul_one] using h
    _ = _ := by simp [mul_assoc]

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open Module

variable {ι κ : Type} [Fintype ι] [Fintype κ] {N : ℕ} [NeZero N]
  (η : (ι → ℤ) →+ ZMod N) (b : Basis κ ℤ (q1 η))

noncomputable def q5 : (ι → ℝ) ≃ₗ[ℝ] (κ → ℝ) :=
  (b.ofZLatticeBasis ℝ (q1 η)).equivFun

noncomputable def q8 (i : κ) :
    (ι → ℤ) →+ AddCircle (1 : ℝ) where
  toFun x := (q5 η b (q4 x) i : ℝ)
  map_zero' := by simp
  map_add' x y := by simp only [map_add, Pi.add_apply, AddCircle.coe_add]

theorem cyclicKernelCoordinateCharacter_eq_zero (x : ι → ℤ) (hx : η x = 0) (i : κ) :
    q8 η b i x = 0 := by
  let y : q1 η :=
    ⟨q4 x, (integerVectorRealMap_mem_cyclicIntegerKernel η x).mpr hx⟩
  change ((b.ofZLatticeBasis ℝ (q1 η)).repr (y : ι → ℝ) i :
    AddCircle (1 : ℝ)) = 0
  rw [Basis.ofZLatticeBasis_repr_apply]
  apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
  exact ⟨b.repr y i, by simp⟩

theorem cyclicKernelCoordinateCharacters_eq_zero_iff (x : ι → ℤ) :
    (∀ i, q8 η b i x = 0) ↔ η x = 0 := by
  refine ⟨?_, fun hx i => cyclicKernelCoordinateCharacter_eq_zero η b x hx i⟩
  intro h
  apply (integerVectorRealMap_mem_cyclicIntegerKernel η x).mp
  rw [← b.ofZLatticeBasis_span ℝ (q1 η)]
  rw [Basis.mem_span_iff_repr_mem]
  intro i
  obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp (h i)
  exact ⟨z, by simpa [q5, Basis.equivFun_apply] using hz⟩

theorem cyclicKernelCoordinateCharacters_eq_iff (x y : ι → ℤ) :
    (∀ i, q8 η b i x =
      q8 η b i y) ↔ η x = η y := by
  rw [← sub_eq_zero, ← map_sub, ← cyclicKernelCoordinateCharacters_eq_zero_iff η b]
  simp only [map_sub, sub_eq_zero]

theorem exists_cyclic_kernel_real_frequencies :
    ∃ t : κ → ℝ, (∀ i, t i ∈ Set.Ico (0 : ℝ) 1) ∧
      (∀ i, ∃ k : ℤ, (N : ℝ) * t i = (k : ℝ)) ∧
      ∀ (x : ι → ℤ) (n : ℤ), η x = (n : ZMod N) → ∀ i,
        ((q5 η b (q4 x) i : ℝ) :
          AddCircle (1 : ℝ)) = (((n : ℝ) * t i : ℝ) : AddCircle (1 : ℝ)) := by
  have h := fun i => exists_cyclic_real_character_lift η
    (q8 η b i)
    (fun x hx => cyclicKernelCoordinateCharacter_eq_zero η b x hx i)
  choose t ht hperiod hformula using h
  exact ⟨t, ht, hperiod, fun x n hn i => hformula i x n hn⟩

theorem cyclicKernelCoordinateCharacters_injOn
    (S : Set (ι → ℤ)) (hη : Set.InjOn η S) :
    Set.InjOn (fun x i => q8 η b i x) S := by
  intro x hx y hy hxy
  apply hη hx hy
  exact (cyclicKernelCoordinateCharacters_eq_iff η b x y).mp (congrFun hxy)

theorem exists_affine_cyclic_kernel_real_frequencies
    (h₀ : ZMod N) :
    ∃ t : κ → ℝ, (∀ i, t i ∈ Set.Ico (0 : ℝ) 1) ∧
      (∀ i, ∃ k : ℤ, (N : ℝ) * t i = (k : ℝ)) ∧
      ∀ (h : ZMod N) (x : ι → ℤ), h = h₀ + η x → ∀ i,
        ((q5 η b (q4 x) i : ℝ) :
          AddCircle (1 : ℝ)) =
            ((((h.val : ℝ) - h₀.val) * t i : ℝ) : AddCircle (1 : ℝ)) := by
  obtain ⟨t, ht, hperiod, hformula⟩ := exists_cyclic_kernel_real_frequencies η b
  refine ⟨t, ht, hperiod, ?_⟩
  intro h x hx i
  have he : η x = (((h.val : ℤ) - h₀.val : ℤ) : ZMod N) := by
    simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [hx, add_sub_cancel_left]
  simpa only [Int.cast_sub, Int.cast_natCast] using hformula x _ he i

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {ι G : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup G]

noncomputable def q10 (R : ι → ℕ) : Finset (ι → ℤ) :=
  Fintype.piFinset (fun i => Finset.Icc (-(R i : ℤ)) (R i : ℤ))

@[simp] theorem mem_centeredIntegerBox (R : ι → ℕ) (x : ι → ℤ) :
    x ∈ q10 R ↔ ∀ i, |x i| ≤ (R i : ℤ) := by
  simp only [q10, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]

@[simp] theorem card_centeredIntegerBox (R : ι → ℕ) :
    (q10 R).card = ∏ i, (2 * R i + 1) := by
  rw [q10, Fintype.card_piFinset]
  apply Finset.prod_congr rfl
  intro i _
  rw [Int.card_Icc]
  omega

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.IntegerBasisReduction.Mahler

open scoped BigOperators
open Module

end Erdos3.IntegerBasisReduction.Mahler

end

section

namespace Erdos3

open Module
open scoped BigOperators

theorem proper_cyclic_kernel_box_card_le_covolume
    {ι : Type} [Fintype ι] {N : ℕ} [NeZero N]
    (η : (ι → ℤ) →+ ZMod N) (R : ι → ℕ)
    (hinj : Set.InjOn η {x | ∀ i, |x i| ≤ (R i : ℤ)}) :
    ((∏ i, (2 * R i + 1) : ℕ) : ℝ) ≤ ZLattice.covolume (q1 η) := by
  classical
  let f : {x // x ∈ q10 R} → η.range := fun x => η.rangeRestrict x.val
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    exact hinj ((mem_centeredIntegerBox R x.val).mp x.property)
      ((mem_centeredIntegerBox R y.val).mp y.property) (congrArg Subtype.val h)
  have hc := Nat.card_le_card_of_injective f hf
  have hcard : (q10 R).card ≤ Nat.card η.range := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using hc
  rw [card_centeredIntegerBox] at hcard
  rw [cyclicIntegerKernel_covolume_eq_card_range]
  exact_mod_cast hcard

theorem proper_cyclic_kernel_covolume_lower_bound
    {ι : Type} [Fintype ι] {N : ℕ} [NeZero N]
    (η : (ι → ℤ) →+ ZMod N) (R : ι → ℕ)
    (hinj : Set.InjOn η {x | ∀ i, |x i| ≤ (R i : ℤ)}) :
    (∏ i, ((R i : ℝ) + 1)) ≤ ZLattice.covolume (q1 η) := by
  have hp : (∏ i, (R i + 1)) ≤ ∏ i, (2 * R i + 1) := by
    gcongr with i
    omega
  have hpR : (∏ i, ((R i : ℝ) + 1)) ≤ ((∏ i, (2 * R i + 1) : ℕ) : ℝ) := by
    exact_mod_cast hp
  exact hpR.trans (proper_cyclic_kernel_box_card_le_covolume η R hinj)

noncomputable def q3 (r : ℕ) (δ : ℝ) : ℝ :=
  (r : ℝ) * BohrLattice.MinkowskiSecondBox.q12 r * 2 ^ r / δ

theorem properCyclicKernelBasisBound_nonneg (r : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    0 ≤ q3 r δ := by
  unfold q3 BohrLattice.MinkowskiSecondBox.q12
  positivity

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open Module

noncomputable def q2 (r : ℕ) (δ : ℝ) : ℝ :=
  (r : ℝ) * r.factorial * q3 r δ ^ (r - 1)

theorem properCyclicCoordinateBound_nonneg (r : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    0 ≤ q2 r δ := by
  have h := properCyclicKernelBasisBound_nonneg r hδ
  unfold q2
  positivity

end Erdos3

end

section

namespace Erdos3

theorem properCyclicKernelBasisBound_le_exp {r : ℕ} {p : ℝ}
    (hp : 0 ≤ p) (hr : (r : ℝ) ≤ p) :
    q3 r (Real.exp (-p)) ≤ Real.exp ((p + 4) ^ 3) := by
  have htwo : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hpow (k : ℕ) : (2 : ℝ) ^ k ≤ Real.exp (2 * (k : ℝ)) := by
    calc
      _ ≤ (Real.exp 2) ^ k := pow_le_pow_left₀ (by norm_num) htwo k
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hk : r * (r - 1) / 2 ≤ r * r :=
    (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left r (Nat.sub_le _ _))
  have hkR : ((r * (r - 1) / 2 : ℕ) : ℝ) ≤ p ^ 2 := by
    have h : ((r * (r - 1) / 2 : ℕ) : ℝ) ≤ (r : ℝ) * r := by exact_mod_cast hk
    exact h.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) r])
  have hM : BohrLattice.MinkowskiSecondBox.q12 r ≤ Real.exp (2 * p ^ 2) :=
    (hpow _).trans (Real.exp_le_exp.mpr (by linarith))
  have h2r : (2 : ℝ) ^ r ≤ Real.exp (2 * p) :=
    (hpow r).trans (Real.exp_le_exp.mpr (by linarith))
  have hrp : (r : ℝ) ≤ Real.exp p := hr.trans
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp p))
  have hM0 : 0 ≤ BohrLattice.MinkowskiSecondBox.q12 r := by
    unfold BohrLattice.MinkowskiSecondBox.q12
    positivity
  have hmain : q3 r (Real.exp (-p)) ≤ Real.exp (2 * p ^ 2 + 4 * p) := by
    unfold q3
    rw [Real.exp_neg, div_eq_mul_inv, inv_inv]
    calc
      _ ≤ Real.exp p * Real.exp (2 * p ^ 2) * Real.exp (2 * p) * Real.exp p := by gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  apply hmain.trans
  apply Real.exp_le_exp.mpr
  have h : 0 ≤ p ^ 3 + 10 * p ^ 2 + 44 * p + 64 := by positivity
  nlinarith

theorem properCyclicCoordinateBound_le_exp {r : ℕ} {p : ℝ}
    (hp : 0 ≤ p) (hr : (r : ℝ) ≤ p) :
    q2 r (Real.exp (-p)) ≤ Real.exp ((p + 4) ^ 5) := by
  have hB := properCyclicKernelBasisBound_le_exp hp hr
  have hB0 := properCyclicKernelBasisBound_nonneg r (Real.exp_pos (-p))
  have hrp : (r : ℝ) ≤ Real.exp p := hr.trans
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp p))
  have hfac : (r.factorial : ℝ) ≤ Real.exp (p ^ 2) :=
    (factorial_le_exp_sq r).trans (Real.exp_le_exp.mpr
      (by nlinarith [Nat.cast_nonneg (α := ℝ) r]))
  have hsub : ((r - 1 : ℕ) : ℝ) ≤ p :=
    (Nat.cast_le.mpr (Nat.sub_le r 1)).trans hr
  have hpower : q3 r (Real.exp (-p)) ^ (r - 1) ≤
      Real.exp (p * (p + 4) ^ 3) := by
    calc
      _ ≤ (Real.exp ((p + 4) ^ 3)) ^ (r - 1) := pow_le_pow_left₀ hB0 hB _
      _ = Real.exp (((r - 1 : ℕ) : ℝ) * (p + 4) ^ 3) := by rw [Real.exp_nat_mul]
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hsub (by positivity))
  have hmain : q2 r (Real.exp (-p)) ≤
      Real.exp (p + p ^ 2 + p * (p + 4) ^ 3) := by
    unfold q2
    calc
      _ ≤ Real.exp p * Real.exp (p ^ 2) * Real.exp (p * (p + 4) ^ 3) := by gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]
  apply hmain.trans
  apply Real.exp_le_exp.mpr
  have h : 0 ≤ p ^ 5 + 19 * p ^ 4 + 148 * p ^ 3 + 591 * p ^ 2 + 1215 * p + 1024 := by
    positivity
  nlinarith

end Erdos3

end

section

namespace Erdos3

open Module

noncomputable def centeredCircleLift (z : AddCircle (1 : ℝ)) : ℝ :=
  (AddCircle.equivIco (1 : ℝ) (-(1 / 2)) z).val

theorem centeredCircleLift_coe {y : ℝ} (hy : |y| ≤ 1 / 4) :
    centeredCircleLift (y : AddCircle (1 : ℝ)) = y := by
  apply AddCircle.equivIco_coe_of_mem
  constructor <;> linarith [(abs_le.mp hy).1, (abs_le.mp hy).2]

noncomputable def q6 {r N : ℕ}
    (t c : Fin r → ℝ) (h₀ h : ZMod N) : Fin r → ℝ :=
  fun i => centeredCircleLift
    (((((h.val : ℝ) - h₀.val) * t i - c i) : ℝ) : AddCircle (1 : ℝ))

end Erdos3

end

section

namespace Erdos3

theorem local_cyclic_torus_cell_count_le_exp {r : ℕ} {p : ℝ}
    (hp : 0 ≤ p) (hr : (r : ℝ) ≤ p) :
    ((q9 (q2 r (Real.exp (-p))) 8 : ℕ) : ℝ) ^ r ≤
      Real.exp ((r : ℝ) * ((p + 4) ^ 5 + 17)) := by
  have hC := properCyclicCoordinateBound_le_exp hp hr
  have hC0 := properCyclicCoordinateBound_nonneg r (Real.exp_pos (-p))
  have hm := realBoxCellCount_le hC0 8
  have hE : 1 ≤ Real.exp ((p + 4) ^ 5) := Real.one_le_exp (by positivity)
  have h17 : (17 : ℝ) ≤ Real.exp 17 := by linarith [Real.add_one_le_exp (17 : ℝ)]
  have hcount : (q9 (q2 r (Real.exp (-p))) 8 : ℝ) ≤
      Real.exp ((p + 4) ^ 5 + 17) := by
    calc
      _ ≤ 17 * Real.exp ((p + 4) ^ 5) := by norm_num at hm; linarith
      _ ≤ Real.exp 17 * Real.exp ((p + 4) ^ 5) :=
        mul_le_mul_of_nonneg_right h17 (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  calc
    _ ≤ (Real.exp ((p + 4) ^ 5 + 17)) ^ r := pow_le_pow_left₀ (Nat.cast_nonneg _) hcount r
    _ = _ := (Real.exp_nat_mul _ _).symm

theorem local_cyclic_torus_total_loss_le {r : ℕ} {p : ℝ}
    (hp : 0 ≤ p) (hr : (r : ℝ) ≤ p) :
    p + (r : ℝ) * ((p + 4) ^ 5 + 17) ≤ (p + 4) ^ 7 := by
  let U := p + 4
  have hU : 4 ≤ U := by dsimp [U]; linarith
  have h1 : 1 ≤ U := by linarith
  have hU0 : 0 ≤ U := by linarith
  have hpow : (4 : ℝ) ^ 3 ≤ U ^ 3 := pow_le_pow_left₀ (by norm_num) hU 3
  have hlinear : 18 * U ≤ U ^ 4 := by
    have h := mul_le_mul_of_nonneg_right hpow hU0
    nlinarith
  calc
    _ ≤ U + U * (U ^ 5 + 17) := by dsimp [U]; gcongr <;> linarith
    _ = U ^ 6 + 18 * U := by ring
    _ ≤ U ^ 6 + U ^ 4 := add_le_add (le_refl _) hlinear
    _ ≤ U ^ 6 + U ^ 6 := add_le_add (le_refl _) (pow_le_pow_right₀ h1 (by omega))
    _ ≤ U ^ 7 := by
      have h := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ U by linarith) (pow_nonneg hU0 6)
      nlinarith

theorem local_cyclic_torus_density {r N : ℕ} {p : ℝ}
    (hp : 0 ≤ p) (hr : (r : ℝ) ≤ p) (J K : Finset (ZMod N))
    (hJ : Real.exp (-p) * N ≤ (J.card : ℝ))
    (hK : J.card ≤ q9 (q2 r (Real.exp (-p))) 8 ^ r * K.card) :
    Real.exp (-((p + 4) ^ 7)) * N ≤ (K.card : ℝ) := by
  let L := (r : ℝ) * ((p + 4) ^ 5 + 17)
  have hcount := local_cyclic_torus_cell_count_le_exp hp hr
  have hretain : Real.exp (-(p + L)) * N ≤ (K.card : ℝ) := by
    apply (mul_le_mul_iff_right₀ (Real.exp_pos L)).mp
    calc
      _ = Real.exp (-p) * N := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ (J.card : ℝ) := hJ
      _ ≤ ((q9 (q2 r (Real.exp (-p))) 8 : ℕ) : ℝ) ^ r * K.card := by
        exact_mod_cast hK
      _ ≤ Real.exp L * K.card := mul_le_mul_of_nonneg_right hcount (Nat.cast_nonneg _)
  exact (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (neg_le_neg (local_cyclic_torus_total_loss_le hp hr)))
    (Nat.cast_nonneg N)).trans hretain

end Erdos3

end

end OAI
end

section
/- OpenAI’s cyclic inverse estimate, written using the Boolean cube and a specified class of bounded complex test functions. Thomas Fredrickson with Codex extracted this formulation for the rectangular R1 shift. -/
namespace Erdos142Cube
open Real
open scoped BigOperators
noncomputable def moment {n : ℕ} [NeZero n] (d : ℕ) (f : ZMod n → ℂ) : ℝ :=
  (𝔼 h : Fin d → ZMod n, 𝔼 x : ZMod n, ∏ v : Fin d → Bool,
    let z := f (x + ∑ i, if v i then h i else 0)
    if (∑ i, if v i then 1 else 0 : ℕ) % 2 = 0 then z else star z).re

end Erdos142Cube
end

section
/- Proper cyclic integral kernels on the full integer box. OpenAI formal proof, integrated for Thomas Fredrickson’s rectangular route with Codex. -/
namespace Erdos142Integral
open Module
def Input : Prop :=
 ∀ (n : ℕ+) (r : ℕ) (f : (Fin r → ℤ) →+ ZMod n) (R : Fin r → ℕ),
 let w := fun i => (R i:ℤ)
 let D := Finset.Icc (-w) w
 Set.InjOn f D → ∃ b : Basis (Fin r) ℤ f.toIntLinearMap.ker, ∀ i j,
 |((b i).1 j:ℝ)| ≤ r*(2:ℝ)^(r*(r-1)/2+r)/(D.card/(n:ℝ))*(R j+1)
end Erdos142Integral
end

section
namespace Erdos142Integral
open OAI.Erdos3 Module
open scoped Pointwise
theorem mem_box {r : ℕ} (R : Fin r → ℕ) (x : Fin r → ℤ) :
    x ∈ Finset.Icc (-(fun i => (R i : ℤ))) (fun i => (R i : ℤ)) ↔ ∀ i, |x i| ≤ (R i : ℤ) := by
  rw [Finset.mem_Icc]
  exact ⟨fun h i => abs_le.mpr ⟨h.1 i,h.2 i⟩,fun h =>
    ⟨fun i => (abs_le.mp (h i)).1,fun i => (abs_le.mp (h i)).2⟩⟩

theorem rearrange (r : ℕ) (d : ℝ) :
    q3 r d = r*(2:ℝ)^(r*(r-1)/2+r)/d := by
  unfold q3 BohrLattice.MinkowskiSecondBox.q12
  rw [pow_add,mul_assoc]

end Erdos142Integral
end

section
namespace Erdos142Integral
open OAI.Erdos3 Module
open scoped Pointwise
theorem point (supply : Input)
    {r N : ℕ} [NeZero N] (η : (Fin r → ℤ) →+ ZMod N) (R : Fin r → ℕ)
    (hinj : Set.InjOn η {x | ∀ i, |x i| ≤ (R i : ℤ)})
    (h₀ : ZMod N) (J : Finset (ZMod N))
    (δ : ℝ) (hδ : 0 < δ) (hdense : δ * N ≤ (J.card : ℝ))
    (hrep : ∀ h ∈ J, ∃ x : Fin r → ℤ, (∀ i, |x i| ≤ (R i : ℤ)) ∧ h = h₀ + η x) :
    ∃ b : Basis (Fin r) ℤ (q1 η), ∀ i j,
      |(b i : Fin r → ℝ) j| ≤ q3 r δ * ((R j : ℝ) + 1) := by
  classical
  let n : ℕ+ := ⟨N,Nat.pos_of_ne_zero (NeZero.ne N)⟩
  let D := Finset.Icc (-(fun i => (R i : ℤ))) (fun i => (R i : ℤ))
  have hn : (0:ℝ) < N := by exact_mod_cast n.property
  have hi : Set.InjOn η D := by
    intro x hx y hy h
    exact hinj ((mem_box R x).1 hx) ((mem_box R y).1 hy) h
  have bounded : ∃ b : Basis (Fin r) ℤ η.toIntLinearMap.ker, ∀ i j,
      |((b i).1 j : ℝ)| ≤ r*(2:ℝ)^(r*(r-1)/2+r)/(D.card/(N:ℝ))*(R j+1) :=
    supply n r η R hi
  obtain ⟨b,hb⟩ := bounded
  let e : η.toIntLinearMap.ker ≃ₗ[ℤ] q1 η :=
    Submodule.equivMapOfInjective q4 integerVectorRealMap_injective η.toIntLinearMap.ker
  have hsub : J ⊆ D.image (fun x => h₀+η x) := by
    intro h hh
    obtain ⟨x,hx,eq⟩ := hrep h hh
    exact Finset.mem_image.mpr ⟨x,(mem_box R x).2 hx,eq.symm⟩
  have hcount : J.card ≤ D.card := (Finset.card_le_card hsub).trans Finset.card_image_le
  have hd : δ ≤ D.card/(N:ℝ) := (le_div_iff₀ hn).2 (hdense.trans (by exact_mod_cast hcount))
  refine ⟨b.map e,?_⟩
  intro i j
  rw [Basis.map_apply,rearrange]
  change |((b i).1 j : ℝ)| ≤ _
  apply (hb i j).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact div_le_div_of_nonneg_left (by positivity) hδ hd
end Erdos142Integral
end

section
namespace OAI

section

namespace Erdos3

open Module
open scoped BigOperators

variable {ι κ D V : Type} [Fintype ι] [Fintype κ]
  [AddCommGroup V] [Module ℝ V]

noncomputable def q11
    (B : Basis ι ℝ (κ → ℝ)) (β : κ → D → V) (i : ι) (d : D) : V :=
  ∑ j, B i j • β j d

noncomputable def affineBasisConstant
    (B : Basis ι ℝ (κ → ℝ)) (α : D → V) (β : κ → D → V) (c : ι → ℝ) (d : D) : V :=
  α d + ∑ i, c i • q11 B β i d

theorem affine_basis_coordinate_sum
    (B : Basis ι ℝ (κ → ℝ)) (β : κ → D → V) (v : ι → ℝ) (d : D) :
    (∑ j, B.equivFun.symm v j • β j d) = ∑ i, v i • q11 B β i d := by
  classical
  rw [Basis.equivFun_symm_apply]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, q11,
    Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

theorem affine_basis_change
    (B : Basis ι ℝ (κ → ℝ)) (α : D → V) (β : κ → D → V)
    (c u : ι → ℝ) (d : D) :
    α d + ∑ j, B.equivFun.symm (c + u) j • β j d =
      affineBasisConstant B α β c d + ∑ i, u i • q11 B β i d := by
  rw [affine_basis_coordinate_sum]
  simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, affineBasisConstant, add_assoc]

end Erdos3

end

end OAI
end

section
/- The recovered inverse estimate and the bounded native class used by the actual R1 shift detector. -/
namespace Erdos142Cube
open Real OAI.Erdos3
open scoped BigOperators

theorem norm_pow_eq {n : ℕ} [NeZero n] (s : ℕ) (f : ZMod n → ℂ) :
    gowersNorm (s+1) f ^ (2^(s+1) : ℕ) = moment (s+1) f := by
  rw [gowersNorm_pow, ← mixedGowersMoment_const, mixedGowersMoment_eq_expect_cube]
  simp only [moment,q14,conjugationPower_eq_if_mod,q16,cubeShift]

end Erdos142Cube
end

section
namespace Erdos142Coordinates
open Real Set OAI.Erdos3
open scoped BigOperators Classical Finset
def Input : Prop :=
 ∃ k : ℕ, 2 ≤ k ∧ ∀ (n : ℕ+) (p : ℝ), 0 ≤ p → ∀ f : ZMod n → ℂ, (∀ x, ‖f x‖ ≤ 1) →
 let G := ZMod n
 let m := 𝔼 h : Fin 3 → G, 𝔼 x, ∏ v : Fin 3 → Bool,
  let z := f (x+∑ i, if v i then h i else 0)
  if (∑ i, if v i then 1 else 0 : ℕ)%2=0 then z else star z
 let y := (p+k)^k
 exp (-p)^8 ≤ m.re → ∃ H : Finset G, exp (-y)*n ≤ #H ∧ ∃ (r : ℕ) (R : Fin r → ℕ) (e a : (Fin r → ℤ) →+ G) (u v : G),
 let D := {x | ∀ i, |x i| ≤ (R i:ℤ)}
 (r:ℝ) ≤ y ∧ InjOn e D ∧ ∀ h ∈ H, ∃ z ∈ D, h=u+e z ∧
 exp (-y) ≤ ‖𝔼 x, f x*star (f (x+h))*star (AddChar.zmodAddEquiv (v+a z) x)‖

theorem point (input : Input) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ gowersNorm 3 f →
      ∃ H : Finset (ZMod N), H.Nonempty ∧
        Real.exp (-((p + C) ^ C)) * N ≤ (H.card : ℝ) ∧
        ∃ (r : ℕ) (R : Fin r → ℕ) (η ξ : (Fin r → ℤ) →+ ZMod N) (h₀ ξ₀ : ZMod N),
          (r : ℝ) ≤ (p + C) ^ C ∧ Set.InjOn η (q10 R : Set _) ∧
          ∀ h ∈ H, ∃ x : Fin r → ℤ, (∀ i, |x i| ≤ (R i : ℤ)) ∧ h = h₀ + η x ∧
            Real.exp (-((p + C) ^ C)) ≤ ‖finiteFourierCoeff (q13 f h)
              (AddChar.zmodAddEquiv (ξ₀ + ξ x))‖ := by
  obtain ⟨k,hk,loc⟩ := input
  refine ⟨k,hk,?_⟩
  intro n _ p hp f hf hG
  have hmass : exp (-p)^8 ≤ Erdos142Cube.moment 3 f :=
    (pow_le_pow_left₀ (exp_nonneg _) hG 8).trans_eq (Erdos142Cube.norm_pow_eq 2 f)
  obtain ⟨H,hd,r,R,e,a,u,v,hr,inj,per⟩ := loc ⟨n,Nat.pos_of_ne_zero (NeZero.ne n)⟩ p hp f hf hmass
  have hpos : 0 < (#H:ℝ) := lt_of_lt_of_le (mul_pos (exp_pos _) (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n))) hd
  have hne : H.Nonempty := Finset.card_pos.mp (by exact_mod_cast hpos)
  have hD : (q10 R : Set (Fin r → ℤ)) = {x : Fin r → ℤ | ∀ i, |x i| ≤ (R i:ℤ)} := by
    ext x
    exact mem_centeredIntegerBox R x
  exact ⟨H,hne,hd,r,R,e,a,u,v,hr,hD.symm ▸ inj,per⟩
end Erdos142Coordinates
end

section
namespace Erdos142CoordKernel
open OAI OAI.Erdos3 Module
open scoped BigOperators Pointwise

theorem exists_proper_affine_torus_basis (kernel : Erdos142Integral.Input)
    {r N : ℕ} [NeZero N] (η : (Fin r → ℤ) →+ ZMod N) (R : Fin r → ℕ)
    (hinj : Set.InjOn η {x | ∀ i, |x i| ≤ (R i : ℤ)})
    (h₀ : ZMod N) (J : Finset (ZMod N))
    (δ : ℝ) (hδ : 0 < δ) (hdense : δ * N ≤ (J.card : ℝ))
    (hrep : ∀ h ∈ J, ∃ x : Fin r → ℤ, (∀ i, |x i| ≤ (R i : ℤ)) ∧ h = h₀ + η x) :
    ∃ b : Basis (Fin r) ℤ (q1 η),
      (∀ i j, |(b i : Fin r → ℝ) j| ≤ q3 r δ * ((R j : ℝ) + 1)) ∧
      ∃ t : Fin r → ℝ, (∀ i, t i ∈ Set.Ico (0 : ℝ) 1) ∧
        (∀ i, ∃ k : ℤ, (N : ℝ) * t i = (k : ℝ)) ∧
        ∀ (h : ZMod N) (x : Fin r → ℤ), h = h₀ + η x → ∀ i,
          ((q5 η b (q4 x) i : ℝ) :
            AddCircle (1 : ℝ)) =
              ((((h.val : ℝ) - h₀.val) * t i : ℝ) : AddCircle (1 : ℝ)) := by
  obtain ⟨b, hb⟩ := Erdos142Integral.point kernel η R hinj h₀ J δ hδ hdense hrep
  exact ⟨b, hb, exists_affine_cyclic_kernel_real_frequencies η b h₀⟩

theorem exists_controlled_cyclic_torus_model (kernel : Erdos142Integral.Input)
    {r N : ℕ} [NeZero N] (η : (Fin r → ℤ) →+ ZMod N) (R : Fin r → ℕ)
    (hinj : Set.InjOn η {x | ∀ i, |x i| ≤ (R i : ℤ)})
    (h₀ : ZMod N) (J : Finset (ZMod N))
    (δ : ℝ) (hδ : 0 < δ) (hdense : δ * N ≤ (J.card : ℝ))
    (hrep : ∀ h ∈ J, ∃ x : Fin r → ℤ, (∀ i, |x i| ≤ (R i : ℤ)) ∧ h = h₀ + η x) :
    ∃ b : Basis (Fin r) ℤ (q1 η),
      (∀ i j, |(b i : Fin r → ℝ) j| ≤ q3 r δ * ((R j : ℝ) + 1)) ∧
      (∀ x : Fin r → ℝ, (∀ j, |x j| ≤ (R j : ℝ) + 1) → ∀ i,
        |q5 η b x i| ≤ q2 r δ) ∧
      Set.InjOn (fun x i => q8 η b i x)
        {x | ∀ i, |x i| ≤ (R i : ℤ)} ∧
      ∃ t : Fin r → ℝ, (∀ i, t i ∈ Set.Ico (0 : ℝ) 1) ∧
        (∀ i, ∃ k : ℤ, (N : ℝ) * t i = (k : ℝ)) ∧
        ∀ (h : ZMod N) (x : Fin r → ℤ), h = h₀ + η x → ∀ i,
          ((q5 η b (q4 x) i : ℝ) :
            AddCircle (1 : ℝ)) =
              ((((h.val : ℝ) - h₀.val) * t i : ℝ) : AddCircle (1 : ℝ)) := by
  obtain ⟨b, hb, t, ht, hperiod, hformula⟩ :=
    Erdos142CoordKernel.exists_proper_affine_torus_basis kernel η R hinj h₀ J δ hδ hdense hrep
  refine ⟨b, hb, ?_, cyclicKernelCoordinateCharacters_injOn η b _ hinj,
    t, ht, hperiod, hformula⟩
  intro x hx i
  exact lattice_basis_coordinates_bound (q1 η) b
    (fun j => (R j : ℝ) + 1) (by intro j; positivity)
    (properCyclicKernelBasisBound_nonneg r hδ) hb
    (proper_cyclic_kernel_covolume_lower_bound η R hinj) x hx i

theorem exists_localized_cyclic_torus_chart (kernel : Erdos142Integral.Input)
    {r N : ℕ} [NeZero N] (η : (Fin r → ℤ) →+ ZMod N) (R : Fin r → ℕ)
    (hinj : Set.InjOn η {x | ∀ i, |x i| ≤ (R i : ℤ)})
    (h₀ : ZMod N) (J : Finset (ZMod N)) (hJ : J.Nonempty)
    (δ : ℝ) (hδ : 0 < δ) (hdense : δ * N ≤ (J.card : ℝ))
    (x : ZMod N → Fin r → ℤ)
    (hx : ∀ h ∈ J, ∀ i, |x h i| ≤ (R i : ℤ))
    (hrep : ∀ h ∈ J, h = h₀ + η (x h)) (q : ℕ) (hq : 2 ≤ q) :
    ∃ b : Basis (Fin r) ℤ (q1 η),
      (∀ i j, |(b i : Fin r → ℝ) j| ≤ q3 r δ * ((R j : ℝ) + 1)) ∧
      ∃ t : Fin r → ℝ, (∀ i, t i ∈ Set.Ico (0 : ℝ) 1) ∧
        (∀ i, ∃ k : ℤ, (N : ℝ) * t i = (k : ℝ)) ∧
        ∃ K ⊆ J, K.Nonempty ∧
          J.card ≤ q9 (q2 r δ) q ^ r * K.card ∧
          ∃ c : Fin r → ℝ,
            (∀ i, |c i| ≤ q2 r δ + (1 / 2 : ℝ) / q) ∧
            ∀ h ∈ K,
              q5 η b (q4 (x h)) =
                c + q6 t c h₀ h ∧
              (∀ i, |q6 t c h₀ h i| ≤ (1 / 2 : ℝ) / q) ∧
              q4 (x h) = (q5 η b).symm
                (c + q6 t c h₀ h) := by
  classical
  obtain ⟨b, hb, hcoordinates, _, t, ht, hperiod, hphase⟩ :=
    Erdos142CoordKernel.exists_controlled_cyclic_torus_model kernel η R hinj h₀ J δ hδ hdense
      (fun h hh => ⟨x h, hx h hh, hrep h hh⟩)
  let y (h : ZMod N) := q5 η b (q4 (x h))
  have hy : ∀ h ∈ J, ∀ i, |y h i| ≤ q2 r δ := by
    intro h hh i
    apply hcoordinates _ _ i
    intro j
    have hj : |(x h j : ℝ)| ≤ (R j : ℝ) := by exact_mod_cast hx h hh j
    change |(x h j : ℝ)| ≤ (R j : ℝ) + 1
    linarith
  obtain ⟨K, hKJ, hK, hcard, c, hc, hclose⟩ := exists_dense_real_box_cell J hJ y hy q (by omega)
  have hquarter : (1 / 2 : ℝ) / q ≤ 1 / 4 := by
    have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
    apply (div_le_iff₀ (by linarith : (0 : ℝ) < q)).mpr
    linarith
  refine ⟨b, hb, t, ht, hperiod, K, hKJ, hK, ?_, c, hc, ?_⟩
  · simpa only [Fintype.card_fin] using hcard
  · intro h hh
    have hlocal (i) : q6 t c h₀ h i = y h i - c i := by
      have he : ((y h i - c i : ℝ) : AddCircle (1 : ℝ)) =
          (((((h.val : ℝ) - h₀.val) * t i - c i) : ℝ) : AddCircle (1 : ℝ)) := by
        rw [AddCircle.coe_sub, AddCircle.coe_sub]
        exact congrArg (fun z : AddCircle (1 : ℝ) => z - (c i : AddCircle (1 : ℝ)))
          (hphase h (x h) (hrep h (hKJ hh)) i)
      change centeredCircleLift _ = _
      rw [← he]
      exact centeredCircleLift_coe ((hclose h hh i).trans hquarter)
    have he : y h = c + q6 t c h₀ h := by
      funext i
      rw [Pi.add_apply, hlocal]
      ring
    refine ⟨he, ?_, ?_⟩
    · intro i
      rw [hlocal]
      exact hclose h hh i
    · exact (LinearEquiv.eq_symm_apply (q5 η b)).mpr he

theorem exists_local_affine_scalar_chart (kernel : Erdos142Integral.Input)
    {r N : ℕ} [NeZero N] {p : ℝ} (hp : 0 ≤ p) (hr : (r : ℝ) ≤ p)
    (η : (Fin r → ℤ) →+ ZMod N) (R : Fin r → ℕ)
    (hinj : Set.InjOn η {x | ∀ i, |x i| ≤ (R i : ℤ)})
    (h₀ : ZMod N) (J : Finset (ZMod N)) (hJ : J.Nonempty)
    (hdense : Real.exp (-p) * N ≤ (J.card : ℝ)) (x : ZMod N → Fin r → ℤ)
    (hx : ∀ h ∈ J, ∀ i, |x h i| ≤ (R i : ℤ))
    (hrep : ∀ h ∈ J, h = h₀ + η (x h)) (a : ℝ) (b : Fin r → ℝ) :
    ∃ K ⊆ J, K.Nonempty ∧ Real.exp (-((p + 4) ^ 7)) * N ≤ (K.card : ℝ) ∧
      ∃ (t c : Fin r → ℝ) (a' : ℝ) (b' : Fin r → ℝ),
        (∀ i, t i ∈ Set.Ico (0 : ℝ) 1) ∧
        (∀ i, ∃ k : ℤ, (N : ℝ) * t i = (k : ℝ)) ∧
        (∀ i, |c i| ≤ q2 r (Real.exp (-p)) + 1 / 16) ∧
        ∀ h ∈ K, (∀ i, |q6 t c h₀ h i| ≤ 1 / 16) ∧
          a + ∑ i, (x h i : ℝ) * b i =
            a' + ∑ i, q6 t c h₀ h i * b' i := by
  obtain ⟨basis, _, t, ht, hperiod, K, hKJ, hK, hcard, c, hc, hdata⟩ :=
    Erdos142CoordKernel.exists_localized_cyclic_torus_chart kernel η R hinj h₀ J hJ (Real.exp (-p))
      (Real.exp_pos _) hdense x hx hrep 8 (by norm_num)
  let B := basis.ofZLatticeBasis ℝ (q1 η)
  let a' := affineBasisConstant B (fun _ : Unit => a) (fun i _ => b i) c ()
  let b' (i : Fin r) := q11 B (fun j (_ : Unit) => b j) i ()
  refine ⟨K, hKJ, hK, local_cyclic_torus_density hp hr J K hdense hcard,
    t, c, a', b', ht, hperiod, ?_, ?_⟩
  · simpa only [Nat.cast_ofNat, div_div, show (2 : ℝ) * 8 = 16 by norm_num] using hc
  · intro h hh
    obtain ⟨_, hsmall, hcoord⟩ := hdata h hh
    refine ⟨by norm_num at hsmall ⊢; exact hsmall, ?_⟩
    change a + ∑ i, q4 (x h) i * b i = _
    rw [hcoord]
    exact affine_basis_change B (fun _ : Unit => a) (fun i _ => b i) c
      (q6 t c h₀ h) ()
end Erdos142CoordKernel
end

section
/- OpenAI’s affine frequency coordinates in the local cyclic torus chart. Registry integration by Thomas Fredrickson with Codex. R3 by @mucoucah. -/
namespace Erdos142Coordinates
open OAI OAI.Erdos3 Real Set Module
open scoped BigOperators Classical Finset
theorem nativeChart (basis : Erdos142Integral.Input) (axis : Input) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ gowersNorm 3 f →
      ∃ H : Finset (ZMod N), H.Nonempty ∧
        Real.exp (-((p + C) ^ C)) * N ≤ (H.card : ℝ) ∧
        ∃ (r : ℕ) (t c b : Fin r → ℝ) (a : ℝ) (h₀ : ZMod N),
          (r : ℝ) ≤ (p + C) ^ C ∧
          (∀ i, t i ∈ Set.Ico (0 : ℝ) 1) ∧
          (∀ i, ∃ k : ℤ, (N : ℝ) * t i = (k : ℝ)) ∧
          (∀ i, |c i| ≤ Real.exp ((p + C) ^ C)) ∧
          ∀ h ∈ H, (∀ i, |q6 t c h₀ h i| ≤ 1 / 16) ∧
            Real.exp (-((p + C) ^ C)) ≤
              ‖𝔼 n : ZMod N, q13 f h n *
                star (CircleFourier.character
                  (((n.val : ℝ) * (a + ∑ i, q6 t c h₀ h i * b i) : ℝ) :
                    CircleFourier.Circle))‖ := by
  obtain ⟨A, _, hfrequencies⟩ := point axis
  let X : Polynomial ℕ := Polynomial.X
  let P : Polynomial ℕ := (X + Polynomial.C A) ^ A
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (P + (P + 4) ^ 7 + (P + 4) ^ 5 + 2)
  refine ⟨C, hC, ?_⟩
  intro N _ p hp f hf hG
  classical
  obtain ⟨J, hJ, hdense, r, R, η, ξ, h₀, ξ₀, hrank, hproper, hselected⟩ :=
    hfrequencies hp f hf hG
  let q := (p + A) ^ A
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have htotal : q + (q + 4) ^ 7 + (q + 4) ^ 5 + 2 ≤ (p + C) ^ C := by
    simpa [X, P, q, Polynomial.eval₂_pow] using hbudget p hp
  have hqC : q ≤ (p + C) ^ C := by
    have h₇ : 0 ≤ (q + 4) ^ 7 := by positivity
    have h₅ : 0 ≤ (q + 4) ^ 5 := by positivity
    linarith
  have hchartC : (q + 4) ^ 7 ≤ (p + C) ^ C := by
    have h₅ : 0 ≤ (q + 4) ^ 5 := by positivity
    linarith
  have hcenterC : (q + 4) ^ 5 + 2 ≤ (p + C) ^ C := by
    have h₇ : 0 ≤ (q + 4) ^ 7 := by positivity
    linarith
  choose x hx hrep hlarge using fun h : {h // h ∈ J} => hselected h.val h.property
  let x' (h : ZMod N) : Fin r → ℤ := if hh : h ∈ J then x ⟨h, hh⟩ else 0
  have hx' (h : ZMod N) (hh : h ∈ J) : ∀ i, |x' h i| ≤ (R i : ℤ) := by
    simpa only [x', dif_pos hh] using hx ⟨h, hh⟩
  have hrep' (h : ZMod N) (hh : h ∈ J) : h = h₀ + η (x' h) := by
    simpa only [x', dif_pos hh] using hrep ⟨h, hh⟩
  have hlarge' (h : ZMod N) (hh : h ∈ J) : Real.exp (-q) ≤
      ‖finiteFourierCoeff (q13 f h) (AddChar.zmodAddEquiv (ξ₀ + ξ (x' h)))‖ := by
    simpa only [x', dif_pos hh] using hlarge ⟨h, hh⟩
  have hinj : Set.InjOn η {x | ∀ i, |x i| ≤ (R i : ℤ)} := by
    simpa only [Set.InjOn, Finset.mem_coe, mem_centeredIntegerBox, Set.mem_ofPred_eq] using hproper
  obtain ⟨a, b, hphase⟩ := exists_affine_cyclic_character_phase ξ ξ₀
  obtain ⟨K, hKJ, hK, hKsize, t, c, a', b', ht, hperiod, hc, hlocal⟩ :=
    Erdos142CoordKernel.exists_local_affine_scalar_chart basis hq hrank η R hinj h₀ J hJ hdense x' hx' hrep' a b
  refine ⟨K, hK, ?_, r, t, c, b', a', h₀, hrank.trans hqC, ht, hperiod, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hchartC))
      (Nat.cast_nonneg _)).trans hKsize
  · intro i
    have hcoord := properCyclicCoordinateBound_le_exp hq hrank
    have hE : 1 ≤ Real.exp ((q + 4) ^ 5) := Real.one_le_exp (by positivity)
    calc
      |c i| ≤ q2 r (Real.exp (-q)) + 1 / 16 := hc i
      _ ≤ 2 * Real.exp ((q + 4) ^ 5) := by linarith
      _ ≤ Real.exp 2 * Real.exp ((q + 4) ^ 5) := by
        gcongr
        linarith [Real.add_one_le_exp (2 : ℝ)]
      _ = Real.exp ((q + 4) ^ 5 + 2) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr hcenterC
  · intro h hh
    obtain ⟨hsmall, heq⟩ := hlocal h hh
    refine ⟨hsmall, ?_⟩
    have heval (n : ZMod N) : CircleFourier.character
        (((n.val : ℝ) * (a' + ∑ i, q6 t c h₀ h i * b' i) : ℝ) :
          CircleFourier.Circle) = AddChar.zmodAddEquiv (ξ₀ + ξ (x' h)) n := by
      rw [← heq]
      exact hphase (x' h) n
    simp only [heval]
    exact (Real.exp_le_exp.mpr (neg_le_neg hqC)).trans (hlarge' h (hKJ hh))

theorem remaining : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro kernel coords
  obtain ⟨k,hk,loc⟩ := nativeChart kernel coords
  refine ⟨k,hk,?_⟩
  intro n p hp f hf G m y mass
  have hG : exp (-p) ≤ gowersNorm 3 f := by
    by_contra! low
    have h := pow_lt_pow_left₀ low (gowersNorm_nonneg 2 f) (by decide : (8:ℕ) ≠ 0)
    exact h.not_ge (mass.trans_eq (Erdos142Cube.norm_pow_eq 2 f).symm)
  obtain ⟨H,_,hd,r,t,c,b,a,u,hr,ht,htn,hc,score⟩ := loc hp f hf hG
  exact ⟨H,hd,r,t,c,b,a,u,hr,fun i => ⟨ht i,htn i,hc i⟩,score⟩

end Erdos142Coordinates
end

end CoordGeometryExtraction

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := CoordGeometryExtraction.Erdos142Coordinates.remaining
