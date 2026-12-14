import OMAStatements.S_mo_418405
import Mathlib

namespace OMA.S_mo_418405
open Finset Matrix
variable {K : Type*} [Field K] [CharZero K]
private def mon {n : ℕ} (x : Fin n → K) (e : Fin n → ℕ) := ∏ i, x i ^ e i

private lemma cell_exp (x y w : K) (r : ℕ) : PowerSeries.coeff r (cell w x y) = ∑ h : Fin (r+1), cellWeight w r h * x^h.val * y^(r-h.val) := by
  classical
  rw [cell, PowerSeries.coeff_rescale, show -(x+y) = (-1)*(x+y) by ring, mul_pow, add_pow, Fin.sum_univ_eq_sum_range (fun h : ℕ => cellWeight w r h * x^h * y^(r-h)) (r+1)]
  simp only [mul_sum, sum_mul, cellWeight]
  apply sum_congr rfl
  intro h hh
  simp
  ring

private lemma grid_mon {m n d : ℕ} (a : Atom m n d) (x : Fin m → K) (y : Fin n → K) :
    (∏ i : Grid m n, x i.1 ^ (a.2 i).val) = mon x (rowDegree a) ∧
    (∏ i : Grid m n, y i.2 ^ (a.1.val i - (a.2 i).val)) = mon y (colDegree a) := by
  constructor
  · simp [mon, rowDegree, Finset.prod_pow_eq_pow_sum, Fintype.prod_prod_type]
  · rw [Fintype.prod_prod_type, Finset.prod_comm]
    simp [mon, colDegree, Finset.prod_pow_eq_pow_sum]

private lemma prod_exp {m n d : ℕ} (w : K) (x : Fin m → K) (y : Fin n → K) : productCoeff d w x y = ∑ a : Atom m n d, weight w a * mon x (rowDegree a) * mon y (colDegree a) := by
  classical
  rw [productCoeff, PowerSeries.coeff_prod, Fintype.sum_sigma]
  change (∑ k ∈ degreeGrids m n d, _) = _
  rw [← sum_attach]
  apply sum_congr rfl
  intro k hk
  simp only [cell_exp, Fintype.prod_sum]
  apply sum_congr rfl
  intro h hh
  let a : Atom m n d := ⟨k,h⟩
  simp only [prod_mul_distrib]
  rw [← (grid_mon a x y).1, ← (grid_mon a x y).2]
  rfl

private lemma prod_perm {m n d : ℕ} (w : K) (x : Fin m → K) (y : Fin n → K) (s : Equiv.Perm (Fin m)) (t : Equiv.Perm (Fin n)) : productCoeff d w (x ∘ s) (y ∘ t) = productCoeff d w x y := by
  unfold productCoeff
  congr 1
  exact (s.prodCongr t).prod_comp (fun i => cell w (x i.1) (y i.2))

private lemma alt_exp {n : ℕ} (x : Fin n → K) (e : Fin n → ℕ) : alternant x e = ∑ s : Equiv.Perm (Fin n), sgn s * mon (x ∘ s) e := by
  classical
  simp [alternant, Matrix.det_apply, sgn, mon, Units.smul_def, zsmul_eq_mul]

private lemma mon_shift {n : ℕ} (x : Fin n → K) (e : Fin n → ℕ) : mon x (shifted e) = mon x stair * mon x e := by
  simp [mon, shifted, stair, pow_add, Finset.prod_mul_distrib]

private lemma commute3 {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] (f : A → B → C → K) : (∑ a, ∑ b, ∑ c, f a b c) = ∑ c, ∑ a, ∑ b, f a b c := by
  simp_rw [show ∀ a, (∑ b, ∑ c, f a b c) = ∑ c, ∑ b, f a b c from fun a => sum_comm]
  exact sum_comm

private lemma numerator {m n d : ℕ} (w : K) (x : Fin m → K) (y : Fin n → K) :
    productCoeff d w x y * alternant x stair * alternant y stair = ∑ a : Atom m n d, weight w a * alternant x (shifted (rowDegree a)) * alternant y (shifted (colDegree a)) := by
  classical
  simp only [alt_exp, mul_sum, sum_mul]
  conv_rhs => rw [← commute3]
  apply sum_congr rfl
  intro t ht
  apply sum_congr rfl
  intro s hs
  rw [← prod_perm w x y s t, prod_exp]
  simp only [sum_mul, mon_shift]
  apply sum_congr rfl
  intros
  ring

private lemma vanish {n : ℕ} (x : Fin n → K) (e : Fin n → ℕ) (h : ¬ Function.Injective e) : alternant x e = 0 := by
  classical
  obtain ⟨i,j,he,hne⟩ := Function.not_injective_iff.mp h
  apply det_zero_of_column_eq hne
  intro k
  simp [he]

private lemma sort_alt {n : ℕ} (x : Fin n → K) (e : Fin n → ℕ) : alternant x e = sortSign e * alternant x (sorted e) := by
  classical
  let M := of fun i j => x i ^ sorted e j
  have h : (of fun i j => x i ^ e j) = M.submatrix id (Tuple.sort e).symm := by
    ext i j
    simp [M, sorted]
  rw [alternant, h, det_permute']
  rfl

private lemma map_signed {m n d : ℕ} (f : ℂ →+* K) (w : ℂ) (a : Atom m n d) : f (signedWeight w a) = signedWeight (f w) a := by
  simp [signedWeight, weight, cellWeight, sortSign, sgn, Ring.map_choose]

private lemma group_terms {m n d : ℕ} (f : Atom m n d → K) :
    (∑ l ∈ labels m n d, ∑ a ∈ (terms m n d).filter (fun a => label a = l), f a) = ∑ a ∈ terms m n d, f a := by
  classical
  apply sum_fiberwise_of_maps_to
  exact fun a ha => mem_image_of_mem _ ha

private lemma grouped {m n d : ℕ} (f : ℂ →+* K) (w : ℂ) (x : Fin m → K) (y : Fin n → K) :
    (∑ l ∈ labels m n d, f (schurCoeff d w l) * schur x l.1 * schur y l.2) =
    ∑ a ∈ terms m n d, signedWeight (f w) a * schur x (label a).1 * schur y (label a).2 := by
  classical
  rw [← group_terms]
  apply sum_congr rfl
  intro l hl
  simp only [schurCoeff, map_sum, sum_mul, map_signed]
  apply sum_congr rfl
  intro a ha
  rw [(mem_filter.mp ha).2]

private lemma reduce_terms {m n d : ℕ} (w : K) (x : Fin m → K) (y : Fin n → K) :
    productCoeff d w x y * alternant x stair * alternant y stair =
      ∑ a ∈ terms m n d, weight w a * alternant x (shifted (rowDegree a)) * alternant y (shifted (colDegree a)) := by
  classical
  rw [numerator]
  symm
  apply sum_subset (subset_univ _)
  intro a ha hnot
  by_cases hr : Function.Injective (shifted (rowDegree a))
  · have hc : ¬ Function.Injective (shifted (colDegree a)) := fun hc => hnot (mem_filter.mpr ⟨mem_univ _,hr,hc⟩)
    simp [vanish y _ hc]
  · simp [vanish x _ hr]

private lemma var_inj {m n : ℕ} : Function.Injective (@variableAt m n) := (IsFractionRing.injective (CoordinateRing m n) (CoordinateField m n)).comp MvPolynomial.X_injective

end OMA.S_mo_418405

open OMA.S_mo_418405

theorem OMA.solution : type_of% @OMA.S_mo_418405.main := by
  classical
  intro m n d w
  refine ⟨?_, ?_⟩
  · intro l hl
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hl
    have h := (Finset.mem_filter.mp ha).2
    exact ⟨(Tuple.monotone_sort _).strictMono_of_injective (h.1.comp (Tuple.sort _).injective), (Tuple.monotone_sort _).strictMono_of_injective (h.2.comp (Tuple.sort _).injective)⟩
  · have hx : alternant (xvar m n) stair ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr (var_inj.comp Sum.inl_injective)
    have hy : alternant (yvar m n) stair ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr (var_inj.comp Sum.inr_injective)
    rw [grouped]
    apply (mul_right_cancel₀ (mul_ne_zero hx hy))
    rw [← mul_assoc, reduce_terms, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a ha
    rw [sort_alt (xvar m n), sort_alt (yvar m n)]
    simp only [label, signedWeight, schur]
    field_simp
