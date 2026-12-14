import OMAReductions.R_OpenQuantumProblem35_ame_12_10_open_R1
import Mathlib.Analysis.Fourier.ZMod

/-!
# Weyl moment criterion for a maximally mixed marginal

Credit: @connoranderson. The reduction and its formulation of the criterion are due to @webtrading111.
For each shift, the Weyl moments are precisely the Fourier coefficients of one translated
diagonal of the reduced density matrix. Finite character orthogonality recovers all its entries.
See A. J. Scott, Phys. Rev. A 69, 052330 (2004), https://arxiv.org/abs/quant-ph/0310137.
-/

open scoped BigOperators
open OpenQuantumProblem35

namespace WeylCriterion

private noncomputable def phase {m d : ℕ} [NeZero d] (b u : Fin m → ZMod d) : ℂ :=
  ∏ i, ZMod.stdAddChar (u i * b i)

private lemma phase_add {m d : ℕ} [NeZero d] (b u v : Fin m → ZMod d) :
    phase b (u + v) = phase b u * phase b v := by
  simp [phase, add_mul, AddChar.map_add_eq_mul, Finset.prod_mul_distrib]

private lemma orthogonality {m d : ℕ} [NeZero d] (u : Fin m → ZMod d) :
    ∑ b, phase b u = if u = 0 then (d : ℂ)^m else 0 := by
  classical
  have h (t : ZMod d) : ∑ i, ZMod.stdAddChar (t * i) = if t = 0 then (d : ℂ) else 0 := by
    by_cases ht : t = 0
    · simp [ht, ZMod.card]
    · simpa [ht] using AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar d ht)
  unfold phase
  rw [← Fintype.prod_sum (fun (i : Fin m) (j : ZMod d) => ZMod.stdAddChar (u i * j))]
  simp_rw [h]
  by_cases hu : u = 0
  · simp [hu]
  · obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by simpa [funext_iff] using hu
    simp only [if_neg hu]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

private lemma inversion {m d : ℕ} [NeZero d] (f : (Fin m → ZMod d) → ℂ) (v : Fin m → ZMod d) :
    ∑ b, phase b (-v) * (∑ u, phase b u * f u) = (d : ℂ)^m * f v := by
  classical
  simp_rw [Finset.mul_sum, ← mul_assoc, ← phase_add]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, orthogonality]
  have he (u : Fin m → ZMod d) : -v + u = 0 ↔ u = v := by
    rw [add_comm, ← sub_eq_add_neg, sub_eq_zero]
  simp_rw [he]
  simp

private def configEquiv {m n d : ℕ} (hm : m ≤ n) :
    Config m d × Config (n-m) d ≃ Config n d where
  toFun u := combineFirst m hm u.1 u.2
  invFun x := (fun i => x (leftIndex hm i), fun j => x (rightIndex hm j))
  left_inv u := by ext <;> simp
  right_inv x := by
    funext j
    by_cases hj : j.val < m
    · simp [combineFirst, hj, leftIndex]
    · simp only [combineFirst, dif_neg hj]
      congr 1
      apply Fin.ext
      simp [rightIndex]
      omega

private lemma sum_split {m n d : ℕ} (hm : m ≤ n) (f : Config n d → ℂ) :
    ∑ x, f x = ∑ u : Config m d, ∑ z : Config (n-m) d, f (combineFirst m hm u z) := by
  rw [← Fintype.sum_prod_type (fun p : Config m d × Config (n-m) d => f (combineFirst m hm p.1 p.2))]
  exact ((configEquiv hm).sum_comp f).symm

private lemma coord_phase {q : ℕ} (b x : Fin (q+1)) :
    Complex.exp (2 * Real.pi * Complex.I * (((b.val * x.val : ℕ) : ℂ)) / ((q+1 : ℕ) : ℂ))
       = ZMod.stdAddChar (N := q+1) (x * b) := by
  have e := ZMod.stdAddChar_coe (N := q+1) (b.val * x.val : ℕ)
  push_cast at e
  have hb : (b.val : ZMod (q+1)) = b := ZMod.natCast_zmod_val (n := q+1) b
  have hx : (x.val : ZMod (q+1)) = x := ZMod.natCast_zmod_val (n := q+1) x
  rw [hb, hx] at e
  push_cast
  exact e.symm.trans (congrArg (ZMod.stdAddChar (N := q+1)) (mul_comm (b : ZMod (q+1)) x))

private def shift {q m n : ℕ} (_hm : m ≤ n) (a : Config m (q+1)) (x : Config n (q+1)) :
    Config n (q+1) := fun j => if h : j.val < m then x j + a ⟨j.val, h⟩ else x j

private lemma shift_combine {q m n : ℕ} (hm : m ≤ n) (a u : Config m (q+1))
    (z : Config (n-m) (q+1)) :
    shift hm a (combineFirst m hm u z) = combineFirst m hm (u + a) z := by
  funext j
  by_cases hj : j.val < m <;> simp [shift, combineFirst, hj]

private noncomputable def moment {q m n : ℕ} (hm : m ≤ n) (ψ : StateVector n (q+1))
    (a b : Config m (q+1)) : ℂ :=
  ∑ x, star (ψ x) * phase (d := q+1) b (fun i => x (leftIndex hm i)) * ψ (shift hm a x)

private lemma moment_fourier {q m n : ℕ} (hm : m ≤ n) (ψ : StateVector n (q+1))
    (a b : Config m (q+1)) :
    moment hm ψ a b = ∑ u : Config m (q+1), phase (d := q+1) b u * reducedDensityFirst m hm ψ (u+a) u := by
  unfold moment
  rw [sum_split hm]
  apply Finset.sum_congr rfl
  intro u _
  simp only [combineFirst_leftIndex, shift_combine, reducedDensityFirst, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  ring

private lemma normalized_moment {q m n : ℕ} (hm : m ≤ n) (ψ : StateVector n (q+1))
    (hψ : IsNormalized ψ) : moment hm ψ 0 0 = 1 := by
  have hn := (isNormalized_iff_norm_sq_eq_one ψ).mp hψ
  rw [EuclideanSpace.norm_sq_eq] at hn
  have h : ∀ x : Config n (q+1), shift hm 0 x = x := by
    intro x
    funext j
    by_cases hj : j.val < m <;> simp [shift, hj]
  have hphase (u : Fin m → ZMod (q+1)) :
      phase (d := q+1) (0 : Config m (q+1)) u = 1 := by
    change (∏ i, ZMod.stdAddChar (N := q+1) (u i * 0)) = 1
    simp [AddChar.map_zero_eq_one]
  have hc := congrArg Complex.ofReal hn
  push_cast at hc
  calc moment hm ψ 0 0 = ∑ x, star (ψ x) * ψ x := by
        unfold moment
        apply Finset.sum_congr rfl
        intro x _
        rw [h x, hphase (fun i => x (leftIndex hm i)), mul_one]
       _ = 1 := by simpa [← Complex.conj_mul'] using hc

private lemma mask {d m : ℕ} [NeZero d] (u : Fin m → ZMod d) (p : Prop) [Decidable p] :
    (∑ b, phase b u * (if p ∧ b = 0 then 1 else 0)) = if p then 1 else 0 := by
  classical
  by_cases hp : p <;> simp [hp, mul_ite, phase, AddChar.map_zero_eq_one]

private lemma recovery {q m n : ℕ} (hm : m ≤ n) (ψ : StateVector n (q+1))
    (hc : ∀ a b : Config m (q+1), moment hm ψ a b = if a = 0 ∧ b = 0 then 1 else 0) :
    HasMaximallyMixedFirstReduction m hm ψ := by
  classical
  ext v u
  rw [maximallyMixed_apply, card_config]
  let a : Config m (q+1) := v - u
  have hrec (b : Fin m → ZMod (q+1)) :
      ∑ k : Config m (q+1), phase (d := q+1) b k * reducedDensityFirst m hm ψ (k+a) k =
        if a = 0 ∧ b = 0 then 1 else 0 := (moment_fourier hm ψ a b).symm.trans (hc a b)
  have he : (∑ b : Fin m → ZMod (q+1), phase b (-u) *
        (if a = 0 ∧ b = 0 then 1 else 0)) =
      ((q+1 : ℕ) : ℂ)^m * reducedDensityFirst m hm ψ (u+a) u := by
    calc _ = ∑ b : Fin m → ZMod (q+1), phase b (-u) *
           (∑ k : Config m (q+1), phase (d := q+1) b k * reducedDensityFirst m hm ψ (k+a) k) := by
            apply Finset.sum_congr rfl
            intro b _
            rw [hrec]
         _ = _ := inversion (d := q+1) (m := m)
           (fun k : Config m (q+1) => reducedDensityFirst m hm ψ (k+a) k) u
  have hua : u+a = v := by dsimp [a]; abel
  rw [hua] at he
  have hval := (mask (d := q+1) (-u) (a = 0)).symm.trans he
  have hd : ((q+1 : ℕ) : ℂ)^m ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero q))
  by_cases hv : v = u
  · have ha : a = 0 := sub_eq_zero.mpr hv
    rw [if_pos ha] at hval
    rw [if_pos hv, Nat.cast_pow]
    first | exact eq_inv_of_mul_eq_one_left hval.symm | exact eq_inv_of_mul_eq_one_right hval.symm
  · have ha : a ≠ 0 := sub_ne_zero.mpr hv
    rw [if_neg ha] at hval
    rw [if_neg hv]
    exact (mul_eq_zero.mp hval.symm).resolve_left hd

end WeylCriterion

open WeylCriterion in
theorem OMA.solution : OMA.R_OpenQuantumProblem35_ame_12_10_open_R1.H2 := by
  classical
  intro n d m hd hm ψ hψ h
  cases d with
  | zero => omega
  | succ q =>
    apply recovery hm ψ
    intro a b
    by_cases hab : a = 0 ∧ b = 0
    · rw [if_pos hab, hab.1, hab.2]
      exact normalized_moment hm ψ hψ
    · rw [if_neg hab]
      have hne : ∃ i : Fin m, (a i).val ≠ 0 ∨ (b i).val ≠ 0 := by
        by_contra! he
        apply hab
        exact ⟨funext (fun i => Fin.ext (he i).1), funext (fun i => Fin.ext (he i).2)⟩
      have hz := h a b hne
      simp only [coord_phase] at hz
      exact hz
