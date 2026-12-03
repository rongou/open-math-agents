import FormalConjectures.GreensOpenProblems.«5»
import Mathlib

/-!
# Proof of Gowers's bound on product-free subsets of `SL₂(𝔽_p)`

This file proves `Green5.green_5.variants.gowers_sl_two` (Ben Green's Open Problem 5,
Gowers 2008 *Quasirandom groups*): there exists an absolute constant `C > 0` such that
every product-free subset `S` of `SL(2, ZMod p)` satisfies
`|S| ≤ C * |SL(2, ZMod p)|^(8/9)`.

The proof is completely self-contained in two parts:
1. **Frobenius (1901) representation lower bound**: every nontrivial finite-dimensional
   complex representation of `SL(2, ZMod p)` has dimension at least `(p - 1) / 2`.
2. **Gowers (2008) spectral mixing bound**: for any finite group `G` whose nontrivial
   complex representations all have dimension at least `d`, every nonempty product-free
   subset `S ⊆ G` satisfies `d * |S|^3 ≤ |G|^3`. Combining this with `|SL(2, ZMod p)| ≤ p^3`
   yields `|S| ≤ 3 * |SL(2, ZMod p)|^(8/9)`.
-/

open scoped MatrixGroups Matrix InnerProductSpace Pointwise
open Matrix Finset

namespace Green5GowersSL2

/- ### Part 1: Elementary matrices and Frobenius lower bound for `SL(2, ZMod p)` -/

section SL2Generation

variable {p : ℕ} [Fact p.Prime]

/-- Upper unipotent elementary matrix `[[1, b], [0, 1]]` in `SL(2, ZMod p)`. -/
private def q0 (b : ZMod p) : SL(2, ZMod p) :=
  ⟨!![1, b; 0, 1], by simp [det_fin_two]⟩

/-- Lower unipotent elementary matrix `[[1, 0], [c, 1]]` in `SL(2, ZMod p)`. -/
private def q1 (c : ZMod p) : SL(2, ZMod p) :=
  ⟨!![1, 0; c, 1], by simp [det_fin_two]⟩

/-- Weyl element `[[0, -1], [1, 0]]` in `SL(2, ZMod p)`. -/
private def q2 : SL(2, ZMod p) :=
  ⟨!![0, -1; 1, 0], by simp [det_fin_two]⟩

/-- Diagonal torus element `[[a, 0], [0, a⁻¹]]` in `SL(2, ZMod p)`. -/
private def q3 (a : (ZMod p)ˣ) : SL(2, ZMod p) :=
  ⟨!![(a : ZMod p), 0; 0, ((a⁻¹ : (ZMod p)ˣ) : ZMod p)], by
    simp [-ZMod.inv_coe_unit, det_fin_two]⟩

private lemma q4 : q0 (0 : ZMod p) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [q0]

private lemma q5 (b₁ b₂ : ZMod p) : q0 (b₁ + b₂) = q0 b₁ * q0 b₂ := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;> simp [q0, mul_apply, Fin.sum_univ_two]
  ring

private lemma q6 (n : ℕ) : (q0 (1 : ZMod p)) ^ n = q0 (n : ZMod p) := by
  induction n with
  | zero => simp [q4]
  | succ k ih =>
    rw [pow_succ, ih, ← q5, Nat.cast_succ]

private lemma q7 (b : ZMod p) : q0 b = (q0 (1 : ZMod p)) ^ b.val := by
  rw [q6, ZMod.natCast_zmod_val]

private lemma q8 : (q0 (1 : ZMod p)) ^ p = 1 := by
  rw [q6, ZMod.natCast_self, q4]

private lemma q9 (c₁ c₂ : ZMod p) : q1 (c₁ + c₂) = q1 c₁ * q1 c₂ := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;> simp [q1, mul_apply, Fin.sum_univ_two]

private lemma q10 : q1 (0 : ZMod p) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [q1]

private lemma q11 (c : ZMod p) :
    q1 c = (q2 (p := p)) * q0 (-c) * (q2 (p := p))⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq]
  ext i j
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;>
    simp [q1, q2, q0, mul_apply, Fin.sum_univ_two]

private lemma q12 (a : (ZMod p)ˣ) :
    q0 (1 : ZMod p) * (q3 a)⁻¹ = (q3 a)⁻¹ * q0 ((a : ZMod p) ^ 2) := by
  have h : q3 a * q0 (1 : ZMod p) = q0 ((a : ZMod p) ^ 2) * q3 a := by
    ext i j
    simp only [Matrix.SpecialLinearGroup.coe_mul]
    fin_cases i <;> fin_cases j <;>
      simp [-ZMod.inv_coe_unit, q3, q0, mul_apply, Fin.sum_univ_two, sq]
  calc
    q0 (1 : ZMod p) * (q3 a)⁻¹
        = (q3 a)⁻¹ * (q3 a * q0 (1 : ZMod p)) * (q3 a)⁻¹ := by group
    _ = (q3 a)⁻¹ * (q0 ((a : ZMod p) ^ 2) * q3 a) * (q3 a)⁻¹ := by rw [h]
    _ = (q3 a)⁻¹ * q0 ((a : ZMod p) ^ 2) := by group

private lemma q13 (M : SL(2, ZMod p)) (hc : M.1 1 0 ≠ 0) :
    M = q0 ((M.1 0 0 - 1) / M.1 1 0) * q1 (M.1 1 0) * q0 ((M.1 1 1 - 1) / M.1 1 0) := by
  have hdet : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by
    rw [← det_fin_two]
    exact Matrix.SpecialLinearGroup.det_coe M
  ext i j
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;>
    simp [q0, q1, mul_apply, Fin.sum_univ_two]
  · field_simp [hc]
    ring
  · field_simp [hc]
    linear_combination -hdet
  · field_simp [hc]
    ring

private lemma q14 {H : Type*} [Monoid H]
    (ρ : SL(2, ZMod p) →* H) (hU : ρ (q0 (1 : ZMod p)) = 1) (M : SL(2, ZMod p)) :
    ρ M = 1 := by
  have hUall : ∀ b : ZMod p, ρ (q0 b) = 1 := fun b => by
    rw [q7, map_pow, hU, one_pow]
  have hLall : ∀ c : ZMod p, ρ (q1 c) = 1 := fun c => by
    rw [q11, map_mul, map_mul, hUall (-c), mul_one, ← map_mul, mul_inv_cancel, map_one]
  have hne : ∀ N : SL(2, ZMod p), N.1 1 0 ≠ 0 → ρ N = 1 := fun N hN => by
    rw [q13 N hN, map_mul, map_mul, hUall, hLall, hUall, one_mul, one_mul]
  by_cases hc : M.1 1 0 = 0
  · have ha : M.1 0 0 ≠ 0 := by
      intro h0
      have hdet : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by
        rw [← det_fin_two]
        exact Matrix.SpecialLinearGroup.det_coe M
      rw [h0, hc] at hdet
      simp at hdet
    let N : SL(2, ZMod p) := q1 (-1) * M
    have hNc : N.1 1 0 ≠ 0 := by
      have hval : N.1 1 0 = -M.1 0 0 := by
        simp only [N, Matrix.SpecialLinearGroup.coe_mul]
        simp [q1, mul_apply, Fin.sum_univ_two, hc]
      rw [hval]
      exact neg_ne_zero.mpr ha
    have hM : M = q1 (1 : ZMod p) * N := by
      simp only [N, ← mul_assoc, ← q9, add_neg_cancel, q10, one_mul]
    rw [hM, map_mul, hLall 1, hne N hNc, one_mul]
  · exact hne M hc

end SL2Generation

section FrobeniusLowerBound

variable {p : ℕ} [Fact p.Prime]

/-- The additive character `k ↦ exp(2πi k / p)` on `ZMod p`. -/
private noncomputable def q15 (k : ZMod p) : ℂ :=
  (Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))) ^ k.val

private lemma q16 :
    (Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))) ^ p = 1 := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [← Complex.exp_nat_mul]
  have harg : (p : ℂ) * (2 * Real.pi * Complex.I / (p : ℂ)) = 2 * Real.pi * Complex.I := by
    field_simp [hp]
  rw [harg, Complex.exp_two_pi_mul_I]

private lemma q17 (n : ℕ) :
    (Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))) ^ (n % p) =
      (Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))) ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n p]
  rw [pow_add, pow_mul, q16, one_pow, one_mul]

private lemma q18 (n : ℕ) :
    q15 (p := p) (n : ZMod p) = (Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))) ^ n := by
  simp only [q15, ZMod.val_natCast, q17]

private lemma q19 : q15 (p := p) 0 = 1 := by
  simp [q15]

private lemma q20 (a b : ZMod p) :
    q15 (a + b) = q15 a * q15 b := by
  simp only [q15, ZMod.val_add, q17, pow_add]

private lemma q21 (a b : ZMod p) :
    (q15 a) ^ b.val = q15 (a * b) := by
  calc
    (q15 a) ^ b.val
        = (Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))) ^ (a.val * b.val) := by
          simp only [q15, ← pow_mul]
    _ = q15 ((a.val * b.val : ℕ) : ZMod p) := (q18 _).symm
    _ = q15 (a * b) := by simp

private lemma q22 : Function.Injective (q15 (p := p)) := by
  intro a b hab
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
  have hdiff : q15 (a - b) = 1 := by
    have hmul : q15 (a - b) * q15 b = q15 b := by
      rw [← q20, sub_add_cancel, hab]
    have hne : q15 b ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
    exact mul_right_cancel₀ hne (by simpa using hmul)
  simp only [q15, ← Complex.exp_nat_mul] at hdiff
  rw [Complex.exp_eq_one_iff] at hdiff
  rcases hdiff with ⟨n, hn⟩
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
    exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hratio : ((a - b).val : ℂ) / (p : ℂ) = (n : ℂ) := by
    apply mul_right_cancel₀ h2piI
    calc
      ((a - b).val : ℂ) / (p : ℂ) * (2 * Real.pi * Complex.I)
          = ((a - b).val : ℂ) * (2 * Real.pi * Complex.I / (p : ℂ)) := by ring
      _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
  have hEqC : ((a - b).val : ℂ) = (n : ℂ) * (p : ℂ) := (div_eq_iff hpC).mp hratio
  have hEqR : ((a - b).val : ℝ) = (n : ℝ) * (p : ℝ) := by
    exact_mod_cast hEqC
  have hlt : ((a - b).val : ℝ) < (p : ℝ) := by exact_mod_cast (a - b).val_lt
  have hge : (0 : ℝ) ≤ ((a - b).val : ℝ) := Nat.cast_nonneg _
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
  have hn0 : n = 0 := by
    have h1 : (0 : ℝ) ≤ (n : ℝ) := by nlinarith
    have h2 : (n : ℝ) < 1 := by nlinarith
    have h1z : (0 : ℤ) ≤ n := by exact_mod_cast h1
    have h2z : n < 1 := by exact_mod_cast h2
    omega
  have hval0 : (a - b).val = 0 := by
    rw [hn0, Int.cast_zero, zero_mul] at hEqR
    exact_mod_cast hEqR
  have hsub0 : a - b = 0 := by
    rw [← ZMod.natCast_zmod_val (a - b), hval0, Nat.cast_zero]
  exact sub_eq_zero.mp hsub0

private lemma q23 (m : ZMod p) :
    ∑ j : ZMod p, q15 (j * m) = if m = 0 then (p : ℂ) else 0 := by
  split_ifs with hm
  · subst hm
    simp [q19]
  · have hne : q15 m ≠ 1 := by
      intro h
      exact hm (q22 (h.trans q19.symm))
    have hshift : q15 m * ∑ j : ZMod p, q15 (j * m) = ∑ j : ZMod p, q15 (j * m) := by
      rw [mul_sum]
      calc
        ∑ j : ZMod p, q15 m * q15 (j * m)
            = ∑ j : ZMod p, q15 ((j + 1) * m) := by
              refine sum_congr rfl fun j _ => ?_
              rw [← q20]
              congr 1; ring
        _ = ∑ j : ZMod p, q15 (j * m) :=
              Fintype.sum_equiv (Equiv.addRight (1 : ZMod p)) _ _ fun _ => rfl
    have hmul0 : (q15 m - 1) * ∑ j : ZMod p, q15 (j * m) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hne)

/-- Frobenius (1901) lower bound: every nontrivial finite-dimensional complex representation
of `SL(2, ZMod p)` has dimension at least `(p - 1) / 2`. -/
private theorem frobenius_sl2_dim_lower_bound
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : SL(2, ZMod p) →* Module.End ℂ V) (hnt : ∃ g, ρ g ≠ 1) :
    (p - 1) / 2 ≤ Module.finrank ℂ V := by
  set A : Module.End ℂ V := ρ (q0 (1 : ZMod p))
  have hA_ne : A ≠ 1 := by
    intro h1
    rcases hnt with ⟨g, hg⟩
    exact hg (q14 ρ h1 g)
  have hAp : A ^ p = 1 := by
    rw [← map_pow, q8, map_one]
  have hApow_mod : ∀ n : ℕ, A ^ (n % p) = A ^ n := fun n => by
    conv_rhs => rw [← Nat.div_add_mod n p]
    rw [pow_add, pow_mul, hAp, one_pow, one_mul]
  -- Define Fourier projectors `P k` onto the `q15 k`-eigenspace of `A`.
  let P : ZMod p → Module.End ℂ V := fun k =>
    ((p : ℂ)⁻¹) • ∑ j : ZMod p, q15 (-j * k) • A ^ j.val
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hsumP : ∑ k : ZMod p, P k = 1 := by
    simp only [P, ← smul_sum]
    rw [sum_comm]
    have hinner : ∀ j : ZMod p,
        ∑ k : ZMod p, q15 (-j * k) • A ^ j.val =
          (if j = 0 then (p : ℂ) else 0) • A ^ j.val := fun j => by
      rw [← sum_smul]
      have hsumj : ∑ k : ZMod p, q15 (-j * k) = if j = 0 then (p : ℂ) else 0 := by
        have hrew : ∑ k : ZMod p, q15 (-j * k) = ∑ k : ZMod p, q15 (k * (-j)) := by
          refine sum_congr rfl fun k _ => ?_
          congr 1; ring
        rw [hrew, q23]
        simp
      rw [hsumj]
    simp_rw [hinner]
    simp [hpC]
  have hAP : ∀ k : ZMod p, A * P k = q15 k • P k := fun k => by
    dsimp only [P]
    rw [mul_smul_comm, smul_comm (q15 k) (p : ℂ)⁻¹]
    congr 1
    rw [mul_sum, smul_sum]
    have hstep : ∀ j : ZMod p,
        A * (q15 (-j * k) • A ^ j.val) = q15 (-j * k) • A ^ (j + 1).val := fun j => by
      rw [mul_smul_comm, ← pow_succ']
      have hv : (j + 1).val = (j.val + 1) % p := by
        have hcast : j + 1 = ((j.val + 1 : ℕ) : ZMod p) := by simp
        rw [hcast, ZMod.val_natCast]
      rw [hv, hApow_mod]
    simp_rw [hstep]
    refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod p)) _ _ fun j => ?_
    change q15 (-j * k) • A ^ (j + 1).val =
      q15 k • (q15 (-(j + 1) * k) • A ^ (j + 1).val)
    rw [smul_smul, ← q20]
    congr 2
    ring
  -- Find a nontrivial eigenvalue `q15 k₀` (`k₀ ≠ 0`) with eigenvector `v₀ ≠ 0`.
  have hex_k : ∃ k₀ : ZMod p, k₀ ≠ 0 ∧ P k₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hP0 : P 0 = 1 := by
      rw [← hsumP, sum_eq_single (0 : ZMod p)]
      · intro k _ hk; exact hall k hk
      · intro h0; exact absurd (mem_univ _) h0
    have hA1 : A = 1 := by
      calc
        A = A * 1 := (mul_one A).symm
        _ = A * P 0 := by rw [hP0]
        _ = q15 0 • P 0 := hAP 0
        _ = 1 := by rw [q19, one_smul, hP0]
    exact hA_ne hA1
  rcases hex_k with ⟨k₀, hk₀, hPk₀⟩
  have hex_w : ∃ w : V, P k₀ w ≠ 0 := by
    by_contra h
    push Not at h
    exact hPk₀ (LinearMap.ext h)
  rcases hex_w with ⟨w, hw⟩
  set v₀ : V := P k₀ w
  have hv₀_ne : v₀ ≠ 0 := hw
  have hv₀_eig : A v₀ = q15 k₀ • v₀ := by
    change (A * P k₀) w = q15 k₀ • (P k₀ w)
    rw [hAP k₀, LinearMap.smul_apply]
  have hv₀_pow : ∀ n : ℕ, (A ^ n) v₀ = (q15 k₀) ^ n • v₀ := fun n => by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, hv₀_eig, smul_smul, pow_succ]
  -- Conjugate `v₀` by `q3 a` to obtain eigenvectors for all `k₀ * a^2`.
  let vec : (ZMod p)ˣ → V := fun a => ρ (q3 a)⁻¹ v₀
  have hvec_ne : ∀ a : (ZMod p)ˣ, vec a ≠ 0 := fun a h => by
    have hback : ρ (q3 a) (vec a) = v₀ := by
      change (ρ (q3 a) * ρ (q3 a)⁻¹) v₀ = v₀
      rw [← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    rw [h, map_zero] at hback
    exact hv₀_ne hback.symm
  have hvec_eig : ∀ a : (ZMod p)ˣ,
      A.HasEigenvector (q15 (k₀ * (a : ZMod p) ^ 2)) (vec a) := fun a => by
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
    refine ⟨?_, hvec_ne a⟩
    calc
      A (vec a) = (ρ (q0 (1 : ZMod p)) * ρ (q3 a)⁻¹) v₀ := rfl
      _ = ρ (q0 (1 : ZMod p) * (q3 a)⁻¹) v₀ := by rw [← map_mul]
      _ = ρ ((q3 a)⁻¹ * q0 ((a : ZMod p) ^ 2)) v₀ := by rw [q12]
      _ = ρ (q3 a)⁻¹ (ρ (q0 ((a : ZMod p) ^ 2)) v₀) := by rw [map_mul, Module.End.mul_apply]
      _ = ρ (q3 a)⁻¹ ((A ^ ((a : ZMod p) ^ 2).val) v₀) := by
            rw [q7 ((a : ZMod p) ^ 2), map_pow]
      _ = ρ (q3 a)⁻¹ (((q15 k₀) ^ ((a : ZMod p) ^ 2).val) • v₀) := by rw [hv₀_pow]
      _ = q15 (k₀ * (a : ZMod p) ^ 2) • vec a := by
            rw [map_smul, q21]
  -- Count the distinct eigenvalues `{q15 (k₀ * a^2) | a ∈ (ZMod p)ˣ}`.
  let f : (ZMod p)ˣ → ZMod p := fun a => k₀ * (a : ZMod p) ^ 2
  let S_sq : Finset (ZMod p) := univ.image f
  have hcard_sq : (p - 1) / 2 ≤ S_sq.card := by
    have hfiber : ∀ y ∈ S_sq, (univ.filter (fun a : (ZMod p)ˣ => f a = y)).card ≤ 2 := by
      intro y hy
      rcases mem_image.mp hy with ⟨a₀, _, rfl⟩
      have hsub : univ.filter (fun a : (ZMod p)ˣ => f a = f a₀) ⊆ ({a₀, -a₀} : Finset _) := by
        intro a ha
        simp only [mem_filter, mem_univ, true_and, f] at ha
        have hsq : (a : ZMod p) ^ 2 = (a₀ : ZMod p) ^ 2 := mul_left_cancel₀ hk₀ ha
        have hmul0 : ((a : ZMod p) - (a₀ : ZMod p)) * ((a : ZMod p) + (a₀ : ZMod p)) = 0 := by
          linear_combination hsq
        rcases mul_eq_zero.mp hmul0 with hsub0 | hadd0
        · have : a = a₀ := Units.ext (sub_eq_zero.mp hsub0)
          simp [this]
        · have : a = -a₀ := Units.ext (eq_neg_of_add_eq_zero_left hadd0)
          simp [this]
      exact (card_le_card hsub).trans card_le_two
    have hsum_fibers :
        Fintype.card (ZMod p)ˣ = ∑ y ∈ S_sq, (univ.filter (fun a : (ZMod p)ˣ => f a = y)).card := by
      simpa [card_univ] using
        (card_eq_sum_card_fiberwise (s := (univ : Finset (ZMod p)ˣ)) (t := S_sq)
          (f := f) (fun a _ => mem_image_of_mem f (mem_univ a)))
    have hle : p - 1 ≤ S_sq.card * 2 := by
      rw [← ZMod.card_units p, hsum_fibers]
      calc
        ∑ y ∈ S_sq, (univ.filter (fun a : (ZMod p)ˣ => f a = y)).card
            ≤ ∑ _y ∈ S_sq, 2 := sum_le_sum hfiber
        _ = S_sq.card * 2 := by simp
    exact Nat.div_le_of_le_mul (by omega)
  let μs : Finset ℂ := S_sq.image q15
  let μSet : Set ℂ := (μs : Set ℂ)
  have hcard_μs : (p - 1) / 2 ≤ μs.card := by
    rw [card_image_of_injective S_sq q22]
    exact hcard_sq
  have hex_a : ∀ μ : μSet, ∃ a : (ZMod p)ˣ, q15 (k₀ * (a : ZMod p) ^ 2) = μ.1 := by
    intro ⟨μ, hμ⟩
    have hμ' : μ ∈ μs := hμ
    rcases mem_image.mp hμ' with ⟨y, hy, rfl⟩
    rcases mem_image.mp hy with ⟨a, _, rfl⟩
    exact ⟨a, rfl⟩
  let xs : μSet → V := fun μ => vec (Classical.choose (hex_a μ))
  have hxs : ∀ μ : μSet, A.HasEigenvector μ.1 (xs μ) := fun μ => by
    have hspec := Classical.choose_spec (hex_a μ)
    simpa [xs, hspec] using hvec_eig (Classical.choose (hex_a μ))
  have hli : LinearIndependent ℂ xs := Module.End.eigenvectors_linearIndependent A μSet xs hxs
  calc
    (p - 1) / 2 ≤ μs.card := hcard_μs
    _ = Fintype.card μSet := (Fintype.card_coe μs).symm
    _ ≤ Module.finrank ℂ V := hli.fintype_card_le_finrank

end FrobeniusLowerBound

/- ### Part 2: Cardinality upper bound for `SL(2, ZMod p)` -/

private lemma card_sl2_le_cube (p : ℕ) [Fact p.Prime] :
    Fintype.card (SL(2, ZMod p)) ≤ p ^ 3 := by
  let φ : SL(2, ZMod p) → ZMod p × ZMod p × ZMod p := fun M =>
    if M.1 0 0 = 0 then (0, M.1 0 1, M.1 1 1) else (M.1 0 0, M.1 0 1, M.1 1 0)
  have hφ : Function.Injective φ := by
    intro M N hMN
    have hdetM : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by
      rw [← det_fin_two]
      exact Matrix.SpecialLinearGroup.det_coe M
    have hdetN : N.1 0 0 * N.1 1 1 - N.1 0 1 * N.1 1 0 = 1 := by
      rw [← det_fin_two]
      exact Matrix.SpecialLinearGroup.det_coe N
    have h00 : M.1 0 0 = N.1 0 0 := by
      have h1 := congrArg Prod.fst hMN
      dsimp only [φ] at h1
      split_ifs at h1 with hM hN <;> simp_all
    by_cases hM : M.1 0 0 = 0
    · have hN : N.1 0 0 = 0 := h00.symm.trans hM
      simp only [φ, hM, hN, ↓reduceIte, Prod.mk.injEq] at hMN
      rcases hMN with ⟨_, h01, h11⟩
      rw [hM, zero_mul, zero_sub] at hdetM
      rw [hN, zero_mul, zero_sub] at hdetN
      have hb_ne : M.1 0 1 ≠ 0 := by
        intro hb0
        rw [hb0, zero_mul, neg_zero] at hdetM
        exact zero_ne_one hdetM
      have h10 : M.1 1 0 = N.1 1 0 := by
        apply mul_left_cancel₀ hb_ne
        rw [h01] at hdetM
        rw [h01]
        linear_combination hdetN - hdetM
      ext i j
      fin_cases i <;> fin_cases j <;> assumption
    · have hN : N.1 0 0 ≠ 0 := fun h => hM (h00.trans h)
      simp only [φ, hM, hN, ↓reduceIte, Prod.mk.injEq] at hMN
      rcases hMN with ⟨_, h01, h10⟩
      have h11 : M.1 1 1 = N.1 1 1 := by
        apply mul_left_cancel₀ hM
        rw [h00, h01, h10] at hdetM
        rw [h00]
        linear_combination hdetM - hdetN
      ext i j
      fin_cases i <;> fin_cases j <;> assumption
  calc
    Fintype.card (SL(2, ZMod p)) ≤ Fintype.card (ZMod p × ZMod p × ZMod p) :=
      Fintype.card_le_of_injective φ hφ
    _ = p ^ 3 := by
      simp [Fintype.card_prod, ZMod.card, pow_succ, mul_assoc]

/- ### Part 3: Gowers (2008) spectral mixing bound for product-free sets -/

section GowersMixing

private lemma q24 {G : Type} [Fintype G]
    (A : Matrix G G ℂ) (u v : G → ℂ) :
    (A *ᵥ u) ⬝ᵥ star v = u ⬝ᵥ star (Aᴴ *ᵥ v) := by
  simp only [dotProduct, mulVec, conjTranspose_apply, Pi.star_apply,
    star_sum, star_mul', star_star, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  ring

private lemma gowers_productFree_bound {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (d : ℕ)
    (hrep : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : G →* Module.End ℂ V), (∃ g, ρ g ≠ 1) → d ≤ Module.finrank ℂ V)
    (S : Finset G) (hS : IsProductFree (S : Set G)) (hSne : S.Nonempty) :
    (d : ℝ) * (S.card : ℝ) ^ 3 ≤ (Fintype.card G : ℝ) ^ 3 := by
  set n : ℕ := Fintype.card G
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSne.card_pos
  have : Nonempty G := ⟨hSne.choose⟩
  have hn_pos_nat : 0 < n := Fintype.card_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos_nat.ne'
  -- Adjacency matrix `R` for right multiplication by `S`, and projection `Q` orthogonal to `1`.
  let R : Matrix G G ℂ := of fun x y => if x⁻¹ * y ∈ S then 1 else 0
  let P₀ : Matrix G G ℂ := of fun _ _ => (n : ℂ)⁻¹
  let Q : Matrix G G ℂ := (1 : Matrix G G ℂ) - P₀
  let H : Matrix G G ℂ := Rᴴ * R
  let H' : Matrix G G ℂ := Q * H * Q
  let oneVec : G → ℂ := fun _ => 1
  -- Basic algebraic identities for `P₀`, `Q`, `R`, `H'`.
  have hP₀_herm : P₀.IsHermitian := by
    ext x y
    simp [P₀, conjTranspose_apply]
  have hQ_herm : Q.IsHermitian := isHermitian_one.sub hP₀_herm
  have hP₀_sq : P₀ * P₀ = P₀ := by
    ext x y
    simp only [P₀, mul_apply, of_apply, sum_const, card_univ,
      nsmul_eq_mul]
    change (n : ℂ) * ((n : ℂ)⁻¹ * (n : ℂ)⁻¹) = (n : ℂ)⁻¹
    rw [← mul_assoc, mul_inv_cancel₀ hnC, one_mul]
  have hQ_sq : Q * Q = Q := by
    simp only [Q, mul_sub, sub_mul, mul_one, one_mul, hP₀_sq]
    abel
  have hH'_eq : H' = (R * Q)ᴴ * (R * Q) := by
    simp only [H', H, conjTranspose_mul, hQ_herm.eq, mul_assoc]
  have hH'_herm : H'.IsHermitian := by
    show H'ᴴ = H'
    rw [hH'_eq, conjTranspose_mul, conjTranspose_conjTranspose]
  have hP₀_one : P₀ *ᵥ oneVec = oneVec := by
    ext x
    simp only [P₀, oneVec, mulVec, dotProduct, of_apply, mul_one,
      sum_const, card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hnC
  have hQ_one : Q *ᵥ oneVec = 0 := by
    simp [Q, sub_mulVec, hP₀_one]
  have hH'_one : H' *ᵥ oneVec = 0 := by
    simp [H', ← mulVec_mulVec, hQ_one]
  have hR_one : R *ᵥ oneVec = (S.card : ℂ) • oneVec := by
    ext x
    simp only [R, oneVec, mulVec, dotProduct, of_apply, mul_one, Pi.smul_apply,
      smul_eq_mul]
    calc
      ∑ y : G, (if x⁻¹ * y ∈ S then (1 : ℂ) else 0)
          = ∑ y : G, (if y ∈ S then (1 : ℂ) else 0) :=
            Fintype.sum_equiv (Equiv.mulLeft x⁻¹) _ _ fun _ => rfl
      _ = (S.card : ℂ) := by simp
  have hRstar_one : Rᴴ *ᵥ oneVec = (S.card : ℂ) • oneVec := by
    ext x
    simp only [R, oneVec, mulVec, dotProduct, conjTranspose_apply, of_apply,
      mul_one, Pi.smul_apply, smul_eq_mul]
    have hstar : ∀ y : G, star (if y⁻¹ * x ∈ S then (1 : ℂ) else 0) = if y⁻¹ * x ∈ S then 1 else 0 := by
      intro y; split_ifs <;> simp
    simp_rw [hstar]
    let e : G ≃ G :=
      { toFun := fun y => y⁻¹ * x
        invFun := fun s => x * s⁻¹
        left_inv := fun y => by group
        right_inv := fun s => by group }
    calc
      ∑ y : G, (if y⁻¹ * x ∈ S then (1 : ℂ) else 0)
          = ∑ s : G, (if s ∈ S then (1 : ℂ) else 0) :=
            Fintype.sum_equiv e _ _ fun _ => rfl
      _ = (S.card : ℂ) := by simp
  -- Left regular representation on `G → ℂ` commutes with `R`, `Rᴴ`, `P₀`, `Q`, and `H'`.
  let leftTrans : G →* Module.End ℂ (G → ℂ) :=
    { toFun := fun g =>
        { toFun := fun f x => f (g⁻¹ * x)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_one' := by ext f x; simp
      map_mul' := fun g₁ g₂ => by ext f x; simp [mul_assoc] }
  have hcomm_R : ∀ (g : G) (f : G → ℂ), R *ᵥ (leftTrans g f) = leftTrans g (R *ᵥ f) := by
    intro g f
    ext x
    simp only [R, leftTrans, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      mulVec, dotProduct, of_apply]
    refine Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ fun y => ?_
    simp [mul_assoc]
  have hcomm_Rstar : ∀ (g : G) (f : G → ℂ), Rᴴ *ᵥ (leftTrans g f) = leftTrans g (Rᴴ *ᵥ f) := by
    intro g f
    ext x
    simp only [R, leftTrans, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      mulVec, dotProduct, conjTranspose_apply, of_apply]
    refine Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ fun y => ?_
    simp [mul_assoc]
  have hcomm_P₀ : ∀ (g : G) (f : G → ℂ), P₀ *ᵥ (leftTrans g f) = leftTrans g (P₀ *ᵥ f) := by
    intro g f
    ext x
    simp only [P₀, leftTrans, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      mulVec, dotProduct, of_apply]
    exact Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ fun _ => rfl
  have hcomm_Q : ∀ (g : G) (f : G → ℂ), Q *ᵥ (leftTrans g f) = leftTrans g (Q *ᵥ f) := by
    intro g f
    simp only [Q, sub_mulVec, one_mulVec, hcomm_P₀, map_sub]
  have hcomm_H' : ∀ (g : G) (f : G → ℂ), H' *ᵥ (leftTrans g f) = leftTrans g (H' *ᵥ f) := by
    intro g f
    simp only [H', H, ← mulVec_mulVec, hcomm_Q, hcomm_R, hcomm_Rstar]
  -- Trace of `H'`: `tr(H') = n * |S| - |S|^2`.
  have hH_trace : H.trace = (n : ℂ) * (S.card : ℂ) := by
    simp only [H, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, R,
      Matrix.of_apply]
    have hdiag : ∀ x : G, ∑ y : G, star (if y⁻¹ * x ∈ S then (1 : ℂ) else 0) *
        (if y⁻¹ * x ∈ S then (1 : ℂ) else 0) = (S.card : ℂ) := fun x => by
      have hterm : ∀ y : G, star (if y⁻¹ * x ∈ S then (1 : ℂ) else 0) *
          (if y⁻¹ * x ∈ S then (1 : ℂ) else 0) = if y⁻¹ * x ∈ S then (1 : ℂ) else 0 := by
        intro y; split_ifs <;> simp
      simp_rw [hterm]
      let e : G ≃ G :=
        { toFun := fun y => y⁻¹ * x
          invFun := fun s => x * s⁻¹
          left_inv := fun y => by group
          right_inv := fun s => by group }
      calc
        ∑ y : G, (if y⁻¹ * x ∈ S then (1 : ℂ) else 0)
            = ∑ s : G, (if s ∈ S then (1 : ℂ) else 0) :=
              Fintype.sum_equiv e _ _ fun _ => rfl
        _ = (S.card : ℂ) := by simp
    simp_rw [hdiag]
    simp [n]
  have hP₀H_trace : (P₀ * H).trace = (S.card : ℂ) ^ 2 := by
    have hH_col : ∀ x : G, ∑ y : G, H y x = (S.card : ℂ) ^ 2 := fun x => by
      calc
        ∑ y : G, H y x = ∑ y : G, ∑ z : G, Rᴴ y z * R z x := by
          simp [H, mul_apply]
        _ = ∑ z : G, (∑ y : G, Rᴴ y z) * R z x := by
          rw [sum_comm]
          refine sum_congr rfl fun z _ => by rw [sum_mul]
        _ = ∑ z : G, (S.card : ℂ) * R z x := by
          refine sum_congr rfl fun z _ => ?_
          congr 1
          simp only [R, conjTranspose_apply, of_apply]
          have hst : ∀ y : G, star (if z⁻¹ * y ∈ S then (1 : ℂ) else 0) =
              if z⁻¹ * y ∈ S then (1 : ℂ) else 0 := by
            intro y; split_ifs <;> simp
          simp_rw [hst]
          calc
            ∑ y : G, (if z⁻¹ * y ∈ S then (1 : ℂ) else 0)
                = ∑ s : G, (if s ∈ S then (1 : ℂ) else 0) :=
                  Fintype.sum_equiv (Equiv.mulLeft z⁻¹) _ _ fun _ => rfl
            _ = (S.card : ℂ) := by simp
        _ = (S.card : ℂ) * ∑ z : G, R z x := by rw [← mul_sum]
        _ = (S.card : ℂ) * (S.card : ℂ) := by
          congr 1
          simp only [R, of_apply]
          let e : G ≃ G :=
            { toFun := fun z => z⁻¹ * x
              invFun := fun s => x * s⁻¹
              left_inv := fun z => by group
              right_inv := fun s => by group }
          calc
            ∑ z : G, (if z⁻¹ * x ∈ S then (1 : ℂ) else 0)
                = ∑ s : G, (if s ∈ S then (1 : ℂ) else 0) :=
                  Fintype.sum_equiv e _ _ fun _ => rfl
            _ = (S.card : ℂ) := by simp
        _ = (S.card : ℂ) ^ 2 := by ring
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, P₀, Matrix.of_apply, ← Finset.mul_sum]
    simp_rw [hH_col]
    simp only [sum_const, card_univ, nsmul_eq_mul]
    change (n : ℂ)⁻¹ * ((n : ℂ) * (S.card : ℂ) ^ 2) = (S.card : ℂ) ^ 2
    rw [← mul_assoc, inv_mul_cancel₀ hnC, one_mul]
  have hH'_trace : H'.trace = (n : ℂ) * (S.card : ℂ) - (S.card : ℂ) ^ 2 := by
    calc
      H'.trace = ((Q * H) * Q).trace := rfl
      _ = (Q * (Q * H)).trace := trace_mul_comm (Q * H) Q
      _ = ((Q * Q) * H).trace := by rw [mul_assoc]
      _ = (Q * H).trace := by rw [hQ_sq]
      _ = (H - P₀ * H).trace := by simp [Q, sub_mul]
      _ = H.trace - (P₀ * H).trace := trace_sub H (P₀ * H)
      _ = (n : ℂ) * (S.card : ℂ) - (S.card : ℂ) ^ 2 := by rw [hH_trace, hP₀H_trace]
  -- Spectral decomposition of `H'`.
  let b : OrthonormalBasis G ℂ (EuclideanSpace ℂ G) := hH'_herm.eigenvectorBasis
  let μ : G → ℝ := hH'_herm.eigenvalues
  have hinner_RQ : ∀ v : EuclideanSpace ℂ G,
      inner ℂ v (WithLp.toLp 2 (H' *ᵥ v.ofLp)) =
        inner ℂ (WithLp.toLp 2 ((R * Q) *ᵥ v.ofLp)) (WithLp.toLp 2 ((R * Q) *ᵥ v.ofLp)) := by
    intro v
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    change (H' *ᵥ v.ofLp) ⬝ᵥ star v.ofLp =
      ((R * Q) *ᵥ v.ofLp) ⬝ᵥ star ((R * Q) *ᵥ v.ofLp)
    rw [q24 (R * Q) v.ofLp ((R * Q) *ᵥ v.ofLp),
      mulVec_mulVec, ← hH'_eq, q24 H' v.ofLp v.ofLp, hH'_herm.eq]
  have hμ_nonneg : ∀ i : G, 0 ≤ μ i := fun i => by
    have heig : WithLp.toLp 2 (H' *ᵥ (b i).ofLp) = (μ i : ℂ) • b i := by
      ext x
      have hx := congrFun (hH'_herm.mulVec_eigenvectorBasis i) x
      simpa [μ, b, Complex.real_smul] using hx
    have hinner_i : (inner ℂ (b i) (WithLp.toLp 2 (H' *ᵥ (b i).ofLp))).re = μ i := by
      rw [heig, inner_smul_right]
      have hself : inner ℂ (b i) (b i) = (1 : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
        simp
      rw [hself, mul_one, Complex.ofReal_re]
    have hnorm_i : (inner ℂ (b i) (WithLp.toLp 2 (H' *ᵥ (b i).ofLp))).re =
        ‖WithLp.toLp 2 ((R * Q) *ᵥ (b i).ofLp)‖ ^ 2 := by
      rw [hinner_RQ (b i)]
      exact inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [← hinner_i, hnorm_i]
    exact sq_nonneg _
  have hsum_μ : ∑ i : G, μ i ≤ (n : ℝ) * (S.card : ℝ) := by
    have htrC : H'.trace = ∑ i : G, (μ i : ℂ) := hH'_herm.trace_eq_sum_eigenvalues
    have htrR : ∑ i : G, μ i = (H'.trace).re := by
      rw [htrC, Complex.re_sum]
      simp
    rw [htrR, hH'_trace]
    have hre : ((n : ℂ) * (S.card : ℂ) - (S.card : ℂ) ^ 2).re =
        (n : ℝ) * (S.card : ℝ) - (S.card : ℝ) ^ 2 := by
      have hcast : ((n : ℂ) * (S.card : ℂ) - (S.card : ℂ) ^ 2) =
          (((n : ℝ) * (S.card : ℝ) - (S.card : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.ofReal_re]
    rw [hre]
    nlinarith
  rcases exists_max_image univ μ univ_nonempty with ⟨i₀, _, hi₀_max⟩
  set lam : ℝ := μ i₀
  have hμ_le_lam : ∀ i : G, μ i ≤ lam := fun i => hi₀_max i (mem_univ i)
  -- Action of `H'` in the eigenbasis `b`.
  have hrepr_H' : ∀ (v : EuclideanSpace ℂ G) (i : G),
      (b.repr (WithLp.toLp 2 (H' *ᵥ v.ofLp))).ofLp i = (μ i : ℂ) * (b.repr v).ofLp i := by
    intro v i
    rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    change (H' *ᵥ v.ofLp) ⬝ᵥ star (b i).ofLp = (μ i : ℂ) * (v.ofLp ⬝ᵥ star (b i).ofLp)
    rw [q24, hH'_herm.eq, hH'_herm.mulVec_eigenvectorBasis i]
    simp only [star_smul, star_trivial, dotProduct_smul, Complex.real_smul]
    rfl
  -- Rayleigh quotient bound: `‖R *ᵥ (Q *ᵥ v)‖^2 ≤ lam * ‖v‖^2`.
  have hRayleigh : ∀ v : EuclideanSpace ℂ G,
      ‖WithLp.toLp 2 ((R * Q) *ᵥ v.ofLp)‖ ^ 2 ≤ lam * ‖v‖ ^ 2 := by
    intro v
    have hnorm_RQ :
        ‖WithLp.toLp 2 ((R * Q) *ᵥ v.ofLp)‖ ^ 2 =
          (inner ℂ v (WithLp.toLp 2 (H' *ᵥ v.ofLp))).re := by
      rw [hinner_RQ v]
      exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
    rw [hnorm_RQ, ← b.repr.inner_map_map, PiLp.inner_apply]
    simp_rw [hrepr_H']
    rw [Complex.re_sum]
    have hterm_re : ∀ i : G,
        (inner ℂ ((b.repr v).ofLp i) ((μ i : ℂ) * (b.repr v).ofLp i)).re =
          μ i * ‖(b.repr v).ofLp i‖ ^ 2 := fun i => by
      rw [RCLike.inner_apply]
      have hmul : ((μ i : ℂ) * (b.repr v).ofLp i) * (starRingEnd ℂ) ((b.repr v).ofLp i) =
          ((μ i * ‖(b.repr v).ofLp i‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_mul]
      rw [hmul, Complex.ofReal_re]
    simp_rw [hterm_re]
    have hnorm_v : ‖v‖ ^ 2 = ∑ i : G, ‖(b.repr v).ofLp i‖ ^ 2 := by
      rw [← b.repr.norm_map v, EuclideanSpace.norm_sq_eq]
    rw [hnorm_v, mul_sum]
    refine sum_le_sum fun i _ => ?_
    exact mul_le_mul_of_nonneg_right (hμ_le_lam i) (sq_nonneg _)
  -- Decompose indicator `indS = f₀ + (|S|/n) • 1` and apply product-freeness.
  let indS : G → ℂ := fun x => if x ∈ S then 1 else 0
  let f₀ : G → ℂ := Q *ᵥ indS
  have hQf₀ : Q *ᵥ f₀ = f₀ := by
    simp only [f₀, mulVec_mulVec, hQ_sq]
  have hP₀_indS : P₀ *ᵥ indS = ((S.card : ℂ) / (n : ℂ)) • oneVec := by
    ext x
    simp only [P₀, indS, oneVec, mulVec, dotProduct, of_apply, Pi.smul_apply,
      smul_eq_mul, mul_one, ← mul_sum]
    have hsumS : ∑ y : G, (if y ∈ S then (1 : ℂ) else 0) = (S.card : ℂ) := by simp
    rw [hsumS, div_eq_inv_mul]
  have hindS_decomp : indS = f₀ + ((S.card : ℂ) / (n : ℂ)) • oneVec := by
    have h1 : f₀ = indS - P₀ *ᵥ indS := by simp [f₀, Q, sub_mulVec]
    rw [h1, hP₀_indS, sub_add_cancel]
  have hindS_dot_self : indS ⬝ᵥ star indS = (S.card : ℂ) := by
    simp only [dotProduct, indS, Pi.star_apply]
    have hterm : ∀ x : G, (if x ∈ S then (1 : ℂ) else 0) * star (if x ∈ S then (1 : ℂ) else 0) =
        if x ∈ S then (1 : ℂ) else 0 := by
      intro x; split_ifs <;> simp
    simp_rw [hterm]
    simp
  have hindS_dot_one : indS ⬝ᵥ star oneVec = (S.card : ℂ) := by
    simp [dotProduct, indS, oneVec]
  have hf₀_dot_one : f₀ ⬝ᵥ star oneVec = 0 := by
    simp only [f₀, q24, hQ_herm.eq, hQ_one, star_zero, dotProduct_zero]
  have hone_dot_f₀ : oneVec ⬝ᵥ star f₀ = 0 := by
    have h : star (f₀ ⬝ᵥ star oneVec) = 0 := by rw [hf₀_dot_one, star_zero]
    simpa only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star, mul_comm] using h
  have hf₀_norm_sq : ‖WithLp.toLp 2 f₀‖ ^ 2 ≤ (S.card : ℝ) := by
    have hnorm : ‖WithLp.toLp 2 f₀‖ ^ 2 = (f₀ ⬝ᵥ star f₀).re := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), EuclideanSpace.inner_eq_star_dotProduct]
      rfl
    have hdot : f₀ ⬝ᵥ star f₀ = (S.card : ℂ) - (S.card : ℂ) ^ 2 / (n : ℂ) := by
      calc
        f₀ ⬝ᵥ star f₀ = (Q *ᵥ indS) ⬝ᵥ star (Q *ᵥ indS) := rfl
        _ = indS ⬝ᵥ star (Qᴴ *ᵥ (Q *ᵥ indS)) := q24 Q indS (Q *ᵥ indS)
        _ = indS ⬝ᵥ star (Q *ᵥ indS) := by rw [hQ_herm.eq, mulVec_mulVec, hQ_sq]
        _ = indS ⬝ᵥ star (indS - ((S.card : ℂ) / (n : ℂ)) • oneVec) := by
              simp [Q, sub_mulVec, hP₀_indS]
        _ = indS ⬝ᵥ star indS - ((S.card : ℂ) / (n : ℂ)) * (indS ⬝ᵥ star oneVec) := by
              simp only [star_sub, dotProduct_sub, star_smul, dotProduct_smul, smul_eq_mul]
              have hsc : star ((S.card : ℂ) / (n : ℂ)) = (S.card : ℂ) / (n : ℂ) := by simp
              rw [hsc]
        _ = (S.card : ℂ) - (S.card : ℂ) ^ 2 / (n : ℂ) := by
              rw [hindS_dot_self, hindS_dot_one]; ring
    rw [hnorm, hdot]
    have hre : ((S.card : ℂ) - (S.card : ℂ) ^ 2 / (n : ℂ)).re =
        (S.card : ℝ) - (S.card : ℝ) ^ 2 / (n : ℝ) := by
      have hcast : ((S.card : ℂ) - (S.card : ℂ) ^ 2 / (n : ℂ)) =
          (((S.card : ℝ) - (S.card : ℝ) ^ 2 / (n : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.ofReal_re]
    rw [hre]
    have hdiv : (0 : ℝ) ≤ (S.card : ℝ) ^ 2 / (n : ℝ) := div_nonneg (sq_nonneg _) hn_pos.le
    linarith
  -- Product-freeness gives `(R *ᵥ indS) ⬝ᵥ star indS = 0`.
  have hprod_free : (R *ᵥ indS) ⬝ᵥ star indS = 0 := by
    simp only [dotProduct, mulVec, R, indS, of_apply, Pi.star_apply]
    refine sum_eq_zero fun x _ => ?_
    by_cases hx : x ∈ S
    · simp only [hx, ↓reduceIte, star_one, mul_one]
      refine sum_eq_zero fun y _ => ?_
      by_cases hxy : x⁻¹ * y ∈ S
      · by_cases hy : y ∈ S
        · exfalso
          have hmem : y ∈ (S : Set G) * (S : Set G) := by
            refine Set.mem_mul.mpr ⟨x, hx, x⁻¹ * y, hxy, ?_⟩
            group
          exact Set.disjoint_left.mp hS hmem hy
        · simp [hxy, hy]
      · simp [hxy]
    · simp [hx]
  -- Extract `-(|S|^3 / n) = (R *ᵥ f₀) ⬝ᵥ star f₀`.
  have hcross : (R *ᵥ f₀) ⬝ᵥ star f₀ = -((S.card : ℂ) ^ 3 / (n : ℂ)) := by
    set c : ℂ := (S.card : ℂ) / (n : ℂ)
    have hc_star : star c = c := by simp [c]
    have hR_one_dot : (R *ᵥ oneVec) ⬝ᵥ star f₀ = 0 := by
      rw [hR_one, smul_dotProduct, smul_eq_mul, hone_dot_f₀, mul_zero]
    have hRf₀_one : (R *ᵥ f₀) ⬝ᵥ star oneVec = 0 := by
      rw [q24, hRstar_one, star_smul, dotProduct_smul, smul_eq_mul,
        hf₀_dot_one, mul_zero]
    have hone_dot_one : oneVec ⬝ᵥ star oneVec = (n : ℂ) := by
      simp [dotProduct, oneVec, n]
    have hR_const : (R *ᵥ (c • oneVec)) ⬝ᵥ star (c • oneVec) = (S.card : ℂ) ^ 3 / (n : ℂ) := by
      rw [mulVec_smul, hR_one, smul_smul, star_smul, hc_star, smul_dotProduct,
        dotProduct_smul, hone_dot_one, smul_eq_mul, smul_eq_mul]
      simp only [c]
      field_simp [hnC]
    have hexp : (R *ᵥ indS) ⬝ᵥ star indS =
        (R *ᵥ f₀) ⬝ᵥ star f₀ + (S.card : ℂ) ^ 3 / (n : ℂ) := by
      conv_lhs => rw [hindS_decomp]
      rw [mulVec_add, star_add, add_dotProduct, dotProduct_add, dotProduct_add, hR_const,
        mulVec_smul, smul_dotProduct, hR_one_dot, smul_zero,
        star_smul, dotProduct_smul, hRf₀_one, smul_zero]
      ring
    rw [hprod_free] at hexp
    linear_combination -hexp
  -- Apply Cauchy-Schwarz + Rayleigh quotient bound.
  have hCS_bound : (S.card : ℝ) ^ 6 / (n : ℝ) ^ 2 ≤ lam * (S.card : ℝ) ^ 2 := by
    have hinner_norm :
        ‖inner ℂ (WithLp.toLp 2 f₀) (WithLp.toLp 2 (R *ᵥ f₀))‖ = (S.card : ℝ) ^ 3 / (n : ℝ) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      change ‖(R *ᵥ f₀) ⬝ᵥ star f₀‖ = (S.card : ℝ) ^ 3 / (n : ℝ)
      rw [hcross, norm_neg, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
    have hcs : (S.card : ℝ) ^ 3 / (n : ℝ) ≤
        ‖WithLp.toLp 2 f₀‖ * ‖WithLp.toLp 2 (R *ᵥ f₀)‖ := by
      rw [← hinner_norm]
      exact norm_inner_le_norm (WithLp.toLp 2 f₀) (WithLp.toLp 2 (R *ᵥ f₀))
    have hsq : ((S.card : ℝ) ^ 3 / (n : ℝ)) ^ 2 ≤
        ‖WithLp.toLp 2 f₀‖ ^ 2 * ‖WithLp.toLp 2 (R *ᵥ f₀)‖ ^ 2 := by
      have hnonneg : (0 : ℝ) ≤ (S.card : ℝ) ^ 3 / (n : ℝ) :=
        div_nonneg (pow_nonneg (Nat.cast_nonneg _) 3) hn_pos.le
      calc
        ((S.card : ℝ) ^ 3 / (n : ℝ)) ^ 2
            ≤ (‖WithLp.toLp 2 f₀‖ * ‖WithLp.toLp 2 (R *ᵥ f₀)‖) ^ 2 :=
              pow_le_pow_left₀ hnonneg hcs 2
        _ = ‖WithLp.toLp 2 f₀‖ ^ 2 * ‖WithLp.toLp 2 (R *ᵥ f₀)‖ ^ 2 := by ring
    have hRf₀_norm : ‖WithLp.toLp 2 (R *ᵥ f₀)‖ ^ 2 ≤ lam * ‖WithLp.toLp 2 f₀‖ ^ 2 := by
      have hRQ : (R * Q) *ᵥ f₀ = R *ᵥ f₀ := by rw [← mulVec_mulVec, hQf₀]
      simpa [hRQ] using hRayleigh (WithLp.toLp 2 f₀)
    have hlam_nonneg : 0 ≤ lam := hμ_nonneg i₀
    calc
      (S.card : ℝ) ^ 6 / (n : ℝ) ^ 2 = ((S.card : ℝ) ^ 3 / (n : ℝ)) ^ 2 := by ring
      _ ≤ ‖WithLp.toLp 2 f₀‖ ^ 2 * ‖WithLp.toLp 2 (R *ᵥ f₀)‖ ^ 2 := hsq
      _ ≤ ‖WithLp.toLp 2 f₀‖ ^ 2 * (lam * ‖WithLp.toLp 2 f₀‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hRf₀_norm (sq_nonneg _)
      _ = lam * (‖WithLp.toLp 2 f₀‖ ^ 2) ^ 2 := by ring
      _ ≤ lam * (S.card : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hf₀_norm_sq 2) hlam_nonneg
  have hlam_pos : 0 < lam := by
    by_contra hle
    push Not at hle
    have h1 : lam * (S.card : ℝ) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (sq_nonneg _)
    have h2 : (0 : ℝ) < (S.card : ℝ) ^ 6 / (n : ℝ) ^ 2 :=
      div_pos (pow_pos hSpos 6) (pow_pos hn_pos 2)
    linarith
  -- Construct the nontrivial representation of `G` on the `lam`-eigenspace `Vlam` of `H'`.
  let Vlam : Submodule ℂ (G → ℂ) := LinearMap.ker (H'.mulVecLin - (lam : ℂ) • LinearMap.id)
  have hmem_Vlam : ∀ v : G → ℂ, v ∈ Vlam ↔ H' *ᵥ v = (lam : ℂ) • v := fun v => by
    simp [Vlam, LinearMap.mem_ker, sub_eq_zero]
  have hVlam_inv : ∀ g : G, ∀ v ∈ Vlam, leftTrans g v ∈ Vlam := by
    intro g v hv
    rw [hmem_Vlam] at hv ⊢
    rw [hcomm_H', hv, map_smul]
  let ρ : G →* Module.End ℂ Vlam :=
    { toFun := fun g => (leftTrans g).restrict (hVlam_inv g)
      map_one' := by
        ext ⟨v, hv⟩
        simp [leftTrans]
      map_mul' := fun g₁ g₂ => by
        ext ⟨v, hv⟩
        simp [leftTrans, mul_assoc] }
  have hρ_nontriv : ∃ g : G, ρ g ≠ 1 := by
    by_contra hall
    push Not at hall
    have hvmax_mem : (b i₀).ofLp ∈ Vlam := by
      rw [hmem_Vlam]
      have h := hH'_herm.mulVec_eigenvectorBasis i₀
      ext x
      have hx := congrFun h x
      simpa [b, lam, μ, Complex.real_smul] using hx
    have hvmax_ne : (b i₀).ofLp ≠ 0 := by
      intro h0
      have hnorm1 : ‖b i₀‖ = 1 := b.orthonormal.1 i₀
      have hb0 : b i₀ = 0 := by
        ext x
        exact congrFun h0 x
      rw [hb0, norm_zero] at hnorm1
      norm_num at hnorm1
    have hconst : ∀ g : G, (b i₀).ofLp g = (b i₀).ofLp 1 := fun g => by
      have hg := congrArg (fun T : Module.End ℂ Vlam => (T ⟨(b i₀).ofLp, hvmax_mem⟩).1 1) (hall g⁻¹)
      simpa [ρ, leftTrans] using hg
    have hv_eq : (b i₀).ofLp = ((b i₀).ofLp 1) • oneVec := by
      ext g
      simp [oneVec, hconst g]
    have hzero : (lam : ℂ) • (b i₀).ofLp = 0 := by
      rw [← (hmem_Vlam _).mp hvmax_mem, hv_eq, mulVec_smul, hH'_one, smul_zero]
    have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam_pos.ne'
    exact hvmax_ne ((smul_eq_zero.mp hzero).resolve_left hlamC)
  have hd_le_dim : d ≤ Module.finrank ℂ Vlam := hrep Vlam ρ hρ_nontriv
  -- Upper bound `Module.finrank ℂ Vlam` by the multiplicity of `lam` among `μ`.
  let Ilam : Finset G := univ.filter (fun i => μ i = lam)
  have hdim_le_mult : Module.finrank ℂ Vlam ≤ Ilam.card := by
    let gens : Set (G → ℂ) := (Ilam.image (fun i => (b i).ofLp) : Finset (G → ℂ))
    have hle_span : Vlam ≤ Submodule.span ℂ gens := by
      intro v hv
      have hv_eq : H' *ᵥ v = (lam : ℂ) • v := (hmem_Vlam v).mp hv
      let ve : EuclideanSpace ℂ G := WithLp.toLp 2 v
      have hcoeff0 : ∀ i : G, μ i ≠ lam → (b.repr ve).ofLp i = 0 := by
        intro i hi
        have h1 : (b.repr (WithLp.toLp 2 (H' *ᵥ ve.ofLp))).ofLp i = (μ i : ℂ) * (b.repr ve).ofLp i :=
          hrepr_H' ve i
        have h2 : (b.repr (WithLp.toLp 2 (H' *ᵥ ve.ofLp))).ofLp i = (lam : ℂ) * (b.repr ve).ofLp i := by
          have hto : WithLp.toLp 2 (H' *ᵥ ve.ofLp) = (lam : ℂ) • ve := by
            ext x
            exact congrFun hv_eq x
          rw [hto, map_smul]
          rfl
        have hdiff : ((μ i : ℂ) - (lam : ℂ)) * (b.repr ve).ofLp i = 0 := by
          linear_combination h1.symm.trans h2
        have hne : (μ i : ℂ) - (lam : ℂ) ≠ 0 :=
          sub_ne_zero.mpr (fun h => hi (Complex.ofReal_injective h))
        exact (mul_eq_zero.mp hdiff).resolve_left hne
      have hv_sum : v = ∑ i ∈ Ilam, (b.repr ve).ofLp i • (b i).ofLp := by
        have hrepr_sum : (∑ i : G, (b.repr ve).ofLp i • b i).ofLp = ve.ofLp :=
          congrArg WithLp.ofLp (b.sum_repr ve)
        rw [WithLp.ofLp_sum] at hrepr_sum
        simp_rw [WithLp.ofLp_smul] at hrepr_sum
        change ve.ofLp = ∑ i ∈ Ilam, (b.repr ve).ofLp i • (b i).ofLp
        rw [← hrepr_sum]
        symm
        refine sum_subset (filter_subset _ _) fun i _ hi => ?_
        have hne : μ i ≠ lam := by
          simpa [Ilam] using hi
        simp [hcoeff0 i hne]
      rw [hv_sum]
      refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span (mem_coe.mpr (mem_image_of_mem _ hi))
    calc
      Module.finrank ℂ Vlam ≤ Module.finrank ℂ (Submodule.span ℂ gens) :=
        Submodule.finrank_mono hle_span
      _ ≤ gens.toFinset.card := finrank_span_le_card gens
      _ = (Ilam.image (fun i => (b i).ofLp)).card := by simp [gens]
      _ ≤ Ilam.card := card_image_le
  -- Combine `d * lam ≤ n * |S|` with `|S|^6 / n^2 ≤ lam * |S|^2`.
  have hdlam : (d : ℝ) * lam ≤ (n : ℝ) * (S.card : ℝ) := by
    have h1 : (d : ℝ) * lam ≤ (Ilam.card : ℝ) * lam :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hd_le_dim.trans hdim_le_mult)) hlam_pos.le
    have h2 : (Ilam.card : ℝ) * lam = ∑ i ∈ Ilam, μ i := by
      have hcongr : ∑ i ∈ Ilam, μ i = ∑ _i ∈ Ilam, lam :=
        sum_congr rfl fun i hi => (mem_filter.mp hi).2
      rw [hcongr, sum_const, nsmul_eq_mul]
    have h3 : ∑ i ∈ Ilam, μ i ≤ ∑ i : G, μ i :=
      sum_le_univ_sum_of_nonneg hμ_nonneg
    linarith
  have hd_mul : (d : ℝ) * ((S.card : ℝ) ^ 6 / (n : ℝ) ^ 2) ≤ (n : ℝ) * (S.card : ℝ) ^ 3 := by
    calc
      (d : ℝ) * ((S.card : ℝ) ^ 6 / (n : ℝ) ^ 2)
          ≤ (d : ℝ) * (lam * (S.card : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hCS_bound (Nat.cast_nonneg d)
      _ = ((d : ℝ) * lam) * (S.card : ℝ) ^ 2 := by ring
      _ ≤ ((n : ℝ) * (S.card : ℝ)) * (S.card : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hdlam (sq_nonneg _)
      _ = (n : ℝ) * (S.card : ℝ) ^ 3 := by ring
  have hclear : (d : ℝ) * (S.card : ℝ) ^ 6 ≤ (n : ℝ) ^ 3 * (S.card : ℝ) ^ 3 := by
    have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := pow_pos hn_pos 2
    have hmul := mul_le_mul_of_nonneg_right hd_mul hn2.le
    have hlhs : (d : ℝ) * ((S.card : ℝ) ^ 6 / (n : ℝ) ^ 2) * (n : ℝ) ^ 2 =
        (d : ℝ) * (S.card : ℝ) ^ 6 := by
      rw [mul_assoc, div_mul_cancel₀ _ hn2.ne']
    linarith
  have hS3 : (0 : ℝ) < (S.card : ℝ) ^ 3 := pow_pos hSpos 3
  nlinarith

end GowersMixing

end Green5GowersSL2

/-- Solution to `Green5.green_5.variants.gowers_sl_two` (Gowers 2008). -/
theorem OMA.solution : type_of% @Green5.green_5.variants.gowers_sl_two := by
  refine ⟨3, by norm_num, ?_⟩
  intro p _ S hS
  set n : ℕ := Fintype.card (SL(2, ZMod p))
  have hn_pos_nat : 0 < n := Fintype.card_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
  have hpow9 : (3 * (n : ℝ) ^ ((8 : ℝ) / 9)) ^ (9 : ℕ) = (3 : ℝ) ^ (9 : ℕ) * (n : ℝ) ^ (8 : ℕ) := by
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((8 : ℝ) / 9)),
      ← Real.rpow_mul hn_pos.le]
    norm_num
  have hle_of_pow9 : (S.card : ℝ) ^ (9 : ℕ) ≤ (3 : ℝ) ^ (9 : ℕ) * (n : ℝ) ^ (8 : ℕ) →
      (S.card : ℝ) ≤ 3 * (n : ℝ) ^ ((8 : ℝ) / 9) := fun h => by
    apply le_of_pow_le_pow_left₀ (by norm_num : (9 : ℕ) ≠ 0) (by positivity)
    rw [hpow9]
    exact h
  have hn_le_p3 : n ≤ p ^ 3 := Green5GowersSL2.card_sl2_le_cube p
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp only [card_empty, Nat.cast_zero]
    positivity
  · by_cases hp2 : p = 2
    · apply hle_of_pow9
      have hS_le_n : (S.card : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (card_le_univ S)
      have hn_le_8 : (n : ℝ) ≤ 8 := by
        have : n ≤ 8 := by simpa [hp2] using hn_le_p3
        exact_mod_cast this
      calc
        (S.card : ℝ) ^ (9 : ℕ) ≤ (n : ℝ) ^ (9 : ℕ) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hS_le_n 9
        _ = (n : ℝ) * (n : ℝ) ^ (8 : ℕ) := by ring
        _ ≤ 8 * (n : ℝ) ^ (8 : ℕ) := mul_le_mul_of_nonneg_right hn_le_8 (by positivity)
        _ ≤ (3 : ℝ) ^ (9 : ℕ) * (n : ℝ) ^ (8 : ℕ) := by
          have : (8 : ℝ) ≤ (3 : ℝ) ^ (9 : ℕ) := by norm_num
          exact mul_le_mul_of_nonneg_right this (by positivity)
    · apply hle_of_pow9
      have hp_prime : p.Prime := Fact.out
      have hp_odd : p % 2 = 1 := by
        rcases hp_prime.eq_two_or_odd with rfl | hodd
        · exact absurd rfl hp2
        · exact hodd
      have hp_ge3 : 3 ≤ p := by
        have := hp_prime.two_le
        omega
      set d : ℕ := (p - 1) / 2
      have hp_le_3d : p ≤ 3 * d := by omega
      have hn_le_27d3 : (n : ℝ) ≤ 27 * (d : ℝ) ^ 3 := by
        have hnat : n ≤ 27 * d ^ 3 := by
          calc
            n ≤ p ^ 3 := hn_le_p3
            _ ≤ (3 * d) ^ 3 := Nat.pow_le_pow_left hp_le_3d 3
            _ = 27 * d ^ 3 := by ring
        exact_mod_cast hnat
      have hmix : (d : ℝ) * (S.card : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 :=
        Green5GowersSL2.gowers_productFree_bound d
          (fun V _ _ _ ρ hnt => Green5GowersSL2.frobenius_sl2_dim_lower_bound ρ hnt)
          S hS hSne
      have hcube : (d : ℝ) ^ 3 * (S.card : ℝ) ^ 9 ≤ (n : ℝ) ^ 9 := by
        have h1 : ((d : ℝ) * (S.card : ℝ) ^ 3) ^ 3 ≤ ((n : ℝ) ^ 3) ^ 3 :=
          pow_le_pow_left₀ (by positivity) hmix 3
        linarith
      have hmul_n : (n : ℝ) * (S.card : ℝ) ^ 9 ≤ 27 * (n : ℝ) ^ 9 := by
        calc
          (n : ℝ) * (S.card : ℝ) ^ 9 ≤ (27 * (d : ℝ) ^ 3) * (S.card : ℝ) ^ 9 :=
            mul_le_mul_of_nonneg_right hn_le_27d3 (by positivity)
          _ = 27 * ((d : ℝ) ^ 3 * (S.card : ℝ) ^ 9) := by ring
          _ ≤ 27 * (n : ℝ) ^ 9 := by linarith
      have hS9_le_27 : (S.card : ℝ) ^ 9 ≤ 27 * (n : ℝ) ^ 8 := by
        have : (n : ℝ) * (S.card : ℝ) ^ 9 ≤ (n : ℝ) * (27 * (n : ℝ) ^ 8) := by
          linarith
        exact le_of_mul_le_mul_left this hn_pos
      have h27 : (27 : ℝ) ≤ (3 : ℝ) ^ (9 : ℕ) := by norm_num
      calc
        (S.card : ℝ) ^ (9 : ℕ) ≤ 27 * (n : ℝ) ^ (8 : ℕ) := hS9_le_27
        _ ≤ (3 : ℝ) ^ (9 : ℕ) * (n : ℝ) ^ (8 : ℕ) :=
          mul_le_mul_of_nonneg_right h27 (by positivity)
