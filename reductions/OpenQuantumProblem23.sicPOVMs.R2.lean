import FormalConjectures.OpenQuantumProblems.«23»
import Mathlib

/-!
# Reduction OpenQuantumProblem23.sicPOVMs.R2: Hoggar's Sporadic 3-Qubit SIC-POVM and Abelian Covariance

Credit: @bigdegenenergy

Open Quantum Problem 23 (Zauner's conjecture) asks whether every finite Hilbert space dimension
`d ≥ 1` admits a symmetric informationally complete POVM (`HasSICPOVM d`), represented by `d ^ 2`
unit vectors in `ℂ ^ d` whose pairwise squared inner-product overlaps all equal `(d + 1)⁻¹`.

Among all dimensions:
* `d = 1, 2, 3` are the low-dimensional cases where the real-quadratic Stark-unit discriminant
  `Δ_d = (d + 1)(d - 3) ≤ 0` degenerates (`Δ_1 = -4`, `Δ_2 = -3`, `Δ_3 = 0`);
* `d = 8` is **Hoggar's sporadic SIC-POVM** (1998): 64 equiangular lines in `ℂ ^ 8` covariant under
  the 3-qubit Pauli group on `𝔽_2^3`, which by the Godsil–Roy theorem (2009) together with `d = 2`
  exhausts all `n`-qubit Pauli-covariant SIC-POVMs (`n ∈ {1, 3}`);
* `d ≥ 4` with `d ≠ 8` is the generic real-quadratic regime `Δ_d > 0` outside Hoggar's exception.

In this reduction:
* `H1` isolates Hoggar's classical theorem (`HasSICPOVM 8`);
* `H2` isolates the complementary open generic regime (`∀ d : ℕ, 4 ≤ d → d ≠ 8 → HasSICPOVM d`);
* For the combination proof (`main`), we establish a general finite-abelian Weyl–Heisenberg
  fiducial orbit theorem (`hasSICPOVM_of_abelian_fiducial`), specialize it to both `n`-qubit Pauli
  orbits on `Fin n → ZMod 2` (`hasSICPOVM_of_pauli_fiducial`) and cyclic Weyl–Heisenberg orbits on
  `ZMod d` (`hasSICPOVM_of_zmod_fiducial`), and unconditionally construct the tetrahedral qubit
  SIC-POVM (`HasSICPOVM 2`, `n = 1`) and the Hesse qutrit SIC-POVM (`HasSICPOVM 3`, `d = 3`).
-/

namespace OMA.R_OpenQuantumProblem23_sicPOVMs_R2

open OpenQuantumProblem23
open scoped BigOperators

/-- Hoggar's theorem (1998): existence of a SIC-POVM (64 equiangular lines with pairwise squared
overlap `1 / 9`) in dimension `8`. -/
def H1 : Prop :=
  HasSICPOVM 8

/-- Complementary open remainder: existence of a SIC-POVM in every generic real-quadratic dimension
`d ≥ 4` distinct from Hoggar's sporadic dimension `8`. -/
def H2 : Prop :=
  ∀ d : ℕ, 4 ≤ d → d ≠ 8 → HasSICPOVM d

section AbelianCovariance

/-- General finite-abelian Weyl–Heisenberg group-covariance theorem: if `G` is a finite additive
commutative group of cardinality `d`, `β : G → G → ℂ` is a unimodular bicharacter, and `w : G → ℂ`
is an unnormalized fiducial vector of squared norm `R > 0` whose `d ^ 2 - 1` nontrivial shift-phase
autocorrelations all have squared modulus `R ^ 2 * sicOverlapSq d`, then `HasSICPOVM d` holds. -/
theorem hasSICPOVM_of_abelian_fiducial {G : Type*} [AddCommGroup G] [Fintype G] {d : ℕ}
    (hd : Fintype.card G = d)
    (β : G → G → ℂ)
    (hβ_norm : ∀ b k : G, Complex.normSq (β b k) = 1)
    (hβ_star_mul : ∀ b₁ b₂ k : G, star (β b₁ k) * β b₂ k = β (b₂ - b₁) k)
    (hβ_add : ∀ b x y : G, β b (x + y) = β b x * β b y)
    (w : G → ℂ) (R : ℝ) (hR : 0 < R)
    (hw_norm : ∑ k : G, Complex.normSq (w k) = R)
    (hw_overlap : ∀ a b : G, (a, b) ≠ (0, 0) →
      Complex.normSq (∑ j : G, β b j * (star (w j) * w (j + a))) = R ^ 2 * sicOverlapSq d) :
    HasSICPOVM d := by
  classical
  let coord : Fin d ≃ G := (Fintype.equivOfCardEq (by simp [hd])).symm
  let label : Fin (d ^ 2) ≃ G × G := (Fintype.equivOfCardEq (by simp [hd, sq])).symm
  let sR : ℂ := (Real.sqrt R : ℂ)
  let ψ : G × G → G → ℂ := fun p k => β p.2 k * w (k + p.1) / sR
  refine ⟨fun idx => mkStateVector (fun i => ψ (label idx) (coord i)), ?_, ?_⟩
  · intro idx
    set p := label idx
    have hterm : ∀ k : G, Complex.normSq (ψ p k) = Complex.normSq (w (k + p.1)) / R := by
      intro k
      dsimp [ψ, sR]
      rw [Complex.normSq_div, Complex.normSq_mul, hβ_norm, one_mul,
        Complex.normSq_ofReal, Real.mul_self_sqrt hR.le]
    have hsum : ∑ i : Fin d, Complex.normSq (ψ p (coord i)) = 1 := by
      rw [coord.sum_comp (fun k => Complex.normSq (ψ p k))]
      simp_rw [hterm, ← Finset.sum_div]
      have hshift : (∑ k : G, Complex.normSq (w (k + p.1))) = ∑ k : G, Complex.normSq (w k) :=
        Fintype.sum_equiv (Equiv.addRight p.1) _ _ (fun _ => rfl)
      rw [hshift, hw_norm, div_self hR.ne']
    have hsq : ‖mkStateVector (fun i => ψ p (coord i))‖ ^ 2 = 1 := by
      simpa only [PiLp.norm_sq_eq_of_L2, Complex.sq_norm] using hsum
    unfold IsNormalized
    nlinarith [norm_nonneg (mkStateVector (fun i => ψ p (coord i)))]
  · intro idx₁ idx₂ hne
    set p := label idx₁
    set q := label idx₂
    let a : G := q.1 - p.1
    let b : G := q.2 - p.2
    have hab : (a, b) ≠ (0, 0) := by
      intro hz
      apply hne
      apply label.injective
      change p = q
      exact Prod.ext (sub_eq_zero.mp (congrArg Prod.fst hz)).symm
        (sub_eq_zero.mp (congrArg Prod.snd hz)).symm
    have hsR_star : star sR = sR := by simp [sR]
    have hsR_mul : sR * sR = (R : ℂ) := by
      dsimp [sR]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hR.le]
    have hpoint : ∀ k : G, star (ψ p k) * ψ q k =
        (β b (-p.1) / (R : ℂ)) * (β b (k + p.1) * (star (w (k + p.1)) * w ((k + p.1) + a))) := by
      intro k
      have hk : k = (k + p.1) + (-p.1) := by abel
      have hkq : k + q.1 = (k + p.1) + a := by dsimp [a]; abel
      change star (β p.2 k * w (k + p.1) / sR) * (β q.2 k * w (k + q.1) / sR) = _
      rw [star_div₀, hsR_star, star_mul, div_mul_div_comm, hsR_mul, hkq]
      have hβk : star (β p.2 k) * β q.2 k = β b (-p.1) * β b (k + p.1) := by
        rw [hβ_star_mul p.2 q.2 k]
        conv_lhs => rw [hk]
        rw [hβ_add b (k + p.1) (-p.1), mul_comm]
      calc
        _ = (star (β p.2 k) * β q.2 k) * (star (w (k + p.1)) * w ((k + p.1) + a)) / (R : ℂ) := by
              ring
        _ = (β b (-p.1) / (R : ℂ)) *
              (β b (k + p.1) * (star (w (k + p.1)) * w ((k + p.1) + a))) := by
              rw [hβk]
              ring
    change Complex.normSq (∑ i : Fin d, star (ψ p (coord i)) * ψ q (coord i)) = sicOverlapSq d
    rw [coord.sum_comp (fun k => star (ψ p k) * ψ q k)]
    simp_rw [hpoint, ← Finset.mul_sum]
    have hshift2 :
        (∑ k : G, β b (k + p.1) * (star (w (k + p.1)) * w ((k + p.1) + a))) =
          ∑ j : G, β b j * (star (w j) * w (j + a)) :=
      Fintype.sum_equiv (Equiv.addRight p.1) _ _ (fun _ => rfl)
    rw [hshift2, Complex.normSq_mul, Complex.normSq_div, hβ_norm b (-p.1),
      Complex.normSq_ofReal, hw_overlap a b hab]
    field_simp [hR.ne']

lemma stdAddChar_normSq {d : ℕ} [NeZero d] (x : ZMod d) :
    Complex.normSq (ZMod.stdAddChar x) = 1 :=
  Circle.normSq_coe (ZMod.toCircle x)

lemma stdAddChar_star {d : ℕ} [NeZero d] (x : ZMod d) :
    star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [AddChar.map_neg_eq_inv]
  exact (Circle.coe_inv_eq_conj (ZMod.toCircle x)).symm

lemma stdAddChar_zmod2 (x : ZMod 2) :
    (ZMod.stdAddChar x : ℂ) = if x = 0 then 1 else -1 := by
  fin_cases x
  · change (ZMod.stdAddChar (0 : ZMod 2) : ℂ) = if (0 : ZMod 2) = 0 then 1 else -1
    simp
  · change (ZMod.stdAddChar (1 : ZMod 2) : ℂ) = if (1 : ZMod 2) = 0 then 1 else -1
    have hz2 : (ZMod.stdAddChar (1 : ZMod 2) : ℂ) ^ 2 = 1 := by
      rw [sq, ← AddChar.map_add_eq_mul]
      change (ZMod.stdAddChar (0 : ZMod 2) : ℂ) = 1
      exact AddChar.map_zero_eq_one _
    have hzne : (ZMod.stdAddChar (1 : ZMod 2) : ℂ) ≠ 1 := by
      intro h
      have h0 : ZMod.stdAddChar (1 : ZMod 2) = ZMod.stdAddChar (0 : ZMod 2) := by
        simpa using h
      exact one_ne_zero (ZMod.injective_stdAddChar h0)
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    rcases sq_eq_one_iff.mp hz2 with h | h
    · exact absurd h hzne
    · rw [if_neg h10, h]

/-- Multi-qubit Pauli group-covariance theorem on `Fin n → ZMod 2`: a single fiducial vector
`w : (Fin n → ZMod 2) → ℂ` whose signed-permutation autocorrelations all have squared modulus
`R ^ 2 * sicOverlapSq (2 ^ n)` yields `HasSICPOVM (2 ^ n)`. By Godsil–Roy (2009), this occurs
precisely for `n = 1` (`d = 2`, tetrahedral SIC) and `n = 3` (`d = 8`, Hoggar's lines). -/
theorem hasSICPOVM_of_pauli_fiducial (n : ℕ)
    (w : (Fin n → ZMod 2) → ℂ) (R : ℝ) (hR : 0 < R)
    (hw_norm : ∑ k : Fin n → ZMod 2, Complex.normSq (w k) = R)
    (hw_overlap : ∀ a b : Fin n → ZMod 2, (a, b) ≠ (0, 0) →
      Complex.normSq (∑ j : Fin n → ZMod 2,
        (if (∑ r : Fin n, b r * j r) = 0 then (1 : ℂ) else -1) *
          (star (w j) * w (j + a))) = R ^ 2 * sicOverlapSq (2 ^ n)) :
    HasSICPOVM (2 ^ n) := by
  refine hasSICPOVM_of_abelian_fiducial (G := Fin n → ZMod 2) (d := 2 ^ n)
    (by simp)
    (fun b k => if (∑ r : Fin n, b r * k r) = 0 then (1 : ℂ) else -1)
    ?_ ?_ ?_ w R hR hw_norm hw_overlap
  · intro b k
    rw [← stdAddChar_zmod2]
    exact stdAddChar_normSq _
  · intro b₁ b₂ k
    simp_rw [← stdAddChar_zmod2]
    rw [stdAddChar_star, ← AddChar.map_add_eq_mul]
    congr 1
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    simp only [Pi.sub_apply]
    ring
  · intro b x y
    simp_rw [← stdAddChar_zmod2]
    rw [← AddChar.map_add_eq_mul]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    simp only [Pi.add_apply]
    ring

/-- Single-qudit cyclic Weyl–Heisenberg covariance theorem on `ZMod d`. -/
theorem hasSICPOVM_of_zmod_fiducial (d : ℕ) [NeZero d]
    (w : ZMod d → ℂ) (R : ℝ) (hR : 0 < R)
    (hw_norm : ∑ k : ZMod d, Complex.normSq (w k) = R)
    (hw_overlap : ∀ a b : ZMod d, (a, b) ≠ (0, 0) →
      Complex.normSq (∑ j : ZMod d, ZMod.stdAddChar (b * j) * (star (w j) * w (j + a))) =
        R ^ 2 * sicOverlapSq d) :
    HasSICPOVM d := by
  refine hasSICPOVM_of_abelian_fiducial (G := ZMod d) (d := d)
    (ZMod.card d)
    (fun b k => ZMod.stdAddChar (b * k))
    (fun b k => stdAddChar_normSq (b * k))
    (fun b₁ b₂ k => by
      rw [stdAddChar_star, ← AddChar.map_add_eq_mul]
      congr 1
      ring)
    (fun b x y => by
      rw [mul_add, AddChar.map_add_eq_mul])
    w R hR hw_norm hw_overlap

end AbelianCovariance

section LowDimensions

lemma sum_fin1_zmod2 {M : Type*} [AddCommMonoid M] (f : (Fin 1 → ZMod 2) → M) :
    (∑ u : Fin 1 → ZMod 2, f u) = f (fun _ => 0) + f (fun _ => 1) := by
  let e : (Fin 1 → ZMod 2) ≃ ZMod 2 := Equiv.funUnique (Fin 1) (ZMod 2)
  rw [← e.symm.sum_comp f]
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
  have h0 : e.symm 0 = (fun _ => 0) := by ext i; fin_cases i; rfl
  have h1 : e.symm 1 = (fun _ => 1) := by ext i; fin_cases i; rfl
  rw [h0, h1]

/-- Unconditional proof of `HasSICPOVM 2` via `1`-qubit Pauli covariance (`n = 1`). -/
theorem hasSICPOVM_two_unconditional : HasSICPOVM 2 := by
  let s : ℝ := Real.sqrt 3
  have hs_sq : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  let c₀ : ℝ := Real.sqrt (3 + s)
  have hc₀_pos : 0 < c₀ := Real.sqrt_pos.mpr (by linarith)
  have hc₀_sq : c₀ ^ 2 = 3 + s := Real.sq_sqrt (by linarith)
  let c₁ : ℝ := s / c₀
  have hc₁_sq : 2 * c₁ ^ 2 = 3 - s := by
    dsimp [c₁]
    field_simp [hc₀_pos.ne']
    nlinarith [hs_sq, hc₀_sq]
  have hc₀₁ : c₀ * c₁ = s := mul_div_cancel₀ s hc₀_pos.ne'
  let w : (Fin 1 → ZMod 2) → ℂ :=
    fun u => if u 0 = 0 then (c₀ : ℂ) else (c₁ : ℂ) + (c₁ : ℂ) * Complex.I
  have hw0_norm : Complex.normSq (w (fun _ => 0)) = 3 + s := by
    simp only [w, ↓reduceIte, Complex.normSq_ofReal]
    nlinarith [hc₀_sq]
  have hw1_norm : Complex.normSq (w (fun _ => 1)) = 3 - s := by
    have hre : ((c₁ : ℂ) + (c₁ : ℂ) * Complex.I).re = c₁ := by simp
    have him : ((c₁ : ℂ) + (c₁ : ℂ) * Complex.I).im = c₁ := by simp
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    simp only [w, h10, ↓reduceIte, Complex.normSq_apply, hre, him]
    nlinarith [hc₁_sq]
  have h2 : HasSICPOVM (2 ^ 1) := by
    refine hasSICPOVM_of_pauli_fiducial 1 w 6 (by norm_num) ?_ ?_
    · rw [sum_fin1_zmod2, hw0_norm, hw1_norm]
      ring
    · intro a b hab
      have htarget : (6 : ℝ) ^ 2 * sicOverlapSq (2 ^ 1) = 12 := by
        simp [sicOverlapSq]
        norm_num
      rw [htarget, sum_fin1_zmod2]
      have hz2_dichot : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      have ha_cases : a = (fun _ => 0) ∨ a = (fun _ => 1) := by
        rcases hz2_dichot (a 0) with h | h
        · left; ext i; fin_cases i; exact h
        · right; ext i; fin_cases i; exact h
      have hb_cases : b = (fun _ => 0) ∨ b = (fun _ => 1) := by
        rcases hz2_dichot (b 0) with h | h
        · left; ext i; fin_cases i; exact h
        · right; ext i; fin_cases i; exact h
      have hstar_self : ∀ z : ℂ, star z * z = (Complex.normSq z : ℂ) := fun z => by
        rw [Complex.star_def, mul_comm, Complex.mul_conj]
      rcases ha_cases with rfl | rfl <;> rcases hb_cases with rfl | rfl
      · exact absurd rfl hab
      · have h0 : ((fun _ : Fin 1 => (0 : ZMod 2)) + (fun _ => 0)) = (fun _ => 0) := by
          ext; simp
        have h1 : ((fun _ : Fin 1 => (1 : ZMod 2)) + (fun _ => 0)) = (fun _ => 1) := by
          ext; simp
        simp only [Fin.sum_univ_one, mul_zero, mul_one, ↓reduceIte,
          (by decide : (1 : ZMod 2) ≠ 0), h0, h1, one_mul, neg_one_mul,
          hstar_self, hw0_norm, hw1_norm]
        have hval : (((3 + s : ℝ) : ℂ) + -((3 - s : ℝ) : ℂ)) = ((2 * s : ℝ) : ℂ) := by
          push_cast; ring
        rw [hval, Complex.normSq_ofReal]
        nlinarith [hs_sq]
      · have h01 : ((fun _ : Fin 1 => (0 : ZMod 2)) + (fun _ => 1)) = (fun _ => 1) := by
          ext; simp
        have h11 : ((fun _ : Fin 1 => (1 : ZMod 2)) + (fun _ => 1)) = (fun _ => 0) := by
          ext i; fin_cases i; decide
        simp only [Fin.sum_univ_one, zero_mul, ↓reduceIte, h01, h11, one_mul]
        have hcross : star (w (fun _ => 0)) * w (fun _ => 1) +
            star (w (fun _ => 1)) * w (fun _ => 0) = ((2 * (c₀ * c₁) : ℝ) : ℂ) := by
          simp only [w, ↓reduceIte, (by decide : (1 : ZMod 2) ≠ 0),
            Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
          push_cast
          ring
        rw [hcross, hc₀₁, Complex.normSq_ofReal]
        nlinarith [hs_sq]
      · have h01 : ((fun _ : Fin 1 => (0 : ZMod 2)) + (fun _ => 1)) = (fun _ => 1) := by
          ext; simp
        have h11 : ((fun _ : Fin 1 => (1 : ZMod 2)) + (fun _ => 1)) = (fun _ => 0) := by
          ext i; fin_cases i; decide
        simp only [Fin.sum_univ_one, mul_zero, mul_one, ↓reduceIte,
          (by decide : (1 : ZMod 2) ≠ 0), h01, h11, one_mul, neg_one_mul]
        have hcross : star (w (fun _ => 0)) * w (fun _ => 1) +
            -(star (w (fun _ => 1)) * w (fun _ => 0)) =
              ((2 * (c₀ * c₁) : ℝ) : ℂ) * Complex.I := by
          simp only [w, ↓reduceIte, (by decide : (1 : ZMod 2) ≠ 0),
            Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
          push_cast
          ring
        rw [hcross, hc₀₁, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_I, mul_one]
        nlinarith [hs_sq]
  simpa using h2

lemma sum_zmod3 {M : Type*} [AddCommMonoid M] (f : ZMod 3 → M) :
    (∑ x : ZMod 3, f x) = f 0 + f 1 + f 2 := by
  have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_pair (by decide), add_assoc]

lemma stdAddChar_zmod3_sum {b : ZMod 3} (hb : b ≠ 0) :
    (ZMod.stdAddChar (b * 1) : ℂ) + ZMod.stdAddChar (b * 2) = -1 := by
  set z : ℂ := ZMod.stdAddChar b
  have hz2 : (ZMod.stdAddChar (b * 2) : ℂ) = z ^ 2 := by
    have h2 : b * 2 = b + b := by ring
    rw [h2, AddChar.map_add_eq_mul, sq]
  have hz3 : z ^ 3 = 1 := by
    have h3 : b + b + b = 0 := by
      fin_cases b
      · exact absurd rfl hb
      · decide
      · decide
    calc
      z ^ 3 = ZMod.stdAddChar b * ZMod.stdAddChar b * ZMod.stdAddChar b := by
        dsimp [z]; ring
      _ = ZMod.stdAddChar (b + b + b) := by
        rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      _ = 1 := by
        rw [h3, AddChar.map_zero_eq_one]
  have hzne : z - 1 ≠ 0 := by
    intro h
    have h0 : ZMod.stdAddChar b = ZMod.stdAddChar (0 : ZMod 3) := by
      simpa [z] using sub_eq_zero.mp h
    exact hb (ZMod.injective_stdAddChar h0)
  have hfac : (z - 1) * (1 + z + z ^ 2) = 0 := by
    calc
      (z - 1) * (1 + z + z ^ 2) = z ^ 3 - 1 := by ring
      _ = 0 := by rw [hz3, sub_self]
  have hsum : 1 + z + z ^ 2 = 0 := (mul_eq_zero.mp hfac).resolve_left hzne
  rw [mul_one, hz2]
  dsimp [z] at hsum ⊢
  linear_combination hsum

/-- Unconditional proof of `HasSICPOVM 3` (the Hesse SIC) via cyclic `ZMod 3` covariance with
the rational fiducial `w = (0, 1, -1)`. -/
theorem hasSICPOVM_three_unconditional : HasSICPOVM 3 := by
  let w : ZMod 3 → ℂ := fun k => if k = 0 then 0 else if k = 1 then 1 else -1
  have hw0 : w 0 = 0 := rfl
  have hw1 : w 1 = 1 := rfl
  have hw2 : w 2 = -1 := rfl
  refine hasSICPOVM_of_zmod_fiducial 3 w 2 (by norm_num) ?_ ?_
  · rw [sum_zmod3, hw0, hw1, hw2]
    norm_num
  · intro a b hab
    have htarget : (2 : ℝ) ^ 2 * sicOverlapSq 3 = 1 := by
      simp [sicOverlapSq]
      norm_num
    rw [htarget]
    fin_cases a
    · have hb : b ≠ 0 := fun hb0 => hab (Prod.ext rfl hb0)
      rw [sum_zmod3]
      change Complex.normSq
        (ZMod.stdAddChar (b * 0) * (star (w 0) * w 0) +
         ZMod.stdAddChar (b * 1) * (star (w 1) * w 1) +
         ZMod.stdAddChar (b * 2) * (star (w 2) * w 2)) = 1
      rw [hw0, hw1, hw2]
      have hring : ZMod.stdAddChar (b * 0) * (star (0 : ℂ) * 0) +
          ZMod.stdAddChar (b * 1) * (star (1 : ℂ) * 1) +
          ZMod.stdAddChar (b * 2) * (star (-1 : ℂ) * -1) =
          (ZMod.stdAddChar (b * 1) : ℂ) + ZMod.stdAddChar (b * 2) := by
        simp
      rw [hring, stdAddChar_zmod3_sum hb]
      norm_num
    · rw [sum_zmod3]
      change Complex.normSq
        (ZMod.stdAddChar (b * 0) * (star (w 0) * w 1) +
         ZMod.stdAddChar (b * 1) * (star (w 1) * w 2) +
         ZMod.stdAddChar (b * 2) * (star (w 2) * w 0)) = 1
      rw [hw0, hw1, hw2]
      have hring : ZMod.stdAddChar (b * 0) * (star (0 : ℂ) * 1) +
          ZMod.stdAddChar (b * 1) * (star (1 : ℂ) * -1) +
          ZMod.stdAddChar (b * 2) * (star (-1 : ℂ) * 0) =
          -(ZMod.stdAddChar (b * 1) : ℂ) := by
        simp
      rw [hring, Complex.normSq_neg]
      exact stdAddChar_normSq (b * 1)
    · rw [sum_zmod3]
      change Complex.normSq
        (ZMod.stdAddChar (b * 0) * (star (w 0) * w 2) +
         ZMod.stdAddChar (b * 1) * (star (w 1) * w 0) +
         ZMod.stdAddChar (b * 2) * (star (w 2) * w 1)) = 1
      rw [hw0, hw1, hw2]
      have hring : ZMod.stdAddChar (b * 0) * (star (0 : ℂ) * -1) +
          ZMod.stdAddChar (b * 1) * (star (1 : ℂ) * 0) +
          ZMod.stdAddChar (b * 2) * (star (-1 : ℂ) * 1) =
          -(ZMod.stdAddChar (b * 2) : ℂ) := by
        simp
      rw [hring, Complex.normSq_neg]
      exact stdAddChar_normSq (b * 2)

end LowDimensions

theorem main : H1 → H2 → type_of% @OpenQuantumProblem23.sicPOVMs := by
  intro h1 h2 d hd
  rcases (show d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 8 ∨ (4 ≤ d ∧ d ≠ 8) by omega) with
    rfl | rfl | rfl | rfl | ⟨h4, h8⟩
  · exact hasSICPOVM_one
  · exact hasSICPOVM_two_unconditional
  · exact hasSICPOVM_three_unconditional
  · exact h1
  · exact h2 d h4 h8

end OMA.R_OpenQuantumProblem23_sicPOVMs_R2
