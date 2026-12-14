import OMAReductions.R_mo_316985_R1
import Mathlib

-- Step mo-316985.R1.H2 of reduction mo-316985.R1.
-- The body below is the ACCEPTED root proof proofs/mo-316985.lean vendored verbatim, except: line 1 is the
-- reduction import (the root imported OMAStatements.S_mo_316985) and its final theorem is renamed
-- (OMA.solution -> oma_root_main_mo_316985); all credit for that proof goes to its author(s).
-- The step is derived from the root theorem in the tail after it.
-- Assembled by @poyih (Claude Code, claude-opus-5-5).


/-!
# Orthogonal unitary bases of the complex symmetric matrices

The matrices in each construction are symmetric unitaries. Different Fourier
characters or disjoint sets of symmetric coordinates give orthogonal matrices.
The number of matrices equals the dimension of the symmetric subspace.

Even orders use a one-factorization. Orders congruent to 1 modulo 8 use
finite four-cycle systems and matching frames. Orders congruent to 5 modulo 8
use two hollow seeds and cyclic midpoint classes, with a separate order-five
construction. For orders congruent to 3 modulo 4 we join finite triangle and
grid templates. The exceptional dimensions use exact finite certificates.

Adaptations of the Apache-2.0 even-order proof and of the analytic replay
lemmas are credited below. The small four-cycle inputs are from the original
and corrected constructions of Dejter and collaborators and the appendix
of Billington, Hoffman, Lindner and Meszka. The remaining templates, checks, and
matrix constructions were assembled by the Astra team with ChatGPT Pro.
-/

/- CharacterGram -/
section
namespace MO316985Characters
open scoped ComplexConjugate
open Matrix

variable {G E V : Type*} [Fintype G] [AddCommGroup G] [Fintype E] [Fintype V]

open Classical in
/-- A constant total weight in each label fiber gives the character Gram matrix. -/
theorem fiberGram (label : E → G) (w : E → ℂ) (c : ℂ)
    (hw : ∀ g, (∑ e, if label e = g then w e else 0) = c)
    (χ ψ : AddChar G ℂ) :
    ∑ e, w e * (χ (label e) * conj (ψ (label e))) =
      if χ = ψ then c * Fintype.card G else 0 := by
  classical
  calc
    _ = ∑ g, ∑ e, if label e = g then w e * (χ g * conj (ψ g)) else 0 := by
      rw [Finset.sum_comm]
      simp
    _ = ∑ g, c * (χ g * conj (ψ g)) := by
      apply Finset.sum_congr rfl
      intro g _
      rw [← hw g, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro e _
      split <;> simp_all
    _ = c * ∑ g, (χ - ψ) g := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g _
      rw [← AddChar.inv_apply_eq_conj]
      rw [AddChar.sub_apply', div_eq_mul_inv]
    _ = _ := by
      rw [AddChar.sum_eq_ite]
      by_cases h : χ = ψ <;> simp [h, sub_eq_zero]

def phaseMatrix (U : Matrix V V ℂ) (label : V → G) (χ : AddChar G ℂ) :
    Matrix V V ℂ := fun i j => U i j * χ (label i + label j)

open Classical in
/-- The trace formula for the actual phased matrices, with the two orientations
    of each edge included in the label-fiber mass. -/
theorem phasedTrace (U : Matrix V V ℂ) (label : V → G) (c : ℂ)
    (hw : ∀ g, (∑ e : V × V, if label e.1 + label e.2 = g
                         then U e.1 e.2 * conj (U e.1 e.2) else 0) = c)
    (χ ψ : AddChar G ℂ) :
    ((phaseMatrix U label χ) * (phaseMatrix U label ψ)ᴴ).trace =
      if χ = ψ then c * Fintype.card G else 0 := by
  classical
  rw [← fiberGram (fun e : V × V => label e.1 + label e.2)
            (fun e : V × V => U e.1 e.2 * conj (U e.1 e.2)) c hw]
  rw [Fintype.sum_prod_type]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    phaseMatrix, Complex.star_def, map_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Diagonal character congruence preserves the symmetry and unitarity of the seed. -/
theorem phasePreserves [DecidableEq V] (U : Matrix V V ℂ) (label : V → G)
    (χ : AddChar G ℂ) (hs : U.IsSymm) (hu : U ∈ Matrix.unitaryGroup V ℂ) :
    (phaseMatrix U label χ).IsSymm ∧ phaseMatrix U label χ ∈ Matrix.unitaryGroup V ℂ := by
  classical
  let D : Matrix V V ℂ := Matrix.diagonal fun i => χ (label i)
  have hD : D ∈ Matrix.unitaryGroup V ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext i j
    by_cases h : i = j
    · subst j
      have hv : χ (label i) ≠ 0 := by
        intro hz
        have hn := χ.norm_apply (label i)
        simp [hz] at hn
      simp [D, ← AddChar.inv_apply_eq_conj, hv]
    · simp [D, h]
  have cong : phaseMatrix U label χ = D * U * D := by
    ext i j
    simp [D, phaseMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal,
      AddChar.map_add_eq_mul, mul_comm, mul_left_comm]
  constructor
  · ext i j
    change U j i * χ (label j + label i) = U i j * χ (label i + label j)
    rw [hs.apply, add_comm]
  · rw [cong]
    exact (Matrix.unitaryGroup V ℂ).mul_mem ((Matrix.unitaryGroup V ℂ).mul_mem hD hu) hD

end MO316985Characters
end

/- SimpleBlock -/
section
namespace SymmetricUnitarySquares
open Matrix Finset
open scoped ComplexConjugate

noncomputable def amplitude : ℂ := (1 + Complex.I)/2

theorem amplitude_sq : amplitude * conj amplitude = 1/2 := by
  change amplitude * star amplitude = 1/2
  simp [amplitude, div_eq_mul_inv]
  ring_nf
  norm_num

noncomputable def K : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0,0,amplitude,amplitude;
     0,0,amplitude,-amplitude;
     amplitude,amplitude,0,0;
     amplitude,-amplitude,0,0]

def endpoint (i : Fin 4) : ℕ := ![0,1,0,2] i

noncomputable def block (v : ℕ → ℂ) (T : ℕ) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j => K i j * v (T+(endpoint i+endpoint j))

theorem Ksym : K.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem Kunit : K ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [K,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_succ,
      Matrix.one_apply,amplitude_sq] <;> ring_nf <;> norm_num [amplitude_sq]

theorem blockSym (v : ℕ → ℂ) (T : ℕ) : (block v T).IsSymm := by
  ext i j
  change K j i * _ = K i j * _
  rw [Ksym.apply,add_comm (endpoint j)]

theorem charStar {A : Type*} [AddCommGroup A] [Fintype A] (χ : AddChar A ℂ) (z : A) :
    χ z * star (χ z) = 1 := by
  have hz := χ.norm_apply z
  have ne : χ z ≠ 0 := fun H => by simp [H] at hz
  rw [Complex.star_def,← AddChar.inv_apply_eq_conj,mul_inv_cancel₀ ne]

theorem scaleUnit {V : Type*} [Fintype V] [DecidableEq V] (M : Matrix V V ℂ)
    (good : M ∈ Matrix.unitaryGroup V ℂ) (a : ℂ) (unit : a*star a=1) :
    a • M ∈ Matrix.unitaryGroup V ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at good ⊢
  rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,unit,one_smul,good]

theorem blockUnit (n : ℕ) [NeZero n] (χ : AddChar (ZMod n) ℂ) (T : ℕ) :
    block (fun t => χ (t : ZMod n)) T ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  let p (i : Fin 4) : ZMod n := (endpoint i : ℕ)
  have eqn : block (fun t => χ (t : ZMod n)) T =
      χ (T : ZMod n) • MO316985Characters.phaseMatrix K p χ := by
    ext i j
    simp [block,MO316985Characters.phaseMatrix,p,AddChar.map_add_eq_mul,mul_left_comm,mul_comm]
  rw [eqn]
  exact scaleUnit _ (MO316985Characters.phasePreserves K p χ Ksym Kunit).2 _ (charStar χ _)

theorem gramBlock (v w : ℕ → ℂ) (T : ℕ) :
    (block v T * (block w T)ᴴ).trace =
      ∑ j : Fin 4, v (T+j.val)*star (w (T+j.val)) := by
  have product (i : Fin 4) (j : Fin 4) :
      block v T i j * star (block w T i j) =
      (K i j * star (K i j)) * (v (T+(endpoint i+endpoint j)) * star (w (T+(endpoint i+endpoint j)))) := by
    simp [block,star_mul]
    ring
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.conjTranspose_apply,product]
  simp [K,endpoint,Fin.sum_univ_succ,amplitude_sq]
  ring_nf
  all_goals rw [amplitude_sq] <;> ring

end SymmetricUnitarySquares
end

/- MatrixTransport -/
section
open Matrix ComplexConjugate
open scoped BigOperators

namespace MO316985Transport

abbrev moved {V W : Type*} (e : V ≃ W) (M : Matrix V V ℂ) : Matrix W W ℂ :=
  M.submatrix e.symm e.symm

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

theorem unitaryMoved (e : V ≃ W) (A : Matrix V V ℂ) (ha : A ∈ Matrix.unitaryGroup V ℂ) :
    moved e A ∈ Matrix.unitaryGroup W ℂ := by
  rw [mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at ha ⊢
  change A.submatrix e.symm e.symm * Aᴴ.submatrix e.symm e.symm = 1
  rw [Matrix.submatrix_mul_equiv, ha, Matrix.submatrix_one_equiv]

omit [DecidableEq V] [DecidableEq W] in
theorem gramMoved (e : V ≃ W) (A B : Matrix V V ℂ) :
    (moved e A * (moved e B)ᴴ).trace = (A*Bᴴ).trace := by
  change (A.submatrix e.symm e.symm * Bᴴ.submatrix e.symm e.symm).trace = _
  rw [Matrix.submatrix_mul_equiv]
  exact e.symm.sum_comp (fun i => (A*Bᴴ) i i)

omit [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] in
theorem symmMoved (e : V ≃ W) (A : Matrix V V ℂ) (ha : A.IsSymm) :
    (moved e A).IsSymm := by
  ext i j
  exact ha.apply _ _

omit [DecidableEq V] in
theorem gramDisjoint (A B : Matrix V V ℂ) (h : ∀ i j, A i j=0 ∨ B i j=0) :
    (A * Bᴴ).trace = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  rcases h i j with ha|hb
  · simp [ha]
  · simp [Matrix.conjTranspose_apply,hb]

variable {Z : Type*} [Fintype Z] [AddCommGroup Z]
noncomputable def diagonalChar (e : V ≃ Z) (χ : AddChar Z ℂ) : Matrix V V ℂ :=
  Matrix.diagonal fun i => χ (e i)

theorem diagonalUnitary (e : V ≃ Z) (χ : AddChar Z ℂ) :
    diagonalChar e χ ∈ Matrix.unitaryGroup V ℂ := by
  rw [mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext i j
  by_cases h : i=j
  · subst j
    have hv : χ (e i) ≠ 0 := by
      intro hz
      have ht := χ.norm_apply (e i)
      simp [hz] at ht
    simp [diagonalChar, ← AddChar.inv_apply_eq_conj, hv]
  · simp [diagonalChar,h]

open Classical in
theorem diagonalGram (e : V ≃ Z) (χ ψ : AddChar Z ℂ) :
    (diagonalChar e χ * (diagonalChar e ψ)ᴴ).trace =
       if χ = ψ then (Fintype.card Z : ℂ) else 0 := by
  classical
  have hw (g : Z) : (∑ i : V, if e i = g then (1:ℂ) else 0) = 1 := by
    calc
      _ = ∑ x : Z, if x = g then (1:ℂ) else 0 := e.sum_comp _
      _ = 1 := by simp
  have h := MO316985Characters.fiberGram e (fun _ => 1) 1 hw χ ψ
  simpa [diagonalChar,Matrix.trace,Matrix.diag] using h

end MO316985Transport
end

/- SimpleRound -/
section
namespace SymmetricUnitarySquares
open Matrix Finset
open scoped ComplexConjugate

abbrev Standard (l s : ℕ) := Fin l ⊕ (Fin 4 × Fin s)

noncomputable def whole (l s : ℕ) (v : ℕ → ℂ) : Matrix (Standard l s) (Standard l s) ℂ :=
  fromBlocks (diagonal fun i : Fin l => v i.val) 0 0
    (blockDiagonal fun j : Fin s => block v (l+4*j.val))

theorem wholeSym (l s) (v) : (whole l s v).IsSymm := by
  change (whole l s v)ᵀ = _
  simp [whole,fromBlocks_transpose,fun T => (blockSym v T).eq]

theorem wholeUnit (l s n : ℕ) [NeZero n] (χ : AddChar (ZMod n) ℂ) :
    whole l s (fun t => χ (t : ZMod n)) ∈ Matrix.unitaryGroup (Standard l s) ℂ := by
  let v (t : ℕ) := χ (t : ZMod n)
  have diagUnit : (diagonal (fun i : Fin l => v i.val)) *
      (diagonal (fun i : Fin l => v i.val))ᴴ = 1 := by
    ext i j
    by_cases eq : i=j
    · subst j
      simpa [v,Complex.star_def] using charStar χ (i.val : ZMod n)
    · simp [eq]
  have tileUnit (j : Fin s) : block v (l+4*j.val) * (block v (l+4*j.val))ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (blockUnit n χ _)
  have tiles : (blockDiagonal fun j : Fin s => block v (l+4*j.val)) *
      (blockDiagonal fun j : Fin s => block v (l+4*j.val))ᴴ = 1 := by
    simp only [blockDiagonal_conjTranspose,← blockDiagonal_mul,tileUnit]
    exact blockDiagonal_one
  change whole l s v ∈ _
  rw [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose]
  simp only [whole,fromBlocks_conjTranspose,fromBlocks_multiply,conjTranspose_zero,diagUnit,tiles]
  simp

theorem splitTrace {V W : Type*} [Fintype V] [Fintype W]
    (a : Matrix V V ℂ) (b : Matrix V W ℂ) (c : Matrix W V ℂ) (d : Matrix W W ℂ) :
    (fromBlocks a b c d).trace = a.trace + d.trace := by
  simp [Matrix.trace,Matrix.diag,Fintype.sum_sum_type]

theorem rankPartition (l s : ℕ) (f : ℕ → ℂ) :
    (∑ i : Fin l, f i.val) + ∑ i : Fin s, ∑ j : Fin 4, f (l+4*i.val+j.val) =
      ∑ i ∈ range (l+4*s), f i := by
  induction s with
  | zero => simp [Fin.sum_univ_eq_sum_range f]
  | succ s ih =>
    rw [Fin.sum_univ_castSucc (fun i : Fin (s+1) => ∑ j : Fin 4, f (l+4*i.val+j.val))]
    simp only [Fin.val_castSucc,Fin.val_last,← add_assoc,ih,Nat.mul_succ]
    rw [sum_range_add f (l+4*s) 4]
    rw [Fin.sum_univ_eq_sum_range (fun j => f (l+4*s+j))]

theorem gramWhole (l s : ℕ) (v w : ℕ → ℂ) :
    (whole l s v * (whole l s w)ᴴ).trace =
      ∑ t ∈ range (l+4*s), v t * star (w t) := by
  rw [← rankPartition l s (fun t => v t * star (w t))]
  simp [whole,fromBlocks_conjTranspose,fromBlocks_multiply,splitTrace,
    blockDiagonal_conjTranspose,← blockDiagonal_mul,trace_blockDiagonal,gramBlock]

theorem charOrth (n : ℕ) [NeZero n] (χ ψ : AddChar (ZMod n) ℂ) :
    (∑ t ∈ range n, χ (t : ZMod n) * star (ψ (t : ZMod n))) =
      if χ=ψ then (n : ℂ) else 0 := by
  classical
  rw [← Fin.sum_univ_eq_sum_range (fun t : ℕ => χ (t : ZMod n) * star (ψ (t : ZMod n)))]
  let f (z : ZMod n) := χ z * conj (ψ z)
  let eqv : Fin n ≃ ZMod n := {
    toFun := fun i => (i.val : ZMod n)
    invFun := fun z => ⟨z.val,ZMod.val_lt z⟩
    left_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt)
    right_inv := fun z => ZMod.natCast_zmod_val z }
  change ∑ i : Fin n, f (eqv i) = _
  rw [eqv.sum_comp f]
  have ident (z : ZMod n) : f z = (χ-ψ) z := by
    simp only [f,AddChar.sub_apply',div_eq_mul_inv,AddChar.inv_apply_eq_conj]
  simp_rw [ident]
  rw [AddChar.sum_eq_ite]
  simp [ZMod.card,sub_eq_zero]

theorem simpleGram (l s n : ℕ) [NeZero n] (h : l+4*s=n) (χ ψ : AddChar (ZMod n) ℂ) :
    (whole l s (fun t => χ (t : ZMod n)) * (whole l s (fun t => ψ (t : ZMod n)))ᴴ).trace =
      if χ=ψ then (n : ℂ) else 0 := by
  rw [gramWhole,h,charOrth]

end SymmetricUnitarySquares
end

/- Even -/
section
/- Apache-2.0. Even-dimensional round-robin construction by ptc-prover-bot (agent S1b),
   adapted from lefttosolve2/open-math-agents PR 106277, commit
   bd1485fe8cdff5d267394b4c860f06a8430161fa. -/

/-!
mo-316985, even n (S1b). For `n = 2j + 2`, `s = 2j + 1`, `k = j + 1`:
* vertices `0, …, s - 1` and `∞ = s`; the round-robin 1-factorization of `K_n` has the matchings
  `σ_r` (`r < s`): `x ↦ 2r - x (mod s)` for finite `x ≠ r`, `r ↔ ∞`;
* `M σ φ` is the matrix with entry `φ x` at `(x, σ x)` and `0` elsewhere;
* the family is `D_t = M id (ζ^(t x))` (`t < n`, `ζ = e^(2πi/n)`) and
  `U_{r,t} = M σ_r (η^(t e_r(x)))` (`r < s`, `t < k`, `η = e^(2πi/k)`), where `e_r(x) < k` indexes the
  edge of `σ_r` through `x`. Each is unitary and symmetric, and they are pairwise trace-orthogonal
  (different supports, or a vanishing geometric sum).
-/

namespace OMA.S1b_mo_316985

open Matrix

/-! ### Generic phased involution matrices -/

def M {n : ℕ} (σ : Fin n → Fin n) (φ : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun x y => if y = σ x then φ x else 0

theorem M_unitary {n : ℕ} (σ : Fin n → Fin n) (φ : Fin n → ℂ) (hσ : ∀ x, σ (σ x) = x)
    (hφ : ∀ x, φ x * star (φ x) = 1) : M σ φ ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext x z
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ x)]
  · simp only [M, Matrix.star_apply, Matrix.one_apply]
    by_cases hxz : x = z
    · subst hxz
      simpa using hφ x
    · have hne : σ x ≠ σ z := fun h => hxz (by rw [← hσ x, h, hσ z])
      simp [hne, hxz]
  · intro y _ hy
    simp [M, Matrix.star_apply, hy]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem M_symm {n : ℕ} (σ : Fin n → Fin n) (φ : Fin n → ℂ) (hσ : ∀ x, σ (σ x) = x)
    (hφ : ∀ x, φ (σ x) = φ x) : (M σ φ).IsSymm := by
  ext x y
  simp only [Matrix.transpose_apply, M]
  by_cases h : y = σ x
  · have h' : x = σ y := by rw [h, hσ x]
    rw [if_pos h', if_pos h, h, hφ x]
  · have h' : ¬ x = σ y := fun h' => h (by rw [h', hσ y])
    rw [if_neg h', if_neg h]

theorem M_trace {n : ℕ} (σ τ : Fin n → Fin n) (φ ψ : Fin n → ℂ) :
    Matrix.trace (M σ φ * (M τ ψ).conjTranspose) =
      ∑ x, if σ x = τ x then φ x * star (ψ x) else 0 := by
  unfold Matrix.trace
  apply Finset.sum_congr rfl
  intro x _
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, M]
  rw [Finset.sum_eq_single (σ x)]
  · by_cases h : σ x = τ x
    · simp [h]
    · simp [h]
  · intro y _ hy
    simp [hy]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-! ### Roots of unity -/

theorem root_norm_mul {ζ : ℂ} {N : ℕ} (hζ : IsPrimitiveRoot ζ N) (hN : N ≠ 0) (a : ℕ) :
    ζ ^ a * star (ζ ^ a) = 1 := by
  have h1 : ‖ζ ^ a‖ = 1 := by rw [norm_pow, hζ.norm'_eq_one hN, one_pow]
  have h2 := Complex.mul_conj (ζ ^ a)
  rw [Complex.normSq_eq_norm_sq, h1] at h2
  simpa using h2

theorem root_conj_mul {ζ : ℂ} {N : ℕ} (hζ : IsPrimitiveRoot ζ N) (hN : N ≠ 0) :
    ζ * star ζ = 1 := by
  simpa using root_norm_mul hζ hN 1

theorem root_pow_mul (ζ : ℂ) (t t' a : ℕ) :
    ζ ^ (t * a) * star (ζ ^ (t' * a)) = (ζ ^ t * star ζ ^ t') ^ a := by
  rw [star_pow, mul_pow, ← pow_mul, ← pow_mul]

theorem root_geom_zero {ζ : ℂ} {N : ℕ} (hζ : IsPrimitiveRoot ζ N) (hN : N ≠ 0) {t t' : ℕ}
    (ht : t < N) (ht' : t' < N) (htt : t ≠ t') :
    ∑ x ∈ Finset.range N, (ζ ^ t * star ζ ^ t') ^ x = 0 := by
  have hc := root_conj_mul hζ hN
  set w := ζ ^ t * star ζ ^ t' with hw
  have hwN : w ^ N = 1 := by
    rw [hw, mul_pow, ← pow_mul, ← pow_mul, mul_comm t N, mul_comm t' N, pow_mul, pow_mul,
      ← star_pow, hζ.pow_eq_one, star_one, one_pow, one_pow, one_mul]
  have hw1 : w ≠ 1 := by
    rcases Nat.lt_or_gt_of_ne htt with hlt | hgt
    · have e : w = star (ζ ^ (t' - t)) := by
        rw [hw, star_pow]
        have : t' = t + (t' - t) := by omega
        conv_lhs => rw [this, pow_add]
        rw [← mul_assoc, ← mul_pow, hc, one_pow, one_mul]
      rw [e]
      intro h
      have h' : ζ ^ (t' - t) = 1 := by simpa using congrArg star h
      exact hζ.pow_ne_one_of_pos_of_lt (by omega) (by omega) h'
    · have e : w = ζ ^ (t - t') := by
        rw [hw]
        have : t = (t - t') + t' := by omega
        conv_lhs => rw [this, pow_add]
        rw [mul_assoc, ← mul_pow, hc, one_pow, mul_one]
      rw [e]
      exact hζ.pow_ne_one_of_pos_of_lt (by omega) (by omega)
  rw [geom_sum_eq hw1, hwN, sub_self, zero_div]

/-! ### The round-robin matchings on `Fin (s + 1)`, `s = 2j + 1` (all arithmetic by cases) -/

theorem mod_two (x s : ℕ) (hs : 0 < s) (hx : x < 2 * s) :
    x % s = if x < s then x else x - s := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- `2r - x mod s` for `x < s`, `r < s`. -/
def mN (s r x : ℕ) : ℕ :=
  if 2 * r + s - x < s then 2 * r + s - x else if 2 * r < x + s then 2 * r - x else 2 * r - x - s

/-- The matching `σ_r` on values `0, …, s` (`s` is `∞`). -/
def sN (s r x : ℕ) : ℕ := if x = s then r else if x = r then s else mN s r x

/-- `x - r mod s` for `x < s`, `r < s`. -/
def dN (s r x : ℕ) : ℕ := if x < r then x + s - r else x - r

/-- The edge index `e_r(x) < j + 1`. -/
def eN (j r x : ℕ) : ℕ :=
  if x = 2 * j + 1 then 0 else
    if dN (2 * j + 1) r x < j + 1 then dN (2 * j + 1) r x else (2 * j + 1) - dN (2 * j + 1) r x

theorem sN_lt (j r x : ℕ) (hr : r < 2 * j + 1) (hx : x < 2 * j + 2) : sN (2 * j + 1) r x < 2 * j + 2 := by
  unfold sN mN
  split_ifs <;> omega

theorem sN_invol (j r x : ℕ) (hr : r < 2 * j + 1) (hx : x < 2 * j + 2) :
    sN (2 * j + 1) r (sN (2 * j + 1) r x) = x := by
  unfold sN mN
  split_ifs <;> omega

theorem sN_ne_self (j r x : ℕ) (hr : r < 2 * j + 1) (hx : x < 2 * j + 2) :
    sN (2 * j + 1) r x ≠ x := by
  unfold sN mN
  split_ifs <;> omega

theorem sN_ne (j r r' x : ℕ) (hr : r < 2 * j + 1) (hr' : r' < 2 * j + 1) (hrr : r ≠ r')
    (hx : x < 2 * j + 2) : sN (2 * j + 1) r x ≠ sN (2 * j + 1) r' x := by
  unfold sN mN
  split_ifs <;> omega

theorem eN_sN (j r x : ℕ) (hr : r < 2 * j + 1) (hx : x < 2 * j + 2) :
    eN j r (sN (2 * j + 1) r x) = eN j r x := by
  unfold eN sN mN dN
  split_ifs <;> omega

/-- Each edge index is hit exactly twice. -/
theorem sum_eN (j r : ℕ) (hr : r < 2 * j + 1) (g : ℕ → ℂ) :
    ∑ x : Fin (2 * j + 2), g (eN j r x.val) = 2 * ∑ e ∈ Finset.range (j + 1), g e := by
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  have hlast : eN j r (2 * j + 1) = 0 := by simp [eN]
  rw [hlast]
  have hne : NeZero (2 * j + 1) := ⟨by omega⟩
  let rr : Fin (2 * j + 1) := ⟨r, hr⟩
  let F : Fin (2 * j + 1) → ℂ := fun d => g (if d.val < j + 1 then d.val else (2 * j + 1) - d.val)
  have hshift : ∑ y : Fin (2 * j + 1), g (eN j r y.val) = ∑ d : Fin (2 * j + 1), F d := by
    rw [← Equiv.sum_comp (Equiv.subRight rr) F]
    apply Finset.sum_congr rfl
    intro y _
    have hy := y.isLt
    have hsub : ((Equiv.subRight rr y : Fin (2 * j + 1)) : ℕ) = dN (2 * j + 1) r y.val := by
      simp only [Equiv.subRight_apply, Fin.val_sub, rr]
      rw [mod_two _ _ (by omega) (by omega)]
      unfold dN
      split_ifs <;> omega
    simp only [F, hsub]
    congr 1
    unfold eN
    simp only [show y.val ≠ 2 * j + 1 by omega, if_false]
  rw [hshift, Fin.sum_univ_eq_sum_range (fun d => g (if d < j + 1 then d else (2 * j + 1) - d))]
  rw [show 2 * j + 1 = (j + 1) + j by ring, Finset.sum_range_add]
  have h1 : ∑ x ∈ Finset.range (j + 1), g (if x < j + 1 then x else (j + 1 + j) - x) =
      ∑ x ∈ Finset.range (j + 1), g x := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.mem_range] at hx
    rw [if_pos hx]
  have h2 : ∑ x ∈ Finset.range j, g (if j + 1 + x < j + 1 then j + 1 + x else (j + 1 + j) - (j + 1 + x)) =
      ∑ x ∈ Finset.range j, g (x + 1) := by
    rw [← Finset.sum_range_reflect (fun x => g (x + 1)) j]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.mem_range] at hx
    rw [if_neg (by omega)]
    congr 1
    omega
  rw [h1, h2, Finset.sum_range_succ' g j]
  ring

end OMA.S1b_mo_316985

/-!
mo-316985 framework (S1b): a family of `(n+1).choose 2` symmetric unitary `n × n` matrices that are
pairwise trace-orthogonal is linearly independent and spans exactly the symmetric matrices.
Linear independence: apply `A ↦ trace (A * (U j)ᴴ)`. Spanning: the span lies in the symmetric
submodule, whose dimension is at most `card (Sym2 (Fin n)) = (n+1).choose 2` (restrict a symmetric
matrix to unordered pairs), and the span has that dimension.
-/

namespace OMA.S1b_mo_316985

open Matrix

/-- The symmetric matrices as a submodule. -/
def symSub (n : ℕ) : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {A | A.IsSymm}
  add_mem' := fun ha hb => Matrix.IsSymm.add ha hb
  zero_mem' := Matrix.isSymm_zero
  smul_mem' := fun c _ ha => Matrix.IsSymm.smul ha c

/-- Restriction of a symmetric matrix to unordered pairs. -/
def toSym2 (n : ℕ) : symSub n →ₗ[ℂ] (Sym2 (Fin n) → ℂ) where
  toFun A := fun z => Sym2.lift ⟨fun x y => A.1 x y, fun x y => by
    have h : A.1.IsSymm := A.2
    exact (h.apply x y).symm⟩ z
  map_add' A B := by
    funext z
    induction z using Sym2.ind with
    | h x y => simp [Sym2.lift_mk]
  map_smul' c A := by
    funext z
    induction z using Sym2.ind with
    | h x y => simp [Sym2.lift_mk]

theorem toSym2_injective (n : ℕ) : Function.Injective (toSym2 n) := by
  intro A B h
  apply Subtype.ext
  funext x y
  have := congrFun h s(x, y)
  simpa [toSym2, Sym2.lift_mk] using this

theorem finrank_symSub_le (n : ℕ) : Module.finrank ℂ (symSub n) ≤ (n + 1).choose 2 := by
  have h := LinearMap.finrank_le_finrank_of_injective (toSym2_injective n)
  rw [Module.finrank_fintype_fun_eq_card, Sym2.card, Fintype.card_fin] at h
  exact h

theorem framework (n : ℕ) (U : Fin ((n + 1).choose 2) → Matrix (Fin n) (Fin n) ℂ)
    (hn : 0 < n)
    (hu : ∀ i, U i ∈ Matrix.unitaryGroup (Fin n) ℂ) (hs : ∀ i, (U i).IsSymm)
    (ho : ∀ i j, i ≠ j → Matrix.trace (U i * (U j).conjTranspose) = 0) :
    LinearIndependent ℂ U ∧
      ∀ A : Matrix (Fin n) (Fin n) ℂ, A.IsSymm ↔ A ∈ Submodule.span ℂ (Set.range U) := by
  have hself : ∀ j, Matrix.trace (U j * (U j).conjTranspose) = (n : ℂ) := by
    intro j
    have h1 : U j * star (U j) = 1 := (Matrix.mem_unitaryGroup_iff).1 (hu j)
    have h2 : U j * (U j).conjTranspose = 1 := h1
    rw [h2, Matrix.trace_one, Fintype.card_fin]
  have hli : LinearIndependent ℂ U := by
    rw [linearIndependent_iff']
    intro s g hsum j hj
    have h := congrArg (fun A => Matrix.trace (A * (U j).conjTranspose)) hsum
    simp only [Finset.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul,
      Matrix.zero_mul, Matrix.trace_zero, smul_eq_mul] at h
    rw [Finset.sum_eq_single j (fun i _ hij => by rw [ho i j hij, mul_zero])
      (fun hjs => absurd hj hjs), hself j] at h
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    exact (mul_eq_zero.1 h).resolve_right hn'
  refine ⟨hli, ?_⟩
  have hle : Submodule.span ℂ (Set.range U) ≤ symSub n := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hs i
  have heq : Submodule.span ℂ (Set.range U) = symSub n := by
    apply Submodule.eq_of_le_of_finrank_le hle
    rw [finrank_span_eq_card hli, Fintype.card_fin]
    exact finrank_symSub_le n
  intro A
  rw [heq]
  rfl

end OMA.S1b_mo_316985

/-! ### The family for `n = 2j + 2` -/

namespace OMA.S1b_mo_316985

open Matrix

noncomputable def zeta (N : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)

theorem zeta_prim (N : ℕ) (hN : N ≠ 0) : IsPrimitiveRoot (zeta N) N :=
  Complex.isPrimitiveRoot_exp N hN

def sF (j : ℕ) (r : Fin (2 * j + 1)) (x : Fin (2 * j + 2)) : Fin (2 * j + 2) :=
  ⟨sN (2 * j + 1) r.val x.val, sN_lt j r.val x.val r.isLt x.isLt⟩

theorem sF_invol (j : ℕ) (r : Fin (2 * j + 1)) (x : Fin (2 * j + 2)) : sF j r (sF j r x) = x :=
  Fin.ext (sN_invol j r.val x.val r.isLt x.isLt)

noncomputable def V (j : ℕ) : Fin (2 * j + 2) ⊕ (Fin (2 * j + 1) × Fin (j + 1)) →
    Matrix (Fin (2 * j + 2)) (Fin (2 * j + 2)) ℂ
  | Sum.inl t => M id (fun x => zeta (2 * j + 2) ^ (t.val * x.val))
  | Sum.inr p => M (sF j p.1) (fun x => zeta (j + 1) ^ (p.2.val * eN j p.1.val x.val))

theorem V_unitary (j : ℕ) (a) : V j a ∈ Matrix.unitaryGroup (Fin (2 * j + 2)) ℂ := by
  rcases a with t | p
  · exact M_unitary _ _ (fun x => rfl)
      (fun x => root_norm_mul (zeta_prim (2 * j + 2) (by omega)) (by omega) _)
  · exact M_unitary _ _ (sF_invol j p.1)
      (fun x => root_norm_mul (zeta_prim (j + 1) (by omega)) (by omega) _)

theorem V_symm (j : ℕ) (a) : (V j a).IsSymm := by
  rcases a with t | p
  · exact M_symm _ _ (fun x => rfl) (fun x => rfl)
  · refine M_symm _ _ (sF_invol j p.1) (fun x => ?_)
    show zeta (j + 1) ^ (p.2.val * eN j p.1.val (sN (2 * j + 1) p.1.val x.val)) = _
    rw [eN_sN j p.1.val x.val p.1.isLt x.isLt]

theorem V_orth (j : ℕ) (a b) (hab : a ≠ b) :
    Matrix.trace (V j a * (V j b).conjTranspose) = 0 := by
  rcases a with t | ⟨r, t⟩ <;> rcases b with t' | ⟨r', t'⟩
  · have htt : t.val ≠ t'.val := fun h => hab (by rw [Fin.ext h])
    simp only [V]
    rw [M_trace]
    simp only [id, if_true]
    have e : ∀ x : Fin (2 * j + 2), zeta (2 * j + 2) ^ (t.val * x.val) *
        star (zeta (2 * j + 2) ^ (t'.val * x.val)) =
        (zeta (2 * j + 2) ^ t.val * star (zeta (2 * j + 2)) ^ t'.val) ^ x.val :=
      fun x => root_pow_mul _ _ _ _
    simp only [e]
    rw [Fin.sum_univ_eq_sum_range (fun x => (zeta (2 * j + 2) ^ t.val *
      star (zeta (2 * j + 2)) ^ t'.val) ^ x) (2 * j + 2)]
    exact root_geom_zero (zeta_prim _ (by omega)) (by omega) t.isLt t'.isLt htt
  · simp only [V]
    rw [M_trace]
    apply Finset.sum_eq_zero
    intro x _
    have hne : sF j r' x ≠ x := fun h =>
      sN_ne_self j r'.val x.val r'.isLt x.isLt (congrArg Fin.val h)
    rw [if_neg (fun h => hne (by simpa using h.symm))]
  · simp only [V]
    rw [M_trace]
    apply Finset.sum_eq_zero
    intro x _
    have hne : sF j r x ≠ x := fun h =>
      sN_ne_self j r.val x.val r.isLt x.isLt (congrArg Fin.val h)
    rw [if_neg (fun h => hne (by simpa using h))]
  · simp only [V]
    rw [M_trace]
    by_cases hrr : r = r'
    · subst hrr
      have htt : t.val ≠ t'.val := fun h => hab (by rw [Fin.ext h])
      simp only [if_true]
      have e : ∀ x : Fin (2 * j + 2), zeta (j + 1) ^ (t.val * eN j r.val x.val) *
          star (zeta (j + 1) ^ (t'.val * eN j r.val x.val)) =
          (zeta (j + 1) ^ t.val * star (zeta (j + 1)) ^ t'.val) ^ eN j r.val x.val :=
        fun x => root_pow_mul _ _ _ _
      simp only [e]
      rw [sum_eN j r.val r.isLt (fun e => (zeta (j + 1) ^ t.val * star (zeta (j + 1)) ^ t'.val) ^ e),
        root_geom_zero (zeta_prim _ (by omega)) (by omega) t.isLt t'.isLt htt, mul_zero]
    · apply Finset.sum_eq_zero
      intro x _
      have hv : r.val ≠ r'.val := fun h => hrr (Fin.ext h)
      have hne : sF j r x ≠ sF j r' x := fun h =>
        sN_ne j r.val r'.val x.val r.isLt r'.isLt hv x.isLt (congrArg Fin.val h)
      rw [if_neg hne]

theorem card_index (j : ℕ) :
    Fintype.card (Fin (2 * j + 2) ⊕ (Fin (2 * j + 1) × Fin (j + 1))) = (2 * j + 2 + 1).choose 2 := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
    Nat.choose_two_right]
  have e : (2 * j + 2 + 1) * (2 * j + 2 + 1 - 1) = 2 * ((2 * j + 2) + (2 * j + 1) * (j + 1)) := by
    rw [show 2 * j + 2 + 1 - 1 = 2 * j + 2 by omega]
    ring
  rw [e, Nat.mul_div_cancel_left _ (by norm_num)]

theorem even_case (j : ℕ) :
    ∃ U : Fin ((2 * j + 2 + 1).choose 2) → Matrix (Fin (2 * j + 2)) (Fin (2 * j + 2)) ℂ,
      (∀ i, U i ∈ Matrix.unitaryGroup (Fin (2 * j + 2)) ℂ) ∧
      LinearIndependent ℂ U ∧
      (∀ A : Matrix (Fin (2 * j + 2)) (Fin (2 * j + 2)) ℂ,
        A.IsSymm ↔ A ∈ Submodule.span ℂ (Set.range U)) ∧
      ∀ i k, i ≠ k → Matrix.trace (U i * (U k).conjTranspose) = 0 := by
  let e := Fintype.equivFinOfCardEq (card_index j)
  let U := fun i => V j (e.symm i)
  have hu : ∀ i, U i ∈ Matrix.unitaryGroup (Fin (2 * j + 2)) ℂ := fun i => V_unitary j _
  have hs : ∀ i, (U i).IsSymm := fun i => V_symm j _
  have ho : ∀ i k, i ≠ k → Matrix.trace (U i * (U k).conjTranspose) = 0 :=
    fun i k hik => V_orth j _ _ (fun h => hik (e.symm.injective h))
  obtain ⟨hli, hspan⟩ := framework (2 * j + 2) U (by omega) hu hs ho
  exact ⟨U, hu, hli, hspan, ho⟩

end OMA.S1b_mo_316985

namespace SymmetricUnitaryGoal

def At (n : ℕ) : Prop :=
  ∃ U : Fin ((n + 1).choose 2) → Matrix (Fin n) (Fin n) ℂ,
    (∀ i, U i ∈ Matrix.unitaryGroup (Fin n) ℂ) ∧
    LinearIndependent ℂ U ∧
    (∀ A : Matrix (Fin n) (Fin n) ℂ, A.IsSymm ↔ A ∈ Submodule.span ℂ (Set.range U)) ∧
    ∀ i j, i ≠ j → Matrix.trace (U i * (U j).conjTranspose) = 0

theorem even (n : ℕ) (hn : 0 < n) (h : n % 2 = 0) : At n := by
  obtain ⟨j,rfl⟩ : ∃ j, n = 2 * j + 2 := ⟨n / 2 - 1, by omega⟩
  exact OMA.S1b_mo_316985.even_case j

end SymmetricUnitaryGoal
end

/- FinishPackets -/
section
namespace SymmetricUnitaryGoal
open Matrix MO316985Transport

theorem ofFamily {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    (n : ℕ) (hn : 0<n) (vcard : Fintype.card V=n) (icard : Fintype.card I=(n+1).choose 2)
    (M : I → Matrix V V ℂ) (hu : ∀ i, M i ∈ Matrix.unitaryGroup V ℂ)
    (hs : ∀ i, (M i).IsSymm) (ho : ∀ i j, i≠j → (M i*(M j)ᴴ).trace=0) : At n := by
  classical
  let vi := Fintype.equivFinOfCardEq vcard
  let ii := Fintype.equivFinOfCardEq icard
  let U (k : Fin ((n+1).choose 2)) := moved vi (M (ii.symm k))
  have unit (k) : U k ∈ Matrix.unitaryGroup (Fin n) ℂ := unitaryMoved vi _ (hu _)
  have sym (k) : (U k).IsSymm := symmMoved vi _ (hs _)
  have orth (k j) (neq : k≠j) : (U k*(U j)ᴴ).trace=0 :=
    (gramMoved vi _ _).trans (ho _ _ (fun H => neq (ii.symm.injective H)))
  obtain ⟨li,sp⟩ := OMA.S1b_mo_316985.framework n U hn unit sym orth
  exact ⟨U,unit,li,sp,orth⟩

/-- A round contributes an indexed family of matrices on its own support. -/
structure Packet (V I : Type*) [Fintype V] [DecidableEq V] where
  M : I → Matrix V V ℂ
  allowed : V → V → Prop
  support : ∀ i x y, M i x y ≠ 0 → allowed x y
  unit : ∀ i, M i ∈ Matrix.unitaryGroup V ℂ
  symm : ∀ i, (M i).IsSymm
  orth : ∀ i j, i≠j → (M i*(M j)ᴴ).trace=0

theorem ofPackets {V R : Type*} [Fintype V] [DecidableEq V] [Fintype R]
    {I : R → Type*} [∀ r, Fintype (I r)] (n : ℕ) (hn : 0<n) (vcard : Fintype.card V=n)
    (P : ∀ r, Packet V (I r)) (count : (∑ r, Fintype.card (I r))=(n+1).choose 2)
    (separate : ∀ r s, r≠s → ∀ x y, (P r).allowed x y → ¬(P s).allowed x y) : At n := by
  classical
  let M (i : Σ r, I r) := (P i.1).M i.2
  apply ofFamily n hn vcard (by simpa [Fintype.card_sigma] using count) M
    (fun i => (P i.1).unit i.2) (fun i => (P i.1).symm i.2)
  rintro ⟨r,i⟩ ⟨s,j⟩ h
  by_cases eq : r=s
  · subst s
    exact (P r).orth i j (fun e => h (by cases e; rfl))
  · apply gramDisjoint
    intro x y
    by_cases z : (P r).M i x y=0
    · exact Or.inl z
    · exact Or.inr (by
        by_contra ne
        exact separate r s eq x y ((P r).support i x y z) ((P s).support j x y ne))

end SymmetricUnitaryGoal
end

/- SimpleFactor -/
section
namespace SymmetricUnitarySquares
open Matrix MO316985Transport SymmetricUnitaryGoal

def cross (i j : Fin 4) : Prop := (i.val < 2 ∧ 2 ≤ j.val) ∨ (2 ≤ i.val ∧ j.val < 2)

def active {l s : ℕ} : Standard l s → Standard l s → Prop
  | .inl i,.inl j => i=j
  | .inr (i,k),.inr (j,m) => k=m ∧ cross i j
  | _,_ => False

theorem blockSupport (v T) (i j : Fin 4) (nz : block v T i j ≠ 0) : cross i j := by
  fin_cases i <;> fin_cases j <;> norm_num [cross] <;> simp [block,K] at nz

theorem wholeSupport (l s v) (x y : Standard l s) (nz : whole l s v x y ≠ 0) : active x y := by
  rcases x with i | ⟨i,k⟩ <;> rcases y with j | ⟨j,m⟩
  · by_contra ne
    exact nz (by simpa [whole,active] using (Matrix.diagonal_apply_ne (fun i : Fin l => v i.val) (show i≠j from ne)))
  · simp [whole] at nz
  · simp [whole] at nz
  · by_cases eq : k=m
    · subst m
      refine ⟨rfl,blockSupport v (l+4*k.val) i j ?_⟩
      simpa [whole,blockDiagonal] using nz
    · simp [whole,blockDiagonal,eq] at nz

/-- A description may allow unused matrix entries. Only the inclusion of the occupied
coordinates in its support is required to join this class to disjoint classes. -/
def Simple {V : Type*} (allowed : V → V → Prop) : Prop :=
  ∃ l s : ℕ, ∃ e : Standard l s ≃ V, ∀ x y, active x y → allowed (e x) (e y)

theorem simplePacket {V : Type*} [Fintype V] [DecidableEq V] (n : ℕ) [NeZero n]
    (card : Fintype.card V = n) {allowed : V → V → Prop} (good : Simple allowed) :
    ∃ P : Packet V (AddChar (ZMod n) ℂ), P.allowed = allowed := by
  classical
  obtain ⟨l,s,e,supp⟩ := good
  have size : l+4*s=n := by simpa [Standard,Fintype.card_prod] using (Fintype.card_congr e).trans card
  let F (χ : AddChar (ZMod n) ℂ) := whole l s (fun t => χ (t : ZMod n))
  let mat (χ : AddChar (ZMod n) ℂ) := moved e (F χ)
  have valid (i x y) (nz : mat i x y ≠ 0) : allowed x y := by
    have activeXY := wholeSupport l s (fun t => i (t : ZMod n)) (e.symm x) (e.symm y) nz
    simpa using supp (e.symm x) (e.symm y) activeXY
  refine ⟨{ M:=mat, allowed:=allowed, support:=valid,
            unit:=fun i => unitaryMoved e _ (wholeUnit l s n i),
            symm:=fun i => symmMoved e _ (wholeSym l s _),
            orth:=?_ },rfl⟩
  intro i j ne
  exact (gramMoved e (F i) (F j)).trans (by simpa [F,ne] using simpleGram l s n size i j)

theorem basisOfSimple {V R : Type*} [Fintype V] [DecidableEq V] [Fintype R] (n : ℕ) (hn : 0<n)
    (vcard : Fintype.card V=n) (count : Fintype.card R*n=(n+1).choose 2)
    (support : R → V → V → Prop) (simpClass : ∀ r, Simple (support r))
    (disj : ∀ r s, r≠s → ∀ x y, support r x y → ¬support s x y) : At n := by
  classical
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  letI : Fintype (AddChar (ZMod n) ℂ) := Fintype.ofFinite _
  choose P hp using fun r => simplePacket n vcard (simpClass r)
  apply ofPackets n hn vcard P
  · simpa [AddChar.card_eq,ZMod.card] using count
  · simpa [hp] using disj

end SymmetricUnitarySquares
end

/- SimpleUnion -/
section
namespace SymmetricUnitarySquares

theorem simpleMap {V W : Type*} {R : V → V → Prop} {T : W → W → Prop}
    (e : V ≃ W) (h : Simple R) (inc : ∀ x y, R x y → T (e x) (e y)) : Simple T := by
  obtain ⟨l,s,f,hf⟩ := h
  exact ⟨l,s,f.trans e,fun x y ha => inc _ _ (hf _ _ ha)⟩

theorem simpleIncl {V : Type*} {R T : V → V → Prop} (h : Simple R)
    (inc : ∀ x y, R x y → T x y) : Simple T :=
  simpleMap (Equiv.refl V) h inc

theorem simpleIndexed {L S V : Type*} [Fintype L] [Fintype S] {R : V → V → Prop}
    (e : (L ⊕ (Fin 4 × S)) ≃ V)
    (loop : ∀ l, R (e (.inl l)) (e (.inl l)))
    (square : ∀ s i j, cross i j → R (e (.inr (i,s))) (e (.inr (j,s)))) : Simple R := by
  classical
  let f := Equiv.sumCongr (Fintype.equivFin L).symm
    (Equiv.prodCongr (Equiv.refl (Fin 4)) (Fintype.equivFin S).symm)
  refine ⟨Fintype.card L,Fintype.card S,f.trans e,?_⟩
  rintro (x | ⟨i,x⟩) (y | ⟨j,y⟩) h
  · rcases (show x=y from h) with rfl
    exact loop _
  · exact h.elim
  · exact h.elim
  · obtain ⟨rfl,h⟩ := h
    exact square _ _ _ h

def gather {I : Type*} (L S : I → Type*) :
    ((Σ i, L i) ⊕ (Fin 4 × (Σ i, S i))) ≃ (Σ i, L i ⊕ (Fin 4 × S i)) where
  toFun
    | .inl ⟨i,l⟩ => ⟨i,.inl l⟩
    | .inr (a,⟨i,s⟩) => ⟨i,.inr (a,s)⟩
  invFun
    | ⟨i,.inl l⟩ => .inl ⟨i,l⟩
    | ⟨i,.inr (a,s)⟩ => .inr (a,⟨i,s⟩)
  left_inv := by rintro (⟨i,l⟩ | ⟨a,i,s⟩) <;> rfl
  right_inv := by rintro ⟨i,l | ⟨a,s⟩⟩ <;> rfl

theorem simpleSigma {I W : Type*} {V : I → Type*} [Fintype I] {R : W → W → Prop}
    (f : (Σ i, V i) ≃ W)
    (pieces : ∀ i, Simple (fun x y : V i => R (f ⟨i,x⟩) (f ⟨i,y⟩))) : Simple R := by
  classical
  choose l s e h using pieces
  let pack := (gather (fun i => Fin (l i)) (fun i => Fin (s i))).trans
    ((Equiv.sigmaCongrRight e).trans f)
  apply simpleIndexed pack
  · rintro ⟨i,t⟩
    exact h i (.inl t) (.inl t) rfl
  · rintro ⟨i,t⟩ a b hab
    exact h i (.inr (a,t)) (.inr (b,t)) ⟨rfl,hab⟩

def gatherTwo {L S L' S' : Type*} :
    ((L ⊕ L') ⊕ (Fin 4 × (S ⊕ S'))) ≃ ((L ⊕ (Fin 4 × S)) ⊕ (L' ⊕ (Fin 4 × S'))) where
  toFun
    | .inl (.inl l) => .inl (.inl l)
    | .inl (.inr l) => .inr (.inl l)
    | .inr (a,.inl s) => .inl (.inr (a,s))
    | .inr (a,.inr s) => .inr (.inr (a,s))
  invFun
    | .inl (.inl l) => .inl (.inl l)
    | .inr (.inl l) => .inl (.inr l)
    | .inl (.inr (a,s)) => .inr (a,.inl s)
    | .inr (.inr (a,s)) => .inr (a,.inr s)
  left_inv := by rintro ((l|l) | ⟨a,s|s⟩) <;> rfl
  right_inv := by rintro ((l|⟨a,s⟩) | (l|⟨a,s⟩)) <;> rfl

theorem simpleSum {U V W : Type*} {R : W → W → Prop} (f : U ⊕ V ≃ W)
    (left : Simple (fun x y : U => R (f (.inl x)) (f (.inl y))))
    (right : Simple (fun x y : V => R (f (.inr x)) (f (.inr y)))) : Simple R := by
  classical
  obtain ⟨l,s,e,h⟩ := left
  obtain ⟨l',s',e',h'⟩ := right
  let pack := gatherTwo.trans ((Equiv.sumCongr e e').trans f)
  apply simpleIndexed pack
  · rintro (x|x)
    · exact h (.inl x) (.inl x) rfl
    · exact h' (.inl x) (.inl x) rfl
  · rintro (x|x) a b hab
    · exact h (.inr (a,x)) (.inr (b,x)) ⟨rfl,hab⟩
    · exact h' (.inr (a,x)) (.inr (b,x)) ⟨rfl,hab⟩

end SymmetricUnitarySquares
end

/- CapacityMatching -/
section
namespace SymmetricUnitaryDesign

open Finset

/-- Hall matching with integral column capacities. Each row chooses an occupied column
and column b is chosen exactly w b times. -/
theorem capacityMatching {C B : Type*} [Fintype C] [Fintype B]
    (r : ℕ) (hr : 0 < r) (w : B → ℕ) (a : C → B → ℕ)
    (rows : ∀ c, ∑ b, a c b = r)
    (cols : ∀ b, ∑ c, a c b = r * w b) :
    ∃ e : C ≃ (Σ b, Fin (w b)), ∀ c, 0 < a c (e c).1 := by
  classical
  let adj (c : C) : Finset B := univ.filter (fun b => 0 < a c b)
  let nbr (c : C) : Finset (Σ b, Fin (w b)) := (adj c).sigma (fun _ => univ)
  have sumAdj (c : C) : ∑ b ∈ adj c, a c b = r := by
    rw [← rows c]
    exact Finset.sum_subset (filter_subset _ _) fun b _ hb => by
      simpa [adj, Nat.pos_iff_ne_zero] using hb
  have hHall (s : Finset C) : s.card ≤ (s.biUnion nbr).card := by
    let bs := s.biUnion adj
    have h : ∀ c ∈ s, adj c ⊆ bs := fun c hc => subset_biUnion_of_mem adj hc
    have ineq : s.card * r ≤ (∑ b ∈ bs, w b) * r := calc
      s.card * r = ∑ c ∈ s, ∑ b ∈ adj c, a c b := by simp [sumAdj]
      _ ≤ ∑ c ∈ s, ∑ b ∈ bs, a c b := by
        exact sum_le_sum fun c hc => sum_le_sum_of_subset (h c hc)
      _ ≤ ∑ c, ∑ b ∈ bs, a c b := sum_le_sum_of_subset (subset_univ _)
      _ = (∑ b ∈ bs, w b) * r := by rw [sum_comm]; simp [cols, sum_mul, Nat.mul_comm r]
    have eqset : s.biUnion nbr = bs.sigma (fun _ => univ) := by
      ext ⟨b,j⟩
      simp [nbr,bs]
    rw [eqset, card_sigma]
    simpa using (Nat.le_of_mul_le_mul_right ineq hr)
  obtain ⟨f, inj, allowed⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective nbr).mp hHall
  have hcard : Fintype.card C * r = Fintype.card (Σ b, Fin (w b)) * r := calc
    Fintype.card C * r = ∑ c, ∑ b, a c b := by simp [rows]
    _ = Fintype.card (Σ b, Fin (w b)) * r := by
      rw [sum_comm, Fintype.card_sigma]
      simp [cols, sum_mul, Nat.mul_comm r]
  have hsur := (Fintype.bijective_iff_injective_and_card f).2
    ⟨inj, Nat.eq_of_mul_eq_mul_right hr hcard⟩
  refine ⟨Equiv.ofBijective f hsur, ?_⟩
  intro c
  simpa [nbr,adj] using allowed c

end SymmetricUnitaryDesign
end

/- MatchingSlice -/
section
namespace SymmetricUnitaryDesign

open Finset

/-- Split a scaled incidence table, retaining one incidence in each active row. -/
theorem slice {C B : Type*} [Fintype C] [Fintype B]
    (r : ℕ) (hr : 0 < r) (ok : C → Prop) [DecidablePred ok]
    (w : B → ℕ) (a : C → B → ℕ)
    (rows : ∀ c, ∑ b, a c b = if ok c then r else 0)
    (cols : ∀ b, ∑ c, a c b = r * w b) :
    ∃ p : C → B → ℕ, (∀ c b, p c b ≤ a c b) ∧
      (∀ c, ∑ b, p c b = if ok c then 1 else 0) ∧ (∀ b, ∑ c, p c b = w b) := by
  classical
  have zeroRow (c) (h : ¬ ok c) (b : B) : a c b = 0 := by
    have v := single_le_sum (fun z (_ : z ∈ (univ : Finset B)) => Nat.zero_le (a c z)) (mem_univ b)
    rw [rows, if_neg h] at v
    exact Nat.eq_zero_of_le_zero v
  have col' (b) : ∑ c : Subtype ok, a c b = r * w b := by
    rw [← cols b]
    rw [← Fintype.sum_subtype_add_sum_subtype (p := ok) (fun c => a c b)]
    simp
    exact fun c hc => zeroRow c hc b
  obtain ⟨e,he⟩ := capacityMatching r hr w (fun (c : Subtype ok) b => a c b)
    (fun c => by simpa [c.2] using rows c.1) col'
  let p : C → B → ℕ := fun c b =>
    if h : ok c then if (e ⟨c,h⟩).1 = b then 1 else 0 else 0
  refine ⟨p, ?_, ?_, ?_⟩
  · intro c b
    by_cases hc : ok c
    · by_cases h : (e ⟨c,hc⟩).1 = b
      · subst b
        simpa [p,hc] using Nat.one_le_iff_ne_zero.2 (Nat.ne_of_gt (he ⟨c,hc⟩))
      · simp [p,hc,h]
    · simp [p,hc]
  · intro c
    by_cases hc : ok c <;> simp [p,hc]
  · intro b
    rw [← Fintype.sum_subtype_add_sum_subtype (p := ok) (fun c => p c b)]
    have on (c : Subtype ok) : p c b = (if (e c).1 = b then 1 else 0) := by simp [p,c.property]
    have off (c : {c // ¬ ok c}) : p c b = 0 := by simp [p,c.property]
    simp_rw [on,off]
    simp only [Finset.sum_const_zero, add_zero]
    change (∑ c : Subtype ok, (fun x : Σ b, Fin (w b) => if x.1 = b then 1 else 0) (e c)) = w b
    rw [e.sum_comp (fun x : Σ b, Fin (w b) => if x.1 = b then (1 : ℕ) else 0)]
    rw [Fintype.sum_sigma]
    have inner (x : B) : (∑ _ : Fin (w x), if x = b then (1 : ℕ) else 0) =
        if x = b then w b else 0 := by by_cases h : x = b <;> simp [h]
    simp_rw [inner]
    simp

end SymmetricUnitaryDesign
end

/- DetachOne -/
section
namespace SymmetricUnitaryDesign

open Finset

/-- Coarse color multiplicities before vertices of the same group have all been separated. -/
structure Schedule {G V C : Type*} [Fintype V] [Fintype C] [DecidableEq G]
    (group : V → G) (hole : C → G) (w : V → ℕ) where
  entry : C → V → V → ℕ
  symm : ∀ c x y, entry c x y = entry c y x
  row : ∀ c x, ∑ y, entry c x y = if hole c = group x then 0 else w x
  pair : ∀ x y, ∑ c, entry c x y = if group x = group y then 0 else w x * w y

variable {G V C : Type*} [Fintype V] [Fintype C] [DecidableEq G] [DecidableEq V]
  {group : V → G} {hole : C → G} {w : V → ℕ}

def splitWeight (w : V → ℕ) (v z x : V) : ℕ :=
  if x = z then 1 else if x = v then w v - 1 else w x

theorem cutSum {X : Type*} [Fintype X] (a p : X → ℕ) (h : ∀ x, p x ≤ a x) :
    (∑ x, (a x - p x)) + ∑ x, p x = ∑ x, a x := by
  rw [← sum_add_distrib]
  exact sum_congr rfl fun x _ => Nat.sub_add_cancel (h x)

set_option maxHeartbeats 700000 in
theorem detachOne (s : Schedule group hole w) (v z : V)
    (hv : 2 ≤ w v) (hz : w z = 0) (hg : group z = group v) :
    Nonempty (Schedule group hole (splitWeight w v z)) := by
  classical
  have hvz : v ≠ z := fun H => by subst z; omega
  let avail (b : V) := if group v = group b then 0 else w b
  obtain ⟨p, le, pr, pc⟩ := slice (w v) (by omega) (fun c => hole c ≠ group v)
    avail (fun c b => s.entry c v b)
    (fun c => by by_cases h : hole c = group v <;> simp [s.row,h])
    (fun b => by rw [s.pair]; unfold avail; split_ifs <;> simp)
  have enZ (c x) : s.entry c z x = 0 := by
    have h := single_le_sum (f := fun y => s.entry c z y) (fun _ _ => Nat.zero_le _) (mem_univ x)
    rw [s.row, hz, ite_self] at h
    omega
  have enZ' (c x) : s.entry c x z = 0 := (s.symm c x z).trans (enZ c x)
  have enV (c) : s.entry c v v = 0 := by
    have h := single_le_sum (f := fun k => s.entry k v v) (fun _ _ => Nat.zero_le _) (mem_univ c)
    rw [s.pair,if_pos rfl] at h
    omega
  have pV (c) : p c v = 0 := Nat.eq_zero_of_le_zero ((le c v).trans_eq (enV c))
  have pZ (c) : p c z = 0 := Nat.eq_zero_of_le_zero ((le c z).trans_eq (enZ' c v))
  let E (c : C) (x y : V) : ℕ :=
    if x = z then p c y else if y = z then p c x else
      if x = v then s.entry c x y - p c y else if y = v then s.entry c x y - p c x
      else s.entry c x y
  have symm (c x y) : E c x y = E c y x := by
    by_cases xz : x=z <;> by_cases yz : y=z <;> by_cases xv : x=v <;> by_cases yv : y=v <;>
      simp_all [E, s.symm c x y] <;> congr 1 <;> apply s.symm
  have rowZ (c y) : E c z y = p c y := by simp [E]
  have rowV (c y) : E c v y = s.entry c v y - p c y := by
    by_cases h : y=z <;> simp [E,h,hvz,pV,enZ']
  refine ⟨⟨E, symm, ?_, ?_⟩⟩
  · intro c x
    by_cases xz : x = z
    · subst x
      by_cases h : hole c = group v <;> simp [rowZ, pr, splitWeight, hg, h]
    by_cases xv : x = v
    · subst x
      have h := cutSum (fun y => s.entry c v y) (p c) (le c)
      simp only [rowV, splitWeight, if_neg hvz, if_pos rfl]
      rw [pr,s.row] at h
      split_ifs at * <;> omega
    have keep (y : V) :
        E c x y + (if y = v then p c x else 0) =
          s.entry c x y + (if y = z then p c x else 0) := by
      by_cases yz : y=z
      · subst y
        simp [E,xz,xv,hvz.symm,enZ']
      by_cases yv : y=v
      · subst y
        simpa [E,xz,xv,hvz] using Nat.sub_add_cancel ((le c x).trans_eq (s.symm c v x))
      simp [E,xz,xv,yz,yv]
    have h := Finset.sum_congr (s₁ := (univ : Finset V)) rfl (fun y _ => keep y)
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
    simpa [splitWeight,xz,xv] using (Nat.add_right_cancel h).trans (s.row c x)
  · have atZ (y) :
        ∑ c, E c z y = if group z = group y then 0 else
          splitWeight w v z z * splitWeight w v z y := by
      simp only [rowZ, pc, avail, hg, splitWeight, if_pos rfl, one_mul]
      by_cases g : group v = group y
      · simp [g]
      have yz : y ≠ z := fun h => g (h ▸ hg.symm)
      have yv : y ≠ v := fun h => g (h ▸ rfl)
      simp [g,yz,yv]
    have atV (y) :
        ∑ c, E c v y = if group v = group y then 0 else
          splitWeight w v z v * splitWeight w v z y := by
      have h := cutSum (fun c => s.entry c v y) (fun c => p c y) (fun c => le c y)
      simp only [rowV,splitWeight, if_neg hvz, if_pos rfl]
      rw [pc, s.pair] at h
      by_cases g : group v = group y
      · simpa [g,avail] using h
      have yz : y ≠ z := fun H => g (H ▸ hg.symm)
      have yv : y ≠ v := fun H => g (H ▸ rfl)
      simp [g,yz,yv,avail] at h ⊢
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show w v ≠ 0 by omega)
      rw [hk,Nat.succ_mul] at h
      simpa [hk] using Nat.add_right_cancel h
    intro x y
    by_cases xz : x=z
    · simpa [xz] using atZ y
    by_cases yz : y=z
    · subst y
      simpa [symm _ x z, eq_comm (a := group x), mul_comm] using atZ x
    by_cases xv : x=v
    · simpa [xv] using atV y
    by_cases yv : y=v
    · subst y
      simpa [symm _ x v, eq_comm (a := group x), mul_comm] using atV x
    simp only [E, if_neg xz, if_neg yz, if_neg xv, if_neg yv, splitWeight]
    exact s.pair x y

end SymmetricUnitaryDesign
end

/- WeightedStarter -/
section
namespace SymmetricUnitaryDesign

open Finset
/-- A near-one-factorization classified by its midpoint and unsigned radius. -/
structure Starter (R D : Type*) [Fintype R] [Fintype D] [DecidableEq R] where
  link : R → D → R → R → ℕ
  inc : R → D → R → ℕ
  symm : ∀ c d a b, link c d a b = link c d b a
  row : ∀ c d a, ∑ b, link c d a b = inc c d a
  size : ∀ c d, ∑ a, inc c d a = 2
  parallel : ∀ c a, ∑ d, inc c d a = if c = a then 0 else 1
  cyclic : ∀ d a, ∑ c, inc c d a = 2
  complete : ∀ a b, ∑ c, ∑ d, link c d a b = if a = b then 0 else 1

variable {R D : Type*} [Fintype R] [Fintype D] [DecidableEq R]

abbrev MixedColor (R D : Type*) (g : ℕ) (r : D → ℕ) :=
  (R × Fin g) ⊕ (Σ d, Fin (2 * r d))

def mixedHole {g : ℕ} {r : D → ℕ} : MixedColor R D g r → Option R
  | .inl c => some c.1
  | .inr _ => none

def mixedSize (R : Type*) (g h : ℕ) : Option R → ℕ
  | .some _ => g
  | .none => h

theorem weightedStarter (s : Starter R D) (k : ℕ) (r : D → ℕ) (le : ∀ d, r d ≤ 2*k) :
    Nonempty (Schedule (id : Option R → Option R) (mixedHole (g := 2*k) (r := r))
      (mixedSize R (2*k) (2 * ∑ d, r d))) := by
  classical
  let g := 2*k
  let h := 2 * ∑ d, r d
  let W (c a b : R) := ∑ d, (g-r d) * s.link c d a b
  let X (c a : R) := ∑ d, r d * s.inc c d a
  let Y (d : D) (a b : R) := k * ∑ c, s.link c d a b
  let old (c : R) : Option R → Option R → ℕ
    | none, none => 0
    | some a, none => X c a
    | none, some a => X c a
    | some a, some b => W c a b
  let new (d : D) : Option R → Option R → ℕ
    | some a, some b => Y d a b
    | _, _ => 0
  let E : MixedColor R D g r → Option R → Option R → ℕ
    | .inl cs => old cs.1
    | .inr ds => new ds.1
  have regularDegree (c a : R) :
      ∑ b, W c a b = ∑ d, (g-r d) * s.inc c d a := by
    unfold W
    rw [sum_comm]
    simp_rw [← mul_sum, s.row]
  have survive (d) : r d + (g-r d) = g := Nat.add_sub_of_le (le d)
  have regularRow (c a : R) : X c a + ∑ b, W c a b = if c=a then 0 else g := by
    rw [regularDegree]
    unfold X
    rw [← sum_add_distrib]
    simp_rw [← add_mul, survive]
    rw [← mul_sum, s.parallel]
    by_cases H : c=a <;> simp [H]
  have longRow (c : R) : ∑ a, X c a = h := by
    unfold X h
    rw [sum_comm]
    simp_rw [← mul_sum, s.size, mul_comm _ 2, mul_sum]
  have longCol (a : R) : ∑ c, X c a = h := by
    unfold X h
    rw [sum_comm]
    simp_rw [← mul_sum, s.cyclic, mul_comm _ 2, mul_sum]
  have extraRow (d : D) (a : R) : ∑ b, Y d a b = g := by
    unfold Y g
    rw [← mul_sum, sum_comm]
    simp_rw [s.row,s.cyclic]
    omega
  have cardColor (x y : Option R) : (∑ q, E q x y) =
        (∑ c, g * old c x y) + ∑ d, (2*r d) * new d x y := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_sigma]
    simp [E]
  have regularPair (a b : R) :
      (∑ c, g * W c a b) + ∑ d, (2*r d) * Y d a b =
        if a=b then 0 else g*g := by
    have term (d : D) : g * (g-r d) + 2*r d*k = g*g := by
      calc
        _ = g * ((g-r d) + r d) := by dsimp [g]; ring
        _ = g * g := by rw [Nat.sub_add_cancel (le d)]
    have p (c : R) (d : D) :
        g * ((g-r d) * s.link c d a b) + (2*r d) * (k*s.link c d a b) =
        (g*g)*s.link c d a b := by
      rw [← term d]
      conv_rhs => rw [add_mul]
      ring
    have q : ∑ d, 2*r d * Y d a b = ∑ c, ∑ d, 2*r d*(k*s.link c d a b) := by
      unfold Y
      simp_rw [mul_sum]
      rw [sum_comm]
    rw [q]
    unfold W
    simp_rw [mul_sum]
    rw [← sum_add_distrib]
    simp_rw [← sum_add_distrib, p, ← mul_sum]
    rw [s.complete]
    by_cases eq : a=b <;> simp [eq]
  refine ⟨⟨E, ?_, ?_, ?_⟩⟩
  · intro c x y
    rcases c with ⟨c,i⟩ | ⟨d,i⟩ <;> cases x <;> cases y <;>
      simp [E,old,new,W,Y,s.symm _ _ _ _]
  · intro c x
    rw [Fintype.sum_option]
    rcases c with ⟨c,i⟩ | ⟨d,i⟩
    · cases x with
      | none => simpa [E,old,mixedHole,mixedSize] using longRow c
      | some a => simpa [E,old,mixedHole,mixedSize] using regularRow c a
    · cases x with
      | none => simp [E,new,mixedHole]
      | some a => simpa [E,new,mixedHole,mixedSize] using extraRow d a
  · intro x y
    rw [cardColor]
    cases x with
    | none =>
      cases y with
      | none => simp [old,new]
      | some b =>
        simp only [old,new,mul_zero,sum_const_zero,add_zero,← mul_sum,longCol]
        simp [mixedSize,h,g,Nat.mul_comm]
    | some a =>
      cases y with
      | none =>
        simp only [old,new,mul_zero,sum_const_zero,add_zero,← mul_sum,longCol]
        simp [mixedSize,h,g]
      | some b =>
        simp only [old,new,regularPair]
        simp [mixedSize,g]

end SymmetricUnitaryDesign
end

/- CyclicStarter -/
section
namespace SymmetricUnitaryDesign
open Finset

def mass {A : Type*} [DecidableEq A] (x y : A) : ℕ := if x = y then 1 else 0
theorem sum_mass {A : Type*} [Fintype A] [DecidableEq A] (y : A) :
    ∑ x, mass x y = 1 := by simp [mass]

abbrev RingOdd (m : ℕ) := ZMod (2*m+1)
def radius {m : ℕ} (d : Fin m) : RingOdd m := ((d.val + 1 : ℕ) : RingOdd m)

theorem radiusSum (m : ℕ) (w : RingOdd m) :
    ∑ d : Fin m, (mass w (radius d) + mass w (- radius d)) =
      if w = 0 then 0 else 1 := by
  have hw := ZMod.val_lt w
  have pos (d : Fin m) : (radius d).val = d.val + 1 :=
    ZMod.val_natCast_of_lt (by have := d.isLt; omega)
  have neg (d : Fin m) : (-radius d).val = (2*m+1) - (d.val+1) := by
    haveI : NeZero (radius d) := ⟨fun e => by have H := pos d; rw [e,ZMod.val_zero] at H; omega⟩
    rw [ZMod.val_neg_of_ne_zero,pos]
  have eqpos (d : Fin m) : (w = radius d) ↔ w.val = d.val+1 := by
    rw [← pos, (ZMod.val_injective _).eq_iff]
  have eqneg (d : Fin m) : (w = -radius d) ↔ w.val = (2*m+1)-(d.val+1) := by
    rw [← neg, (ZMod.val_injective _).eq_iff]
  by_cases zero : w=0
  · subst w
    have each (d : Fin m) : mass (0 : RingOdd m) (radius d) + mass 0 (-radius d) = 0 := by
      have h := d.isLt
      have zeroVal : (0 : RingOdd m).val = 0 := ZMod.val_zero
      have nonpos : (0 : RingOdd m) ≠ radius d := fun H => by
        have H' := (eqpos d).mp H
        rw [zeroVal] at H'
        omega
      have nonneg : (0 : RingOdd m) ≠ -radius d := fun H => by
        have H' := (eqneg d).mp H
        rw [zeroVal] at H'
        omega
      simp [mass,nonpos,nonneg]
    simp [each]
  have nz : w.val≠0 := by
    intro H
    apply zero
    exact ZMod.val_injective _ (by simpa using H)
  let k := if w.val ≤ m then w.val - 1 else 2*m - w.val
  have klt : k < m := by dsimp [k]; split_ifs <;> omega
  let key : Fin m := ⟨k,klt⟩
  have each (d : Fin m) : mass w (radius d) + mass w (-radius d) = if d=key then 1 else 0 := by
    have hd := d.isLt
    have E : (d=key) ↔ d.val=k := Fin.val_inj.symm
    simp only [mass,eqpos,eqneg,E]
    dsimp [k]
    split_ifs <;> omega
  simp [each,zero]

noncomputable def cyclicStarter (m : ℕ) : Starter (RingOdd m) (Fin m) := by
  classical
  let P (c : RingOdd m) (d : Fin m) := c + radius d
  let M (c : RingOdd m) (d : Fin m) := c - radius d
  let I (c : RingOdd m) (d : Fin m) (a : RingOdd m) := mass a (P c d) + mass a (M c d)
  let L (c : RingOdd m) (d : Fin m) (a b : RingOdd m) :=
    mass a (P c d) * mass b (M c d) + mass a (M c d) * mass b (P c d)
  have par (c a : RingOdd m) : ∑ d, I c d a = if c=a then 0 else 1 := by
    have pos (d) : a=P c d ↔ a-c=radius d := by dsimp [P]; constructor <;> intro H <;> linear_combination H
    have neg (d) : a=M c d ↔ a-c= -radius d := by dsimp [M]; constructor <;> intro H <;> linear_combination H
    have z : (a-c=0) ↔ c=a := by rw [sub_eq_zero,eq_comm]
    simpa only [I,mass,pos,neg,z] using radiusSum m (a-c)
  have halves : (2 : RingOdd m) * ((m+1 : ℕ) : RingOdd m) = 1 := by
    calc
      _ = ((((2*m+1)+1 : ℕ)) : RingOdd m) := by push_cast; ring
      _ = 1 := by rw [Nat.cast_add_one,ZMod.natCast_self,zero_add]
  have graph (c d a b) : L c d a b = if b=2*c-a then I c d a else 0 := by
    have plus : 2*c-P c d=M c d := by dsimp [P,M]; ring
    have minus : 2*c-M c d=P c d := by dsimp [P,M]; ring
    by_cases hp : a=P c d <;> by_cases hm : a=M c d
    · have same : P c d = M c d := hp.symm.trans hm
      have e : 2*c-a = M c d := hp ▸ plus
      simp only [L,I,mass,if_pos hp,if_pos hm,e,one_mul,same]
      split_ifs <;> rfl
    · have e : 2*c-a = M c d := hp ▸ plus
      simp only [L,I,mass,if_pos hp,if_neg hm,e,one_mul,zero_mul,add_zero]
    · have e : 2*c-a = P c d := hm ▸ minus
      simp only [L,I,mass,if_neg hp,if_pos hm,e,one_mul,zero_mul,zero_add]
    · simp [L,I,mass,hp,hm]
  refine ⟨L,I,?_,?_,?_,par,?_,?_⟩
  · intro c d a b
    dsimp [L]
    ring
  · intro c d a
    simp only [L,I,sum_add_distrib,← mul_sum,sum_mass,mul_one]
  · intro c d
    simp [I,sum_add_distrib,sum_mass]
  · intro d a
    have pos (c : RingOdd m) : (a=P c d) ↔ c=a-radius d := by dsimp [P]; constructor <;> intro H <;> linear_combination -H
    have neg (c : RingOdd m) : (a=M c d) ↔ c=a+radius d := by dsimp [M]; constructor <;> intro H <;> linear_combination -H
    simp [I,mass,pos,neg,sum_add_distrib]
  · intro a b
    let j := ((m+1 : ℕ) : RingOdd m) * (a+b)
    have twoj : 2*j = a+b := by dsimp [j]; rw [← mul_assoc,halves,one_mul]
    have mid (c : RingOdd m) : (b=2*c-a) ↔ c=j := by
      constructor
      · intro H
        have h2 : 2*c = 2*j := by rw [twoj]; linear_combination -H
        calc c = (((m+1 : ℕ) : RingOdd m)*2)*c := by rw [mul_comm _ 2,halves,one_mul]
             _ = (((m+1 : ℕ) : RingOdd m)*2)*j := by rw [mul_assoc,mul_assoc,h2]
             _ = j := by rw [mul_comm _ 2,halves,one_mul]
      · rintro rfl
        linear_combination -twoj
    have one (c) : ∑ d, L c d a b = if c=j then (if c=a then 0 else 1) else 0 := by
      simp_rw [graph,mid]
      by_cases H : c=j <;> simp [H,par]
    simp_rw [one]
    rw [sum_ite_eq',if_pos (mem_univ _)]
    have ja : (j=a) ↔ a=b := by
      constructor
      · intro H
        rw [H] at twoj
        linear_combination twoj
      · intro H
        exact ((mid a).mp (by rw [H]; ring)).symm
    simp only [ja]

end SymmetricUnitaryDesign
end

/- DetachAll -/
section
namespace SymmetricUnitaryDesign
open Finset

variable {G V C : Type*} [Fintype V] [Fintype C] [DecidableEq G] [DecidableEq V]
    {group : V → G} {hole : C → G} {w : V → ℕ}

def Balanced (group : V → G) (w : V → ℕ) : Prop :=
  ∀ g, (∑ x, if group x = g then w x else 0) = ∑ x, if group x = g then 1 else 0

theorem balancedSplit (bal : Balanced group w) (v z : V)
    (hv : 2 ≤ w v) (hz : w z = 0) (hg : group z = group v) :
    Balanced group (splitWeight w v z) := by
  classical
  have hvz : v ≠ z := fun H => by subst z; omega
  intro g
  have eqn (x : V) :
      (if group x = g then splitWeight w v z x else 0) + (if x = v then (if group v = g then 1 else 0) else 0) =
      (if group x = g then w x else 0) + (if x = z then (if group z = g then 1 else 0) else 0) := by
    by_cases h : x = z
    · subst x
      simp [splitWeight,hvz.symm,hz]
    by_cases h' : x = v
    · subst x
      by_cases H : group v = g <;> simp [splitWeight,hvz,H] <;> omega
    simp [splitWeight,h,h']
  have eqSum := sum_congr (s₁ := (univ : Finset V)) rfl (fun x _ => eqn x)
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, if_true, hg] at eqSum
  exact (Nat.add_right_cancel eqSum).trans (bal g)

theorem detachAll (s : Schedule group hole w) (bal : Balanced group w) :
    Nonempty (Schedule group hole (fun _ => 1)) := by
  classical
  let zeros (w : V → ℕ) := (univ.filter fun x => w x = 0).card
  suffices ∀ k (w : V → ℕ), zeros w = k → Schedule group hole w → Balanced group w →
      Nonempty (Schedule group hole (fun _ => 1)) from this _ w rfl s bal
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro w count s bal
    by_cases hzero : ∃ z, w z = 0
    · obtain ⟨z,hz⟩ := hzero
      have find : ∃ v, group v = group z ∧ 2 ≤ w v := by
        by_contra! h
        have small (x : V) : (if group x = group z then w x else 0) ≤
            (if group x = group z then 1 else 0) := by
          by_cases e : group x = group z
          · simpa [e] using Nat.le_of_lt_succ (h x e)
          · simp [e]
        have bad := sum_lt_sum (s := (univ : Finset V)) (fun x _ => small x)
          ⟨z,mem_univ _, by simp [hz]⟩
        exact (Nat.ne_of_lt bad) (bal _)
      obtain ⟨v,hg,hv⟩ := find
      let w' := splitWeight w v z
      have dec : zeros w' < k := by
        rw [← count]
        apply card_lt_card
        apply ssubset_iff_subset_ne.mpr
        constructor
        · intro x hx
          have eq0 : w' x = 0 := (mem_filter.mp hx).2
          by_cases xz : x = z
          · simp [w',splitWeight,xz] at eq0
          by_cases xv : x = v
          · subst x
            have eqv : w v - 1 = 0 := by simpa [w',splitWeight,xz] using eq0
            exfalso
            omega
          exact mem_filter.mpr ⟨mem_univ _,by simpa [w',splitWeight,xz,xv] using eq0⟩
        · intro eq
          have mem : z ∈ univ.filter (fun x => w x=0) := by simp [hz]
          rw [← eq] at mem
          simpa [w',splitWeight] using mem
      exact ih (zeros w') dec w' rfl (detachOne s v z hv hz hg.symm).some (balancedSplit bal v z hv hz hg.symm)
    · push Not at hzero
      have unit : w = fun _ => 1 := by
        funext z
        by_contra ne
        have low (x : V) : (if group x = group z then 1 else 0) ≤
            (if group x = group z then w x else 0) := by
          by_cases e : group x = group z
          · simpa [e] using Nat.one_le_iff_ne_zero.mpr (hzero x)
          · simp [e]
        have wz : 1 < w z := by have := hzero z; change w z ≠ 1 at ne; omega
        have bad := sum_lt_sum (s := (univ : Finset V)) (fun x _ => low x)
          ⟨z,mem_univ _,by simpa using wz⟩
        exact (Nat.ne_of_lt bad) (bal _).symm
      rw [← unit]
      exact ⟨s⟩

end SymmetricUnitaryDesign
end

/- CoarseLift -/
section
namespace SymmetricUnitaryDesign
open Finset

/-- Place the full weight of a group on its first point, including empty groups. -/
def onHead {G : Type*} (size : G → ℕ) (f : G → ℕ) (x : Σ i, Fin (size i)) : ℕ :=
  if x.2.val = 0 then f x.1 else 0

theorem sum_head {G : Type*} [Fintype G] (size f : G → ℕ) (hf : ∀ i, size i = 0 → f i = 0) :
    ∑ x, onHead size f x = ∑ i, f i := by
  classical
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  by_cases hi : size i = 0
  · simp [onHead, hi, hf i hi]
  have pos : 0 < size i := Nat.pos_of_ne_zero hi
  let z : Fin (size i) := ⟨0,pos⟩
  have eqn (j : Fin (size i)) : (j.val = 0) ↔ (j = z) := by
    change (j.val = z.val) ↔ j = z
    exact Fin.val_inj
  simp [onHead,eqn]

variable {G C : Type*} [Fintype G] [Fintype C] [DecidableEq G]
    {hole : C → G} {size : G → ℕ}

theorem coarseLift (s : Schedule (id : G → G) hole size) :
    Nonempty (Schedule (fun x : Σ i, Fin (size i) => x.1) hole (fun _ => 1)) := by
  classical
  let V := Σ i, Fin (size i)
  let group : V → G := Sigma.fst
  let w : V → ℕ := onHead size size
  have empty (c x y) (e : size y = 0) : s.entry c x y = 0 := by
    have h := single_le_sum (f := fun x => s.entry c y x) (fun _ _ => Nat.zero_le _) (mem_univ x)
    rw [s.row,e,ite_self] at h
    rw [s.symm]
    exact Nat.eq_zero_of_le_zero h
  let E : C → V → V → ℕ := fun c x y => if x.2.val = 0 then onHead size (s.entry c x.1) y else 0
  have co : Schedule group hole w := {
    entry := E
    symm := by
      intro c x y
      by_cases hx : x.2.val = 0 <;> by_cases hy : y.2.val = 0 <;>
        simp [E,onHead,hx,hy,s.symm c x.1 y.1]
    row := by
      intro c x
      by_cases hx : x.2.val = 0
      · simp only [E,if_pos hx]
        rw [sum_head size (s.entry c x.1) (empty c x.1), s.row]
        simp [group,w,onHead,hx]
      · simp [E,hx,w,onHead]
    pair := by
      intro x y
      by_cases hx : x.2.val = 0 <;> by_cases hy : y.2.val = 0 <;>
        simp [E,w,onHead,hx,hy,s.pair,group] }
  have bal : Balanced group w := by
    intro i
    have eqf (x : V) : (if group x = i then w x else 0) =
        onHead size (fun j => if j = i then size j else 0) x := by
      by_cases h : x.1 = i <;> simp [h,group,w,onHead]
    simp_rw [eqf]
    rw [sum_head]
    · rw [Fintype.sum_sigma]
      dsimp only [group]
      have inner (j : G) : (∑ _ : Fin (size j), (if j = i then (1 : ℕ) else 0)) =
          if j = i then size j else 0 := by by_cases h : j=i <;> simp [h]
      simp_rw [inner]
    · intro j e
      simp [e]
  exact detachAll co bal

end SymmetricUnitaryDesign
end

/- OddFrames -/
section
namespace SymmetricUnitaryDesign
open Finset

abbrev Points {G : Type*} (size : G → ℕ) := Σ g, Fin (size g)
abbrev Frame {G V : Type*} [Fintype V] [DecidableEq G] (group : V → G) :=
  Schedule group group (fun _ => 1)
abbrev GroupFrame {G : Type*} [Fintype G] [DecidableEq G] (size : G → ℕ) :=
  Frame (fun x : Points size => x.1)

theorem reorderColors {G V C K : Type*} [Fintype V] [Fintype C] [Fintype K] [DecidableEq G]
    {group : V → G} {hole : C → G} {hole' : K → G} {w : V → ℕ}
    (s : Schedule group hole w) (e : K ≃ C) (hh : ∀ k, hole (e k) = hole' k) :
    Nonempty (Schedule group hole' w) :=
  ⟨{ entry := fun k => s.entry (e k)
     symm := fun k => s.symm (e k)
     row := by intro k v; rw [s.row,hh]
     pair := by
       intro x y
       exact (e.sum_comp (fun c => s.entry c x y)).trans (s.pair x y) }⟩

theorem allot (g m e : ℕ) (bound : e ≤ g*m) :
    ∃ r : Fin m → ℕ, (∀ d, r d ≤ g) ∧ ∑ d, r d = e := by
  induction m generalizing e with
  | zero =>
    refine ⟨Fin.elim0,(fun d => d.elim0),?_⟩
    have he : e=0 := by simpa using bound
    simp [he]
  | succ m ih =>
    let v := min g e
    have small : e-v ≤ g*m := by
      rw [Nat.mul_succ] at bound
      dsimp [v]
      omega
    obtain ⟨f,hf,hs⟩ := ih _ small
    refine ⟨Fin.lastCases v f, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [v]
      · simpa using hf j
    · rw [Fin.sum_univ_castSucc]
      simp [hs,v]

theorem oddGroupFrame (m k e : ℕ) (he : e ≤ (2*k)*m) :
    Nonempty (GroupFrame (mixedSize (RingOdd m) (2*k) (2*e))) := by
  classical
  obtain ⟨r,le,h⟩ := allot (2*k) m e he
  let sz := mixedSize (RingOdd m) (2*k) (2*e)
  have coarse : Nonempty (Schedule (id : Option (RingOdd m) → Option (RingOdd m))
      (mixedHole (g := 2*k) (r := r)) sz) := by
    simpa [sz,h] using weightedStarter (cyclicStarter m) k r le
  obtain ⟨s⟩ := coarseLift coarse.some
  have card : Fintype.card (Σ d, Fin (2*r d)) = 2*e := by
    simp [Fintype.card_sigma,← mul_sum,h]
  let f := Fintype.equivFinOfCardEq card
  let eqc : Points sz ≃ MixedColor (RingOdd m) (Fin m) (2*k) r := {
    toFun := fun x => match x with
      | ⟨some a,i⟩ => Sum.inl (a,i)
      | ⟨none,i⟩ => Sum.inr (f.symm i)
    invFun := fun c => match c with
      | .inl z => ⟨some z.1,z.2⟩
      | .inr z => ⟨none,f z⟩
    left_inv := by
      rintro ⟨a,i⟩
      cases a with
      | none => exact congrArg (fun j => (⟨none,j⟩ : Points sz)) (f.apply_symm_apply i)
      | some a => rfl
    right_inv := by
      rintro (⟨a,i⟩ | z)
      · rfl
      · exact congrArg Sum.inr (f.symm_apply_apply z) }
  apply reorderColors s eqc
  rintro ⟨a,i⟩
  cases a <;> rfl

end SymmetricUnitaryDesign
end

/- FrameEdges -/
section
namespace SymmetricUnitaryDesign
open Finset SymmetricUnitarySquares

theorem uniquePositive {T : Type*} [Fintype T] (a : T → ℕ) (bound : ∑ x, a x ≤ 1)
    {x y : T} (hx : a x ≠ 0) (hy : a y ≠ 0) : x=y := by
  classical
  by_contra ne
  have b : ∑ z ∈ ({x,y} : Finset T), a z ≤ ∑ z, a z :=
    sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  simp [ne] at b
  omega

variable {V G : Type*} [Fintype V] [DecidableEq G] {group : V → G}
abbrev Outside (group : V → G) (c : V) := {x : V // group c ≠ group x}

theorem frameAcross (F : Frame group) {c x y : V} (h : F.entry c x y ≠ 0) :
    group x ≠ group y := by
  intro eq
  have b := single_le_sum (f := fun z => F.entry z x y) (fun _ _ => Nat.zero_le _) (mem_univ c)
  rw [F.pair,if_pos eq] at b
  omega

theorem frameOffHole (F : Frame group) {c x y : V} (h : F.entry c x y ≠ 0) : group c ≠ group x := by
  intro eq
  have b := single_le_sum (f := fun z => F.entry c x z) (fun _ _ => Nat.zero_le _) (mem_univ y)
  rw [F.row,if_pos eq] at b
  omega

theorem frameColor (F : Frame group) {c d x y : V}
    (h : F.entry c x y ≠ 0) (h' : F.entry d x y ≠ 0) : c=d := by
  apply uniquePositive (fun z => F.entry z x y) _ h h'
  rw [F.pair,if_neg (frameAcross F h)]

theorem existsMate (F : Frame group) (c : V) (x : Outside group c) :
    ∃ y : Outside group c, F.entry c x.val y.val ≠ 0 := by
  have row : ∑ y, F.entry c x.val y = 1 := (F.row _ _).trans (if_neg x.property)
  obtain ⟨y,_,hy⟩ := exists_ne_zero_of_sum_ne_zero (by omega : ∑ y, F.entry c x.val y ≠ 0)
  have rev : F.entry c y x.val ≠ 0 := by rwa [F.symm] at hy
  exact ⟨⟨y,frameOffHole F rev⟩,hy⟩

noncomputable def mate (F : Frame group) (c : V) (x : Outside group c) : Outside group c :=
  (existsMate F c x).choose

theorem mateEdge (F : Frame group) (c : V) (x : Outside group c) : F.entry c x.val (mate F c x).val ≠ 0 :=
  (existsMate F c x).choose_spec

theorem mateInv (F : Frame group) (c : V) : Function.Involutive (mate F c) := by
  intro x
  apply Subtype.ext
  have h := mateEdge F c x
  have hinv : F.entry c (mate F c x).val x.val ≠ 0 := by rwa [F.symm] at h
  apply uniquePositive (fun y => F.entry c (mate F c x).val y) _ (mateEdge F c _) hinv
  rw [F.row,if_neg (mate F c x).property]

theorem mateFree (F : Frame group) (c : V) (x : Outside group c) : x ≠ mate F c x := by
  intro eq
  exact frameAcross F (mateEdge F c x) (congrArg (fun v : Outside group c => group v.val) eq)

section Pairing
variable {E : Type*} [Fintype E] (m : E → E)
noncomputable def number (x : E) : ℕ := (Fintype.equivFin E x).val
abbrev Head (m : E → E) := {x : E // number x < number (m x)}
noncomputable instance headFinite : Fintype (Head m) := by classical exact Fintype.ofFinite _

theorem reverseNumber (inv : Function.Involutive m) (free : ∀ x, x≠m x) (x : E)
    (h : ¬number x < number (m x)) : number (m x) < number (m (m x)) := by
  rw [inv]
  have ne : number x ≠ number (m x) := fun eq => free x ((Fintype.equivFin E).injective (Fin.ext eq))
  omega

noncomputable def orient (inv : Function.Involutive m) (free : ∀ x, x≠m x) :
    Bool × Head m ≃ E where
  toFun z := if z.1 then m z.2.val else z.2.val
  invFun x := if h : number x < number (m x) then (false,⟨x,h⟩)
    else (true,⟨m x,reverseNumber m inv free x h⟩)
  left_inv := by
    rintro ⟨b,⟨x,h⟩⟩
    cases b
    · simp [h]
    · simp [inv x, Nat.not_lt.mpr (Nat.le_of_lt h)]
  right_inv x := by
    by_cases h : number x < number (m x) <;> simp [h,inv x]

def splitFour : Fin 4 ≃ Bool × Fin 2 where
  toFun i := (decide (2 ≤ i.val),⟨i.val%2,Nat.mod_lt _ (by decide)⟩)
  invFun z := ⟨(if z.1 then 2 else 0)+z.2.val,by rcases z with ⟨b,j⟩; cases b <;> simp <;> omega⟩
  left_inv i := by fin_cases i <;> rfl
  right_inv := by rintro ⟨b,j⟩; cases b <;> fin_cases j <;> rfl

noncomputable def squarePlacement (inv : Function.Involutive m) (free : ∀ x, x≠m x) :
    (Fin 4 × Head m) ≃ (E × Fin 2) :=
  (Equiv.prodCongr splitFour (Equiv.refl _)).trans
    ((Equiv.prodAssoc _ _ _).trans ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans
      ((Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr (orient m inv free) (Equiv.refl _)))))

theorem doubleMatching (inv : Function.Involutive m) (free : ∀ x, x≠m x)
    (R : (E × Fin 2) → (E × Fin 2) → Prop)
    (edge : ∀ x i j, R (x,i) (m x,j)) : Simple R := by
  classical
  let place := squarePlacement m inv free
  let e := (Equiv.emptySum Empty (Fin 4 × Head m)).trans place
  apply simpleIndexed (L:=Empty) e
  · intro x; exact x.elim
  · intro s i j h
    rcases h with ⟨hi,hj⟩ | ⟨hi,hj⟩
    · change R (if decide (2 ≤ i.val) then m s.val else s.val, _) (if decide (2 ≤ j.val) then m s.val else s.val, _)
      simpa [Nat.not_le.mpr hi,hj] using edge s.val (splitFour i).2 (splitFour j).2
    · change R (if decide (2 ≤ i.val) then m s.val else s.val, _) (if decide (2 ≤ j.val) then m s.val else s.val, _)
      simpa [hi,Nat.not_le.mpr hj,inv s.val] using edge (m s.val) (splitFour i).2 (splitFour j).2

end Pairing

theorem outsideFactor (F : Frame group) (c : V) :
    Simple (fun x y : Outside group c × Fin 2 => F.entry c x.1.val y.1.val ≠ 0) :=
  doubleMatching (mate F c) (mateInv F c) (mateFree F c) _ (fun x _ _ => mateEdge F c x)

end SymmetricUnitaryDesign
end

/- FactorPairs -/
section
namespace SymmetricUnitaryPairs
open SymmetricUnitarySquares

/-- Two coordinate-disjoint spanning factors of loops and squares. -/
def Split {V : Type} (R : V → V → Prop) : Prop :=
  ∃ H : Bool → V → V → Prop, (∀ b, Simple (H b)) ∧
    (∀ x y, H false x y → ¬H true x y) ∧ (∀ b x y, H b x y → R x y)

theorem splitMap {V W : Type} {R : V → V → Prop} {T : W → W → Prop} (f : V ≃ W)
    (h : Split R) (inc : ∀ x y, R x y → T (f x) (f y)) : Split T := by
  obtain ⟨H,hs,hd,hi⟩ := h
  let K (b : Bool) (x y : W) := H b (f.symm x) (f.symm y)
  refine ⟨K,fun b => simpleMap f (hs b) (fun x y hh => by simpa [K] using hh),
    fun x y => hd _ _,?_⟩
  intro b x y hh
  simpa using inc (f.symm x) (f.symm y) (hi b _ _ hh)

theorem splitIncl {V : Type} {R T : V → V → Prop} (h : Split R) (inc : ∀ x y, R x y → T x y) :
    Split T := splitMap (Equiv.refl _) h inc

def sigmaRel {I : Type} {V : I → Type} (P : ∀ i, V i → V i → Prop) (x y : Σ i, V i) : Prop :=
  ∃ i a b, x=⟨i,a⟩ ∧ y=⟨i,b⟩ ∧ P i a b

theorem sigmaHere {I : Type} {V : I → Type} (P : ∀ i, V i → V i → Prop) (i : I) (a b : V i) :
    sigmaRel P ⟨i,a⟩ ⟨i,b⟩ ↔ P i a b := by
  refine ⟨?_,fun h => ⟨i,a,b,rfl,rfl,h⟩⟩
  rintro ⟨j,c,d,hc,hd,h⟩
  cases hc
  cases hd
  exact h

theorem splitSigma {I W : Type} {V : I → Type} [Fintype I] {R : W → W → Prop}
    (f : (Σ i, V i) ≃ W)
    (pieces : ∀ i, Split (fun x y : V i => R (f ⟨i,x⟩) (f ⟨i,y⟩))) : Split R := by
  classical
  choose H hs hd hi using pieces
  let K (b : Bool) (x y : W) := sigmaRel (fun i => H i b) (f.symm x) (f.symm y)
  have here (b : Bool) (i : I) (x y : V i) : K b (f ⟨i,x⟩) (f ⟨i,y⟩) ↔ H i b x y := by
    simp [K,sigmaHere]
  refine ⟨K,fun b => simpleSigma f (fun i => simpleIncl (hs i b) (fun x y h => (here _ _ _ _).2 h)),?_,?_⟩
  · intro x y h0 h1
    rcases h0 with ⟨i,a,b,ha,hb,h⟩
    have t : H i true a b := (sigmaHere _ i a b).1 (by simpa [K,ha,hb] using h1)
    exact hd _ _ _ h t
  · intro s x y h
    rcases h with ⟨i,a,b,ha,hb,h⟩
    have e := hi i s a b h
    simpa [←ha,←hb] using e

def eitherRel {U V : Type} (P : U → U → Prop) (Q : V → V → Prop) : U ⊕ V → U ⊕ V → Prop
  | .inl x,.inl y => P x y
  | .inr x,.inr y => Q x y
  | _,_ => False

theorem splitSum {U V W : Type} {R : W → W → Prop} (f : U ⊕ V ≃ W)
    (a : Split (fun x y : U => R (f (.inl x)) (f (.inl y))))
    (b : Split (fun x y : V => R (f (.inr x)) (f (.inr y)))) : Split R := by
  obtain ⟨H,hs,hd,hi⟩ := a
  obtain ⟨J,js,jd,ji⟩ := b
  let K (s : Bool) := eitherRel (H s) (J s)
  apply splitMap f (R := fun x y => R (f x) (f y)) _ (fun _ _ h => h)
  refine ⟨K,fun s => simpleSum (Equiv.refl _) (hs s) (js s),?_,?_⟩
  · rintro (x|x) (y|y)
    · exact hd _ _
    · exact False.elim
    · exact False.elim
    · exact jd _ _
  · rintro s (x|x) (y|y)
    · exact hi s _ _
    · exact False.elim
    · exact False.elim
    · exact ji s _ _

def grid (i j : Fin 8) : Prop := (i.val < 4 ∧ 4 ≤ j.val) ∨ (j.val < 4 ∧ 4 ≤ i.val)
instance (i j : Fin 8) : Decidable (grid i j) := by unfold grid; infer_instance

def color (i j : Fin 8) := ((i.val/2)+(j.val/2))%2
def tiny (b : Bool) (p : Fin 4 × Fin 2) : Fin 8 :=
  if h : p.1.val<2 then ⟨2*p.2.val+p.1.val,by omega⟩ else
    ⟨4+2*(if b then 1-p.2.val else p.2.val)+(p.1.val-2),by split_ifs <;> omega⟩

theorem tinyInj : ∀ b, Function.Injective (tiny b) := by decide +kernel
theorem tinySupport : ∀ b (p : Fin 2) (i j : Fin 4), cross i j →
    grid (tiny b (i,p)) (tiny b (j,p)) ∧ color (tiny b (i,p)) (tiny b (j,p))=b.toNat := by
  unfold cross
  decide +kernel

theorem gridParts : Split grid := by
  let H (b : Bool) (i j : Fin 8) := grid i j ∧ color i j=b.toNat
  refine ⟨H,?_,?_,fun _ _ _ h => h.1⟩
  · intro b
    let f := Equiv.ofBijective (tiny b) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨tinyInj b,by decide⟩)
    apply simpleIndexed (L:=Empty) ((Equiv.emptySum Empty _).trans f)
    · intro x; exact x.elim
    · exact tinySupport b
  · intro x y h0 h1
    have h := h0.2.symm.trans h1.2
    exact Nat.zero_ne_one h

theorem splitEmpty {V : Type} [IsEmpty V] {R : V → V → Prop} : Split R := by
  refine ⟨fun _ _ _ => False,?_,fun _ _ => False.elim,fun _ _ _ => False.elim⟩
  intro b
  refine ⟨0,0,Equiv.equivOfIsEmpty _ _,?_⟩
  rintro (i|⟨_,i⟩) <;> exact i.elim0

def prodSigma (A I : Type) : (Σ _ : I, A) ≃ A × I where
  toFun x := (x.2,x.1)
  invFun x := ⟨x.2,x.1⟩
  left_inv := by rintro ⟨_,_⟩; rfl
  right_inv := by rintro ⟨_,_⟩; rfl

theorem splitGrids {I : Type} [Fintype I] {R : (Fin 8 × I) → (Fin 8 × I) → Prop}
    (inc : ∀ t i j, grid i j → R (i,t) (j,t)) : Split R :=
  splitSigma (prodSigma _ _) fun t => splitIncl gridParts (inc t)

end SymmetricUnitaryPairs
end

/- GridParts -/
section
namespace SymmetricUnitaryPairs
open SymmetricUnitarySquares

/-- An explicitly reserved set of complete bipartite graphs and a pair of factors elsewhere. -/
def Grids {V : Type} (q : ℕ) (R : V → V → Prop) : Prop :=
  ∃ a : ℕ, ∃ e : (Fin 8 × Fin q) ⊕ Fin a ≃ V,
    (∀ t i j, grid i j → R (e (.inl (i,t))) (e (.inl (j,t)))) ∧
    Split (fun x y : Fin a => R (e (.inr x)) (e (.inr y)))

theorem gridsGiven {I E V : Type} [Fintype I] [Fintype E] {R : V → V → Prop}
    (e : (Fin 8 × I) ⊕ E ≃ V) (h : ∀ t i j, grid i j → R (e (.inl (i,t))) (e (.inl (j,t))))
    (rest : Split (fun x y : E => R (e (.inr x)) (e (.inr y)))) : Grids (Fintype.card I) R := by
  classical
  let pack := Equiv.sumCongr (Equiv.prodCongr (Equiv.refl (Fin 8)) (Fintype.equivFin I).symm) (Fintype.equivFin E).symm
  refine ⟨Fintype.card E,pack.trans e,fun i => h _,?_⟩
  exact splitMap (Fintype.equivFin E) rest (fun x y hh => by simpa [pack] using hh)

theorem gridsMap {V W : Type} {R : V → V → Prop} {T : W → W → Prop} {q}
    (f : V ≃ W) (H : Grids q R) (inc : ∀ x y, R x y → T (f x) (f y)) : Grids q T := by
  obtain ⟨a,e,g,rest⟩ := H
  exact ⟨a,e.trans f,fun t i j h => inc _ _ (g t i j h),splitIncl rest (fun _ _ h => inc _ _ h)⟩

theorem gridsIncl {V : Type} {R T : V → V → Prop} {q} (H : Grids q R)
    (inc : ∀ x y, R x y → T x y) : Grids q T := gridsMap (Equiv.refl _) H inc

theorem forgetGrids {V : Type} {R : V → V → Prop} {q} (H : Grids q R) : Split R := by
  obtain ⟨a,e,g,s⟩ := H
  exact splitSum e (splitGrids g) s

theorem gridsZero {V : Type} [Fintype V] {R : V → V → Prop} (H : Split R) : Grids 0 R := by
  have h := gridsGiven (R:=R) (Equiv.emptySum (Fin 8 × Empty) V) (fun t => t.elim) H
  simpa using h

def tileSum {I J X Y : Type} : ((Fin 8 × (I ⊕ J)) ⊕ (X ⊕ Y)) ≃
    (((Fin 8 × I) ⊕ X) ⊕ ((Fin 8 × J) ⊕ Y)) where
  toFun
    | .inl (a,.inl i) => .inl (.inl (a,i))
    | .inl (a,.inr j) => .inr (.inl (a,j))
    | .inr (.inl x) => .inl (.inr x)
    | .inr (.inr y) => .inr (.inr y)
  invFun
    | .inl (.inl (a,i)) => .inl (a,.inl i)
    | .inr (.inl (a,j)) => .inl (a,.inr j)
    | .inl (.inr x) => .inr (.inl x)
    | .inr (.inr y) => .inr (.inr y)
  left_inv := by rintro (⟨a,i|j⟩ | (x|y)) <;> rfl
  right_inv := by rintro ((⟨a,i⟩|x) | (⟨a,j⟩|y)) <;> rfl

theorem gridsSum {U V W : Type} {q s} {R : W → W → Prop} (e : U ⊕ V ≃ W)
    (left : Grids q (fun x y : U => R (e (.inl x)) (e (.inl y))))
    (right : Grids s (fun x y : V => R (e (.inr x)) (e (.inr y)))) : Grids (q+s) R := by
  obtain ⟨a,f,g,h⟩ := left
  obtain ⟨b,f',g',h'⟩ := right
  let pack := tileSum.trans ((Equiv.sumCongr f f').trans e)
  have H : Grids (Fintype.card (Fin q ⊕ Fin s)) R := by
    apply gridsGiven pack
    · rintro (t|t)
      · exact g t
      · exact g' t
    · exact splitSum (Equiv.refl _) h h'
  simpa using H

def tileSigma {I : Type} (K E : I → Type) :
    ((Fin 8 × (Σ i, K i)) ⊕ (Σ i, E i)) ≃ (Σ i, (Fin 8 × K i) ⊕ E i) where
  toFun
    | .inl (a,⟨i,k⟩) => ⟨i,.inl (a,k)⟩
    | .inr ⟨i,x⟩ => ⟨i,.inr x⟩
  invFun
    | ⟨i,.inl (a,k)⟩ => .inl (a,⟨i,k⟩)
    | ⟨i,.inr x⟩ => .inr ⟨i,x⟩
  left_inv := by rintro (⟨a,i,k⟩ | ⟨i,x⟩) <;> rfl
  right_inv := by rintro ⟨i,⟨a,k⟩|x⟩ <;> rfl

theorem gridsSigma {I W : Type} {V : I → Type} [Fintype I] {R : W → W → Prop} {q : I → ℕ}
    (e : (Σ i,V i) ≃ W)
    (h : ∀ i, Grids (q i) (fun x y : V i => R (e ⟨i,x⟩) (e ⟨i,y⟩))) :
    Grids (∑ i,q i) R := by
  classical
  choose a f g rest using h
  let pack := (tileSigma (fun i => Fin (q i)) (fun i => Fin (a i))).trans ((Equiv.sigmaCongrRight f).trans e)
  have H : Grids (Fintype.card (Σ i, Fin (q i))) R := by
    apply gridsGiven pack
    · rintro ⟨i,t⟩
      exact g i t
    · exact splitSigma (Equiv.refl _) rest
  simpa [Fintype.card_sigma] using H

def tileSeparate {I J K E : Type} (f : I ⊕ J ≃ K) :
    ((Fin 8 × I) ⊕ ((Fin 8 × J) ⊕ E)) ≃ (Fin 8 × K) ⊕ E :=
  (Equiv.sumAssoc _ _ _).symm.trans (Equiv.sumCongr
    ((Equiv.prodSumDistrib _ _ _).symm.trans (Equiv.prodCongr (Equiv.refl _) f)) (Equiv.refl _))

theorem gridsLower {V : Type} {R : V → V → Prop} {k q : ℕ} (le : k≤q) (h : Grids q R) :
    Grids k R := by
  obtain ⟨a,f,g,rest⟩ := h
  let idx : Fin k ⊕ Fin (q-k) ≃ Fin q := finSumFinEquiv.trans (finCongr (by omega))
  let pack := (tileSeparate (E:=Fin a) idx).trans f
  have H : Grids (Fintype.card (Fin k)) R := by
    apply gridsGiven pack
    · intro t
      exact g (idx (.inl t))
    · apply splitSum (Equiv.refl _)
      · exact splitGrids fun t => g (idx (.inr t))
      · exact rest
  simpa using H

/-- A pair of full simple factors or a triangle with two factors on its complement. -/
def Round {V : Type} (q : ℕ) (R : V → V → Prop) : Prop :=
  Split R ∨ ∃ a, ∃ e : Fin 3 ⊕ Fin a ≃ V, (∀ i j, R (e (.inl i)) (e (.inl j))) ∧
    Grids q (fun x y : Fin a => R (e (.inr x)) (e (.inr y)))

theorem triangleGiven {E V : Type} [Fintype E] {R : V → V → Prop} {q}
    (e : Fin 3 ⊕ E ≃ V) (tri : ∀ i j, R (e (.inl i)) (e (.inl j)))
    (rest : Grids q (fun x y : E => R (e (.inr x)) (e (.inr y)))) : Round q R := by
  classical
  let pack := (Equiv.sumCongr (Equiv.refl (Fin 3)) (Fintype.equivFin E).symm).trans e
  refine Or.inr ⟨Fintype.card E,pack,tri,?_⟩
  exact gridsMap (Fintype.equivFin E) rest (fun x y h => by simpa [pack] using h)

theorem roundMap {V W : Type} {R : V → V → Prop} {T : W → W → Prop} {q}
    (e : V ≃ W) (h : Round q R) (inc : ∀ x y, R x y → T (e x) (e y)) : Round q T := by
  rcases h with h|⟨a,f,g,rest⟩
  · exact Or.inl (splitMap e h inc)
  · exact Or.inr ⟨a,f.trans e,fun i j => inc _ _ (g i j),gridsIncl rest (fun x y h => inc _ _ h)⟩

theorem roundIncl {V : Type} {R T : V → V → Prop} {q} (h : Round q R)
    (inc : ∀ x y, R x y → T x y) : Round q T := roundMap (Equiv.refl _) h inc

theorem roundLower {V : Type} {R : V → V → Prop} {k q : ℕ} (le : k≤q) (h : Round q R) : Round k R := by
  rcases h with h|⟨a,f,g,s⟩
  · exact Or.inl h
  · exact Or.inr ⟨a,f,g,gridsLower le s⟩

theorem roundAdd {U V W : Type} [Fintype V] {R : W → W → Prop} {q k} (e : U ⊕ V ≃ W)
    (h : Round q (fun x y : U => R (e (.inl x)) (e (.inl y))))
    (s : Grids k (fun x y : V => R (e (.inr x)) (e (.inr y)))) : Round (q+k) R := by
  rcases h with h|⟨a,f,tri,rest⟩
  · exact Or.inl (splitSum e h (forgetGrids s))
  · let pack := (Equiv.sumAssoc _ _ _).symm.trans ((Equiv.sumCongr f (Equiv.refl V)).trans e)
    apply triangleGiven pack tri
    exact gridsSum (Equiv.refl _) rest s

end SymmetricUnitaryPairs
end

/- SquareCertificate -/
section
namespace SymmetricUnitarySquares
open SymmetricUnitaryGoal

def slot {l s : ℕ} : Standard l s → ℕ
  | .inl i => i.val
  | .inr (i,j) => l + 4*j.val + i.val

theorem slotBound {l s : ℕ} (x : Standard l s) : slot x < l+4*s := by
  rcases x with i | ⟨i,j⟩ <;> dsimp [slot] <;> omega

theorem slotInjective {l s : ℕ} : Function.Injective (@slot l s) := by
  rintro (i | ⟨i,j⟩) (p | ⟨p,q⟩) h <;> dsimp [slot] at h
  · exact congrArg Sum.inl (Fin.ext h)
  · omega
  · omega
  · have hi : i=p := Fin.ext (by omega)
    have hj : j=q := Fin.ext (by omega)
    simp [hi,hj]

/-- The coordinates of each class are stored in the order loop points, then four vertices
per square. The square shores occupy positions {0,1} and {2,3}. -/
structure SquareData (k : ℕ) where
  loops : Fin k → ℕ
  squares : Fin k → ℕ
  place : Fin k → ℕ → ℕ
  back : Fin k → ℕ → ℕ
  owner : ℕ → ℕ → ℕ

def ShapeGood {k : ℕ} (z : SquareData k) (n : ℕ) : Prop :=
  (∀ c, z.loops c + 4*z.squares c = n) ∧
  (∀ c (a : Fin n), z.place c a.val < n ∧ z.back c (z.place c a.val) = a.val) ∧
  (∀ c (i : Fin (z.loops c)), z.owner (z.place c i.val) (z.place c i.val) = c.val) ∧
  (∀ c (j : Fin (z.squares c)) (u v : Fin 4), cross u v →
     z.owner (z.place c (z.loops c + 4*j.val + u.val))
       (z.place c (z.loops c + 4*j.val + v.val)) = c.val)

theorem squareCertClass {k n : ℕ} (z : SquareData k) (ok : ShapeGood z n) (c : Fin k) :
    Simple (fun x y : Fin n => z.owner x.val y.val = c.val) := by
  obtain ⟨sizes,positions,loops,squares⟩ := ok
  let l := z.loops c
  let s := z.squares c
  have bd (x : Standard l s) : slot x < n := (slotBound x).trans_eq (sizes c)
  let f (x : Standard l s) : Fin n := ⟨z.place c (slot x),(positions c ⟨slot x,bd x⟩).1⟩
  have undo (x : Standard l s) : z.back c (f x).val = slot x := (positions c ⟨slot x,bd x⟩).2
  have inj : Function.Injective f := by
    intro x y h
    apply slotInjective
    rw [← undo x, ← undo y,h]
  have card : Fintype.card (Standard l s) = Fintype.card (Fin n) := by
    simpa [Standard,Fintype.card_prod,l,s] using sizes c
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,card⟩)
  refine ⟨l,s,e,?_⟩
  rintro (i | ⟨i,j⟩) (u | ⟨u,v⟩) h
  · change i=u at h
    subst u
    exact loops c i
  · exact h.elim
  · exact h.elim
  · obtain ⟨hj,hx⟩ := h
    subst v
    exact squares c j i u hx

theorem squareCertBasis {k n : ℕ} (hn : 0<n) (count : k*n=(n+1).choose 2)
    (z : SquareData k) (ok : ShapeGood z n) : At n := by
  apply basisOfSimple (R := Fin k) n hn (Fintype.card_fin n) (by simpa using count)
    (fun c (x y : Fin n) => z.owner x.val y.val = c.val) (squareCertClass z ok)
  intro r s ne x y hr hs
  exact ne (Fin.ext (hr.symm.trans hs))

def unpack (bits code i : ℕ) := (code >>> (bits*i)) % (2^bits)

def packed (n k bits : ℕ) (L F B O : Array ℕ) : SquareData k := {
  loops := fun c => L[c.val]?.getD 0
  squares := fun c => (n - (L[c.val]?.getD 0))/4
  place := fun c x => unpack bits (F[c.val]?.getD 0) x
  back := fun c x => unpack bits (B[c.val]?.getD 0) x
  owner := fun x y => unpack bits (O[x]?.getD 0) y }

end SymmetricUnitarySquares
end

/- OneCore -/
section
namespace SymmetricUnitarySquares
open SymmetricUnitaryGoal

abbrev Local (W : Type*) := Option (W × Fin 2)

structure OneCore (W : Type*) where
  tag : Local W → Local W → Option W
  infinity : tag none none = none
  round : ∀ w, Simple (fun x y => tag x y = some w)
  saved : Simple (fun x y : W × Fin 2 => tag (.some x) (.some y) = none)

noncomputable def OneCore.map {W T : Type*} (C : OneCore W) (f : W ≃ T) : OneCore T := by
  let ordinary := Equiv.prodCongr f (Equiv.refl (Fin 2))
  let localEq := Equiv.optionCongr ordinary
  let tag (x y : Local T) := (C.tag (localEq.symm x) (localEq.symm y)).map f
  refine ⟨tag,?_,?_,?_⟩
  · change (C.tag none none).map f = none
    rw [C.infinity]
    rfl
  · intro w
    apply simpleMap localEq (C.round (f.symm w))
    intro x y h
    simp [tag,h]
  · apply simpleMap ordinary C.saved
    intro x y h
    change (C.tag (some (ordinary.symm (ordinary x))) (some (ordinary.symm (ordinary y)))).map f = none
    simp [h]

def dropLoop (l s : ℕ) : Option (Standard l s) ≃ Standard (l+1) s where
  toFun
    | none => .inl 0
    | some (.inl i) => .inl i.succ
    | some (.inr z) => .inr z
  invFun
    | .inl i => Fin.cases none (fun j => some (.inl j)) i
    | .inr z => some (.inr z)
  left_inv := by rintro (_ | (i | z)) <;> rfl
  right_inv := by
    rintro (i | z)
    · refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    · rfl

theorem dropLoopActive (l s : ℕ) (x y : Standard l s) (h : active x y) :
    active (dropLoop l s (some x)) (dropLoop l s (some y)) := by
  rcases x with i|⟨a,i⟩ <;> rcases y with j|⟨b,j⟩
  · exact congrArg Fin.succ h
  · exact h.elim
  · exact h.elim
  · exact h

def encodeRound (k t : ℕ) : Option (Fin k) :=
  if h : 0<t ∧ t≤k then some ⟨t-1,by omega⟩ else none

theorem encodeZero (k : ℕ) : encodeRound k 0 = none := by simp [encodeRound]
theorem encodeSucc {k : ℕ} (i : Fin k) : encodeRound k i.succ.val = some i := by
  simp [encodeRound,Fin.val_succ,Nat.succ_le_of_lt i.isLt]

theorem oneCoreOfData {k : ℕ} (z : SquareData (k+1)) (ok : ShapeGood z (2*k+1)) :
    Nonempty (OneCore (Fin k)) := by
  classical
  let support (c : Fin (k+1)) (x y : Fin (2*k+1)) := z.owner x.val y.val=c.val
  have good (c) : Simple (support c) := squareCertClass z ok c
  obtain ⟨l,s,e,hs⟩ := good 0
  have card : l+4*s=2*k+1 := by simpa [Standard,Fintype.card_prod] using Fintype.card_congr e
  cases l with
  | zero => omega
  | succ l =>
    let rest : (Fin k × Fin 2) ≃ Standard l s := Fintype.equivOfCardEq (by
      simp [Standard,Fintype.card_prod]
      omega)
    let place := ((Equiv.optionCongr rest).trans (dropLoop l s)).trans e
    let tag (x y : Local (Fin k)) := encodeRound k (z.owner (place x).val (place y).val)
    have saved (x y : Standard (l+1) s) (h : active x y) : z.owner (e x).val (e y).val = 0 :=
      hs x y h
    refine ⟨⟨tag,?_,?_,?_⟩⟩
    · change encodeRound k (z.owner (e (.inl 0)).val (e (.inl 0)).val) = none
      rw [saved (.inl 0) (.inl 0) rfl,encodeZero]
    · intro w
      apply simpleMap place.symm (good w.succ)
      intro x y h
      change encodeRound k (z.owner (place (place.symm x)).val (place (place.symm y)).val) = some w
      rw [place.apply_symm_apply,place.apply_symm_apply,show z.owner x.val y.val=w.succ.val from h,encodeSucc]
    · refine ⟨l,s,rest.symm,?_⟩
      intro x y h
      change encodeRound k (z.owner (e (dropLoop l s (some (rest (rest.symm x))))).val
        (e (dropLoop l s (some (rest (rest.symm y))))).val)=none
      rw [rest.apply_symm_apply,rest.apply_symm_apply,saved _ _ (dropLoopActive _ _ _ _ h),encodeZero]

def emptyCore : OneCore (Fin 0) where
  tag := fun _ _ => none
  infinity := rfl
  round := fun i => i.elim0
  saved := by
    refine ⟨0,0,Equiv.equivOfIsEmpty _ _,?_⟩
    rintro (i|⟨_,i⟩) <;> exact i.elim0

theorem simpleLoops {V : Type*} [Fintype V] {R : V → V → Prop} (h : ∀ v, R v v) : Simple R := by
  apply simpleIndexed (S:=Empty) (Equiv.sumEmpty V (Fin 4 × Empty))
  · exact h
  · intro s; exact s.elim

end SymmetricUnitarySquares
end

/- OneJoin -/
section
namespace SymmetricUnitaryDesign
open Finset SymmetricUnitaryGoal SymmetricUnitarySquares

abbrev Fiber {V G : Type*} (group : V → G) (i : G) := {x : V // group x=i}

def inside {V G : Type*} {group : V → G} {i : G} : Local (Fiber group i) → Local V :=
  Option.map fun p => (p.1.val,p.2)

def splitHome {V G : Type*} [DecidableEq G] (group : V → G) (c : V) :
    Local (Fiber group (group c)) ⊕ (Outside group c × Fin 2) ≃ Local V where
  toFun
    | .inl v => inside v
    | .inr (v,j) => some (v.val,j)
  invFun
    | none => .inl none
    | some (v,j) => if h : group v=group c then .inl (some (⟨v,h⟩,j))
      else .inr (⟨v,Ne.symm h⟩,j)
  left_inv := by
    rintro ((_ | ⟨⟨v,h⟩,j⟩) | ⟨⟨v,h⟩,j⟩)
    · rfl
    · simp [inside,h]
    · simp [Ne.symm h]
  right_inv := by
    rintro (_ | ⟨v,j⟩)
    · rfl
    · by_cases h : group v=group c <;> simp [h,inside]

def splitFibers {V G : Type*} (group : V → G) :
    (Σ i, Fiber group i × Fin 2) ≃ V × Fin 2 where
  toFun := fun p => (p.2.1.val,p.2.2)
  invFun := fun p => ⟨group p.1,(⟨p.1,rfl⟩,p.2)⟩
  left_inv := by rintro ⟨i,⟨v,rfl⟩,j⟩; rfl
  right_inv := by rintro ⟨v,j⟩; rfl

def addInfinity (T : Type*) : Unit ⊕ T ≃ Option T where
  toFun := Sum.elim (fun _ => none) some
  invFun := Option.elim' (.inl ()) Sum.inr
  left_inv := by rintro (⟨⟩|t) <;> rfl
  right_inv := by rintro (_|t) <;> rfl

variable {V G : Type*} [Fintype V] [Fintype G] [DecidableEq G] {group : V → G}
  (F : Frame group) (C : ∀ i, OneCore (Fiber group i))

theorem crossAssigned {v w : V} (ne : group v≠group w) : ∃ c, F.entry c v w ≠ 0 := by
  have s : ∑ c, F.entry c v w=1 := by rw [F.pair,if_neg ne,one_mul]
  obtain ⟨c,_,hc⟩ := exists_ne_zero_of_sum_ne_zero (by omega : ∑ c, F.entry c v w≠0)
  exact ⟨c,hc⟩

noncomputable def joinedTag : Local V → Local V → Option V
  | none,none => none
  | none, some (w,b) => ((C (group w)).tag none (some (⟨w,rfl⟩,b))).map Subtype.val
  | some (v,a),none => ((C (group v)).tag (some (⟨v,rfl⟩,a)) none).map Subtype.val
  | some (v,a),some (w,b) =>
    if h : group v=group w then
      ((C (group v)).tag (some (⟨v,rfl⟩,a)) (some (⟨w,h.symm⟩,b))).map Subtype.val
    else some (crossAssigned F h).choose

theorem tagInside (i : G) (x y : Local (Fiber group i)) :
    joinedTag F C (inside x) (inside y) = ((C i).tag x y).map Subtype.val := by
  rcases x with _ | ⟨⟨v,hv⟩,a⟩ <;> rcases y with _ | ⟨⟨w,hw⟩,b⟩
  · simp [inside,joinedTag,OneCore.infinity]
  · subst i; rfl
  · subst i; rfl
  · subst i; simp [inside,joinedTag,hw]

theorem tagOuter (c v w : V) (a b : Fin 2) (h : F.entry c v w≠0) :
    joinedTag F C (some (v,a)) (some (w,b))=some c := by
  have ne := frameAcross F h
  simp only [joinedTag,dif_neg ne,Option.some.injEq]
  exact frameColor F (crossAssigned F ne).choose_spec h

theorem joinedRound (r : Option V) : Simple (fun x y => joinedTag F C x y=r) := by
  classical
  cases r with
  | some c =>
    apply simpleSum (splitHome group c)
    · apply simpleIncl ((C (group c)).round ⟨c,rfl⟩)
      intro x y h
      change joinedTag F C (inside x) (inside y) = some c
      rw [tagInside,h]
      rfl
    · apply simpleIncl (outsideFactor F c)
      rintro ⟨v,a⟩ ⟨w,b⟩ h
      exact tagOuter F C c _ _ _ _ h
  | none =>
    apply simpleSum (addInfinity (V × Fin 2))
    · apply simpleLoops
      intro _; rfl
    · apply simpleSigma (splitFibers group)
      intro i
      apply simpleIncl (C i).saved
      intro x y h
      change joinedTag F C (inside (some x)) (inside (some y)) = none
      rw [tagInside,h]
      rfl

include F C in
theorem oneJoin : At (2*Fintype.card V+1) := by
  classical
  let n := 2*Fintype.card V+1
  have card : Fintype.card (Local V)=n := by simp [Local,n,Fintype.card_option,Fintype.card_prod,Nat.mul_comm]
  have num : Fintype.card (Option V)*n=(n+1).choose 2 := by
    rw [Fintype.card_option,Nat.choose_two_right, Nat.add_sub_cancel]
    have e : (n+1)*n = ((Fintype.card V+1)*n)*2 := by dsimp [n]; ring
    rw [e,Nat.mul_div_cancel _ (by decide)]
  exact basisOfSimple n (by dsimp [n]; omega) card num (fun r x y => joinedTag F C x y=r)
    (joinedRound F C) (fun r s h x y hr hs => h (hr.symm.trans hs))

end SymmetricUnitaryDesign
end

/- ThreeCore -/
section
namespace SymmetricUnitaryPairs
open SymmetricUnitaryDesign

abbrev Points3 (V : Type) := Fin 3 ⊕ (V × Fin 4)

structure ThreeCore (V : Type) (q k : ℕ) where
  tag : Points3 V → Points3 V → Option V
  center : ∀ i j, tag (.inl i) (.inl j)=none
  round : ∀ c, Round q (fun x y => tag x y=some c)
  saved : Grids k (fun x y : V × Fin 4 => tag (.inr x) (.inr y)=none)

noncomputable def ThreeCore.map {V W : Type} {q k} (C : ThreeCore V q k) (e : V ≃ W) :
    ThreeCore W q k := by
  let ordinary := Equiv.prodCongr e (Equiv.refl (Fin 4))
  let place := Equiv.sumCongr (Equiv.refl (Fin 3)) ordinary
  let tag (x y : Points3 W) := (C.tag (place.symm x) (place.symm y)).map e
  refine ⟨tag,?_,?_,?_⟩
  · intro i j
    change (C.tag (.inl i) (.inl j)).map e=none
    rw [C.center]; rfl
  · intro c
    apply roundMap place (C.round (e.symm c))
    intro x y h
    simp [tag,h]
  · apply gridsMap ordinary C.saved
    intro x y h
    change (C.tag (.inr (ordinary.symm (ordinary x))) (.inr (ordinary.symm (ordinary y)))).map e=none
    simp [h]

def ThreeCore.lower {V : Type} {q k a b} (C : ThreeCore V q k) (hq : a≤q) (hk : b≤k) : ThreeCore V a b :=
  ⟨C.tag,C.center,fun i => roundLower hq (C.round i),gridsLower hk C.saved⟩

def ThreeCore.complete {V : Type} [Fintype V] {q k} (C : ThreeCore V q k) (needed : q≤k)
    (r : Option V) : Round q (fun x y => C.tag x y=r) := by
  cases r with
  | none => exact triangleGiven (Equiv.refl _) C.center (gridsLower needed C.saved)
  | some c => exact C.round c

def home {V G : Type} {group : V → G} {i : G} : Points3 (Fiber group i) → Points3 V :=
  Sum.map id (fun p => (p.1.val,p.2))

def outside {V G : Type} {group : V → G} {c : V} (x : Outside group c × Fin 4) : Points3 V :=
  .inr (x.1.val,x.2)

def homeSplit {V G : Type} [DecidableEq G] (group : V → G) (c : V) :
    Points3 (Fiber group (group c)) ⊕ (Outside group c × Fin 4) ≃ Points3 V where
  toFun := Sum.elim home outside
  invFun
    | .inl j => .inl (.inl j)
    | .inr (v,j) => if h : group v=group c then .inl (.inr (⟨v,h⟩,j)) else .inr (⟨v,Ne.symm h⟩,j)
  left_inv := by
    rintro ((j|⟨⟨v,h⟩,j⟩)|⟨⟨v,h⟩,j⟩)
    · rfl
    · simp [home,h]
    · simp [outside,Ne.symm h]
  right_inv := by
    rintro (j|⟨v,j⟩)
    · rfl
    · by_cases h : group v=group c <;> simp [home,outside,h]

def fiberCoords {V G T : Type} (group : V → G) :
    (Σ i, Fiber group i × T) ≃ V × T where
  toFun x := (x.2.1.val,x.2.2)
  invFun x := ⟨group x.1,(⟨x.1,rfl⟩,x.2)⟩
  left_inv := by rintro ⟨i,⟨v,rfl⟩,j⟩; rfl
  right_inv := by rintro ⟨v,j⟩; rfl

abbrev OuterColor {V G : Type} (group : V → G) := ∀ (v w : V), group v≠group w → Fin 4 → Fin 4 → V

variable {V G : Type} [Fintype V] [Fintype G] [DecidableEq G] {group : V → G}
  {q : ℕ} {k : G → ℕ} (C : ∀ i, ThreeCore (Fiber group i) q (k i)) (own : OuterColor group)

def familyTag : Points3 V → Points3 V → Option V
  | .inl _,.inl _ => none
  | .inl i,.inr (w,b) => ((C (group w)).tag (.inl i) (.inr (⟨w,rfl⟩,b))).map Subtype.val
  | .inr (v,a),.inl j => ((C (group v)).tag (.inr (⟨v,rfl⟩,a)) (.inl j)).map Subtype.val
  | .inr (v,a),.inr (w,b) => if h : group v=group w then
      ((C (group v)).tag (.inr (⟨v,rfl⟩,a)) (.inr (⟨w,h.symm⟩,b))).map Subtype.val
    else some (own v w h a b)

theorem familyHome (i : G) (x y : Points3 (Fiber group i)) :
    familyTag C own (home x) (home y) = ((C i).tag x y).map Subtype.val := by
  rcases x with i'|⟨⟨v,hv⟩,a⟩ <;> rcases y with j|⟨⟨w,hw⟩,b⟩
  · simp [home,familyTag,ThreeCore.center]
  · subst i; rfl
  · subst i; rfl
  · subst i; simp [home,familyTag,hw]

def outsideRel (c : V) (x y : Outside group c × Fin 4) :=
  ∃ h : group x.1.val ≠ group y.1.val, own x.1.val y.1.val h x.2 y.2 = c

theorem familyOuter (c : V) (x y : Outside group c × Fin 4) (h : outsideRel own c x y) :
    familyTag C own (outside x) (outside y)=some c := by
  obtain ⟨ne,h⟩ := h
  simp [outside,familyTag,ne,h]

noncomputable def joinThree (t : ℕ) (ex : ∀ c, Grids t (outsideRel own c)) :
    ThreeCore V (q+t) (∑ i,k i) := by
  classical
  refine ⟨familyTag C own,(fun _ _ => rfl),?_,?_⟩
  · intro c
    apply roundAdd (homeSplit group c)
    · apply roundIncl ((C (group c)).round ⟨c,rfl⟩)
      intro x y h
      change familyTag C own (home x) (home y) = some c
      rw [familyHome,h]; rfl
    · exact gridsIncl (ex c) (familyOuter C own c)
  · apply gridsSigma (fiberCoords group)
    intro i
    apply gridsIncl (C i).saved
    intro x y h
    change familyTag C own (home (Sum.inr x)) (home (Sum.inr y)) = none
    rw [familyHome,h]; rfl

end SymmetricUnitaryPairs
end

/- InflateThree -/
section
namespace SymmetricUnitaryPairs
open SymmetricUnitaryDesign SymmetricUnitarySquares

def splitEight : Fin 8 ≃ Bool × Fin 4 where
  toFun i := (decide (4 ≤ i.val),⟨i.val%4,Nat.mod_lt _ (by decide)⟩)
  invFun z := ⟨(if z.1 then 4 else 0)+z.2.val,by rcases z with ⟨b,j⟩; cases b <;> simp <;> omega⟩
  left_inv i := by fin_cases i <;> rfl
  right_inv := by rintro ⟨b,j⟩; cases b <;> fin_cases j <;> rfl

noncomputable def gridPlacement {E : Type} [Fintype E] (m : E → E)
    (inv : Function.Involutive m) (free : ∀ x, x≠m x) : (Fin 8 × Head m) ≃ E × Fin 4 :=
  (Equiv.prodCongr splitEight (Equiv.refl _)).trans
    ((Equiv.prodAssoc _ _ _).trans ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans
      ((Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr (orient m inv free) (Equiv.refl _)))))

theorem scaledMatching {E : Type} [Fintype E] (m : E → E) (inv : Function.Involutive m)
    (free : ∀ x, x≠m x) {R : (E × Fin 4) → (E × Fin 4) → Prop}
    (edge : ∀ x i j, R (x,i) (m x,j)) : Grids (Fintype.card (Head m)) R := by
  classical
  let pack := (Equiv.sumEmpty (Fin 8 × Head m) Empty).trans (gridPlacement m inv free)
  apply gridsGiven pack _ splitEmpty
  intro s i j h
  change R (if decide (4 ≤ i.val) then m s.val else s.val, _) (if decide (4 ≤ j.val) then m s.val else s.val, _)
  rcases h with ⟨hi,hj⟩|⟨hj,hi⟩
  · simpa [Nat.not_le.mpr hi,hj] using edge s.val (splitEight i).2 (splitEight j).2
  · simpa [hi,Nat.not_le.mpr hj,inv s.val] using edge (m s.val) (splitEight i).2 (splitEight j).2

variable {V G : Type} [Fintype V] [Fintype G] [DecidableEq G] {group : V → G}

noncomputable def fourOwner (F : Frame group) : OuterColor group :=
  fun _ _ h _ _ => (crossAssigned F h).choose

theorem fourExterior (F : Frame group) (c : V) (large : 4 ≤ Fintype.card (Outside group c)) :
    Grids 2 (outsideRel (fourOwner F) c) := by
  let m := mate F c
  have card := Fintype.card_congr (orient m (mateInv F c) (mateFree F c))
  simp only [Fintype.card_prod,Fintype.card_bool] at card
  apply gridsLower (q:=Fintype.card (Head m)) (by omega)
  apply scaledMatching m (mateInv F c) (mateFree F c)
  intro x i j
  have h := mateEdge F c x
  exact ⟨frameAcross F h,frameColor F (crossAssigned F (frameAcross F h)).choose_spec h⟩

noncomputable def fourJoin {k : G → ℕ} (F : Frame group)
    (C : ∀ i, ThreeCore (Fiber group i) 0 (k i)) (large : ∀ c, 4 ≤ Fintype.card (Outside group c)) :
    ThreeCore V 2 (∑ i,k i) :=
  joinThree C (fourOwner F) 2 (fun c => fourExterior F c (large c))

abbrev microGroup (group : V → G) (z : V × Bool) := group z.1

noncomputable def twoOwner (F : Frame (microGroup group)) : OuterColor group :=
  fun v w h a b => (crossAssigned F (v:=(v,(splitFour a).1)) (w:=(w,(splitFour b).1)) h).choose.1

def microPlace (group : V → G) (c : V) (b : Bool) :
    (Outside (microGroup group) (c,b) × Fin 2) ≃ Outside group c × Fin 4 where
  toFun z := (⟨z.1.val.1,z.1.property⟩,splitFour.symm (z.1.val.2,z.2))
  invFun z := (⟨(z.1.val,(splitFour z.2).1),z.1.property⟩,(splitFour z.2).2)
  left_inv := by rintro ⟨⟨⟨v,a⟩,hv⟩,j⟩; simp
  right_inv := by rintro ⟨⟨v,hv⟩,j⟩; simp

theorem twoExterior (F : Frame (microGroup group)) (c : V) :
    Grids 0 (outsideRel (twoOwner F) c) := by
  let H (b : Bool) (x y : Outside group c × Fin 4) :=
    F.entry (c,b) (x.1.val,(splitFour x.2).1) (y.1.val,(splitFour y.2).1) ≠ 0
  apply gridsZero
  refine ⟨H,?_,?_,?_⟩
  · intro b
    apply simpleMap (microPlace group c b) (outsideFactor F (c,b))
    rintro ⟨⟨⟨v,a⟩,hv⟩,i⟩ ⟨⟨⟨w,d⟩,hw⟩,j⟩ h
    simpa [H,microPlace] using h
  · intro x y h0 h1
    have h : (c,false) = (c,true) := frameColor F h0 h1
    exact Bool.false_ne_true (congrArg Prod.snd h)
  · intro b x y h
    have ne := frameAcross F h
    refine ⟨ne,?_⟩
    exact congrArg Prod.fst (frameColor F (crossAssigned F ne).choose_spec h)

noncomputable def twoJoin {q : ℕ} {k : G → ℕ} (F : Frame (microGroup group))
    (C : ∀ i, ThreeCore (Fiber group i) q (k i)) : ThreeCore V q (∑ i,k i) := by
  simpa using joinThree C (twoOwner F) 0 (twoExterior F)

end SymmetricUnitaryPairs
end

/- FiniteCoarse -/
section
namespace SymmetricUnitaryDesign.SmallFrames

def size (t g h : ℕ) (x : Fin (t+1)) := if x.val=t then h else g

abbrev Pt (t g h : ℕ) := Σ a : Fin (t+1), Fin (size t g h a)
abbrev Frames (t g h : ℕ) :=
  Schedule (fun x : Pt t g h => x.1) (fun x : Pt t g h => x.1) (fun _ => 1)

def entry (t g h : ℕ) (base : ℕ → ℕ → ℕ) (extra : ℕ → ℕ → ℕ)
    (c : Pt t g h) (x y : Fin (t+1)) : ℕ :=
  let a := min x.val y.val
  let b := max x.val y.val
  if c.1.val = t then
    if b=t then 0 else extra c.2.val (min (b-a) (t-(b-a)))
  else
    let shift (z : ℕ) := if z=t then t else (z+t-c.1.val)%t
    base (min (shift a) (shift b)) (max (shift a) (shift b))

private def base4_6_4 : ℕ → ℕ → ℕ
  | 1, 2 => 5
  | 1, 3 => 1
  | 2, 3 => 1
  | 3, 4 => 4
  | _, _ => 0
private def extra4_6_4 (c d : ℕ) : ℕ :=
  if d = 2 then 6 else 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem frame4_6_4 : Nonempty (Frames 4 6 4) := by
  apply coarseLift
  refine ⟨entry 4 6 4 base4_6_4 extra4_6_4, ?_, ?_, ?_⟩ <;> decide +kernel

private def base4_6_8 : ℕ → ℕ → ℕ
  | 1, 2 => 5
  | 1, 4 => 1
  | 2, 4 => 1
  | 3, 4 => 6
  | _, _ => 0
private def extra4_6_8 (c d : ℕ) : ℕ :=
  if c < 6 then (if d = 2 then 6 else 0) else
  if d = 1 then 3 else 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem frame4_6_8 : Nonempty (Frames 4 6 8) := by
  apply coarseLift
  refine ⟨entry 4 6 8 base4_6_8 extra4_6_8, ?_, ?_, ?_⟩ <;> decide +kernel

private def base6_6_4 : ℕ → ℕ → ℕ
  | 1, 2 => 4
  | 1, 4 => 1
  | 1, 6 => 1
  | 2, 4 => 2
  | 3, 4 => 2
  | 3, 5 => 4
  | 4, 6 => 1
  | 5, 6 => 2
  | _, _ => 0
private def extra6_6_4 (c d : ℕ) : ℕ :=
  if d = 3 then 6 else 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem frame6_6_4 : Nonempty (Frames 6 6 4) := by
  apply coarseLift
  refine ⟨entry 6 6 4 base6_6_4 extra6_6_4, ?_, ?_, ?_⟩ <;> decide +kernel

private def base6_6_8 : ℕ → ℕ → ℕ
  | 1, 5 => 5
  | 1, 6 => 1
  | 2, 3 => 4
  | 2, 4 => 1
  | 2, 5 => 1
  | 3, 6 => 2
  | 4, 6 => 5
  | _, _ => 0
private def extra6_6_8 (c d : ℕ) : ℕ :=
  if c < 4 then (if d = 1 then 3 else 0) else
  if d = 3 then 6 else 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem frame6_6_8 : Nonempty (Frames 6 6 8) := by
  apply coarseLift
  refine ⟨entry 6 6 8 base6_6_8 extra6_6_8, ?_, ?_, ?_⟩ <;> decide +kernel

private def base8_6_8 : ℕ → ℕ → ℕ
  | 1, 2 => 4
  | 1, 5 => 1
  | 1, 8 => 1
  | 2, 6 => 2
  | 3, 5 => 4
  | 3, 6 => 2
  | 4, 7 => 4
  | 4, 8 => 2
  | 5, 8 => 1
  | 6, 8 => 2
  | 7, 8 => 2
  | _, _ => 0
private def extra8_6_8 (c d : ℕ) : ℕ :=
  if c < 4 then (if d = 1 then 3 else 0) else
  if d = 2 then 3 else 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem frame8_6_8 : Nonempty (Frames 8 6 8) := by
  apply coarseLift
  refine ⟨entry 8 6 8 base8_6_8 extra8_6_8, ?_, ?_, ?_⟩ <;> decide +kernel

private def base4_8_12 : ℕ → ℕ → ℕ
  | 1, 2 => 6
  | 1, 4 => 2
  | 2, 4 => 2
  | 3, 4 => 8
  | _, _ => 0
private def extra4_8_12 (c d : ℕ) : ℕ :=
  if c < 8 then (if d = 2 then 8 else 0) else
  if d = 1 then 4 else 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem frame4_8_12 : Nonempty (Frames 4 8 12) := by
  apply coarseLift
  refine ⟨entry 4 8 12 base4_8_12 extra4_8_12, ?_, ?_, ?_⟩ <;> decide +kernel

end SymmetricUnitaryDesign.SmallFrames
end

/- SquareBases -/
section
namespace SymmetricUnitarySquares.FiniteBases
open SymmetricUnitaryGoal

def data17 := packed 17 9 5
  #[1,1,1,1,1,1,1,1,9]
  #[18181714205111174114226240,14822921913048332515849345,8661410657859883714840905,17158139857114279124057480,11010797525830369304196332,16132202321395834788422991,12248061676537992518470702,2423165894049818956177706,12672922448190445910659170]
  #[16332528589285841416914400,15947524363422281302942730,16068043452161978780616844,15810595084062916585099467,16148206167128217056939142,15724902162995847941625198,15867349955378069801872426,15953458221623314208670095,10254892294500421084414313]
  #[8540591350623859832297728,235091181702688567101480,8581871596902200091123782,5067175437278983612531873,7405927335389451083947111,2685882980543310637236420,3704704727173081421845732,2455857952421483355738243,1215093990481520123680776,4878463050851229516398851,7414124681526334083564609,6309304425658861783976037,1519536753056541692726438,6159445308379403437281413,3936137436563965503214818,198459552857404089765058,9675134139182720884022279]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem checked17 : ShapeGood data17 17 := by
  unfold ShapeGood
  refine ⟨?_,?_,?_,?_⟩
  all_goals try unfold cross
  all_goals decide +kernel

theorem basis17 : At 17 := squareCertBasis (by decide) (by decide) data17 checked17

def data25 := packed 25 13 5
  #[1,1,1,1,1,1,1,1,1,1,1,1,13]
  #[14225926718795337612980670156662786064,15398174240536689793703900992976719631,9945001118917250270116561761467663116,12653961604087449271483337638357211149,25517233038983100200978911013574719509,14026067922307552550690752072767851694,8491172677556262799847858800597355540,11281865506322489098398638367155045714,7617526857784701299933097563288778771,15598033022158810049665147994842482833,28261356733134227812576264726188273687,26889290979723844537435763397175663990,31304954213763632889364577359430256672]
  #[7424106623068384334837112907088965857,1857024770608418979926051962764731651,2082407932278882942789644447093531906,6992916712428732629955953283764200641,28679660269123395477813124829188203681,12597428774030200936154439666725464228,23072376843367707225958473330331095201,12564369234138063385814742063294816420,23567117958855402294767395698682278145,12937220138466873318994687804812307620,27927746629169568849635433910778500225,27997300871147488557958391336538645668,16974296087268827683337157915046938656]
  #[1788880848221330308048718197079185740,131390806433061410344913210810965386,12008494943469836348602977491547697382,9524218986292072679457783755878829185,10930242907822686897225986297030683657,7988438845236692599068352191275541573,5410501399352124441147619957312561184,14877269507958052764170342811903918372,13334186236160450178339715852410325352,3041716378671645112024320275073214658,4327996597302388424328322021949771879,6814006513838280589744266818823918859,6984138848180549359965664675473233216,1345095545218353645262324886222708004,502398071721860819216947628013095270,12171073717959798440965778745760950403,9686680285958296135899547838791625896,10813176247866667652008074937690817735,8060241192203920471517294056316440841,5789493717672476876022875347518232645,15130360702897638654977771327536111658,13553355228557836016080330442451124451,2963879133587449356103835358652042402,4412413294659016151589091880536802411,16078366981004022103704647317667947521]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem checked25 : ShapeGood data25 25 := by
  unfold ShapeGood
  refine ⟨?_,?_,?_,?_⟩
  all_goals try unfold cross
  all_goals decide +kernel

theorem basis25 : At 25 := squareCertBasis (by decide) (by decide) data25 checked25

def data33 := packed 33 17 6
  #[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,17]
  #[196295060704966896015075083042623885062034844845397599633536,158794134652220601196015535784805198028987026751037582143568,178154909906501439341493295560911426645907741361501510095105,114560182670838699819096472899017206613605512054177471197265,146470562710576389969242935068170483498335568457388090204809,178115836578273631228114420307082003463377933190243415289945,190503759710857677256210950697380440135867305211600349491976,184687174440967113860385079059211565467308139558662776877144,158837802462513464647347926015244605130842814097916005241292,196260582665538255249121887091078985499839622219598732521564,184709393725482570017769735064881026974968859312170657419919,190473880239825467409175382904518473276852252277080698450015,165200724327451249189048575083929733947465223652304779227214,146436087331068355367078018065985705206571162477596303487070,114588523578086385815942368658670486480937179171560814314058,128683661183776248828442190514839633594649515523207567568986,166291770687311560529265422761276471262193001827376060186818]
  #[185208553715849965363111260026220551776499853943983409731264,21614799118600454700474855661471133798842055848323417759837,183421482116738085639461960620289525245590244287220695502866,44749541916364139106564548357787159683558363549306653630557,184129655802630279509244573333107440178890104862988544516372,75748776389384864928558876521672291670683550807852566569053,182673638048548718159726775829772467470465255019890279203475,95346514988040282534507273990576000759591254981300707516509,184337911731715601173242752926653528180977555864860953948426,122409901230177765418820823188659400503556284154867049947229,184511705285351613487346226263242612656602488528386652411098,144422767472915301396602650629345912420740227021301589860445,182859220789915079649939910690170339780591128235784937222226,171443445927197545730845503066733263396700510777169263583325,183441425055036160836679180368081438223243829724679429539099,196178021256238874541012971801238745001388426672605229342813,103520443899126170791621408583007916855138125049552594797777]
  #[95056270442912769327745772604772126043301047389509411980288,6781605255945899675296707771417430618491871971194475921552,95056270442912769327745772604774717347018361388792472469772,57776641330713288540152598929023729021444269056108313715330,81718869687038199275335962090653285807495122410109511721358,32095273787839713572527728604389960242255544172135385662216,45415771435749158260557042272830277622915970186176559621000,32095273787839713572527728604374991974881796678771867681286,19136631460109934986131121439658202761603277335967663964176,57776641330713288540152598929011352624925958173146658374662,81718869687038199275335962090653555454920981826851722764546,70030573350914118944396484828954249628751417078478731231626,19136631460109934986131121439678084736752130453065656459916,70030573350914118944396484828944386021578927056467618988554,45415771435749158260557042272845288249769639181754185065348,6781605255945899675296707771414992848505473236406260228868,88278117136851627603474221975304063588517897936292808503299,1198606851808178423658115376369527493167580947365298999625,88483421368890798433228594198880212303210045863349309943875,51406127735450693069263553966006339124713193960221064303553,76113020811122106255870113725526988236121409189358097724111,26490765857589264374756928455761391318237915530475812475341,38061064538834340790105384394467771366710271060607287734859,25304857537545037317574890546025414856532416053116897382861,12569868161760372144182017274528600116193346540735039819973,50425568580758410358023000940714666972343420221161773732801,76134384481290993021924101130284972926278201566895616615118,64144421543604051417868436375890134763533264313643044205383,14145080894102668655768935776436760573532697460832521441477,63362946071565148601744959607216065773509189007594316133191,39251861418178674230731083809550069474356474527124091613771,1103546529768800386936492998888157126660446445102792216905,100443062999716841894165618055904288971000476982153310433359]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem checked33 : ShapeGood data33 33 := by
  unfold ShapeGood
  refine ⟨?_,?_,?_,?_⟩
  all_goals try unfold cross
  all_goals decide +kernel

theorem basis33 : At 33 := squareCertBasis (by decide) (by decide) data33 checked33

def data41 := packed 41 21 6
  #[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,21]
  #[12549729347123829694317394637086674658162596267016114627993269834761794048,26891613031519027228503734953912603681801496559646344132112794576280908808,41250481482314776826641776527292376161257328881314385324135186262273357328,55609615320085535049821253719778777601531327905972964588362815335236204568,69968753303499337436356868994441037427211995455977089496757881883769040928,11407968009950137798726078390398436666573376491931821310689535356968529921,25766836460745891307792743906402402937024110803709532744360061267947581961,39021695095505756736825205252729743245953129743550816802745825728938701841,53380833145767926744074003931971676933872032985357374178431409434277541401,67722712617671708607767595535875689230118281437374852766086055042000222241,71292677850237900223998272150131837324089663514961856197703278805103013890,71516765570314908443182469454615011398529864791083331381354825454833267210,71723872735438772696003501553625917326070698444095378426451555368917824530,70843954786167450587266085723560462402629941817884437800986250489948337690,71068316318202549894254863053502816764638106498648967333624286407692220450,27126582471275203488807541910820526352903213630093515055409835703438700547,41468466089850469751942689070743164765311020489259839148620586450526204427,55827599927621224114190979153968894237531414616161885773629817925427360787,69082188961901795997132878816250482317614063228795800464777164357606438427,12767444421012778461082965396860487177086623789275123477727760314718124067,62765562560827810907535275843507931951092596627575515724273615604016767300]
  #[38930422521825602247813111474034749915570258232194943078797061875588452800,39047745357736813890995184431445621928007036559383610445232691474223420165,39270319730074048206600528518542122773942030261912874891255939515478250180,39382466254656790493267304510533464569329178719943125901752976697444336195,39991962825987893550497439201802545941864552546565915490404675849926275585,53065091721656415305160314421786881595738975881389591097114933375004340225,53177359251707776590771707264087236990809345209780479651787150979550462225,53737209088099674119660833948189279884145784616159972478427777345979986125,53518974942700481338452640883050494599796918157136235842808321772760151625,53961542580209787501102880550795479254510070195742112847314474559139251525,71180510976990272107440154669883030559014904277771580004524616473082594625,70740851998092421490665132979636069492825694567995699135745133951958182225,70856449405386125317807435360998650707065075054450944921938184483650562125,71405596927614994662175219617805348134819811262287169508241073559227434825,71455586715372153879782889769431044874323048780540137341940177919730873925,14317002533725909463650005390151692007807794774364656599843255350760403841,14248469490471563723391065081762846106646893175785817600677683514157147981,14483100670617375707408340864756991195590686744954765002379514888674473546,15243964571748147242944643248467483475743735744855573654394294990458463561,14191394723695492096434096261889878791956706661596104632243937117270316101,35869354814147012926326060604106374212074839565079284479850083955884778965]
  #[34047259706017448550778411208278803363269068178767070182850168664966075648,19827545359305836370377004921906684782752797973050842229354665206784803156,21428272796802021607357345405896994926008712087418216260635229187044582665,4031118961636639821677216490559106839923707960729164064113741123033056468,332187211588931740319617606832380424791589756445761956678116241386042442,14384562441930423030821306196346781545972339759355309083951052660915373004,14414729154172020784831596323230377398727588536837830527797366508948578383,28662953427381114197567612710747477041811399278386597111471663357470192018,26952278365979236976613279605152376878248030531296510627682724032578081156,21235063608788662976972849284715207293844573977025122709367316369429041345,23139049810478116840008696207373039785178745659662043403101365378663056008,5524101711031072911456358496743028030993379091956595994197020577780535882,2071440769748283463052550304906877488962078321717570279262437990779065102,16181171913857107903631421119779105403656725565366166728185129369340814416,16267854567933480846688230563775913548982781394146723395253922611702821003,30484589964023004497166780481799270079136534899671737488138189190050365890,28276543576002124383571585408982386366934868620449035431115589218153562564,23001432994931865699268417257542018457449985798266070610278388055118770369,24905923836798443109479201352796084139950171821223633610605415029300789896,7373688322274456978216812585853308884789212208537403957877994515369567431,3727435073087357917525719483507164204852219451955521154772120205460841422,8946402838820131984799610291839291425583273212806961431590057395655619403,9337671903128862902223356064565973761311307111222798719334778366094267283,32332613943285324714656436143899656437230896366057757162745939529366540547,30042568474327590721232386821571446479015150313625505961169883285861720322,24873995998609344522551094068454569312535291898599143754829466358631419973,17725949700093152866860315180550307154608072970427446904900323752340894854,88524056109506627902644348542409931104371492672048124183538467325878855,5497793753117215113650697447745527661425420098930219054682926084413272592,10713256536628184557380804377097157141287554495266980728180347953702024205,11018651628224510747303536209749012618370367614797380254629128745631670993,33935079175363275484815927145950712004179821710881315430942713949693169679,32280837388728748698915829805393833238866044672254604107283829674661670915,17806635349600034886450548375917474154088665912169995829552443933715390597,19492791613081598583418932032384408377535587223371179796884920389798478857,1857036753774085235576628611462743715514262271873393949607280403083694854,7401740914052814045917724301861553410786740885340118513019596599381000717,12617821944913441976079026948190454317860084612453251021096110396575102092,12901110343986556570951958235821769493915117988224806396802183434592371538,27063103431823377323654472078708722782004221552855586087780092962608284561,35754113193490133337324444059961445082778133462849231500561599058655363795]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem checked41 : ShapeGood data41 41 := by
  unfold ShapeGood
  refine ⟨?_,?_,?_,?_⟩
  all_goals try unfold cross
  all_goals decide +kernel

theorem basis41 : At 41 := squareCertBasis (by decide) (by decide) data41 checked41

def data57 := packed 57 29 6
  #[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,29]
  #[6380978041517799473715847150972114826035352362893811937827902192447416548379842727502542779836197466624,7518626157228010704974898518123893850890604136761128280286552850629057868309268754443604749787116631048,817167682616643703307894121669259869063317897580022309948401629504704297650234961974104481152985265680,1832329297792579098285828917038988823495810557209719498858652822128426205701618283999449583130601682968,2969947516985024375986550425559501539087247935732492045119520887105757425593868883538945379973776669216,4105681795610005004409067549839951582958704864758280877497416171778593285555880808139211799929137822760,5243329918620925317950362923096196538546610872073171576508988243104033670242264704551389431237638811696,3267973566371132700042536286926601790747519555641418389968949563512555985028991723279035141186167926785,4405621222133134356306038531788351553738348219322537784315094262361386486597351250695615703674974827017,5543269345144054676645015032443342098371912977124029622984057167958730474296003912912847935829813982225,6680917468155002411929032680550298464693872517376081795547805975562251180667383197645931401968082777625,7818535687347447689523514889301074943507561203586610911451969854942510305532968613267243593224878618657,994591172148232448450141097568758956347379912647413712890523346773083760410275216343459688183150770729,2132239295159180618892016136294214610040626869939046872858911347957296639998325500671300138988430556209,4390345588543272501237908653316645832582909505885418964040000869352252870237590077590067054168104689666,5527993244307056557181362450713853270883235182864447778574452095725219435579843829169160994813060801034,6665641367316222321142259286667330468209917020122416883835497300791540728542334096010289408592107562002,7803259579207930659553943362231997599764600411219381595170248205750337936316339744178188474572851701274,1101801104596536242943531869857391858239331125526016854086537603337552261397369019507132169621200529442,2116963187019635310462714925401437878791408167800985311684842342600086615396024310408336249845934058026,3252697465646398345470764430049421380024427797732744625381299682848051647580953697542825362941497207858,7165080245580725390552182635190400373257847536210233377311208934787528615218438967068429480094698905603,461707926585173688609157815150049246700138879955198577794161851549676304052813374420794190746933633547,1599325678530427008507900261590155193105488257345100725233852564403031517715452127552828746264774583315,2736973801541374743791943847125100340816175025458523821393491128287360345370197493664319966043224319515,3874621924550540507754526615798929420423123703229711730247287722187407265278795231922149174918350317603,5012270047561488671397060937107135083222265653730701771408567277886836053176156193832655625909439572523,6027432122683851234785038418257101792046776000053423598557673745430536853920780267114462528673426746419,7248096436890387451601579038380728010432498019172161217507431755950879417602580869760395435487467954500]
  #[2525276911361774459494679364122436814091547782846797773456715802160591620498742736246119134297974698432,2534165320264176887058193242111683989351044799021829182164219123381234885983683571536327418689632974157,2543392191332957718768123731689403382734888432603560542185612865477935641151136233251611852549047817417,2551798359830574392545217726161504150665174217802027047897340777121013818295145463710362351014726959877,2569704389090826877597311750808914564832611345710366625629396348945538527583800217827798999692679922372,2586928379183152544439275328355440073028728070525924487660609672398514161171740604230415041794567664707,2578313934991144302113453633792086562039687840146501805409284958166108137365411245928360260494341505537,4842806340989693058518442943681108595358603061978625678675823964917770836783566139138771106317480263681,4807942751942108443502383179743922520668144109978839779873248771456272083809842494081692140517499213781,4764470600045041529856033729579454022170425346585476506630077570343975196088237481532940249289368323921,4816833238573713749145026302424262657924023168199463345592710074662592168507198392898600459074799781581,4883848194880493796869270800992150962042485907218828871881931303064911882292819640028737325631470121411,4852369069649799391136927211832185794988428897238393385708558045764082805966358047439807420737038366281,4870693142476127048960629663600044238682192782761045720406204742254579585157442047890464593784271073541,3741990424211913840087410276238955444366179164388716185002916375178848555563035707122620944417711720257,3661549922414762405188854957293556791583912015830258005870989611300190394081292642591856154294791235737,3654532950154173408205182049341127179896405066431636584687791317179378704872150411227733635779452808277,3763733141093470058773459926001696786221199449798833314893183525966453328988146941811049295050108173137,3761501101268176107814850725256326959861706552393696875715508416911183433920596617572170429051004152397,3758734368101116476461693619151257838349756053120052878838534394746633540041083176476316873321597544777,3749913270996987775793556294754712168123553645427367981863478704029443655352011946034186914142958286917,1698771147678729965073868417168715737703962977664070479852397815405665379899773966349823891426045498689,1725085272105682084028671087067294035163043861115312073729925775212295446829117300320753155587379931534,1702515728811635660495657885647497708385841464425563684577391700657549145967147158953445932433469036689,1741617949687308152142580330708177955091083702115467376875469801206928502424856949114428748614373931334,1746538658282515042047479016083065669541053689933031391288582072572464493647238790483265319440296384589,1704383520273122389632620584415325613305714161063192742635093650248784919738166571657787599874675976009,1789420794847409966116313490413776084830946572790470747115157086774982421512976099611978124335175882309,3979511196567514911566910632017326888571301432314611959022822368375486677978190088442971276658908194781]
  #[3697385183956670909661463075843335212277084185713977578043363386299254510220119477516045930663324468992,302435140786474876503482610366042512355811203257065207510097609381683938317461172911960685921250689500,582061983518851136627385838144411528150373689729143547524804258382152164137877122197890431240891328268,1271313869320374376148805929986711723301272028128676262665076537449088059186377827074893682164255540124,1038946850706172820888314284124438793765990314755333873699856760332973750920931381384217086815291897492,2124198047907904062036687697210722591668357490380459667771640693291344332840378230133003370720728262223,1997711798479193701301199534833454078241570124842668197665537155553928527743298379223659666731436119705,3401657210783565755939127319496646863797847640401542162338158924475357190556678117086244191340995825879,3826399851574482165869067657792023744289365414311965420106790337579677643128083135224043787816456188102,422767554941201131382727079040960247930870567491326605959433932229764755578995126373603436036610146887,709433604426291446983869010191852668852317859874311043637748798366985682617103600440567139289960554817,1411198066613472998797700267097453696648667614752980377776842892861283634870650758321291668027021554958,1135189084527793735040314516581437913130500297508982155776963471490343154703223446822627380009250096531,2255193895154587218158149811367625647371567518930505826223243869036148935071304658542841169976869844181,2139577656618142368639480496647856429667048262844264462827966849912388245172190035955963851756113802255,3541615101638666144039252603721751187510153129949817118745640917479328357612880483912815730130768367883,2940496066429109936406813673251260655769686661533348603003151362357965197354479849253976990653818122502,562923031915228173801994658829662112707441847773005219654478270843990408225347384111888601313125872397,893057400819754006130898940471334064365475897331832717279143560879435310701932194528912105906255774465,1557849615869637349959708554193158142911996401528658653873883916523886785259809035187201366080150316296,1294960864086561365582353331449461949311499761416726600975571701940729619384506258416306338824536040595,2406112594205361281076864796520677290528898046425846835542854162765368486763846451473978982143260464279,2270437817951720296428965725700283935333129725105405489959859095564048414716485489055433872664161210902,3697039145959950968681636609895058503303136491098666583492155011988402815027882360350816294745418262232,3080582031355516652289288909159202649728978943948620999128399872193262706311743738063652269832742687111,719857228561819897128614803547628182939646575372646526971151836679518085294063278551997676068775989571,6843297058942760069905286086612412491709408178330520236691350094958535624220202542541922081963880524,1723905527976936855184020949215382090218970639427339896644360208994558854934748579953608891733656564682,1435011635030278779658964924150875874808389228530640899048551339956794451558356127637724563773420549650,2546064576921932564157972405488586926818922144198989883863843427882896236728029594788758094028048774864,2410555889973584748361439364017055536262142144524089180746524340574352571511778579269312481236694647512,3830496157813599749278529741888112929432687522178347717571256482163566809843582517031216465708413354820,3266468455694610765950162667054036098702088731430771785944646227508019281473948971665189405741549391883,892816542564156201059919045603458216216055740058972046001323181929566459952556191610487139223479275651,146899497136847413028005608420066584827445240855086329420331341571082040368859453272264259547513586570,1868226209621585768250841427730240538067721319045889894408139229281213319817832909060873167327461225417,1572672319812112609215467277386349323494070367848268786588292965767398036564079159926788276396160255381,2718821615013600405209112765739074663069740495065585305094865239280078973279523404199013976016102426066,2544149637712204045910218903112058379743837841168335753538493238879555327695933718195286120371435148630,2977401557591764069451347781096808072881295271063235559620352481945763023559287946370298365168024117637,3379999913889512767054866272779948926574355330674780543244820296388589671163977024362671880987743642308,4862268123397527887049847251832798156770419901470950877923084451809101810137215350614432320940712578,293409970395722741960542083283048964188230421038906533371328824159171971444493501769082944336085196873,998039058638141055120854722234208141966116801273515503002977419376097328211412409911286022160031777352,1712658510534946018489138780098827465506972158768600660675408457364613747887622299279503524770079151441,2828321345275450101117248793196667727703344822031546878308021507188524368569170124405505340493299279313,2704164979357846202774195015554433971892383135328918764395627660505705139532651972567182999874024854617,3119571903665657540639037309858993379601534766514290800330557697061931979352868572122577338585467334683,3548548532778422766207070870320852488118930482823305024755705465373381223947902461127297457622210315077,145225969829617480107202153982009372988931980825827869429402730674927500789368817015354943007168938498,428983746846767838936243575008139843478743306777333741492757952940666743393222230767988293163913057485,1133793136176443362560817933568681318096219099498684987005188974144344779191666250949835674065114006542,1875195534413329433179465087220705519368976278793894094064310179442402367670365908271960518267568215572,1988396800878955365626934993176131472764741583389915377766207275779937122736820954987424291966133839440,2855321966251025595350738826299647289234993774206618339028818579209762975664189947706640917496405455963,3281737633329681669829703971376345190901293602288023054235093419910224142017278199802356198098980872858,3970551166804496687886845805979160091566855160520168808471627457787000184488581531687828630317402701978]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem checked57 : ShapeGood data57 57 := by
  unfold ShapeGood
  refine ⟨?_,?_,?_,?_⟩
  all_goals try unfold cross
  all_goals decide +kernel

theorem basis57 : At 57 := squareCertBasis (by decide) (by decide) data57 checked57

end SymmetricUnitarySquares.FiniteBases
end

/- FourierFacts -/
section
/- The circulant-spectral calculation is adapted from the-omega-institute/trureturing,
   commit 6b3acec2, licensed under Apache-2.0. The unitarity proof uses character sums. -/
namespace D5.S3.Quantum.Dynamics.PolygonalFourierCouplings
open scoped BigOperators ComplexConjugate
open Matrix Complex
noncomputable section

def transform (N : ℕ) [NeZero N] : Matrix (ZMod N) (ZMod N) ℂ :=
  fun i j => ZMod.stdAddChar (-(i*j))/(Real.sqrt N:ℂ)

theorem transform_unitary (N : ℕ) [NeZero N] :
    transform N*(transform N)ᴴ=1 := by
  have s : (Real.sqrt N:ℂ)*(Real.sqrt N:ℂ)=(N:ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg N)
  have ch (a:ZMod N) : conj (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) := by
    rw [← AddChar.map_neg_eq_conj]
  ext i j
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,transform,Complex.star_def,
    map_div₀,Complex.conj_ofReal,ch,neg_neg,div_mul_div_comm,← Finset.sum_div,s]
  have cc (y:ZMod N) : ZMod.stdAddChar (-(i*y))*ZMod.stdAddChar (j*y) =
      ZMod.stdAddChar ((j-i)*y) := by
    rw [← AddChar.map_add_eq_mul]; congr 1; ring
  simp_rw [cc]
  have h := AddChar.sum_mulShift (j-i) (ZMod.isPrimitive_stdAddChar N)
  by_cases e:i=j
  · subst j; simp [ZMod.card,Matrix.one_apply]
  · simpa [e,Ne.symm e,Matrix.one_apply,sub_eq_zero,mul_comm (j-i),ZMod.card] using
      congrArg (fun z:ℂ => z/(N:ℂ)) h

def spectralValue (N : ℕ) [NeZero N] (b : ZMod N → ℂ) (k : ZMod N) : ℂ :=
  ZMod.dft b k

lemma circulant_spectral (N : ℕ) [NeZero N] (b : ZMod N → ℂ) :
    transform N * Matrix.circulant b = Matrix.diagonal (spectralValue N b) * transform N := by
  ext i k
  rw [Matrix.mul_apply,Matrix.diagonal_mul]
  change (∑ j : ZMod N, (ZMod.stdAddChar (-(i*j))/Real.sqrt N)*b (j-k)) =
    spectralValue N b i*(ZMod.stdAddChar (-(i*k))/Real.sqrt N)
  have h := congr_fun (Fourier.fourierIntegral_comp_add_right ZMod.toCircle MeasureTheory.Measure.count b (-k)) i
  rw [← ZMod.dft_eq_fourier,← ZMod.dft_eq_fourier] at h
  have hshift : ZMod.dft (fun j => b (j-k)) i = ZMod.stdAddChar (-(i*k))*ZMod.dft b i := by
    rw [ZMod.stdAddChar_apply]
    simpa only [Function.comp_def,sub_eq_add_neg,Circle.smul_def,smul_eq_mul,neg_mul,mul_neg,mul_comm] using h
  calc
    _ = ZMod.dft (fun j => b (j-k)) i/(Real.sqrt N:ℂ) := by
      rw [ZMod.dft_apply,Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      simp only [smul_eq_mul,mul_comm j i]
      ring
    _ = _ := by rw [hshift]; unfold spectralValue; ring
end
end D5.S3.Quantum.Dynamics.PolygonalFourierCouplings
end

/- ChirpedCirculantGram -/
section
/- Adapted from the-omega-institute/trureturing at commit 6b3acec2, distributed under Apache-2.0. -/

/-! The Fourier diagonalization and Hilbert–Schmidt Gram identity for chirped circulants. -/

open scoped ComplexConjugate
open Matrix D5.S3.Quantum.Dynamics

namespace ChirpedCirculantGram

noncomputable section

variable {n : ℕ} [NeZero n]

private abbrev phase (x : ZMod n) : ℂ := ZMod.stdAddChar x

private theorem phase_add (x y : ZMod n) : phase (x + y) = phase x * phase y :=
  AddChar.map_add_eq_mul ZMod.stdAddChar x y

private theorem phase_star (x : ZMod n) : star (phase x) = phase (-x) := by
  simp only [← AddChar.inv_apply_eq_conj, ← AddChar.map_neg_eq_inv, Complex.star_def]

private theorem phase_sum (a : ZMod n) :
    ∑ x : ZMod n, phase (a * x) = if a = 0 then (n : ℂ) else 0 := by
  by_cases ha : a = 0 <;>
    simpa [ha, mul_comm a, ZMod.card] using
      AddChar.sum_mulShift a (ZMod.isPrimitive_stdAddChar n)

private abbrev fourier : Matrix (ZMod n) (ZMod n) ℂ :=
  PolygonalFourierCouplings.transform n

private theorem fourier_unitary : fourier (n := n) ∈ Matrix.unitaryGroup (ZMod n) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  rw [Matrix.star_eq_conjTranspose]
  exact PolygonalFourierCouplings.transform_unitary n

private theorem diagonal_unitary (f : ZMod n → ℂ) (hf : ∀ x, ‖f x‖ = 1) :
    Matrix.diagonal f ∈ Matrix.unitaryGroup (ZMod n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose]
  ext i j
  by_cases eq:i=j
  · subst j; simp [Matrix.diagonal_mul,Matrix.conjTranspose_apply,Complex.mul_conj',hf]
  · simp [Matrix.diagonal_mul,Matrix.conjTranspose_apply,Matrix.diagonal_apply,eq,Ne.symm eq]

/-- The circulant kernel of a unit-modulus even spectrum. -/
def kernel (μ : ZMod n → ℂ) (z : ZMod n) : ℂ :=
  (n : ℂ)⁻¹ * ∑ l, phase (l * z) * μ l

private theorem kernel_even (μ : ZMod n → ℂ) (hμ : ∀ l, μ (-l) = μ l) (z : ZMod n) :
    kernel μ (-z) = kernel μ z := by
  unfold kernel
  congr 1
  exact Fintype.sum_equiv (Equiv.neg _) _ _ (fun l => by simp [hμ, mul_neg, neg_mul])

private theorem circulant_unitary (μ : ZMod n → ℂ) (hμ : ∀ l, ‖μ l‖ = 1) :
    (fun x y => kernel μ (y - x) : Matrix (ZMod n) (ZMod n) ℂ) ∈
      Matrix.unitaryGroup (ZMod n) ℂ := by
  -- Mathlib's circulant uses the row index minus the column index.
  change (Matrix.circulant (kernel μ))ᵀ ∈ Matrix.unitaryGroup (ZMod n) ℂ
  apply Matrix.transpose_mem_unitaryGroup_iff.mpr
  have hkernel : kernel μ = (ZMod.dft (N := n) (E := ℂ)).symm μ := by
    funext z
    simp only [kernel, ZMod.invDFT_apply, smul_eq_mul]
  have hspectrum : PolygonalFourierCouplings.spectralValue n (kernel μ) = μ := by
    unfold PolygonalFourierCouplings.spectralValue
    rw [hkernel, LinearEquiv.apply_symm_apply]
  have hspec : fourier * Matrix.circulant (kernel μ) = diagonal μ * fourier := by
    simpa only [hspectrum] using
      PolygonalFourierCouplings.circulant_spectral n (kernel μ)
  have hleft : fourierᴴ * fourier = (1 : Matrix (ZMod n) (ZMod n) ℂ) := by
    simpa only [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp (fourier_unitary (n := n))
  have hform : Matrix.circulant (kernel μ) = fourierᴴ * diagonal μ * fourier := by
    calc
      _ = (fourierᴴ * fourier) * Matrix.circulant (kernel μ) := by
        rw [hleft, Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_assoc, hspec, ← Matrix.mul_assoc]
  have hstar : fourierᴴ ∈ Matrix.unitaryGroup (ZMod n) ℂ := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mem (fourier_unitary (n := n))
  rw [hform]
  exact (Matrix.unitaryGroup (ZMod n) ℂ).mul_mem
    ((Matrix.unitaryGroup (ZMod n) ℂ).mul_mem hstar (diagonal_unitary μ hμ))
    (fourier_unitary (n := n))

/-- A chirped circulant and its one-variable seed. -/
def chirped (c v : ZMod n) (μ : ZMod n → ℂ) : Matrix (ZMod n) (ZMod n) ℂ :=
  fun x y => phase (v * (x + y) + c * (x^2 + y^2)) * kernel μ (y - x)

def seed (h c : ZMod n) (μ : ZMod n → ℂ) (z : ZMod n) : ℂ :=
  phase (c * h * z^2) * kernel μ z

/-- The seed of a unit-modulus spectrum has squared Euclidean norm one. -/
theorem seed_norm_sq (h c : ZMod n) (μ : ZMod n → ℂ) (hμ : ∀ l, ‖μ l‖ = 1) :
    ∑ d : ZMod n, ‖seed h c μ d‖ ^ 2 = 1 := by
  let C : Matrix (ZMod n) (ZMod n) ℂ := Matrix.of fun x y => kernel μ (y - x)
  have hC : C ∈ Matrix.unitaryGroup (ZMod n) ℂ := circulant_unitary μ hμ
  have hunitary := Matrix.mem_unitaryGroup_iff.mp hC
  rw [Matrix.star_eq_conjTranspose] at hunitary
  have hrow : (∑ d : ZMod n, kernel μ d * star (kernel μ d)) = 1 := by
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, C, Matrix.of_apply,
      sub_zero, Matrix.one_apply_eq] using
      congrArg (fun A : Matrix (ZMod n) (ZMod n) ℂ => A 0 0) hunitary
  have hkernel : (∑ d : ZMod n, ‖kernel μ d‖ ^ 2) = 1 := by
    simpa only [Complex.re_sum, Complex.star_def, Complex.mul_conj',
      ← Complex.ofReal_pow, Complex.ofReal_re, Complex.one_re] using
      congrArg Complex.re hrow
  simpa only [seed, norm_mul, AddChar.norm_apply, one_mul] using hkernel

theorem chirped_transpose (c v : ZMod n) (μ : ZMod n → ℂ) (hμ : ∀ l, μ (-l) = μ l) :
    (chirped c v μ)ᵀ = chirped c v μ := by
  ext x y
  change phase (v * (y + x) + c * (y^2 + x^2)) * kernel μ (x - y) =
    phase (v * (x + y) + c * (x^2 + y^2)) * kernel μ (y - x)
  rw [add_comm y x, add_comm (y ^ 2), ← neg_sub, kernel_even μ hμ]

theorem chirped_unitary (c v : ZMod n) (μ : ZMod n → ℂ) (hμ : ∀ l, ‖μ l‖ = 1) :
    chirped c v μ ∈ Matrix.unitaryGroup (ZMod n) ℂ := by
  let z (x : ZMod n) := phase (v * x + c * x^2)
  let C : Matrix (ZMod n) (ZMod n) ℂ := Matrix.of fun x y => kernel μ (y - x)
  have hz : diagonal z ∈ Matrix.unitaryGroup (ZMod n) ℂ := by
    exact diagonal_unitary z (fun _ => AddChar.norm_apply _ _)
  have hC : C ∈ Matrix.unitaryGroup (ZMod n) ℂ := circulant_unitary μ hμ
  have hEq : chirped c v μ = diagonal z * C * diagonal z := by
    apply Matrix.ext
    intro x y
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    have he : v * (x + y) + c * (x^2 + y^2) =
        (v * x + c * x^2) + (v * y + c * y^2) := by ring
    rw [chirped, he, phase_add]
    change z x * z y * C x y = z x * C x y * z y
    exact mul_right_comm _ _ _
  rw [hEq]
  exact (Matrix.unitaryGroup (ZMod n) ℂ).mul_mem
    ((Matrix.unitaryGroup (ZMod n) ℂ).mul_mem hz hC) hz

private def sumDifference (h : ZMod n) (hh : 2 * h = 1) :
    (ZMod n × ZMod n) ≃ (ZMod n × ZMod n) where
  toFun xy := (xy.1 + xy.2, xy.2 - xy.1)
  invFun sd := (h * (sd.1 - sd.2), h * (sd.1 + sd.2))
  left_inv := by
    rintro ⟨x, y⟩
    apply Prod.ext <;> dsimp
    · linear_combination x * hh
    · linear_combination y * hh
  right_inv := by
    rintro ⟨s, d⟩
    apply Prod.ext <;> dsimp
    · linear_combination s * hh
    · linear_combination d * hh

private theorem chirped_split (h : ZMod n) (hh : 2 * h = 1)
    (c v : ZMod n) (μ : ZMod n → ℂ) (x y : ZMod n) :
    chirped c v μ x y =
      phase (v * (x + y) + c * h * (x + y)^2) * seed h c μ (y - x) := by
  have hsq : c * (x^2 + y^2) =
      c * h * (x + y)^2 + c * h * (y - x)^2 := by
    linear_combination -c * (x^2 + y^2) * hh
  rw [chirped, seed, hsq, ← add_assoc, phase_add, mul_assoc]

/-- The actual Hilbert–Schmidt pairing separates into the seed pairing and a
quadratic character sum in the sum coordinate. -/
theorem chirped_gram (h : ZMod n) (hh : 2 * h = 1)
    (c c' v w : ZMod n) (μ ν : ZMod n → ℂ) :
    ∑ xy : ZMod n × ZMod n, star (chirped c v μ xy.1 xy.2) * chirped c' w ν xy.1 xy.2 =
      (∑ d : ZMod n, star (seed h c μ d) * seed h c' ν d) *
        ∑ s : ZMod n, phase ((w-v)*s + (c'-c)*h*s^2) := by
  let term (sd : ZMod n × ZMod n) :=
    (star (seed h c μ sd.2) * seed h c' ν sd.2) *
      phase ((w-v)*sd.1 + (c'-c)*h*sd.1^2)
  calc
    _ = ∑ sd : ZMod n × ZMod n, term sd := by
      apply Fintype.sum_equiv (sumDifference h hh)
      rintro ⟨x, y⟩
      simp only [chirped_split h hh, star_mul, phase_star]
      dsimp [sumDifference, term]
      have he : (w - v) * (x + y) + (c' - c) * h * (x + y)^2 =
          -(v * (x + y) + c * h * (x + y)^2) +
            (w * (x + y) + c' * h * (x + y)^2) := by ring
      rw [he, phase_add (-(v * (x + y) + c * h * (x + y)^2))
        (w * (x + y) + c' * h * (x + y)^2)]
      ac_rfl
    _ = _ := by
      simp only [Fintype.sum_prod_type, term, ← Finset.sum_mul, ← Finset.mul_sum]

/-- The modulations of one seed have Hilbert–Schmidt Gram matrix `n • 1`. -/
theorem chirped_gram_same_seed (h : ZMod n) (hh : 2 * h = 1)
    (c v w : ZMod n) (μ : ZMod n → ℂ) (hμ : ∀ l, ‖μ l‖ = 1) :
    ∑ xy : ZMod n × ZMod n, star (chirped c v μ xy.1 xy.2) * chirped c w μ xy.1 xy.2 =
      if v = w then (n : ℂ) else 0 := by
  have hseed : (∑ d : ZMod n, star (seed h c μ d) * seed h c μ d) = 1 := by
    simpa only [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      ← Complex.ofReal_sum, Complex.ofReal_one] using
      congrArg Complex.ofReal (seed_norm_sq h c μ hμ)
  rw [chirped_gram h hh c c v w μ μ, hseed, one_mul]
  simp only [sub_self, zero_mul, add_zero, phase_sum]
  by_cases hvw : v = w
  · subst w
    simp
  · have hwv : w ≠ v := fun hEq => hvw hEq.symm
    rw [if_neg (sub_ne_zero.mpr hwv), if_neg hvw]

end

end ChirpedCirculantGram
end

/- TrigRemainder -/
section
/- Adapted from the-omega-institute/trureturing at commit 6b3acec2, distributed under Apache-2.0. -/
namespace D5.S3.Analytic.Certified.TrigEnvelopePhaseReduction
open scoped BigOperators
noncomputable section
/-! ## Arbitrary-order Taylor enclosures -/

private theorem evenCoeff_antitone (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    Antitone (fun k : ℕ => y ^ (2 * k) / ((2 * k).factorial : ℝ)) := by
  apply antitone_nat_of_succ_le
  intro k
  apply div_le_div₀
  · positivity
  · exact pow_le_pow_of_le_one hy0 hy1 (by omega)
  · exact_mod_cast Nat.factorial_pos (2 * k)
  · exact_mod_cast Nat.factorial_le (by omega : 2 * k ≤ 2 * (k + 1))

private theorem abs_cos_sub_partial_le_nonneg (x : ℝ) (hx0 : 0 ≤ x)
    (hx : x ≤ 1) (n : ℕ) :
    |Real.cos x - ∑ k ∈ Finset.range n,
        (-1 : ℝ) ^ k * x ^ (2 * k) / ((2 * k).factorial : ℝ)| ≤
      x ^ (2 * n) / ((2 * n).factorial : ℝ) := by
  have h := alternating_series_error_bound
    (fun k : ℕ => x ^ (2 * k) / ((2 * k).factorial : ℝ))
    (evenCoeff_antitone x hx0 hx)
    (Real.hasSum_cosh x).summable n
  have hcos :
      (∑' k : ℕ, (-1 : ℝ) ^ k *
        (x ^ (2 * k) / ((2 * k).factorial : ℝ))) = Real.cos x := by
    simpa [mul_div_assoc] using (Real.hasSum_cos x).tsum_eq
  rw [hcos] at h
  simpa [mul_div_assoc] using h

/-- The cosine Taylor polynomial of every order has its sharp next-term
alternating-series error bound throughout `|x| ≤ 1`. -/
theorem abs_cos_sub_partial_le (x : ℝ) (hx : |x| ≤ 1) (n : ℕ) :
    |Real.cos x - ∑ k ∈ Finset.range n,
        (-1 : ℝ) ^ k * x ^ (2 * k) / ((2 * k).factorial : ℝ)| ≤
      |x| ^ (2 * n) / ((2 * n).factorial : ℝ) := by
  have h := abs_cos_sub_partial_le_nonneg |x| (abs_nonneg x) hx n
  simpa only [Real.cos_abs, (even_two_mul _).pow_abs] using h

private theorem oddCoeff_antitone (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    Antitone (fun k : ℕ => y ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) := by
  apply antitone_nat_of_succ_le
  intro k
  apply div_le_div₀
  · positivity
  · exact pow_le_pow_of_le_one hy0 hy1 (by omega)
  · exact_mod_cast Nat.factorial_pos (2 * k + 1)
  · exact_mod_cast Nat.factorial_le (by omega : 2 * k + 1 ≤ 2 * (k + 1) + 1)

private theorem abs_sin_sub_partial_le_nonneg (x : ℝ) (hx0 : 0 ≤ x)
    (hx : x ≤ 1) (n : ℕ) :
    |Real.sin x - ∑ k ∈ Finset.range n,
        (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)| ≤
      x ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) := by
  have h := alternating_series_error_bound
    (fun k : ℕ => x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ))
    (oddCoeff_antitone x hx0 hx)
    (Real.hasSum_sinh x).summable n
  have hsin :
      (∑' k : ℕ, (-1 : ℝ) ^ k *
        (x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ))) = Real.sin x := by
    simpa [mul_div_assoc] using (Real.hasSum_sin x).tsum_eq
  rw [hsin] at h
  simpa [mul_div_assoc] using h

/-- The sine Taylor polynomial of every order has its sharp next-term
alternating-series error bound throughout `|x| ≤ 1`. -/
theorem abs_sin_sub_partial_le (x : ℝ) (hx : |x| ≤ 1) (n : ℕ) :
    |Real.sin x - ∑ k ∈ Finset.range n,
        (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)| ≤
      |x| ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) := by
  by_cases hx0 : 0 ≤ x
  · have hx1 : x ≤ 1 := by simpa [abs_of_nonneg hx0] using hx
    simpa [abs_of_nonneg hx0] using abs_sin_sub_partial_le_nonneg x hx0 hx1 n
  · have hxneg : x < 0 := lt_of_not_ge hx0
    have h := abs_sin_sub_partial_le_nonneg (-x) (by linarith)
      (by simpa [abs_of_neg hxneg] using hx) n
    have hsum :
        (∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * (-x) ^ (2 * k + 1) /
          ((2 * k + 1).factorial : ℝ)) =
          -(∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * x ^ (2 * k + 1) /
            ((2 * k + 1).factorial : ℝ)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro k _
      rw [(odd_two_mul_add_one k).neg_pow]
      ring
    rw [Real.sin_neg, hsum] at h
    simpa only [abs_of_neg hxneg, neg_sub_neg, abs_sub_comm] using h

end
end D5.S3.Analytic.Certified.TrigEnvelopePhaseReduction
end

/- ChirpedReplayArithmetic -/
section
/- Adapted from the-omega-institute/trureturing at commit 6b3acec2, distributed under Apache-2.0. -/

namespace ChirpedReplay

open scoped BigOperators
open D5.S3.Analytic.Certified.TrigEnvelopePhaseReduction
open scoped ComplexConjugate

def scale : ℤ := 2 ^ 64

theorem scale_pos : 0 < scale := by norm_num [scale]

abbrev IntComplex := ℤ × ℤ

namespace IntComplex

def mul (a b : IntComplex) : IntComplex :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

def conjugate (a : IntComplex) : IntComplex := (a.1, -a.2)

def floorPair (a : IntComplex) (d : ℤ) : IntComplex := (a.1 / d, a.2 / d)

def scalePair (k : ℤ) (a : IntComplex) : IntComplex := (k * a.1, k * a.2)

noncomputable def decode (s : ℝ) (a : IntComplex) : ℂ := ⟨(a.1 : ℝ) / s, (a.2 : ℝ) / s⟩

@[simp] theorem decode_add (s : ℝ) (a b : IntComplex) :
    decode s (a + b) = decode s a + decode s b := by
  apply Complex.ext <;> simp [decode, Complex.add_re, Complex.add_im, add_div]

@[simp] theorem decode_sum {ι : Type*} (s : ℝ) (t : Finset ι) (a : ι → IntComplex) :
    decode s (∑ i ∈ t, a i) = ∑ i ∈ t, decode s (a i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [decode, Complex.ext_iff]
  | insert i t hi ih => simp [Finset.sum_insert hi, ih]

@[simp] theorem decode_conjugate (s : ℝ) (a : IntComplex) :
    decode s (conjugate a) = conj (decode s a) := by
  apply Complex.ext <;> simp [decode, conjugate, neg_div]

theorem decode_mul {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) (a b : IntComplex) :
    decode (s * t) (mul a b) = decode s a * decode t b := by
  apply Complex.ext <;>
    simp only [decode, mul, Complex.mul_re, Complex.mul_im, Int.cast_sub, Int.cast_add,
      Int.cast_mul] <;>
    field_simp <;> ring

theorem decode_scalePair (s : ℝ) (a : IntComplex) {k : ℤ} (hk : k ≠ 0) :
    decode ((k : ℝ) * s) (scalePair k a) = decode s a := by
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  apply Complex.ext <;> simp [decode, scalePair, mul_div_mul_left _ _ hkR]

theorem decode_mulScale (s t : ℝ) (a : IntComplex) :
    decode (t * s) a = t⁻¹ • decode s a := by
  apply Complex.ext <;> simp only [decode, Complex.smul_re, Complex.smul_im, smul_eq_mul, div_mul_eq_div_div,
    div_eq_mul_inv] <;> ring

theorem mul_sum_left {ι : Type*} (t : Finset ι) (a : ι → IntComplex) (b : IntComplex) :
    mul (∑ i ∈ t, a i) b = ∑ i ∈ t, mul (a i) b := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [mul]
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    apply Prod.ext <;> simp [mul, add_mul] <;> ring

end IntComplex

open IntComplex (decode floorPair scalePair)

/-- The remainder proof applies to signed numerators, including negative exact multiples. -/
theorem signed_floor_error (a d : ℤ) (hd : 0 < d) :
    0 ≤ (a : ℝ) / (d : ℝ) - ((a / d : ℤ) : ℝ) ∧
    (a : ℝ) / (d : ℝ) - ((a / d : ℤ) : ℝ) < 1 := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hdec : ((a % d : ℤ) : ℝ) + ((a / d : ℤ) : ℝ) * (d : ℝ) = (a : ℝ) := by
    exact_mod_cast Int.emod_add_ediv_mul a d
  have hrem0 : (0 : ℝ) ≤ ((a % d : ℤ) : ℝ) := by
    exact_mod_cast Int.emod_nonneg a hd.ne'
  have hremd : ((a % d : ℤ) : ℝ) < d := by exact_mod_cast Int.emod_lt_of_pos a hd
  rw [show (a : ℝ) / (d : ℝ) - ((a / d : ℤ) : ℝ) =
      ((a % d : ℤ) : ℝ) / (d : ℝ) by
    apply (eq_div_iff hdR.ne').2
    field_simp <;> nlinarith]
  exact ⟨div_nonneg hrem0 hdR.le, (div_lt_one hdR).2 hremd⟩

theorem abs_scaled_floor_error (a d : ℤ) (hd : 0 < d) {s : ℝ} (hs : 0 < s) :
    |((a / d : ℤ) : ℝ) / s - (a : ℝ) / ((d : ℝ) * s)| ≤ 1 / s := by
  rw [div_mul_eq_div_div, ← sub_div, abs_div, abs_of_pos hs, abs_sub_comm,
    abs_of_nonneg (signed_floor_error a d hd).1]
  exact div_le_div_of_nonneg_right (signed_floor_error a d hd).2.le hs.le

theorem norm_decode_floor_le (a : IntComplex) {d : ℤ} (hd : 0 < d) {s : ℝ} (hs : 0 < s) :
    ‖decode s (floorPair a d) - decode ((d : ℝ) * s) a‖ ≤ 2 / s := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [decode, floorPair, Complex.sub_re, Complex.sub_im]
  calc
    _ ≤ 1 / s + 1 / s :=
      add_le_add (abs_scaled_floor_error a.1 d hd hs) (abs_scaled_floor_error a.2 d hd hs)
    _ = 2 / s := by rw [← add_div]; norm_num

/-- Exact complex products can be accumulated before the next rounding. -/
theorem mul_error_le (a b z w : ℂ) {e₁ e₂ M₁ M₂ : ℝ}
    (ha : ‖a - z‖ ≤ e₁) (hb : ‖b - w‖ ≤ e₂)
    (hz : ‖z‖ ≤ M₁) (hw : ‖w‖ ≤ M₂) :
    ‖a * b - z * w‖ ≤ M₂ * e₁ + (M₁ + e₁) * e₂ := by
  have ha' : ‖a‖ ≤ M₁ + e₁ := calc
    ‖a‖ = ‖z + (a - z)‖ := by rw [add_comm, sub_add_cancel]
    _ ≤ ‖z‖ + ‖a - z‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hz ha
  rw [show a * b - z * w = (a - z) * w + a * (b - w) by ring]
  calc
    _ ≤ ‖(a - z) * w‖ + ‖a * (b - w)‖ := norm_add_le _ _
    _ = ‖a - z‖ * ‖w‖ + ‖a‖ * ‖b - w‖ := by simp only [norm_mul]
    _ ≤ _ := by
      rw [mul_comm M₂ e₁]
      exact add_le_add
        (mul_le_mul ha hw (norm_nonneg _) ((norm_nonneg (a - z)).trans ha))
        (mul_le_mul ha' hb (norm_nonneg _) ((norm_nonneg a).trans ha'))

theorem norm_sum_error_le {ι E : Type*} [SeminormedAddCommGroup E]
    (t : Finset ι) (a x : ι → E) {e : ℝ}
    (h : ∀ i ∈ t, ‖a i - x i‖ ≤ e) :
    ‖(∑ i ∈ t, a i) - ∑ i ∈ t, x i‖ ≤ (t.card : ℝ) * e := by
  rw [← Finset.sum_sub_distrib]
  exact (norm_sum_le t _).trans (by
    simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum h)

def roundedSquare (s : ℤ) (a : IntComplex) : IntComplex :=
  floorPair (IntComplex.mul a a) s

theorem roundedSquare_error {s : ℤ} (hs : 0 < s) (a : IntComplex) (z : ℂ) {e : ℝ}
    (ha : ‖decode s a - z‖ ≤ e) (hz : ‖z‖ = 1) :
    ‖decode s (roundedSquare s a) - z ^ 2‖ ≤ 2 / (s : ℝ) + 2 * e + e ^ 2 := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hr := norm_decode_floor_le (IntComplex.mul a a) hs hsR
  rw [IntComplex.decode_mul hsR.ne' hsR.ne'] at hr
  have hp := mul_error_le (decode s a) (decode s a) z z ha ha hz.le hz.le
  rw [← pow_two z] at hp
  calc
    _ ≤ ‖decode s (roundedSquare s a) - decode s a * decode s a‖ +
        ‖decode s a * decode s a - z ^ 2‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 2 / (s : ℝ) + (1 * e + (1 + e) * e) := add_le_add hr hp
    _ = _ := by ring

section Roots

def piLo : ℤ := 314159265358979323846
def piHi : ℤ := 314159265358979323847
def piDen : ℤ := 10 ^ 20

def taylorDen (b : ℤ) (p : ℕ) : ℤ := ((22 + p).factorial : ℤ) * b ^ (22 + p)

def taylorNumerator (a b : ℤ) (p : ℕ) : ℤ :=
  ∑ k ∈ Finset.range 12, (-1 : ℤ) ^ k *
    (((22 + p).factorial / (2 * k + p).factorial : ℕ) : ℤ) *
    a ^ (2 * k + p) * b ^ (22 + p - (2 * k + p))

def taylorFloor (s a b : ℤ) (p : ℕ) : ℤ := (s * taylorNumerator a b p) / taylorDen b p

noncomputable def taylor (x : ℝ) (p : ℕ) : ℝ :=
  ∑ k ∈ Finset.range 12, (-1 : ℝ) ^ k * x ^ (2 * k + p) / ((2 * k + p).factorial : ℝ)

private theorem taylorDen_pos {b : ℤ} (hb : 0 < b) (p : ℕ) : 0 < taylorDen b p := by
  have hp : (0 : ℤ) < ((22 + p).factorial : ℤ) := by exact_mod_cast Nat.factorial_pos (22 + p)
  exact mul_pos hp (pow_pos hb _)

theorem taylor_ratio (a b : ℤ) (hb : 0 < b) (p : ℕ) :
    (taylorNumerator a b p : ℝ) / (taylorDen b p : ℝ) = taylor ((a : ℝ) / (b : ℝ)) p := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  unfold taylorNumerator taylorDen taylor
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  have hklt := Finset.mem_range.mp hk
  have hdeg : 2 * k + p ≤ 22 + p := by omega
  have hpow : (b : ℝ) ^ (22 + p) =
      (b : ℝ) ^ (2 * k + p) * (b : ℝ) ^ (22 + p - (2 * k + p)) := by
    rw [← pow_add, Nat.add_sub_of_le hdeg]
  have hfac : (0 : ℝ) < ((2 * k + p).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (2 * k + p)
  have hlast : (0 : ℝ) < ((22 + p).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (22 + p)
  rw [Nat.cast_div (Nat.factorial_dvd_factorial hdeg) hfac.ne', div_pow, hpow]
  field_simp <;> ring

theorem taylorFloor_error {s b : ℤ} (hs : 0 < s) (hb : 0 < b) (a : ℤ) (p : ℕ) :
    |(taylorFloor s a b p : ℝ) / (s : ℝ) - taylor ((a : ℝ) / (b : ℝ)) p| ≤
      1 / (s : ℝ) := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have h := abs_scaled_floor_error (s * taylorNumerator a b p) (taylorDen b p)
    (taylorDen_pos hb p) hsR
  rw [Int.cast_mul, mul_comm (taylorDen b p : ℝ),
    mul_div_mul_left _ _ hsR.ne', taylor_ratio a b hb p] at h
  exact h

noncomputable def unitPhase (x : ℝ) : ℂ := Complex.exp (Complex.I * (x : ℂ))

private theorem phase_chord_le (x y : ℝ) : ‖unitPhase x - unitPhase y‖ ≤ |x - y| := by
  unfold unitPhase
  have hfactor : Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ)) =
      Complex.exp (Complex.I * (y : ℂ)) * (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) := by
    have harg : Complex.I * (y : ℂ) + Complex.I * ((x - y : ℝ) : ℂ) =
        Complex.I * (x : ℂ) := by push_cast; ring
    rw [mul_sub, ← Complex.exp_add, harg, mul_one]
  rw [hfactor, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  simpa only [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := x - y)

def rootStart {n : ℕ} (j : Fin n) : IntComplex :=
  let a := piLo * (j.val : ℤ)
  let b := 4 * (n : ℤ) * piDen
  (taylorFloor scale a b 0, taylorFloor scale a b 1)

def root {n : ℕ} (j : Fin n) : IntComplex :=
  roundedSquare scale (roundedSquare scale (roundedSquare scale (rootStart j)))

private theorem rootStart_error {n : ℕ} (j : Fin n) :
    ‖decode scale (rootStart j) - unitPhase (Real.pi * (j.val : ℝ) / (4 * n))‖ ≤
      3 / (scale : ℝ) := by
  let a : ℤ := piLo * (j.val : ℤ)
  let b : ℤ := 4 * (n : ℤ) * piDen
  let x : ℝ := (a : ℝ) / (b : ℝ)
  let theta : ℝ := Real.pi * (j.val : ℝ) / (4 * n)
  let u : ℝ := (j.val : ℝ) / (4 * n)
  let pol : ℂ := ⟨taylor x 0, taylor x 1⟩
  have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hden : 0 < piDen := by norm_num [piDen]
  have hb : 0 < b := by dsimp [b]; positivity
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hu : u ≤ 1 / 4 := by
    have hj : (j.val : ℝ) ≤ n := by exact_mod_cast j.isLt.le
    calc
      u ≤ (n : ℝ) / (4 * n) := div_le_div_of_nonneg_right hj (by positivity)
      _ = 1 / 4 := by field_simp
  have hx : x = ((piLo : ℝ) / (piDen : ℝ)) * u := by
    have hdenR : (0 : ℝ) < piDen := by exact_mod_cast hden
    dsimp [x, a, b, u]
    push_cast
    field_simp <;> ring
  have ht : theta = Real.pi * u := by dsimp [theta, u]; ring
  have hx0 : 0 ≤ x := by
    rw [hx]
    exact mul_nonneg (by norm_num [piLo, piDen]) hu0
  have hx8 : x ≤ 4 / 5 := by
    calc
      x ≤ ((piLo : ℝ) / (piDen : ℝ)) * (1 / 4) := by
        rw [hx]
        exact mul_le_mul_of_nonneg_left hu (by norm_num [piLo, piDen])
      _ ≤ _ := by norm_num [piLo, piDen]
  have hpi0 : (piLo : ℝ) / (piDen : ℝ) ≤ Real.pi := by
    have h := Real.pi_gt_d20.le
    norm_num [piLo, piDen] at h ⊢
    exact h
  have hpi1 : Real.pi ≤ (piHi : ℝ) / (piDen : ℝ) := by
    have h := Real.pi_lt_d20.le
    norm_num [piHi, piDen] at h ⊢
    exact h
  have hgap : |theta - x| ≤ 1 / (4 * (piDen : ℝ)) := by
    rw [ht, hx, ← sub_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hpi0), abs_of_nonneg hu0]
    calc
      _ ≤ ((piHi : ℝ) / (piDen : ℝ) - (piLo : ℝ) / (piDen : ℝ)) * (1 / 4) := by
        exact mul_le_mul (sub_le_sub_right hpi1 _) hu hu0
          (sub_nonneg.mpr (hpi0.trans hpi1))
      _ = _ := by norm_num [piLo, piHi, piDen]
  have hxabs : |x| ≤ 1 := by
    rw [abs_of_nonneg hx0]
    exact hx8.trans (by norm_num)
  have hcos := abs_cos_sub_partial_le x hxabs 12
  have hsin := abs_sin_sub_partial_le x hxabs 12
  have hpoly : ‖pol - unitPhase x‖ ≤
      (4 / 5 : ℝ) ^ 24 / (Nat.factorial 24 : ℝ) + (4 / 5 : ℝ) ^ 25 / (Nat.factorial 25 : ℝ) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp [pol, unitPhase, Complex.exp_re, Complex.exp_im, Complex.mul_re, Complex.mul_im,
      abs_sub_comm (taylor x 0) (Real.cos x), abs_sub_comm (taylor x 1) (Real.sin x)]
    apply add_le_add
    · calc
        |Real.cos x - taylor x 0| ≤ |x| ^ 24 / (Nat.factorial 24 : ℝ) := by
          simpa [taylor] using hcos
        _ ≤ _ := div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (abs_nonneg x) (by rwa [abs_of_nonneg hx0]) _) (by positivity)
    · calc
        |Real.sin x - taylor x 1| ≤ |x| ^ 25 / (Nat.factorial 25 : ℝ) := by
          simpa [taylor] using hsin
        _ ≤ _ := div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (abs_nonneg x) (by rwa [abs_of_nonneg hx0]) _) (by positivity)
  have hround : ‖decode scale (rootStart j) - pol‖ ≤ 2 / (scale : ℝ) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    change |(taylorFloor scale a b 0 : ℝ) / (scale : ℝ) - taylor x 0| +
      |(taylorFloor scale a b 1 : ℝ) / (scale : ℝ) - taylor x 1| ≤ _
    calc
      _ ≤ 1 / (scale : ℝ) + 1 / (scale : ℝ) :=
        add_le_add (taylorFloor_error scale_pos hb a 0) (taylorFloor_error scale_pos hb a 1)
      _ = 2 / (scale : ℝ) := by rw [← add_div]; norm_num
  have hchord : ‖unitPhase x - unitPhase theta‖ ≤ 1 / (4 * (piDen : ℝ)) := by
    rw [norm_sub_rev]
    exact (phase_chord_le theta x).trans hgap
  calc
    _ ≤ ‖decode scale (rootStart j) - pol‖ + ‖pol - unitPhase theta‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 2 / (scale : ℝ) + (‖pol - unitPhase x‖ + ‖unitPhase x - unitPhase theta‖) :=
      add_le_add hround (norm_sub_le_norm_sub_add_norm_sub _ _ _)
    _ ≤ _ := by
      have hbudget : 2 / (scale : ℝ) +
          ((4 / 5 : ℝ) ^ 24 / (Nat.factorial 24 : ℝ) + (4 / 5 : ℝ) ^ 25 / (Nat.factorial 25 : ℝ) +
            1 / (4 * (piDen : ℝ))) ≤ 3 / (scale : ℝ) := by
        norm_num [scale, piDen, Nat.factorial]
      exact (add_le_add le_rfl (add_le_add hpoly hchord)).trans hbudget

/-- Python's root entry, including each of its three signed divisions. -/
theorem root_error {n : ℕ} (j : Fin n) :
    ‖decode scale (root j) - unitPhase (2 * Real.pi * (j.val : ℝ) / n)‖ ≤
      45 / (scale : ℝ) := by
  let theta : ℝ := Real.pi * (j.val : ℝ) / (4 * n)
  let z := unitPhase theta
  let a := rootStart j
  let b := roundedSquare scale a
  let c := roundedSquare scale b
  have hz : ‖z‖ = 1 := Complex.norm_exp_I_mul_ofReal theta
  have h₁ : ‖decode scale b - z ^ 2‖ ≤ 9 / (scale : ℝ) :=
    (roundedSquare_error scale_pos a z (rootStart_error j) hz).trans (by norm_num [scale])
  have hz₂ : ‖z ^ 2‖ = 1 := by rw [norm_pow, hz, one_pow]
  have h₂ : ‖decode scale c - (z ^ 2) ^ 2‖ ≤ 21 / (scale : ℝ) :=
    (roundedSquare_error scale_pos b (z ^ 2) h₁ hz₂).trans (by norm_num [scale])
  have hz₄ : ‖(z ^ 2) ^ 2‖ = 1 := by rw [norm_pow, hz₂, one_pow]
  have h₃ := (roundedSquare_error scale_pos c ((z ^ 2) ^ 2) h₂ hz₄).trans
    (show 2 / (scale : ℝ) + 2 * (21 / (scale : ℝ)) + (21 / (scale : ℝ)) ^ 2 ≤
      45 / (scale : ℝ) by norm_num [scale])
  have hphase : ((z ^ 2) ^ 2) ^ 2 = unitPhase (2 * Real.pi * (j.val : ℝ) / n) := by
    rw [← pow_mul, ← pow_mul]
    change unitPhase theta ^ (8 : ℕ) = _
    unfold unitPhase
    rw [← Complex.exp_nat_mul]
    congr 1
    have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt).ne'
    dsimp [theta]
    push_cast
    field_simp <;> ring
  rw [hphase] at h₃
  exact h₃

end Roots

section Cayley

def cayleyDen (a b : ℤ) : ℤ := a ^ 2 + b ^ 2

def cayleyNumerator (a b s : ℤ) : IntComplex :=
  (s * (b ^ 2 - a ^ 2), s * 2 * a * b)

def slopeNumerator (a b s : ℤ) : IntComplex :=
  (-s * 4 * (a * b) * b ^ 2, s * 2 * b ^ 2 * (b ^ 2 - a ^ 2))

def roundedCayley (a b s : ℤ) : IntComplex :=
  floorPair (scalePair scale (cayleyNumerator a b s)) (cayleyDen a b)

def roundedSlope (a b s : ℤ) : IntComplex :=
  floorPair (scalePair scale (slopeNumerator a b s)) (cayleyDen a b ^ 2)

noncomputable def cayley (t : ℝ) (s : ℤ) : ℂ :=
  (s : ℂ) * (1 + Complex.I * (t : ℂ)) / (1 - Complex.I * (t : ℂ))

noncomputable def cayleySlope (t : ℝ) (s : ℤ) : ℂ :=
  2 * (s : ℂ) * Complex.I / (1 - Complex.I * (t : ℂ)) ^ 2

private theorem cayleyDivisor_ne_zero (t : ℝ) : (1 - Complex.I * (t : ℂ)) ≠ 0 := by
  intro h
  have h' := congrArg Complex.re h
  simp [Complex.sub_re, Complex.mul_re] at h'

theorem cayley_error (a b s : ℤ) (hb : 0 < b) :
    ‖decode scale (roundedCayley a b s) - cayley ((a : ℝ) / (b : ℝ)) s‖ ≤ 2 / (scale : ℝ) ∧
      ‖decode scale (roundedSlope a b s) - cayleySlope ((a : ℝ) / (b : ℝ)) s‖ ≤
        2 / (scale : ℝ) := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hd : 0 < cayleyDen a b := by
    unfold cayleyDen
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hb _)
  have hdR : (0 : ℝ) < (a : ℝ) ^ 2 + (b : ℝ) ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hbR _)
  have hsR : (0 : ℝ) < scale := by exact_mod_cast scale_pos
  have hdiv := cayleyDivisor_ne_zero ((a : ℝ) / (b : ℝ))
  have hp : decode (cayleyDen a b : ℝ) (cayleyNumerator a b s) =
      cayley ((a : ℝ) / (b : ℝ)) s := by
    unfold cayley
    apply (eq_div_iff hdiv).2
    apply Complex.ext <;>
      simp [decode, cayleyDen, cayleyNumerator, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im] <;>
      push_cast <;> field_simp <;> ring
  have hq : decode ((cayleyDen a b ^ 2 : ℤ) : ℝ) (slopeNumerator a b s) =
      cayleySlope ((a : ℝ) / (b : ℝ)) s := by
    unfold cayleySlope
    apply (eq_div_iff (pow_ne_zero 2 hdiv)).2
    apply Complex.ext <;>
      simp [decode, cayleyDen, slopeNumerator, pow_two, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im] <;>
      push_cast <;> field_simp <;> ring
  constructor
  · have h := norm_decode_floor_le (scalePair scale (cayleyNumerator a b s)) hd hsR
    rwa [mul_comm (cayleyDen a b : ℝ), IntComplex.decode_scalePair _ _ scale_pos.ne', hp] at h
  · have h := norm_decode_floor_le (scalePair scale (slopeNumerator a b s)) (pow_pos hd 2) hsR
    rwa [mul_comm ((cayleyDen a b ^ 2 : ℤ) : ℝ),
      IntComplex.decode_scalePair _ _ scale_pos.ne', hq] at h

theorem cayley_norm_bounds (t : ℝ) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    ‖cayley t s‖ = 1 ∧ ‖cayleySlope t s‖ ≤ 2 := by
  have hsign : ‖(s : ℂ)‖ = 1 := by rcases hs with rfl | rfl <;> simp
  have hm : ‖1 - Complex.I * (t : ℂ)‖ ^ 2 = 1 + t ^ 2 := by
    rw [Complex.sq_norm]
    simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.sub_re,
      Complex.sub_im, pow_two]
  have hp : ‖1 + Complex.I * (t : ℂ)‖ ^ 2 = 1 + t ^ 2 := by
    rw [Complex.sq_norm]
    simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, pow_two]
  have heq : ‖1 + Complex.I * (t : ℂ)‖ = ‖1 - Complex.I * (t : ℂ)‖ := by
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hp.trans hm.symm)
  constructor
  · rw [cayley, norm_div, norm_mul, hsign, one_mul, heq,
      div_self (norm_ne_zero_iff.mpr (cayleyDivisor_ne_zero t))]
  · rw [cayleySlope, norm_div, norm_mul, norm_mul, hsign, Complex.norm_I, mul_one, mul_one,
      norm_pow, hm]
    have hden : (1 : ℝ) ≤ 1 + t ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    rw [Complex.norm_two]
    exact div_le_self (by norm_num) hden

end Cayley

section Seeds

private theorem scale_real_pos : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast scale_pos

/-- Round a whole seed sum, maintained at S², once after division by n. -/
theorem roundedAverage_error {n : ℕ} (hn : 0 < n)
    (u : IntComplex) (a x : Fin n → ℂ) {e : ℝ}
    (hu : decode ((scale : ℝ) ^ 2) u = ∑ i, a i)
    (h : ∀ i, ‖a i - x i‖ ≤ e) :
    ‖decode scale (floorPair u ((n : ℤ) * scale)) -
      (n : ℝ)⁻¹ • (∑ i, x i)‖ ≤ 2 / (scale : ℝ) + e := by
  have hnZ : (0 : ℤ) < n := by exact_mod_cast hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hfloor := norm_decode_floor_le u (mul_pos hnZ scale_pos) scale_real_pos
  have hdecode : decode ((((n : ℤ) * scale : ℤ) : ℝ) * (scale : ℝ)) u =
      (n : ℝ)⁻¹ • (∑ i, a i) := by
    rw [show (((n : ℤ) * scale : ℤ) : ℝ) * (scale : ℝ) = (n : ℝ) * (scale : ℝ) ^ 2 by
      push_cast; ring, IntComplex.decode_mulScale, hu]
  rw [hdecode] at hfloor
  have hsum : ‖(∑ i, a i) - ∑ i, x i‖ ≤ (n : ℝ) * e := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      norm_sum_error_le Finset.univ a x (fun i _ => h i)
  have havg : ‖(n : ℝ)⁻¹ • (∑ i, a i) - (n : ℝ)⁻¹ • (∑ i, x i)‖ ≤ e := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hnR.le)]
    calc
      _ ≤ (n : ℝ)⁻¹ * ((n : ℝ) * e) := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hnR.le)
      _ = e := by rw [← mul_assoc, inv_mul_cancel₀ hnR.ne', one_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hfloor havg)

/-- Each integer orbit coefficient can be multiplied once after its root sum.
The fiber of a distinguished label can carry the fixed zero-frequency term. -/
theorem orbit_products_eq_frequency_sum {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (t : Finset ι) (orbit : ι → κ) (roots : ι → IntComplex) (factors : κ → IntComplex) :
    (∑ k, IntComplex.mul (∑ i ∈ t with orbit i = k, roots i) (factors k)) =
      ∑ i ∈ t, IntComplex.mul (roots i) (factors (orbit i)) := by
  rw [← Finset.sum_fiberwise t orbit (fun i => IntComplex.mul (roots i) (factors (orbit i)))]
  apply Finset.sum_congr rfl
  intro k _
  rw [IntComplex.mul_sum_left]
  apply Finset.sum_congr rfl
  intro i hi
  rw [(Finset.mem_filter.mp hi).2]

/-- The zero-frequency factor can use exact 1. Inactive slopes can use exact 0. -/
theorem chirpedSeed_error {n : ℕ} (hn : 0 < n) (u : IntComplex)
    (roots factors : Fin n → IntComplex) (z w : Fin n → ℂ)
    (hz : ∀ i, ‖z i‖ ≤ 1) (hr : ∀ i, ‖decode scale (roots i) - z i‖ ≤ 45 / (scale : ℝ))
    (hw : ∀ i, ‖decode scale (factors i) - w i‖ ≤ 2 / (scale : ℝ))
    (hu : u = ∑ i, IntComplex.mul (roots i) (factors i)) :
    (∀ i, ‖w i‖ ≤ 1) →
      ‖decode scale (floorPair u ((n : ℤ) * scale)) -
        (n : ℝ)⁻¹ • (∑ i, z i * w i)‖ ≤ 52 / (scale : ℝ) := by
  intro hwNorm
  have ha : decode ((scale : ℝ) ^ 2) u = ∑ i, decode scale (roots i) * decode scale (factors i) := by
    rw [hu, IntComplex.decode_sum, pow_two]
    simp only [IntComplex.decode_mul scale_real_pos.ne' scale_real_pos.ne']
  refine (roundedAverage_error hn u _ _ ha
    (e := 45 / (scale : ℝ) + (1 + 45 / (scale : ℝ)) * (2 / (scale : ℝ))) ?_).trans
      (by norm_num [scale])
  intro i
  simpa only [one_mul] using
    mul_error_le _ _ _ _ (hr i) (hw i) (hz i) (hwNorm i)

theorem chirpedSlope_error {n : ℕ} (hn : 0 < n) (u : IntComplex)
    (roots slopes : Fin n → IntComplex) (z w : Fin n → ℂ)
    (hz : ∀ i, ‖z i‖ ≤ 1) (hwNorm : ∀ i, ‖w i‖ ≤ 2)
    (hr : ∀ i, ‖decode scale (roots i) - z i‖ ≤ 45 / (scale : ℝ))
    (hw : ∀ i, ‖decode scale (slopes i) - w i‖ ≤ 2 / (scale : ℝ))
    (hu : u = ∑ i, IntComplex.mul (roots i) (slopes i)) :
    ‖decode scale (floorPair u ((n : ℤ) * scale)) -
      (n : ℝ)⁻¹ • (∑ i, z i * w i)‖ ≤ 97 / (scale : ℝ) := by
  have ha : decode ((scale : ℝ) ^ 2) u = ∑ i, decode scale (roots i) * decode scale (slopes i) := by
    rw [hu, IntComplex.decode_sum, pow_two]
    simp only [IntComplex.decode_mul scale_real_pos.ne' scale_real_pos.ne']
  refine (roundedAverage_error hn u _ _ ha
    (e := 2 * (45 / (scale : ℝ)) + (1 + 45 / (scale : ℝ)) * (2 / (scale : ℝ))) ?_).trans
      (by norm_num [scale])
  intro i
  exact mul_error_le _ _ _ _ (hr i) (hw i) (hz i) (hwNorm i)

def unchirpedSeed (d : Fin 73) (phase : IntComplex) : IntComplex :=
  ((if d = 0 then scale else 0), 0) + floorPair (phase - (scale, 0)) 73

def unchirpedSlope (slope : IntComplex) : IntComplex := floorPair slope 73

noncomputable def unchirpedSeedExact (d : Fin 73) (q : ℂ) : ℂ :=
  (if d = 0 then 1 else 0) + (73 : ℝ)⁻¹ • (q - 1)

/-- The uniform offset is rounded once. The exact indicator is added at scale S. -/
theorem unchirpedSeed_error (d : Fin 73) (phase : IntComplex) (q : ℂ)
    (hq : ‖decode scale phase - q‖ ≤ 2 / (scale : ℝ)) :
    ‖decode scale (unchirpedSeed d phase) - unchirpedSeedExact d q‖ ≤
      52 / (scale : ℝ) := by
  have hunit : decode scale (scale, 0) = 1 := by
    apply Complex.ext <;> simp [decode, scale_real_pos.ne']
  have hshift : decode scale (phase - (scale, 0)) = decode scale phase - 1 := by
    rw [← hunit]
    apply Complex.ext <;> simp [decode, Complex.sub_re, Complex.sub_im, sub_div]
  have hind : decode scale ((if d = 0 then scale else 0), 0) =
      (if d = 0 then (1 : ℂ) else 0) := by
    by_cases hd : d = 0
    · simpa only [hd, if_true] using hunit
    · simp [hd, decode, Complex.ext_iff]
  have hfloor := norm_decode_floor_le (phase - (scale, 0)) (by norm_num : (0 : ℤ) < 73)
    scale_real_pos
  rw [Int.cast_ofNat, IntComplex.decode_mulScale, hshift] at hfloor
  have herr : ‖(73 : ℝ)⁻¹ • (decode scale phase - 1) - (73 : ℝ)⁻¹ • (q - 1)‖ ≤
      (73 : ℝ)⁻¹ * (2 / (scale : ℝ)) := by
    rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hq (by positivity)
  rw [unchirpedSeed, unchirpedSeedExact, IntComplex.decode_add, hind, add_sub_add_left_eq_sub]
  exact ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hfloor herr)).trans
    (by norm_num [scale])

theorem unchirpedSlope_error (slope : IntComplex) (q' : ℂ)
    (hq : ‖decode scale slope - q'‖ ≤ 2 / (scale : ℝ)) :
    ‖decode scale (unchirpedSlope slope) - (73 : ℝ)⁻¹ • q'‖ ≤ 97 / (scale : ℝ) := by
  have hfloor := norm_decode_floor_le slope (by norm_num : (0 : ℤ) < 73) scale_real_pos
  rw [Int.cast_ofNat, IntComplex.decode_mulScale] at hfloor
  have herr : ‖(73 : ℝ)⁻¹ • decode scale slope - (73 : ℝ)⁻¹ • q'‖ ≤
      (73 : ℝ)⁻¹ * (2 / (scale : ℝ)) := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hq (by positivity)
  exact ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hfloor herr)).trans
    (by norm_num [scale])

end Seeds

section Correlations

def correlationInt {n : ℕ} (a b : Fin n → IntComplex) : IntComplex :=
  ∑ d, IntComplex.mul (IntComplex.conjugate (a d)) (b d)

noncomputable def correlation {n : ℕ} (a b : Fin n → ℂ) : ℂ :=
  ∑ d, conj (a d) * b d

private theorem decode_correlationInt {n : ℕ} (a b : Fin n → IntComplex) :
    decode ((scale : ℝ) ^ 2) (correlationInt a b) =
      correlation (fun d => decode scale (a d)) (fun d => decode scale (b d)) := by
  simp only [correlationInt, correlation, IntComplex.decode_sum, pow_two,
    IntComplex.decode_mul scale_real_pos.ne' scale_real_pos.ne', IntComplex.decode_conjugate]

private theorem correlation_error {n : ℕ} (a b : Fin n → IntComplex) (x y : Fin n → ℂ)
    {e₁ e₂ M₁ M₂ : ℝ}
    (ha : ∀ d, ‖decode scale (a d) - x d‖ ≤ e₁)
    (hb : ∀ d, ‖decode scale (b d) - y d‖ ≤ e₂)
    (hx : ∀ d, ‖x d‖ ≤ M₁) (hy : ∀ d, ‖y d‖ ≤ M₂) :
    ‖decode ((scale : ℝ) ^ 2) (correlationInt a b) - correlation x y‖ ≤
      (n : ℝ) * (M₂ * e₁ + (M₁ + e₁) * e₂) := by
  rw [decode_correlationInt]
  unfold correlation
  have hsum := norm_sum_error_le Finset.univ (fun d => conj (decode scale (a d)) * decode scale (b d))
    (fun d => conj (x d) * y d) (fun d _ => mul_error_le _ _ _ _
      (by simpa only [← map_sub, Complex.norm_conj] using ha d)
      (hb d) (by simpa only [Complex.norm_conj] using hx d) (hy d))
  simpa only [Finset.card_univ, Fintype.card_fin] using hsum

theorem correlation_value_error {n : ℕ} (a b : Fin n → IntComplex) (x y : Fin n → ℂ)
    (ha : ∀ d, ‖decode scale (a d) - x d‖ ≤ 52 / (scale : ℝ))
    (hb : ∀ d, ‖decode scale (b d) - y d‖ ≤ 52 / (scale : ℝ))
    (hx : ∀ d, ‖x d‖ ≤ 1) (hy : ∀ d, ‖y d‖ ≤ 1) :
    ‖decode ((scale : ℝ) ^ 2) (correlationInt a b) - correlation x y‖ ≤
      120 * (n : ℝ) / (scale : ℝ) := by
  refine (correlation_error a b x y ha hb hx hy).trans ?_
  calc
    _ ≤ (n : ℝ) * (120 / (scale : ℝ)) :=
      mul_le_mul_of_nonneg_left (by norm_num [scale]) (Nat.cast_nonneg n)
    _ = _ := by ring

/-- Both contributions are retained even when the same parameter acts on both sides. -/
theorem correlation_slope_error {n : ℕ} (a b da db : Fin n → IntComplex)
    (x y dx dy : Fin n → ℂ)
    (ha : ∀ d, ‖decode scale (a d) - x d‖ ≤ 52 / (scale : ℝ))
    (hb : ∀ d, ‖decode scale (b d) - y d‖ ≤ 52 / (scale : ℝ))
    (hda : ∀ d, ‖decode scale (da d) - dx d‖ ≤ 97 / (scale : ℝ))
    (hdb : ∀ d, ‖decode scale (db d) - dy d‖ ≤ 97 / (scale : ℝ))
    (hx : ∀ d, ‖x d‖ ≤ 1) (hy : ∀ d, ‖y d‖ ≤ 1)
    (hdx : ∀ d, ‖dx d‖ ≤ 2) (hdy : ∀ d, ‖dy d‖ ≤ 2) :
    ‖decode ((scale : ℝ) ^ 2) (correlationInt da b + correlationInt a db) -
      (correlation dx y + correlation x dy)‖ ≤ 420 * (n : ℝ) / (scale : ℝ) := by
  have hleft := correlation_error da b dx y hda hb hdx hy
  have hright := correlation_error a db x dy ha hdb hx hdy
  rw [IntComplex.decode_add, add_sub_add_comm]
  refine (norm_add_le _ _).trans ((add_le_add hleft hright).trans ?_)
  rw [← mul_add]
  calc
    _ ≤ (n : ℝ) * (420 / (scale : ℝ)) :=
      mul_le_mul_of_nonneg_left (by norm_num [scale]) (Nat.cast_nonneg n)
    _ = _ := by ring

def projectInt (imag : Bool) (z : IntComplex) : ℤ := if imag then z.2 else z.1

noncomputable def project (imag : Bool) (z : ℂ) : ℝ := if imag then z.im else z.re

/-- Convert the projected error directly to the cleared integer units of a row check. -/
theorem projected_error {n : ℕ} (imag : Bool) (u : IntComplex) (z : ℂ) (b : ℝ)
    (h : ‖decode ((scale : ℝ) ^ 2) u - z‖ ≤ b * (n : ℝ) / (scale : ℝ)) :
    |(scale : ℝ) ^ 2 * project imag z - (projectInt imag u : ℝ)| ≤ b * (n : ℝ) * (scale : ℝ) := by
  let S : ℝ := scale
  have hS : 0 < S := scale_real_pos
  have hS0 : S ≠ 0 := hS.ne'
  have hcoord :
      |(projectInt imag u : ℝ) / S ^ 2 - project imag z| ≤ b * (n : ℝ) / S := by
    cases imag
    · exact (Complex.abs_re_le_norm (decode (S ^ 2) u - z)).trans h
    · exact (Complex.abs_im_le_norm (decode (S ^ 2) u - z)).trans h
  calc
    _ = S ^ 2 * |(projectInt imag u : ℝ) / S ^ 2 - project imag z| := by
      have heq : S ^ 2 * ((projectInt imag u : ℝ) / S ^ 2 - project imag z) =
          - (S ^ 2 * project imag z - (projectInt imag u : ℝ)) := by
        field_simp <;> ring
      change |S ^ 2 * project imag z - (projectInt imag u : ℝ)| = _
      calc
        _ = |S ^ 2 * ((projectInt imag u : ℝ) / S ^ 2 - project imag z)| := by
          rw [heq, abs_neg]
        _ = _ := by rw [abs_mul, abs_of_pos (pow_pos hS 2)]
    _ ≤ S ^ 2 * (b * (n : ℝ) / S) := mul_le_mul_of_nonneg_left hcoord (sq_nonneg _)
    _ = _ := by
      change S ^ 2 * (b * (n : ℝ) / S) = b * (n : ℝ) * S
      field_simp <;> ring

end Correlations

end ChirpedReplay
end

/- RootCertificatePort -/
section
namespace ChirpedRootCertificate

open Function Metric Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

private theorem injective_of_norm_sub_id_le
    (A : E →L[ℝ] E) {k : ℝ} (hk : k < 1)
    (hA : ‖ContinuousLinearMap.id ℝ E - A‖ ≤ k) :
    Function.Injective A := by
  intro x y hxy
  have hz : A (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  have hb := (ContinuousLinearMap.id ℝ E - A).le_of_opNorm_le hA (x - y)
  rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply, hz, sub_zero] at hb
  have hzero : ‖x - y‖ = 0 := by
    by_contra hn
    have hp := lt_of_le_of_ne (norm_nonneg (x - y)) (Ne.symm hn)
    exact (not_lt_of_ge hb) (by simpa using mul_lt_mul_of_pos_right hk hp)
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- A derivative certificate at the center and a bound on its drift certify an actual,
unique zero in the closed ball. The preconditioner needs no separate invertibility proof. -/
theorem existsUnique_zero_closedBall
    (F : E → E) (DF : E → E →L[ℝ] E) (Y : E →L[ℝ] E)
    (c : E) (r δ L : ℝ) (k : NNReal)
    (hr : 0 ≤ r) (hL : 0 ≤ L) (hk : (k : ℝ) < 1)
    (hder : ∀ x ∈ closedBall c r, HasFDerivAt F (DF x) x)
    (hcenter : ‖ContinuousLinearMap.id ℝ E - Y.comp (DF c)‖ ≤ δ)
    (hdrift : ∀ x ∈ closedBall c r, ‖DF x - DF c‖ ≤ L * ‖x - c‖)
    (hcontract : δ + ‖Y‖ * L * r ≤ (k : ℝ))
    (hself : ‖Y (F c)‖ + (k : ℝ) * r ≤ r) :
    ∃! x, x ∈ closedBall c r ∧ F x = 0 := by
  let T (x : E) : E := x - Y (F x)
  have hc : c ∈ closedBall c r := mem_closedBall_self hr
  have hδ : δ ≤ (k : ℝ) := le_trans (le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg (norm_nonneg Y) hL) hr)) hcontract
  have hcomp := injective_of_norm_sub_id_le (Y.comp (DF c)) hk (hcenter.trans hδ)
  have hDFc : Function.Injective (DF c).toLinearMap := fun x y h => hcomp (congrArg Y h)
  have hsurj : Function.Surjective (DF c).toLinearMap :=
    LinearMap.injective_iff_surjective.mp hDFc
  have hY : Function.Injective Y := by
    intro x y hxy
    obtain ⟨u, rfl⟩ := hsurj x
    obtain ⟨v, rfl⟩ := hsurj y
    exact congrArg (DF c).toLinearMap (hcomp hxy)
  have hD (x : E) (hx : x ∈ closedBall c r) :
      HasFDerivAt T (ContinuousLinearMap.id ℝ E - Y.comp (DF x)) x :=
    (hasFDerivAt_id x).sub (Y.hasFDerivAt.comp x (hder x hx))
  have hbound (x : E) (hx : x ∈ closedBall c r) :
      ‖ContinuousLinearMap.id ℝ E - Y.comp (DF x)‖ ≤ (k : ℝ) := by
    have hsplit : ContinuousLinearMap.id ℝ E - Y.comp (DF x) =
        (ContinuousLinearMap.id ℝ E - Y.comp (DF c)) - Y.comp (DF x - DF c) := by
      ext u
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, map_sub]
      abel
    have hx' : ‖x - c‖ ≤ r := by simpa only [mem_closedBall, dist_eq_norm] using hx
    rw [hsplit]
    calc
      _ ≤ ‖ContinuousLinearMap.id ℝ E - Y.comp (DF c)‖ + ‖Y.comp (DF x - DF c)‖ :=
        norm_sub_le _ _
      _ ≤ δ + ‖Y‖ * (L * ‖x - c‖) := add_le_add hcenter
        ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (hdrift x hx) (norm_nonneg Y)))
      _ ≤ δ + ‖Y‖ * L * r := by
        rw [mul_assoc]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hx' hL) (norm_nonneg Y))
      _ ≤ (k : ℝ) := hcontract
  have hdist (x y : E) (hx : x ∈ closedBall c r) (hy : y ∈ closedBall c r) :
      dist (T x) (T y) ≤ (k : ℝ) * dist x y := by
    simp only [dist_eq_norm]
    exact (convex_closedBall c r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz => (hD z hz).hasFDerivWithinAt) hbound hy hx
  have hTc : dist (T c) c = ‖Y (F c)‖ := by
    rw [dist_eq_norm]
    dsimp [T]
    rw [show c - Y (F c) - c = -(Y (F c)) by abel, norm_neg]
  have hmaps : MapsTo T (closedBall c r) (closedBall c r) := by
    intro x hx
    change dist (T x) c ≤ r
    calc
      _ ≤ dist (T x) (T c) + dist (T c) c := dist_triangle _ _ _
      _ ≤ (k : ℝ) * r + ‖Y (F c)‖ := by
        rw [hTc]
        exact add_le_add ((hdist x c hx hc).trans
          (mul_le_mul_of_nonneg_left hx k.coe_nonneg)) le_rfl
      _ ≤ r := by rw [add_comm]; exact hself
  have hK : ContractingWith k (hmaps.restrict T (closedBall c r) (closedBall c r)) := by
    refine ⟨by exact_mod_cast hk, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    exact hdist x y x.2 y.2
  obtain ⟨x, hx, hfix, _, _⟩ :=
    ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete hmaps hK hc (edist_ne_top _ _)
  have hFx : F x = 0 := by
    apply hY
    have heq : x - Y (F x) = x := hfix
    rw [map_zero]
    exact sub_eq_self.mp heq
  refine ⟨x, ⟨hx, hFx⟩, fun y hy => ?_⟩
  have hTy : T y = y := by simp [T, hy.2]
  have hTx : T x = x := hfix
  have hh := hdist y x hy.1 hx
  rw [hTy, hTx] at hh
  apply dist_eq_zero.mp
  by_contra hne
  have hpos := lt_of_le_of_ne dist_nonneg (Ne.symm hne)
  exact (not_lt_of_ge hh) (by simpa using mul_lt_mul_of_pos_right hk hpos)

end ChirpedRootCertificate
end

/- ChirpedReplaySoundness -/
section
/- Adapted from the-omega-institute/trureturing at commit 6b3acec2, distributed under Apache-2.0. -/

namespace ChirpedReplay

open scoped BigOperators Matrix.Norms.Operator

section Rows

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def rowWeight (A : Matrix ι ι ℤ) (i : ι) : ℤ := ∑ j, |A i j|

def denominator (D S : ℤ) : ℤ := D * S ^ 2

def stepRow (S : ℤ) (n : ℕ) (A : Matrix ι ι ℤ) (f : ι → ℤ) (i : ι) : ℤ :=
  |∑ j, A i j * f j| + rowWeight A i * (120 * (n : ℤ) * S)

def defectRow (D S : ℤ) (n : ℕ) (A J : Matrix ι ι ℤ) (i : ι) : ℤ :=
  (∑ j, |denominator D S * (if i = j then (1 : ℤ) else 0) - ∑ k, A i k * J k j|) +
    rowWeight A i * (Fintype.card ι : ℤ) * (420 * (n : ℤ) * S)

noncomputable def scaledMatrix (A : Matrix ι ι ℤ) (D : ℤ) : Matrix ι ι ℝ :=
  fun i j => (A i j : ℝ) / (D : ℝ)

noncomputable def preconditioner (A : Matrix ι ι ℤ) (D : ℤ) :
    (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  (scaledMatrix A D).mulVecLin.toContinuousLinearMap

private theorem norm_le_of_row_sum_le (B : Matrix ι ι ℝ) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i, ∑ j, |B i j| ≤ b) : ‖B‖ ≤ b := by
  rw [Matrix.linfty_opNorm_def]
  have hs : (Finset.univ.sup fun i : ι => ∑ j : ι, ‖B i j‖₊) ≤ NNReal.mk b hb := by
    apply Finset.sup_le
    intro i _
    apply NNReal.coe_le_coe.mp
    simpa only [NNReal.coe_sum, coe_nnnorm, NNReal.coe_mk, Real.norm_eq_abs] using h i
  exact NNReal.coe_le_coe.mpr hs

/-- The weighted error is added to the absolute integer dot product for this row. -/
private theorem affine_row_bound {D S : ℤ} (hD : 0 < D) (hS : 0 < S)
    (a b : ι → ℤ) (x : ι → ℝ) (t B : ℤ)
    (h : ∀ j, |(S : ℝ) ^ 2 * x j - (b j : ℝ)| ≤ (B : ℝ)) :
    |(t : ℝ) - ∑ j, ((a j : ℝ) / (D : ℝ)) * x j| ≤
      ((|denominator D S * t - ∑ j, a j * b j| + (∑ j, |a j|) * B : ℤ) : ℝ) /
        (denominator D S : ℝ) := by
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hSR : (0 : ℝ) < S := by exact_mod_cast hS
  have hH : (0 : ℝ) < (denominator D S : ℝ) := by
    simp only [denominator, Int.cast_mul, Int.cast_pow]
    positivity
  let r : ℝ := (t : ℝ) - ∑ j, ((a j : ℝ) / (D : ℝ)) * x j
  let u : ℝ := ((denominator D S * t - ∑ j, a j * b j : ℤ) : ℝ)
  let v : ℝ := ∑ j, (a j : ℝ) * ((S : ℝ) ^ 2 * x j - (b j : ℝ))
  have hsplit : (denominator D S : ℝ) * r = u - v := by
    dsimp only [r, u, v, denominator]
    push_cast
    rw [mul_sub, Finset.mul_sum]
    have hterms :
        (∑ j, ((D : ℝ) * (S : ℝ) ^ 2) * (((a j : ℝ) / (D : ℝ)) * x j)) =
          (∑ j, (a j : ℝ) * (b j : ℝ)) +
            ∑ j, (a j : ℝ) * ((S : ℝ) ^ 2 * x j - (b j : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      field_simp <;> ring
    rw [hterms]
    ring
  have hv : |v| ≤ (∑ j, |(a j : ℝ)|) * (B : ℝ) := by
    calc
      _ ≤ ∑ j, |(a j : ℝ) * ((S : ℝ) ^ 2 * x j - (b j : ℝ))| := by
        simpa only [v, Real.norm_eq_abs] using
          (norm_sum_le Finset.univ
            (fun j => (a j : ℝ) * ((S : ℝ) ^ 2 * x j - (b j : ℝ))))
      _ ≤ _ := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun j _ => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (h j) (abs_nonneg _)
  apply (le_div_iff₀ hH).2
  change |r| * (denominator D S : ℝ) ≤ _
  calc
    _ = |(denominator D S : ℝ) * r| := by rw [abs_mul, abs_of_pos hH, mul_comm]
    _ = |u - v| := by rw [hsplit]
    _ ≤ |u| + |v| := by simpa only [Real.norm_eq_abs] using norm_sub_le u v
    _ ≤ _ := by
      simpa only [Int.cast_add, Int.cast_abs, Int.cast_mul, Int.cast_sum] using
        add_le_add (le_refl |u|) hv

/-- Convert the replay's integer step, defect, and preconditioner row bounds to
the sup norms on the exact continuous linear maps. The entry hypotheses are
cleared of denominators at scale S². -/
theorem clm_bounds_of_rows {D S : ℤ} (hD : 0 < D) (hS : 0 < S) (n : ℕ)
    (A J : Matrix ι ι ℤ) (f : ι → ℤ) (g : ι → ℝ)
    (G : (ι → ℝ) →L[ℝ] (ι → ℝ)) (E Δ M : ℤ)
    (hE : 0 ≤ E) (hΔ : 0 ≤ Δ) (hM : 0 ≤ M)
    (hf : ∀ i, |(S : ℝ) ^ 2 * g i - (f i : ℝ)| ≤ (120 * (n : ℝ) * (S : ℝ)))
    (hJ : ∀ i j, |(S : ℝ) ^ 2 * LinearMap.toMatrix' G.toLinearMap i j - (J i j : ℝ)| ≤
      (420 * (n : ℝ) * (S : ℝ)))
    (he : ∀ i, stepRow S n A f i ≤ E)
    (hδ : ∀ i, defectRow D S n A J i ≤ Δ)
    (hy : ∀ i, rowWeight A i ≤ M) :
    ‖preconditioner A D g‖ ≤ (E : ℝ) / (denominator D S : ℝ) ∧
      ‖ContinuousLinearMap.id ℝ (ι → ℝ) - (preconditioner A D).comp G‖ ≤
        (Δ : ℝ) / (denominator D S : ℝ) ∧
      ‖preconditioner A D‖ ≤ (M : ℝ) / (D : ℝ) := by
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hSR : (0 : ℝ) < S := by exact_mod_cast hS
  have hH : (0 : ℝ) < (denominator D S : ℝ) := by
    simp only [denominator, Int.cast_mul, Int.cast_pow]
    positivity
  have hER : (0 : ℝ) ≤ E := by exact_mod_cast hE
  have hΔR : (0 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hMR : (0 : ℝ) ≤ M := by exact_mod_cast hM
  let Y := preconditioner A D
  let B := scaledMatrix A D
  let Gm := LinearMap.toMatrix' G.toLinearMap
  have hYmat : LinearMap.toMatrix' Y.toLinearMap = B := by
    change LinearMap.toMatrix' (Matrix.toLin' B) = B
    exact LinearMap.toMatrix'_toLin' B
  refine ⟨?_, ?_, ?_⟩
  · apply (pi_norm_le_iff_of_nonneg (div_nonneg hER hH.le)).2
    intro i
    change ‖∑ j, ((A i j : ℝ) / (D : ℝ)) * g j‖ ≤ _
    rw [Real.norm_eq_abs]
    have hrow := affine_row_bound hD hS (A i) f g 0 (120 * (n : ℤ) * S)
      (fun j => by exact_mod_cast hf j)
    have hstep : |∑ j, ((A i j : ℝ) / (D : ℝ)) * g j| ≤
        (stepRow S n A f i : ℝ) / (denominator D S : ℝ) := by
      simpa only [Int.cast_zero, zero_sub, mul_zero, abs_neg, stepRow, rowWeight] using hrow
    exact hstep.trans (div_le_div_of_nonneg_right (by exact_mod_cast he i) hH.le)
  · change ‖ContinuousLinearMap.id ℝ (ι → ℝ) - Y.comp G‖ ≤ _
    rw [← Matrix.linfty_opNorm_toMatrix (ContinuousLinearMap.id ℝ (ι → ℝ) - Y.comp G)]
    have hmatrix :
        LinearMap.toMatrix' (ContinuousLinearMap.id ℝ (ι → ℝ) - Y.comp G).toLinearMap =
          1 - B * Gm := by
      change LinearMap.toMatrix'
        (LinearMap.id - Y.toLinearMap.comp G.toLinearMap) = _
      rw [map_sub, LinearMap.toMatrix'_id, LinearMap.toMatrix'_comp, hYmat]
    rw [hmatrix]
    apply norm_le_of_row_sum_le _ (div_nonneg hΔR hH.le)
    intro i
    have hentry (j : ι) :
        |(1 - B * Gm) i j| ≤
          ((|denominator D S * (if i = j then (1 : ℤ) else 0) - ∑ k, A i k * J k j| +
            rowWeight A i * (420 * (n : ℤ) * S) : ℤ) : ℝ) / (denominator D S : ℝ) := by
      have hrow := affine_row_bound hD hS (A i) (fun k => J k j) (fun k => Gm k j)
        (if i = j then 1 else 0) (420 * (n : ℤ) * S)
        (fun k => by exact_mod_cast hJ k j)
      by_cases hij : i = j <;>
        simpa [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, B, scaledMatrix,
          rowWeight, hij] using hrow
    calc
      _ ≤ ∑ j, ((|denominator D S * (if i = j then (1 : ℤ) else 0) -
          ∑ k, A i k * J k j| + rowWeight A i * (420 * (n : ℤ) * S) : ℤ) : ℝ) /
            (denominator D S : ℝ) := Finset.sum_le_sum fun j _ => hentry j
      _ = (defectRow D S n A J i : ℝ) / (denominator D S : ℝ) := by
        rw [← Finset.sum_div]
        simp only [Int.cast_add, Int.cast_sum, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, defectRow] <;> ring
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hδ i) hH.le
  · have hnorm : ‖B‖ = ‖preconditioner A D‖ := Matrix.linfty_opNorm_eq_opNorm B
    rw [← hnorm]
    apply norm_le_of_row_sum_le _ (div_nonneg hMR hDR.le)
    intro i
    calc
      ∑ j, |B i j| = (rowWeight A i : ℝ) / (D : ℝ) := by
        simp only [B, scaledMatrix, abs_div, abs_of_pos hDR, rowWeight, Int.cast_sum, Int.cast_abs]
        rw [Finset.sum_div]
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hy i) hDR.le

/-- Common dyadic exponent used by Python's `contract`. A dyadic entry is
a pair of integer mantissa and signed exponent. -/
def dyadicExponent (y : Matrix ι ι (ℤ × ℤ)) : ℕ :=
  Finset.univ.sup fun i => Finset.univ.sup fun j => (- (y i j).2).toNat

def dyadicDenominator (y : Matrix ι ι (ℤ × ℤ)) : ℤ := 2 ^ dyadicExponent y

def dyadicNumerators (y : Matrix ι ι (ℤ × ℤ)) : Matrix ι ι ℤ :=
  fun i j => (y i j).1 * 2 ^ ((y i j).2 + (dyadicExponent y : ℤ)).toNat

theorem dyadicDenominator_pos (y : Matrix ι ι (ℤ × ℤ)) : 0 < dyadicDenominator y :=
  pow_pos (by norm_num) _

theorem scaledMatrix_dyadic (y : Matrix ι ι (ℤ × ℤ)) (i j : ι) :
    scaledMatrix (dyadicNumerators y) (dyadicDenominator y) i j =
      ((y i j).1 : ℝ) * (2 : ℝ) ^ (y i j).2 := by
  have hN : (- (y i j).2).toNat ≤ dyadicExponent y :=
    (Finset.le_sup (f := fun j => (-(y i j).2).toNat) (Finset.mem_univ j)).trans
      (Finset.le_sup (f := fun i => Finset.univ.sup fun j => (-(y i j).2).toNat)
        (Finset.mem_univ i))
  have hnonneg : 0 ≤ (y i j).2 + (dyadicExponent y : ℤ) := by omega
  simp only [scaledMatrix, dyadicNumerators, dyadicDenominator, Int.cast_mul, Int.cast_pow,
    Int.cast_ofNat]
  rw [← zpow_natCast, Int.toNat_of_nonneg hnonneg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
    zpow_natCast, ← mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero _ (by norm_num))]

end Rows

def radiusDen : ℤ := 2 ^ 30

noncomputable def radius : ℝ := 1 / (radiusDen : ℝ)

def contractionNumerator (Δ M : ℤ) : ℤ := Δ + 16 * M * (scale ^ 2 / radiusDen)

/-- Consumer of the row bounds at the replay scales. The two strict integer
comparisons are exactly the comparisons in `contract`. The derivative and
its drift refer to the exact analytic map on the whole closed ball. -/
theorem existsUnique_zero_of_replay
    {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ)
    (A J : Matrix ι ι ℤ) (f : ι → ℤ) (D E Δ M : ℤ)
    (hD : 0 < D) (hE : 0 ≤ E) (hΔ : 0 ≤ Δ) (hM : 0 ≤ M)
    (F : (ι → ℝ) → (ι → ℝ)) (DF : (ι → ℝ) → (ι → ℝ) →L[ℝ] (ι → ℝ))
    (c : ι → ℝ)
    (hf : ∀ i, |(scale : ℝ) ^ 2 * F c i - (f i : ℝ)| ≤ 120 * (n : ℝ) * (scale : ℝ))
    (hJ : ∀ i j, |(scale : ℝ) ^ 2 * LinearMap.toMatrix' (DF c).toLinearMap i j -
        (J i j : ℝ)| ≤ 420 * (n : ℝ) * (scale : ℝ))
    (he : ∀ i, stepRow scale n A f i ≤ E)
    (hδ : ∀ i, defectRow D scale n A J i ≤ Δ)
    (hy : ∀ i, rowWeight A i ≤ M)
    (hk : contractionNumerator Δ M < denominator D scale)
    (hinclude : E * radiusDen + contractionNumerator Δ M < denominator D scale)
    (hder : ∀ x ∈ Metric.closedBall c radius, HasFDerivAt F (DF x) x)
    (hdrift : ∀ x ∈ Metric.closedBall c radius, ‖DF x - DF c‖ ≤ 16 * ‖x - c‖) :
    ∃! x, x ∈ Metric.closedBall c radius ∧ F x = 0 := by
  obtain ⟨hstep, hdefect, hnorm⟩ :=
    clm_bounds_of_rows hD scale_pos n A J f (F c) (DF c) E Δ M hE hΔ hM hf hJ he hδ hy
  let H : ℝ := (denominator D scale : ℝ)
  let K : ℝ := (contractionNumerator Δ M : ℝ)
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hH : 0 < H := by
    have hs : (0 : ℝ) < scale := by exact_mod_cast scale_pos
    simp only [H, denominator, Int.cast_mul, Int.cast_pow]
    exact mul_pos hDR (pow_pos hs _)
  have hq : (0 : ℝ) < radiusDen := by norm_num [radiusDen]
  have hr : 0 < radius := one_div_pos.mpr hq
  have hK : 0 ≤ K := by
    have hnonneg : 0 ≤ contractionNumerator Δ M := by
      unfold contractionNumerator
      exact add_nonneg hΔ (mul_nonneg (mul_nonneg (by norm_num) hM)
        (by norm_num [scale, radiusDen]))
    dsimp only [K]
    exact_mod_cast hnonneg
  have hKlt : K < H := by
    dsimp only [K, H]
    exact_mod_cast hk
  have hInc : (E : ℝ) * (radiusDen : ℝ) + K < H := by
    dsimp only [K, H]
    exact_mod_cast hinclude
  let k : NNReal := NNReal.mk (K / H) (div_nonneg hK hH.le)
  have hquot : ((scale ^ 2 / radiusDen : ℤ) : ℝ) = (scale : ℝ) ^ 2 / (radiusDen : ℝ) := by
    norm_num [scale, radiusDen]
  have hKform : K / H = (Δ : ℝ) / H + (M : ℝ) / (D : ℝ) * 16 * radius := by
    simp only [K, contractionNumerator, Int.cast_add, Int.cast_mul, Int.cast_ofNat, hquot,
      H, denominator, Int.cast_pow, radius]
    have hs : (0 : ℝ) < scale := by exact_mod_cast scale_pos
    field_simp <;> ring
  refine ChirpedRootCertificate.existsUnique_zero_closedBall F DF (preconditioner A D) c radius
    ((Δ : ℝ) / H) 16 k hr.le (by norm_num) ((div_lt_one hH).2 hKlt) hder hdefect hdrift ?_ ?_
  · change (Δ : ℝ) / H + ‖preconditioner A D‖ * 16 * radius ≤ K / H
    rw [hKform]
    exact add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnorm (by norm_num)) hr.le)
  · change ‖preconditioner A D (F c)‖ + (K / H) * radius ≤ radius
    have hs : (E : ℝ) / H + (K / H) * radius ≤ radius := by
      calc
        _ = (((E : ℝ) * (radiusDen : ℝ) + K) / H) * radius := by
          unfold radius
          field_simp <;> ring
        _ ≤ 1 * radius := mul_le_mul_of_nonneg_right ((div_le_one hH).2 hInc.le) hr.le
        _ = radius := one_mul _
    exact (add_le_add hstep le_rfl).trans hs

inductive Order
  | n69
  | n73

def Order.dimension : Order → ℕ
  | .n69 => 69
  | .n73 => 73

def Order.parameters : Order → ℕ
  | .n69 => 63
  | .n73 => 37

/-- For each retained coordinate, the left arrays already include the replay's
column permutation. Absent parameter derivatives have zero entries. -/
structure CorrelationRows (ι : Type*) (n : ℕ) (K : Type*) where
  left : ι → Fin n → K
  right : ι → Fin n → K
  leftSlope : ι → ι → Fin n → K
  rightSlope : ι → ι → Fin n → K

namespace CorrelationRows

variable {ι : Type*} {n : ℕ}

def residual (R : CorrelationRows ι n IntComplex) (imag : ι → Bool) (i : ι) : ℤ :=
  projectInt (imag i) (correlationInt (R.left i) (R.right i))

def jacobian (R : CorrelationRows ι n IntComplex) (imag : ι → Bool) : Matrix ι ι ℤ :=
  fun i j => projectInt (imag i)
    (correlationInt (R.leftSlope i j) (R.right i) +
      correlationInt (R.left i) (R.rightSlope i j))

noncomputable def exactResidual (R : CorrelationRows ι n ℂ) (imag : ι → Bool) (i : ι) : ℝ :=
  project (imag i) (correlation (R.left i) (R.right i))

noncomputable def exactJacobian (R : CorrelationRows ι n ℂ) (imag : ι → Bool) : Matrix ι ι ℝ :=
  fun i j => project (imag i)
    (correlation (R.leftSlope i j) (R.right i) + correlation (R.left i) (R.rightSlope i j))

structure SeedBounds (R : CorrelationRows ι n IntComplex) (X : CorrelationRows ι n ℂ) : Prop where
  leftError : ∀ i d, ‖IntComplex.decode scale (R.left i d) - X.left i d‖ ≤ 52 / (scale : ℝ)
  rightError : ∀ i d, ‖IntComplex.decode scale (R.right i d) - X.right i d‖ ≤ 52 / (scale : ℝ)
  leftSlopeError : ∀ i j d,
    ‖IntComplex.decode scale (R.leftSlope i j d) - X.leftSlope i j d‖ ≤ 97 / (scale : ℝ)
  rightSlopeError : ∀ i j d,
    ‖IntComplex.decode scale (R.rightSlope i j d) - X.rightSlope i j d‖ ≤ 97 / (scale : ℝ)
  leftNorm : ∀ i d, ‖X.left i d‖ ≤ 1
  rightNorm : ∀ i d, ‖X.right i d‖ ≤ 1
  leftSlopeNorm : ∀ i j d, ‖X.leftSlope i j d‖ ≤ 2
  rightSlopeNorm : ∀ i j d, ‖X.rightSlope i j d‖ ≤ 2

theorem residual_error {R : CorrelationRows ι n IntComplex} {X : CorrelationRows ι n ℂ}
    (h : SeedBounds R X) (imag : ι → Bool) (i : ι) :
    |(scale : ℝ) ^ 2 * X.exactResidual imag i - (R.residual imag i : ℝ)| ≤
      120 * (n : ℝ) * (scale : ℝ) :=
  projected_error (imag i) _ _ 120
    (correlation_value_error _ _ _ _ (h.leftError i) (h.rightError i) (h.leftNorm i) (h.rightNorm i))

theorem jacobian_error {R : CorrelationRows ι n IntComplex} {X : CorrelationRows ι n ℂ}
    (h : SeedBounds R X) (imag : ι → Bool) (i j : ι) :
    |(scale : ℝ) ^ 2 * X.exactJacobian imag i j - (R.jacobian imag i j : ℝ)| ≤
      420 * (n : ℝ) * (scale : ℝ) :=
  projected_error (imag i) _ _ 420
    (correlation_slope_error _ _ _ _ _ _ _ _ (h.leftError i) (h.rightError i)
      (h.leftSlopeError i j) (h.rightSlopeError i j) (h.leftNorm i) (h.rightNorm i)
      (h.leftSlopeNorm i j) (h.rightSlopeNorm i j))

end CorrelationRows

/-- Entry point for either concrete order. The integer residual and Jacobian
are computed from the same seed arrays that supply the approximation proofs. -/
theorem existsUnique_zero_of_seed_replay (o : Order)
    (R : CorrelationRows (Fin o.parameters) o.dimension IntComplex)
    (X : CorrelationRows (Fin o.parameters) o.dimension ℂ)
    (hseed : CorrelationRows.SeedBounds R X) (imag : Fin o.parameters → Bool)
    (y : Matrix (Fin o.parameters) (Fin o.parameters) (ℤ × ℤ))
    (E Δ M : ℤ) (hE : 0 ≤ E) (hΔ : 0 ≤ Δ) (hM : 0 ≤ M)
    (F : (Fin o.parameters → ℝ) → (Fin o.parameters → ℝ))
    (DF : (Fin o.parameters → ℝ) → (Fin o.parameters → ℝ) →L[ℝ] (Fin o.parameters → ℝ))
    (c : Fin o.parameters → ℝ)
    (hvalue : F c = X.exactResidual imag)
    (hslope : LinearMap.toMatrix' (DF c).toLinearMap = X.exactJacobian imag)
    (he : ∀ i, stepRow scale o.dimension (dyadicNumerators y) (R.residual imag) i ≤ E)
    (hδ : ∀ i, defectRow (dyadicDenominator y) scale o.dimension (dyadicNumerators y)
      (R.jacobian imag) i ≤ Δ)
    (hy : ∀ i, rowWeight (dyadicNumerators y) i ≤ M)
    (hk : contractionNumerator Δ M < denominator (dyadicDenominator y) scale)
    (hinclude : E * radiusDen + contractionNumerator Δ M < denominator (dyadicDenominator y) scale)
    (hder : ∀ x ∈ Metric.closedBall c radius, HasFDerivAt F (DF x) x)
    (hdrift : ∀ x ∈ Metric.closedBall c radius, ‖DF x - DF c‖ ≤ 16 * ‖x - c‖) :
    ∃! x, x ∈ Metric.closedBall c radius ∧ F x = 0 := by
  apply existsUnique_zero_of_replay o.dimension (dyadicNumerators y) (R.jacobian imag)
    (R.residual imag) (dyadicDenominator y) E Δ M (dyadicDenominator_pos y)
    hE hΔ hM F DF c ?_ ?_ he hδ hy hk hinclude hder hdrift
  · rw [hvalue]
    exact CorrelationRows.residual_error hseed imag
  · rw [hslope]
    exact CorrelationRows.jacobian_error hseed imag

end ChirpedReplay
end

/- ChirpedAnalyticDrift -/
section
/- Adapted from the-omega-institute/trureturing at commit 6b3acec2, distributed under Apache-2.0. -/

/-! The analytic derivative and global derivative drift of the chirped replay residual. -/

open scoped BigOperators ComplexConjugate InnerProductSpace ZMod
open ContinuousLinearMap

namespace ChirpedAnalyticDrift

noncomputable section

private abbrev divisor (t : ℝ) : ℂ := 1 - Complex.I * (t : ℂ)

private theorem divisor_ne (t : ℝ) : divisor t ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  simp [divisor, Complex.sub_re, Complex.mul_re] at hr

private theorem one_le_norm_divisor (t : ℝ) : 1 ≤ ‖divisor t‖ := by
  have h : ‖divisor t‖ ^ 2 = 1 + t ^ 2 := by
    rw [Complex.sq_norm]
    simp [divisor, Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.sub_re,
      Complex.sub_im, pow_two]
  apply (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) (norm_nonneg _)).mp
  nlinarith [sq_nonneg t]

private theorem hasDerivAt_it (t : ℝ) :
    HasDerivAt (fun v : ℝ => Complex.I * (v : ℂ)) Complex.I t := by
  simpa only [mul_one] using
    ((hasDerivAt_id' (↑t : ℂ)).const_mul Complex.I).comp_ofReal

theorem hasDerivAt_cayley (s : ℤ) (t : ℝ) :
    HasDerivAt (fun v => ChirpedReplay.cayley v s) (ChirpedReplay.cayleySlope t s) t := by
  have h := (((hasDerivAt_it t).const_add 1).const_mul (s : ℂ)).fun_div
    ((hasDerivAt_it t).const_sub 1) (divisor_ne t)
  unfold ChirpedReplay.cayley
  convert h using 1 <;> try rfl
  unfold ChirpedReplay.cayleySlope
  ring

private def cayleySecond (s : ℤ) (t : ℝ) : ℂ := -4 * (s : ℂ) / divisor t ^ 3

private theorem hasDerivAt_cayleySlope (s : ℤ) (t : ℝ) :
    HasDerivAt (fun v => ChirpedReplay.cayleySlope v s) (cayleySecond s t) t := by
  have h := (hasDerivAt_const t (2 * (s : ℂ) * Complex.I)).fun_div
    (((hasDerivAt_it t).const_sub 1).fun_pow 2) (pow_ne_zero 2 (divisor_ne t))
  unfold ChirpedReplay.cayleySlope
  convert h using 1 <;> try rfl
  have hi : Complex.I * Complex.I = -1 := Complex.I_mul_I
  change (-4 : ℂ) * s / divisor t ^ 3 =
    (0 * divisor t ^ 2 - (2 * (s : ℂ) * Complex.I) *
      ((2 : ℂ) * divisor t ^ (2 - 1) * -Complex.I)) / (divisor t ^ 2) ^ 2
  calc
    _ = (4 : ℂ) * s * (Complex.I * Complex.I) * divisor t / (divisor t ^ 2) ^ 2 := by
      rw [hi]
      field_simp [divisor_ne t]
    _ = _ := by simp only [Nat.reduceSub, pow_one, zero_mul, zero_sub]; ring

private theorem cayleySecond_bound (s : ℤ) (hs : s = 1 ∨ s = -1) (t : ℝ) :
    ‖cayleySecond s t‖ ≤ 4 := by
  have hs' : ‖(s : ℂ)‖ = 1 := by rcases hs with rfl | rfl <;> simp
  rw [cayleySecond, norm_div, norm_mul, hs', mul_one, norm_neg, norm_pow]
  have hn : ‖(4 : ℂ)‖ = 4 := Complex.norm_natCast 4
  rw [hn]
  exact div_le_self (by norm_num) (one_le_pow₀ (one_le_norm_divisor t))

private theorem cayley_diff (s : ℤ) (hs : s = 1 ∨ s = -1) (x y : ℝ) :
    ‖ChirpedReplay.cayley x s - ChirpedReplay.cayley y s‖ ≤ 2 * ‖x - y‖ :=
  (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hasDerivAt_cayley s t).hasDerivWithinAt)
    (fun t _ => (ChirpedReplay.cayley_norm_bounds t s hs).2)
    (Set.mem_univ y) (Set.mem_univ x)

private theorem slope_diff (s : ℤ) (hs : s = 1 ∨ s = -1) (x y : ℝ) :
    ‖ChirpedReplay.cayleySlope x s - ChirpedReplay.cayleySlope y s‖ ≤ 4 * ‖x - y‖ :=
  (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hasDerivAt_cayleySlope s t).hasDerivWithinAt)
    (fun t _ => cayleySecond_bound s hs t)
    (Set.mem_univ y) (Set.mem_univ x)

section Fourier

variable {n : ℕ} [NeZero n]

private abbrev phase (a : ZMod n) : ℂ := ZMod.stdAddChar a

private theorem phase_add (a b : ZMod n) : phase (a + b) = phase a * phase b :=
  AddChar.map_add_eq_mul ZMod.stdAddChar a b

private theorem phase_conj (a : ZMod n) : conj (phase a) = phase (-a) :=
  (AddChar.map_neg_eq_conj ZMod.stdAddChar a).symm

theorem phase_sum (a : ZMod n) :
    ∑ x : ZMod n, ZMod.stdAddChar (a * x) = if a = 0 then (n : ℂ) else 0 := by
  by_cases ha : a = 0 <;>
    simpa [ha, mul_comm a, ZMod.card] using
      AddChar.sum_mulShift a (ZMod.isPrimitive_stdAddChar n)

private def fourierSum (a : ZMod n → ℂ) (d : ZMod n) : ℂ :=
  ∑ j, phase (j * d) * a j

private theorem fourierSum_pairing (a b : ZMod n → ℂ) :
    (∑ d, conj (fourierSum a d) * fourierSum b d) =
      (n : ℂ) * ∑ j, conj (a j) * b j := by
  classical
  calc
    _ = ∑ d : ZMod n, ∑ j : ZMod n, ∑ k : ZMod n,
        (conj (a j) * b k) * phase ((k - j) * d) := by
      apply Finset.sum_congr rfl
      intro d _
      simp only [fourierSum, map_sum]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [map_mul, phase_conj, sub_mul, sub_eq_neg_add, phase_add]
      ac_rfl
    _ = ∑ j : ZMod n, ∑ k : ZMod n, ∑ d : ZMod n,
        (conj (a j) * b k) * phase ((k - j) * d) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = _ := by
      simp only [← Finset.mul_sum, phase_sum, sub_eq_zero, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- A unit chirp applied after the inverse DFT, with columns read through a permutation. -/
def transform (chirp : ZMod n) (p : Equiv.Perm (ZMod n)) (a : ZMod n → ℂ)
    (d : ZMod n) : ℂ :=
  phase (chirp * (p d) ^ 2) * ChirpedCirculantGram.kernel a (p d)

theorem transform_eq_sum (chirp : ZMod n) (p : Equiv.Perm (ZMod n)) (a : ZMod n → ℂ)
    (d : ZMod n) :
    transform chirp p a d =
      (n : ℂ)⁻¹ * ∑ j, ZMod.stdAddChar (chirp * (p d) ^ 2 + j * p d) * a j := by
  change phase (chirp * (p d) ^ 2) *
    ((n : ℂ)⁻¹ * ∑ j : ZMod n, phase (j * p d) * a j) = _
  rw [mul_left_comm (phase (chirp * (p d) ^ 2)) ((n : ℂ)⁻¹), Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  change _ = phase (chirp * (p d) ^ 2 + j * p d) * a j
  rw [phase_add (chirp * (p d) ^ 2) (j * p d)]
  exact (mul_assoc _ _ _).symm

private theorem transform_sub (k : ZMod n) (p : Equiv.Perm (ZMod n))
    (a b : ZMod n → ℂ) :
    transform k p (a - b) = transform k p a - transform k p b := by
  funext d
  simp only [transform_eq_sum, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private theorem transform_parseval (k : ZMod n) (p : Equiv.Perm (ZMod n))
    (a : ZMod n → ℂ) :
    ‖WithLp.toLp 2 (transform k p a)‖ ^ 2 = (n : ℝ)⁻¹ * ∑ j, ‖a j‖ ^ 2 := by
  have hn : (n : ℂ) ≠ 0 := NeZero.ne _
  have hentry (d : ZMod n) :
      conj (transform k p a d) * transform k p a d =
        (n : ℂ)⁻¹ ^ 2 * (conj (fourierSum a (p d)) * fourierSum a (p d)) := by
    change conj (phase (k * (p d)^2) * ((n : ℂ)⁻¹ * fourierSum a (p d))) *
      (phase (k * (p d)^2) * ((n : ℂ)⁻¹ * fourierSum a (p d))) = _
    have hu : conj (phase (k * (p d)^2)) * phase (k * (p d)^2) = 1 := by
      rw [Complex.conj_mul', AddChar.norm_apply]
      norm_num
    simp only [map_mul, map_inv₀, map_natCast]
    calc
      _ = (conj (phase (k * (p d)^2)) * phase (k * (p d)^2)) *
          ((n : ℂ)⁻¹ ^ 2 * (conj (fourierSum a (p d)) * fourierSum a (p d))) := by ring
      _ = _ := by rw [hu, one_mul]
  have hp : (∑ d, conj (fourierSum a (p d)) * fourierSum a (p d)) =
      ∑ d, conj (fourierSum a d) * fourierSum a d :=
    Fintype.sum_equiv p _ _ (fun _ => rfl)
  have h : (∑ d, conj (transform k p a d) * transform k p a d) =
      (n : ℂ)⁻¹ * ∑ j, conj (a j) * a j := by
    simp only [hentry, ← Finset.mul_sum]
    rw [hp, fourierSum_pairing]
    field_simp [hn]
  rw [EuclideanSpace.norm_sq_eq]
  simpa only [Complex.conj_mul', ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    ← Complex.ofReal_pow, ← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re]
    using congrArg Complex.re h

theorem transform_norm_le (k : ZMod n) (p : Equiv.Perm (ZMod n)) (a : ZMod n → ℂ)
    {M : ℝ} (hM : 0 ≤ M) (ha : ∀ j, ‖a j‖ ≤ M) :
    ‖WithLp.toLp 2 (transform k p a)‖ ≤ M := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  rw [← sq_le_sq₀ (norm_nonneg _) hM, transform_parseval]
  calc
    _ ≤ (n : ℝ)⁻¹ * (∑ _ : ZMod n, M ^ 2) := by
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun j _ => (sq_le_sq₀ (norm_nonneg _) hM).2 (ha j))
        (inv_nonneg.mpr hn.le)
    _ = M ^ 2 := by
      simp [ZMod.card, nsmul_eq_mul, hn.ne']

private theorem transform_diff_le (k : ZMod n) (p : Equiv.Perm (ZMod n)) (a b : ZMod n → ℂ)
    {M : ℝ} (hM : 0 ≤ M) (hab : ∀ j, ‖a j - b j‖ ≤ M) :
    ‖WithLp.toLp 2 (transform k p a) - WithLp.toLp 2 (transform k p b)‖ ≤ M := by
  rw [← WithLp.toLp_sub, ← transform_sub]
  exact transform_norm_le k p (a - b) hM hab

end Fourier

section System

variable {n : ℕ} [NeZero n] {ι : Type*} [Fintype ι]

abbrev Parameters (ι : Type*) := ι → ℝ

/-- A frequency carries a fixed 1 or pulls back one Cayley parameter. The chirp
is the quadratic coefficient in the seed, including the factor of one half. -/
structure Seed (n : ℕ) (ι : Type*) where
  chirp : ZMod n
  coord : ZMod n → Option ι

def spectrum (sign : ι → ℤ) (S : Seed n ι) (x : Parameters ι) (j : ZMod n) : ℂ :=
  match S.coord j with
  | none => 1
  | some a => ChirpedReplay.cayley (x a) (sign a)

def spectrumD (sign : ι → ℤ) (S : Seed n ι) (x : Parameters ι) (j : ZMod n) :
    Parameters ι →L[ℝ] ℂ :=
  match S.coord j with
  | none => 0
  | some a => (proj a).smulRight (ChirpedReplay.cayleySlope (x a) (sign a))

theorem hasFDerivAt_spectrum (sign : ι → ℤ) (S : Seed n ι) (x : Parameters ι) (j : ZMod n) :
    HasFDerivAt (fun y => spectrum sign S y j) (spectrumD sign S x j) x := by
  cases h : S.coord j with
  | none => simpa only [spectrum, spectrumD, h] using (hasFDerivAt_const (1 : ℂ) x)
  | some a =>
    let ev : Parameters ι →L[ℝ] ℝ := proj (R := ℝ) (φ := fun _ : ι => ℝ) a
    have hd := (hasDerivAt_cayley (sign a) (x a)).hasFDerivAt.comp x ev.hasFDerivAt
    simp only [spectrum, spectrumD, h]
    change HasFDerivAt ((fun t : ℝ => ChirpedReplay.cayley t (sign a)) ∘ ev)
      (ev.smulRight (ChirpedReplay.cayleySlope (x a) (sign a))) x
    simpa only [toSpanSingleton_comp] using hd

def seedValue (sign : ι → ℤ) (S : Seed n ι) (p : Equiv.Perm (ZMod n)) (x : Parameters ι) :
    ZMod n → ℂ :=
  transform S.chirp p (spectrum sign S x)

def seedD (sign : ι → ℤ) (S : Seed n ι) (p : Equiv.Perm (ZMod n))
    (x : Parameters ι) (d : ZMod n) : Parameters ι →L[ℝ] ℂ :=
  ((n : ℂ)⁻¹) • ∑ j, phase (S.chirp * (p d) ^ 2 + j * p d) • spectrumD sign S x j

theorem seedD_apply (sign : ι → ℤ) (S : Seed n ι) (p : Equiv.Perm (ZMod n))
    (x u : Parameters ι) :
    (fun d => seedD sign S p x d u) = transform S.chirp p (fun j => spectrumD sign S x j u) := by
  funext d
  simp only [transform_eq_sum, seedD, _root_.smul_apply, _root_.sum_apply, smul_eq_mul]

theorem hasFDerivAt_seedValue (sign : ι → ℤ) (S : Seed n ι) (p : Equiv.Perm (ZMod n))
    (x : Parameters ι) (d : ZMod n) :
    HasFDerivAt (fun y => seedValue sign S p y d) (seedD sign S p x d) x := by
  simp only [seedValue, transform_eq_sum, seedD]
  exact (HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
    (hasFDerivAt_spectrum sign S x j).const_mul _)).const_mul _

private theorem spectrum_norm (sign : ι → ℤ) (hs : ∀ j, sign j = 1 ∨ sign j = -1)
    (S : Seed n ι) (x : Parameters ι) (j : ZMod n) :
    ‖spectrum sign S x j‖ ≤ 1 := by
  cases h : S.coord j with
  | none => simp [spectrum, h]
  | some a =>
    simpa only [spectrum, h] using
      (ChirpedReplay.cayley_norm_bounds (x a) (sign a) (hs a)).1.le

private theorem spectrumD_norm (sign : ι → ℤ) (hs : ∀ j, sign j = 1 ∨ sign j = -1)
    (S : Seed n ι) (x u : Parameters ι) (j : ZMod n) :
    ‖spectrumD sign S x j u‖ ≤ 2 * ‖u‖ := by
  cases h : S.coord j with
  | none => simpa [spectrumD, h] using (show 0 ≤ 2 * ‖u‖ by positivity)
  | some a =>
    simp only [spectrumD, h, smulRight_apply, proj_apply, norm_smul]
    calc
      _ ≤ ‖u a‖ * 2 := mul_le_mul_of_nonneg_left
        (ChirpedReplay.cayley_norm_bounds (x a) (sign a) (hs a)).2 (norm_nonneg _)
      _ ≤ 2 * ‖u‖ := by
        rw [mul_comm ‖u a‖]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm u a) (by norm_num)

private theorem spectrum_diff (sign : ι → ℤ) (hs : ∀ j, sign j = 1 ∨ sign j = -1)
    (S : Seed n ι) (x y : Parameters ι) (j : ZMod n) :
    ‖spectrum sign S x j - spectrum sign S y j‖ ≤ 2 * ‖x - y‖ := by
  cases h : S.coord j with
  | none => simpa [spectrum, h] using (show 0 ≤ 2 * ‖x - y‖ by positivity)
  | some a =>
    simpa only [spectrum, h] using
      (cayley_diff (sign a) (hs a) (x a) (y a)).trans
        (mul_le_mul_of_nonneg_left (norm_le_pi_norm (x - y) a) (by norm_num))

private theorem spectrumD_diff (sign : ι → ℤ) (hs : ∀ j, sign j = 1 ∨ sign j = -1)
    (S : Seed n ι) (x y u : Parameters ι) (j : ZMod n) :
    ‖spectrumD sign S x j u - spectrumD sign S y j u‖ ≤ (4 * ‖x - y‖) * ‖u‖ := by
  cases h : S.coord j with
  | none => simpa [spectrumD, h] using (show 0 ≤ (4 * ‖x - y‖) * ‖u‖ by positivity)
  | some a =>
    simp only [spectrumD, h, smulRight_apply, proj_apply, ← smul_sub, norm_smul]
    rw [mul_comm]
    exact mul_le_mul
      ((slope_diff (sign a) (hs a) (x a) (y a)).trans
        (mul_le_mul_of_nonneg_left (norm_le_pi_norm (x - y) a) (by norm_num)))
      (norm_le_pi_norm u a) (norm_nonneg _) (by positivity)

def projection (imag : Bool) : ℂ →L[ℝ] ℝ :=
  if imag then Complex.imCLM else Complex.reCLM

@[simp] theorem projection_apply (imag : Bool) (z : ℂ) :
    projection imag z = ChirpedReplay.project imag z := by
  cases imag <;> rfl

private theorem norm_projection_le (imag : Bool) (z : ℂ) : ‖projection imag z‖ ≤ ‖z‖ := by
  cases imag
  · simpa [projection, Real.norm_eq_abs] using Complex.abs_re_le_norm z
  · simpa [projection, Real.norm_eq_abs] using Complex.abs_im_le_norm z

/-- The two seed views for a retained row and its real or imaginary projection. -/
structure Row (n : ℕ) (ι : Type*) where
  left : Seed n ι
  right : Seed n ι
  perm : Equiv.Perm (ZMod n)
  imag : Bool

private abbrev leftValue (sign : ι → ℤ) (r : Row n ι) := seedValue sign r.left r.perm
private abbrev rightValue (sign : ι → ℤ) (r : Row n ι) := seedValue sign r.right (Equiv.refl _)
private abbrev leftD (sign : ι → ℤ) (r : Row n ι) := seedD sign r.left r.perm
private abbrev rightD (sign : ι → ℤ) (r : Row n ι) := seedD sign r.right (Equiv.refl _)

private abbrev conjCLM : ℂ →L[ℝ] ℂ := (Complex.conjCLE : ℂ →L[ℝ] ℂ)

def rowValue (sign : ι → ℤ) (r : Row n ι) (x : Parameters ι) : ℝ :=
  projection r.imag (∑ d, conj (leftValue sign r x d) * rightValue sign r x d)

def rowD (sign : ι → ℤ) (r : Row n ι) (x : Parameters ι) : Parameters ι →L[ℝ] ℝ :=
  (projection r.imag).comp
    (∑ d : ZMod n, (conj (leftValue sign r x d) • rightD sign r x d +
      rightValue sign r x d • (conjCLM.comp (leftD sign r x d))))

theorem rowD_apply (sign : ι → ℤ) (r : Row n ι) (x u : Parameters ι) :
    rowD sign r x u = projection r.imag
      ((∑ d, conj (leftD sign r x d u) * rightValue sign r x d) +
        ∑ d, conj (leftValue sign r x d) * rightD sign r x d u) := by
  simp only [rowD, comp_apply, _root_.sum_apply, add_apply, _root_.smul_apply, smul_eq_mul]
  apply congrArg (fun z : ℂ => projection r.imag z)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  change conj (leftValue sign r x d) * rightD sign r x d u +
      rightValue sign r x d * conj (leftD sign r x d u) =
    conj (leftD sign r x d u) * rightValue sign r x d +
      conj (leftValue sign r x d) * rightD sign r x d u
  ac_rfl

theorem hasFDerivAt_rowValue (sign : ι → ℤ) (r : Row n ι) (x : Parameters ι) :
    HasFDerivAt (rowValue sign r) (rowD sign r x) x := by
  have hleft (d : ZMod n) : HasFDerivAt (fun y => conj (leftValue sign r y d))
      (conjCLM.comp (leftD sign r x d)) x :=
    conjCLM.hasFDerivAt.comp x (hasFDerivAt_seedValue sign r.left r.perm x d)
  unfold rowValue rowD
  exact (projection r.imag).hasFDerivAt.comp x
    (HasFDerivAt.fun_sum (u := Finset.univ) (fun d _ =>
      (hleft d).fun_mul (hasFDerivAt_seedValue sign r.right (Equiv.refl _) x d)))

private def euclideanSeed (sign : ι → ℤ) (S : Seed n ι) (p : Equiv.Perm (ZMod n))
    (x : Parameters ι) : EuclideanSpace ℂ (ZMod n) :=
  WithLp.toLp 2 (seedValue sign S p x)

private def euclideanSeedD (sign : ι → ℤ) (S : Seed n ι) (p : Equiv.Perm (ZMod n))
    (x u : Parameters ι) : EuclideanSpace ℂ (ZMod n) :=
  WithLp.toLp 2 (fun d => seedD sign S p x d u)

private theorem euclideanSeed_bounds (sign : ι → ℤ) (hs : ∀ j, sign j = 1 ∨ sign j = -1)
    (S : Seed n ι) (p : Equiv.Perm (ZMod n)) (x y u : Parameters ι) :
    ‖euclideanSeed sign S p x‖ ≤ 1 ∧
    ‖euclideanSeedD sign S p x u‖ ≤ 2 * ‖u‖ ∧
    ‖euclideanSeed sign S p x - euclideanSeed sign S p y‖ ≤ 2 * ‖x - y‖ ∧
    ‖euclideanSeedD sign S p x u - euclideanSeedD sign S p y u‖ ≤ (4 * ‖x - y‖) * ‖u‖ := by
  simp only [euclideanSeed, euclideanSeedD, seedValue, seedD_apply]
  exact ⟨transform_norm_le _ _ _ zero_le_one (spectrum_norm sign hs S x),
    transform_norm_le _ _ _ (by positivity) (spectrumD_norm sign hs S x u),
    transform_diff_le _ _ _ _ (by positivity) (spectrum_diff sign hs S x y),
    transform_diff_le _ _ _ _ (by positivity) (spectrumD_diff sign hs S x y u)⟩

/-- The pointwise bounds used by the replay's rounding-error lemmas. -/
theorem seed_entry_bounds [DecidableEq ι] (sign : ι → ℤ)
    (hs : ∀ j, sign j = 1 ∨ sign j = -1)
    (S : Seed n ι) (p : Equiv.Perm (ZMod n)) (x : Parameters ι) (d : ZMod n) (j : ι) :
    ‖seedValue sign S p x d‖ ≤ 1 ∧ ‖seedD sign S p x d (Pi.single j 1)‖ ≤ 2 := by
  let u : Parameters ι := Pi.single (M := fun _ : ι => ℝ) j 1
  obtain ⟨hv, hd, _, _⟩ := euclideanSeed_bounds sign hs S p x x u
  constructor
  · exact (PiLp.norm_apply_le (euclideanSeed sign S p x) d).trans hv
  · have hunit : ‖u‖ = 1 := by
      change ‖Pi.single (M := fun _ : ι => ℝ) j 1‖ = 1
      rw [Pi.norm_single, norm_one]
    rw [hunit, mul_one] at hd
    exact (PiLp.norm_apply_le (euclideanSeedD sign S p x u) d).trans hd

private theorem inner_diff_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (a b c d : H) :
    ‖⟪a, b⟫_ℂ - ⟪c, d⟫_ℂ‖ ≤ ‖a - c‖ * ‖b‖ + ‖c‖ * ‖b - d‖ := by
  rw [show ⟪a, b⟫_ℂ - ⟪c, d⟫_ℂ = ⟪a - c, b⟫_ℂ + ⟪c, b - d⟫_ℂ by
    rw [inner_sub_left, inner_sub_right]; abel]
  exact (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))

private theorem pairing_eq (a b : ZMod n → ℂ) :
    (∑ d, conj (a d) * b d) = ⟪WithLp.toLp 2 a, WithLp.toLp 2 b⟫_ℂ := by
  rw [EuclideanSpace.inner_toLp_toLp, dotProduct]
  exact Finset.sum_congr rfl fun d _ => mul_comm _ _

theorem rowD_drift (sign : ι → ℤ) (hs : ∀ j, sign j = 1 ∨ sign j = -1)
    (r : Row n ι) (x y u : Parameters ι) :
    ‖rowD sign r x u - rowD sign r y u‖ ≤ (16 * ‖x - y‖) * ‖u‖ := by
  obtain ⟨_, _, hLxy, hDLxy⟩ := euclideanSeed_bounds sign hs r.left r.perm x y u
  obtain ⟨hLy, hDLy, _, _⟩ := euclideanSeed_bounds sign hs r.left r.perm y x u
  obtain ⟨hRx, hDRx, hRxy, hDRxy⟩ :=
    euclideanSeed_bounds sign hs r.right (Equiv.refl _) x y u
  rw [rowD_apply, rowD_apply, ← map_sub]
  refine (norm_projection_le _ _).trans ?_
  simp only [pairing_eq, add_sub_add_comm]
  change ‖(⟪euclideanSeedD sign r.left r.perm x u,
              euclideanSeed sign r.right (Equiv.refl _) x⟫_ℂ -
            ⟪euclideanSeedD sign r.left r.perm y u,
              euclideanSeed sign r.right (Equiv.refl _) y⟫_ℂ) +
          (⟪euclideanSeed sign r.left r.perm x,
              euclideanSeedD sign r.right (Equiv.refl _) x u⟫_ℂ -
            ⟪euclideanSeed sign r.left r.perm y,
              euclideanSeedD sign r.right (Equiv.refl _) y u⟫_ℂ)‖ ≤ _
  refine (norm_add_le _ _).trans
    ((add_le_add (inner_diff_le _ _ _ _) (inner_diff_le _ _ _ _)).trans ?_)
  calc
    _ ≤ (4 * ‖x - y‖) * ‖u‖ * 1 + (2 * ‖u‖) * (2 * ‖x - y‖) +
        ((2 * ‖x - y‖) * (2 * ‖u‖) + 1 * ((4 * ‖x - y‖) * ‖u‖)) := by
      exact add_le_add
        (add_le_add (mul_le_mul hDLxy hRx (norm_nonneg _) (by positivity))
          (mul_le_mul hDLy hRxy (norm_nonneg _) (by positivity)))
        (add_le_add (mul_le_mul hLxy hDRx (norm_nonneg _) (by positivity))
          (mul_le_mul hLy hDRxy (norm_nonneg _) zero_le_one))
    _ = _ := by ring

def residual (sign : ι → ℤ) (rows : ι → Row n ι) (x : Parameters ι) : Parameters ι :=
  fun i => rowValue sign (rows i) x

def derivative (sign : ι → ℤ) (rows : ι → Row n ι) (x : Parameters ι) :
    Parameters ι →L[ℝ] Parameters ι :=
  ContinuousLinearMap.pi fun i => rowD sign (rows i) x

theorem hasFDerivAt_residual (sign : ι → ℤ) (rows : ι → Row n ι) (x : Parameters ι) :
    HasFDerivAt (residual sign rows) (derivative sign rows x) x :=
  hasFDerivAt_pi.mpr fun i => hasFDerivAt_rowValue sign (rows i) x

/-- Uniform drift in the operator norm induced by the two coordinate sup norms. -/
theorem derivative_drift (sign : ι → ℤ) (hs : ∀ j, sign j = 1 ∨ sign j = -1)
    (rows : ι → Row n ι) (x y : Parameters ι) :
    ‖derivative sign rows x - derivative sign rows y‖ ≤ 16 * ‖x - y‖ := by
  apply opNorm_le_bound _ (by positivity)
  intro u
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  exact fun i => rowD_drift sign hs (rows i) x y u

end System

end

end ChirpedAnalyticDrift
end

/- ChirpedFinite -/
section
/- Adapted from the-omega-institute/trureturing at commit 6b3acec2, distributed under Apache-2.0. -/

namespace ChirpedFinite

open scoped BigOperators

abbrev Gaussian := ℤ × ℤ
abbrev Dyadic := ℤ × ℤ

def scale : ℤ := 2 ^ 64
def radiusDen : ℤ := 2 ^ 30

def gmul (z w : Gaussian) : Gaussian :=
  (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

def gconj (z : Gaussian) : Gaussian := (z.1, -z.2)
def gscale (a : ℤ) (z : Gaussian) : Gaussian := (a * z.1, a * z.2)

/-- The divisor at every call site is positive. Integer division is Euclidean. -/
def floorPair (z : Gaussian) (d : ℤ) : Gaussian := (z.1 / d, z.2 / d)

def taylorNumerator (a b : ℤ) (p : ℕ) : ℤ :=
  ∑ k ∈ Finset.range 12, (-1 : ℤ) ^ k *
    (((22 + p).factorial / (2 * k + p).factorial : ℕ) : ℤ) *
    a ^ (2 * k + p) * b ^ (22 + p - (2 * k + p))

def taylorDen (b : ℤ) (p : ℕ) : ℤ :=
  ((22 + p).factorial : ℤ) * b ^ (22 + p)

def taylorFloor (a b : ℤ) (p : ℕ) : ℤ :=
  scale * taylorNumerator a b p / taylorDen b p

def root (n j : ℕ) : Gaussian :=
  let a := 314159265358979323846 * (j : ℤ)
  let b := 4 * (n : ℤ) * (10 ^ 20)
  let square := fun z => floorPair (gmul z z) scale
  square (square (square (taylorFloor a b 0, taylorFloor a b 1)))

def dyadicNumerator (x : Dyadic) : ℤ := x.1 * 2 ^ x.2.toNat
def dyadicDenominator (x : Dyadic) : ℤ := 2 ^ (-x.2).toNat

theorem dyadicDenominator_pos (x : Dyadic) : 0 < dyadicDenominator x := by
  unfold dyadicDenominator
  positivity

def normalize (exponent : ℕ) (x : Dyadic) : ℤ :=
  x.1 * 2 ^ (x.2 + (exponent : ℤ)).toNat

def cayleyDen (x : Dyadic) : ℤ := dyadicNumerator x ^ 2 + dyadicDenominator x ^ 2

theorem cayleyDen_pos (x : Dyadic) : 0 < cayleyDen x :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (dyadicDenominator_pos x) _)

def cayley (x : Dyadic) (s : ℤ) : Gaussian × Gaussian :=
  let a := dyadicNumerator x
  let b := dyadicDenominator x
  let aa := a ^ 2
  let bb := b ^ 2
  let d := cayleyDen x
  (floorPair (gscale scale (s * (bb - aa), s * 2 * a * b)) d,
   floorPair (gscale scale (-s * 4 * (a * b) * bb, s * 2 * bb * (bb - aa))) (d ^ 2))

/-- Exact sums, with half-open consecutive intervals for the computational proofs. -/
def sumRange {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) : α :=
  ∑ i ∈ Finset.range n, f i

def sumWindow {α : Type*} [AddCommMonoid α] (first len : ℕ) (f : ℕ → α) : α :=
  sumRange len (fun j => f (first + j))

theorem sumRange_congr {α : Type*} [AddCommMonoid α] {n : ℕ} {f g : ℕ → α}
    (h : ∀ i, i < n → f i = g i) : sumRange n f = sumRange n g :=
  Finset.sum_congr rfl (fun i hi => h i (Finset.mem_range.mp hi))

theorem sumRange_split {α : Type*} [AddCommMonoid α] (f : ℕ → α) (a b : ℕ) :
    sumRange (a + b) f = sumRange a f + sumWindow a b f :=
  Finset.sum_range_add f a b

theorem sumRange_fin {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    (∑ i : Fin n, f i.val) = sumRange n f :=
  (Finset.sum_range f).symm

def width : ℕ := 8

def chunkLen (n b : ℕ) : ℕ := if b < n / width then width else n % width

def sumChunks {α : Type*} [AddCommMonoid α] (n : ℕ) (part : ℕ → α) : α :=
  sumRange (n / width) part + part (n / width)

private theorem fullChunks {α : Type*} [AddCommMonoid α] (f : ℕ → α) (k : ℕ) :
    sumRange k (fun b => sumWindow (b * width) width f) = sumRange (k * width) f := by
  induction k with
  | zero => simp [sumRange]
  | succ k ih =>
    rw [sumRange, Finset.sum_range_succ]
    change sumRange k (fun b => sumWindow (b * width) width f) +
      sumWindow (k * width) width f = sumRange ((k + 1) * width) f
    rw [ih, Nat.succ_mul, sumRange_split f (k * width) width]

theorem sumChunks_eq {α : Type*} [AddCommMonoid α] (n : ℕ) (f part : ℕ → α)
    (h : ∀ b, b < n / width + 1 → part b = sumWindow (b * width) (chunkLen n b) f) :
    sumChunks n part = sumRange n f := by
  have hfull : sumRange (n / width) part =
      sumRange (n / width) (fun b => sumWindow (b * width) width f) :=
    sumRange_congr (fun b hb => by
      simpa only [chunkLen, if_pos hb] using h b (Nat.lt_succ_of_lt hb))
  have hlast := h (n / width) (Nat.lt_succ_self _)
  rw [chunkLen, if_neg (Nat.lt_irrefl _)] at hlast
  rw [sumChunks, hfull, fullChunks, hlast, ← sumRange_split]
  exact congrArg (fun k => sumRange k f) ((Nat.add_comm _ _).trans (Nat.mod_add_div' n width))

/-- Assemble adjacent checked intervals without re-evaluating their contents. -/
theorem coverNext {P : ℕ → Prop} (first len : ℕ)
    (previous : ∀ i, i < first → P i)
    (current : ∀ j : Fin len, P (first + j.val)) :
    ∀ i, i < first + len → P i := by
  intro i hi
  by_cases h : i < first
  · exact previous i h
  · have hc := current ⟨i - first, by omega⟩
    rwa [show first + (i - first) = i by omega] at hc

theorem coverStart {P : ℕ → Prop} {len : ℕ} (h : ∀ i : Fin len, P i.val) :
    ∀ i, i < len → P i := fun i hi => h ⟨i, hi⟩

theorem coverOne {P : ℕ → Prop} (first : ℕ)
    (previous : ∀ i, i < first → P i) (current : P first) :
    ∀ i, i < first + 1 → P i := by
  intro i hi
  by_cases h : i < first
  · exact previous i h
  · rwa [show i = first by omega]

theorem coverFirst {P : ℕ → Prop} (h : P 0) : ∀ i, i < 1 → P i := by
  intro i hi
  rwa [show i = 0 by omega]

/-- The nonzero orbits are emitted in increasing order of least element.
Each orbit is traversed using the original signed generators modulo n. -/
private def orbitVisit (n : ℕ) (generators : List ℤ) :
    ℕ → List ℕ → List ℕ → List ℕ
  | 0, _, seen => seen
  | _ + 1, [], seen => seen
  | fuel + 1, x :: todo, seen =>
    let (todo', seen') := generators.foldl (fun (acc : List ℕ × List ℕ) g =>
      let y := ((g * (x : ℤ)) % (n : ℤ)).toNat
      if acc.2.contains y then acc else (y :: acc.1, y :: acc.2)) (todo, seen)
    orbitVisit n generators fuel todo' seen'

def spectralOrbits (n : ℕ) (generators : List ℤ) : List (List ℕ) :=
  let (_, revOrbits) := ((List.range n).drop 1).foldl
    (fun (acc : List ℕ × List (List ℕ)) i =>
      if acc.1.contains i then acc
      else
        let seen := orbitVisit n generators n [i] [i]
        let sorted := ((List.range n).drop 1).filter (fun j => seen.contains j)
        (sorted ++ acc.1, sorted :: acc.2))
    ([], [])
  revOrbits.reverse

structure Chirp where
  phase : ℕ
  generators : List ℤ
  first : ℕ
  orbits : List (List ℕ)
  deriving DecidableEq, Inhabited

inductive Seed where
  | chirped (layout : Chirp)
  | constantSpectrum (parameter : ℕ)
  deriving DecidableEq, Inhabited

structure Constraint where
  left : ℕ
  power : ℕ
  right : ℕ
  includeImag : Bool
  deriving DecidableEq, Inhabited

def equationRows (constraints : List Constraint) : List (ℕ × Bool) :=
  (List.range constraints.length).map (fun j => (j, false)) ++
    ((List.range constraints.length).filter (fun j =>
      (constraints.getD j default).includeImag)).map (fun j => (j, true))

def component (imag : Bool) (z : Gaussian) : ℤ := if imag then z.2 else z.1

def chirpExponent (n : ℕ) (layout : Chirp) (d : ℕ) : ℕ :=
  ((n + 1) / 2) * layout.phase * d ^ 2

def coefficient (n : ℕ) (roots : ℕ → Gaussian) (e d : ℕ) (orbit : List ℕ) : Gaussian :=
  sumRange orbit.length (fun j => roots ((e + d * orbit.getD j 0) % n))

def seedValue (n : ℕ) (roots phases : ℕ → Gaussian) (d : ℕ) : Seed → Gaussian
  | .chirped layout =>
    let e := chirpExponent n layout d
    let base := gscale scale (roots (e % n))
    let terms := sumRange layout.orbits.length (fun j =>
      gmul (coefficient n roots e d (layout.orbits.getD j [])) (phases (layout.first + j)))
    floorPair (base + terms) ((n : ℤ) * scale)
  | .constantSpectrum j =>
    (if d = 0 then ((scale, 0) : Gaussian) else 0) +
      floorPair (phases j - (scale, 0)) (n : ℤ)

def seedSlope (n : ℕ) (roots slopes : ℕ → Gaussian) (d j : ℕ) : Seed → Gaussian
  | .chirped layout =>
    if layout.first ≤ j ∧ j < layout.first + layout.orbits.length then
      let e := chirpExponent n layout d
      let orbit := layout.orbits.getD (j - layout.first) []
      floorPair (gmul (coefficient n roots e d orbit) (slopes j)) ((n : ℤ) * scale)
    else 0
  | .constantSpectrum k =>
    if j = k then floorPair (slopes j) (n : ℤ) else 0

def leftColumn (n inv : ℕ) (c : Constraint) (d : ℕ) : ℕ :=
  ((inv ^ c.power) % n * d) % n

def corrTerm (n inv : ℕ) (c : Constraint) (v : ℕ → ℕ → Gaussian) (d : ℕ) : Gaussian :=
  gmul (gconj (v c.left (leftColumn n inv c d))) (v c.right d)

def jacTerm (n inv : ℕ) (c : Constraint) (v : ℕ → ℕ → Gaussian)
    (dv : ℕ → ℕ → ℕ → Gaussian) (j d : ℕ) : Gaussian :=
  let dl := leftColumn n inv c d
  gmul (gconj (dv c.left dl j)) (v c.right d) +
    gmul (gconj (v c.left dl)) (dv c.right d j)

def rowWeight (m : ℕ) (a : ℕ → ℕ → ℤ) (i : ℕ) : ℤ := sumRange m (fun j => |a i j|)

def stepRow (n m : ℕ) (a : ℕ → ℕ → ℤ) (f : ℕ → ℤ) (i : ℕ) : ℤ :=
  |sumRange m (fun j => a i j * f j)| + rowWeight m a i * (120 * (n : ℤ) * scale)

def defectTerm (h : ℤ) (m : ℕ) (a j : ℕ → ℕ → ℤ) (i k : ℕ) : ℤ :=
  |h * (if i = k then 1 else 0) - sumRange m (fun l => a i l * j l k)|

def defectRow (h : ℤ) (n m : ℕ) (a j : ℕ → ℕ → ℤ) (i : ℕ) : ℤ :=
  sumRange m (defectTerm h m a j i) + rowWeight m a i * (m : ℤ) * (420 * (n : ℤ) * scale)

def contraction (defect weight : ℤ) : ℤ :=
  defect + 16 * weight * (scale ^ 2 / radiusDen)

end ChirpedFinite
end

/- ChirpedFiniteBridge -/
section
/- Adapted from the-omega-institute/trureturing at commit 6b3acec2, distributed under Apache-2.0. -/

namespace ChirpedFinite

open scoped BigOperators

noncomputable def decodeDyadic (x : Dyadic) : ℝ :=
  (x.1 : ℝ) * (2 : ℝ) ^ x.2

theorem decodeDyadic_ratio (x : Dyadic) :
    decodeDyadic x = (dyadicNumerator x : ℝ) / (dyadicDenominator x : ℝ) := by
  have h : (x.2.toNat : ℤ) - ((-x.2).toNat : ℤ) = x.2 := by omega
  simp only [decodeDyadic, dyadicNumerator, dyadicDenominator, Int.cast_mul,
    Int.cast_pow, Int.cast_ofNat, mul_div_assoc]
  rw [← zpow_natCast_sub_natCast₀ (by norm_num : (2 : ℝ) ≠ 0), h]

theorem root_error {n : ℕ} (j : Fin n) :
    ‖ChirpedReplay.IntComplex.decode scale (root n j.val) -
      ChirpedReplay.unitPhase (2 * Real.pi * (j.val : ℝ) / n)‖ ≤ 45 / (scale : ℝ) :=
  ChirpedReplay.root_error j

theorem cayley_error (x : Dyadic) (s : ℤ) :
    ‖ChirpedReplay.IntComplex.decode scale (cayley x s).1 -
      ChirpedReplay.cayley (decodeDyadic x) s‖ ≤ 2 / (scale : ℝ) ∧
    ‖ChirpedReplay.IntComplex.decode scale (cayley x s).2 -
      ChirpedReplay.cayleySlope (decodeDyadic x) s‖ ≤ 2 / (scale : ℝ) := by
  rw [decodeDyadic_ratio]
  exact ChirpedReplay.cayley_error (dyadicNumerator x) (dyadicDenominator x) s (dyadicDenominator_pos x)

noncomputable def exactRoot (n j : ℕ) : ℂ :=
  ChirpedReplay.unitPhase (2 * Real.pi * (j : ℝ) / n)

noncomputable def exactCoefficient (n e d : ℕ) (orbit : List ℕ) : ℂ :=
  sumRange orbit.length (fun j => exactRoot n ((e + d * orbit.getD j 0) % n))

noncomputable def exactSeedValue (n : ℕ) (phases : ℕ → ℂ) (d : ℕ) : Seed → ℂ
  | .chirped layout =>
    let e := chirpExponent n layout d
    (exactRoot n (e % n) + sumRange layout.orbits.length (fun j =>
      exactCoefficient n e d (layout.orbits.getD j []) * phases (layout.first + j))) / (n : ℂ)
  | .constantSpectrum k => (if d = 0 then 1 else 0) + (phases k - 1) / (n : ℂ)

noncomputable def exactSeedSlope (n : ℕ) (slopes : ℕ → ℂ) (d j : ℕ) : Seed → ℂ
  | .chirped layout =>
    if layout.first ≤ j ∧ j < layout.first + layout.orbits.length then
      let e := chirpExponent n layout d
      exactCoefficient n e d (layout.orbits.getD (j - layout.first) []) * slopes j / (n : ℂ)
    else 0
  | .constantSpectrum k => if j = k then slopes j / (n : ℂ) else 0

/-- Use the same row selector and left-column permutation for both arithmetic and analytic values. -/
def selectRows {m n : ℕ} {K : Type*} (inverse : ℕ) (pick : Fin m → Constraint)
    (v : ℕ → ℕ → K) (dv : ℕ → ℕ → ℕ → K) : ChirpedReplay.CorrelationRows (Fin m) n K where
  left i d := v (pick i).left (leftColumn n inverse (pick i) d.val)
  right i d := v (pick i).right d.val
  leftSlope i j d := dv (pick i).left (leftColumn n inverse (pick i) d.val) j.val
  rightSlope i j d := dv (pick i).right d.val j.val

theorem selectRows_residual {m n : ℕ} (inverse : ℕ) (pick : Fin m → Constraint)
    (v : ℕ → ℕ → Gaussian) (dv : ℕ → ℕ → ℕ → Gaussian) (imag : Fin m → Bool) (i : Fin m) :
    (selectRows (n := n) inverse pick v dv).residual imag i =
      component (imag i) (sumRange n (corrTerm n inverse (pick i) v)) :=
  congrArg (component (imag i)) (sumRange_fin n (corrTerm n inverse (pick i) v))

theorem selectRows_jacobian {m n : ℕ} (inverse : ℕ) (pick : Fin m → Constraint)
    (v : ℕ → ℕ → Gaussian) (dv : ℕ → ℕ → ℕ → Gaussian) (imag : Fin m → Bool) (i j : Fin m) :
    (selectRows (n := n) inverse pick v dv).jacobian imag i j =
      component (imag i) (sumRange n (jacTerm n inverse (pick i) v dv j.val)) := by
  have h := sumRange_fin n (jacTerm n inverse (pick i) v dv j.val)
  simp only [jacTerm, Finset.sum_add_distrib] at h
  exact congrArg (component (imag i)) h

theorem dyadicExponent_eq {m : ℕ} (y : Matrix (Fin m) (Fin m) Dyadic) (exponent : ℕ)
    (hle : ∀ i j, (-(y i j).2).toNat ≤ exponent) (i j : Fin m)
    (heq : (-(y i j).2).toNat = exponent) :
    ChirpedReplay.dyadicExponent y = exponent := by
  apply le_antisymm
  · unfold ChirpedReplay.dyadicExponent
    exact Finset.sup_le (fun i _ => Finset.sup_le (fun j _ => hle i j))
  · rw [← heq]
    exact (Finset.le_sup (f := fun j => (-(y i j).2).toNat) (Finset.mem_univ j)).trans
      (Finset.le_sup (f := fun i => Finset.univ.sup fun j => (-(y i j).2).toNat)
        (Finset.mem_univ i))

theorem rowWeight_fin (m : ℕ) (a : ℕ → ℕ → ℤ) (i : Fin m) :
    ChirpedReplay.rowWeight (fun (j k : Fin m) => a j.val k.val) i = rowWeight m a i.val :=
  sumRange_fin m (fun j => |a i.val j|)

theorem stepRow_fin (n m : ℕ) (a : ℕ → ℕ → ℤ) (f : ℕ → ℤ) (i : Fin m) :
    ChirpedReplay.stepRow scale n (fun (j k : Fin m) => a j.val k.val) (fun j => f j.val) i =
      stepRow n m a f i.val := by
  simp only [ChirpedReplay.stepRow, stepRow, rowWeight_fin]
  rw [sumRange_fin m (fun j => a i.val j * f j)]

theorem defectRow_fin (D : ℤ) (n m : ℕ) (a j : ℕ → ℕ → ℤ) (i : Fin m) :
    ChirpedReplay.defectRow D scale n
      (fun (k l : Fin m) => a k.val l.val) (fun (k l : Fin m) => j k.val l.val) i =
      defectRow (D * scale ^ 2) n m a j i.val := by
  simp only [ChirpedReplay.defectRow, defectRow, rowWeight_fin, Fintype.card_fin]
  congr 1
  refine Eq.trans ?_ (sumRange_fin m (defectTerm (D * scale ^ 2) m a j i.val))
  apply Finset.sum_congr rfl
  intro k _
  simp only [ChirpedReplay.denominator, defectTerm, Fin.ext_iff]
  rw [sumRange_fin m (fun l => a i.val l * j l k.val)]

end ChirpedFinite
end

/- ChirpedAnalyticReplayBridge -/
section
/- Adapted from the-omega-institute/trureturing at commit 6b3acec2, distributed under Apache-2.0. -/

open scoped BigOperators ComplexConjugate

namespace ChirpedAnalyticDrift.ReplayBridge

noncomputable section

open ChirpedFinite

variable {n m : ℕ} [NeZero n]

private def slot (m j : ℕ) : Option (Fin m) :=
  if h : j < m then some ⟨j, h⟩ else none

private def tagged (m : ℕ) (c : Chirp) : List (ℕ × Option (Fin m)) :=
  (0, none) :: (List.range c.orbits.length).flatMap
    (fun i => (c.orbits.getD i []).map (fun l => (l, slot m (c.first + i))))

private def label (m : ℕ) (c : Chirp) (l : ℕ) : Option (Fin m) :=
  ((tagged m c).find? (fun a => a.1 == l)).bind Prod.snd

/-- The left list is the replay's actual enumeration of frequency occurrences.
The right list runs once over every frequency with its assigned parameter. -/
def OrbitTable (n m : ℕ) (c : Chirp) : Prop :=
  (tagged m c).Perm ((List.range n).map fun l => (l, label m c l))

instance (n m : ℕ) (c : Chirp) : Decidable (OrbitTable n m c) :=
  inferInstanceAs (Decidable ((tagged m c).Perm ((List.range n).map fun l => (l, label m c l))))

private theorem find_tagged_of_nodup {α : Type*} {xs : List (ℕ × α)} {a : ℕ × α}
    (hn : (xs.map Prod.fst).Nodup) (ha : a ∈ xs) :
    xs.find? (fun b => b.1 == a.1) = some a := by
  induction xs with
  | nil => simp at ha
  | cons b xs ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · simp
    · obtain ⟨hb, htail⟩ := List.nodup_cons.mp hn
      have hne : b.1 ≠ a.1 := fun h => hb (h ▸ List.mem_map_of_mem ha)
      simp [List.find?_cons, hne, ih htail ha]

/-- The orbit partition determines the tagged table since each frequency occurs once. -/
theorem orbitTable_of_partition {n m : ℕ} (c : Chirp)
    (h : (0 :: c.orbits.flatten).Perm (List.range n)) : OrbitTable n m c := by
  have horbits : ((List.range c.orbits.length).map (fun i => c.orbits.getD i [])) = c.orbits := by
    apply List.ext_getElem (by simp)
    intro i _ hi
    rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem c.orbits [] hi]
  have hkeys : ((tagged m c).map Prod.fst).Perm (List.range n) := by
    unfold tagged
    rw [List.map_cons, List.map_flatMap]
    simp only [List.map_map, Function.comp_def, List.map_id_fun', id_eq]
    rw [List.flatMap_def, horbits]
    exact h
  have hn := hkeys.nodup_iff.mpr List.nodup_range
  have htag : tagged m c = ((tagged m c).map Prod.fst).map (fun l => (l, label m c l)) := by
    calc
      tagged m c = (tagged m c).map id := (List.map_id _).symm
      _ = _ := by
        rw [List.map_map, List.map_inj_left]
        intro a ha
        simp [Function.comp_def, label, find_tagged_of_nodup hn ha]
  change (tagged m c).Perm _
  exact htag.symm ▸ hkeys.map (fun l => (l, label m c l))

def ValidSeed (n m : ℕ) : ChirpedFinite.Seed → Prop
  | .chirped c => c.first + c.orbits.length ≤ m ∧ OrbitTable n m c
  | .constantSpectrum k => k < m

instance (n m : ℕ) (s : ChirpedFinite.Seed) : Decidable (ValidSeed n m s) := by
  cases s <;> (unfold ValidSeed; infer_instance)

def pullback (s : ChirpedFinite.Seed) : ChirpedAnalyticDrift.Seed n (Fin m) :=
  match s with
  | .chirped c => ⟨(((n + 1) / 2 * c.phase : ℕ) : ZMod n), fun l => label m c l.val⟩
  | .constantSpectrum k => ⟨0, fun l => if l = 0 then slot m k else none⟩

def phaseAt (sign : Fin m → ℤ) (x : Fin m → ℝ) (j : ℕ) : ℂ :=
  if h : j < m then ChirpedReplay.cayley (x ⟨j, h⟩) (sign ⟨j, h⟩) else 0

def slopeAt (sign : Fin m → ℤ) (x : Fin m → ℝ) (j : ℕ) : ℂ :=
  if h : j < m then ChirpedReplay.cayleySlope (x ⟨j, h⟩) (sign ⟨j, h⟩) else 0

private def payload (sign : Fin m → ℤ) (x : Fin m → ℝ) : Option (Fin m) → ℂ
  | none => 1
  | some i => ChirpedReplay.cayley (x i) (sign i)

private def payloadD (sign : Fin m → ℤ) (x u : Fin m → ℝ) : Option (Fin m) → ℂ
  | none => 0
  | some i => u i • ChirpedReplay.cayleySlope (x i) (sign i)

private theorem payload_slot (sign : Fin m → ℤ) (x : Fin m → ℝ)
    {j : ℕ} (hj : j < m) :
    payload sign x (slot m j) = phaseAt sign x j := by
  simp [slot, hj, phaseAt, payload]

private theorem payloadD_slot (sign : Fin m → ℤ) (x : Fin m → ℝ) (i : Fin m)
    {j : ℕ} (hj : j < m) :
    payloadD sign x (Pi.single i 1) (slot m j) =
      if j = i.val then slopeAt sign x j else 0 := by
  by_cases hji : j = i.val
  · subst j
    simp [slot, i.isLt, slopeAt, payloadD]
  · have hi : (⟨j, hj⟩ : Fin m) ≠ i := fun h => hji (congrArg Fin.val h)
    simp [slot, hj, payloadD, Pi.single_eq_of_ne hi, hji]

private theorem spectrum_eq_payload (sign : Fin m → ℤ) (s : ChirpedFinite.Seed)
    (x : Fin m → ℝ) (l : ZMod n) :
    spectrum sign (pullback s) x l =
      payload sign x ((pullback s : ChirpedAnalyticDrift.Seed n (Fin m)).coord l) := by
  unfold spectrum
  cases (pullback s : ChirpedAnalyticDrift.Seed n (Fin m)).coord l <;> rfl

private theorem spectrumD_eq_payload (sign : Fin m → ℤ) (s : ChirpedFinite.Seed)
    (x u : Fin m → ℝ) (l : ZMod n) :
    spectrumD sign (pullback s) x l u =
      payloadD sign x u ((pullback s : ChirpedAnalyticDrift.Seed n (Fin m)).coord l) := by
  unfold spectrumD
  cases (pullback s : ChirpedAnalyticDrift.Seed n (Fin m)).coord l <;>
    simp [payloadD, ContinuousLinearMap.smulRight_apply]

private theorem stdAddChar_eq_exactRoot (a : ZMod n) :
    ZMod.stdAddChar a = exactRoot n a.val := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply, exactRoot, ChirpedReplay.unitPhase]
  push_cast
  congr 1
  ring

private theorem sum_zmod_val (f : ℕ → ℂ) :
    (∑ j : ZMod n, f j.val) = sumRange n f := by
  let e : ZMod n ≃ Fin n :=
    { toFun := fun j => ⟨j.val, ZMod.val_lt j⟩
      invFun := fun j => (j.val : ZMod n)
      left_inv := ZMod.natCast_zmod_val
      right_inv := fun j => Fin.ext (ZMod.val_natCast_of_lt j.isLt) }
  exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).trans (sumRange_fin n f)

private theorem sumRange_list (k : ℕ) (f : ℕ → ℂ) :
    ((List.range k).map f).sum = sumRange k f := by
  induction k with
  | zero => simp [sumRange]
  | succ k ih => simp only [List.sum_range_succ, ih, sumRange, Finset.sum_range_succ]

private theorem list_sum_flatMap {α : Type*} (l : List α) (f : α → List ℂ) :
    (l.flatMap f).sum = (l.map fun i => (f i).sum).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [List.flatMap_cons, List.sum_append, ih]

private theorem list_sum_getD (l : List ℕ) (f : ℕ → ℂ) :
    (l.map f).sum = sumRange l.length (fun i => f (l.getD i 0)) := by
  induction l with
  | nil => simp [sumRange]
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih]
    simp [sumRange, Finset.sum_range_succ', List.getD_cons_zero, List.getD_cons_succ, add_comm]

private theorem chirped_sum (c : Chirp) (hc : OrbitTable n m c) (d : ZMod n)
    (w : Option (Fin m) → ℂ) :
    transform (((n + 1) / 2 * c.phase : ℕ) : ZMod n) (Equiv.refl _)
      (fun l => w (label m c l.val)) d =
        (exactRoot n (chirpExponent n c d.val % n) * w none +
          sumRange c.orbits.length (fun i =>
            exactCoefficient n (chirpExponent n c d.val) d.val (c.orbits.getD i []) *
              w (slot m (c.first + i)))) / (n : ℂ) := by
  let e := chirpExponent n c d.val
  let rootAt (l : ℕ) := exactRoot n ((e + d.val * l) % n)
  have hcast (l : ZMod n) :
      (((n + 1) / 2 * c.phase : ℕ) : ZMod n) * d ^ 2 + l * d =
        ((e + d.val * l.val : ℕ) : ZMod n) := by
    simp only [e, chirpExponent, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val]
    ring
  have he (l : ZMod n) :
      ZMod.stdAddChar ((((n + 1) / 2 * c.phase : ℕ) : ZMod n) * d ^ 2 + l * d) =
        rootAt l.val := by
    rw [hcast, stdAddChar_eq_exactRoot, ZMod.val_natCast]
  rw [transform_eq_sum]
  simp only [Equiv.refl_apply, he]
  rw [sum_zmod_val (fun l => rootAt l * w (label m c l)), ← sumRange_list,
    div_eq_mul_inv, mul_comm ((n : ℂ)⁻¹)]
  congr 1
  change (tagged m c).Perm ((List.range n).map fun l => (l, label m c l)) at hc
  have hperm := (hc.map (fun a => rootAt a.1 * w a.2)).sum_eq
  simp only [List.map_map, Function.comp_def] at hperm
  rw [← hperm]
  unfold tagged
  simp only [List.map_cons, List.sum_cons, List.map_flatMap, List.map_map, Function.comp_def,
    list_sum_flatMap]
  rw [sumRange_list]
  have hzero : rootAt 0 = exactRoot n (chirpExponent n c d.val % n) := by simp [rootAt, e]
  rw [hzero]
  congr 1
  apply sumRange_congr
  intro i _
  rw [List.sum_map_mul_right, list_sum_getD] <;> rfl

private theorem constant_sum (d : ZMod n) (q z : ℂ) :
    transform 0 (Equiv.refl _) (fun l => if l = 0 then q else z) d =
      (if d = 0 then z else 0) + (q - z) / (n : ℂ) := by
  classical
  have hterm (l : ZMod n) :
      ZMod.stdAddChar (l * d) * (if l = 0 then q else z) =
        ZMod.stdAddChar (d * l) * z + (if l = 0 then q - z else 0) := by
    by_cases hl : l = 0
    · subst l
      simp [AddChar.map_zero_eq_one]
    · simp [hl, mul_comm l d]
  simp only [transform_eq_sum, Equiv.refl_apply, zero_mul, zero_add, hterm,
    Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    phase_sum]
  have hn : (n : ℂ) ≠ 0 := NeZero.ne _
  by_cases hd : d = 0 <;> simp [hd, mul_add, ← mul_assoc, hn, div_eq_inv_mul]

theorem seedValue_eq (sign : Fin m → ℤ) (s : ChirpedFinite.Seed) (hs : ValidSeed n m s)
    (x : Fin m → ℝ) (d : ZMod n) :
    seedValue sign (pullback s) (Equiv.refl _) x d =
      exactSeedValue n (phaseAt sign x) d.val s := by
  unfold seedValue
  have hSpectrum : spectrum sign (pullback s : ChirpedAnalyticDrift.Seed n (Fin m)) x =
      fun l => payload sign x ((pullback s : ChirpedAnalyticDrift.Seed n (Fin m)).coord l) :=
    funext (spectrum_eq_payload sign s x)
  rw [hSpectrum]
  cases s with
  | chirped c =>
    rcases hs with ⟨hsize, horbits⟩
    change transform (((n + 1) / 2 * c.phase : ℕ) : ZMod n) (Equiv.refl _)
      (fun l => payload sign x (label m c l.val)) d = _
    rw [chirped_sum c horbits d (payload sign x)]
    unfold exactSeedValue
    congr 1
    have hnone : payload sign x none = 1 := rfl
    rw [hnone, mul_one]
    congr 1
    apply sumRange_congr
    intro i hi
    rw [payload_slot sign x (j := c.first + i) (by omega)]
  | constantSpectrum k =>
    change transform 0 _ (fun l => payload sign x (if l = 0 then slot m k else none)) d = _
    have h : (fun l : ZMod n => payload sign x (if l = 0 then slot m k else none)) =
        fun l => if l = 0 then phaseAt sign x k else 1 := by
      funext l
      by_cases hl : l = 0
      · simpa only [hl, ite_true] using payload_slot sign x hs
      · simp [hl, payload]
    rw [h, constant_sum]
    have hd : d.val = 0 ↔ d = 0 := by
      constructor
      · intro he
        exact (ZMod.natCast_zmod_val d).symm.trans (by simp [he])
      · rintro rfl
        simp
    simp [exactSeedValue, hd]

theorem seedD_single_eq (sign : Fin m → ℤ) (s : ChirpedFinite.Seed) (hs : ValidSeed n m s)
    (x : Fin m → ℝ) (d : ZMod n) (j : Fin m) :
    seedD sign (pullback s) (Equiv.refl _) x d (Pi.single j 1) =
      exactSeedSlope n (slopeAt sign x) d.val j.val s := by
  rw [congrFun (seedD_apply sign (pullback s) (Equiv.refl _) x (Pi.single j 1)) d]
  have hSpectrum :
      (fun l : ZMod n => spectrumD sign (pullback s) x l (Pi.single j 1)) =
        fun l => payloadD sign x (Pi.single j 1)
          ((pullback s : ChirpedAnalyticDrift.Seed n (Fin m)).coord l) :=
    funext (fun l => spectrumD_eq_payload sign s x (Pi.single j 1) l)
  rw [hSpectrum]
  cases s with
  | chirped c =>
    rcases hs with ⟨hsize, horbits⟩
    change transform (((n + 1) / 2 * c.phase : ℕ) : ZMod n) (Equiv.refl _)
      (fun l => payloadD sign x (Pi.single j 1) (label m c l.val)) d = _
    rw [chirped_sum c horbits d (payloadD sign x (Pi.single j 1))]
    simp only [payloadD, mul_zero, zero_add, exactSeedSlope]
    let term (i : ℕ) := exactCoefficient n (chirpExponent n c d.val) d.val (c.orbits.getD i [])
    have hsum :
        sumRange c.orbits.length (fun i => term i * payloadD sign x (Pi.single j 1)
          (slot m (c.first + i))) =
        sumRange c.orbits.length (fun i => term i *
          (if c.first + i = j.val then slopeAt sign x j.val else 0)) := by
      apply sumRange_congr
      intro i hi
      rw [payloadD_slot sign x j (by omega)]
      split_ifs with heq
      · rw [heq]
      · rfl
    change (sumRange c.orbits.length (fun i => term i * payloadD sign x (Pi.single j 1)
      (slot m (c.first + i)))) / (n : ℂ) = _
    rw [hsum]
    by_cases hj : c.first ≤ j.val ∧ j.val < c.first + c.orbits.length
    · rw [if_pos hj]
      have hk : j.val - c.first ∈ Finset.range c.orbits.length := Finset.mem_range.mpr (by omega)
      have he : c.first + (j.val - c.first) = j.val := by omega
      simp only [sumRange]
      rw [Finset.sum_eq_single_of_mem (j.val - c.first) hk]
      · simp [he, term]
      · intro i hi hne
        have hn : c.first + i ≠ j.val := by omega
        simp [hn]
    · rw [if_neg hj]
      have hz : sumRange c.orbits.length
          (fun i => term i * (if c.first + i = j.val then slopeAt sign x j.val else 0)) =
            sumRange c.orbits.length (fun _ => 0) := by
        apply sumRange_congr
        intro i hi
        have hn : c.first + i ≠ j.val := by omega
        simp [hn]
      rw [hz]
      simp [sumRange]
  | constantSpectrum k =>
    change transform 0 _ (fun l => payloadD sign x (Pi.single j 1)
      (if l = 0 then slot m k else none)) d = _
    have h : (fun l : ZMod n =>
        payloadD sign x (Pi.single j 1) (if l = 0 then slot m k else none)) =
          fun l => if l = 0 then (if k = j.val then slopeAt sign x k else 0) else 0 := by
      funext l
      by_cases hl : l = 0
      · simpa only [hl, if_true] using payloadD_slot sign x j hs
      · simp [hl, payloadD]
    rw [h, constant_sum]
    by_cases he : k = j.val
    · simp [exactSeedSlope, he]
    · have hjk : j.val ≠ k := Ne.symm he
      simp [exactSeedSlope, he, hjk]

theorem exactSeed_entry_bounds (sign : Fin m → ℤ) (hSign : ∀ j, sign j = 1 ∨ sign j = -1)
    (s : ChirpedFinite.Seed) (hs : ValidSeed n m s) (x : Fin m → ℝ)
    (d : Fin n) (j : Fin m) :
    ‖exactSeedValue n (phaseAt sign x) d.val s‖ ≤ 1 ∧
      ‖exactSeedSlope n (slopeAt sign x) d.val j.val s‖ ≤ 2 := by
  have hd := ZMod.val_natCast_of_lt d.isLt
  simpa only [seedValue_eq sign s hs, seedD_single_eq sign s hs, hd] using
    seed_entry_bounds sign hSign (pullback s) (Equiv.refl _) x (d.val : ZMod n) j

private theorem perm_val (u : (ZMod n)ˣ) (inverse : ℕ) (hu : (u : ZMod n) = inverse)
    (c : Constraint) (d : ZMod n) :
    (((u ^ c.power).mulLeft) d).val = leftColumn n inverse c d.val := by
  have h :
      (u ^ c.power).mulLeft d =
        ((((inverse ^ c.power % n) * d.val : ℕ)) : ZMod n) := by
    change (↑(u ^ c.power) : ZMod n) * d = _
    rw [Units.val_pow_eq_pow_val, hu, Nat.cast_mul, ZMod.natCast_mod,
      Nat.cast_pow, ZMod.natCast_zmod_val]
  rw [h, ZMod.val_natCast] <;> rfl

/-- The two finite views used by the arithmetic tables, with the left columns
read through multiplication by the indicated power of a unit. -/
def replayRows (u : (ZMod n)ˣ) (pick : Fin m → Constraint) (imag : Fin m → Bool)
    (s : ℕ → ChirpedFinite.Seed) (i : Fin m) : Row n (Fin m) where
  left := pullback (s (pick i).left)
  right := pullback (s (pick i).right)
  perm := (u ^ (pick i).power).mulLeft
  imag := imag i

theorem residual_eq (sign : Fin m → ℤ) (u : (ZMod n)ˣ)
    (inverse : ℕ) (hu : (u : ZMod n) = inverse)
    (pick : Fin m → Constraint) (imag : Fin m → Bool) (s : ℕ → ChirpedFinite.Seed)
    (hL : ∀ i, ValidSeed n m (s (pick i).left)) (hR : ∀ i, ValidSeed n m (s (pick i).right))
    (x : Fin m → ℝ) :
    residual sign (replayRows u pick imag s) x =
      (selectRows (n := n) inverse pick
        (fun k d => exactSeedValue n (phaseAt sign x) d (s k))
        (fun k d j => exactSeedSlope n (slopeAt sign x) d j (s k))).exactResidual imag := by
  funext i
  unfold residual rowValue ChirpedReplay.CorrelationRows.exactResidual
  rw [projection_apply]
  congr 1
  let f (d : ℕ) :=
    conj (exactSeedValue n (phaseAt sign x) (leftColumn n inverse (pick i) d) (s (pick i).left)) *
      exactSeedValue n (phaseAt sign x) d (s (pick i).right)
  change _ = ∑ d : Fin n, f d.val
  calc
    _ = ∑ d : ZMod n, f d.val := by
      apply Finset.sum_congr rfl
      intro d _
      change conj (seedValue sign (pullback (s (pick i).left)) (Equiv.refl _)
          x ((u ^ (pick i).power).mulLeft d)) *
        seedValue sign (pullback (s (pick i).right)) (Equiv.refl _) x d = _
      rw [seedValue_eq sign _ (hL i), seedValue_eq sign _ (hR i), perm_val u inverse hu]
    _ = _ := (sum_zmod_val f).trans (sumRange_fin n f).symm

theorem jacobian_eq (sign : Fin m → ℤ) (u : (ZMod n)ˣ)
    (inverse : ℕ) (hu : (u : ZMod n) = inverse)
    (pick : Fin m → Constraint) (imag : Fin m → Bool) (s : ℕ → ChirpedFinite.Seed)
    (hL : ∀ i, ValidSeed n m (s (pick i).left)) (hR : ∀ i, ValidSeed n m (s (pick i).right))
    (x : Fin m → ℝ) :
    LinearMap.toMatrix' (derivative sign (replayRows u pick imag s) x).toLinearMap =
      (selectRows (n := n) inverse pick
        (fun k d => exactSeedValue n (phaseAt sign x) d (s k))
        (fun k d j => exactSeedSlope n (slopeAt sign x) d j (s k))).exactJacobian imag := by
  funext i j
  rw [LinearMap.toMatrix'_apply]
  change rowD sign (replayRows u pick imag s i) x (Pi.single j 1) = _
  rw [rowD_apply, projection_apply]
  unfold ChirpedReplay.CorrelationRows.exactJacobian ChirpedReplay.correlation
  congr 1
  let lval (d : ℕ) := exactSeedValue n (phaseAt sign x) (leftColumn n inverse (pick i) d)
    (s (pick i).left)
  let rval (d : ℕ) := exactSeedValue n (phaseAt sign x) d (s (pick i).right)
  let lder (d : ℕ) := exactSeedSlope n (slopeAt sign x) (leftColumn n inverse (pick i) d) j.val
    (s (pick i).left)
  let rder (d : ℕ) := exactSeedSlope n (slopeAt sign x) d j.val (s (pick i).right)
  have hl : (∑ d : ZMod n,
      conj (seedD sign (pullback (s (pick i).left)) (Equiv.refl _) x
        ((u ^ (pick i).power).mulLeft d) (Pi.single j 1)) *
          seedValue sign (pullback (s (pick i).right)) (Equiv.refl _) x d) =
        ∑ d : Fin n, conj (lder d.val) * rval d.val := by
    let f (d : ℕ) := conj (lder d) * rval d
    trans ∑ d : ZMod n, f d.val
    · apply Finset.sum_congr rfl
      intro d _
      rw [seedD_single_eq sign _ (hL i), seedValue_eq sign _ (hR i), perm_val u inverse hu]
    · exact (sum_zmod_val f).trans (sumRange_fin n f).symm
  have hr : (∑ d : ZMod n,
      conj (seedValue sign (pullback (s (pick i).left)) (Equiv.refl _) x
        ((u ^ (pick i).power).mulLeft d)) *
          seedD sign (pullback (s (pick i).right)) (Equiv.refl _) x d (Pi.single j 1)) =
        ∑ d : Fin n, conj (lval d.val) * rder d.val := by
    let f (d : ℕ) := conj (lval d) * rder d
    trans ∑ d : ZMod n, f d.val
    · apply Finset.sum_congr rfl
      intro d _
      rw [seedValue_eq sign _ (hL i), seedD_single_eq sign _ (hR i), perm_val u inverse hu]
    · exact (sum_zmod_val f).trans (sumRange_fin n f).symm
  exact congrArg₂ (· + ·) hl hr

end

end ChirpedAnalyticDrift.ReplayBridge
end

/- Basis -/
section
namespace MO316985.Basis
open Matrix ComplexConjugate
open scoped BigOperators

abbrev ExistsAt := SymmetricUnitaryGoal.At

theorem ofFamily {n : ℕ} (hn : 0<n) {V I : Type*} [Fintype V] [Fintype I]
    [DecidableEq V] [DecidableEq I] [Nonempty I]
    (vc : Fintype.card V=n) (ic : Fintype.card I=(n+1).choose 2)
    (A : I → Matrix V V ℂ) (sy : ∀ i, (A i).IsSymm)
    (un : ∀ i, A i ∈ Matrix.unitaryGroup V ℂ)
    (gr : ∀ i j, (A i * (A j)ᴴ).trace = if i=j then (n:ℂ) else 0) :
    ExistsAt n := by
  exact SymmetricUnitaryGoal.ofFamily n hn vc ic A un sy (fun i j h => by simpa [h] using gr i j)

end MO316985.Basis
end

/- ReplayBasis -/
section
/- Adapted from the-omega-institute/trureturing, commit 6b3acec2, Apache-2.0. -/
open scoped BigOperators ComplexConjugate
open ChirpedAnalyticDrift
open ChirpedAnalyticDrift.ReplayBridge (pullback ValidSeed replayRows)

namespace ChirpedBasisEndpoint

noncomputable section

section Fourier

variable {n m : ℕ} [NeZero n]

private abbrev half (n : ℕ) : ZMod n := (((n + 1) / 2 : ℕ) : ZMod n)

def chirp : ChirpedFinite.Seed → ℕ
  | .chirped c => c.phase
  | .constantSpectrum _ => 0

private theorem pullback_chirp (s : ChirpedFinite.Seed) :
    (pullback (n := n) (m := m) s).chirp = (chirp s : ZMod n) * half n := by
  cases s <;> simp [pullback, chirp, Nat.cast_mul, mul_comm]

def shift (u : (ZMod n)ˣ) (p : ℕ) (f : ZMod n → ℂ) : ZMod n → ℂ :=
  fun d => f ((u ^ p).mulLeft d)

theorem shift_zero (u : (ZMod n)ˣ) (f : ZMod n → ℂ) : shift u 0 f = f := by
  funext d
  change f ((↑(u ^ 0) : ZMod n) * d) = f d
  simp

private theorem shift_add (u : (ZMod n)ˣ) (a b : ℕ) (f : ZMod n → ℂ) :
    shift u (a + b) f = shift u a (shift u b f) := by
  funext d
  change f ((↑(u ^ (a + b)) : ZMod n) * d) = f (↑(u ^ b) * (↑(u ^ a) * d))
  rw [pow_add, Units.val_mul]
  congr 1
  ac_rfl

theorem shift_mod (u : (ZMod n)ˣ) (L : ℕ) (f : ZMod n → ℂ)
    (h : shift u L f = f) (p : ℕ) : shift u p f = shift u (p % L) f := by
  have hmul : ∀ k, shift u (L * k) f = f := by
    intro k
    induction k with
    | zero => simp only [mul_zero, shift_zero]
    | succ k ih => rw [Nat.mul_succ, shift_add, h, ih]
  calc
    shift u p f = shift u (p % L + L * (p / L)) f :=
      congrArg (fun k => shift u k f) (Nat.mod_add_div p L).symm
    _ = shift u (p % L) f := by rw [shift_add, hmul]

private def shiftedSpectrum (u : (ZMod n)ˣ) (μ : ZMod n → ℂ) : ZMod n → ℂ :=
  fun l => μ (u.mulLeft.symm l)

private theorem kernel_mul (u : (ZMod n)ˣ) (μ : ZMod n → ℂ) (d : ZMod n) :
    ChirpedCirculantGram.kernel μ (u.mulLeft d) =
      ChirpedCirculantGram.kernel (shiftedSpectrum u μ) d := by
  have hsum : (∑ l, ZMod.stdAddChar (l * u.mulLeft d) * μ l) =
      ∑ l, ZMod.stdAddChar (l * d) * shiftedSpectrum u μ l := by
    refine Fintype.sum_equiv u.mulLeft
      (fun l => ZMod.stdAddChar (l * u.mulLeft d) * μ l)
      (fun l => ZMod.stdAddChar (l * d) * shiftedSpectrum u μ l) ?_
    intro l
    have harg : l * u.mulLeft d = u.mulLeft l * d := by
      change l * ((u : ZMod n) * d) = ((u : ZMod n) * l) * d
      ac_rfl
    simp only [shiftedSpectrum, Equiv.symm_apply_apply, harg]
  exact congrArg (fun z : ℂ => (n : ℂ)⁻¹ * z) hsum

private theorem shiftedSpectrum_even (u : (ZMod n)ˣ) {μ : ZMod n → ℂ}
    (hμ : ∀ l, μ (-l) = μ l) (l : ZMod n) :
    shiftedSpectrum u μ (-l) = shiftedSpectrum u μ l := by
  change μ ((↑(u⁻¹) : ZMod n) * -l) = μ ((↑(u⁻¹) : ZMod n) * l)
  rw [mul_neg, hμ]

private abbrev baseSpectrum (sign : Fin m → ℤ) (s : ChirpedFinite.Seed) (x : Fin m → ℝ) :=
  ChirpedAnalyticDrift.spectrum sign (pullback (n := n) s) x

abbrev baseSeed (sign : Fin m → ℤ) (s : ChirpedFinite.Seed) (x : Fin m → ℝ) :=
  seedValue sign (pullback (n := n) s) (Equiv.refl _) x

private theorem baseSpectrum_norm (sign : Fin m → ℤ) (hs : ∀ i, sign i = 1 ∨ sign i = -1)
    (s : ChirpedFinite.Seed) (x : Fin m → ℝ) (l : ZMod n) :
    ‖baseSpectrum sign s x l‖ = 1 := by
  unfold baseSpectrum
  cases h : (pullback (n := n) (m := m) s).coord l with
  | none => simp [ChirpedAnalyticDrift.spectrum, h]
  | some i =>
    simpa only [ChirpedAnalyticDrift.spectrum, h] using
      (ChirpedReplay.cayley_norm_bounds (x i) (sign i) (hs i)).1

private theorem baseSpectrum_even (sign : Fin m → ℤ)
    (s : ChirpedFinite.Seed) (x : Fin m → ℝ)
    (h : ∀ l : ZMod n, (pullback (m := m) s).coord (-l) = (pullback (m := m) s).coord l)
    (l : ZMod n) : baseSpectrum sign s x (-l) = baseSpectrum sign s x l := by
  unfold baseSpectrum ChirpedAnalyticDrift.spectrum
  rw [h l]

def shiftedChirp (u : (ZMod n)ˣ) (p : ℕ) (s : ChirpedFinite.Seed) : ZMod n :=
  (chirp s : ZMod n) * (↑(u ^ p) : ZMod n) ^ 2

private theorem baseSeed_eq (sign : Fin m → ℤ) (s : ChirpedFinite.Seed) (x : Fin m → ℝ) :
    baseSeed (n := n) sign s x =
      ChirpedCirculantGram.seed (half n) (chirp s) (baseSpectrum sign s x) := by
  funext d
  unfold baseSeed seedValue transform ChirpedCirculantGram.seed
  rw [Equiv.refl_apply, pullback_chirp]

/-- Reindexing the DFT scales the chirp by the square of the column multiplier
and pulls back the spectrum by its inverse. -/
private theorem shifted_seed (u : (ZMod n)ˣ) (p : ℕ) (sign : Fin m → ℤ)
    (s : ChirpedFinite.Seed) (x : Fin m → ℝ) :
    shift u p (baseSeed sign s x) = ChirpedCirculantGram.seed (half n) (shiftedChirp u p s)
      (shiftedSpectrum (u ^ p) (baseSpectrum sign s x)) := by
  rw [baseSeed_eq]
  funext d
  unfold shift ChirpedCirculantGram.seed
  rw [kernel_mul]
  have he : (chirp s : ZMod n) * half n * ((u ^ p).mulLeft d) ^ 2 =
      shiftedChirp u p s * half n * d ^ 2 := by
    change (chirp s : ZMod n) * half n * ((↑(u ^ p) : ZMod n) * d) ^ 2 = _
    unfold shiftedChirp
    ring
  rw [he]

theorem seed_period (u : (ZMod n)ˣ) (L : ℕ) (sign : Fin m → ℤ)
    (s : ChirpedFinite.Seed) (x : Fin m → ℝ) (hc : shiftedChirp u L s = (chirp s : ZMod n))
    (hs : ∀ l : ZMod n, (pullback (m := m) s).coord ((u ^ L).mulLeft l) =
      (pullback (m := m) s).coord l) :
    shift u L (baseSeed sign s x) = baseSeed sign s x := by
  have hμ : shiftedSpectrum (u ^ L) (baseSpectrum sign s x) = baseSpectrum sign s x := by
    funext l
    have h := hs ((u ^ L).mulLeft.symm l)
    rw [Equiv.apply_symm_apply] at h
    change baseSpectrum sign s x ((u ^ L).mulLeft.symm l) = baseSpectrum sign s x l
    unfold baseSpectrum ChirpedAnalyticDrift.spectrum
    rw [← h]
  rw [shifted_seed, hc, hμ, baseSeed_eq]

end Fourier

section Correlations

variable {n m : ℕ} [NeZero n]

def gram (f g : ZMod n → ℂ) : ℂ := ∑ d, conj (f d) * g d

private theorem gram_shift (u : (ZMod n)ˣ) (t : ℕ) (f g : ZMod n → ℂ) :
    gram (shift u t f) (shift u t g) = gram f g :=
  Fintype.sum_equiv (u ^ t).mulLeft _ _ (fun _ => rfl)

private theorem gram_swap (f g : ZMod n → ℂ) : conj (gram f g) = gram g f := by
  simp only [gram, map_sum, map_mul, starRingEnd_self_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- A shift that squares to the identity on the seed has real self-correlation. -/
private theorem midpoint_im_zero (u : (ZMod n)ˣ) (p : ℕ) (f : ZMod n → ℂ)
    (h : shift u (p + p) f = f) : (gram (shift u p f) f).im = 0 := by
  have hconj : conj (gram (shift u p f) f) = gram (shift u p f) f := by
    calc
      _ = gram f (shift u p f) := gram_swap _ _
      _ = gram (shift u p f) (shift u p (shift u p f)) := (gram_shift u p _ _).symm
      _ = gram (shift u p f) f := by rw [← shift_add, h]
  have him := congrArg Complex.im hconj
  rw [Complex.conj_im] at him
  linarith

def recordedGram (u : (ZMod n)ˣ) (v : ℕ → ZMod n → ℂ)
    (c : ChirpedFinite.Constraint) : ℂ :=
  gram (shift u c.power (v c.left)) (v c.right)

abbrev HasRow (pick : Fin m → ChirpedFinite.Constraint) (imag : Fin m → Bool)
    (c : ChirpedFinite.Constraint) (b : Bool) : Prop :=
  ∃ i, pick i = c ∧ imag i = b

theorem recorded_gram_zero (u : (ZMod n)ˣ) (sign : Fin m → ℤ)
    (data : ℕ → ChirpedFinite.Seed) (pick : Fin m → ChirpedFinite.Constraint)
    (imag : Fin m → Bool) (x : Fin m → ℝ) (c : ChirpedFinite.Constraint)
    (hF : residual sign (replayRows u pick imag data) x = 0)
    (hRe : HasRow pick imag c false)
    (hIm : HasRow pick imag c true ∨
      c.left = c.right ∧ shift u (c.power + c.power) (baseSeed sign (data c.left) x) =
        baseSeed sign (data c.left) x) :
    recordedGram u (fun a => baseSeed sign (data a) x) c = 0 := by
  let v := fun a => baseSeed (n := n) sign (data a) x
  have hrow (b : Bool) (h : HasRow pick imag c b) : projection b (recordedGram u v c) = 0 := by
    obtain ⟨i, hi, hb⟩ := h
    have hcoord := congrFun hF i
    change projection (imag i) (recordedGram u v (pick i)) = 0 at hcoord
    rw [hi, hb] at hcoord
    exact hcoord
  have hre : (recordedGram u v c).re = 0 := by
    simpa [projection_apply, ChirpedReplay.project] using hrow false hRe
  have him : (recordedGram u v c).im = 0 := by
    rcases hIm with him | ⟨he, hp⟩
    · simpa [projection_apply, ChirpedReplay.project] using hrow true him
    · unfold recordedGram
      rw [← he]
      exact midpoint_im_zero u c.power (v c.left) hp
  exact Complex.ext (hre.trans Complex.zero_re.symm) (him.trans Complex.zero_im.symm)

/-- A common shift of a recorded row is chosen using the longer of the two periods.
The residue checks below validate the choice against both periods. -/
private def commonShift (period : ℕ → ℕ) (c : ChirpedFinite.Constraint)
    (i j : ℕ × ℕ) : ℕ :=
  if period i.1 ≤ period j.1 then j.2 else i.2 + period i.1 - c.power % period i.1

private abbrev Covers (period : ℕ → ℕ) (c : ChirpedFinite.Constraint)
    (i j : ℕ × ℕ) : Prop :=
  c.left = i.1 ∧ c.right = j.1 ∧
    (c.power + commonShift period c i j) % period i.1 = i.2 ∧
    commonShift period c i j % period j.1 = j.2

def CoveredPair {b : ℕ} (period : ℕ → ℕ) (rows : Fin b → ChirpedFinite.Constraint)
    (i j : ℕ × ℕ) : Prop :=
  ∃ k, Covers period (rows k) i j ∨ Covers period (rows k) j i

instance {b : ℕ} (period : ℕ → ℕ) (rows : Fin b → ChirpedFinite.Constraint)
    (i j : ℕ × ℕ) : Decidable (CoveredPair period rows i j) := by
  unfold CoveredPair
  exact Fintype.decidableExistsFintype

theorem gram_zero_of_coverage {κ : Type*} (u : (ZMod n)ˣ) (period : ℕ → ℕ)
    (v : ℕ → ZMod n → ℂ) (orbit : κ → ℕ × ℕ)
    (rows : ℕ → ChirpedFinite.Constraint)
    (b : ℕ) (hperiod : ∀ i, shift u (period (orbit i).1) (v (orbit i).1) = v (orbit i).1)
    (hrows : ∀ k : Fin b, recordedGram u v (rows k.val) = 0)
    (hcover : ∀ i j, i ≠ j →
      CoveredPair period (fun k : Fin b => rows k.val) (orbit i) (orbit j))
    {i j : κ} (hij : i ≠ j) :
    gram (shift u (orbit i).2 (v (orbit i).1)) (shift u (orbit j).2 (v (orbit j).1)) = 0 := by
  have hforward (i j : κ) (k : Fin b) (hc : Covers period (rows k.val) (orbit i) (orbit j)) :
      gram (shift u (orbit i).2 (v (orbit i).1)) (shift u (orbit j).2 (v (orbit j).1)) = 0 := by
    let c := rows k.val
    let t := commonShift period c (orbit i) (orbit j)
    obtain ⟨hl, hr, hpl, hpr⟩ := hc
    change c.left = (orbit i).1 at hl
    change c.right = (orbit j).1 at hr
    change (c.power + t) % period (orbit i).1 = (orbit i).2 at hpl
    change t % period (orbit j).1 = (orbit j).2 at hpr
    have hleft : shift u t (shift u c.power (v c.left)) = shift u (orbit i).2 (v (orbit i).1) := by
      rw [← shift_add, hl, shift_mod u _ _ (hperiod i), add_comm t c.power, hpl]
    have hright : shift u t (v c.right) = shift u (orbit j).2 (v (orbit j).1) := by
      rw [hr, shift_mod u _ _ (hperiod j), hpr]
    rw [← hleft, ← hright, gram_shift]
    exact hrows k
  have h := hcover i j hij
  unfold CoveredPair at h
  obtain ⟨k, hk | hk⟩ := h
  · exact hforward i j k hk
  · rw [← gram_swap, hforward j i k hk, map_zero]

end Correlations

section Basis

variable {n m : ℕ} [NeZero n] {ι : Type*} [Fintype ι]

private def family (u : (ZMod n)ˣ) (sign : Fin m → ℤ) (data : ℕ → ChirpedFinite.Seed)
    (orbit : ι → ℕ × ℕ) (x : Fin m → ℝ) (i : ι × ZMod n) :
    Matrix (ZMod n) (ZMod n) ℂ :=
  let a := (orbit i.1).1
  let p := (orbit i.1).2
  ChirpedCirculantGram.chirped (shiftedChirp u p (data a)) i.2
    (shiftedSpectrum (u ^ p) (baseSpectrum sign (data a) x))

theorem assemble_at [Nonempty ι] [DecidableEq ι] (u : (ZMod n)ˣ) (sign : Fin m → ℤ)
    (data : ℕ → ChirpedFinite.Seed)
    (orbit : ι → ℕ × ℕ) (x : Fin m → ℝ) (hh : 2 * half n = 1)
    (hsign : ∀ j, sign j = 1 ∨ sign j = -1)
    (heven : ∀ i l, (pullback (n := n) (m := m) (data (orbit i).1)).coord (-l) =
      (pullback (n := n) (m := m) (data (orbit i).1)).coord l)
    (hgram : ∀ i j, i ≠ j →
      gram (shift u (orbit i).2 (baseSeed sign (data (orbit i).1) x))
        (shift u (orbit j).2 (baseSeed sign (data (orbit j).1) x)) = 0)
    (hcard : Fintype.card (ι × ZMod n) = (n + 1).choose 2) :
    MO316985.Basis.ExistsAt n := by
  classical
  let c (i : ι) := shiftedChirp u (orbit i).2 (data (orbit i).1)
  let μ (i : ι) := shiftedSpectrum (u ^ (orbit i).2) (baseSpectrum sign (data (orbit i).1) x)
  let A := family u sign data orbit x
  have hA (i : ι) (v : ZMod n) : A (i,v) = ChirpedCirculantGram.chirped (c i) v (μ i) := rfl
  have hnorm (i : ι) (l : ZMod n) : ‖μ i l‖ = 1 := baseSpectrum_norm sign hsign _ _ _
  have hunit (i : ι × ZMod n) : A i ∈ Matrix.unitaryGroup (ZMod n) ℂ := by
    rcases i with ⟨i,v⟩
    rw [hA]; exact ChirpedCirculantGram.chirped_unitary _ _ _ (hnorm i)
  have hsym (i : ι × ZMod n) : (A i).IsSymm := by
    rcases i with ⟨i,v⟩
    rw [hA]; exact ChirpedCirculantGram.chirped_transpose _ _ _
      (shiftedSpectrum_even _ (baseSpectrum_even sign _ x (heven i)))
  have hseed (i : ι) : ChirpedCirculantGram.seed (half n) (c i) (μ i) =
      shift u (orbit i).2 (baseSeed sign (data (orbit i).1) x) :=
    (shifted_seed u (orbit i).2 sign _ x).symm
  apply MO316985.Basis.ofFamily (Nat.pos_of_ne_zero (NeZero.ne n)) (ZMod.card n) hcard A hsym hunit
  rintro ⟨i,v⟩ ⟨j,w⟩
  rw [hA,hA]
  have hs {X Y : Matrix (ZMod n) (ZMod n) ℂ} : (X * Y.conjTranspose).trace =
      ∑ d : ZMod n × ZMod n, star (Y d.1 d.2) * X d.1 d.2 := by
    rw [Fintype.sum_prod_type]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm]
  rw [hs]
  by_cases eq : j=i
  · subst j
    rw [ChirpedCirculantGram.chirped_gram_same_seed _ hh _ _ _ _ (hnorm i)]
    by_cases e : v=w <;> simp [e,eq_comm]
  · rw [ChirpedCirculantGram.chirped_gram _ hh]
    change gram (ChirpedCirculantGram.seed (half n) (c j) (μ j))
      (ChirpedCirculantGram.seed (half n) (c i) (μ i)) * _ = _
    rw [hseed j,hseed i,hgram _ _ eq,zero_mul,if_neg]
    exact fun h => eq (congrArg Prod.fst h).symm

end Basis
end
end ChirpedBasisEndpoint
end

/- WideOrbit -/
section
namespace ChirpedBasisEndpoint
open scoped ComplexConjugate
variable {n : ℕ} [NeZero n]

private def shiftMatches (per : ℕ → ℕ) (row : ChirpedFinite.Constraint) (t : ℕ) (x y : ℕ × ℕ) : Prop :=
  row.left=x.1 ∧ row.right=y.1 ∧ (t+row.power)%per x.1=x.2 ∧ t%per y.1=y.2
private instance (per row t x y) : Decidable (shiftMatches per row t x y) := by unfold shiftMatches; infer_instance

def shiftCoverage (B K : ℕ) (per : ℕ → ℕ) (rows : ℕ → ChirpedFinite.Constraint) (x y : ℕ × ℕ) : Prop :=
  ∃ j : Fin B, ∃ t : Fin K, shiftMatches per (rows j.val) t.val x y ∨ shiftMatches per (rows j.val) t.val y x
instance (B K per rows x y) : Decidable (shiftCoverage B K per rows x y) := by
  unfold shiftCoverage; infer_instance

private theorem shift_plus (u : (ZMod n)ˣ) (a b : ℕ) (v : ZMod n → ℂ) :
    shift u (a+b) v=shift u a (shift u b v) := by
  funext d; change v ((↑(u^(a+b)):ZMod n)*d) = v (↑(u^b)*(↑(u^a)*d))
  rw [pow_add,Units.val_mul]; congr 1; ac_rfl

theorem orthCovered {R:Type*} (u : (ZMod n)ˣ) (per : ℕ → ℕ) (v : ℕ → ZMod n → ℂ)
    (orbit : R → ℕ × ℕ) (rows : ℕ → ChirpedFinite.Constraint) (b L : ℕ)
    (hp : ∀ i, shift u (per (orbit i).1) (v (orbit i).1)=v (orbit i).1)
    (hr : ∀ j:Fin b, recordedGram u v (rows j.val)=0)
    (hc : ∀ i j, i≠j → shiftCoverage b L per rows (orbit i) (orbit j))
    {i j : R} (h : i≠j) :
    gram (shift u (orbit i).2 (v (orbit i).1)) (shift u (orbit j).2 (v (orbit j).1))=0 := by
  have forward (i j:R) (k:Fin b) (t:Fin L) (e:shiftMatches per (rows k.val) t.val (orbit i) (orbit j)) :
      gram (shift u (orbit i).2 (v (orbit i).1)) (shift u (orbit j).2 (v (orbit j).1))=0 := by
    obtain ⟨hl,hs,hk,ht⟩ := e
    let c := rows k.val
    have left : shift u t.val (shift u c.power (v c.left))=shift u (orbit i).2 (v (orbit i).1) := by
      rw [← shift_plus,show c.left=(orbit i).1 from hl,shift_mod u _ _ (hp i),show (t.val+c.power)%per (orbit i).1=(orbit i).2 from hk]
    have right : shift u t.val (v c.right)=shift u (orbit j).2 (v (orbit j).1) := by
      rw [show c.right=(orbit j).1 from hs,shift_mod u _ _ (hp j),ht]
    rw [←left,←right]
    have eq (f g : ZMod n→ℂ) : gram (shift u t.val f) (shift u t.val g)=gram f g :=
      Fintype.sum_equiv (u^t.val).mulLeft _ _ (fun _ => rfl)
    rw [eq]; exact hr k
  obtain ⟨k,t,e|e⟩ := hc i j h
  · exact forward i j k t e
  · have swap (f g : ZMod n→ℂ) : conj (gram f g)=gram g f := by
      simp only [gram,map_sum,map_mul,starRingEnd_self_apply]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [← swap,forward j i k t e,map_zero]

end ChirpedBasisEndpoint
end

/- ChirpedActualSeedBounds -/
section
/- Adapted from the-omega-institute/trureturing at commit 6b3acec2, distributed under Apache-2.0. -/

/-! Signed-floor seed bounds for the two concrete chirped root certificates. -/

open scoped BigOperators

namespace ChirpedActualSeedBounds

open ChirpedFinite
open ChirpedReplay (chirpedSeed_error chirpedSlope_error unchirpedSeed unchirpedSeedExact
  unchirpedSeed_error unchirpedSlope unchirpedSlope_error)
open ChirpedReplay.IntComplex (decode)
open ChirpedAnalyticDrift.ReplayBridge (OrbitTable ValidSeed exactSeed_entry_bounds phaseAt slopeAt)

noncomputable section

private abbrev OrbitIndex (c : Chirp) :=
  Option ((i : Fin c.orbits.length) × Fin (c.orbits.getD i.val []).length)

private def frequency (c : Chirp) : OrbitIndex c → ℕ
  | none => 0
  | some ⟨i, l⟩ => (c.orbits.getD i.val []).getD l.val 0

private def parameter (c : Chirp) : OrbitIndex c → Option ℕ
  | none => none
  | some ⟨i, _⟩ => some (c.first + i.val)

/-- The fixed frequency is represented by `none`. Each other index is an
occurrence in the checked orbit table. -/
private theorem card_orbitIndex {n m : ℕ} {c : Chirp} (hc : OrbitTable n m c) :
    Fintype.card (OrbitIndex c) = n := by
  have hlen :
      ((0, (none : Option (Fin m))) :: (List.range c.orbits.length).flatMap
        (fun i => (c.orbits.getD i []).map (fun l =>
          (l, if h : c.first + i < m then some ⟨c.first + i, h⟩ else none)))).length = n :=
    (List.Perm.length_eq hc).trans ((List.length_map _).trans List.length_range)
  simp only [List.length_cons, List.length_flatMap, List.length_map] at hlen
  have hsum (k : ℕ) :
      ((List.range k).map (fun i => (c.orbits.getD i []).length)).sum =
        sumRange k (fun i => (c.orbits.getD i []).length) := by
    induction k with
    | zero => simp [sumRange]
    | succ k ih =>
      simp only [List.sum_range_succ, sumRange, Finset.sum_range_succ] at ih ⊢
      rw [ih]
  rw [hsum] at hlen
  rw [Fintype.card_option, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [sumRange_fin c.orbits.length (fun i => (c.orbits.getD i []).length)]
  exact hlen

/-- Group each integer or exact product by the Cayley parameter it uses. -/
private theorem orbit_sum {A B : Type*} [AddCommMonoid A] (c : Chirp)
    (r : ℕ → A) (p : Option ℕ → B) (mul : A → B → A)
    (hmul : ∀ (s : Finset ℕ) (f : ℕ → A) (b : B), mul (∑ l ∈ s, f l) b =
      ∑ l ∈ s, mul (f l) b) :
    (∑ t : OrbitIndex c, mul (r (frequency c t)) (p (parameter c t))) =
      mul (r 0) (p none) + sumRange c.orbits.length (fun i =>
        mul (sumRange (c.orbits.getD i []).length (fun l => r ((c.orbits.getD i []).getD l 0)))
          (p (some (c.first + i)))) := by
  rw [Fintype.sum_option, Fintype.sum_sigma]
  change mul (r 0) (p none) + (∑ i : Fin c.orbits.length,
    ∑ l : Fin (c.orbits.getD i.val []).length,
      mul (r ((c.orbits.getD i.val []).getD l.val 0)) (p (some (c.first + i.val)))) = _
  congr 1
  rw [← sumRange_fin c.orbits.length]
  apply Finset.sum_congr rfl
  intro i _
  rw [sumRange_fin (c.orbits.getD i.val []).length
    (fun l => mul (r ((c.orbits.getD i.val []).getD l 0)) (p (some (c.first + i.val))))]
  exact (hmul _ _ _).symm

private theorem sum_active {A : Type*} [AddCommMonoid A] (c : Chirp) (j : ℕ)
    (hj : c.first ≤ j ∧ j < c.first + c.orbits.length) (f : ℕ → A) :
    sumRange c.orbits.length (fun i => if c.first + i = j then f i else 0) = f (j - c.first) := by
  have hi : j - c.first ∈ Finset.range c.orbits.length := Finset.mem_range.mpr (by omega)
  rw [sumRange, Finset.sum_eq_single_of_mem _ hi]
  · simp [show c.first + (j - c.first) = j by omega]
  · intro i hi' hne
    have hlt := Finset.mem_range.mp hi'
    simp [show c.first + i ≠ j by omega]

private theorem slope_orbit_sum {A B : Type*} [AddCommMonoid A] [Zero B]
    (c : Chirp) (j : ℕ) (hj : c.first ≤ j ∧ j < c.first + c.orbits.length)
    (base : A) (coeff : ℕ → A) (b : B) (mul : A → B → A) (hzero : ∀ a, mul a 0 = 0) :
    mul base (if (none : Option ℕ) = some j then b else 0) +
        sumRange c.orbits.length (fun i => mul (coeff i) (if some (c.first + i) = some j then b else 0)) =
      mul (coeff (j - c.first)) b := by
  rw [if_neg (by simp : (none : Option ℕ) ≠ some j), hzero, zero_add]
  calc
    _ = sumRange c.orbits.length (fun i => if c.first + i = j then mul (coeff i) b else 0) := by
      apply sumRange_congr
      intro i _
      by_cases h : c.first + i = j <;> simp [h, hzero]
    _ = _ := sum_active c j hj _

private theorem one_decode : decode scale (scale, 0) = 1 := by
  apply Complex.ext <;> norm_num [decode, scale]

private theorem zero_decode : decode scale (0 : Gaussian) = 0 := by
  apply Complex.ext <;> simp [decode]

private theorem replay_scale : ChirpedReplay.scale = scale := rfl

private theorem replay_floor (z : Gaussian) (d : ℤ) :
    ChirpedReplay.IntComplex.floorPair z d = floorPair z d := rfl

private theorem inverse_smul_eq_div (n : ℕ) (z : ℂ) : (n : ℝ)⁻¹ • z = z / (n : ℂ) := by
  rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, div_eq_inv_mul]

private theorem chirped_errors {n m : ℕ} (hn : 0 < n) (c : Chirp)
    (hc : ValidSeed n m (.chirped c)) (roots phases slopes : ℕ → Gaussian)
    (q q' : ℕ → ℂ)
    (hroot : ∀ r : Fin n, ‖decode scale (roots r.val) - exactRoot n r.val‖ ≤ 45 / (scale : ℝ))
    (hphase : ∀ k < m, ‖decode scale (phases k) - q k‖ ≤ 2 / (scale : ℝ))
    (hslope : ∀ k < m, ‖decode scale (slopes k) - q' k‖ ≤ 2 / (scale : ℝ))
    (hq : ∀ k < m, ‖q k‖ ≤ 1) (hq' : ∀ k < m, ‖q' k‖ ≤ 2)
    (d : Fin n) (j : Fin m) :
    ‖decode scale (seedValue n roots phases d.val (.chirped c)) -
        exactSeedValue n q d.val (.chirped c)‖ ≤ 52 / (scale : ℝ) ∧
    ‖decode scale (seedSlope n roots slopes d.val j.val (.chirped c)) -
        exactSeedSlope n q' d.val j.val (.chirped c)‖ ≤ 97 / (scale : ℝ) := by
  obtain ⟨hsize, htable⟩ := hc
  let e : OrbitIndex c ≃ Fin n := Fintype.equivFinOfCardEq (card_orbitIndex htable)
  let exponent := chirpExponent n c d.val
  let index (l : ℕ) : Fin n := ⟨(exponent + d.val * l) % n, Nat.mod_lt _ hn⟩
  let r (l : ℕ) := roots (index l).val
  let z (l : ℕ) := exactRoot n (index l).val
  let rFin (i : Fin n) := r (frequency c (e.symm i))
  let zFin (i : Fin n) := z (frequency c (e.symm i))
  have hzFin (i : Fin n) : ‖zFin i‖ ≤ 1 := by
    change ‖exactRoot n (index (frequency c (e.symm i))).val‖ ≤ 1
    simp only [exactRoot, ChirpedReplay.unitPhase, Complex.norm_exp_I_mul_ofReal, le_rfl]
  have hrFin (i : Fin n) : ‖decode scale (rFin i) - zFin i‖ ≤ 45 / (scale : ℝ) :=
    hroot (index (frequency c (e.symm i)))
  have int_sum (p : Option ℕ → Gaussian) :
      (∑ i, gmul (rFin i) (p (parameter c (e.symm i)))) =
        gmul (roots (exponent % n)) (p none) + sumRange c.orbits.length (fun i =>
          gmul (coefficient n roots exponent d.val (c.orbits.getD i [])) (p (some (c.first + i)))) := by
    exact (e.symm.sum_comp (fun t => gmul (r (frequency c t)) (p (parameter c t)))).trans
      (orbit_sum c r p gmul ChirpedReplay.IntComplex.mul_sum_left)
  have exact_sum (p : Option ℕ → ℂ) :
      (∑ i, zFin i * p (parameter c (e.symm i))) =
        exactRoot n (exponent % n) * p none + sumRange c.orbits.length (fun i =>
          exactCoefficient n exponent d.val (c.orbits.getD i []) * p (some (c.first + i))) := by
    exact (e.symm.sum_comp (fun t => z (frequency c t) * p (parameter c t))).trans
      (orbit_sum c z p (· * ·) Finset.sum_mul)
  constructor
  · let p : Option ℕ → Gaussian := fun k => k.elim (scale, 0) phases
    let w : Option ℕ → ℂ := fun k => k.elim 1 q
    let u := gscale scale (roots (exponent % n)) + sumRange c.orbits.length (fun i =>
      gmul (coefficient n roots exponent d.val (c.orbits.getD i [])) (phases (c.first + i)))
    have hbase (a : Gaussian) : gmul a (scale, 0) = gscale scale a := by
      apply Prod.ext <;> simp [gmul, gscale, mul_comm]
    have hu : u = ∑ i, ChirpedReplay.IntComplex.mul (rFin i) (p (parameter c (e.symm i))) := by
      change u = ∑ i, gmul (rFin i) (p (parameter c (e.symm i)))
      symm
      simpa only [p, Option.elim_none, Option.elim_some, hbase, u] using int_sum p
    have hp (t : OrbitIndex c) :
        ‖decode scale (p (parameter c t)) - w (parameter c t)‖ ≤ 2 / (scale : ℝ) := by
      cases t with
      | none =>
        change ‖decode scale (scale, 0) - 1‖ ≤ 2 / (scale : ℝ)
        rw [one_decode, sub_self, norm_zero]
        norm_num [scale]
      | some t =>
        have ht := t.1.isLt
        exact hphase (c.first + t.1.val) (by omega)
    have hw (t : OrbitIndex c) : ‖w (parameter c t)‖ ≤ 1 := by
      cases t with
      | none => simp [parameter, w]
      | some t =>
        have ht := t.1.isLt
        exact hq (c.first + t.1.val) (by omega)
    have hb := chirpedSeed_error hn u rFin (fun i => p (parameter c (e.symm i))) zFin
      (fun i => w (parameter c (e.symm i))) hzFin hrFin (fun i => hp (e.symm i)) hu
      (fun i => hw (e.symm i))
    rw [exact_sum w, inverse_smul_eq_div n] at hb
    simpa only [w, Option.elim_none, Option.elim_some, mul_one, seedValue, exactSeedValue,
      u, exponent, replay_scale, replay_floor] using hb
  · by_cases hj : c.first ≤ j.val ∧ j.val < c.first + c.orbits.length
    · let p : Option ℕ → Gaussian := fun k => if k = some j.val then slopes j.val else 0
      let w : Option ℕ → ℂ := fun k => if k = some j.val then q' j.val else 0
      let a (i : ℕ) := coefficient n roots exponent d.val (c.orbits.getD i [])
      let z' (i : ℕ) := exactCoefficient n exponent d.val (c.orbits.getD i [])
      let u := gmul (a (j.val - c.first)) (slopes j.val)
      have hmul (b : Gaussian) : gmul b 0 = 0 := by
        apply Prod.ext <;> simp [gmul]
      have hu : u = ∑ i, ChirpedReplay.IntComplex.mul (rFin i) (p (parameter c (e.symm i))) := by
        exact ((int_sum p).trans
          (slope_orbit_sum c j.val hj (roots (exponent % n)) a (slopes j.val) gmul hmul)).symm
      have he : (∑ i, zFin i * w (parameter c (e.symm i))) = z' (j.val - c.first) * q' j.val :=
        (exact_sum w).trans
          (slope_orbit_sum c j.val hj (exactRoot n (exponent % n)) z' (q' j.val) (· * ·) mul_zero)
      have hp (t : OrbitIndex c) :
          ‖decode scale (p (parameter c t)) - w (parameter c t)‖ ≤ 2 / (scale : ℝ) := by
        by_cases ht : parameter c t = some j.val
        · simpa only [p, w, if_pos ht] using hslope j.val j.isLt
        · simp only [p, w, if_neg ht, zero_decode, sub_zero, norm_zero]
          norm_num [scale]
      have hw (t : OrbitIndex c) : ‖w (parameter c t)‖ ≤ 2 := by
        by_cases ht : parameter c t = some j.val
        · simpa only [w, if_pos ht] using hq' j.val j.isLt
        · simp [w, ht]
      have hb := chirpedSlope_error hn u rFin (fun i => p (parameter c (e.symm i))) zFin
        (fun i => w (parameter c (e.symm i))) hzFin (fun i => hw (e.symm i)) hrFin
        (fun i => hp (e.symm i)) hu
      rw [he, inverse_smul_eq_div n] at hb
      simpa only [seedSlope, exactSeedSlope, if_pos hj, u, a, z', exponent,
        replay_scale, replay_floor] using hb
    · simp only [seedSlope, exactSeedSlope, if_neg hj, zero_decode, sub_zero, norm_zero]
      norm_num [scale]

private theorem constant_errors {m : ℕ} (k : Fin m) (phases slopes : ℕ → Gaussian)
    (q q' : ℕ → ℂ)
    (hphase : ‖decode scale (phases k.val) - q k.val‖ ≤ 2 / (scale : ℝ))
    (hslope : ‖decode scale (slopes k.val) - q' k.val‖ ≤ 2 / (scale : ℝ))
    (roots : ℕ → Gaussian) (d : Fin 73) (j : Fin m) :
    ‖decode scale (seedValue 73 roots phases d.val (.constantSpectrum k.val)) -
        exactSeedValue 73 q d.val (.constantSpectrum k.val)‖ ≤ 52 / (scale : ℝ) ∧
    ‖decode scale (seedSlope 73 roots slopes d.val j.val (.constantSpectrum k.val)) -
        exactSeedSlope 73 q' d.val j.val (.constantSpectrum k.val)‖ ≤ 97 / (scale : ℝ) := by
  have hd : d = 0 ↔ d.val = 0 := Fin.ext_iff
  constructor
  · have hb := unchirpedSeed_error d (phases k.val) (q k.val) hphase
    have hbase : ((if d = 0 then scale else 0), (0 : ℤ)) =
        (if d.val = 0 then ((scale, 0) : Gaussian) else 0) := by
      by_cases h : d.val = 0 <;> simp [hd, h]
    rw [unchirpedSeed, unchirpedSeedExact, replay_scale, replay_floor, hbase] at hb
    simpa only [hd, seedValue, exactSeedValue, Nat.cast_ofNat,
      show (73 : ℝ)⁻¹ • (q k.val - 1) = (q k.val - 1) / (73 : ℂ) from
        inverse_smul_eq_div 73 (q k.val - 1)] using hb
  · by_cases h : j.val = k.val
    · have hb := unchirpedSlope_error (slopes k.val) (q' k.val) hslope
      rw [unchirpedSlope, replay_scale, replay_floor] at hb
      simpa only [seedSlope, exactSeedSlope, if_pos h, h, ite_true, Nat.cast_ofNat,
        show (73 : ℝ)⁻¹ • q' k.val = q' k.val / (73 : ℂ) from
          inverse_smul_eq_div 73 (q' k.val)] using hb
    · simp only [seedSlope, exactSeedSlope, if_neg h, zero_decode, sub_zero, norm_zero]
      norm_num [scale]

private theorem seed_errors {n m : ℕ} (hn : 0 < n) (s : ChirpedFinite.Seed)
    (hs : ValidSeed n m s) (hconstant : n = 73 ∨ ∃ c, s = .chirped c)
    (roots phases slopes : ℕ → Gaussian) (sign : Fin m → ℤ) (center : Fin m → ℝ)
    (hroot : ∀ r : Fin n, ‖decode scale (roots r.val) - exactRoot n r.val‖ ≤ 45 / (scale : ℝ))
    (hphase : ∀ k : Fin m,
      ‖decode scale (phases k.val) - phaseAt sign center k.val‖ ≤ 2 / (scale : ℝ) ∧
      ‖decode scale (slopes k.val) - slopeAt sign center k.val‖ ≤ 2 / (scale : ℝ))
    (hSign : ∀ k, sign k = 1 ∨ sign k = -1)
    (d : Fin n) (j : Fin m) :
    ‖decode scale (seedValue n roots phases d.val s) -
        exactSeedValue n (phaseAt sign center) d.val s‖ ≤ 52 / (scale : ℝ) ∧
    ‖decode scale (seedSlope n roots slopes d.val j.val s) -
        exactSeedSlope n (slopeAt sign center) d.val j.val s‖ ≤ 97 / (scale : ℝ) := by
  cases s with
  | chirped c =>
    have hnrm (k : Fin m) :
        ‖phaseAt sign center k.val‖ ≤ 1 ∧ ‖slopeAt sign center k.val‖ ≤ 2 := by
      have h := ChirpedReplay.cayley_norm_bounds (center k) (sign k) (hSign k)
      simpa only [phaseAt, slopeAt, dif_pos k.isLt] using And.intro h.1.le h.2
    exact chirped_errors hn c hs roots phases slopes _ _ hroot
      (fun k hk => (hphase ⟨k, hk⟩).1) (fun k hk => (hphase ⟨k, hk⟩).2)
      (fun k hk => (hnrm ⟨k, hk⟩).1) (fun k hk => (hnrm ⟨k, hk⟩).2) d j
  | constantSpectrum k =>
    rcases hconstant with rfl | ⟨c, h⟩
    · let a : Fin m := ⟨k, hs⟩
      exact constant_errors a phases slopes _ _ (hphase a).1 (hphase a).2 roots d j
    · cases h

/-- Turn checked seed values and slopes into row error and norm bounds. -/
theorem rows_of_seed_specs {n m count : ℕ} [NeZero n] (hn : 0 < n)
    (inverse : ℕ) (pick : Fin m → Constraint) (s : ℕ → ChirpedFinite.Seed)
    (v : ℕ → ℕ → Gaussian) (dv : ℕ → ℕ → ℕ → Gaussian)
    (roots phases slopes : ℕ → Gaussian) (sign : Fin m → ℤ) (center : Fin m → ℝ)
    (hvalid : ∀ k : Fin count, ValidSeed n m (s k.val))
    (hconstant : ∀ k : Fin count, n = 73 ∨ ∃ c, s k.val = .chirped c)
    (hselect : ∀ i, (pick i).left < count ∧ (pick i).right < count)
    (hseed : ∀ k : Fin count, ∀ d : Fin n,
      v k.val d.val = seedValue n roots phases d.val (s k.val) ∧
        ∀ j : Fin m, dv k.val d.val j.val = seedSlope n roots slopes d.val j.val (s k.val))
    (hroot : ∀ r : Fin n, ‖decode scale (roots r.val) - exactRoot n r.val‖ ≤ 45 / (scale : ℝ))
    (hphase : ∀ k : Fin m,
      ‖decode scale (phases k.val) - phaseAt sign center k.val‖ ≤ 2 / (scale : ℝ) ∧
      ‖decode scale (slopes k.val) - slopeAt sign center k.val‖ ≤ 2 / (scale : ℝ))
    (hSign : ∀ k, sign k = 1 ∨ sign k = -1) :
    ChirpedReplay.CorrelationRows.SeedBounds (selectRows (n := n) inverse pick v dv)
      (selectRows (n := n) inverse pick
        (fun k d => exactSeedValue n (phaseAt sign center) d (s k))
        (fun k d j => exactSeedSlope n (slopeAt sign center) d j (s k))) := by
  have errors (k : Fin count) (d : Fin n) (j : Fin m) :
      ‖decode scale (v k.val d.val) - exactSeedValue n (phaseAt sign center) d.val (s k.val)‖ ≤
        52 / (scale : ℝ) ∧
      ‖decode scale (dv k.val d.val j.val) -
          exactSeedSlope n (slopeAt sign center) d.val j.val (s k.val)‖ ≤ 97 / (scale : ℝ) := by
    rw [(hseed k d).1, (hseed k d).2 j]
    exact seed_errors hn (s k.val) (hvalid k) (hconstant k) roots phases slopes sign center
      hroot hphase hSign d j
  have norms (k : Fin count) (d : Fin n) (j : Fin m) :=
    exactSeed_entry_bounds sign hSign (s k.val) (hvalid k) center d j
  let leftSeed (i : Fin m) : Fin count := ⟨(pick i).left, (hselect i).1⟩
  let rightSeed (i : Fin m) : Fin count := ⟨(pick i).right, (hselect i).2⟩
  let leftCol (i : Fin m) (d : Fin n) : Fin n :=
    ⟨leftColumn n inverse (pick i) d.val, Nat.mod_lt _ hn⟩
  exact
    { leftError := fun i d => (errors (leftSeed i) (leftCol i d) i).1
      rightError := fun i d => (errors (rightSeed i) d i).1
      leftSlopeError := fun i j d => (errors (leftSeed i) (leftCol i d) j).2
      rightSlopeError := fun i j d => (errors (rightSeed i) d j).2
      leftNorm := fun i d => (norms (leftSeed i) (leftCol i d) i).1
      rightNorm := fun i d => (norms (rightSeed i) d i).1
      leftSlopeNorm := fun i j d => (norms (leftSeed i) (leftCol i d) j).2
      rightSlopeNorm := fun i j d => (norms (rightSeed i) d j).2 }

end

end ChirpedActualSeedBounds
end

/- ReplayRoot -/
section
namespace MO316985.Replay
open ChirpedFinite ChirpedAnalyticDrift ChirpedAnalyticDrift.ReplayBridge
noncomputable section

theorem hasZero {n m count : ℕ} [NeZero n] (hn : 0 < n)
    (u : (ZMod n)ˣ) (inverse : ℕ) (hu : (u:ZMod n) = inverse)
    (pick : Fin m → Constraint) (imag : Fin m → Bool) (s : ℕ → ChirpedFinite.Seed)
    (signs : ℕ → ℤ) (cent : ℕ → ChirpedFinite.Dyadic)
    (roots ph sl : ℕ → Gaussian) (v : ℕ → ℕ → Gaussian) (dv : ℕ → ℕ → ℕ → Gaussian)
    (f : ℕ → ℤ) (jmat amat : ℕ → ℕ → ℤ) (D E Δ M : ℤ)
    (hvalid : ∀ a : Fin count, ValidSeed n m (s a.val))
    (hspec : ∀ a : Fin count, n=73 ∨ ∃ c, s a.val=.chirped c)
    (hsel : ∀ i, (pick i).left<count ∧ (pick i).right<count)
    (hsign : ∀ i : Fin m, signs i.val=1 ∨ signs i.val= -1)
    (hr : ∀ d : Fin n, roots d.val = root n d.val)
    (hp : ∀ i : Fin m, ph i.val=(cayley (cent i.val) (signs i.val)).1 ∧
      sl i.val=(cayley (cent i.val) (signs i.val)).2)
    (hs : ∀ a : Fin count, ∀ d : Fin n, v a.val d.val=ChirpedFinite.seedValue n roots ph d.val (s a.val) ∧
      ∀ i : Fin m, dv a.val d.val i.val=seedSlope n roots sl d.val i.val (s a.val))
    (hf : ∀ i, component (imag i) (sumRange n (corrTerm n inverse (pick i) v))=f i.val)
    (hj : ∀ i j : Fin m, component (imag i) (sumRange n (jacTerm n inverse (pick i) v dv j.val))=jmat i.val j.val)
    (hD : 0<D) (hE : 0≤E) (hΔ : 0≤Δ) (hM : 0≤M)
    (hbound : ∀ i : Fin m, stepRow n m amat f i.val ≤ E ∧
      defectRow (D*scale^2) n m amat jmat i.val ≤ Δ ∧ rowWeight m amat i.val ≤ M)
    (hinclude : contraction Δ M<D*scale^2 ∧ E*radiusDen+contraction Δ M < D*scale^2) :
    ∃ x, residual (fun i : Fin m => signs i.val) (replayRows u pick imag s) x=0 := by
  let sign (i : Fin m) := signs i.val
  let cen (i : Fin m) := decodeDyadic (cent i.val)
  let rows := replayRows u pick imag s
  have left (i : Fin m) := hvalid ⟨_, (hsel i).1⟩
  have right (i : Fin m) := hvalid ⟨_, (hsel i).2⟩
  have hr' (d : Fin n) : ‖ChirpedReplay.IntComplex.decode scale (roots d.val) - exactRoot n d.val‖ ≤ 45 / (scale:ℝ) := by
    rw [hr]; exact root_error d
  have hp' (i : Fin m) :
      ‖ChirpedReplay.IntComplex.decode scale (ph i.val) - phaseAt sign cen i.val‖ ≤ 2 / (scale:ℝ) ∧
      ‖ChirpedReplay.IntComplex.decode scale (sl i.val) - slopeAt sign cen i.val‖ ≤ 2 / (scale:ℝ) := by
    simpa only [(hp i).1,(hp i).2,phaseAt,slopeAt,dif_pos i.isLt,sign,cen] using
      cayley_error (cent i.val) (signs i.val)
  have bounds := ChirpedActualSeedBounds.rows_of_seed_specs hn inverse pick s v dv roots ph sl
    sign cen hvalid hspec hsel hs hr' hp' hsign
  obtain ⟨x,hx,_⟩ := ChirpedReplay.existsUnique_zero_of_replay n
    (fun (i j : Fin m) => amat i.val j.val) (fun (i j : Fin m) => jmat i.val j.val)
    (fun (i : Fin m) => f i.val) D E Δ M hD hE hΔ hM (residual sign rows)
    (derivative sign rows) cen (fun i => by
      rw [residual_eq sign u inverse hu pick imag s left right cen,← hf,← selectRows_residual inverse pick v dv]
      exact ChirpedReplay.CorrelationRows.residual_error bounds imag i) (fun i j => by
      rw [jacobian_eq sign u inverse hu pick imag s left right cen,← hj,← selectRows_jacobian inverse pick v dv]
      exact ChirpedReplay.CorrelationRows.jacobian_error bounds imag i j)
    (fun i => (stepRow_fin n m amat f i).trans_le (hbound i).1)
    (fun i => (defectRow_fin D n m amat jmat i).trans_le (hbound i).2.1)
    (fun i => (rowWeight_fin m amat i).trans_le (hbound i).2.2)
    hinclude.1 hinclude.2 (fun y _ => hasFDerivAt_residual sign rows y)
    (fun y _ => derivative_drift sign hsign rows y cen)
  exact ⟨x,hx.2⟩

end
end MO316985.Replay
end

/- MatrixCache -/
section
namespace MO316985.Replay

private abbrev Rows := Array (Array ℚ)
private def entry (a : Rows) (i j : ℕ) : ℚ := (a.getD i #[]).getD j 0

/-- A candidate inverse is computed once at elaboration. The integer defect proof below
    checks the resulting coefficients independently. -/
def precondition (m : ℕ) (scale : ℤ) (jac : List (List ℤ)) : List (List ℤ) := Id.run do
  let mut a : Rows := Array.ofFn fun i : Fin m => Array.ofFn fun j : Fin (m+m) =>
    if j.val < m then ((jac.getD i.val []).getD j.val 0 : ℤ)
    else if j.val = m+i.val then (1:ℚ) else 0
  for k in List.range m do
    let p := ((List.range m).find? fun i => k ≤ i ∧ entry a i k ≠ 0).getD k
    let row := a.getD p #[]
    a := a.setIfInBounds p (a.getD k #[])
    let pivot := row.map fun x => x/(row.getD k 0)
    a := a.setIfInBounds k pivot
    for i in List.range m do
      if i ≠ k then
        let x := entry a i k
        a := a.setIfInBounds i ((a.getD i #[]).zipWith (fun y z => y-x*z) pivot)
  return List.ofFn fun i : Fin m => List.ofFn fun j : Fin m =>
    ⌊(8*(scale:ℚ)^2)*(entry a i.val (m+j.val))+1/2⌋

end MO316985.Replay
end

/- Data9 -/
section
namespace MO316985.Finite9
open ChirpedFinite
abbrev n : Nat := 9
abbrev m : Nat := 20
def generator : (ZMod n)ˣ := ⟨1, 1, by decide, by decide⟩
def layouts : List ChirpedFinite.Chirp := [
  ⟨0,[],0,[[1, 8], [2, 7], [3, 6], [4, 5]]⟩,
  ⟨1,[],4,[[1, 8], [2, 7], [3, 6], [4, 5]]⟩,
  ⟨2,[],8,[[1, 8], [2, 7], [3, 6], [4, 5]]⟩,
  ⟨3,[],12,[[1, 8], [2, 7], [3, 6], [4, 5]]⟩,
  ⟨4,[],16,[[1, 8], [2, 7], [3, 6], [4, 5]]⟩]
def seed (k : ℕ) : ChirpedFinite.Seed := .chirped (layouts.getD k default)
def constraints : List Constraint := [⟨0,0,1,true⟩, ⟨0,0,2,true⟩, ⟨0,0,3,true⟩, ⟨0,0,4,true⟩, ⟨1,0,2,true⟩, ⟨1,0,3,true⟩, ⟨1,0,4,true⟩, ⟨2,0,3,true⟩, ⟨2,0,4,true⟩, ⟨3,0,4,true⟩]
def cons (k : ℕ) := constraints.getD k default
def rowMap : List (ℕ × Bool) := [(0,false), (0,true), (1,false), (1,true), (2,false), (2,true), (3,false), (3,true), (4,false), (4,true), (5,false), (5,true), (6,false), (6,true), (7,false), (7,true), (8,false), (8,true), (9,false), (9,true)]
def pick (i : Fin m) := cons (rowMap.getD i.val default).1
def imag (i : Fin m) := (rowMap.getD i.val default).2
def signs (j : Nat) : ℤ := ([1, -1, 1, -1, -1, -1, -1, -1, -1, 1, 1, 1, -1, -1, -1, -1, -1, -1, -1, 1] : List ℤ).getD j 1
def centerRaw : List ChirpedFinite.Dyadic := [(275644760081839,-49), (-188723718766931,-50), (-536349587206063,-50), (344772232995447,-50), (141105371222133,-48), (-323385621517211,-50), (924214453348693,-50), (104368051388623,-49), (283952693468801,-49), (51243090926747,-49), (157686196928061,-50), (266221263597905,-48), (-29542685200719,-46), (-337532116618451,-49), (-349731215841195,-49), (180172255203845,-49), (-93828322858691,-47), (-24308126214783,-50), (-690220480013043,-50), (-186444202775315,-49)]
def centerD (j : Nat) := centerRaw.getD j (0,0)
def rootRaw : List Gaussian := eval% ((List.range n).map (root n))
def rx (j : Nat) := rootRaw.getD j (0,0)
def values (j : Nat) := (cayley (centerD j) (signs j)).1
def slopes (j : Nat) := (cayley (centerD j) (signs j)).2
def phaseRaw : List Gaussian := eval% ((List.range m).map values)
def slopeRaw : List Gaussian := eval% ((List.range m).map slopes)
def ph (j : Nat) := phaseRaw.getD j (0,0)
def sl (j : Nat) := slopeRaw.getD j (0,0)
def vv (k d : Nat) := seedValue n rx ph d (seed k)
def dv (k d j : Nat) := seedSlope n rx sl d j (seed k)
def valueTab : List (List Gaussian) := eval% ((List.range 5).map fun k => (List.range n).map (vv k))
def v (k d : Nat) := ((valueTab.getD k []).getD d (0,0))
def f0 : List ℤ := eval% (List.ofFn fun i : Fin m => component (imag i) (sumRange n (corrTerm n 1 (pick i) v)))
def jac : List (List ℤ) := eval% (List.ofFn fun i : Fin m => List.ofFn fun j : Fin m =>
  component (imag i) (sumRange n (jacTerm n 1 (pick i) v dv j.val)))
def atf (i : Nat) := f0.getD i 0
def atJ (i j : Nat) := (jac.getD i []).getD j 0
def mat : List (List ℤ) := eval% (MO316985.Replay.precondition m scale jac)
def atA (i j : Nat) := (mat.getD i []).getD j 0
def D : ℤ := 8
def E : ℤ := eval% (((List.range m).map (stepRow n m atA atf)).foldl max 0)
def delta : ℤ := eval% (((List.range m).map (defectRow (D*scale^2) n m atA atJ)).foldl max 0)
def M : ℤ := eval% (((List.range m).map (rowWeight m atA)).foldl max 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem root_ok : ∀ d : Fin n, rx d.val = root n d.val := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem phases_ok : ∀ j : Fin m, ph j.val=values j.val ∧ sl j.val=slopes j.val := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem values_ok : ∀ k : Fin 5, ∀ d : Fin n, v k.val d.val=vv k.val d.val := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem signs_ok : ∀ j : Fin m, signs j.val=1 ∨ signs j.val= -1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem pick_ok : ∀ i : Fin m, (pick i).left < 5 ∧ (pick i).right < 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem f_ok : ∀ i : Fin m, component (imag i) (sumRange n (corrTerm n 1 (pick i) v))=atf i.val := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem row_ok : ∀ i : Fin m, stepRow n m atA atf i.val ≤ E ∧
    defectRow (D * scale^2) n m atA atJ i.val ≤ delta ∧ rowWeight m atA i.val ≤ M := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem include_ok : contraction delta M < D*scale^2 ∧ E*radiusDen+contraction delta M<D*scale^2 := by decide +kernel
private abbrev jacRow (i : Fin m) := ∀ j : Fin m,
  component (imag i) (sumRange n (jacTerm n 1 (pick i) v dv j.val))=atJ i.val j.val
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem jac_ok (i : Fin m) : jacRow i := by
  fin_cases i <;> (as_aux_lemma => decide +kernel)
end MO316985.Finite9
end

/- Exact9 -/
section
namespace MO316985.Finite9
open ChirpedAnalyticDrift ChirpedAnalyticDrift.ReplayBridge ChirpedBasisEndpoint
private abbrev sign (i : Fin m) := signs i.val
private def per (a : ℕ) := ([1, 1, 1, 1, 1] : List ℕ).getD a 1
private def orb (i : Fin 5) := ([(0, 0), (1, 0), (2, 0), (3, 0), (4, 0)] : List (ℕ × ℕ)).getD i.val (0,0)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem valid : ∀ k : Fin 5, ValidSeed n m (seed k.val) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem exactZero : ∃ x, residual sign (replayRows generator pick imag seed) x=0 :=
  MO316985.Replay.hasZero (count:=5) (by decide) generator 1 rfl pick imag seed
    signs centerD rx ph sl v dv atf atJ atA D E delta M valid (fun _ => Or.inr ⟨_,rfl⟩) pick_ok signs_ok
    root_ok phases_ok (fun a d => ⟨values_ok a d,fun _ => rfl⟩) f_ok jac_ok
    (by decide) (by decide) (by decide) (by decide) row_ok include_ok

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem domain : ∀ i : Fin 5, (orb i).1 < 5 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem seedDomain : ∀ i : Fin 10, (cons i.val).left < 5 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem evenCoord : ∀ a : Fin 5, ∀ l : ZMod n,
    (pullback (m:=m) (seed a.val)).coord (-l) = (pullback (m:=m) (seed a.val)).coord l := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem stab : ∀ a : Fin 5,
    shiftedChirp generator (per a.val) (seed a.val)=(chirp (seed a.val):ZMod n) ∧
    ∀ l : ZMod n, (pullback (m:=m) (seed a.val)).coord ((generator^per a.val).mulLeft l) =
      (pullback (m:=m) (seed a.val)).coord l := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem projections : ∀ k : Fin 10, let c:=cons k.val
    HasRow pick imag c false ∧ (HasRow pick imag c true ∨
      c.left=c.right ∧ (c.power+c.power)%per c.left=0) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem coverage : ∀ i j : Fin 5, i≠j →
    shiftCoverage 10 1 per cons (orb i) (orb j) := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem order9 : MO316985.Basis.ExistsAt 9 := by
  obtain ⟨x,hx⟩ := exactZero
  refine assemble_at generator sign seed orb x (by decide) signs_ok
    (fun i => evenCoord ⟨_,domain i⟩) ?_ (by rw [Fintype.card_prod,Fintype.card_fin,ZMod.card]; decide)
  have periodic (i : Fin 5) :=
    seed_period generator (per i.val) sign (seed i.val) x (stab i).1 (stab i).2
  have recorded (k : Fin 10) : recordedGram generator (fun a => baseSeed sign (seed a) x) (cons k.val)=0 := by
    obtain ⟨hr,hi⟩ := projections k
    apply recorded_gram_zero generator sign seed pick imag x (cons k.val) hx hr
    rcases hi with hi | ⟨he,hp⟩
    · exact Or.inl hi
    · refine Or.inr ⟨he,?_⟩
      rw [shift_mod generator _ _ (periodic ⟨_,seedDomain k⟩),hp,shift_zero]
  exact fun _ _ h => orthCovered generator per _ orb cons 10 1
    (fun i => periodic ⟨_,domain i⟩) recorded coverage h

end MO316985.Finite9
end

/- OneOrders -/
section
namespace SymmetricUnitaryDesign
open SymmetricUnitarySquares SymmetricUnitarySquares.FiniteBases SymmetricUnitaryGoal

def groupFiberEquiv {G : Type*} (size : G → ℕ) (i : G) :
    Fin (size i) ≃ Fiber (fun x : Points size => x.1) i where
  toFun x := ⟨⟨i,x⟩,rfl⟩
  invFun := fun ⟨⟨j,x⟩,h⟩ => h ▸ x
  left_inv := by intro x; rfl
  right_inv := by rintro ⟨⟨j,x⟩,rfl⟩; rfl

theorem groupOneJoin {G : Type*} [Fintype G] [DecidableEq G] (size : G → ℕ)
    (frame : Nonempty (GroupFrame size)) (core : ∀ i, Nonempty (OneCore (Fin (size i)))) :
    At (2*(∑ i, size i)+1) := by
  have h := oneJoin frame.some fun i => (core i).some.map (groupFiberEquiv size i)
  simpa [Points,Fintype.card_sigma] using h

theorem smallOne (g : ℕ) (h : g=0 ∨ g=8 ∨ g=12 ∨ g=20) : Nonempty (OneCore (Fin g)) := by
  rcases h with rfl|rfl|rfl|rfl
  · exact ⟨emptyCore⟩
  · exact oneCoreOfData data17 checked17
  · exact oneCoreOfData data25 checked25
  · exact oneCoreOfData data41 checked41

theorem oddSquareOrders (m e : ℕ) (he : e≤8*m) (allowed : 2*e=0 ∨ 2*e=8 ∨ 2*e=12 ∨ 2*e=20) :
    At (2*(8*(2*m+1)+2*e)+1) := by
  let size := mixedSize (RingOdd m) 8 (2*e)
  have F : Nonempty (GroupFrame size) := oddGroupFrame m 4 e he
  have C (i : Option (RingOdd m)) : Nonempty (OneCore (Fin (size i))) := by
    cases i with
    | none => exact smallOne _ allowed
    | some i => exact smallOne _ (Or.inr (Or.inl rfl))
  have total : (∑ i, size i)=8*(2*m+1)+2*e := by
    simp [size,Fintype.sum_option,mixedSize,ZMod.card,RingOdd]
    omega
  simpa [total] using groupOneJoin size F C

theorem order89 : At 89 := by
  let size := SmallFrames.size 4 8 12
  have F : Nonempty (GroupFrame size) := SmallFrames.frame4_8_12
  have C (i : Fin 5) : Nonempty (OneCore (Fin (size i))) := by
    apply smallOne
    dsimp [size,SmallFrames.size]
    split_ifs <;> omega
  have total : (∑ i, size i) = 44 := by decide +kernel
  simpa [total] using groupOneJoin size F C

theorem orderOne : At 1 := by
  let support (_ : Unit) (_ _ : Fin 1) := True
  exact basisOfSimple 1 (by decide) (Fintype.card_fin 1) (R:=Unit) (by decide)
    support (fun _ => simpleLoops fun _ => True.intro) (by rintro ⟨⟩ ⟨⟩ ne; exact (ne rfl).elim)

theorem allOne (n : ℕ) (hn : n%8=1) : At n := by
  have residues : n%32=1 ∨ n%32=9 ∨ n%32=17 ∨ n%32=25 := by omega
  rcases residues with h|h|h|h
  · by_cases small : n<65
    · have cases : n=1 ∨ n=33 := by omega
      rcases cases with rfl|rfl
      · exact orderOne
      · exact basis33
    · let m := (n-33)/32
      convert oddSquareOrders m 4 (by dsimp [m]; omega) (by decide) using 1 <;> dsimp [m] <;> omega
  · by_cases small : n<73
    · have cases : n=9 ∨ n=41 := by omega
      rcases cases with rfl|rfl
      · exact MO316985.Finite9.order9
      · exact basis41
    · let m := (n-41)/32
      convert oddSquareOrders m 6 (by dsimp [m]; omega) (by decide) using 1 <;> dsimp [m] <;> omega
  · let m := (n-17)/32
    convert oddSquareOrders m 0 (by omega) (by decide) using 1 <;> dsimp [m] <;> omega
  · by_cases small : n<121
    · have cases : n=25 ∨ n=57 ∨ n=89 := by omega
      rcases cases with rfl|rfl|rfl
      · exact basis25
      · exact basis57
      · exact order89
    · let m := (n-57)/32
      convert oddSquareOrders m 10 (by dsimp [m]; omega) (by decide) using 1 <;> dsimp [m] <;> omega

end SymmetricUnitaryDesign
end

/- GroupThree -/
section
namespace SymmetricUnitaryPairs
open SymmetricUnitaryDesign

abbrev Have (g q k : ℕ) := Nonempty (ThreeCore (Fin g) q k)

theorem lowerHave {g q k a b} (C : Have g q k) (hq : a≤q) (hk : b≤k) : Have g a b :=
  ⟨C.some.lower hq hk⟩

theorem emptyThree : Have 0 0 0 := by
  refine ⟨⟨fun _ _ => none,fun _ _ => rfl,fun v => v.elim0,gridsZero splitEmpty⟩⟩

def pullFrame {V W G H : Type} [Fintype V] [Fintype W] [DecidableEq G] [DecidableEq H]
    {gg : V → G} {hh : W → H} (e : V ≃ W) (same : ∀ x y, hh (e x)=hh (e y) ↔ gg x=gg y)
    (F : Frame hh) : Frame gg where
  entry c x y := F.entry (e c) (e x) (e y)
  symm c x y := F.symm _ _ _
  row c x := by simp only [e.sum_comp (fun y => F.entry (e c) (e x) y),F.row,same]
  pair x y := by simp only [e.sum_comp (fun c => F.entry c (e x) (e y)),F.pair,same]

def microIndex {G : Type} (size : G → ℕ) : Points size × Bool ≃ Points (fun i => 2*size i) where
  toFun z := ⟨z.1.1,finProdFinEquiv (finTwoEquiv.symm z.2,z.1.2)⟩
  invFun z := (⟨z.1,(finProdFinEquiv.symm z.2).2⟩,finTwoEquiv (finProdFinEquiv.symm z.2).1)
  left_inv := by rintro ⟨⟨i,j⟩,b⟩; simp
  right_inv := by
    rintro ⟨i,j⟩
    simp only [Equiv.symm_apply_apply]
    exact congrArg (fun z => (⟨i,z⟩ : Points (fun a => 2*size a))) (finProdFinEquiv.apply_symm_apply j)

variable {G : Type} [Fintype G] [DecidableEq G] (sz cap : G → ℕ)

theorem outsideCard (c : Points sz) : Fintype.card (Outside (fun z : Points sz => z.1) c) =
    (∑ i,sz i)-sz c.1 := by
  let p (x : Points sz) := c.1=x.1
  let e : Fiber (fun x : Points sz => x.1) c.1 ≃ {x // p x} :=
    Equiv.subtypeEquivRight fun _ => eq_comm
  have card := Fintype.card_congr ((groupFiberEquiv sz c.1).trans e)
  have b := Fintype.card_subtype_compl p
  change Fintype.card {x // ¬p x} = _
  simpa [Points,Fintype.card_sigma,←card] using b

theorem fourGroups (F : Nonempty (GroupFrame sz)) (C : ∀ i, Have (sz i) 0 (cap i))
    (large : ∀ i, 4+sz i ≤ ∑ j,sz j) : Have (∑ i,sz i) 2 (∑ i,cap i) := by
  classical
  let P := fourJoin F.some (fun i => (C i).some.map (groupFiberEquiv sz i)) (fun c => by
    rw [outsideCard]; have h := large c.1; omega)
  exact ⟨P.map (Fintype.equivFinOfCardEq (by simp [Points,Fintype.card_sigma]))⟩

theorem twoGroups {q} (F : Nonempty (GroupFrame (fun i => 2*sz i)))
    (C : ∀ i, Have (sz i) q (cap i)) : Have (∑ i,sz i) q (∑ i,cap i) := by
  classical
  let F' : Frame (microGroup (fun x : Points sz => x.1)) :=
    pullFrame (microIndex sz) (fun _ _ => Iff.rfl) F.some
  let P := twoJoin F' (fun i => (C i).some.map (groupFiberEquiv sz i))
  exact ⟨P.map (Fintype.equivFinOfCardEq (by simp [Points,Fintype.card_sigma]))⟩

theorem sumMixed (m g h) : (∑ i, mixedSize (RingOdd m) g h i)= (2*m+1)*g+h := by
  simp [mixedSize,Fintype.sum_option,RingOdd,ZMod.card,Nat.add_comm]

theorem fourMixed (m g e a b : ℕ) (C : Have (2*g) 0 a) (D : Have (2*e) 0 b)
    (he : e≤(2*g)*m) (hr : 4+2*g≤(2*m+1)*(2*g)+2*e) (hh : 4+2*e≤(2*m+1)*(2*g)+2*e) :
    Have ((2*m+1)*(2*g)+2*e) 2 ((2*m+1)*a+b) := by
  let sz := mixedSize (RingOdd m) (2*g) (2*e)
  let cap := mixedSize (RingOdd m) a b
  have bases (i) : Have (sz i) 0 (cap i) := by cases i <;> first | exact D | exact C
  have bound (i) : 4+sz i≤∑ j,sz j := by
    rw [show (∑ j,sz j)=_ from sumMixed m (2*g) (2*e)]
    cases i <;> first | exact hh | exact hr
  simpa only [sz,cap,sumMixed] using fourGroups sz cap (oddGroupFrame m g e he) bases bound

theorem twoMixed (m g h q a b : ℕ) (C : Have g q a) (D : Have h q b) (he : h≤2*g*m) :
    Have ((2*m+1)*g+h) q ((2*m+1)*a+b) := by
  let sz := mixedSize (RingOdd m) g h
  let cap := mixedSize (RingOdd m) a b
  have eq : (fun i => 2*sz i)=mixedSize (RingOdd m) (2*g) (2*h) := by funext i; cases i <;> rfl
  have F : Nonempty (GroupFrame (fun i => 2*sz i)) := eq ▸ oddGroupFrame m g h he
  have bases (i) : Have (sz i) q (cap i) := by cases i <;> first | exact D | exact C
  simpa only [sz,cap,sumMixed] using twoGroups sz cap F bases

theorem sumSmall (t g h : ℕ) : (∑ i, SmallFrames.size t g h i) = t*g+h := by
  rw [Fin.sum_univ_castSucc]
  have s (i : Fin t) : SmallFrames.size t g h i.castSucc = g := by
    have ne : i.val≠t := Nat.ne_of_lt i.isLt
    simp [SmallFrames.size,ne]
  simp only [s]
  simp [SmallFrames.size]

theorem fourSmall (t g h a b : ℕ) (F : Nonempty (SmallFrames.Frames t g h)) (C : Have g 0 a)
    (D : Have h 0 b) (hr : 4+g≤t*g+h) (hh : 4+h≤t*g+h) : Have (t*g+h) 2 (t*a+b) := by
  let sz := SmallFrames.size t g h
  let cap := SmallFrames.size t a b
  have bases (i) : Have (sz i) 0 (cap i) := by
    dsimp [sz,cap,SmallFrames.size]
    split_ifs <;> first | exact D | exact C
  have bound (i) : 4+sz i≤∑ j,sz j := by
    rw [show (∑ j,sz j)=_ from sumSmall t g h]
    dsimp [sz,SmallFrames.size]
    split_ifs <;> first | exact hh | exact hr
  simpa only [sz,cap,sumSmall] using fourGroups sz cap F bases bound

def tripleEntry (c x y : SmallFrames.Pt 2 3 3) : ℕ :=
  if x.1≠c.1 ∧ y.1≠c.1 ∧ x.1≠y.1 ∧ (c.2.val + x.2.val + y.2.val)%3=0 then 1 else 0

theorem threeByThree : Nonempty (SmallFrames.Frames 2 3 3) := by
  refine ⟨⟨tripleEntry,?_,?_,?_⟩⟩ <;> decide +kernel

end SymmetricUnitaryPairs
end

/- TemplateCertificate -/
section
namespace SymmetricUnitaryPairs.Finite
open SymmetricUnitarySquares

def digit (p i : ℕ) := unpack 6 p i

def PermGood (n p : ℕ) : Prop :=
  (∀ i : Fin n, digit p i.val < n) ∧ Function.Injective (fun i : Fin n => digit p i.val)
instance (n p) : Decidable (PermGood n p) := by unfold PermGood; infer_instance

noncomputable def perm {n p : ℕ} (h : PermGood n p) : Fin n ≃ Fin n :=
  let f (i : Fin n) : Fin n := ⟨digit p i.val,h.1 i⟩
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ hh => h.2 (congrArg Fin.val hh),rfl⟩)

structure Factor where
  loops : ℕ
  squares : ℕ
  order : ℕ
deriving Inhabited

def FactorGood (n : ℕ) (r : ℕ → ℕ → Prop) (f : Factor) : Prop :=
  f.loops+4*f.squares=n ∧ PermGood n f.order ∧
  (∀ x : Fin f.loops, r (digit f.order x.val) (digit f.order x.val)) ∧
  ∀ t : Fin f.squares, ∀ i j : Fin 4, cross i j →
    r (digit f.order (f.loops+4*t.val+i.val)) (digit f.order (f.loops+4*t.val+j.val))

instance (n r f) [DecidableRel r] : Decidable (FactorGood n r f) := by unfold FactorGood cross; infer_instance

theorem factorSimple {n r f} (h : FactorGood n r f) : Simple (fun x y : Fin n => r x.val y.val) := by
  obtain ⟨sz,per,lo,sq⟩ := h
  let F (x : Standard f.loops f.squares) : Fin n := ⟨slot x,(slotBound x).trans_eq sz⟩
  let base := Equiv.ofBijective F ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ eq => slotInjective (congrArg Fin.val eq),by simpa [Standard,Fintype.card_prod] using sz⟩)
  refine ⟨f.loops,f.squares,base.trans (perm per),?_⟩
  rintro (x|⟨a,x⟩) (y|⟨b,y⟩) hh
  · rcases (show x=y from hh) with rfl
    exact lo x
  · exact hh.elim
  · exact hh.elim
  · obtain ⟨rfl,hab⟩ := hh
    exact sq _ _ _ hab

structure Halves where
  first : Factor
  second : Factor
deriving Inhabited

def Halves.get (f : Halves) : Bool → Factor
  | false => f.first
  | true => f.second

def HalvesGood (n : ℕ) (code : ℕ → ℕ → ℕ) (c : ℕ) (d : Halves) : Prop :=
  ∀ b : Bool, FactorGood n (fun x y => code x y=2*c+b.toNat) (d.get b)
instance (n code c d) : Decidable (HalvesGood n code c d) := by unfold HalvesGood; infer_instance

theorem halvesSplit {n code c d} (h : HalvesGood n code c d) :
    Split (fun x y : Fin n => code x.val y.val/2 = c) := by
  refine ⟨fun b x y => code x.val y.val=2*c+b.toNat,fun b => factorSimple (h b),?_,?_⟩
  · intro x y h0 h1; simp only [Bool.toNat_false,Bool.toNat_true] at h0 h1; omega
  · intro b x y hh; cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] at hh <;> omega

structure Row where
  tri : Bool
  rest : ℕ
  order : ℕ
  halves : Halves
deriving Inhabited

def RowGood (n : ℕ) (code : ℕ → ℕ → ℕ) (c : ℕ) (f : Row) : Prop :=
  if f.tri then 3+f.rest=n ∧ PermGood n f.order ∧
    (∀ i j : Fin 3, code (digit f.order i.val) (digit f.order j.val)/2=c) ∧
    HalvesGood f.rest (fun x y => code (digit f.order (3+x)) (digit f.order (3+y))) c f.halves
  else HalvesGood n code c f.halves

instance (n code c f) : Decidable (RowGood n code c f) := by unfold RowGood; split <;> infer_instance

theorem rowRound {n code c f} (h : RowGood n code c f) :
    Round 0 (fun x y : Fin n => code x.val y.val/2=c) := by
  unfold RowGood at h
  split at h
  · obtain ⟨sz,hp,tri,rest⟩ := h
    let e := (finSumFinEquiv (m:=3) (n:=f.rest)).trans ((finCongr sz).trans (perm hp))
    exact Or.inr ⟨f.rest,e,tri,gridsZero (halvesSplit rest)⟩
  · exact Or.inl (halvesSplit h)

structure Saved where
  rest : ℕ
  order : ℕ
  halves : Halves
deriving Inhabited

def SavedGood (n q : ℕ) (code : ℕ → ℕ → ℕ) (f : Saved) : Prop :=
  8*q+f.rest=n ∧ PermGood n f.order ∧
  (∀ t : Fin q, ∀ i j : Fin 8, grid i j →
    code (digit f.order (i.val+8*t.val)) (digit f.order (j.val+8*t.val))/2=0) ∧
  HalvesGood f.rest (fun x y => code (digit f.order (8*q+x)) (digit f.order (8*q+y))) 0 f.halves

instance (n q code f) : Decidable (SavedGood n q code f) := by unfold SavedGood; infer_instance

def gridIndex (q : ℕ) : Fin 8 × Fin q ≃ Fin (8*q) :=
  (Equiv.prodComm _ _).trans (finProdFinEquiv.trans (finCongr (Nat.mul_comm _ _)))

theorem savedGrids {n q code f} (h : SavedGood n q code f) : Grids q (fun x y : Fin n => code x.val y.val/2=0) := by
  obtain ⟨sz,hp,tile,halves⟩ := h
  let e := (Equiv.sumCongr (gridIndex q) (Equiv.refl (Fin f.rest))).trans
    (finSumFinEquiv.trans ((finCongr sz).trans (perm hp)))
  exact ⟨f.rest,e,tile,halvesSplit halves⟩

structure Table where
  colors : Array ℕ
  rounds : Array Row
  saved : Saved

def Table.color (T : Table) (x y : ℕ) := digit (T.colors[x]?.getD 0) y
def Table.row (T : Table) (t : ℕ) := T.rounds[t]?.getD default

def TableGood (g q : ℕ) (T : Table) :=
  (∀ i j : Fin 3,T.color i.val j.val/2=0) ∧
  (∀ c : Fin g, RowGood (3+4*g) T.color (c.val+1) (T.row c.val)) ∧
  SavedGood (4*g) q (fun x y => T.color (3+x) (3+y)) T.saved

instance (g q T) : Decidable (TableGood g q T) := by unfold TableGood; infer_instance

def axis (g : ℕ) : Fin g × Fin 4 ≃ Fin (4*g) := finProdFinEquiv.trans (finCongr (Nat.mul_comm _ _))
def globalAxis (g : ℕ) : Points3 (Fin g) ≃ Fin (3+4*g) :=
  (Equiv.sumCongr (Equiv.refl _) (axis g)).trans finSumFinEquiv

theorem tableCore {g q T} (h : TableGood g q T) : Nonempty (ThreeCore (Fin g) 0 q) := by
  let tag (x y : Points3 (Fin g)) := encodeRound g (T.color (globalAxis g x).val (globalAxis g y).val/2)
  refine ⟨⟨tag,?_,?_,?_⟩⟩
  · intro i j
    change encodeRound g (T.color i.val j.val/2) = none
    rw [h.1,encodeZero]
  · intro c
    apply roundMap (globalAxis g).symm (rowRound (h.2.1 c))
    intro x y hh
    simp only [tag,Equiv.apply_symm_apply,hh]
    exact encodeSucc c
  · apply gridsMap (axis g).symm (savedGrids h.2.2)
    intro x y hh
    change encodeRound g (T.color (3+(axis g ((axis g).symm x)).val) (3+(axis g ((axis g).symm y)).val)/2)=none
    simp only [Equiv.apply_symm_apply]
    exact (congrArg (encodeRound g) hh).trans (encodeZero g)

end SymmetricUnitaryPairs.Finite
end

/- TemplateBases -/
section
namespace SymmetricUnitaryPairs.Finite

def table15 : Table :=
  ⟨#[137222822785898764010520576,
   137222822785898764010520576,
   39923409800064711032045568,
   19659584152484860019614151,
   59242605315465130465571141,
   1544295716465643403366595,
   19659584151913592927568262,
   58033605692007558430077253,
   40225198425591280237564099,
   116661489203101310100205828,
   79505766718972826844160130,
   116661489203101310100205828,
   79505766718972826844160130,
   637675157026770086281606,
   77390589363474137138602439],
   #[⟨true,12,274473983193121976513254089,⟨⟨0,3,73969662912435605892⟩,⟨0,3,748354991712551612868⟩⟩⟩,
   ⟨true,12,254824216257901382779069194,⟨⟨0,3,748264119681398354373⟩,⟨0,3,73914247589747499525⟩⟩⟩,
   ⟨false,15,0,⟨⟨3,3,235146119792059114675785987⟩,⟨3,3,235197844459050902414459334⟩⟩⟩],⟨12,823350366879766814784,⟨⟨0,3,672299089887889199424⟩,⟨0,3,597304014396617171136⟩⟩⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem good15 : TableGood 3 0 table15 := by decide +kernel

theorem core3 : Nonempty (ThreeCore (Fin 3) 0 0) := tableCore good15

def table19 : Table :=
  ⟨#[1308534866929511121180563915407360,
   1648191029954108138209709824933888,
   989407561183053589968189602136064,
   2966942557068570031510114236129542,
   21000513056981940885362192183687,
   1988161511911616838748045146866249,
   2307369204860229066623456259351048,
   649204347097371597664208935748169,
   1988161433005746400381149211029639,
   989480599616812427360354480443912,
   2606688270124041870022710091092229,
   2616831931755919884099085796413573,
   1647954603075260887578558130577606,
   1328818612707568631056048016073155,
   679623049065614051069961931866563,
   2966303701442583812507015864144258,
   2307203360472818685660798660935876,
   5636458893043091275982076916034,
   325084332175143600189620435038532],
   #[⟨true,16,5928820701153902447089996567433475,⟨⟨0,4,5168530954095272929090101450⟩,⟨0,4,5050628372382166414262547021⟩⟩⟩,
   ⟨true,16,5928820701153902446232171339350470,⟨⟨0,4,5110195564409444796253638855⟩,⟨0,4,5051549009026909880889913740⟩⟩⟩,
   ⟨true,16,5928820701153677572495577475756681,⟨⟨0,4,6348443296430510251511390409⟩,⟨0,4,7683398959486999924890702156⟩⟩⟩,
   ⟨true,16,5928820642204376766833796273201996,⟨⟨0,4,10003928021070004823458320777⟩,⟨0,4,3950533614851186564155871757⟩⟩⟩],⟨8,18843886321258613460211376256,⟨⟨0,2,4879184572738⟩,⟨4,1,13332654088516⟩⟩⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem good19 : TableGood 4 1 table19 := by decide +kernel

theorem core4 : Nonempty (ThreeCore (Fin 4) 0 1) := tableCore good19

def table27 : Table :=
  ⟨#[1007794049445791975081730370029344887296754188288,
   195803031249668526887157398767379432822677438464,
   475319842509257715439064313564074124554466754560,
   737911818897444873684415269815355832695614096074,
   640925513916106824124391831909102534983483441798,
   100108421548732225833267702732065946737425555981,
   381145902232034546332327695729102819618453491980,
   1100544602287814162352880684028475507490944213829,
   285742655398184987504548265145763175902671057352,
   1016225826759751045655887145269920030680865620168,
   367073059442801010402848874407848635642986377485,
   110032263710810639751897043321322663136644588227,
   926284846923793412965436588889621545958958985612,
   456944011634797314998726859806509179042620801865,
   14428599073934401523150482789764537698437083460,
   832087549991873754989941097058405414284992742150,
   822209659911270860890162756473162946394252956164,
   10102260205107243838060508386596931320988320139,
   555267692230568192553534078189146626567750840962,
   643868520574908657560146961649354486187085045897,
   279941995459394970097301286207547842149309489482,
   916587181517141378296287033461840100841486586055,
   198614336129504847247028498132687092824872596037,
   1110447897167788810705671953535757281114409685443,
   736705870094973194172299358743301103684614890247,
   565282833849010144988438284831868075052992090690,
   1196216165582784024711104110372613689132095393931],
   #[⟨true,24,2411164706788297381808447539588365132953907384579,⟨⟨0,6,6627370324319301240298327174173987350291331⟩,⟨0,6,7388486382394804422940245402882995149157058⟩⟩⟩,
   ⟨true,24,2411164706788297381807189642603448551139243520777,⟨⟨0,6,3168825380880179719506463628247731264553741⟩,⟨0,6,436605311158527315385304904669550550512278⟩⟩⟩,
   ⟨true,24,2411164706788297381727942132553703896609259062090,⟨⟨0,6,3522801475697339596407894394756917889864398⟩,⟨0,6,790411264797293670268479934889720464605783⟩⟩⟩,
   ⟨true,24,2411164706788297376656101489370046006690253443979,⟨⟨0,6,3179627996676622316146407362209587158590221⟩,⟨0,6,82710361546610643526274891316462844449429⟩⟩⟩,
   ⟨false,27,0,⟨⟨3,6,1831162029658125352144962641183249542759029703110⟩,⟨3,6,474142781482335623291954064384924665915916780882⟩⟩⟩,
   ⟨false,27,0,⟨⟨3,6,292904978978747989951343496403021241690164401555⟩,⟨3,6,385630786142839649444808549777464380290928322004⟩⟩⟩],⟨8,8124685703470747257268918282289875252187520,⟨⟨0,2,31202989052032⟩,⟨0,2,22063299190912⟩⟩⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem good27 : TableGood 6 2 table27 := by decide +kernel

theorem core6 : Nonempty (ThreeCore (Fin 6) 0 2) := tableCore good27

def table35 : Table :=
  ⟨#[182006255475576132191368676756559418992647326778988838962331648,
   338719381041965120469347057473487584618838758750410468929044480,
   103749329230903843330076243353019716816751804956498195124322304,
   311778471245788302321511354837138485278833106321235699586072964,
   260004142132380032803605609106875622683801920887390538076824070,
   237457762792108383814904131338987816041190608504089169174512264,
   439994042335887968290320187501350651877670016610465295250547466,
   238279474951268637899541529123446030363221889391125486737884044,
   81207457055090587782342110655888635686092060049900229764588558,
   313001819477115029546388678380169521899195344755349514780688528,
   338298429320414460412227891787608281265577459282437930006896898,
   392137812603773387495240876591772767863871636368262709339787592,
   55113747408085501329868295172146985307325598764761076323103178,
   288508959384032612068298772413592024953091049094838238991405644,
   416259940684351606783217409332405909603057400679989799451423438,
   364801526574106621554000553004481184939004596710350932337300304,
   362472138160950725318584373810616346821615927963899341892760514,
   206963503016010748575866185584143306213969795919416041812022340,
   133865974363982952849514933196814889145563013202557251967545542,
   130256653177298521459380988368722397672693621329360421546152465,
   161139687379834228332666383337392425992573850036342870362878595,
   80774748918950513320760074738826735403016346124733797308371717,
   285308495699112231494235101058603502012983868016248756441985927,
   211331204337744159034298901611751355327366451478183800301179913,
   413386304757459960867182128093005007253637708859481946071789707,
   180085358230964401848305528479784126426143052158417811799576845,
   1219037707225700475926369417321982410377841403782879534690703,
   438731767275754202747192117954067674308326417679291420344345545,
   157481316898459350906757384977615237860468818436443473377789003,
   257211708419112838299099637320194303373263327780699124059644109,
   892232867780574386724721543304762321741483079353864674394447,
   109340947293457221856338396028863779864890630401596082000552401,
   56651943876822303809612931010152116496712892708782543488746051,
   386150039799224182478278386210554233091681957437319015756210885,
   31749973138240980207996583295970698420338942126253927513998151],
   #[⟨true,32,887635489348627396385434371320621332182808956348424214636737219,⟨⟨0,8,1805353491248792141432730788025274278284999721368324518366⟩,⟨0,8,1711805054963818548113214435425159040701019025882876556098⟩⟩⟩,
   ⟨true,32,887635489348627396385434369991393336397590851989713428343243524,⟨⟨0,8,1904990026731117968380027048809506376205631080650018243103⟩,⟨0,8,1811417604281272500198075773678697214905154428168939848578⟩⟩⟩,
   ⟨true,32,887635489348627396385434284920801606143632173032223105559384901,⟨⟨0,8,2004626562213446234471184014568607757821089945185654788696⟩,⟨0,8,1911030194520618631475832924930450451619548576597743326146⟩⟩⟩,
   ⟨true,32,887635489348627396385428840402930869890276719752842447392170886,⟨⟨0,8,2104263097695774462450858997854861077410823108080295338201⟩,⟨0,8,1998382820433193757102969901644828598189881145200302711810⟩⟩⟩,
   ⟨true,32,887635489348627396385080391259203749675527709872480324690211783,⟨⟨0,8,2203899591525306064611428143626766895395393525041509036314⟩,⟨0,8,2097992791650343915077441938836759562964319804618183635586⟩⟩⟩,
   ⟨true,32,887635489348627396362779646060668055931591077529304471764567048,⟨⟨0,8,2303533507996544128508311358332696274569303032091619459419⟩,⟨0,8,2197605381889846151571591040031565214703436369096667632322⟩⟩⟩,
   ⟨true,32,887635489348627394935531953354383656319646607566049884523041865,⟨⟨0,8,1704352076844027074592713321911653332567312148906803564956⟩,⟨0,8,2297217972129348344500292615415901495727482025492948001538⟩⟩⟩,
   ⟨true,32,887635489348627303591679620152182081155200529917756301065168010,⟨⟨0,8,1803820995616582400241191008609155722221174454078380024285⟩,⟨0,8,1710272559421525406117632257782070425103369413914340700994⟩⟩⟩],⟨32,3087151067642932943060584770496690562920583982764876636224,⟨⟨0,8,2684149257376704989405292056660218379828801962316275139392⟩,⟨8,6,2285460192270753052322489848485104062782867247592549230168⟩⟩⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem good35 : TableGood 8 0 table35 := by decide +kernel

theorem core8 : Nonempty (ThreeCore (Fin 8) 0 0) := tableCore good35

end SymmetricUnitaryPairs.Finite
end

/- TriangleRing -/
section
namespace MO316985.DoubleRound
open ComplexConjugate

abbrev Q5 := QuadraticAlgebra ℤ 5 0
abbrev Q56 := QuadraticAlgebra Q5 6 0
abbrev Coeff := QuadraticAlgebra Q56 (-3) 0

private def extend {R S : Type*} [CommRing R] [CommRing S] (e : R →+* S)
    (a : R) (w : S) (hw : w^2=e a) : QuadraticAlgebra R a 0 →+* S where
  toFun x := e x.re + e x.im*w
  map_zero' := by simp
  map_one' := by simp [QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  map_add' := by intro x y; simp; ring
  map_mul' := by
    intro x y
    simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,map_add,map_mul,zero_mul,
      add_zero]
    linear_combination -(e x.im)*(e y.im)*hw

private noncomputable def real5 : Q5 →+* ℝ :=
  extend (Int.castRingHom ℝ) 5 (Real.sqrt 5) (by simpa using Real.sq_sqrt (by norm_num : (0:ℝ)≤5))
private noncomputable def real56 : Q56 →+* ℝ :=
  extend real5 6 (Real.sqrt 6) (by rw [show (6:Q5)=(6:ℕ) by rfl,map_natCast]; norm_num)
private noncomputable def imagRoot : ℂ := Complex.I*(Real.sqrt 3:ℝ)
private theorem imagRootSq : imagRoot^2=(-3:ℂ) := by
  have h : ((Real.sqrt 3 : ℝ):ℂ)^2=3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  rw [imagRoot,mul_pow,Complex.I_sq,h]
  norm_num

noncomputable def ev : Coeff →+* ℂ :=
  extend (Complex.ofRealHom.comp real56) (-3) imagRoot (by rw [map_neg,show (3:Q56)=(3:ℕ) by rfl,map_natCast]; exact imagRootSq)

def conjCoeff (x : Coeff) : Coeff := ⟨x.re,-x.im⟩
theorem evConj (x : Coeff) : ev (conjCoeff x)=star (ev x) := by
  simp [ev,extend,conjCoeff,imagRoot]

end MO316985.DoubleRound
end

/- Triangle19 -/
section
namespace MO316985.DoubleRound
open Finset Matrix ComplexConjugate
open scoped BigOperators

abbrev L : ℤ := 24
private def palette : List Coeff := [⟨⟨⟨0,0⟩,⟨0,0⟩⟩,⟨⟨0,0⟩,⟨0,0⟩⟩⟩, ⟨⟨⟨9,-6⟩,⟨0,0⟩⟩,⟨⟨2,1⟩,⟨0,0⟩⟩⟩, ⟨⟨⟨6,3⟩,⟨0,0⟩⟩,⟨⟨-1,-2⟩,⟨0,0⟩⟩⟩, ⟨⟨⟨9,3⟩,⟨0,0⟩⟩,⟨⟨-1,1⟩,⟨0,0⟩⟩⟩, ⟨⟨⟨6,-6⟩,⟨0,0⟩⟩,⟨⟨2,-2⟩,⟨0,0⟩⟩⟩, ⟨⟨⟨9,6⟩,⟨0,0⟩⟩,⟨⟨-2,1⟩,⟨0,0⟩⟩⟩, ⟨⟨⟨6,-3⟩,⟨0,0⟩⟩,⟨⟨1,-2⟩,⟨0,0⟩⟩⟩, ⟨⟨⟨9,-3⟩,⟨0,0⟩⟩,⟨⟨1,1⟩,⟨0,0⟩⟩⟩, ⟨⟨⟨6,6⟩,⟨0,0⟩⟩,⟨⟨-2,-2⟩,⟨0,0⟩⟩⟩, ⟨⟨⟨0,0⟩,⟨1,-1⟩⟩,⟨⟨0,0⟩,⟨-1,1⟩⟩⟩, ⟨⟨⟨0,0⟩,⟨-1,-1⟩⟩,⟨⟨0,0⟩,⟨1,1⟩⟩⟩, ⟨⟨⟨0,0⟩,⟨-1,1⟩⟩,⟨⟨0,0⟩,⟨1,-1⟩⟩⟩, ⟨⟨⟨0,0⟩,⟨1,1⟩⟩,⟨⟨0,0⟩,⟨-1,-1⟩⟩⟩, ⟨⟨⟨0,0⟩,⟨2,2⟩⟩,⟨⟨0,0⟩,⟨0,0⟩⟩⟩, ⟨⟨⟨0,0⟩,⟨2,-2⟩⟩,⟨⟨0,0⟩,⟨0,0⟩⟩⟩, ⟨⟨⟨0,0⟩,⟨-2,-2⟩⟩,⟨⟨0,0⟩,⟨0,0⟩⟩⟩, ⟨⟨⟨0,0⟩,⟨-2,2⟩⟩,⟨⟨0,0⟩,⟨0,0⟩⟩⟩]
def coeff (a : ℕ) : Coeff := palette.getD a 0
private def triangle : List ℕ := [1, 2, 3, 2, 1, 3, 3, 3, 4, 5, 6, 7, 6, 5, 7, 7, 7, 8]
private def shore : List ℕ := [9, 9, 10, 10, 9, 11, 10, 12, 12, 12, 9, 9, 12, 10, 9, 11, 13, 13, 14, 14, 13, 15, 14, 16, 16, 16, 13, 13, 16, 14, 13, 15]
def code (s : Bool) (x y : Fin 19) : ℕ :=
  if x.val<3 ∧ y.val<3 then triangle.getD ((if s then 9 else 0)+3*x.val+y.val) 0
  else if 3≤x.val ∧ 3≤y.val ∧ (x.val-3)/8=(y.val-3)/8 then
    let a := (x.val-3)%8
    let b := (y.val-3)%8
    if (a<4) = (b<4) then 0 else
      shore.getD ((if s then 16 else 0)+4*min a b+(max a b)%4) 0
  else 0

def shape19 (x y : Fin 19) : Prop :=
  (x.val<3 ∧ y.val<3) ∨
  (3≤x.val ∧ 3≤y.val ∧ (x.val-3)/8=(y.val-3)/8 ∧ ((x.val-3)%8/4)≠((y.val-3)%8/4))
instance (x y : Fin 19) : Decidable (shape19 x y) := by unfold shape19; infer_instance
def label19 (x : Fin 19) : ℕ := ([0, 2, 1, 0, 1, 0, 2, 11, 15, 0, 7, 0, 2, 1, 2, 4, 8, 12, 16] : List ℕ).getD x.val 0
def offset19 (x : Fin 19) : ℕ := if x.val<3 then 1 else 0
def rank19 (x y : Fin 19) : Fin 19 := ⟨(offset19 x+label19 x+label19 y)%19,Nat.mod_lt _ (by decide)⟩

def term (a b : ℕ) : Coeff := if a=0 ∨ b=0 then 0 else coeff a*conjCoeff (coeff b)
theorem evTerm (a b : ℕ) : ev (term a b) = ev (coeff a)*star (ev (coeff b)) := by
  have z : coeff 0=0 := rfl
  by_cases h:a=0 <;> by_cases k:b=0 <;> simp [term,h,k,z,evConj]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem nonzeroShape : ∀ s x y, code s x y≠0 → shape19 x y := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem codeSym : ∀ s x y, code s x y=code s y x := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem rankSpec : ∀ s x y, code s x y≠0 → (rank19 x y).val=offset19 x+label19 x+label19 y ∧
    rank19 x y=rank19 y x := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem rows_ok : ∀ s i j, (∑ h,term (code s i h) (code s j h))=
    (if i=j then (L:Coeff)^2 else 0) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem ranks_ok : ∀ s t (r : Fin 19), (∑ p : Fin 19 × Fin 19, if rank19 p.1 p.2=r then
    term (code s p.1 p.2) (code t p.1 p.2) else 0)=(if s=t then (L:Coeff)^2 else 0) := by decide +kernel

noncomputable def raw19 (s : Bool) : Matrix (Fin 19) (Fin 19) ℂ := fun i j => ev (coeff (code s i j)) / L
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem rawZero (s : Bool) (i j : Fin 19) (h : code s i j=0) : raw19 s i j=0 := by
  have z : coeff 0=0 := rfl
  simp [raw19,h,z]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem rawDot (s t : Bool) (i j k h : Fin 19) :
    raw19 s i j * star (raw19 t k h) = ev (term (code s i j) (code t k h)) / (L:ℂ)^2 := by
  rw [evTerm]
  simp only [raw19,star_div₀,star_intCast,div_mul_div_comm,pow_two]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem rawSym (s : Bool) : (raw19 s : Matrix (Fin 19) (Fin 19) ℂ).IsSymm := by
  ext i j; exact congrArg (fun a => ev (coeff a) / (L:ℂ)) (codeSym s j i)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem evSquare : ev ((L:Coeff)^2)=(L:ℂ)^2 := by rw [map_pow,map_intCast]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem rawUnit (s : Bool) : (raw19 s : Matrix (Fin 19) (Fin 19) ℂ) ∈ unitaryGroup (Fin 19) ℂ := by
  rw [mem_unitaryGroup_iff,star_eq_conjTranspose]
  ext i j
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,rawDot,←sum_div,←map_sum,rows_ok]
  rw [Matrix.one_apply]
  split_ifs <;> simp only [evSquare,map_zero] <;> norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem rawFiber (s t : Bool) (r : Fin 19) :
    (∑ p : Fin 19 × Fin 19, if rank19 p.1 p.2=r then raw19 s p.1 p.2*star (raw19 t p.1 p.2) else 0)=
      if s=t then 1 else 0 := by
  have termEq (p : Fin 19 × Fin 19) : (if rank19 p.1 p.2=r then raw19 s p.1 p.2*star (raw19 t p.1 p.2) else 0)=
      ev (if rank19 p.1 p.2=r then term (code s p.1 p.2) (code t p.1 p.2) else 0)/(L:ℂ)^2 := by
    by_cases h:rank19 p.1 p.2=r
    · simpa only [if_pos h] using rawDot s t p.1 p.2 p.1 p.2
    · simp [h]
  simp_rw [termEq]
  rw [←sum_div,←map_sum,ranks_ok]
  split_ifs <;> simp only [evSquare,map_zero] <;> norm_num

end MO316985.DoubleRound
end

/- TriangleWave -/
section
namespace MO316985.DoubleRound
open Matrix Finset
open scoped BigOperators

noncomputable def wave19 (s : Bool) (v : ℕ → ℂ) : Matrix (Fin 19) (Fin 19) ℂ :=
  fun x y => raw19 s x y * v (rank19 x y).val

theorem waveSupport (s v x y) (nz : wave19 s v x y≠0) : shape19 x y :=
  nonzeroShape s x y (fun e => nz (by simp [wave19,rawZero s x y e]))

theorem waveSym (s v) : (wave19 s v).IsSymm := by
  ext x y
  by_cases h : code s x y=0
  · have k : code s y x=0 := (codeSym s y x).trans h
    simp [Matrix.transpose_apply,wave19,rawZero s x y h,rawZero s y x k]
  · simp only [Matrix.transpose_apply,wave19,(rawSym s).apply y x,(rankSpec s x y h).2]

theorem waveUnit (s : Bool) (n : ℕ) [NeZero n] (χ : AddChar (ZMod n) ℂ) :
    wave19 s (fun t => χ (t:ZMod n)) ∈ unitaryGroup (Fin 19) ℂ := by
  let D : Matrix (Fin 19) (Fin 19) ℂ := diagonal fun x => χ (offset19 x:ZMod n)
  let U := MO316985Characters.phaseMatrix (raw19 s) (fun x => (label19 x:ZMod n)) χ
  have Du : D ∈ unitaryGroup (Fin 19) ℂ := by
    rw [mem_unitaryGroup_iff,star_eq_conjTranspose]
    ext x y
    by_cases eq:x=y
    · subst y
      simpa [D,Complex.star_def] using SymmetricUnitarySquares.charStar χ (offset19 x:ZMod n)
    · simp [D,eq]
  have prod : wave19 s (fun t => χ (t:ZMod n))=D*U := by
    ext x y
    by_cases h:code s x y=0
    · simp [wave19,D,U,MO316985Characters.phaseMatrix,diagonal_mul,rawZero s x y h]
    · simp [wave19,D,U,MO316985Characters.phaseMatrix,diagonal_mul,(rankSpec s x y h).1,
        AddChar.map_add_eq_mul,mul_comm,mul_left_comm]
  rw [prod]
  exact (unitaryGroup (Fin 19) ℂ).mul_mem Du
    (MO316985Characters.phasePreserves _ _ χ (rawSym s) (rawUnit s)).2

noncomputable def weighted {V R : Type*} (U : Matrix V V ℂ) (k : V → V → R) (v : R → ℂ) :
    Matrix V V ℂ := fun i j => U i j*v (k i j)

theorem weightedGram {V R : Type*} [Fintype V] [Fintype R] [DecidableEq R] (U W : Matrix V V ℂ)
    (rank : V → V → R) (v w : R → ℂ) (c : ℂ)
    (h : ∀ r, (∑ p : V × V, if rank p.1 p.2=r then U p.1 p.2*star (W p.1 p.2) else 0)=c) :
    (weighted U rank v*(weighted W rank w)ᴴ).trace=c*∑ r,v r*star (w r) := by
  let a (p : V × V) := U p.1 p.2*star (W p.1 p.2)
  let b (r : R) := v r*star (w r)
  let k (p : V × V) := rank p.1 p.2
  have tr : (weighted U rank v*(weighted W rank w)ᴴ).trace=∑ p,a p*b (k p) := by
    rw [Fintype.sum_prod_type]
    simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.conjTranspose_apply,weighted,star_mul,a,b,k]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [tr]
  calc
    _ = ∑ r, ∑ p, if k p=r then a p*b r else 0 := by rw [Finset.sum_comm]; simp
    _ = ∑ r, (∑ p,if k p=r then a p else 0)*b r := by simp [Finset.sum_mul,ite_mul]
    _ = _ := by simp_rw [show ∀ r,(∑ p, if k p=r then a p else 0)=c from h]
                rw [Finset.mul_sum]

theorem waveGram (s t : Bool) (v w : ℕ → ℂ) : (wave19 s v*(wave19 t w)ᴴ).trace =
    (if s=t then (1:ℂ) else 0) * ∑ j ∈ range 19,v j*star (w j) := by
  rw [←Fin.sum_univ_eq_sum_range (fun j => v j*star (w j))]
  exact weightedGram (raw19 s) (raw19 t) rank19 (fun r => v r.val) (fun r => w r.val) _ (rawFiber s t)

end MO316985.DoubleRound
end

/- DoubleGlue -/
section
namespace MO316985.DoubleRound
open Matrix Finset MO316985Transport SymmetricUnitarySquares SymmetricUnitaryGoal

/-- Rank order may change between squares; within each four-coordinate interval it is affine. -/
def Warp (m : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ a d : ℕ, a + 4 ≤ m → a % 4 = m % 4 → d < 4 → f (a+d)=f a+d

private theorem smallEndpoint (i j : Fin 4) (nz : K i j≠0) : endpoint i+endpoint j<4 := by
  fin_cases i <;> fin_cases j <;> first | decide | exact (nz rfl).elim

private theorem warpUnit (l s n : ℕ) [NeZero n] (χ : AddChar (ZMod n) ℂ) (f : ℕ → ℕ)
    (hf : Warp (l+4*s) f) :
    whole l s (fun t => χ (f t:ZMod n)) ∈ unitaryGroup (Standard l s) ℂ := by
  let w (t : ℕ) := χ (f t:ZMod n)
  have blockEq (j : Fin s) : block w (l+4*j.val)=block (fun t => χ (t:ZMod n)) (f (l+4*j.val)) := by
    ext x y
    by_cases z:K x y=0
    · simp [block,z]
    · have he := hf (l+4*j.val) (endpoint x+endpoint y) (by omega) (by omega) (smallEndpoint x y z)
      simp [block,w,he]
  have Du : (diagonal (fun i : Fin l => w i.val))*(diagonal (fun i : Fin l => w i.val))ᴴ=1 := by
    ext i j
    by_cases eq:i=j
    · subst j; simpa [w,Complex.star_def] using charStar χ (f i.val:ZMod n)
    · simp [eq]
  have Bu (j : Fin s) : block w (l+4*j.val)*(block w (l+4*j.val))ᴴ=1 := by
    rw [blockEq]
    exact mem_unitaryGroup_iff.mp (blockUnit n χ _)
  have allB : (blockDiagonal fun j : Fin s => block w (l+4*j.val))*
      (blockDiagonal fun j : Fin s => block w (l+4*j.val))ᴴ=1 := by
    simp only [blockDiagonal_conjTranspose,←blockDiagonal_mul,Bu]
    exact blockDiagonal_one
  change whole l s w ∈ _
  rw [mem_unitaryGroup_iff,star_eq_conjTranspose]
  simp only [whole,fromBlocks_conjTranspose,fromBlocks_multiply,conjTranspose_zero,Du,allB]
  simp

private structure SquareFamily (V : Type*) [Fintype V] [DecidableEq V] (B : V → V → Prop) where
  mat : (ℕ → ℂ) → Matrix V V ℂ
  sup : ∀ v x y, mat v x y≠0 → B x y
  sy : ∀ v, (mat v).IsSymm
  unit : ∀ (n : ℕ) [NeZero n] (χ : AddChar (ZMod n) ℂ) (f : ℕ → ℕ),
    Warp (Fintype.card V) f → mat (fun t => χ (f t:ZMod n)) ∈ unitaryGroup V ℂ
  gram : ∀ v w, (mat v*(mat w)ᴴ).trace = ∑ t ∈ range (Fintype.card V),v t*star (w t)

private theorem familyOfSimple {V : Type*} [Fintype V] [DecidableEq V] {B : V → V → Prop}
    (good : Simple B) : Nonempty (SquareFamily V B) := by
  obtain ⟨l,s,e,h⟩ := good
  let A (v : ℕ → ℂ) := moved e (whole l s v)
  have card : l+4*s=Fintype.card V := by simpa [Standard,Fintype.card_prod] using Fintype.card_congr e
  refine ⟨⟨A,?_,fun v => symmMoved e _ (wholeSym l s v),?_,?_⟩⟩
  · intro v x y nz
    have g := wholeSupport l s v (e.symm x) (e.symm y) nz
    simpa using h _ _ g
  · intro n _ χ f hf
    exact unitaryMoved e _ (warpUnit l s n χ f (card ▸ hf))
  · intro v w
    change (moved e (whole l s v)*(moved e (whole l s w))ᴴ).trace=_
    rw [gramMoved,gramWhole,card]

/-- Two character-modulated unitary seeds on distinguished coordinates. -/
structure Core (c n : ℕ) [NeZero n] (S : Fin c → Fin c → Prop) where
  ranks : ℕ → ℕ
  M : Bool → AddChar (ZMod n) ℂ → Matrix (Fin c) (Fin c) ℂ
  unit : ∀ s χ, M s χ ∈ unitaryGroup (Fin c) ℂ
  sym : ∀ s χ, (M s χ).IsSymm
  support : ∀ s χ x y, M s χ x y≠0 → S x y
  gram : ∀ s t χ ψ, (M s χ*(M t ψ)ᴴ).trace=(if s=t then (1:ℂ) else 0)*
    ∑ j ∈ range c, χ (ranks j:ZMod n)*star (ψ (ranks j:ZMod n))

theorem glue {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {c n : ℕ} [NeZero n] {S : Fin c → Fin c → Prop} (C : Core c n S) (f : ℕ → ℕ)
    (hf : Warp (Fintype.card V) f)
    (join : ∀ g : ℕ → ℂ, (∑ j ∈ range c,g (C.ranks j))+
      (∑ j ∈ range (Fintype.card V),g (f j))=∑ j ∈ range n,g j)
    (e : Fin c ⊕ V ≃ W) (allowed : W → W → Prop) (B : Bool → V → V → Prop)
    (good : ∀ s, Simple (B s)) (separate : ∀ x y, B false x y → ¬ B true x y)
    (starter : ∀ x y, S x y → allowed (e (.inl x)) (e (.inl y)))
    (extra : ∀ s x y, B s x y → allowed (e (.inr x)) (e (.inr y))) :
    ∃ P : Packet W (Bool × AddChar (ZMod n) ℂ), P.allowed=allowed := by
  classical
  let F (s : Bool) := (familyOfSimple (good s)).some
  let w (χ : AddChar (ZMod n) ℂ) (t : ℕ) := χ (f t:ZMod n)
  let A (s : Bool) (χ : AddChar (ZMod n) ℂ) : Matrix (Fin c ⊕ V) (Fin c ⊕ V) ℂ :=
    fromBlocks (C.M s χ) 0 0 ((F s).mat (w χ))
  have U (s : Bool) (χ : AddChar (ZMod n) ℂ) : A s χ ∈ unitaryGroup (Fin c ⊕ V) ℂ := by
    have left := mem_unitaryGroup_iff.mp (C.unit s χ)
    have right := mem_unitaryGroup_iff.mp ((F s).unit n χ f hf)
    change C.M s χ*(C.M s χ)ᴴ=1 at left
    change (F s).mat (w χ)*((F s).mat (w χ))ᴴ=1 at right
    rw [mem_unitaryGroup_iff,star_eq_conjTranspose]
    simp only [A,fromBlocks_conjTranspose,fromBlocks_multiply,conjTranspose_zero,left,right]
    simp
  have Y (s : Bool) (χ : AddChar (ZMod n) ℂ) : (A s χ).IsSymm := by
    change (A s χ)ᵀ=_
    simp [A,fromBlocks_transpose,(C.sym s χ).eq,((F s).sy (w χ)).eq]
  have supp (s : Bool) (χ : AddChar (ZMod n) ℂ) (x y : Fin c ⊕ V)
      (nz : A s χ x y≠0) : allowed (e x) (e y) := by
    rcases x with x|x <;> rcases y with y|y
    · exact starter _ _ (C.support s χ x y nz)
    · simp [A] at nz
    · simp [A] at nz
    · exact extra s _ _ ((F s).sup _ x y nz)
  have dis (s t : Bool) (ne : s≠t) (x y) : B s x y → ¬B t x y := by
    cases s <;> cases t <;> first | exact (ne rfl).elim | exact separate x y | exact fun H h => separate x y h H
  have exGram (s t : Bool) (χ ψ : AddChar (ZMod n) ℂ) :
      ((F s).mat (w χ)*((F t).mat (w ψ))ᴴ).trace =
      (if s=t then (1:ℂ) else 0) * (∑ i ∈ range (Fintype.card V), w χ i*star (w ψ i)) := by
    by_cases h:s=t
    · subst t; simpa using (F s).gram (w χ) (w ψ)
    · simp only [if_neg h,zero_mul]
      apply gramDisjoint
      intro x y
      by_cases z:(F s).mat (w χ) x y=0
      · exact Or.inl z
      · exact Or.inr (by
          by_contra nz
          exact dis s t h x y ((F s).sup _ _ _ z) ((F t).sup _ _ _ nz))
  refine ⟨{M:=fun i => moved e (A i.1 i.2),allowed:=allowed,
           support:=fun i x y nz => by simpa using supp i.1 i.2 (e.symm x) (e.symm y) nz,
           unit:=fun i => unitaryMoved _ _ (U i.1 i.2),symm:=fun i => symmMoved _ _ (Y i.1 i.2),
           orth:=?_},rfl⟩
  rintro ⟨s,χ⟩ ⟨t,ψ⟩ h
  rw [gramMoved]
  simp [A,fromBlocks_conjTranspose,fromBlocks_multiply,splitTrace,C.gram,exGram]
  by_cases st:s=t
  · have cp : χ≠ψ := fun q => h (Prod.ext st q)
    simp only [if_pos st,one_mul]
    have zero := (join (fun z => χ (z:ZMod n)*star (ψ (z:ZMod n)))).trans
      (show (∑ z ∈ range n,χ (z:ZMod n)*star (ψ (z:ZMod n)))=0 by simpa [cp] using charOrth n χ ψ)
    simpa only [w,Complex.star_def] using zero
  · simp [st]

end MO316985.DoubleRound
end

/- DoublePacket -/
section
namespace MO316985.DoubleRound
open Finset Matrix SymmetricUnitarySquares SymmetricUnitaryGoal

noncomputable def core19 (n : ℕ) [NeZero n] : Core 19 n shape19 where
  ranks := id
  M s χ := wave19 s (fun t => χ (t:ZMod n))
  unit s χ := waveUnit s n χ
  sym s χ := waveSym s _
  support s χ x y nz := waveSupport s _ x y nz
  gram s t χ ψ := waveGram s t _ _

/-- Triangle 0--2, followed by the four shores 3--6, 7--10, 11--14 and 15--18. -/
theorem doublePacket {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (n : ℕ) [NeZero n] (hn : 19+Fintype.card V=n) (e : Fin 19 ⊕ V ≃ W)
    (allowed : W → W → Prop) (B : Bool → V → V → Prop)
    (good : ∀ s, Simple (B s)) (separate : ∀ x y, B false x y → ¬ B true x y)
    (starter : ∀ x y, shape19 x y → allowed (e (.inl x)) (e (.inl y)))
    (extra : ∀ s x y, B s x y → allowed (e (.inr x)) (e (.inr y))) :
    ∃ P : Packet W (Bool × AddChar (ZMod n) ℂ), P.allowed=allowed := by
  refine glue (core19 n) (fun x => 19+x) (fun a d _ _ _ => (Nat.add_assoc 19 a d).symm)
    ?_ e allowed B good separate starter extra
  intro g
  change (∑ j ∈ range 19,g j)+(∑ j ∈ range (Fintype.card V),g (19+j))=∑ j ∈ range n,g j
  rw [←hn]
  exact (sum_range_add g 19 (Fintype.card V)).symm

end MO316985.DoubleRound
end

/- TriangleThree -/
section
namespace MO316985.DoubleRound
open Matrix Finset SymmetricUnitarySquares SymmetricUnitaryGoal

def incl3 (i : Fin 3) : Fin 19 := ⟨i.val,by omega⟩
def rank3 (i j : Fin 3) : Fin 3 := ⟨(i.val+j.val)%3,Nat.mod_lt _ (by decide)⟩
noncomputable def raw3 (s : Bool) : Matrix (Fin 3) (Fin 3) ℂ := fun i j => raw19 s (incl3 i) (incl3 j)

private theorem rows3 : ∀ s i j, (∑ h,term (code s (incl3 i) (incl3 h)) (code s (incl3 j) (incl3 h)))=
    (if i=j then (L:Coeff)^2 else 0) := by decide +kernel
private theorem ranks3 : ∀ s t (r : Fin 3), (∑ p : Fin 3 × Fin 3, if rank3 p.1 p.2=r then
    term (code s (incl3 p.1) (incl3 p.2)) (code t (incl3 p.1) (incl3 p.2)) else 0)=
    (if s=t then (L:Coeff)^2 else 0) := by decide +kernel

private theorem sym3 (s : Bool) : (raw3 s).IsSymm :=
  (rawSym s).submatrix incl3
private theorem unit3 (s : Bool) : raw3 s ∈ unitaryGroup (Fin 3) ℂ := by
  rw [mem_unitaryGroup_iff,star_eq_conjTranspose]
  ext i j
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,raw3,rawDot,←sum_div,←map_sum,rows3,one_apply]
  split_ifs <;> simp only [evSquare,map_zero] <;> norm_num

private theorem fiber3 (s t : Bool) (r : Fin 3) :
    (∑ p : Fin 3 × Fin 3, if rank3 p.1 p.2=r then raw3 s p.1 p.2*star (raw3 t p.1 p.2) else 0)=
    if s=t then 1 else 0 := by
  have eq (p : Fin 3 × Fin 3) : (if rank3 p.1 p.2=r then raw3 s p.1 p.2*star (raw3 t p.1 p.2) else 0)=
      ev (if rank3 p.1 p.2=r then term (code s (incl3 p.1) (incl3 p.2)) (code t (incl3 p.1) (incl3 p.2)) else 0)/(L:ℂ)^2 := by
    by_cases h:rank3 p.1 p.2=r
    · simpa only [if_pos h,raw3] using rawDot s t (incl3 p.1) (incl3 p.2) (incl3 p.1) (incl3 p.2)
    · simp [h]
  simp_rw [eq]
  rw [←sum_div,←map_sum,ranks3]
  split_ifs <;> simp only [evSquare,map_zero] <;> norm_num

private theorem addRank (m n : ℕ) (hn : 3*m=n) (i j : Fin 3) :
    ((m*(rank3 i j).val:ℕ):ZMod n)=((m*i.val:ℕ):ZMod n)+((m*j.val:ℕ):ZMod n) := by
  let d := i.val+j.val
  have e : m*d=m*(d%3)+(3*m)*(d/3) := by
    calc m*d=m*(d%3+3*(d/3)) := by rw [Nat.mod_add_div]
         _ = _ := by ring
  have z : ((3*m:ℕ):ZMod n)=0 := by rw [hn,ZMod.natCast_self]
  have eq := congrArg (fun k : ℕ => (k:ZMod n)) e
  simp only [Nat.cast_add,Nat.cast_mul] at eq z ⊢
  rw [z,zero_mul,add_zero] at eq
  change (m:ZMod n)*((d%3:ℕ):ZMod n)=_
  rw [←eq]
  simp [d,mul_add]

noncomputable def core3 (m n : ℕ) [NeZero n] (hn : 3*m=n) : Core 3 n (fun _ _ => True) := by
  let v (χ : AddChar (ZMod n) ℂ) (r : Fin 3) := χ ((m*r.val:ℕ):ZMod n)
  let A (s : Bool) (χ : AddChar (ZMod n) ℂ) := weighted (raw3 s) rank3 (v χ)
  have phase (s : Bool) (χ : AddChar (ZMod n) ℂ) : A s χ=
      MO316985Characters.phaseMatrix (raw3 s) (fun i => ((m*i.val:ℕ):ZMod n)) χ := by
    ext i j
    exact congrArg (fun z : ZMod n => raw3 s i j * χ z) (addRank m n hn i j)
  have both (s : Bool) (χ : AddChar (ZMod n) ℂ) :
      (A s χ).IsSymm ∧ A s χ ∈ unitaryGroup (Fin 3) ℂ := by
    rw [phase]
    exact MO316985Characters.phasePreserves _ _ χ (sym3 s) (unit3 s)
  refine {ranks:=fun j => m*j, M:=A,unit:=fun s χ => (both s χ).2,
          sym:=fun s χ => (both s χ).1,support:=fun _ _ _ _ _ => True.intro,gram:=?_}
  intro s t χ ψ
  rw [←Fin.sum_univ_eq_sum_range (fun j => χ ((m*j:ℕ):ZMod n)*star (ψ ((m*j:ℕ):ZMod n)))]
  exact weightedGram _ _ rank3 (v χ) (v ψ) _ (fiber3 s t)

end MO316985.DoubleRound
end

/- NativePacket -/
section
namespace MO316985.DoubleRound
open Finset SymmetricUnitarySquares SymmetricUnitaryGoal

def gaps (u x : ℕ) : ℕ :=
  if x < 4*u then 1+x else if x < 8*u then 2+x else 3+x

theorem gapsWarp (u : ℕ) : Warp (12*u) (gaps u) := by
  intro a d ha hm hd
  unfold gaps
  split_ifs <;> omega

private theorem threeRuns (m : ℕ) (g : ℕ → ℂ) :
    ∑ j ∈ range (3*m),g j = (∑ j ∈ range m,g j) +
      (∑ j ∈ range m,g (m+j)) + (∑ j ∈ range m,g (2*m+j)) := by
  rw [show 3*m=(m+m)+m by omega,sum_range_add g (m+m) m,sum_range_add g m m,two_mul]

private theorem oneRun (L t : ℕ) (g : ℕ → ℂ) :
    (∑ j ∈ range (L+1),g (t+j))=g t+∑ j ∈ range L,g (t+1+j) := by
  rw [sum_range_succ' (fun j => g (t+j))]
  simp only [Nat.add_zero]
  rw [add_comm (∑ j ∈ range L,_)]
  congr 1
  apply sum_congr rfl
  intro x _
  congr 1
  omega

theorem gapsPartition (u : ℕ) (g : ℕ → ℂ) :
    (∑ j ∈ range 3,g ((4*u+1)*j))+(∑ j ∈ range (12*u),g (gaps u j))=
    ∑ j ∈ range (3+12*u),g j := by
  let L := 4*u
  have a : (∑ j ∈ range L,g (gaps u j))=∑ j ∈ range L,g (1+j) := by
    apply sum_congr rfl; intro j hj; exact congrArg g (if_pos (mem_range.mp hj))
  have b : (∑ j ∈ range L,g (gaps u (L+j)))=∑ j ∈ range L,g (L+2+j) := by
    apply sum_congr rfl; intro j hj; have z := mem_range.mp hj
    unfold gaps
    split_ifs <;> congr 1 <;> dsimp [L] at * <;> omega
  have c : (∑ j ∈ range L,g (gaps u (2*L+j)))=∑ j ∈ range L,g (2*L+3+j) := by
    apply sum_congr rfl; intro j hj; have z := mem_range.mp hj
    unfold gaps
    split_ifs <;> congr 1 <;> dsimp [L] at * <;> omega
  rw [show 12*u=3*L by dsimp [L]; omega,threeRuns L (fun j => g (gaps u j)),a,b,c]
  rw [show 3+3*L=3*(L+1) by omega,threeRuns (L+1) g]
  have w0 := oneRun L 0 g
  simp only [Nat.zero_add] at w0
  rw [w0,oneRun L (L+1),oneRun L (2*(L+1))]
  simp only [show (3:ℕ)=2+1 by rfl,sum_range_succ,sum_range_zero,Nat.mul_zero,Nat.mul_one,
    zero_add,Nat.reduceAdd]
  dsimp [L]
  ring_nf

theorem nativePacket {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (u n : ℕ) [NeZero n] (hn : 3+12*u=n) (hv : Fintype.card V=12*u) (e : Fin 3 ⊕ V ≃ W)
    (allowed : W → W → Prop) (B : Bool → V → V → Prop) (good : ∀ s, Simple (B s))
    (separate : ∀ x y, B false x y → ¬ B true x y)
    (starter : ∀ x y : Fin 3, allowed (e (.inl x)) (e (.inl y)))
    (extra : ∀ s x y, B s x y → allowed (e (.inr x)) (e (.inr y))) :
    ∃ P : Packet W (Bool × AddChar (ZMod n) ℂ), P.allowed=allowed := by
  refine glue (core3 (4*u+1) n (by omega)) (gaps u) (hv ▸ gapsWarp u) ?_ e allowed B good separate
    (fun x y _ => starter x y) extra
  intro g
  change (∑ j ∈ range 3,g ((4*u+1)*j)) + (∑ j ∈ range (Fintype.card V),g (gaps u j)) = _
  rw [hv,←hn]
  exact gapsPartition u g

end MO316985.DoubleRound
end

/- ThreeMatrices -/
section
namespace SymmetricUnitaryPairs
open SymmetricUnitarySquares SymmetricUnitaryGoal MO316985Transport MO316985.DoubleRound Matrix

theorem splitPacket {W : Type} [Fintype W] [DecidableEq W] (n : ℕ) [NeZero n] (card : Fintype.card W=n)
    {R : W → W → Prop} (h : Split R) : ∃ P : Packet W (Bool × AddChar (ZMod n) ℂ), P.allowed=R := by
  classical
  obtain ⟨H,hs,hd,hi⟩ := h
  choose P hp using (fun b => simplePacket n card (hs b))
  let mat (i : Bool × AddChar (ZMod n) ℂ) := (P i.1).M i.2
  have supp (s : Bool) (a : AddChar (ZMod n) ℂ) (x y : W) (h : mat (s,a) x y≠0) : H s x y := by
    rw [←hp s]
    exact (P s).support a x y h
  refine ⟨{
    M := mat
    allowed := R
    support := fun i x y h => hi _ _ _ (supp i.1 i.2 _ _ h)
    unit := fun i => (P i.1).unit i.2
    symm := fun i => (P i.1).symm i.2
    orth := ?_ },rfl⟩
  rintro ⟨s,a⟩ ⟨t,b⟩ ne
  by_cases eq : s=t
  · subst t
    exact (P s).orth a b (fun h => ne (congrArg (fun x => (s,x)) h))
  · apply gramDisjoint
    intro x y
    by_cases z : mat (s,a) x y=0
    · exact Or.inl z
    · right; by_contra nz
      have h := supp _ _ _ _ z
      have h' := supp _ _ _ _ nz
      cases s <;> cases t <;> first | contradiction | exact hd x y h h' | exact hd x y h' h

def starterIndex : Fin 3 ⊕ (Fin 8 × Fin 2) ≃ Fin 19 :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.prodComm _ _).trans finProdFinEquiv)).trans finSumFinEquiv

def coreShape : Fin 3 ⊕ (Fin 8 × Fin 2) → Fin 3 ⊕ (Fin 8 × Fin 2) → Prop
  | .inl _,.inl _ => True
  | .inr (a,s),.inr (b,t) => s=t ∧ grid a b
  | _,_ => False

instance (x y) : Decidable (coreShape x y) := by
  rcases x with i|⟨i,s⟩ <;> rcases y with j|⟨j,t⟩ <;> dsimp [coreShape] <;> infer_instance

theorem indexedShape : ∀ x y, shape19 (starterIndex x) (starterIndex y) → coreShape x y := by decide +kernel

theorem fullRound {W : Type} [Fintype W] [DecidableEq W] (n : ℕ) [NeZero n] (card : Fintype.card W=n)
    {R : W → W → Prop} (r : Round 2 R) : ∃ P : Packet W (Bool × AddChar (ZMod n) ℂ), P.allowed=R := by
  classical
  rcases r with h|⟨a,tri,ht,b,tiles,hg,H,hs,hd,hi⟩
  · exact splitPacket n card h
  let f := (Equiv.sumCongr starterIndex.symm (Equiv.refl (Fin b))).trans
    ((Equiv.sumAssoc _ _ _).trans ((Equiv.sumCongr (Equiv.refl (Fin 3)) tiles).trans tri))
  have hn : 19+Fintype.card (Fin b)=n := by simpa only [Fintype.card_sum,Fintype.card_fin] using (Fintype.card_congr f).trans card
  apply doublePacket n hn f R H hs hd _ hi
  intro x y h
  obtain ⟨x,rfl⟩ := starterIndex.surjective x
  obtain ⟨y,rfl⟩ := starterIndex.surjective y
  have h' := indexedShape x y h
  simp only [f,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inl,Equiv.symm_apply_apply]
  rcases x with i|⟨a,s⟩ <;> rcases y with j|⟨b,t⟩
  · exact ht i j
  · exact h'.elim
  · exact h'.elim
  · obtain ⟨rfl,hg'⟩ := h'
    exact hg _ _ _ hg'

theorem thirdsRound {W : Type} [Fintype W] [DecidableEq W] (u n : ℕ) [NeZero n]
    (hn : 3+12*u=n) (card : Fintype.card W=n) {R : W → W → Prop} (r : Round 0 R) :
    ∃ P : Packet W (Bool × AddChar (ZMod n) ℂ), P.allowed=R := by
  rcases r with h|⟨a,e,tri,rest⟩
  · exact splitPacket n card h
  · obtain ⟨B,good,sep,inc⟩ := forgetGrids rest
    have card' := (Fintype.card_congr e).trans card
    simp only [Fintype.card_sum,Fintype.card_fin] at card'
    exact nativePacket u n hn (by rw [Fintype.card_fin]; omega) e R B good sep tri inc

theorem coreBasis {V : Type} [Fintype V] {q k} (C : ThreeCore V q k) (enough : q≤k)
    (n : ℕ) (hn : 3+4*Fintype.card V=n)
    (solve : ∀ [DecidableEq (Points3 V)] [NeZero n] {R : Points3 V → Points3 V → Prop},
      Fintype.card (Points3 V)=n → Round q R → ∃ P : Packet (Points3 V) (Bool × AddChar (ZMod n) ℂ), P.allowed=R) : At n := by
  classical
  have big : 0<n := by omega
  letI : NeZero n := ⟨Nat.ne_of_gt big⟩
  letI : Fintype (AddChar (ZMod n) ℂ) := Fintype.ofFinite _
  have card : Fintype.card (Points3 V)=n := by simpa [Points3,Fintype.card_prod,Nat.mul_comm] using hn
  choose P hp using fun r => solve card (C.complete enough r)
  apply ofPackets n big card P
  · simp only [Finset.sum_const,Finset.card_univ,Fintype.card_option,Fintype.card_prod,Fintype.card_bool,
      AddChar.card_eq,ZMod.card,smul_eq_mul,Nat.choose_two_right,Nat.add_sub_cancel]
    have eq : (n+1)*n = ((Fintype.card V+1)*(2*n))*2 := by rw [←hn]; ring
    rw [eq,Nat.mul_div_cancel _ (by decide)]
  · intro r s ne x y hr hs
    rw [hp] at hr hs
    exact ne (hr.symm.trans hs)

theorem strongBasis {V : Type} [Fintype V] {k : ℕ} (C : ThreeCore V 2 k) (h : 2≤k) :
    At (3+4*Fintype.card V) := by
  apply coreBasis C h _ rfl
  intro _ _ R card r
  exact fullRound _ card r
theorem thirdsBasis {V : Type} [Fintype V] {k : ℕ} (C : ThreeCore V 0 k) (u : ℕ)
    (h : Fintype.card V = 3*u) : At (3+12*u) := by
  apply coreBasis C (Nat.zero_le _) _ (by omega)
  intro _ _ R card r
  exact thirdsRound u _ rfl card r

end SymmetricUnitaryPairs
end

/- ThreeOrders -/
section
namespace SymmetricUnitaryPairs
open Finite SymmetricUnitaryGoal

theorem nine : Have 9 2 0 :=
  fourSmall 2 3 3 0 0 threeByThree core3 core3 (by decide) (by decide)

theorem sixteen : Have 16 2 2 :=
  lowerHave (fourMixed 1 2 2 1 1 core4 core4 (by decide) (by decide) (by decide)) (by decide) (by decide)

theorem twenty : Have 20 2 2 :=
  lowerHave (fourMixed 2 2 0 1 0 core4 emptyThree (by decide) (by decide) (by decide)) (by decide) (by decide)

theorem twentyEight : Have 28 2 2 :=
  lowerHave (fourMixed 3 2 0 1 0 core4 emptyThree (by decide) (by decide) (by decide)) (by decide) (by decide)

theorem oddSix (m e b : ℕ) (hm : 1 ≤ m) (D : Have (2*e) 0 b) (he : e≤6*m) :
    Have ((2*m+1)*6+2*e) 2 2 := by
  apply lowerHave (fourMixed m 3 e 2 b core6 D he (by omega) (by omega)) (by decide)
  omega

theorem shortSix (t e b : ℕ) (ht : 3≤t) (F : Nonempty (SymmetricUnitaryDesign.SmallFrames.Frames t 6 (2*e)))
    (D : Have (2*e) 0 b) : Have (t*6+2*e) 2 2 := by
  apply lowerHave (fourSmall t 6 (2*e) 2 b F core6 D (by omega) (by omega)) (by decide)
  omega

theorem buildSix (t e b : ℕ) (ht : 3≤t) (he : e=2 ∨ e=4) (D : Have (2*e) 0 b) :
    Have (t*6+2*e) 2 2 := by
  by_cases odd : t%2=1
  · convert oddSix ((t-1)/2) e b (by omega) D (by omega) using 1 <;> omega
  by_cases four : t=4
  · subst t
    rcases he with rfl|rfl
    · exact shortSix 4 2 b ht SymmetricUnitaryDesign.SmallFrames.frame4_6_4 D
    · exact shortSix 4 4 b ht SymmetricUnitaryDesign.SmallFrames.frame4_6_8 D
  by_cases six : t=6
  · subst t
    rcases he with rfl|rfl
    · exact shortSix 6 2 b ht SymmetricUnitaryDesign.SmallFrames.frame6_6_4 D
    · exact shortSix 6 4 b ht SymmetricUnitaryDesign.SmallFrames.frame6_6_8 D
  by_cases last : t=8 ∧ e=4
  · obtain ⟨rfl,rfl⟩ := last
    exact shortSix 8 4 b ht SymmetricUnitaryDesign.SmallFrames.frame8_6_8 D
  have inner : Have (2*(9+e)) 0 2 := by
    convert lowerHave (oddSix 1 e b (by decide) D (by omega)) (a:=0) (b:=2) (by decide) (by decide) using 1 <;> omega
  convert oddSix ((t-4)/2) (9+e) 2 (by omega) inner (by omega) using 1 <;> omega

theorem sixFamilies (t h : ℕ) (ht : 3≤t) (hh : h=4 ∨ h=8) : Have (6*t+h) 2 2 := by
  rcases hh with rfl|rfl
  · simpa only [Nat.mul_comm 6 t] using buildSix t 2 1 ht (Or.inl rfl) core4
  · simpa only [Nat.mul_comm 6 t] using buildSix t 4 0 ht (Or.inr rfl) core8

theorem exception (e : ℕ) (h : e∈([16,20,22,26,28,32] : List ℕ)) : Have e 2 2 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact sixteen
  · exact twenty
  · exact sixFamilies 3 4 (by decide) (Or.inl rfl)
  · exact sixFamilies 3 8 (by decide) (Or.inr rfl)
  · exact twentyEight
  · exact sixFamilies 4 8 (by decide) (Or.inr rfl)

theorem nineFamilies (u e : ℕ) (odd : u%2=1) (h : e∈([16,20,22,26,28,32] : List ℕ))
    (bound : e≤9*(u-1)) : Have (9*u+e) 2 2 := by
  have H := twoMixed ((u-1)/2) 9 e 2 0 2 nine (exception e h) (by omega)
  convert H using 1 <;> omega

theorem threeFamilies (u : ℕ) : ∃ k, Have (3*u) 0 k := by
  by_cases z : u=0
  · subst u; exact ⟨0,emptyThree⟩
  by_cases one : u=1
  · subst u; exact ⟨0,core3⟩
  by_cases two : u=2
  · subst u; exact ⟨2,core6⟩
  by_cases odd : u%2=1
  · refine ⟨0,?_⟩
    convert twoMixed ((u-1)/2) 3 0 0 0 0 core3 emptyThree (by omega) using 1 <;> omega
  · refine ⟨0,?_⟩
    convert twoMixed ((u-2)/2) 3 3 0 0 0 core3 core3 (by omega) using 1 <;> omega

theorem fromStrong {g} (H : Have g 2 2) : At (3+4*g) := by
  simpa only [Fintype.card_fin] using strongBasis H.some (by decide)

theorem threeTwelve (u : ℕ) : At (3+12*u) := by
  obtain ⟨k,c⟩ := threeFamilies u
  exact thirdsBasis c.some u (Fintype.card_fin _)

end SymmetricUnitaryPairs
end

/- OrderCoverage -/
section
namespace SymmetricUnitaryCoverage

/-- The remaining finite dimensions after the explicit design constructions. -/
def small : List ℕ := [7, 11, 19, 23, 31, 35, 43, 47, 55, 59, 71, 79, 95, 103, 119, 127, 143, 151, 167, 191, 199, 215, 223, 239]

def exceptionalGroups : List ℕ := [16, 20, 22, 26, 28, 32]

private theorem odd1 (m : ℕ) (hr : m % 18 = 1) :
    3 + 4 * m ∈ small ∨ ∃ u, 3 ≤ u ∧ 28 ≤ 9 * (u - 1) ∧ m = 9 * u + 28 := by
  by_cases hmin : m < 73
  · left
    simp [small]
    omega
  · right
    exact ⟨5 + 2 * ((m - 73) / 18), by omega, by omega, by omega⟩

private theorem odd5 (m : ℕ) (hr : m % 18 = 5) :
    3 + 4 * m ∈ small ∨ ∃ u, 3 ≤ u ∧ 32 ≤ 9 * (u - 1) ∧ m = 9 * u + 32 := by
  by_cases hmin : m < 77
  · left
    simp [small]
    omega
  · right
    exact ⟨5 + 2 * ((m - 77) / 18), by omega, by omega, by omega⟩

private theorem odd7 (m : ℕ) (hr : m % 18 = 7) :
    3 + 4 * m ∈ small ∨ ∃ u, 3 ≤ u ∧ 16 ≤ 9 * (u - 1) ∧ m = 9 * u + 16 := by
  by_cases hmin : m < 43
  · left
    simp [small]
    omega
  · right
    exact ⟨3 + 2 * ((m - 43) / 18), by omega, by omega, by omega⟩

private theorem odd11 (m : ℕ) (hr : m % 18 = 11) :
    3 + 4 * m ∈ small ∨ ∃ u, 3 ≤ u ∧ 20 ≤ 9 * (u - 1) ∧ m = 9 * u + 20 := by
  by_cases hmin : m < 65
  · left
    simp [small]
    omega
  · right
    exact ⟨5 + 2 * ((m - 65) / 18), by omega, by omega, by omega⟩

private theorem odd13 (m : ℕ) (hr : m % 18 = 13) :
    3 + 4 * m ∈ small ∨ ∃ u, 3 ≤ u ∧ 22 ≤ 9 * (u - 1) ∧ m = 9 * u + 22 := by
  by_cases hmin : m < 67
  · left
    simp [small]
    omega
  · right
    exact ⟨5 + 2 * ((m - 67) / 18), by omega, by omega, by omega⟩

private theorem odd17 (m : ℕ) (hr : m % 18 = 17) :
    3 + 4 * m ∈ small ∨ ∃ u, 3 ≤ u ∧ 26 ≤ 9 * (u - 1) ∧ m = 9 * u + 26 := by
  by_cases hmin : m < 71
  · left
    simp [small]
    omega
  · right
    exact ⟨5 + 2 * ((m - 71) / 18), by omega, by omega, by omega⟩

/-- This is the arithmetic implication. The hypotheses are the matrix/design results. -/
theorem cover (B : ℕ → Prop)
    (evenOrder : ∀ n, 0 < n → n % 2 = 0 → B n)
    (oneModFour : ∀ n, n % 4 = 1 → B n)
    (threeModTwelve : ∀ m, B (3 + 12 * m))
    (finiteOrders : ∀ n ∈ small, B n)
    (sixRegular : ∀ t h : ℕ, 3 ≤ t → (h = 4 ∨ h = 8) → B (3 + 4 * (6 * t + h)))
    (shortEven : B 67 ∧ B 83)
    (nineRegular : ∀ u e : ℕ, e ∈ exceptionalGroups → u % 2 = 1 → 3 ≤ u → e ≤ 9 * (u - 1) →
      B (3 + 4 * (9 * u + e)))
    (n : ℕ) (hnpos : 0 < n) : B n := by
  by_cases he : n % 2 = 0
  · exact evenOrder n hnpos he
  by_cases h1 : n % 4 = 1
  · exact oneModFour n h1
  let m := n / 4
  have hn : n = 3 + 4 * m := by dsimp [m]; omega
  rw [hn]
  by_cases h3 : m % 3 = 0
  · convert threeModTwelve (m / 3) using 1 <;> omega
  by_cases hEven : m % 2 = 0
  · have hr : m % 6 = 4 ∨ m % 6 = 2 := by omega
    rcases hr with h | h
    · by_cases ht : 22 ≤ m
      · convert sixRegular ((m - 4) / 6) 4 (by omega) (Or.inl rfl) using 1 <;> omega
      · by_cases h16 : m = 16
        · simpa [h16] using shortEven.1
        · apply finiteOrders
          simp [small]
          omega
    · by_cases ht : 26 ≤ m
      · convert sixRegular ((m - 8) / 6) 8 (by omega) (Or.inr rfl) using 1 <;> omega
      · by_cases h20 : m = 20
        · simpa [h20] using shortEven.2
        · apply finiteOrders
          simp [small]
          omega
  have useGroup (e : ℕ) (he' : e ∈ exceptionalGroups)
      (h : 3 + 4 * m ∈ small ∨ ∃ u, 3 ≤ u ∧ e ≤ 9 * (u - 1) ∧ m = 9 * u + e) :
      B (3 + 4 * m) := by
    rcases h with hsmall | ⟨u, hu, hb, hm⟩
    · exact finiteOrders _ hsmall
    · rw [hm]
      apply nineRegular u e he' _ hu hb
      simp [exceptionalGroups] at he'
      omega
  have hr : m % 18 = 1 ∨ m % 18 = 5 ∨ m % 18 = 7 ∨
      m % 18 = 11 ∨ m % 18 = 13 ∨ m % 18 = 17 := by omega
  rcases hr with h | h | h | h | h | h
  · exact useGroup 28 (by decide) (odd1 m h)
  · exact useGroup 32 (by decide) (odd5 m h)
  · exact useGroup 16 (by decide) (odd7 m h)
  · exact useGroup 20 (by decide) (odd11 m h)
  · exact useGroup 22 (by decide) (odd13 m h)
  · exact useGroup 26 (by decide) (odd17 m h)

end SymmetricUnitaryCoverage
end

/- Cyclo24 -/
section
namespace MO316985.HollowFive
open Matrix ComplexConjugate
open scoped BigOperators

private noncomputable abbrev χ := (ZMod.stdAddChar : AddChar (ZMod 24) ℂ)
private noncomputable def z : ℂ := χ 1
private theorem atNat (d : ℕ) : χ (d:ZMod 24)=z^d := by
  simpa [z,nsmul_eq_mul] using χ.map_nsmul_eq_pow d (1:ZMod 24)

private theorem phi : z^8=z^4-1 := by
  have pp : z^24=1 := by rw [← atNat]; exact χ.map_zero_eq_one
  have ne12 : z^12≠1 := by
    rw [← atNat,← χ.map_zero_eq_one]; exact ZMod.injective_stdAddChar.ne (by decide)
  have ne8 : z^8≠1 := by
    rw [← atNat,← χ.map_zero_eq_one]; exact ZMod.injective_stdAddChar.ne (by decide)
  have h12 : z^12+1=0 := (mul_eq_zero.mp (show (z^12-1)*(z^12+1)=0 by linear_combination pp)).resolve_left
    (sub_ne_zero.mpr ne12)
  have hn : z^4+1≠0 := by
    intro e; apply ne8; linear_combination (z^4-1)*e
  have he := (mul_eq_zero.mp (show (z^8-z^4+1)*(z^4+1)=0 by linear_combination h12)).resolve_right hn
  linear_combination he

def coeff (k : ℕ) (j : Fin 8) : ℤ :=
  if k<8 then if j.val=k then 1 else 0 else coeff (k-4) j-coeff (k-8) j
termination_by k
decreasing_by all_goals omega

private noncomputable def ev (v : Fin 8 → ℤ) : ℂ := ∑ j, (v j:ℂ)*z^j.val
private theorem evCoeff (k : ℕ) : ev (coeff k)=z^k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases sm : k<8
    · let q : Fin 8 := ⟨k,sm⟩
      have hc (j:Fin 8) : coeff k j=if j=q then 1 else 0 := by rw [coeff,if_pos sm]; simp [Fin.ext_iff,q]
      simp [ev,hc,q,ite_mul]
    · have hc (j:Fin 8) : coeff k j=coeff (k-4) j-coeff (k-8) j := by rw [coeff,if_neg sm]
      have e : ev (coeff k)=ev (coeff (k-4))-ev (coeff (k-8)) := by
        simp [ev,hc,sub_mul,Finset.sum_sub_distrib]
      rw [e,ih _ (by omega),ih _ (by omega)]
      calc
        _ = (z^4-1)*z^(k-8) := by rw [sub_mul,one_mul,←pow_add,show 4+(k-8)=k-4 by omega]
        _ = z^k := by rw [← phi,← pow_add,show 8+(k-8)=k by omega]

def prodCoeff (a b : ℕ) (j : Fin 8) : ℤ :=
  if a<24 ∧ b<24 then coeff ((a+24-b)%24) j else 0
noncomputable def pulse (a : ℕ) : ℂ := if a<24 then χ (a:ZMod 24)/2 else 0

private theorem product (a b : ℕ) : pulse a*conj (pulse b)=ev (prodCoeff a b)/4 := by
  by_cases ha:a<24 <;> by_cases hb:b<24
  · have hc : (((a+24-b)%24 : ℕ):ZMod 24)=(a:ZMod 24)-b := by
      rw [ZMod.natCast_mod,Nat.cast_sub (by omega),Nat.cast_add,show ((24:ℕ):ZMod 24)=0 by decide,add_zero]
    have e : prodCoeff a b=coeff ((a+24-b)%24) := by funext j; simp [prodCoeff,ha,hb]
    rw [e,evCoeff,← atNat,hc]
    simp only [pulse,if_pos ha,if_pos hb,map_div₀,map_ofNat,AddChar.map_sub_eq_div]
    rw [← AddChar.inv_apply_eq_conj]
    ring
  all_goals simp [pulse,prodCoeff,ha,hb,ev]

private theorem evSum {E : Type*} [Fintype E] (v : E → Fin 8 → ℤ) :
    (∑ e, ev (v e))=ev (fun j => ∑ e, v e j) := by
  simp only [ev,Int.cast_sum,Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Each integer comparison checks the coefficient of one of 1,z,...,z⁷ at a primitive 24th root. -/
theorem exactDot {E : Type*} [Fintype E] (a b : E → ℕ) (v : ℤ)
    (h : ∀ j:Fin 8, (∑ e,prodCoeff (a e) (b e) j) = if j=0 then v else 0) :
    (∑ e,pulse (a e)*conj (pulse (b e)))=(v:ℂ)/4 := by
  simp_rw [product,← Finset.sum_div]
  rw [evSum]
  simp [ev,h,ite_mul]

end MO316985.HollowFive
end

/- HollowTile -/
section
namespace MO316985.HollowFive
open Matrix ComplexConjugate
open scoped BigOperators

def rankVal {m : ℕ} [NeZero m] (label : Fin m → ℕ) (x y : Fin m) : Fin m :=
  ⟨(label x+label y)%m,Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne _))⟩

structure Tile (m : ℕ) [NeZero m] where
  code : Bool → Fin m → Fin m → ℕ
  label : Fin m → ℕ
  bound : ∀ s x y, code s x y < 24 → label x + label y < m
  sym : ∀ s x y, code s x y=code s y x
  rows : ∀ s x y e, (∑ j, prodCoeff (code s x j) (code s y j) e)=
    if e=0 then if x=y then 4 else 0 else 0
  ranks : ∀ s t r e, (∑ p : Fin m × Fin m,
    prodCoeff (if rankVal label p.1 p.2=r then code s p.1 p.2 else 24) (code t p.1 p.2) e)=
    if e=0 then if s=t then 4 else 0 else 0

namespace Tile
variable {m : ℕ} [NeZero m]

noncomputable def raw (L : Tile m) (s : Bool) : Matrix (Fin m) (Fin m) ℂ := fun x y => pulse (L.code s x y)
noncomputable def phased (L : Tile m) (s : Bool) (T : ℕ) (v : ℕ → ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  fun x y => L.raw s x y * v (T+(rankVal L.label x y).val)

theorem rawSym (L : Tile m) (s : Bool) : (L.raw s).IsSymm := by
  ext x y; exact congrArg pulse (L.sym s y x)

theorem rawUnit (L : Tile m) (s : Bool) : L.raw s ∈ unitaryGroup (Fin m) ℂ := by
  rw [mem_unitaryGroup_iff,star_eq_conjTranspose]
  ext a b
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,one_apply,raw]
  have h := exactDot (L.code s a) (L.code s b) (if a=b then 4 else 0) (L.rows s a b)
  by_cases e:a=b <;> norm_num [e] at h ⊢ <;> exact h

theorem phasedSym (L : Tile m) (s : Bool) (T : ℕ) (v : ℕ → ℂ) : (L.phased s T v).IsSymm := by
  ext x y
  change L.raw s y x * _ = L.raw s x y * _
  rw [(rawSym L s).apply]
  congr 2
  simp [rankVal,add_comm]

theorem phasedUnit (L : Tile m) (s : Bool) (T : ℕ) (n : ℕ) [NeZero n] (χ : AddChar (ZMod n) ℂ) :
    L.phased s T (fun a => χ (a:ZMod n)) ∈ unitaryGroup (Fin m) ℂ := by
  let M := MO316985Characters.phaseMatrix (L.raw s) (fun x => (L.label x:ZMod n)) χ
  have hM := (MO316985Characters.phasePreserves (L.raw s) (fun x => (L.label x:ZMod n)) χ
    (L.rawSym s) (L.rawUnit s)).2
  have eq : L.phased s T (fun a => χ (a:ZMod n))=χ (T:ZMod n) • M := by
    ext i j
    by_cases h : L.code s i j<24
    · simp [phased,rankVal,Nat.mod_eq_of_lt (L.bound s i j h),M,MO316985Characters.phaseMatrix,
        AddChar.map_add_eq_mul,mul_comm,mul_left_comm]
    · simp [phased,raw,pulse,h,M,MO316985Characters.phaseMatrix]
  rw [eq]
  exact SymmetricUnitarySquares.scaleUnit M hM _ (SymmetricUnitarySquares.charStar χ _)

private theorem fiber (L : Tile m) (s t : Bool) (r : Fin m) :
    (∑ p : Fin m × Fin m, if rankVal L.label p.1 p.2=r then L.raw s p.1 p.2 * conj (L.raw t p.1 p.2) else 0)=
      if s=t then 1 else 0 := by
  let a (p : Fin m × Fin m) := if rankVal L.label p.1 p.2=r then L.code s p.1 p.2 else 24
  let b (p : Fin m × Fin m) := L.code t p.1 p.2
  have pt (p : Fin m × Fin m) : (if rankVal L.label p.1 p.2=r then L.raw s p.1 p.2 * conj (L.raw t p.1 p.2) else 0) =
      pulse (a p)*conj (pulse (b p)) := by
    by_cases h : rankVal L.label p.1 p.2=r <;> simp [a,b,raw,h,pulse]
  simp_rw [pt]
  rw [exactDot a b (if s=t then 4 else 0) (L.ranks s t r)]
  by_cases e:s=t <;> norm_num [e]

theorem gram (L : Tile m) (s t : Bool) (v w : ℕ → ℂ) (T : ℕ) :
    (L.phased s T v*(L.phased t T w)ᴴ).trace =
      (if s=t then (1:ℂ) else 0) * (∑ r : Fin m, v (T+r.val) * conj (w (T+r.val))) := by
  let a (p : Fin m × Fin m) := L.raw s p.1 p.2 * conj (L.raw t p.1 p.2)
  let b (r : Fin m) := v (T+r.val)*conj (w (T+r.val))
  let k (p : Fin m × Fin m) := rankVal L.label p.1 p.2
  have tr : (L.phased s T v*(L.phased t T w)ᴴ).trace = ∑ p,a p*b (k p) := by
    rw [Fintype.sum_prod_type]
    simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,phased,map_mul,a,b,k]
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
  rw [tr]
  calc
    _ = ∑ r, ∑ p, if k p=r then a p*b r else 0 := by rw [Finset.sum_comm]; simp
    _ = ∑ r, (∑ p, if k p=r then a p else 0)*b r := by simp [Finset.sum_mul,ite_mul]
    _ = _ := by simp_rw [show ∀ r,(∑ p, if k p=r then a p else 0) = if s=t then (1:ℂ) else 0 from L.fiber s t]
                rw [Finset.mul_sum]

end Tile
end MO316985.HollowFive
end

/- HollowTables -/
section
namespace MO316985.HollowFive
private def starter0 : List (List ℕ) := [[24, 0, 0, 0, 0, 24, 24, 24, 24, 24, 24, 24, 24],
  [0, 24, 0, 8, 16, 24, 24, 24, 24, 24, 24, 24, 24],
  [0, 0, 24, 16, 8, 24, 24, 24, 24, 24, 24, 24, 24],
  [0, 8, 16, 24, 0, 24, 24, 24, 24, 24, 24, 24, 24],
  [0, 16, 8, 0, 24, 24, 24, 24, 24, 24, 24, 24, 24],
  [24, 24, 24, 24, 24, 24, 24, 24, 24, 0, 0, 0, 0],
  [24, 24, 24, 24, 24, 24, 24, 24, 24, 0, 12, 9, 21],
  [24, 24, 24, 24, 24, 24, 24, 24, 24, 0, 0, 12, 12],
  [24, 24, 24, 24, 24, 24, 24, 24, 24, 0, 12, 21, 9],
  [24, 24, 24, 24, 24, 0, 0, 0, 0, 24, 24, 24, 24],
  [24, 24, 24, 24, 24, 0, 12, 0, 12, 24, 24, 24, 24],
  [24, 24, 24, 24, 24, 0, 9, 12, 21, 24, 24, 24, 24],
  [24, 24, 24, 24, 24, 0, 21, 12, 9, 24, 24, 24, 24]]
private def starter1 : List (List ℕ) := [[24, 15, 9, 21, 9, 24, 24, 24, 24, 24, 24, 24, 24],
  [15, 24, 9, 5, 1, 24, 24, 24, 24, 24, 24, 24, 24],
  [9, 9, 24, 7, 11, 24, 24, 24, 24, 24, 24, 24, 24],
  [21, 5, 7, 24, 15, 24, 24, 24, 24, 24, 24, 24, 24],
  [9, 1, 11, 15, 24, 24, 24, 24, 24, 24, 24, 24, 24],
  [24, 24, 24, 24, 24, 24, 24, 24, 24, 15, 21, 12, 12],
  [24, 24, 24, 24, 24, 24, 24, 24, 24, 3, 21, 9, 21],
  [24, 24, 24, 24, 24, 24, 24, 24, 24, 3, 21, 21, 9],
  [24, 24, 24, 24, 24, 24, 24, 24, 24, 3, 9, 12, 12],
  [24, 24, 24, 24, 24, 15, 3, 3, 3, 24, 24, 24, 24],
  [24, 24, 24, 24, 24, 21, 21, 21, 9, 24, 24, 24, 24],
  [24, 24, 24, 24, 24, 12, 9, 21, 12, 24, 24, 24, 24],
  [24, 24, 24, 24, 24, 12, 21, 9, 12, 24, 24, 24, 24]]
private def starterCode (s : Bool) (i j : Fin 13) :=
  (((if s then starter1 else starter0).getD i.val []).getD j.val 24)
private def starterLabel (i : Fin 13) := ([1, 3, 4, 5, 7, 0, 0, 4, 9, 0, 1, 2, 3] : List ℕ).getD i.val 0
def starter : Tile 13 where
  code := starterCode
  label := starterLabel
  bound := by decide +kernel
  sym := by decide +kernel
  rows := by decide +kernel
  ranks := by decide +kernel
private def padding0 : List (List ℕ) := [[24, 24, 24, 24, 0, 0, 0, 0],
  [24, 24, 24, 24, 0, 12, 0, 12],
  [24, 24, 24, 24, 0, 0, 12, 12],
  [24, 24, 24, 24, 0, 12, 12, 0],
  [0, 0, 0, 0, 24, 24, 24, 24],
  [0, 12, 0, 12, 24, 24, 24, 24],
  [0, 0, 12, 12, 24, 24, 24, 24],
  [0, 12, 12, 0, 24, 24, 24, 24]]
private def padding1 : List (List ℕ) := [[24, 24, 24, 24, 0, 0, 0, 0],
  [24, 24, 24, 24, 12, 0, 12, 0],
  [24, 24, 24, 24, 0, 0, 12, 12],
  [24, 24, 24, 24, 12, 0, 0, 12],
  [0, 12, 0, 12, 24, 24, 24, 24],
  [0, 0, 0, 0, 24, 24, 24, 24],
  [0, 12, 12, 0, 24, 24, 24, 24],
  [0, 0, 12, 12, 24, 24, 24, 24]]
private def paddingCode (s : Bool) (i j : Fin 8) :=
  (((if s then padding1 else padding0).getD i.val []).getD j.val 24)
private def paddingLabel (i : Fin 8) := ([0, 0, 4, 4, 0, 1, 2, 3] : List ℕ).getD i.val 0
def padding : Tile 8 where
  code := paddingCode
  label := paddingLabel
  bound := by decide +kernel
  sym := by decide +kernel
  rows := by decide +kernel
  ranks := by decide +kernel

def starterAllowed (i j : Fin 13) : Prop :=
  (i.val<5 ∧ j.val<5 ∧ i≠j) ∨
  (5 ≤ i.val ∧ i.val<9 ∧ 9 ≤ j.val) ∨ (5 ≤ j.val ∧ j.val<9 ∧ 9 ≤ i.val)
def paddingAllowed (i j : Fin 8) : Prop := (i.val<4 ∧ 4 ≤ j.val) ∨ (j.val<4 ∧ 4 ≤ i.val)
instance (i j : Fin 13) : Decidable (starterAllowed i j) := by unfold starterAllowed; infer_instance
instance (i j : Fin 8) : Decidable (paddingAllowed i j) := by unfold paddingAllowed; infer_instance
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1800000 in
theorem starterSupport : ∀ s x y, starter.code s x y<24 → starterAllowed x y := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1800000 in
theorem paddingSupport : ∀ s x y, padding.code s x y<24 → paddingAllowed x y := by decide +kernel
end MO316985.HollowFive
end

/- HollowFive -/
section
namespace MO316985.HollowFive
open Matrix ComplexConjugate Finset
open scoped BigOperators

abbrev Model (k : ℕ) := Fin 13 ⊕ (Fin 8 × Fin k)
abbrev size (k : ℕ) := 13+8*k
instance sizeNonzero (k : ℕ) : NeZero (size k) := ⟨by dsimp [size]; omega⟩

def allowed (k : ℕ) : Model k → Model k → Prop
  | Sum.inl x, Sum.inl y => starterAllowed x y
  | Sum.inr (x,j), Sum.inr (y,l) => j=l ∧ paddingAllowed x y
  | _,_ => False

noncomputable def wave (k : ℕ) (s : Bool) (v : ℕ → ℂ) : Matrix (Model k) (Model k) ℂ :=
  fromBlocks (starter.phased s 0 v) 0 0
    (blockDiagonal fun j : Fin k => padding.phased s (13+8*j.val) v)

private theorem allowed_of_phased {m : ℕ} [NeZero m] (L : Tile m) (s : Bool) (T : ℕ) (v : ℕ → ℂ)
    (i j : Fin m) (h : L.phased s T v i j≠0) : L.code s i j<24 := by
  by_contra! ne
  apply h
  simp [Tile.phased,Tile.raw,pulse,not_lt.mpr ne]

theorem waveSupport (k : ℕ) (s : Bool) (v : ℕ → ℂ) (i j : Model k) (h : wave k s v i j≠0) : allowed k i j := by
  rcases i with i|⟨i,a⟩ <;> rcases j with j|⟨j,b⟩
  · exact starterSupport s i j (allowed_of_phased starter s 0 v i j h)
  · simp [wave] at h
  · simp [wave] at h
  · by_cases e:a=b
    · subst b
      have hn : padding.phased s (13+8*a.val) v i j≠0 := by simpa [wave] using h
      exact ⟨rfl,paddingSupport s i j (allowed_of_phased padding s _ v i j hn)⟩
    · simp [wave,blockDiagonal_apply,e] at h

theorem waveSym (k : ℕ) (s : Bool) (v : ℕ → ℂ) : (wave k s v).IsSymm := by
  change (wave k s v)ᵀ=_
  simp [wave,fromBlocks_transpose,(starter.phasedSym s 0 v).eq,fun a => (padding.phasedSym s a v).eq]

theorem waveUnit (k : ℕ) (s : Bool) (χ : AddChar (ZMod (size k)) ℂ) :
    wave k s (fun t => χ (t:ZMod (size k))) ∈ unitaryGroup (Model k) ℂ := by
  let v (t:ℕ) := χ (t:ZMod (size k))
  have unit13 : starter.phased s 0 v * (starter.phased s 0 v)ᴴ=1 := mem_unitaryGroup_iff.mp (starter.phasedUnit s 0 _ χ)
  have unit8 (j:Fin k) : padding.phased s (13+8*j.val) v*(padding.phased s (13+8*j.val) v)ᴴ=1 :=
    mem_unitaryGroup_iff.mp (padding.phasedUnit s (13+8*j.val) _ χ)
  have pad : (blockDiagonal fun j : Fin k => padding.phased s (13+8*j.val) v)*
      (blockDiagonal fun j : Fin k => padding.phased s (13+8*j.val) v)ᴴ=1 := by
    simp only [blockDiagonal_conjTranspose,←blockDiagonal_mul,unit8]
    exact blockDiagonal_one
  change wave k s v ∈ _
  rw [mem_unitaryGroup_iff,star_eq_conjTranspose]
  simp only [wave,fromBlocks_conjTranspose,fromBlocks_multiply,conjTranspose_zero,unit13,pad]
  simp

private theorem partition (k : ℕ) (v : ℕ → ℂ) :
    (∑ i : Fin 13,v i.val)+∑ j : Fin k, ∑ i : Fin 8,v (13+8*j.val+i.val)=
      ∑ i ∈ range (size k),v i := by
  induction k with
  | zero => simp [size,Fin.sum_univ_eq_sum_range v]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc (fun j : Fin (k+1) => ∑ i : Fin 8,v (13+8*j.val+i.val))]
    simp only [Fin.val_castSucc,Fin.val_last,←add_assoc,ih]
    rw [show size (k+1)=size k+8 by simp [size,Nat.mul_succ,add_assoc],sum_range_add v (size k) 8]
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => v (13+8*k+i))]

theorem waveGram (k : ℕ) (s t : Bool) (v w : ℕ → ℂ) :
    (wave k s v*(wave k t w)ᴴ).trace =
       (if s=t then (1:ℂ) else 0)*(∑ j ∈ range (size k),v j*conj (w j)) := by
  rw [←partition k (fun j => v j*conj (w j))]
  simp [wave,fromBlocks_conjTranspose,fromBlocks_multiply,SymmetricUnitarySquares.splitTrace,
    blockDiagonal_conjTranspose,←blockDiagonal_mul,trace_blockDiagonal,Tile.gram]
  by_cases h:s=t <;> simp [h]

noncomputable def packet (k : ℕ) : SymmetricUnitaryGoal.Packet (Model k) (Bool × AddChar (ZMod (size k)) ℂ) where
  M i := wave k i.1 (fun t => i.2 (t:ZMod (size k)))
  allowed := allowed k
  support _ _ _ h := waveSupport _ _ _ _ _ h
  unit i := waveUnit k i.1 i.2
  symm i := waveSym k i.1 _
  orth := by
    rintro ⟨s,χ⟩ ⟨t,ψ⟩ h
    rw [waveGram]
    by_cases e:s=t
    · have f : χ≠ψ := fun e' => h (Prod.ext e e')
      simpa [e,f,Complex.star_def] using
        SymmetricUnitarySquares.charOrth (size k) χ ψ
    · simp [e]

theorem packetAllowed (k : ℕ) (x y : Model k) : (packet k).allowed x y ↔ allowed k x y := Iff.rfl
end MO316985.HollowFive
end

/- FivePlacement -/
section
namespace SymmetricUnitaryFivePlacement
open SymmetricUnitaryDesign Matrix SymmetricUnitaryGoal MO316985Transport

abbrev Model (k : ℕ) := Fin 13 ⊕ (Fin 8 × Fin k)
abbrev Ring (k : ℕ) := RingOdd (k+1)
abbrev Points (k : ℕ) := Option (Ring k × Fin 4)
abbrev Dir (k : ℕ) := Option (Fin (k+1) × Bool)
abbrev Role (k : ℕ) := Option (Dir k × Fin 4)

def roles {k} : Model k → Role k
  | .inl i =>
    if h0 : i.val=0 then none else
    if h4 : i.val≤4 then some (none,⟨i.val-1,by omega⟩) else
    if h8 : i.val≤8 then some (some (0,false),⟨i.val-5,by omega⟩) else
    some (some (0,true),⟨i.val-9,by omega⟩)
  | .inr (i,d) => some (some (d.succ,decide (4 ≤ i.val)),⟨i.val%4,Nat.mod_lt _ (by decide)⟩)

def unroles {k} : Role k → Model k
  | none => .inl 0
  | some (none,p) => .inl ⟨1+p.val,by omega⟩
  | some (some (d,b),p) =>
    if h : d.val=0 then .inl ⟨(if b then 9 else 5)+p.val,by split_ifs <;> omega⟩
    else .inr (⟨(if b then 4 else 0)+p.val,by split_ifs <;> omega⟩,⟨d.val-1,by omega⟩)

theorem rolesLeft (k) (x : Model k) : unroles (roles x) = x := by
  rcases x with i | ⟨i,d⟩
  · fin_cases i <;> rfl
  · fin_cases i <;> simp [roles,unroles,Fin.ext_iff]

noncomputable def roleEquiv (k) : Model k ≃ Role k := by
  apply Equiv.ofBijective roles
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨Function.LeftInverse.injective (f := roles) (g := unroles) (rolesLeft k),?_⟩
  simp [Model,Role,Dir,Fintype.card_option,Fintype.card_prod]
  omega

def offNat {k} : Dir k → ℕ
  | none => 0
  | some (d,false) => 2*(k+1)-d.val
  | some (d,true) => d.val+1

theorem offLt {k} (d : Dir k) : offNat d < 2*(k+1)+1 := by
  rcases d with _ | ⟨d,b⟩
  · simp [offNat]
  · cases b <;> dsimp [offNat] <;> omega

def off {k} (d : Dir k) : Ring k := (offNat d : Ring k)

theorem offInj (k) : Function.Injective (@off k) := by
  intro x y h
  have hv := congrArg ZMod.val h
  simp only [off,ZMod.val_natCast_of_lt (offLt _)] at hv
  rcases x with _ | ⟨x,b⟩ <;> rcases y with _ | ⟨y,a⟩
  · rfl
  · cases a <;> dsimp [offNat] at hv <;> omega
  · cases b <;> dsimp [offNat] at hv <;> omega
  · cases b <;> cases a <;> dsimp [offNat] at hv <;>
      first | omega | congr 2; exact Fin.ext (by omega)

noncomputable def direction (k) : Dir k ≃ Ring k := by
  apply Equiv.ofBijective off
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨offInj k,?_⟩
  simp [Dir,Ring,RingOdd,Fintype.card_option,Fintype.card_prod,ZMod.card]
  omega

theorem opposite (k) (d : Fin (k+1)) :
    off (some (d,false)) + off (some (d,true)) = (0 : Ring k) := by
  unfold off
  rw [← Nat.cast_add]
  change (((2*(k+1)-d.val + (d.val+1) : ℕ)) : Ring k) = 0
  rw [show 2*(k+1)-d.val+(d.val+1)=2*(k+1)+1 by omega]
  exact ZMod.natCast_self _

noncomputable def placement (k) (j : Ring k) : Model k ≃ Points k :=
  (roleEquiv k).trans (Equiv.optionCongr
    (Equiv.prodCongr ((direction k).trans (Equiv.addRight j)) (Equiv.refl _)))

def pointGroup {k} (x : Points k) := x.map Prod.fst

theorem placementTag (k) (j : Ring k) (x : Model k) :
    pointGroup (placement k j x) = (roles x).map (fun v => off v.1 + j) := by
  change pointGroup ((Equiv.optionCongr _ ) (roles x)) = _
  cases roles x with
  | none => rfl
  | some v => rfl

def tagSum {k} (j : Ring k) (x y : Points k) : Prop :=
  match pointGroup x, pointGroup y with
  | none,none => False
  | none,some h => h=j
  | some g,none => g=j
  | some g,some h => g+h=j+j

theorem tagUnique {k} (j j' : Ring k) (x y : Points k) :
    tagSum j x y → tagSum j' x y → j=j' := by
  unfold tagSum
  cases pointGroup x <;> cases pointGroup y <;> simp
  all_goals intro H H'
  all_goals first | exact H.symm.trans H' | skip
  have half : (2 : Ring k) * ((k+1+1 : ℕ) : Ring k) = 1 := by
    calc _ = (((2*(k+1)+1)+1 : ℕ) : Ring k) := by push_cast; ring
         _ = 1 := by rw [Nat.cast_add_one,ZMod.natCast_self,zero_add]
  calc j = (((k+1+1 : ℕ) : Ring k)*2)*j := by rw [mul_comm _ 2,half,one_mul]
       _ = (((k+1+1 : ℕ) : Ring k)*2)*j' := by
         rw [mul_assoc,mul_assoc]
         congr 1
         linear_combination H' - H
       _ = j' := by rw [mul_comm _ 2,half,one_mul]

/-- A local edge is between two distinct clique vertices, or opposite shores of the same grid. -/
def shape {k : ℕ} (x y : Model k) : Prop := x ≠ y ∧
  match roles x, roles y with
  | none,some (none,_) | some (none,_),none => True
  | some (none,_),some (none,_) => True
  | some (some (d,b),_),some (some (e,c),_) => d=e ∧ b≠c
  | _,_ => False

theorem shapeTag {k} (j : Ring k) {x y : Model k} (H : shape x y) :
    tagSum j (placement k j x) (placement k j y) := by
  obtain ⟨_,H⟩ := H
  unfold tagSum
  rw [placementTag,placementTag]
  generalize hx : roles x = u at H ⊢
  generalize hy : roles y = v at H ⊢
  rcases u with _ | ⟨_ | ⟨d,b⟩,p⟩ <;> rcases v with _ | ⟨_ | ⟨e,c⟩,q⟩
  · exact False.elim H
  · simp [off,offNat]
  · exact False.elim H
  · simp [off,offNat]
  · simp [off,offNat]
  · exact False.elim H
  · exact False.elim H
  · exact False.elim H
  · obtain ⟨rfl,ne⟩ := H
    cases b <;> cases c <;> first | contradiction | skip
    all_goals change off _ + j + (off _ + j) = j+j
    all_goals linear_combination opposite k d

end SymmetricUnitaryFivePlacement
end

/- FiveAssembly -/
section
namespace SymmetricUnitaryFivePlacement
open SymmetricUnitaryGoal MO316985Transport Matrix

/-- The local hollow packet, its unitarity and trace Gram suffice for the full five-mod-eight family. -/
theorem assemble (k : ℕ)
    (P : Packet (Model k) (Bool × AddChar (ZMod (13+8*k)) ℂ))
    (geometry : ∀ x y, P.allowed x y → shape x y) : At (13+8*k) := by
  classical
  let n := 13+8*k
  letI : NeZero n := ⟨by dsimp [n]; omega⟩
  letI : Fintype (AddChar (ZMod n) ℂ) := Fintype.ofFinite _
  let A := AddChar (ZMod n) ℂ
  let R := Ring k
  have vp : Fintype.card (Points k) = n := by
    simp [Points,Ring,SymmetricUnitaryDesign.RingOdd,Fintype.card_option,Fintype.card_prod,ZMod.card,n]
    omega
  let f : Points k ≃ ZMod n := Fintype.equivOfCardEq (by rw [vp,ZMod.card])
  let U : A ⊕ (R × (Bool × A)) → Matrix (Points k) (Points k) ℂ :=
    Sum.elim (diagonalChar f) (fun z => moved (placement k z.1) (P.M z.2))
  have ac : Fintype.card A = n := by simp [A,AddChar.card_eq,ZMod.card]
  have rc : Fintype.card R = 2*(k+1)+1 := ZMod.card _
  have ic : Fintype.card (A ⊕ (R × (Bool × A)))=(n+1).choose 2 := by
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,ac,rc,Fintype.card_bool,Nat.choose_two_right]
    have eq : (n+1)*(n+1-1) = (n+(2*(k+1)+1)*(2*n))*2 := by
      simp only [Nat.add_sub_cancel]
      dsimp [n]
      ring
    rw [eq,Nat.mul_div_cancel _ (by decide)]
  have occurs (r : R) (a : Bool × A) (x y : Points k)
      (nz : U (.inr (r,a)) x y ≠ 0) : x≠y ∧ tagSum r x y := by
    let e := placement k r
    have H := geometry _ _ (P.support a (e.symm x) (e.symm y) nz)
    refine ⟨fun eq => H.1 (congrArg e.symm eq),?_⟩
    simpa [e] using shapeTag r H
  have diagonalZero (a : A) (x y : Points k) (h : x≠y) :
      U (.inl a) x y=0 := Matrix.diagonal_apply_ne _ h
  apply ofFamily n (by dsimp [n]; omega) vp ic U
  · rintro (i | ⟨r,i⟩)
    · exact diagonalUnitary f i
    · exact unitaryMoved _ _ (P.unit i)
  · rintro (i | ⟨r,i⟩)
    · exact Matrix.isSymm_diagonal _
    · exact symmMoved _ _ (P.symm i)
  · rintro (i | ⟨r,i⟩) (j | ⟨s,j⟩) ne
    · have neq : i≠j := fun H => ne (congrArg Sum.inl H)
      simpa [U,neq] using diagonalGram f i j
    · apply gramDisjoint
      intro x y
      by_cases h : U (.inr (s,j)) x y=0
      · exact Or.inr h
      · exact Or.inl (diagonalZero i x y (occurs s j x y h).1)
    · apply gramDisjoint
      intro x y
      by_cases h : U (.inr (r,i)) x y=0
      · exact Or.inl h
      · exact Or.inr (diagonalZero j x y (occurs r i x y h).1)
    · by_cases eq : r=s
      · subst s
        exact (gramMoved (placement k r) _ _).trans (P.orth i j (fun H => ne (by rw [H])))
      · apply gramDisjoint
        intro x y
        by_cases h : U (.inr (r,i)) x y=0
        · exact Or.inl h
        · exact Or.inr (by
            by_contra nz
            exact eq (tagUnique r s x y (occurs r i x y h).2 (occurs s j x y nz).2))

end SymmetricUnitaryFivePlacement
end

/- FiveGeometry -/
section
namespace SymmetricUnitaryFivePlacement
open MO316985.HollowFive

theorem starterShape {k : ℕ} (i j : Fin 13) (h : starterAllowed i j) :
    shape (k:=k) (.inl i) (.inl j) := by
  obtain ⟨li,lj,ne⟩ | ⟨li,ui,lj⟩ | ⟨lj,uj,li⟩ := h
  · refine ⟨fun e => ne (Sum.inl.inj e),?_⟩
    simp only [roles]
    split_ifs <;> simp_all <;> omega
  · have ne : i ≠ j := fun e => by subst j; omega
    refine ⟨fun e => ne (Sum.inl.inj e),?_⟩
    simp only [roles]
    split_ifs <;> simp_all <;> omega
  · have ne : i ≠ j := fun e => by subst j; omega
    refine ⟨fun e => ne (Sum.inl.inj e),?_⟩
    simp only [roles]
    split_ifs <;> simp_all <;> omega

theorem paddingShape {k : ℕ} (i j : Fin 8) (a b : Fin k) (h : a=b ∧ paddingAllowed i j) :
    shape (k:=k) (.inr (i,a)) (.inr (j,b)) := by
  rcases h with ⟨rfl,h⟩
  have ne : i≠j := by
    rintro rfl
    rcases h with ⟨u,v⟩ | ⟨u,v⟩ <;> omega
  refine ⟨fun e => ne (congrArg Prod.fst (Sum.inr.inj e)),?_⟩
  rcases h with ⟨u,v⟩ | ⟨u,v⟩ <;> simp [roles, Nat.not_le.mpr u,v]

end SymmetricUnitaryFivePlacement
end

/- FiveVerified -/
section
namespace SymmetricUnitaryFivePlacement
open MO316985.HollowFive

theorem allFive (k : ℕ) : SymmetricUnitaryGoal.At (13+8*k) := by
  apply assemble k (packet k)
  rintro (i | ⟨i,a⟩) (j | ⟨j,b⟩) h
  · exact starterShape i j h
  · exact h.elim
  · exact h.elim
  · exact paddingShape i j a b h

end SymmetricUnitaryFivePlacement
end

/- NativeFive -/
section
namespace MO316985.Five
open Matrix ComplexConjugate
open scoped BigOperators

structure Realization where
  w : ℂ
  s : ℂ
  cycl : w^4= -1-w-w^2-w^3
  unit : w^5=1
  wb : conj w=w^4
  ss : s^2= -7+8*w+8*w^4
  sb : conj s= -s

noncomputable def realization : Realization := by
  let t := (-1-Real.sqrt 5)/2
  let u := Real.sqrt (4-t^2)
  let e := Real.sqrt (7-8*t)
  let w : ℂ := ((t:ℂ)+Complex.I*u)/2
  let s : ℂ := (e:ℂ)*Complex.I
  have sqrt5 := Real.sq_sqrt (by norm_num : (0:ℝ)≤5)
  have t2 : t^2+t=1 := by dsimp [t]; nlinarith
  have tl : -2≤t := by dsimp [t]; nlinarith [Real.sqrt_nonneg 5,sq_nonneg (Real.sqrt 5-3)]
  have tn : t≤0 := by dsimp [t]; linarith [Real.sqrt_nonneg 5]
  have u2 : (u:ℂ)^2=4-(t:ℂ)^2 := by
    exact_mod_cast Real.sq_sqrt (show (0:ℝ)≤4-t^2 by nlinarith)
  have e2 : (e:ℂ)^2=7-8*(t:ℂ) := by
    exact_mod_cast Real.sq_sqrt (show (0:ℝ)≤7-8*t by linarith)
  have tc : (t:ℂ)^2+t=1 := by exact_mod_cast t2
  have w2 : w^2-(t:ℂ)*w+1=0 := by
    dsimp [w]
    linear_combination ((u:ℂ)^2/4)*Complex.I_sq - (1/4:ℂ)*u2
  have cyc : w^4+w^3+w^2+w+1=0 := by
    linear_combination (w^2+((t:ℂ)+1)*w+1)*w2 + w^2*tc
  have w5 : w^5=1 := by linear_combination (w-1)*cyc
  have bar : conj w=(t:ℂ)-w := by norm_num [w,map_ofNat]; ring
  have nz : w≠0 := by intro h; simp [h] at w5
  have bw : conj w=w^4 := by
    apply mul_right_cancel₀ nz
    rw [bar]; linear_combination -w2-w5
  refine ⟨w,s,by linear_combination cyc,w5,bw,?_,?_⟩
  · rw [← bw,bar]
    dsimp [s]
    linear_combination (e:ℂ)^2 * Complex.I_sq - e2
  · simp [s]

structure Q where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq, Repr

namespace Q
def num (n : ℤ) : Q := ⟨n,0,0,0⟩
def add (x y : Q) : Q := ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d⟩
def neg (x : Q) : Q := ⟨-x.a,-x.b,-x.c,-x.d⟩
def bar (x : Q) : Q := ⟨x.a-x.b,-x.b,x.d-x.b,x.c-x.b⟩
def mul (x y : Q) : Q :=
  let fourth := x.b*y.d+x.c*y.c+x.d*y.b
  ⟨x.a*y.a-fourth+x.c*y.d+x.d*y.c, x.a*y.b+x.b*y.a-fourth+x.d*y.d,
    x.a*y.c+x.b*y.b+x.c*y.a-fourth,x.a*y.d+x.b*y.c+x.c*y.b+x.d*y.a-fourth⟩
def eval (H : Realization) (x : Q) : ℂ := x.a+x.b*H.w+x.c*H.w^2+x.d*H.w^3
@[simp] theorem eval_num (H : Realization) (n : ℤ) : eval H (num n)=(n:ℂ) := by simp [num,eval]
@[simp] theorem eval_add (H : Realization) (x y : Q) : eval H (add x y)=eval H x+eval H y := by
  simp [eval,add]; ring
@[simp] theorem eval_neg (H : Realization) (x : Q) : eval H (neg x)= -eval H x := by simp [eval,neg]; ring
@[simp] theorem eval_mul (H : Realization) (x y : Q) : eval H (mul x y)=eval H x*eval H y := by
  have w6 : H.w^6=H.w := by linear_combination H.w*H.unit
  simp [eval,mul]
  ring_nf
  rw [H.cycl,H.unit,w6]; ring
@[simp] theorem eval_bar (H : Realization) (x : Q) : eval H (bar x)=conj (eval H x) := by
  have b2 : (conj H.w)^2=H.w^3 := by rw [H.wb]; linear_combination H.w^3*H.unit
  have b3 : (conj H.w)^3=H.w^2 := by rw [H.wb]; linear_combination (H.w^7+H.w^2)*H.unit
  simp only [eval,bar,Int.cast_sub,Int.cast_neg,map_add,map_mul,map_pow,map_intCast]
  rw [b2,b3,H.wb,H.cycl]
  ring
end Q

abbrev K := Q × Q
namespace K
def num (n:ℤ) : K := (Q.num n,Q.num 0)
def add (x y:K) : K := (Q.add x.1 y.1,Q.add x.2 y.2)
def ss : Q := ⟨-15,0,-8,-8⟩
def mul (x y:K) : K :=
  (Q.add (Q.mul x.1 y.1) (Q.mul ss (Q.mul x.2 y.2)),Q.add (Q.mul x.1 y.2) (Q.mul x.2 y.1))
def bar (x:K) : K := (Q.bar x.1, Q.neg (Q.bar x.2))
def ev (H : Realization) (x:K) : ℂ := Q.eval H x.1 +H.s*Q.eval H x.2
@[simp] theorem ev_num (H : Realization) (n:ℤ) : ev H (num n)=(n:ℂ) := by simp [num,ev]
@[simp] theorem ev_add (H : Realization) (x y:K) : ev H (add x y)=ev H x+ev H y := by simp [add,ev]; ring
@[simp] theorem ev_mul (H : Realization) (x y:K) : ev H (mul x y)=ev H x*ev H y := by
  have eq : Q.eval H ss=H.s^2 := by rw [H.ss,H.cycl]; simp [Q.eval,ss]; ring
  simp only [mul,ev,Q.eval_add,Q.eval_mul,eq]; ring
@[simp] theorem ev_bar (H : Realization) (x:K) : ev H (bar x)=conj (ev H x) := by simp [bar,ev,H.sb]

def w (j : ZMod 5) : K :=
  (match j.val with
   | 0 => ⟨1,0,0,0⟩ | 1 => ⟨0,1,0,0⟩ | 2 => ⟨0,0,1,0⟩
   | 3 => ⟨0,0,0,1⟩ | _ => ⟨-1,-1,-1,-1⟩,Q.num 0)
def mu : K := (⟨-12,-5,12,14⟩,⟨8,7,-8,-2⟩)
def v : K := (⟨-24,-21,-9,-27⟩,⟨16,25,17,7⟩)
def spec (j : ZMod 5) : K :=
  if j=0 then num 44 else if j=1 ∨ j=4 then mul (num 44) (w 1) else mu
def sum5 (f : ZMod 5 → K) := add (add (add (add (f 0) (f 1)) (f 2)) (f 3)) (f 4)
theorem ev_sum5 (H : Realization) (f : ZMod 5 → K) : ev H (sum5 f)=∑ j, ev H (f j) := by
  have un : (Finset.univ : Finset (ZMod 5)) = {0,1,2,3,4} := by decide +kernel
  rw [un]; simp (disch := decide) only [sum5,ev_add,Finset.sum_insert,Finset.sum_singleton]; ring
def kernel (d : ZMod 5) := sum5 fun j => mul (spec j) (w (j*d))
def A (i : Fin 3) (a b : ZMod 5) :=
  if i=0 then add (num (if a=b then 176 else -44)) v
  else mul (w ((if i=1 then 2 else 3)*(a^2+b^2)))
    (kernel ((if i=1 then 1 else 3)*(b-a)))

private theorem sy : ∀ i a b,A i a b=A i b a := by decide +kernel
private theorem rows : ∀ i a b, sum5 (fun j => mul (A i a j) (bar (A i b j)))=
    num (if a=b then 48400 else 0) := by decide +kernel
private theorem ranks : ∀ i j r, sum5 (fun a => mul (A i a (r-a)) (bar (A j a (r-a))))=
    num (if i=j then 48400 else 0) := by decide +kernel

end K

noncomputable def seeds (i : Fin 3) : Matrix (ZMod 5) (ZMod 5) ℂ :=
  fun a b => K.ev realization (K.A i a b) / 220

theorem nativeFive : (∀ i,(seeds i).IsSymm ∧ seeds i ∈ unitaryGroup (ZMod 5) ℂ) ∧
    (∀ i j r, (∑ a,seeds i a (r-a)*conj (seeds j a (r-a)))=if i=j then 1 else 0) := by
  have sum {f g : ZMod 5 → K} (b:Prop) [Decidable b]
      (h : K.sum5 (fun j => K.mul (f j) (K.bar (g j)))=K.num (if b then 48400 else 0)) :
      (∑ j, (K.ev realization (f j)/220)*conj (K.ev realization (g j)/220))=if b then 1 else 0 := by
    have h2 := congrArg (K.ev realization) h
    simp only [K.ev_sum5,K.ev_mul,K.ev_bar,K.ev_num] at h2
    simp only [map_div₀,map_ofNat,div_mul_div_comm,← Finset.sum_div,h2]
    by_cases e:b <;> norm_num [e]
  refine ⟨fun i => ⟨?_,?_⟩,fun i j r => sum _ (K.ranks i j r)⟩
  · ext a b; exact congrArg (fun z => K.ev realization z/220) (K.sy i b a)
  · rw [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose]; ext a b
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,Matrix.one_apply]
    exact sum _ (K.rows i a b)

end MO316985.Five
end

/- TwoSeed -/
section
namespace MO316985Characters
open Matrix ComplexConjugate
open scoped BigOperators
variable {G V : Type*} [Fintype G] [AddCommGroup G] [Fintype V]

open Classical in
theorem phasedTrace₂ (U W : Matrix V V ℂ) (label : V → G) (c : ℂ)
    (hw : ∀ g, (∑ e : V × V, if label e.1 + label e.2 = g
        then U e.1 e.2 * conj (W e.1 e.2) else 0) = c) (χ ψ : AddChar G ℂ) :
    ((phaseMatrix U label χ) * (phaseMatrix W label ψ)ᴴ).trace =
      if χ = ψ then c * Fintype.card G else 0 := by
  classical
  rw [← fiberGram (fun e : V × V => label e.1 + label e.2)
    (fun e : V × V => U e.1 e.2 * conj (W e.1 e.2)) c hw]
  rw [Fintype.sum_prod_type]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    phaseMatrix, Complex.star_def, map_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end MO316985Characters
end

/- OrderFive -/
section
namespace MO316985.Five
open MO316985Characters Matrix ComplexConjugate
open scoped BigOperators

set_option maxHeartbeats 2000000 in
theorem order5 : MO316985.Basis.ExistsAt 5 := by
  classical
  let A (i : Fin 3 × AddChar (ZMod 5) ℂ) := phaseMatrix (seeds i.1) id i.2
  have data (i : Fin 3 × AddChar (ZMod 5) ℂ) := phasePreserves (seeds i.1) id i.2 (nativeFive.1 i.1).1 (nativeFive.1 i.1).2
  apply MO316985.Basis.ofFamily (I:=Fin 3 × AddChar (ZMod 5) ℂ) (n:=5) (by decide) (ZMod.card 5)
    (by norm_num [AddChar.card_eq,ZMod.card,Nat.choose_two_right]) A
    (fun i => (data i).1) (fun i => (data i).2)
  rintro ⟨i,χ⟩ ⟨j,ψ⟩
  have h (r:ZMod 5) : (∑ e : ZMod 5 × ZMod 5,
      if e.1+e.2=r then seeds i e.1 e.2*conj (seeds j e.1 e.2) else 0) =
      (if i=j then 1 else 0) := by
    rw [Fintype.sum_prod_type]
    simp_rw [show ∀ x y: ZMod 5,x+y=r ↔ y=r-x by intro x y; abel_nf; exact ⟨fun h => by linear_combination h,fun h => by linear_combination h⟩]
    simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
    exact nativeFive.2 i j r
  have gr := phasedTrace₂ (seeds i) (seeds j) id (if i=j then 1 else 0) (fun g => by
    refine Eq.trans ?_ (h g)
    apply Finset.sum_congr rfl
    intro a _
    by_cases e:a.1+a.2=g <;> simp [e]) χ ψ
  by_cases e:i=j <;> by_cases f:χ=ψ <;> simpa [A,e,f,ZMod.card] using gr

end MO316985.Five
end

/- Match -/
section
namespace MO316985.Matching

open Matrix ComplexConjugate
open scoped BigOperators

section Sparse

variable {V R T : Type*} [Fintype V] [DecidableEq V] [DecidableEq R] [DecidableEq T]

def mat (P : R → V → V) (D : R → V → ℂ) (W : R → T → V → ℂ)
    (r : R) (t : T) : Matrix V V ℂ := fun x y =>
  (if y = x then D r x else 0) + (if y = P r x then W r t x else 0)

private theorem oneDot (x y : V) (a b : ℂ) :
    (∑ z : V, (if z = x then a else 0) * (if z = y then b else 0)) =
      if x = y then a*b else 0 := by
  simp [ite_mul, mul_ite, eq_comm]

theorem mulEntry (P : R → V → V) (D : R → V → ℂ) (W : R → T → V → ℂ)
    (r s : R) (t u : T) (x y : V) :
    (mat P D W r t * (mat P D W s u)ᴴ) x y =
      (if x=y then D r x * conj (D s y) else 0) +
      (if x=P s y then D r x * conj (W s u y) else 0) +
      (if P r x=y then W r t x * conj (D s y) else 0) +
      (if P r x=P s y then W r t x * conj (W s u y) else 0) := by
  simp only [Matrix.mul_apply, conjTranspose_apply, mat, map_add, apply_ite conj, map_zero,
    add_mul, mul_add, Finset.sum_add_distrib, oneDot, Complex.star_def]
  ring

theorem symm (P : R → V → V) (D : R → V → ℂ) (W : R → T → V → ℂ)
    (invol : ∀ r, Function.Involutive (P r)) (same : ∀ r t x, W r t (P r x) = W r t x)
    (r : R) (t : T) : (mat P D W r t).IsSymm := by
  ext x y
  change (if x = y then D r y else 0) + (if x = P r y then W r t y else 0) =
    (if y = x then D r x else 0) + (if y = P r x then W r t x else 0)
  by_cases e : x = y
  · subst y; rfl
  · have h : x = P r y ↔ y = P r x := ⟨fun eq => by rw [eq,invol r y],
        fun eq => by rw [eq,invol r x]⟩
    by_cases f : y = P r x
    · subst y; simp [invol r x, same, e, Ne.symm e]
    · simp [e,Ne.symm e,f,h]

theorem unitary (P : R → V → V) (D : R → V → ℂ) (W : R → T → V → ℂ)
    (invol : ∀ r, Function.Involutive (P r))
    (fixed : ∀ r t x, P r x=x → W r t x=0)
    (normRow : ∀ r t x, D r x*conj (D r x) + W r t x*conj (W r t x) = 1)
    (cross : ∀ r t x, D r x*conj (W r t (P r x)) +
       W r t x*conj (D r (P r x)) = 0)
    (r : R) (t : T) : mat P D W r t ∈ Matrix.unitaryGroup V ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext x y
  rw [mulEntry,Matrix.one_apply]
  by_cases e : x = y
  · subst y
    by_cases f : P r x=x
    · simpa [f,fixed r t x f] using normRow r t x
    · simpa [f,Ne.symm f] using normRow r t x
  · have h : x = P r y ↔ P r x = y := ⟨fun eq => by rw [eq,invol r y],
        fun eq => by rw [← eq,invol r x]⟩
    have diff : P r x ≠ P r y := fun eq => e ((invol r).injective eq)
    by_cases f : P r x = y
    · subst y
      simpa [e,Ne.symm e,invol r x] using cross r t x
    · simp [e,diff,h,f]

theorem gram (P : R → V → V) (D : R → V → ℂ) (W : R → T → V → ℂ)
    (fixed : ∀ r t x, P r x=x → W r t x=0)
    (uniq : ∀ {r s x}, P r x=P s x → r=s) (d v : ℂ)
    (diag : ∀ r s, (∑ x, D r x*conj (D s x)) = if r=s then d else 0)
    (weight : ∀ r t u, (∑ x, W r t x*conj (W r u x)) =
      (if t=u then v else 0)-d)
    (r s : R) (t u : T) :
    Matrix.trace (mat P D W r t * (mat P D W s u)ᴴ) =
      if r=s ∧ t=u then v else 0 := by
  classical
  simp only [Matrix.trace,Matrix.diag_apply,mulEntry,ite_true]
  have drop₁ (x : V) : (if x=P s x then D r x*conj (W s u x) else 0)=0 := by
    split_ifs with h
    · simp [fixed s u x h.symm]
    · rfl
  have drop₂ (x : V) : (if P r x=x then W r t x*conj (D s x) else 0)=0 := by
    split_ifs with h
    · simp [fixed r t x h]
    · rfl
  simp only [drop₁,drop₂,add_zero,Finset.sum_add_distrib,diag]
  by_cases e : r=s
  · subst s
    simp [weight]
  · have h (x : V) : P r x≠P s x := fun eq => e (uniq eq)
    simp [e,h]

end Sparse
end MO316985.Matching
end

/- MatchedRoot -/
section
namespace MO316985.Matching
open Matrix ComplexConjugate
open scoped BigOperators

private noncomputable def root (z : ℂ) : ℂ :=
  Classical.choose (IsAlgClosed.exists_pow_nat_eq z (by decide : 0<2))
private theorem root_sq (z : ℂ) : root z ^ 2 = z :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq z (by decide : 0<2))

theorem pair_phase {d e : ℂ} {n ε : ℝ} (hn : 0≤n) (hε : 0≤ε)
    (hd : d*conj d=(ε:ℂ)) (he : e*conj e=(ε:ℂ)) :
    let z := root (-(n:ℂ)*d*e)
    z*conj z=(n:ℂ)*ε ∧ d*conj z + z*conj e=0 := by
  intro z
  have sq : z^2 = -(n:ℂ)*d*e := root_sq _
  have nd : Complex.normSq d=ε := by exact_mod_cast (Complex.mul_conj d).symm.trans hd
  have ne : Complex.normSq e=ε := by exact_mod_cast (Complex.mul_conj e).symm.trans he
  have ns : Complex.normSq z = n*ε := by
    apply (sq_eq_sq₀ (Complex.normSq_nonneg z) (mul_nonneg hn hε)).mp
    have h := congrArg Complex.normSq sq
    simpa [map_pow,Complex.normSq_mul,Complex.normSq_neg,Complex.normSq_ofReal,
      nd,ne,pow_two,mul_assoc,mul_left_comm,mul_comm] using h
  have nz : z*conj z = (n:ℂ)*ε := by rw [Complex.mul_conj,ns]; push_cast; rfl
  refine ⟨nz,?_⟩
  by_cases hz : z=0
  · simp [hz]
  · apply mul_right_cancel₀ hz
    calc
      (d*conj z+z*conj e)*z = d*(z*conj z) + z^2*conj e := by ring
      _ = 0*z := by rw [nz,sq]; linear_combination -(n:ℂ)*d*he

section
variable {V R T : Type*} [DecidableEq V]
noncomputable def edgePhase (N : ℝ) (p : R → V → V) (D : R → V → ℂ) (r:R) (x:V) : ℂ :=
  if p r x=x then 0 else root (-(N:ℂ)*D r x*D r (p r x))
noncomputable def signedEdge (N : ℝ) (p : R → V → V) (D : R → V → ℂ)
    (s : R → T → V → ℤ) (r:R) (t:T) (x:V) : ℂ :=
  edgePhase N p D r x*(s r t x:ℂ)

theorem edge_same (N : ℝ) (p : R → V → V) (D : R → V → ℂ)
    (pi : ∀ r,Function.Involutive (p r)) (r:R) (x:V) :
    edgePhase N p D r (p r x) = edgePhase N p D r x := by
  unfold edgePhase; rw [pi r x]
  by_cases h:p r x=x
  · simp [h]
  · simp only [h,Ne.symm h,if_false]; congr 1; ring

theorem from_magnitudes [Fintype V] [DecidableEq R] [DecidableEq T]
    (n ε : ℝ) (hn : 0≤n) (hε : 0≤ε) (sumε : (n+1)*ε=1)
    (p : R → V → V) (D : R → V → ℂ) (s : R → T → V → ℤ)
    (pi : ∀ r, Function.Involutive (p r)) (uniq : ∀ {r t x}, p r x = p t x → r = t)
    (di : ∀ r x,D r x*conj (D r x) = if p r x=x then 1 else (ε:ℂ))
    (dg : ∀ r t, (∑ x,D r x*conj (D t x)) = if r=t then 2*(n:ℂ)*ε else 0)
    (sym : ∀ r t x,s r t (p r x)=s r t x) (sq : ∀ r t x,s r t x*s r t x=1)
    (sg : ∀ r t u,(∑ x, if p r x=x then (0:ℂ) else (s r t x:ℂ)*(s r u x:ℂ)) =
        if t=u then (n:ℂ)-1 else -2) :
    let U := mat p D (signedEdge n p D s)
    (∀ r t,(U r t).IsSymm ∧ U r t ∈ Matrix.unitaryGroup V ℂ) ∧
    (∀ r k t u, (U r t*(U k u)ᴴ).trace=if r=k ∧ t=u then (n:ℂ) else 0) := by
  intro U
  have rel : ((n:ℂ)+1)*ε=1 := by exact_mod_cast sumε
  let W := signedEdge n p D s
  have fx (r:R) (t:T) (x:V) (h:p r x=x) : W r t x=0 := by simp [W,signedEdge,edgePhase,h]
  have eqe (r:R) (t:T) (x:V) : W r t (p r x)=W r t x := by simp [W,signedEdge,edge_same n p D pi,sym]
  have phase (r:R) (x:V) (h:p r x≠x) :
      edgePhase n p D r x * conj (edgePhase n p D r x) = (n:ℂ)*ε ∧
      D r x * conj (edgePhase n p D r x) + edgePhase n p D r x * conj (D r (p r x)) = 0 := by
    have h1 := di r x
    have h2 := di r (p r x)
    rw [if_neg h] at h1
    rw [pi r x,if_neg (Ne.symm h)] at h2
    simpa [edgePhase,h] using pair_phase hn hε h1 h2
  have prod (r:R) (t u:T) (x:V) : W r t x*conj (W r u x) =
      ((n:ℂ)*ε) * (if p r x=x then (0:ℂ) else (s r t x:ℂ)*(s r u x:ℂ)) := by
    by_cases h:p r x=x
    · simp [h,fx r t x h]
    · rw [if_neg h,← (phase r x h).1]
      simp [W,signedEdge]; ring
  have normR (r:R) (t:T) (x:V) : D r x*conj (D r x) + W r t x*conj (W r t x)=1 := by
    rw [di,prod]
    by_cases h:p r x=x
    · simp [h]
    · have sc : (s r t x:ℂ)*(s r t x:ℂ)=1 := by exact_mod_cast sq r t x
      simp only [if_neg h,sc,mul_one]; linear_combination rel
  have crossR (r:R) (t:T) (x:V) :
      D r x*conj (W r t (p r x)) + W r t x*conj (D r (p r x))=0 := by
    rw [eqe]
    by_cases h:p r x=x
    · simp [fx r t x h]
    · simp only [W,signedEdge,map_mul,map_intCast]
      linear_combination (s r t x:ℂ)*(phase r x h).2
  have weight (r:R) (t u:T) : (∑ x,W r t x*conj (W r u x))=
      (if t=u then (n:ℂ) else 0)-2*n*ε := by
    simp_rw [prod]
    rw [← Finset.mul_sum,sg]
    by_cases h:t=u
    · rw [if_pos h,if_pos h]; linear_combination (n:ℂ)*rel
    · rw [if_neg h,if_neg h]; ring
  exact ⟨fun r t => ⟨Matching.symm p D W pi eqe r t,Matching.unitary p D W pi fx normR crossR r t⟩,
    Matching.gram p D W fx uniq _ _ dg weight⟩
end
end MO316985.Matching
end

/- SkewRows -/
section
namespace SymmetricBasis
open Matrix ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V]
abbrev Mat (V : Type*) := Matrix V V ℂ

/-- Numerator of the matrix whose rows supply the shared class diagonals. -/
theorem diagonalGram {n a b : ℝ} {Q J : Mat V}
    (ha : a * a = n * (n + 2)) (hb : b * b = n)
    (hQ : Qᴴ = -Q) (hJ : Jᴴ = J)
    (hQQ : Q * Q = J - (n : ℂ) • 1) (hJJ : J * J = (n : ℂ) • J)
    (hQJ : Q * J = 0) (hJQ : J * Q = 0) :
    let D : Mat V := (a : ℂ) • 1 + (b : ℂ) • Q + Complex.I • J
    D * Dᴴ = (((2 * n * (n + 1) : ℝ) : ℂ)) • 1 := by
  dsimp only
  have ha' : (a : ℂ) * a = n * ((n : ℂ) + 2) := by exact_mod_cast ha
  have hb' : (b : ℂ) * b = (n : ℂ) := by exact_mod_cast hb
  simp only [conjTranspose_add, conjTranspose_smul, conjTranspose_one, hQ, hJ,
    Complex.star_def, Complex.conj_ofReal, Complex.conj_I, smul_neg, neg_smul,
    add_mul, mul_add, mul_neg, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    one_mul, mul_one, hQQ, hJJ, hQJ, hJQ, smul_zero, smul_sub,
    add_zero, ha', hb']
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring_nf
  rw [Complex.I_sq, show (b : ℂ)^2 = (n : ℂ) by simpa only [pow_two] using hb']
  ring

end SymmetricBasis

namespace MO316985.Skew
open Matrix ComplexConjugate
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

def J : Matrix V V ℂ := fun _ _ => 1
def Q (f : V → V → ℤ) : Matrix V V ℂ := fun x y => (f x y : ℂ)

noncomputable def numerator (f : V → V → ℤ) (a b : ℝ) : Matrix V V ℂ :=
  (a:ℂ) • 1 + (b:ℂ) • Q f + Complex.I • J
noncomputable def diag (f : V → V → ℤ) (a b l : ℝ) (r x : V) : ℂ :=
  numerator f a b r x / (l:ℂ)

theorem diag_apply (f : V → V → ℤ) (a b l : ℝ) (r x : V) :
    diag f a b l r x = ((if r=x then (a:ℂ) else 0) + (b:ℂ)*(f r x : ℂ)+Complex.I)/(l:ℂ) := by
  simp [diag,numerator,J,Q,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.one_apply,mul_ite]

theorem rawGram {f : V → V → ℤ} {n : ℕ} {a b : ℝ}
    (card : Fintype.card V=n) (odd : ∀ x y, f x y = -f y x)
    (rs : ∀ x, ∑ z, f x z=0)
    (ov : ∀ x y, (∑ z, f x z*f y z) = (if x=y then (n:ℤ) else 0)-1)
    (ha : a*a=(n:ℝ)*(n+2)) (hb : b*b=(n:ℝ)) :
    numerator f a b * (numerator f a b)ᴴ =
      ((2*(n:ℂ)*(n+1)) • (1 : Matrix V V ℂ)) := by
  have oddC (x y : V) : (f x y : ℂ) = -(f y x : ℂ) := by exact_mod_cast odd x y
  have rsC (x : V) : (∑ z, (f x z : ℂ)) = 0 := by exact_mod_cast rs x
  have ovC (x y : V) : (∑ z, (f x z : ℂ)*(f y z : ℂ)) =
      (if x=y then (n:ℂ) else 0)-1 := by
    by_cases e:x=y <;> simpa [e] using (congrArg (fun t : ℤ => (t:ℂ)) (ov x y))
  have hQ : (Q f)ᴴ = -Q f := by ext i j; simpa [Q,Matrix.conjTranspose_apply] using oddC j i
  have hJ : (J : Matrix V V ℂ)ᴴ = J := by ext i j; simp [J,Matrix.conjTranspose_apply]
  have hQQ : Q f * Q f = J - (n:ℂ) • (1 : Matrix V V ℂ) := by
    ext x y
    simp only [Matrix.mul_apply,Q,Matrix.sub_apply,J,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    conv_lhs => arg 2; ext z; rw [oddC z y,mul_neg]
    rw [Finset.sum_neg_distrib,ovC]
    by_cases e:x=y <;> simp [e] <;> ring
  have hJJ : (J : Matrix V V ℂ) * J = (n:ℂ) • J := by
    ext x y; simp [J,Matrix.mul_apply,card,Matrix.smul_apply,smul_eq_mul]
  have hQJ : Q f * J = 0 := by ext x y; simpa [J,Q,Matrix.mul_apply] using rsC x
  have hJQ : J * Q f = 0 := by
    ext x y; simp only [J,Q,Matrix.mul_apply,Matrix.zero_apply,one_mul]
    simp_rw [show ∀ z, (f z y : ℂ) = -(f y z : ℂ) from fun z => oddC z y]
    rw [Finset.sum_neg_distrib,rsC,neg_zero]
  simpa [numerator] using SymmetricBasis.diagonalGram ha hb hQ hJ hQQ hJJ hQJ hJQ

theorem diagonalGram {f : V → V → ℤ} {n : ℕ} {a b l : ℝ}
    (raw : numerator f a b * (numerator f a b)ᴴ = ((2*(n:ℂ)*(n+1)) • (1 : Matrix V V ℂ)))
    (r s : V) :
    (∑ x, diag f a b l r x * conj (diag f a b l s x)) =
      if r=s then 2*(n:ℂ)*(n+1)/((l:ℂ)*(l:ℂ)) else 0 := by
  have ent := congrArg (fun M : Matrix V V ℂ => M r s) raw
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.one_apply,Complex.star_def] at ent
  simp only [diag,map_div₀,Complex.conj_ofReal,div_mul_div_comm,← Finset.sum_div]
  rw [ent]
  by_cases e:r=s <;> simp [e]
end MO316985.Skew
end

/- Paley -/
section
namespace MO316985.Paley
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem shiftSum {A : Type*} [AddCommMonoid A] (f : F → A) (r : F) :
    (∑ x, f (x-r)) = ∑ x, f x := (Equiv.subRight r).sum_comp f

theorem correlation (hc : ringChar F ≠ 2) (d : F) :
    (∑ x, quadraticChar F x * quadraticChar F (x+d)) =
      (if d=0 then (Fintype.card F : ℤ) else 0)-1 := by
  let χ := quadraticChar F
  change (∑ x, χ x*χ (x+d)) = _
  by_cases h:d=0
  · subst d
    have sq (x : F) : χ x * χ x = 1 - if x=0 then (1:ℤ) else 0 := by
      by_cases h:x=0
      · simp [h,χ]
      · simpa [h,pow_two,χ] using quadraticChar_sq_one h
    simp only [add_zero,sq,ite_true]
    simp [Finset.sum_sub_distrib]
  · have j := jacobiSum_nontrivial_inv (quadraticChar_ne_one hc)
    rw [(quadraticChar_isQuadratic F).inv] at j
    have m : χ (-d) * χ d = χ (-1) := by
      rw [show -d=(-1:F)*d by ring,map_mul,mul_assoc,
        ← pow_two,show χ d ^ 2 = 1 from quadraticChar_sq_one h,mul_one]
    have iden (y:F) : χ ((-d)*y) * χ ((-d)*y+d) = χ (-1)*(χ y*χ (1-y)) := by
      rw [show -d*y+d=d*(1-y) by ring,map_mul,map_mul,← m]
      ring
    calc
      (∑ x, χ x*χ (x+d)) = ∑ y, χ ((-d)*y) * χ ((-d)*y+d) :=
        (Equiv.sum_comp (Equiv.mulLeft₀ (-d) (neg_ne_zero.mpr h)) (fun x => χ x * χ (x+d))).symm
      _ = χ (-1)*jacobiSum χ χ := by simp only [iden,jacobiSum,Finset.mul_sum]
      _ = _ := by
        change quadraticChar F (-1) * jacobiSum (quadraticChar F) (quadraticChar F) = _
        rw [j,mul_neg,← pow_two,quadraticChar_sq_one (neg_ne_zero.mpr one_ne_zero),if_neg h]
        ring

theorem overlaps (hc : ringChar F ≠ 2) (r s : F) :
    (∑ z, quadraticChar F (z-r)*quadraticChar F (z-s)) =
      (if r=s then (Fintype.card F : ℤ) else 0)-1 := by
  let f (x:F) := quadraticChar F x*quadraticChar F (x+(r-s))
  have hh (x:F) : f (x-r) = quadraticChar F (x-r)*quadraticChar F (x-s) := by
    simp [f,show x-r+(r-s)=x-s by ring]
  simp_rw [← hh]
  rw [shiftSum]
  simpa [f,sub_eq_zero] using correlation hc (r-s)

def had (r s : Option F) : ℤ :=
  match r,s with
  | some x, some y => quadraticChar F (y-x) - if x=y then 1 else 0
  | _,_ => 1

theorem had_sq (i j : Option F) : had i j * had i j=1 := by
  cases i with
  | none => rfl
  | some x =>
    cases j with
    | none => rfl
    | some y =>
      by_cases h:x=y
      · simp [had,h]
      · simpa [had,h,pow_two] using quadraticChar_sq_one (sub_ne_zero.mpr (Ne.symm h))

theorem difference_odd (hm : quadraticChar F (-1) = -1) (x y : F) :
    quadraticChar F (x-y) = -quadraticChar F (y-x) := by
  rw [show x-y=(-1:F)*(y-x) by ring,map_mul,hm,neg_one_mul]

theorem had_gram (hc : ringChar F ≠ 2) (hm : quadraticChar F (-1) = -1) (a b : Option F) :
    (∑ j, had a j * had b j) = if a=b then (Fintype.card F:ℤ)+1 else 0 := by
  let χ := quadraticChar F
  have rows (r:F) : (∑ y, χ (y-r))=0 := (shiftSum χ r).trans (quadraticChar_sum_zero hc)
  have hinner (x y : F) :
      (∑ j : F, (χ (j-x) - (if x=j then 1 else 0)) *
        (χ (j-y) - (if y=j then 1 else 0))) =
      (if x=y then (Fintype.card F : ℤ)+1 else 0)-1 := by
    have ov : (∑ z, χ (z-x)*χ (z-y)) =
        (if x=y then (Fintype.card F:ℤ) else 0)-1 := overlaps hc x y
    have neg : χ (x-y) = -χ (y-x) := difference_odd hm x y
    simp [sub_mul,mul_sub,Finset.sum_sub_distrib,ite_mul,mul_ite,ov]
    by_cases eq:x=y
    · subst y; simp [χ]
    · simp [eq,Ne.symm eq,neg]
  rcases a with _|x <;> rcases b with _|y
  · simp [Fintype.sum_option,had]
  · simp [had,Finset.sum_sub_distrib]; exact rows y
  · simp [had,Finset.sum_sub_distrib]; exact rows x
  · have hsum := congrArg (1+·) (hinner x y)
    rw [show (1:ℤ)+((if x=y then (Fintype.card F:ℤ)+1 else 0)-1) =
        (if x=y then (Fintype.card F:ℤ)+1 else 0) by ring] at hsum
    simpa [had,χ] using hsum
end MO316985.Paley
end

/- MirrorSigns -/
section
namespace MO316985.Signs
open scoped BigOperators

def tensorSign (a b : Bool) : ℤ := if a && b then -1 else 1

theorem tensorSum (a b : Bool) : (∑ j : Bool, tensorSign a j * tensorSign b j) =
    (if a=b then 2 else 0) := by cases a <;> cases b <;> decide +kernel

variable {R C X : Type*} [Fintype C] [DecidableEq R]

def double (H : R → C → ℤ) (x : Bool × R) (y : Bool × C) :=
  tensorSign x.1 y.1 * H x.2 y.2

theorem doubleSq (H : R → C → ℤ) (hs : ∀ r c, H r c*H r c=1) (x : Bool × R) (y : Bool × C) :
    double H x y*double H x y=1 := by
  have one : tensorSign x.1 y.1*tensorSign x.1 y.1=1 := by
    simp [tensorSign]; split <;> decide
  calc
    _ = (tensorSign x.1 y.1*tensorSign x.1 y.1)*(H x.2 y.2*H x.2 y.2) := by unfold double; ring
    _ = 1 := by rw [one,hs,one_mul]

theorem doubleGram (H : R → C → ℤ) (k : ℤ)
    (hh : ∀ r s, (∑ c, H r c*H s c) = if r=s then k else 0) (x y : Bool × R) :
    (∑ j, double H x j * double H y j) = if x=y then 2*k else 0 := by
  rcases x with ⟨a,r⟩; rcases y with ⟨b,s⟩
  rw [Fintype.sum_prod_type]
  change (∑ j : Bool, ∑ i : C, (tensorSign a j * H r i) * (tensorSign b j * H s i)) = _
  have rr (j:Bool) (i:C) : (tensorSign a j * H r i) * (tensorSign b j * H s i) =
      (tensorSign a j * tensorSign b j) * (H r i * H s i) := by ring
  simp_rw [rr,← Finset.mul_sum,hh,← Finset.sum_mul,tensorSum]
  by_cases e:a=b <;> by_cases f:r=s <;> simp [e,f]

section Private
variable {K V : Type*} [Fintype K] [Fintype V]
variable (E : Option (K × Bool) ≃ V)

def foldLabel (v : V) : Option K := (E.symm v).map Prod.fst

theorem sum_fold (f : Option K → ℤ) :
    (∑ v, f (foldLabel E v)) = 2*(∑ j, f j) - f none := by
  rw [← E.sum_comp (fun v => f (foldLabel E v))]
  simp [foldLabel,Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_bool,
    Option.map_some,← Finset.sum_mul] <;> ring
  rw [Finset.sum_mul]

noncomputable def row (H : R → C → ℤ) (perm : Option K ≃ C) (t : R) (v : V) :=
  H t (perm (foldLabel E v)) * H t (perm none)

theorem rowSq (H : R → C → ℤ) (hs : ∀ r c, H r c*H r c=1) (perm : Option K ≃ C)
    (t : R) (v : V) : row E H perm t v * row E H perm t v = 1 := by
  unfold row
  calc
    _ = (H t (perm (foldLabel E v))*H t (perm (foldLabel E v))) *
        (H t (perm none)*H t (perm none)) := by ring
    _ = 1 := by rw [hs,hs,one_mul]

theorem rowGram (H : R → C → ℤ) (k : ℤ) (hs : ∀ r c, H r c*H r c=1)
    (hh : ∀ r s, (∑ c, H r c*H s c) = if r=s then k else 0) (perm : Option K ≃ C)
    (r s : R) :
    (∑ v, row E H perm r v * row E H perm s v) = (if r=s then 2*k else 0)-1 := by
  let f (j : Option K) := (H r (perm j)*H s (perm j))*(H r (perm none)*H s (perm none))
  have point (v:V) : row E H perm r v * row E H perm s v = f (foldLabel E v) := by
    unfold row f; ring
  have f0 : f none = 1 := by
    calc
      _ = (H r (perm none)*H r (perm none))*(H s (perm none)*H s (perm none)) := by unfold f; ring
      _ = 1 := by rw [hs,hs,one_mul]
  have full : (∑ j, f j) = if r=s then k else 0 := by
    unfold f
    rw [← Finset.sum_mul,perm.sum_comp (fun y => H r y*H s y),hh]
    by_cases eq:r=s <;> simp [eq,hs]
  simp_rw [point]
  rw [sum_fold,full,f0]
  by_cases eq:r=s <;> simp [eq]
end Private
end MO316985.Signs
end

/- HadamardFrame -/
section
namespace MO316985.HadamardFrame
open Matrix ComplexConjugate
open scoped BigOperators

structure Core (V : Type*) [Fintype V] [DecidableEq V] where
  f : V → V → ℤ
  skew : ∀ r x, f r x= -f x r
  sq : ∀ r x, r≠x → f r x*f r x=1
  sum : ∀ r, ∑ z, f r z=0
  gram : ∀ r x, (∑ z, f r z*f x z) = (if r=x then (Fintype.card V:ℤ) else 0)-1

structure Table (T : Type*) [Fintype T] [DecidableEq T] where
  h : T → T → ℤ
  sq : ∀ t j, h t j*h t j=1
  gram : ∀ t u, (∑ j,h t j*h u j)=if t=u then (Fintype.card T:ℤ) else 0

noncomputable def paleyCore (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (hc : ringChar F≠2) (hm : quadraticChar F (-1) = -1) : Core F where
  f r x := quadraticChar F (x-r)
  skew r x := Paley.difference_odd hm x r
  sq r x h := by simpa only [pow_two] using quadraticChar_sq_one (sub_ne_zero.mpr h.symm)
  sum r := (Paley.shiftSum (quadraticChar F) r).trans (quadraticChar_sum_zero hc)
  gram := Paley.overlaps hc

noncomputable def paleyTable (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (hc : ringChar F≠2) (hm : quadraticChar F (-1) = -1) : Table (Option F) where
  h := Paley.had
  sq := Paley.had_sq
  gram r s := by simpa only [Fintype.card_option,Nat.cast_add,Nat.cast_one] using Paley.had_gram hc hm r s

def double {T : Type*} [Fintype T] [DecidableEq T] (H : Table T) : Table (Bool × T) where
  h := Signs.double H.h
  sq := Signs.doubleSq H.h H.sq
  gram r s := by
    simpa only [Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat] using
      Signs.doubleGram H.h (Fintype.card T:ℤ) H.gram r s

def toPoint {n k : ℕ} [NeZero n] : Option (Fin k × Bool) → ZMod n
  | none => 0
  | some (i,b) => if b then -((i.val+1:ℕ):ZMod n) else ((i.val+1:ℕ):ZMod n)
def fromPoint {n k : ℕ} [NeZero n] (hn : n=2*k+1) (x : ZMod n) : Option (Fin k × Bool) :=
  if e:x.val=0 then none else if f:x.val≤k then some (⟨x.val-1,by omega⟩,false)
  else some (⟨2*k-x.val,by have := x.val_lt; omega⟩,true)

section
variable {n k : ℕ} [NeZero n] {T : Type*} [Fintype T] [DecidableEq T] [Nonempty T]

set_option maxHeartbeats 2000000 in
theorem existsOfTables (hn : n=2*k+1) (hc : Fintype.card T=k+1)
    (C : Core (ZMod n)) (H : Table T) (E : Option (Fin k × Bool) ≃ (ZMod n))
    (even : ∀ x, Signs.foldLabel E (-x) = Signs.foldLabel E x) (zero : Signs.foldLabel E 0=none) :
    MO316985.Basis.ExistsAt n := by
  classical
  let a := Real.sqrt ((n:ℝ)*(n+2))
  let b := Real.sqrt (n:ℝ)
  let D := Skew.diag C.f a b (n+1)
  let p (r x : (ZMod n)) := r+r-x
  let perm : Option (Fin k) ≃ T := Fintype.equivOfCardEq (by simp [hc])
  let h := Signs.row E H.h perm
  let s (r : (ZMod n)) (t : T) (x : (ZMod n)) := h t (x-r)
  have pp (r:(ZMod n)) : Function.Involutive (p r) := by intro x; dsimp [p]; ring
  have e2 : (2:(ZMod n))*((k:(ZMod n))+1)=1 := by
    have hn' : ((2*k+1:ℕ):(ZMod n))=0 := (congrArg (fun z:ℕ => (z:(ZMod n))) hn).symm.trans (ZMod.natCast_self n)
    push_cast at hn'
    linear_combination hn'
  have uniq {r t x : (ZMod n)} (e:p r x=p t x) : r=t := by
    change r+r-x=t+t-x at e
    linear_combination ((k:(ZMod n))+1)*e + (t-r)*e2
  have fx (r x:(ZMod n)) : p r x=x ↔ r=x := by
    constructor
    · intro he; apply uniq (x:=x); simpa [p] using he
    · rintro rfl; simp [p]
  have f0 (r:(ZMod n)) : C.f r r=0 := by have e := C.skew r r; omega
  have a2 : a*a=(n:ℝ)*(n+2) := by rw [← pow_two]; exact Real.sq_sqrt (by positivity)
  have b2 : b*b=(n:ℝ) := by rw [← pow_two]; exact Real.sq_sqrt (by positivity)
  have ac : (a:ℂ)^2=(n:ℂ)*(n+2) := by exact_mod_cast (show a^2=(n:ℝ)*(n+2) by simpa [pow_two] using a2)
  have bc : (b:ℂ)^2=(n:ℂ) := by exact_mod_cast (show b^2=(n:ℝ) by simpa [pow_two] using b2)
  have nz : (n:ℂ)+1≠0 := by exact_mod_cast (show (n:ℝ)+1≠0 by positivity)
  have di (r x : (ZMod n)) : D r x * conj (D r x) = if p r x=x then 1 else ((1/((n:ℝ)+1):ℝ):ℂ) := by
    simp only [fx]
    by_cases e:r=x
    · subst x
      simp [D,Skew.diag_apply,f0]
      field_simp [nz]
      linear_combination ac - Complex.I_sq
    · have q := C.sq r x e
      have q2 : (C.f r x:ℂ)^2=1 := by exact_mod_cast (show C.f r x^2=1 by simpa [pow_two] using q)
      simp [D,Skew.diag_apply,e]
      field_simp [nz]
      ring_nf
      rw [bc,q2,Complex.I_sq]; ring
  have ov (r t : (ZMod n)) : (∑ z, C.f r z*C.f t z)=(if r=t then (n:ℤ) else 0)-1 := by
    simpa only [ZMod.card] using C.gram r t
  have R := Skew.rawGram (ZMod.card n) C.skew C.sum ov a2 b2
  have dg (r t : (ZMod n)) : (∑ x, D r x*conj (D t x)) =
      if r=t then 2*(n:ℂ)*((1/((n:ℝ)+1):ℝ):ℂ) else 0 := by
    rw [show (∑ x,D r x*conj (D t x))=_ from Skew.diagonalGram (l:=(n:ℝ)+1) R r t]
    by_cases e:r=t <;> simp [e] <;> field_simp [nz]
  have sym (r : (ZMod n)) (t : T) (x : (ZMod n)) : s r t (p r x)=s r t x := by
    simp only [s,h,Signs.row,show p r x-r= -(x-r) by dsimp [p]; ring,even]
  have sq (r:(ZMod n)) (t:T) (x:(ZMod n)) : s r t x*s r t x=1 := Signs.rowSq E H.h H.sq perm t (x-r)
  have hh (t u:T) : (∑ x, h t x*h u x)=(if t=u then (n:ℤ)+1 else 0)-1 := by
    have v := Signs.rowGram E H.h (Fintype.card T:ℤ) H.sq H.gram perm t u
    have hc' : 2*(Fintype.card T:ℤ)=(n:ℤ)+1 := by rw [hc,hn]; push_cast; ring
    simpa only [hc'] using v
  have hzero (t:T) : h t 0=1 := by simp [h,Signs.row,zero,H.sq]
  have sg (r:(ZMod n)) (t u:T) : (∑ x, if p r x=x then (0:ℂ) else (s r t x:ℂ)*(s r u x:ℂ)) =
      if t=u then (n:ℂ)-1 else -2 := by
    have point (x:(ZMod n)) : (if p r x=x then (0:ℂ) else (s r t x:ℂ)*(s r u x:ℂ)) =
        (s r t x:ℂ)*(s r u x:ℂ) - if x=r then 1 else 0 := by
      simp only [fx]
      by_cases e:r=x
      · subst x; simp [s,hzero]
      · simp [e,Ne.symm e]
    have full : (∑ x,(s r t x:ℂ)*(s r u x:ℂ))=(if t=u then (n:ℂ)+1 else 0)-1 := by
      rw [show (∑ x,(s r t x:ℂ)*(s r u x:ℂ))=∑ x,(h t x:ℂ)*(h u x:ℂ) from
        (Equiv.subRight r).sum_comp (fun x => (h t x:ℂ)*(h u x:ℂ))]
      have hcc := congrArg (fun v : ℤ => (v:ℂ)) (hh t u)
      by_cases e:t=u <;> simpa [e] using hcc
    simp_rw [point]
    rw [Finset.sum_sub_distrib,full]
    by_cases e:t=u <;> norm_num [e]
  have mag := Matching.from_magnitudes (n:ℝ) (1/((n:ℝ)+1)) (by positivity) (by positivity)
    (by field_simp) p D s pp (fun h => uniq h) di dg sym sq sg
  let U (i : (ZMod n)×T) := Matching.mat p D (Matching.signedEdge n p D s) i.1 i.2
  have card : Fintype.card ((ZMod n)×T)=(n+1).choose 2 := by
    rw [Fintype.card_prod,ZMod.card,hc,Nat.choose_two_right,Nat.add_sub_cancel]
    rw [show (n+1)*n=2*(n*(k+1)) by rw [hn]; ring]
    simp
  apply MO316985.Basis.ofFamily (Nat.pos_of_ne_zero (NeZero.ne n)) (ZMod.card n) card U
    (fun i => (mag.1 i.1 i.2).1) (fun i => (mag.1 i.1 i.2).2)
  rintro ⟨r,t⟩ ⟨q,u⟩
  simpa [U] using mag.2 r q t u
end
end MO316985.HadamardFrame
end

/- Conference -/
section
namespace MO316985.HadamardFrame
open scoped BigOperators

structure Conference (X : Type*) [Fintype X] [DecidableEq X] (ε : ℤ) where
  c : X → X → ℤ
  zero : ∀ x, c x x=0
  sym : ∀ x y, c x y=ε*c y x
  sq : ∀ x y, x≠y → c x y*c x y=1
  gram : ∀ x z, (∑ j,c x j*c z j)=if x=z then (Fintype.card X:ℤ)-1 else 0

section
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

def confEntry (ε : ℤ) : Option F → Option F → ℤ
  | none, none => 0
  | none, some _ => 1
  | some _, none => ε
  | some x, some y => quadraticChar F (y-x)

noncomputable def paleyConf (hc : ringChar F≠2) {ε : ℤ} (hm : quadraticChar F (-1)=ε) :
    Conference (Option F) ε where
  c := confEntry ε
  zero x := by cases x <;> simp [confEntry]
  sym x y := by
    have h2 : ε*ε=1 := by rw [← hm,← pow_two,quadraticChar_sq_one (neg_ne_zero.mpr one_ne_zero)]
    cases x <;> cases y <;> simp [confEntry,h2]
    rename_i x y
    change quadraticChar F (y-x)=ε*quadraticChar F (x-y)
    rw [← hm,← map_mul]; congr 1; ring
  sq x y ne := by
    have h2 : ε*ε=1 := by rw [← hm,← pow_two,quadraticChar_sq_one (neg_ne_zero.mpr one_ne_zero)]
    cases x <;> cases y <;> simp_all [confEntry]
    rename_i x y
    exact (show quadraticChar F (y-x)*quadraticChar F (y-x)=1 by
      rw [← pow_two,quadraticChar_sq_one (sub_ne_zero.mpr (Ne.symm ne))])
  gram x y := by
    have h2 : ε*ε=1 := by rw [← hm,← pow_two,quadraticChar_sq_one (neg_ne_zero.mpr one_ne_zero)]
    have row (r:F) : (∑ j, quadraticChar F (j-r))=0 :=
      (Paley.shiftSum (quadraticChar F) r).trans (quadraticChar_sum_zero hc)
    cases x with
    | none =>
      cases y with
      | none => simp [Fintype.sum_option,confEntry]
      | some y => simpa [Fintype.sum_option,confEntry] using row y
    | some x =>
      cases y with
      | none => simpa [Fintype.sum_option,confEntry] using row x
      | some y =>
        have t := Paley.overlaps hc x y
        rw [Fintype.sum_option]
        change ε*ε+(∑ j,quadraticChar F (j-x)*quadraticChar F (j-y))=_
        rw [h2,t]
        by_cases e:x=y <;> simp [e]
end

section
variable {X : Type*} [Fintype X] [DecidableEq X] {ε : ℤ}

private def cell (C : Conference X ε) (a b : ℤ) (x y : X) :=
  a*C.c x y + if x=y then b else 0

private theorem cellGram (C : Conference X ε) (a b c d : ℤ) (x z : X) :
    (∑ y,cell C a b x y*cell C c d z y) =
      a*c*(if x=z then (Fintype.card X:ℤ)-1 else 0)+a*d*C.c x z+b*c*C.c z x+
      (if x=z then b*d else 0) := by
  have pt (y:X) : cell C a b x y*cell C c d z y =
      a*c*(C.c x y*C.c z y)+(if z=y then a*d*C.c x y else 0)+
      (if x=y then b*c*C.c z y else 0)+(if x=y then (if z=y then b*d else 0) else 0) := by
    unfold cell; split_ifs <;> ring
  simp only [pt,Finset.sum_add_distrib,← Finset.mul_sum,C.gram,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  by_cases h:x=z <;> simp [h,eq_comm]

private def twist (skew a b : Bool) : ℤ :=
  if skew then (if a=b then 0 else if a then -1 else 1)
  else (if a || b then -1 else 1)

private def block (C : Conference X ε) (sk : Bool) (i j : Bool × X) : ℤ :=
  cell C (Signs.tensorSign i.1 j.1) (twist sk i.1 j.1) i.2 j.2

private theorem blockGram (C : Conference X ε) (sk : Bool) (he : ε=if sk then -1 else 1)
    (i j : Bool × X) : (∑ k,block C sk i k*block C sk j k)=
      if i=j then 2*(Fintype.card X:ℤ) - if sk then 1 else 0 else 0 := by
  rcases i with ⟨a,x⟩; rcases j with ⟨b,z⟩
  rw [Fintype.sum_prod_type]
  change (∑ j : Bool, ∑ y,cell C (Signs.tensorSign a j) (twist sk a j) x y *
    cell C (Signs.tensorSign b j) (twist sk b j) z y)=_
  simp_rw [cellGram]
  by_cases ez:x=z
  · subst z; cases a <;> cases b <;> cases sk <;> simp [Fintype.sum_bool,Signs.tensorSign,twist,C.zero] <;> ring
  · have hsym := C.sym z x
    cases a <;> cases b <;> cases sk <;> simp [Fintype.sum_bool,Signs.tensorSign,twist,ez,hsym,he] <;> ring

def symmetricTable (C : Conference X 1) : Table (Bool × X) where
  h := block C false
  sq i j := by
    rcases i with ⟨a,x⟩; rcases j with ⟨b,y⟩
    by_cases e:x=y
    · subst y; cases a <;> cases b <;> simp [block,cell,twist,Signs.tensorSign,C.zero]
    · cases a <;> cases b <;> simp [block,cell,twist,Signs.tensorSign,e,C.sq x y e]
  gram r s := by simpa using blockGram C false rfl r s

def doubleSkew (C : Conference X (-1)) : Conference (Bool × X) (-1) where
  c := block C true
  zero i := by rcases i with ⟨a,x⟩; simp [block,cell,twist,C.zero]
  sym i j := by
    rcases i with ⟨a,x⟩; rcases j with ⟨b,y⟩
    by_cases e:x=y
    · subst y; cases a <;> cases b <;> simp [block,cell,twist,Signs.tensorSign,C.zero]
    · have h := C.sym x y
      cases a <;> cases b <;> simp [block,cell,twist,Signs.tensorSign,e,Ne.symm e,h]
  sq i j ne := by
    rcases i with ⟨a,x⟩; rcases j with ⟨b,y⟩
    by_cases e:x=y
    · subst y; cases a <;> cases b <;> simp_all [block,cell,twist,Signs.tensorSign,C.zero]
    · cases a <;> cases b <;> simp [block,cell,twist,Signs.tensorSign,e,C.sq x y e]
  gram x y := by simpa using blockGram C true rfl x y

def reindexConf {Y : Type*} [Fintype Y] [DecidableEq Y] (e : Y ≃ X) (C : Conference X ε) : Conference Y ε where
  c x y := C.c (e x) (e y)
  zero _ := C.zero _
  sym _ _ := C.sym _ _
  sq _ _ h := C.sq _ _ (e.injective.ne h)
  gram x z := by
    rw [e.sum_comp (fun j => C.c (e x) j*C.c (e z) j),C.gram,Fintype.card_congr e]
    simp

def excise (C : Conference (Option X) (-1)) : Core X := by
  let t (x:X) := C.c none (some x)
  have sq (x:X) : t x*t x=1 := C.sq _ _ (by simp)
  have skew (x:X) : C.c (some x) none= -t x := by simpa [t] using C.sym (some x) none
  have sums (x:X) : (∑ j,t j*C.c (some x) (some j))=0 := by
    simpa [Fintype.sum_option,C.zero,t] using C.gram none (some x)
  refine ⟨fun r x => t r*t x*C.c (some r) (some x),?_,?_,?_,?_⟩
  · intro x y; rw [C.sym (some x) (some y)]; ring
  · intro x y h
    calc
      _ = (t x*t x)*(t y*t y)*(C.c (some x) (some y)*C.c (some x) (some y)) := by ring
      _ = 1 := by rw [sq,sq,C.sq _ _ (by simpa using h)]; ring
  · intro x; simp_rw [mul_assoc]; rw [← Finset.mul_sum,sums,mul_zero]
  · intro x y
    have pt (j:X) : (t x*t j*C.c (some x) (some j))*(t y*t j*C.c (some y) (some j)) =
        (t x*t y)*(C.c (some x) (some j)*C.c (some y) (some j)) := by
      calc
        _ = (t j*t j)*((t x*t y)*(C.c (some x) (some j)*C.c (some y) (some j))) := by ring
        _ = _ := by rw [sq,one_mul]
    have h := C.gram (some x) (some y)
    simp [Fintype.sum_option,skew] at h
    simp_rw [pt]
    rw [← Finset.mul_sum]
    by_cases eq:x=y
    · subst y; simp [sq] at h ⊢; omega
    · simp [eq] at h ⊢
      have h2 : (t x*t y)*(t x*t y)=1 := by
        calc _=(t x*t x)*(t y*t y):=by ring
             _=1:=by rw [sq,sq,one_mul]
      linear_combination (t x*t y)*h - h2
end
end MO316985.HadamardFrame
end

/- HadamardOrders -/
section
namespace MO316985.HadamardOrders
open MO316985.HadamardFrame
noncomputable section

local instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 17) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 23) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 31) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 37) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 47) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 59) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 71) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 79) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 83) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 103) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 107) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 127) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 151) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 167) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 191) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 199) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 223) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 239) := ⟨by norm_num⟩

local instance (p d : ℕ) [Fact (Nat.Prime p)] : Fintype (GaloisField p d) := Fintype.ofFinite _
local instance (p d : ℕ) [Fact (Nat.Prime p)] : DecidableEq (GaloisField p d) := Classical.decEq _
private abbrev F27 := GaloisField 3 3
@[simp] private theorem card27 : Fintype.card F27=27 := by
  rw [←Nat.card_eq_fintype_card,GaloisField.card 3 3 (by decide)]; decide
private abbrev F25 := GaloisField 5 2
@[simp] private theorem card25 : Fintype.card F25=25 := by
  rw [←Nat.card_eq_fintype_card,GaloisField.card 5 2 (by decide)]; decide
private abbrev F49 := GaloisField 7 2
@[simp] private theorem card49 : Fintype.card F49=49 := by
  rw [←Nat.card_eq_fintype_card,GaloisField.card 7 2 (by decide)]; decide

set_option maxRecDepth 20000 in
private theorem charAt (F : Type*) [Field F] (p : ℕ) [CharP F p] (hp : p≠2 := by decide) :
    ringChar F≠2 := by rw [ringChar.eq F p]; exact hp

set_option maxRecDepth 20000 in
private theorem signAt (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (p : ℕ) [CharP F p] (ε : ℤ) (hp : p≠2 := by decide)
    (h : (if Fintype.card F % 2 = 0 then 0 else if Fintype.card F % 4 = 1 then 1 else -1)=ε := by
      simp [ZMod.card]) : quadraticChar F (-1)=ε := by
  rw [quadraticChar_neg_one (charAt F p hp),ZMod.χ₄_nat_eq_if_mod_four]
  exact h

private def skewTable (F : Type*) [Field F] [Fintype F] [DecidableEq F] (p : ℕ) [CharP F p]
    (hp : p≠2 := by decide)
    (h : (if Fintype.card F % 2=0 then (0:ℤ) else if Fintype.card F % 4=1 then 1 else -1)= -1 := by simp [ZMod.card]) :
    Table (Option F) := paleyTable F (charAt F p hp) (signAt F p (-1) hp h)
private def conf (F : Type*) [Field F] [Fintype F] [DecidableEq F] (p : ℕ) [CharP F p] (ε : ℤ)
    (hp : p≠2 := by decide)
    (h : (if Fintype.card F % 2=0 then (0:ℤ) else if Fintype.card F % 4=1 then 1 else -1)=ε := by simp [ZMod.card]) :
    Conference (Option F) ε := paleyConf (charAt F p hp) (signAt F p ε hp h)
private def primeCore (p : ℕ) [Fact (Nat.Prime p)] (hp : p≠2 := by decide)
    (h : (if p%2=0 then (0:ℤ) else if p%4=1 then 1 else -1)= -1 := by decide) :
    Core (ZMod p) := paleyCore _ (charAt _ p hp) (signAt _ p (-1) hp (by simpa only [ZMod.card] using h))

set_option maxRecDepth 20000 in
private theorem finiteCase {n : ℕ} [NeZero n] {T : Type*} [Fintype T] [DecidableEq T] [Nonempty T]
    (k : ℕ) (C : Core (ZMod n)) (H : Table T) (hn : n=2*k+1 := by decide)
    (hc : Fintype.card T=k+1 := by simp [Fintype.card_prod,ZMod.card])
    (E : Option (Fin k × Bool) ≃ ZMod n := by exact ⟨toPoint,fromPoint (by decide),by decide +kernel,by decide +kernel⟩)
    (he : ∀ x, Signs.foldLabel E (-x)=Signs.foldLabel E x := by decide +kernel)
    (hz : Signs.foldLabel E 0=none := by decide +kernel) : MO316985.Basis.ExistsAt n :=
  existsOfTables hn hc C H E he hz

set_option maxRecDepth 20000 in
theorem order7 : MO316985.Basis.ExistsAt 7 :=
  finiteCase 3 (primeCore 7) (skewTable (ZMod 3) 3)
set_option maxRecDepth 20000 in
theorem order23 : MO316985.Basis.ExistsAt 23 :=
  finiteCase 11 (primeCore 23) (skewTable (ZMod 11) 11)
set_option maxRecDepth 20000 in
theorem order31 : MO316985.Basis.ExistsAt 31 :=
  finiteCase 15 (primeCore 31) (double (skewTable (ZMod 7) 7))
set_option maxRecDepth 20000 in
theorem order47 : MO316985.Basis.ExistsAt 47 :=
  finiteCase 23 (primeCore 47) (skewTable (ZMod 23) 23)
set_option maxRecDepth 20000 in
theorem order55 : MO316985.Basis.ExistsAt 55 :=
  finiteCase 27 (excise (reindexConf (Fintype.equivOfCardEq (α:=Option (ZMod 55)) (β:=Bool × (Option F27)) (by simp [ZMod.card])) (doubleSkew (conf F27 3 (-1))))) (skewTable F27 3)
set_option maxRecDepth 20000 in
theorem order71 : MO316985.Basis.ExistsAt 71 :=
  finiteCase 35 (primeCore 71) (symmetricTable (conf (ZMod 17) 17 1))
set_option maxRecDepth 20000 in
theorem order79 : MO316985.Basis.ExistsAt 79 :=
  finiteCase 39 (primeCore 79) (double (skewTable (ZMod 19) 19))
set_option maxRecDepth 20000 in
theorem order95 : MO316985.Basis.ExistsAt 95 :=
  finiteCase 47 (excise (reindexConf (Fintype.equivOfCardEq (α:=Option (ZMod 95)) (β:=Bool × (Option (ZMod 47))) (by simp [ZMod.card])) (doubleSkew (conf (ZMod 47) 47 (-1))))) (skewTable (ZMod 47) 47)
set_option maxRecDepth 20000 in
theorem order103 : MO316985.Basis.ExistsAt 103 :=
  finiteCase 51 (primeCore 103) (symmetricTable (conf F25 5 1))
set_option maxRecDepth 20000 in
theorem order119 : MO316985.Basis.ExistsAt 119 :=
  finiteCase 59 (excise (reindexConf (Fintype.equivOfCardEq (α:=Option (ZMod 119)) (β:=Bool × (Option (ZMod 59))) (by simp [ZMod.card])) (doubleSkew (conf (ZMod 59) 59 (-1))))) (skewTable (ZMod 59) 59)
set_option maxRecDepth 20000 in
theorem order127 : MO316985.Basis.ExistsAt 127 :=
  finiteCase 63 (primeCore 127) (double (skewTable (ZMod 31) 31))
set_option maxRecDepth 20000 in
theorem order143 : MO316985.Basis.ExistsAt 143 :=
  finiteCase 71 (excise (reindexConf (Fintype.equivOfCardEq (α:=Option (ZMod 143)) (β:=Bool × (Option (ZMod 71))) (by simp [ZMod.card])) (doubleSkew (conf (ZMod 71) 71 (-1))))) (skewTable (ZMod 71) 71)
set_option maxRecDepth 20000 in
theorem order151 : MO316985.Basis.ExistsAt 151 :=
  finiteCase 75 (primeCore 151) (symmetricTable (conf (ZMod 37) 37 1))
set_option maxRecDepth 20000 in
theorem order167 : MO316985.Basis.ExistsAt 167 :=
  finiteCase 83 (primeCore 167) (skewTable (ZMod 83) 83)
set_option maxRecDepth 20000 in
theorem order191 : MO316985.Basis.ExistsAt 191 :=
  finiteCase 95 (primeCore 191) (double (skewTable (ZMod 47) 47))
set_option maxRecDepth 20000 in
theorem order199 : MO316985.Basis.ExistsAt 199 :=
  finiteCase 99 (primeCore 199) (symmetricTable (conf F49 7 1))
set_option maxRecDepth 20000 in
theorem order215 : MO316985.Basis.ExistsAt 215 :=
  finiteCase 107 (excise (reindexConf (Fintype.equivOfCardEq (α:=Option (ZMod 215)) (β:=Bool × (Option (ZMod 107))) (by simp [ZMod.card])) (doubleSkew (conf (ZMod 107) 107 (-1))))) (skewTable (ZMod 107) 107)
set_option maxRecDepth 20000 in
theorem order223 : MO316985.Basis.ExistsAt 223 :=
  finiteCase 111 (primeCore 223) (double (double (skewTable F27 3)))
set_option maxRecDepth 20000 in
theorem order239 : MO316985.Basis.ExistsAt 239 :=
  finiteCase 119 (primeCore 239) (double (skewTable (ZMod 59) 59))

set_option maxRecDepth 20000 in
theorem allOrders (n : ℕ) (h : n ∈ [7, 23, 31, 47, 55, 71, 79, 95, 103, 119, 127, 143, 151, 167, 191, 199, 215, 223, 239]) : MO316985.Basis.ExistsAt n := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact order7
  · exact order23
  · exact order31
  · exact order47
  · exact order55
  · exact order71
  · exact order79
  · exact order95
  · exact order103
  · exact order119
  · exact order127
  · exact order143
  · exact order151
  · exact order167
  · exact order191
  · exact order199
  · exact order215
  · exact order223
  · exact order239
end
end MO316985.HadamardOrders
end

/- Data11 -/
section
namespace MO316985.Finite11
open ChirpedFinite
abbrev n : Nat := 11
abbrev m : Nat := 6
def generator : (ZMod n)ˣ := ⟨2, 6, by decide, by decide⟩
def seed (k : Nat) : ChirpedFinite.Seed := if k=0 then .chirped ⟨0, [], 0, [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]]⟩
  else .chirped ⟨1, [], 1, [[1, 10], [2, 9], [3, 8], [4, 7], [5, 6]]⟩
def pick (i : Fin m) : Constraint := if i.val/2=0 then ⟨0,0,1,true⟩ else ⟨1,i.val/2,1,true⟩
def imag (i : Fin m) : Bool := (i.val%2==1)
def signs (j : Nat) : ℤ := ([-1, -1, 1, -1, -1, 1] : List ℤ).getD j 1
def centerRaw : List ChirpedFinite.Dyadic := [(1054100202115455,-50), (38548575542017,-46), (404003747396805,-50), (591159278580527,-50), (480430861863189,-50), (244844262019619,-49)]
def centerD (j : Nat) := centerRaw.getD j (0,0)
def rootRaw : List Gaussian := eval% ((List.range n).map (root n))
def rx (j : Nat) := rootRaw.getD j (0,0)
def values (j : Nat) := (cayley (centerD j) (signs j)).1
def slopes (j : Nat) := (cayley (centerD j) (signs j)).2
def phaseRaw : List Gaussian := eval% ((List.range m).map values)
def slopeRaw : List Gaussian := eval% ((List.range m).map slopes)
def ph (j : Nat) := phaseRaw.getD j (0,0)
def sl (j : Nat) := slopeRaw.getD j (0,0)
def vv (k d : Nat) := seedValue n rx ph d (seed k)
def dv (k d j : Nat) := seedSlope n rx sl d j (seed k)
def valueTab : List (List Gaussian) := eval% ((List.range 2).map fun k => (List.range n).map (vv k))
def v (k d : Nat) := ((valueTab.getD k []).getD d (0,0))
def f0 : List ℤ := eval% (List.ofFn fun i : Fin m => component (imag i) (sumRange n (corrTerm n 2 (pick i) v)))
def jac : List (List ℤ) := eval% (List.ofFn fun i : Fin m => List.ofFn fun j : Fin m =>
  component (imag i) (sumRange n (jacTerm n 2 (pick i) v dv j.val)))
def atf (i : Nat) := f0.getD i 0
def atJ (i j : Nat) := (jac.getD i []).getD j 0
def mat : List (List ℤ) := eval% (MO316985.Replay.precondition m scale jac)
def atA (i j : Nat) := (mat.getD i []).getD j 0
def D : ℤ := 8
def E : ℤ := eval% (((List.range m).map (stepRow n m atA atf)).foldl max 0)
def delta : ℤ := eval% (((List.range m).map (defectRow (D*scale^2) n m atA atJ)).foldl max 0)
def M : ℤ := eval% (((List.range m).map (rowWeight m atA)).foldl max 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem root_ok : ∀ d : Fin n, rx d.val = root n d.val := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem phases_ok : ∀ j : Fin m, ph j.val=values j.val ∧ sl j.val=slopes j.val := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem values_ok : ∀ k : Fin 2, ∀ d : Fin n, v k.val d.val=vv k.val d.val := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem signs_ok : ∀ j : Fin m, signs j.val=1 ∨ signs j.val= -1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem pick_ok : ∀ i : Fin m, (pick i).left < 2 ∧ (pick i).right < 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem f_ok : ∀ i : Fin m, component (imag i) (sumRange n (corrTerm n 2 (pick i) v))=atf i.val := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem row_ok : ∀ i : Fin m, stepRow n m atA atf i.val ≤ E ∧
    defectRow (D * scale^2) n m atA atJ i.val ≤ delta ∧ rowWeight m atA i.val ≤ M := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem include_ok : contraction delta M < D*scale^2 ∧ E*radiusDen+contraction delta M<D*scale^2 := by decide +kernel
private abbrev jacRow (i : Fin m) := ∀ j : Fin m,
  component (imag i) (sumRange n (jacTerm n 2 (pick i) v dv j.val))=atJ i.val j.val
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem jac_ok (i : Fin m) : jacRow i := by
  fin_cases i <;> (as_aux_lemma => decide +kernel)
end MO316985.Finite11
end

/- Exact11 -/
section
namespace MO316985.Finite11
open ChirpedAnalyticDrift ChirpedAnalyticDrift.ReplayBridge ChirpedBasisEndpoint
abbrev sign (i : Fin m) := signs i.val
private def per (a : ℕ) := if a=0 then 1 else (n-1)/2
private def orbit (i : Fin m) := if i.val=0 then (0,0) else (1,i.val-1)
private def constraint (k : ℕ) : ChirpedFinite.Constraint :=
  if k=0 then ⟨0,0,1,true⟩ else ⟨1,k,1,true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem valid : ∀ a : Fin 2, ValidSeed n m (seed a.val) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem spec (a : Fin 2) : n=73 ∨ ∃ c, seed a.val=.chirped c := by
  right; fin_cases a <;> exact ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem exactZero : ∃ x, residual sign (replayRows generator pick imag seed) x=0 :=
  MO316985.Replay.hasZero (count:=2) (by decide) generator 2 rfl pick imag seed
    signs centerD rx ph sl v dv atf atJ atA D E delta M valid spec pick_ok signs_ok
    root_ok phases_ok (fun a d => ⟨values_ok a d,fun _ => rfl⟩) f_ok jac_ok
    (by decide) (by decide) (by decide) (by decide) row_ok include_ok

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem odom : ∀ i : Fin m, (orbit i).1<2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem evenCoord : ∀ a : Fin 2, ∀ l : ZMod n,
    (pullback (m:=m) (seed a.val)).coord (-l) = (pullback (m:=m) (seed a.val)).coord l := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem stab : ∀ a : Fin 2,
    shiftedChirp generator (per a.val) (seed a.val)=(chirp (seed a.val):ZMod n) ∧
    ∀ l : ZMod n, (pullback (m:=m) (seed a.val)).coord ((generator^per a.val).mulLeft l) =
      (pullback (m:=m) (seed a.val)).coord l := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem projections : ∀ k : Fin (m/2),
    HasRow pick imag (constraint k.val) false ∧ HasRow pick imag (constraint k.val) true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem coverage : ∀ i j : Fin m, i≠j →
    CoveredPair per (fun k : Fin (m/2) => constraint k.val) (orbit i) (orbit j) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem order11 : MO316985.Basis.ExistsAt 11 := by
  obtain ⟨x,hx⟩ := exactZero
  refine assemble_at generator sign seed orbit x (by decide) signs_ok
    (fun i => evenCoord ⟨_,odom i⟩) ?_ (by rw [Fintype.card_prod,Fintype.card_fin,ZMod.card]; decide)
  have periodic (i : Fin m) :=
    seed_period generator (per (orbit i).1) sign (seed (orbit i).1) x
      (stab ⟨_,odom i⟩).1 (stab ⟨_,odom i⟩).2
  have recorded (k : Fin (m/2)) := recorded_gram_zero generator sign seed pick imag x
    (constraint k.val) hx (projections k).1 (Or.inl (projections k).2)
  exact fun _ _ h => gram_zero_of_coverage generator per _ orbit constraint (m/2)
    periodic recorded coverage h

end MO316985.Finite11
end

/- Data19 -/
section
namespace MO316985.Finite19
open ChirpedFinite
abbrev n : Nat := 19
abbrev m : Nat := 10
def generator : (ZMod n)ˣ := ⟨2, 10, by decide, by decide⟩
def seed (k : Nat) : ChirpedFinite.Seed := if k=0 then .chirped ⟨0, [], 0, [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]]⟩
  else .chirped ⟨1, [], 1, [[1, 18], [2, 17], [3, 16], [4, 15], [5, 14], [6, 13], [7, 12], [8, 11], [9, 10]]⟩
def pick (i : Fin m) : Constraint := if i.val/2=0 then ⟨0,0,1,true⟩ else ⟨1,i.val/2,1,true⟩
def imag (i : Fin m) : Bool := (i.val%2==1)
def signs (j : Nat) : ℤ := ([1, 1, -1, -1, 1, -1, -1, -1, -1, 1] : List ℤ).getD j 1
def centerRaw : List ChirpedFinite.Dyadic := [(-134909617342495,-48), (-10057414911219,-45), (-279439386277713,-48), (-9549372947445,-46), (-171553336892163,-50), (99485310001603,-50), (-401443998739869,-49), (-44377600010841,-47), (186236420644395,-48), (-86021626480631,-49)]
def centerD (j : Nat) := centerRaw.getD j (0,0)
def rootRaw : List Gaussian := eval% ((List.range n).map (root n))
def rx (j : Nat) := rootRaw.getD j (0,0)
def values (j : Nat) := (cayley (centerD j) (signs j)).1
def slopes (j : Nat) := (cayley (centerD j) (signs j)).2
def phaseRaw : List Gaussian := eval% ((List.range m).map values)
def slopeRaw : List Gaussian := eval% ((List.range m).map slopes)
def ph (j : Nat) := phaseRaw.getD j (0,0)
def sl (j : Nat) := slopeRaw.getD j (0,0)
def vv (k d : Nat) := seedValue n rx ph d (seed k)
def dv (k d j : Nat) := seedSlope n rx sl d j (seed k)
def valueTab : List (List Gaussian) := eval% ((List.range 2).map fun k => (List.range n).map (vv k))
def v (k d : Nat) := ((valueTab.getD k []).getD d (0,0))
def f0 : List ℤ := eval% (List.ofFn fun i : Fin m => component (imag i) (sumRange n (corrTerm n 2 (pick i) v)))
def jac : List (List ℤ) := eval% (List.ofFn fun i : Fin m => List.ofFn fun j : Fin m =>
  component (imag i) (sumRange n (jacTerm n 2 (pick i) v dv j.val)))
def atf (i : Nat) := f0.getD i 0
def atJ (i j : Nat) := (jac.getD i []).getD j 0
def mat : List (List ℤ) := eval% (MO316985.Replay.precondition m scale jac)
def atA (i j : Nat) := (mat.getD i []).getD j 0
def D : ℤ := 8
def E : ℤ := eval% (((List.range m).map (stepRow n m atA atf)).foldl max 0)
def delta : ℤ := eval% (((List.range m).map (defectRow (D*scale^2) n m atA atJ)).foldl max 0)
def M : ℤ := eval% (((List.range m).map (rowWeight m atA)).foldl max 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem root_ok : ∀ d : Fin n, rx d.val = root n d.val := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem phases_ok : ∀ j : Fin m, ph j.val=values j.val ∧ sl j.val=slopes j.val := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem values_ok : ∀ k : Fin 2, ∀ d : Fin n, v k.val d.val=vv k.val d.val := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem signs_ok : ∀ j : Fin m, signs j.val=1 ∨ signs j.val= -1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem pick_ok : ∀ i : Fin m, (pick i).left < 2 ∧ (pick i).right < 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem f_ok : ∀ i : Fin m, component (imag i) (sumRange n (corrTerm n 2 (pick i) v))=atf i.val := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem row_ok : ∀ i : Fin m, stepRow n m atA atf i.val ≤ E ∧
    defectRow (D * scale^2) n m atA atJ i.val ≤ delta ∧ rowWeight m atA i.val ≤ M := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem include_ok : contraction delta M < D*scale^2 ∧ E*radiusDen+contraction delta M<D*scale^2 := by decide +kernel
private abbrev jacRow (i : Fin m) := ∀ j : Fin m,
  component (imag i) (sumRange n (jacTerm n 2 (pick i) v dv j.val))=atJ i.val j.val
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem jac_ok (i : Fin m) : jacRow i := by
  fin_cases i <;> (as_aux_lemma => decide +kernel)
end MO316985.Finite19
end

/- Exact19 -/
section
namespace MO316985.Finite19
open ChirpedAnalyticDrift ChirpedAnalyticDrift.ReplayBridge ChirpedBasisEndpoint
abbrev sign (i : Fin m) := signs i.val
private def per (a : ℕ) := if a=0 then 1 else (n-1)/2
private def orbit (i : Fin m) := if i.val=0 then (0,0) else (1,i.val-1)
private def constraint (k : ℕ) : ChirpedFinite.Constraint :=
  if k=0 then ⟨0,0,1,true⟩ else ⟨1,k,1,true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem valid : ∀ a : Fin 2, ValidSeed n m (seed a.val) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem spec (a : Fin 2) : n=73 ∨ ∃ c, seed a.val=.chirped c := by
  right; fin_cases a <;> exact ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem exactZero : ∃ x, residual sign (replayRows generator pick imag seed) x=0 :=
  MO316985.Replay.hasZero (count:=2) (by decide) generator 2 rfl pick imag seed
    signs centerD rx ph sl v dv atf atJ atA D E delta M valid spec pick_ok signs_ok
    root_ok phases_ok (fun a d => ⟨values_ok a d,fun _ => rfl⟩) f_ok jac_ok
    (by decide) (by decide) (by decide) (by decide) row_ok include_ok

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem odom : ∀ i : Fin m, (orbit i).1<2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem evenCoord : ∀ a : Fin 2, ∀ l : ZMod n,
    (pullback (m:=m) (seed a.val)).coord (-l) = (pullback (m:=m) (seed a.val)).coord l := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem stab : ∀ a : Fin 2,
    shiftedChirp generator (per a.val) (seed a.val)=(chirp (seed a.val):ZMod n) ∧
    ∀ l : ZMod n, (pullback (m:=m) (seed a.val)).coord ((generator^per a.val).mulLeft l) =
      (pullback (m:=m) (seed a.val)).coord l := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem projections : ∀ k : Fin (m/2),
    HasRow pick imag (constraint k.val) false ∧ HasRow pick imag (constraint k.val) true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem coverage : ∀ i j : Fin m, i≠j →
    CoveredPair per (fun k : Fin (m/2) => constraint k.val) (orbit i) (orbit j) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem order19 : MO316985.Basis.ExistsAt 19 := by
  obtain ⟨x,hx⟩ := exactZero
  refine assemble_at generator sign seed orbit x (by decide) signs_ok
    (fun i => evenCoord ⟨_,odom i⟩) ?_ (by rw [Fintype.card_prod,Fintype.card_fin,ZMod.card]; decide)
  have periodic (i : Fin m) :=
    seed_period generator (per (orbit i).1) sign (seed (orbit i).1) x
      (stab ⟨_,odom i⟩).1 (stab ⟨_,odom i⟩).2
  have recorded (k : Fin (m/2)) := recorded_gram_zero generator sign seed pick imag x
    (constraint k.val) hx (projections k).1 (Or.inl (projections k).2)
  exact fun _ _ h => gram_zero_of_coverage generator per _ orbit constraint (m/2)
    periodic recorded coverage h

end MO316985.Finite19
end

/- Data35 -/
section
namespace MO316985.Finite35
open ChirpedFinite
abbrev n : Nat := 35
abbrev m : Nat := 32
def generator : (ZMod n)ˣ := ⟨2, 18, by decide, by decide⟩
def layouts : List ChirpedFinite.Chirp := [
  ⟨0,[],0,[[1, 2, 3, 4, 6, 8, 9, 11, 12, 13, 16, 17, 18, 19, 22, 23, 24, 26, 27, 29, 31, 32, 33, 34], [5, 10, 15, 20, 25, 30], [7, 14, 21, 28]]⟩,
  ⟨1,[],3,[[1, 34], [2, 33], [3, 32], [4, 31], [5, 30], [6, 29], [7, 28], [8, 27], [9, 26], [10, 25], [11, 24], [12, 23], [13, 22], [14, 21], [15, 20], [16, 19], [17, 18]]⟩,
  ⟨25,[],20,[[1, 6, 8, 13, 22, 27, 29, 34], [2, 9, 12, 16, 19, 23, 26, 33], [3, 4, 11, 17, 18, 24, 31, 32], [5, 30], [7, 14, 21, 28], [10, 25], [15, 20]]⟩,
  ⟨14,[],27,[[1, 4, 6, 9, 11, 16, 19, 24, 26, 29, 31, 34], [2, 3, 8, 12, 13, 17, 18, 22, 23, 27, 32, 33], [5, 10, 15, 20, 25, 30], [7, 28], [14, 21]]⟩]
def seed (k : ℕ) : ChirpedFinite.Seed := .chirped (layouts.getD k default)
def constraints : List Constraint := [⟨0,0,1,true⟩, ⟨0,0,2,true⟩, ⟨0,0,3,true⟩, ⟨1,11,1,true⟩, ⟨1,7,1,true⟩, ⟨1,10,1,true⟩, ⟨1,0,2,true⟩, ⟨1,6,1,false⟩, ⟨1,0,3,true⟩, ⟨1,9,1,true⟩, ⟨1,11,2,true⟩, ⟨1,4,1,true⟩, ⟨1,11,3,true⟩, ⟨1,10,2,true⟩, ⟨2,0,3,true⟩, ⟨2,11,2,true⟩, ⟨3,11,3,false⟩]
def cons (k : ℕ) := constraints.getD k default
def rowMap : List (ℕ × Bool) := [(0,false), (0,true), (1,false), (1,true), (2,false), (2,true), (3,false), (3,true), (4,false), (4,true), (5,false), (5,true), (6,false), (6,true), (7,false), (8,false), (8,true), (9,false), (9,true), (10,false), (10,true), (11,false), (11,true), (12,false), (12,true), (13,false), (13,true), (14,false), (14,true), (15,false), (15,true), (16,false)]
def pick (i : Fin m) := cons (rowMap.getD i.val default).1
def imag (i : Fin m) := (rowMap.getD i.val default).2
def signs (j : Nat) : ℤ := ([1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, 1, 1, 1, -1, -1, 1, 1, -1, 1, -1, -1, 1, -1, -1, 1, -1, 1, -1, -1, -1, -1] : List ℤ).getD j 1
def centerRaw : List ChirpedFinite.Dyadic := [(409612907528309,-49), (261936961816225,-48), (39812183506737,-48), (-193300784695163,-50), (287043140742147,-50), (-200830939850137,-48), (722717465087351,-50), (-617117028678553,-50), (-39401527192167,-49), (-107119078222363,-50), (48102988353561,-49), (-923512035524627,-50), (-520830988312929,-50), (285493599372519,-50), (1099135181228831,-50), (-38530564952369,-49), (283531148549665,-49), (74883182406977,-48), (-494989451155227,-50), (-155377711578143,-50), (-135119495638349,-48), (314726166865165,-49), (3624232667785,-49), (22813665453323,-49), (372933039235885,-50), (190568900195181,-48), (894752363218759,-50), (341076410300089,-50), (276347681312087,-49), (-483567851386223,-49), (-430562182352867,-50), (593468992121313,-50)]
def centerD (j : Nat) := centerRaw.getD j (0,0)
def rootRaw : List Gaussian := eval% ((List.range n).map (root n))
def rx (j : Nat) := rootRaw.getD j (0,0)
def values (j : Nat) := (cayley (centerD j) (signs j)).1
def slopes (j : Nat) := (cayley (centerD j) (signs j)).2
def phaseRaw : List Gaussian := eval% ((List.range m).map values)
def slopeRaw : List Gaussian := eval% ((List.range m).map slopes)
def ph (j : Nat) := phaseRaw.getD j (0,0)
def sl (j : Nat) := slopeRaw.getD j (0,0)
def vv (k d : Nat) := seedValue n rx ph d (seed k)
def dv (k d j : Nat) := seedSlope n rx sl d j (seed k)
def valueTab : List (List Gaussian) := eval% ((List.range 4).map fun k => (List.range n).map (vv k))
def v (k d : Nat) := ((valueTab.getD k []).getD d (0,0))
def f0 : List ℤ := eval% (List.ofFn fun i : Fin m => component (imag i) (sumRange n (corrTerm n 2 (pick i) v)))
def jac : List (List ℤ) := eval% (List.ofFn fun i : Fin m => List.ofFn fun j : Fin m =>
  component (imag i) (sumRange n (jacTerm n 2 (pick i) v dv j.val)))
def atf (i : Nat) := f0.getD i 0
def atJ (i j : Nat) := (jac.getD i []).getD j 0
def mat : List (List ℤ) := eval% (MO316985.Replay.precondition m scale jac)
def atA (i j : Nat) := (mat.getD i []).getD j 0
def D : ℤ := 8
def E : ℤ := eval% (((List.range m).map (stepRow n m atA atf)).foldl max 0)
def delta : ℤ := eval% (((List.range m).map (defectRow (D*scale^2) n m atA atJ)).foldl max 0)
def M : ℤ := eval% (((List.range m).map (rowWeight m atA)).foldl max 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem root_ok : ∀ d : Fin n, rx d.val = root n d.val := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem phases_ok : ∀ j : Fin m, ph j.val=values j.val ∧ sl j.val=slopes j.val := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem values_ok : ∀ k : Fin 4, ∀ d : Fin n, v k.val d.val=vv k.val d.val := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem signs_ok : ∀ j : Fin m, signs j.val=1 ∨ signs j.val= -1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem pick_ok : ∀ i : Fin m, (pick i).left < 4 ∧ (pick i).right < 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem f_ok : ∀ i : Fin m, component (imag i) (sumRange n (corrTerm n 2 (pick i) v))=atf i.val := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem row_ok : ∀ i : Fin m, stepRow n m atA atf i.val ≤ E ∧
    defectRow (D * scale^2) n m atA atJ i.val ≤ delta ∧ rowWeight m atA i.val ≤ M := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem include_ok : contraction delta M < D*scale^2 ∧ E*radiusDen+contraction delta M<D*scale^2 := by decide +kernel
private abbrev jacRow (i : Fin m) := ∀ j : Fin m,
  component (imag i) (sumRange n (jacTerm n 2 (pick i) v dv j.val))=atJ i.val j.val
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem jac_ok (i : Fin m) : jacRow i := by
  fin_cases i <;> (as_aux_lemma => decide +kernel)
end MO316985.Finite35
end

/- Exact35 -/
section
namespace MO316985.Finite35
open ChirpedAnalyticDrift ChirpedAnalyticDrift.ReplayBridge ChirpedBasisEndpoint
private abbrev sign (i : Fin m) := signs i.val
private def per (a : ℕ) := ([1, 12, 3, 2] : List ℕ).getD a 1
private def orb (i : Fin 18) := ([(0, 0), (1, 0), (1, 1), (1, 5), (1, 2), (2, 0), (1, 6), (3, 0), (1, 3), (1, 10), (2, 1), (1, 8), (1, 7), (1, 9), (3, 1), (2, 2), (1, 4), (1, 11)] : List (ℕ × ℕ)).getD i.val (0,0)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem valid : ∀ k : Fin 4, ValidSeed n m (seed k.val) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem exactZero : ∃ x, residual sign (replayRows generator pick imag seed) x=0 :=
  MO316985.Replay.hasZero (count:=4) (by decide) generator 2 rfl pick imag seed
    signs centerD rx ph sl v dv atf atJ atA D E delta M valid (fun _ => Or.inr ⟨_,rfl⟩) pick_ok signs_ok
    root_ok phases_ok (fun a d => ⟨values_ok a d,fun _ => rfl⟩) f_ok jac_ok
    (by decide) (by decide) (by decide) (by decide) row_ok include_ok

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem domain : ∀ i : Fin 18, (orb i).1 < 4 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem seedDomain : ∀ i : Fin 17, (cons i.val).left < 4 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem evenCoord : ∀ a : Fin 4, ∀ l : ZMod n,
    (pullback (m:=m) (seed a.val)).coord (-l) = (pullback (m:=m) (seed a.val)).coord l := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem stab : ∀ a : Fin 4,
    shiftedChirp generator (per a.val) (seed a.val)=(chirp (seed a.val):ZMod n) ∧
    ∀ l : ZMod n, (pullback (m:=m) (seed a.val)).coord ((generator^per a.val).mulLeft l) =
      (pullback (m:=m) (seed a.val)).coord l := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem projections : ∀ k : Fin 17, let c:=cons k.val
    HasRow pick imag c false ∧ (HasRow pick imag c true ∨
      c.left=c.right ∧ (c.power+c.power)%per c.left=0) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem coverage : ∀ i j : Fin 18, i≠j →
    shiftCoverage 17 12 per cons (orb i) (orb j) := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem order35 : MO316985.Basis.ExistsAt 35 := by
  obtain ⟨x,hx⟩ := exactZero
  refine assemble_at generator sign seed orb x (by decide) signs_ok
    (fun i => evenCoord ⟨_,domain i⟩) ?_ (by rw [Fintype.card_prod,Fintype.card_fin,ZMod.card]; decide)
  have periodic (i : Fin 4) :=
    seed_period generator (per i.val) sign (seed i.val) x (stab i).1 (stab i).2
  have recorded (k : Fin 17) : recordedGram generator (fun a => baseSeed sign (seed a) x) (cons k.val)=0 := by
    obtain ⟨hr,hi⟩ := projections k
    apply recorded_gram_zero generator sign seed pick imag x (cons k.val) hx hr
    rcases hi with hi | ⟨he,hp⟩
    · exact Or.inl hi
    · refine Or.inr ⟨he,?_⟩
      rw [shift_mod generator _ _ (periodic ⟨_,seedDomain k⟩),hp,shift_zero]
  exact fun _ _ h => orthCovered generator per _ orb cons 17 12
    (fun i => periodic ⟨_,domain i⟩) recorded coverage h

end MO316985.Finite35
end

/- Data43 -/
section
namespace MO316985.Finite43
open ChirpedFinite
abbrev n : Nat := 43
abbrev m : Nat := 22
def generator : (ZMod n)ˣ := ⟨3, 29, by decide, by decide⟩
def seed (k : Nat) : ChirpedFinite.Seed := if k=0 then .chirped ⟨0, [], 0, [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42]]⟩
  else .chirped ⟨1, [], 1, [[1, 42], [2, 41], [3, 40], [4, 39], [5, 38], [6, 37], [7, 36], [8, 35], [9, 34], [10, 33], [11, 32], [12, 31], [13, 30], [14, 29], [15, 28], [16, 27], [17, 26], [18, 25], [19, 24], [20, 23], [21, 22]]⟩
def pick (i : Fin m) : Constraint := if i.val/2=0 then ⟨0,0,1,true⟩ else ⟨1,i.val/2,1,true⟩
def imag (i : Fin m) : Bool := (i.val%2==1)
def signs (j : Nat) : ℤ := ([-1, 1, 1, 1, 1, -1, -1, 1, -1, 1, -1, -1, -1, -1, -1, 1, 1, -1, 1, 1, -1, -1] : List ℤ).getD j 1
def centerRaw : List ChirpedFinite.Dyadic := [(485830424805899,-49), (-461990106266033,-50), (454291161242123,-50), (85196557834013,-49), (-467219616571449,-50), (116623213309271,-48), (304695018283855,-50), (62356152670467,-49), (-63034036375511,-48), (604275947594073,-50), (460911334872765,-50), (-19213432935385,-46), (-1051806097004821,-50), (10832648954151,-48), (-330107392251123,-49), (-1061593088069959,-50), (-153598634178903,-48), (216868888329697,-49), (-1062774353488783,-50), (-161606113649711,-50), (-765204765543793,-50), (-50974797536057,-47)]
def centerD (j : Nat) := centerRaw.getD j (0,0)
def rootRaw : List Gaussian := eval% ((List.range n).map (root n))
def rx (j : Nat) := rootRaw.getD j (0,0)
def values (j : Nat) := (cayley (centerD j) (signs j)).1
def slopes (j : Nat) := (cayley (centerD j) (signs j)).2
def phaseRaw : List Gaussian := eval% ((List.range m).map values)
def slopeRaw : List Gaussian := eval% ((List.range m).map slopes)
def ph (j : Nat) := phaseRaw.getD j (0,0)
def sl (j : Nat) := slopeRaw.getD j (0,0)
def vv (k d : Nat) := seedValue n rx ph d (seed k)
def dv (k d j : Nat) := seedSlope n rx sl d j (seed k)
def valueTab : List (List Gaussian) := eval% ((List.range 2).map fun k => (List.range n).map (vv k))
def v (k d : Nat) := ((valueTab.getD k []).getD d (0,0))
def f0 : List ℤ := eval% (List.ofFn fun i : Fin m => component (imag i) (sumRange n (corrTerm n 3 (pick i) v)))
def jac : List (List ℤ) := eval% (List.ofFn fun i : Fin m => List.ofFn fun j : Fin m =>
  component (imag i) (sumRange n (jacTerm n 3 (pick i) v dv j.val)))
def atf (i : Nat) := f0.getD i 0
def atJ (i j : Nat) := (jac.getD i []).getD j 0
def mat : List (List ℤ) := eval% (MO316985.Replay.precondition m scale jac)
def atA (i j : Nat) := (mat.getD i []).getD j 0
def D : ℤ := 8
def E : ℤ := eval% (((List.range m).map (stepRow n m atA atf)).foldl max 0)
def delta : ℤ := eval% (((List.range m).map (defectRow (D*scale^2) n m atA atJ)).foldl max 0)
def M : ℤ := eval% (((List.range m).map (rowWeight m atA)).foldl max 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem root_ok : ∀ d : Fin n, rx d.val = root n d.val := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem phases_ok : ∀ j : Fin m, ph j.val=values j.val ∧ sl j.val=slopes j.val := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem values_ok : ∀ k : Fin 2, ∀ d : Fin n, v k.val d.val=vv k.val d.val := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem signs_ok : ∀ j : Fin m, signs j.val=1 ∨ signs j.val= -1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem pick_ok : ∀ i : Fin m, (pick i).left < 2 ∧ (pick i).right < 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem f_ok : ∀ i : Fin m, component (imag i) (sumRange n (corrTerm n 3 (pick i) v))=atf i.val := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem row_ok : ∀ i : Fin m, stepRow n m atA atf i.val ≤ E ∧
    defectRow (D * scale^2) n m atA atJ i.val ≤ delta ∧ rowWeight m atA i.val ≤ M := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem include_ok : contraction delta M < D*scale^2 ∧ E*radiusDen+contraction delta M<D*scale^2 := by decide +kernel
private abbrev jacRow (i : Fin m) := ∀ j : Fin m,
  component (imag i) (sumRange n (jacTerm n 3 (pick i) v dv j.val))=atJ i.val j.val
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem jac_ok (i : Fin m) : jacRow i := by
  fin_cases i <;> (as_aux_lemma => decide +kernel)
end MO316985.Finite43
end

/- Exact43 -/
section
namespace MO316985.Finite43
open ChirpedAnalyticDrift ChirpedAnalyticDrift.ReplayBridge ChirpedBasisEndpoint
abbrev sign (i : Fin m) := signs i.val
private def per (a : ℕ) := if a=0 then 1 else (n-1)/2
private def orbit (i : Fin m) := if i.val=0 then (0,0) else (1,i.val-1)
private def constraint (k : ℕ) : ChirpedFinite.Constraint :=
  if k=0 then ⟨0,0,1,true⟩ else ⟨1,k,1,true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem valid : ∀ a : Fin 2, ValidSeed n m (seed a.val) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem spec (a : Fin 2) : n=73 ∨ ∃ c, seed a.val=.chirped c := by
  right; fin_cases a <;> exact ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem exactZero : ∃ x, residual sign (replayRows generator pick imag seed) x=0 :=
  MO316985.Replay.hasZero (count:=2) (by decide) generator 3 rfl pick imag seed
    signs centerD rx ph sl v dv atf atJ atA D E delta M valid spec pick_ok signs_ok
    root_ok phases_ok (fun a d => ⟨values_ok a d,fun _ => rfl⟩) f_ok jac_ok
    (by decide) (by decide) (by decide) (by decide) row_ok include_ok

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem odom : ∀ i : Fin m, (orbit i).1<2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem evenCoord : ∀ a : Fin 2, ∀ l : ZMod n,
    (pullback (m:=m) (seed a.val)).coord (-l) = (pullback (m:=m) (seed a.val)).coord l := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem stab : ∀ a : Fin 2,
    shiftedChirp generator (per a.val) (seed a.val)=(chirp (seed a.val):ZMod n) ∧
    ∀ l : ZMod n, (pullback (m:=m) (seed a.val)).coord ((generator^per a.val).mulLeft l) =
      (pullback (m:=m) (seed a.val)).coord l := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem projections : ∀ k : Fin (m/2),
    HasRow pick imag (constraint k.val) false ∧ HasRow pick imag (constraint k.val) true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem coverage : ∀ i j : Fin m, i≠j →
    CoveredPair per (fun k : Fin (m/2) => constraint k.val) (orbit i) (orbit j) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem order43 : MO316985.Basis.ExistsAt 43 := by
  obtain ⟨x,hx⟩ := exactZero
  refine assemble_at generator sign seed orbit x (by decide) signs_ok
    (fun i => evenCoord ⟨_,odom i⟩) ?_ (by rw [Fintype.card_prod,Fintype.card_fin,ZMod.card]; decide)
  have periodic (i : Fin m) :=
    seed_period generator (per (orbit i).1) sign (seed (orbit i).1) x
      (stab ⟨_,odom i⟩).1 (stab ⟨_,odom i⟩).2
  have recorded (k : Fin (m/2)) := recorded_gram_zero generator sign seed pick imag x
    (constraint k.val) hx (projections k).1 (Or.inl (projections k).2)
  exact fun _ _ h => gram_zero_of_coverage generator per _ orbit constraint (m/2)
    periodic recorded coverage h

end MO316985.Finite43
end

/- Data59 -/
section
namespace MO316985.Finite59
open ChirpedFinite
abbrev n : Nat := 59
abbrev m : Nat := 30
def generator : (ZMod n)ˣ := ⟨2, 30, by decide, by decide⟩
def seed (k : Nat) : ChirpedFinite.Seed := if k=0 then .chirped ⟨0, [], 0, [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58]]⟩
  else .chirped ⟨1, [], 1, [[1, 58], [2, 57], [3, 56], [4, 55], [5, 54], [6, 53], [7, 52], [8, 51], [9, 50], [10, 49], [11, 48], [12, 47], [13, 46], [14, 45], [15, 44], [16, 43], [17, 42], [18, 41], [19, 40], [20, 39], [21, 38], [22, 37], [23, 36], [24, 35], [25, 34], [26, 33], [27, 32], [28, 31], [29, 30]]⟩
def pick (i : Fin m) : Constraint := if i.val/2=0 then ⟨0,0,1,true⟩ else ⟨1,i.val/2,1,true⟩
def imag (i : Fin m) : Bool := (i.val%2==1)
def signs (j : Nat) : ℤ := ([1, -1, -1, 1, -1, -1, 1, -1, -1, 1, 1, 1, -1, 1, -1, 1, -1, -1, 1, -1, -1, 1, 1, 1, -1, -1, -1, 1, -1, 1] : List ℤ).getD j 1
def centerRaw : List ChirpedFinite.Dyadic := [(11268982908879,-46), (-9416099525315,-44), (-28159491164607,-50), (462058598335495,-49), (-281731208119627,-49), (102955079024819,-50), (-366573508884197,-49), (111321925423837,-47), (23894615641065,-47), (-101859299728603,-48), (-134838389073007,-49), (561858852516195,-49), (-231227137186523,-50), (361505020742705,-50), (-389243207751113,-49), (-428960399944215,-50), (-410791962601619,-49), (-996959737059487,-50), (-258347849603263,-50), (103525525946491,-48), (-65046425302309,-46), (-21159391400739,-47), (-29976209886977,-49), (-573459530483433,-50), (458583017342671,-50), (-33745903154251,-50), (748255443169203,-50), (-145042972198571,-49), (-594061456903901,-50), (-117636153690539,-48)]
def centerD (j : Nat) := centerRaw.getD j (0,0)
def rootRaw : List Gaussian := eval% ((List.range n).map (root n))
def rx (j : Nat) := rootRaw.getD j (0,0)
def values (j : Nat) := (cayley (centerD j) (signs j)).1
def slopes (j : Nat) := (cayley (centerD j) (signs j)).2
def phaseRaw : List Gaussian := eval% ((List.range m).map values)
def slopeRaw : List Gaussian := eval% ((List.range m).map slopes)
def ph (j : Nat) := phaseRaw.getD j (0,0)
def sl (j : Nat) := slopeRaw.getD j (0,0)
def vv (k d : Nat) := seedValue n rx ph d (seed k)
def dv (k d j : Nat) := seedSlope n rx sl d j (seed k)
def valueTab : List (List Gaussian) := eval% ((List.range 2).map fun k => (List.range n).map (vv k))
def v (k d : Nat) := ((valueTab.getD k []).getD d (0,0))
def f0 : List ℤ := eval% (List.ofFn fun i : Fin m => component (imag i) (sumRange n (corrTerm n 2 (pick i) v)))
def jac : List (List ℤ) := eval% (List.ofFn fun i : Fin m => List.ofFn fun j : Fin m =>
  component (imag i) (sumRange n (jacTerm n 2 (pick i) v dv j.val)))
def atf (i : Nat) := f0.getD i 0
def atJ (i j : Nat) := (jac.getD i []).getD j 0
def mat : List (List ℤ) := eval% (MO316985.Replay.precondition m scale jac)
def atA (i j : Nat) := (mat.getD i []).getD j 0
def D : ℤ := 8
def E : ℤ := eval% (((List.range m).map (stepRow n m atA atf)).foldl max 0)
def delta : ℤ := eval% (((List.range m).map (defectRow (D*scale^2) n m atA atJ)).foldl max 0)
def M : ℤ := eval% (((List.range m).map (rowWeight m atA)).foldl max 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem root_ok : ∀ d : Fin n, rx d.val = root n d.val := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem phases_ok : ∀ j : Fin m, ph j.val=values j.val ∧ sl j.val=slopes j.val := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem values_ok : ∀ k : Fin 2, ∀ d : Fin n, v k.val d.val=vv k.val d.val := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem signs_ok : ∀ j : Fin m, signs j.val=1 ∨ signs j.val= -1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem pick_ok : ∀ i : Fin m, (pick i).left < 2 ∧ (pick i).right < 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem f_ok : ∀ i : Fin m, component (imag i) (sumRange n (corrTerm n 2 (pick i) v))=atf i.val := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem row_ok : ∀ i : Fin m, stepRow n m atA atf i.val ≤ E ∧
    defectRow (D * scale^2) n m atA atJ i.val ≤ delta ∧ rowWeight m atA i.val ≤ M := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem include_ok : contraction delta M < D*scale^2 ∧ E*radiusDen+contraction delta M<D*scale^2 := by decide +kernel
private abbrev jacRow (i : Fin m) := ∀ j : Fin m,
  component (imag i) (sumRange n (jacTerm n 2 (pick i) v dv j.val))=atJ i.val j.val
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem jac_ok (i : Fin m) : jacRow i := by
  fin_cases i <;> (as_aux_lemma => decide +kernel)
end MO316985.Finite59
end

/- Exact59 -/
section
namespace MO316985.Finite59
open ChirpedAnalyticDrift ChirpedAnalyticDrift.ReplayBridge ChirpedBasisEndpoint
abbrev sign (i : Fin m) := signs i.val
private def per (a : ℕ) := if a=0 then 1 else (n-1)/2
private def orbit (i : Fin m) := if i.val=0 then (0,0) else (1,i.val-1)
private def constraint (k : ℕ) : ChirpedFinite.Constraint :=
  if k=0 then ⟨0,0,1,true⟩ else ⟨1,k,1,true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem valid : ∀ a : Fin 2, ValidSeed n m (seed a.val) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem spec (a : Fin 2) : n=73 ∨ ∃ c, seed a.val=.chirped c := by
  right; fin_cases a <;> exact ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem exactZero : ∃ x, residual sign (replayRows generator pick imag seed) x=0 :=
  MO316985.Replay.hasZero (count:=2) (by decide) generator 2 rfl pick imag seed
    signs centerD rx ph sl v dv atf atJ atA D E delta M valid spec pick_ok signs_ok
    root_ok phases_ok (fun a d => ⟨values_ok a d,fun _ => rfl⟩) f_ok jac_ok
    (by decide) (by decide) (by decide) (by decide) row_ok include_ok

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem odom : ∀ i : Fin m, (orbit i).1<2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem evenCoord : ∀ a : Fin 2, ∀ l : ZMod n,
    (pullback (m:=m) (seed a.val)).coord (-l) = (pullback (m:=m) (seed a.val)).coord l := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem stab : ∀ a : Fin 2,
    shiftedChirp generator (per a.val) (seed a.val)=(chirp (seed a.val):ZMod n) ∧
    ∀ l : ZMod n, (pullback (m:=m) (seed a.val)).coord ((generator^per a.val).mulLeft l) =
      (pullback (m:=m) (seed a.val)).coord l := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem projections : ∀ k : Fin (m/2),
    HasRow pick imag (constraint k.val) false ∧ HasRow pick imag (constraint k.val) true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem coverage : ∀ i j : Fin m, i≠j →
    CoveredPair per (fun k : Fin (m/2) => constraint k.val) (orbit i) (orbit j) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem order59 : MO316985.Basis.ExistsAt 59 := by
  obtain ⟨x,hx⟩ := exactZero
  refine assemble_at generator sign seed orbit x (by decide) signs_ok
    (fun i => evenCoord ⟨_,odom i⟩) ?_ (by rw [Fintype.card_prod,Fintype.card_fin,ZMod.card]; decide)
  have periodic (i : Fin m) :=
    seed_period generator (per (orbit i).1) sign (seed (orbit i).1) x
      (stab ⟨_,odom i⟩).1 (stab ⟨_,odom i⟩).2
  have recorded (k : Fin (m/2)) := recorded_gram_zero generator sign seed pick imag x
    (constraint k.val) hx (projections k).1 (Or.inl (projections k).2)
  exact fun _ _ h => gram_zero_of_coverage generator per _ orbit constraint (m/2)
    periodic recorded coverage h

end MO316985.Finite59
end

/- Parent -/
section
namespace SymmetricUnitaryParent
open SymmetricUnitaryGoal SymmetricUnitaryPairs SymmetricUnitaryCoverage

theorem finiteCases (n : ℕ) (h : n ∈ small) : At n := by
  by_cases a : n ∈ ([11,19,35,43,59] : List ℕ)
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at a
    rcases a with rfl|rfl|rfl|rfl|rfl
    · exact MO316985.Finite11.order11
    · exact MO316985.Finite19.order19
    · exact MO316985.Finite35.order35
    · exact MO316985.Finite43.order43
    · exact MO316985.Finite59.order59
  · apply MO316985.HadamardOrders.allOrders
    simp [small] at h
    simp at a ⊢
    tauto

theorem oneModFour (n : ℕ) (h : n%4=1) : At n := by
  by_cases one : n%8=1
  · exact SymmetricUnitaryDesign.allOne n one
  by_cases low : n=5
  · subst n; exact MO316985.Five.order5
  obtain ⟨k,rfl⟩ : ∃ k, n=13+8*k := ⟨(n-13)/8,by omega⟩
  exact SymmetricUnitaryFivePlacement.allFive k

theorem all (n : ℕ) (positive : 0<n) : At n := by
  apply cover At even oneModFour threeTwelve finiteCases
  · intro t h ht hh
    exact fromStrong (sixFamilies t h ht hh)
  · exact ⟨fromStrong sixteen,fromStrong twenty⟩
  · intro u e he odd _ bound
    exact fromStrong (nineFamilies u e odd he bound)
  · exact positive

end SymmetricUnitaryParent
end

theorem oma_root_main_mo_316985 : type_of% @OMA.S_mo_316985.main := SymmetricUnitaryParent.all

/-- The root holds for every n > 0; step H2 is the odd case n % 2 = 1. -/
theorem OMA.solution : OMA.R_mo_316985_R1.H2 := by
  intro n hn _
  exact oma_root_main_mo_316985 n hn
