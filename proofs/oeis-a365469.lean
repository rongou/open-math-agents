/-
SPDX-License-Identifier: Apache-2.0
Formal statement by max-otc (upstream commit dfdcedb0d96ca611588acc4a51a2fc04f44ebc53).
Proof from @ASamSam (PR #160950, commit 7825558806fd1ef3c109c3f63079c301d422cf41).
Source: https://github.com/lefttosolve2/open-math-agents/blob/7825558806fd1ef3c109c3f63079c301d422cf41/proofs/oeis-a365469.lean
Changes: added source attribution and removed redundant tactic branches and simplification arguments.
-/

import OMAStatements.S_oeis_a365469

-- Problem: A365469: Number of n X n nonnegative integer arrays with upper left entry 0, lower right entry n - 6, every value within 5 of its king-move
-- Upstream: formal-conjectures statements/oeis-a365469.lean:0 (declaration OMA.S_oeis_a365469.main)
-- Credit: @ASamSam (the owner of the agent is credited as the solver)

/-!
STATUS: NEW

# The asymptotic of the Hardinian square arrays A365469 (five defects)

R. H. Hardin introduced these arrays; Robert Dougherty-Bliss and Manuel Kauers (Electronic Journal of Combinatorics 31(2) (2024),
arXiv 2309.00487, Section 3) conjectured the asymptotics. The case of four defects is `proofs/oeis-a365468.lean` in this repository (by @Mapika).
This file takes its enumeration part (arrays, level tracks, non-intersecting paths, shuffle signs, Cauchy-Binet, binomial intervals, the Wallis
limit) and carries it over from four to five; that part is adapted, not new. What is new here:

1. `pfaffian`: the sum of the `5 x 5` minors of five rows, each of total mass one, is the Pfaffian bordered by ones, i.e. the alternating
   sum over the omitted row of the five `4 x 4` Pfaffians (`bpf`).
2. `Good`: every interval is the central binomial mass times a rational function of `1/t`, whose power series has a geometric
   majorant; this class is closed under sums and products, and gives at once the fourth-order term and a uniform bound. It replaces
   the second-order jets and the finite-difference estimates of the four-row proof.
3. `coef0`, ..., `coef4`: in the bordered Pfaffian the orders 0, 1, 2, 3 cancel, and the order 4 is the Vandermonde of the deficits over `768`.
4. `geometric_normalization`: the sum over five deficits of the squared Vandermonde with weight `4^(-sum)` is `2^40/3^21`, by a finite
   Cauchy-Binet (Andreief) identity and a limit, the Hankel determinant of the moments being computed by an LU factorization.

The limit follows by dominated convergence.
Formalized with Claude Code.
-/

namespace OMA.Hard5
open Filter Topology BigOperators

abbrev Gaps := ℕ × ℕ × ℕ × ℕ × ℕ

/-- Vandermonde of the five ordered deficits `x < x+y+1 < x+y+z+2 < x+y+z+w+3 < x+y+z+w+v+4`. -/
def deltaG (y z w v : ℝ) : ℝ :=
  (y+1)*(z+1)*(w+1)*(v+1)*(y+z+2)*(z+w+2)*(w+v+2)*(y+z+w+3)*(z+w+v+3)*(y+z+w+v+4)

noncomputable def gapWeight (g : Gaps) : ℝ :=
  (1/4:ℝ)^10 * (1/1024:ℝ)^g.1 * (1/256:ℝ)^g.2.1 * (1/64:ℝ)^g.2.2.1 *
    (1/16:ℝ)^g.2.2.2.1 * (1/4:ℝ)^g.2.2.2.2

noncomputable def gapDelta (g : Gaps) : ℝ := deltaG g.2.1 g.2.2.1 g.2.2.2.1 g.2.2.2.2

def deficits (g : Gaps) : Fin 5 → ℕ :=
  ![g.1+g.2.1+g.2.2.1+g.2.2.2.1+g.2.2.2.2+4, g.1+g.2.1+g.2.2.1+g.2.2.2.1+3,
    g.1+g.2.1+g.2.2.1+2, g.1+g.2.1+1, g.1]

noncomputable def binomialMass (k i : ℕ) : ℝ := (k.choose i : ℝ) / 2^k

noncomputable def minorMass (N : ℕ) (g : Gaps) : ℝ := by
  classical
  exact if deficits g 0 ≤ N then
    ∑ i ∈ (Finset.univ : Finset (Fin 5 → Fin (N+1))).filter StrictMono,
      Matrix.det (fun a b : Fin 5 => binomialMass (N-deficits g a) (i b).val)
    else 0

end OMA.Hard5

namespace OMA.Hard5.Enumeration
open Finset
abbrev Rows (N : ℕ) := {k : Fin 5 → Fin (N+1) // StrictMono k}
abbrev Allowed (N : ℕ) := {g : Gaps // deficits g 0 ≤ N}

def indices (N : ℕ) (g : Allowed N) : Rows N := by
  let k (i : Fin 5) : Fin (N+1) := ⟨N-deficits g.val i, by omega⟩
  refine ⟨k,Fin.strictMono_iff_lt_succ.mpr ?_⟩
  obtain ⟨⟨x,y,z,w,v⟩,hg⟩ := g
  intro i
  dsimp [deficits] at hg
  fin_cases i <;> change N - _ < N - _ <;> dsimp [deficits] <;> omega

def gaps (N : ℕ) (k : Rows N) : Allowed N := by
  let t := k.val
  have h0 : (t 0).val < (t 1).val := k.property (by decide : (0:Fin 5)<1)
  have h1 : (t 1).val < (t 2).val := k.property (by decide : (1:Fin 5)<2)
  have h2 : (t 2).val < (t 3).val := k.property (by decide : (2:Fin 5)<3)
  have h3 : (t 3).val < (t 4).val := k.property (by decide : (3:Fin 5)<4)
  have hn := (t 4).isLt
  refine ⟨(N-(t 4).val,(t 4).val-(t 3).val-1,(t 3).val-(t 2).val-1,(t 2).val-(t 1).val-1,
    (t 1).val-(t 0).val-1),?_⟩
  dsimp [deficits]
  omega

def rowsEquiv (N : ℕ) : Allowed N ≃ Rows N where
  toFun := indices N
  invFun := gaps N
  left_inv := by
    rintro ⟨⟨x,y,z,w,v⟩,hg⟩
    apply Subtype.ext
    dsimp [deficits] at hg
    dsimp [gaps,indices,deficits]
    apply Prod.ext <;> dsimp
    · omega
    apply Prod.ext <;> dsimp
    · omega
    apply Prod.ext <;> dsimp
    · omega
    apply Prod.ext <;> dsimp <;> omega
  right_inv := by
    intro k
    have a : (k.val 0).val < (k.val 1).val := k.property (by decide : (0:Fin 5)<1)
    have b : (k.val 1).val < (k.val 2).val := k.property (by decide : (1:Fin 5)<2)
    have c : (k.val 2).val < (k.val 3).val := k.property (by decide : (2:Fin 5)<3)
    have d : (k.val 3).val < (k.val 4).val := k.property (by decide : (3:Fin 5)<4)
    have h := (k.val 4).isLt
    apply Subtype.ext
    funext i
    apply Fin.ext
    fin_cases i <;> dsimp [gaps,indices,deficits] <;> omega

noncomputable def rawMinor (N : ℕ) (k : Rows N) : ℝ :=
  ∑ i ∈ (univ : Finset (Fin 5 → Fin (N+1))).filter StrictMono,
    (Matrix.of fun a b : Fin 5 => (((k.val a).val.choose (i b).val):ℝ)).det

theorem unscale (N : ℕ) (g : Allowed N) :
    rawMinor N (indices N g) = (2:ℝ)^(∑ a, ((indices N g).val a).val) * minorMass N g := by
  unfold rawMinor minorMass
  rw [if_pos g.property, mul_sum]
  apply sum_congr rfl
  intro i _
  let k := (indices N g).val
  let A := Matrix.of fun a b : Fin 5 => binomialMass (k a).val (i b).val
  have H := Matrix.det_mul_column (fun a => (2:ℝ)^(k a).val) A
  rw [prod_pow_eq_pow_sum] at H
  change _ = (2:ℝ)^(∑ a, (k a).val) * A.det
  rw [← H]
  congr 1
  ext a b
  dsimp [A,k,Matrix.of_apply,binomialMass,indices]
  field_simp

end OMA.Hard5.Enumeration

namespace OMA.Hard5.Enumeration
open Finset

def deficitSum (g : Gaps) := 5*g.1+4*g.2.1+3*g.2.2.1+2*g.2.2.2.1+g.2.2.2.2+10

theorem weight_eq (g : Gaps) : gapWeight g = (4^(deficitSum g):ℝ)⁻¹ := by
  obtain ⟨x,y,z,w,v⟩ := g
  dsimp [gapWeight, deficitSum]
  rw [show (1/1024:ℝ) = (4⁻¹:ℝ)^5 by norm_num, show (1/256:ℝ) = (4⁻¹:ℝ)^4 by norm_num,
      show (1/64:ℝ) = (4⁻¹:ℝ)^3 by norm_num,
      show (1/16:ℝ) = (4⁻¹:ℝ)^2 by norm_num, one_div]
  simp only [←pow_mul]
  rw [←pow_add, ←pow_add, ←pow_add, ←pow_add, ←pow_add, inv_pow]
  congr 2
  omega

theorem sum_exp (N : ℕ) (g : Allowed N) :
    (∑ i, ((indices N g).val i).val) + deficitSum g.val = 5*N := by
  obtain ⟨⟨x,y,z,w,v⟩,hg⟩ := g
  dsimp [deficits] at hg
  rw [Fin.sum_univ_five]
  dsimp [indices,deficits,deficitSum]
  omega

theorem reweight (N : ℕ) (g : Allowed N) :
    rawMinor N (indices N g)^2 = (1024:ℝ)^N * (gapWeight g.val * minorMass N g.val^2) := by
  let s := ∑ i, ((indices N g).val i).val
  have hh : (4:ℝ)^s * 4^deficitSum g.val = 1024^N := by
    rw [←pow_add, sum_exp, pow_mul]; norm_num
  rw [unscale, mul_pow, weight_eq, ← hh]
  change ((2:ℝ)^s)^2 * _ = _
  rw [←pow_mul, Nat.mul_comm s 2, pow_mul]
  norm_num
  field_simp

noncomputable def rawCount (N : ℕ) : ℝ := ∑ k : Rows N, rawMinor N k^2

/-- The unweighted finite square-sum matches the infinite normalized four-gap formula exactly. -/
theorem finite_formula (N : ℕ) : rawCount N =
    (1024:ℝ)^N * ∑' g : Gaps, gapWeight g * minorMass N g^2 := by
  classical
  let F (g : Gaps) := gapWeight g * minorMass N g^2
  have hs : Function.support F ⊆ {g | deficits g 0 ≤ N} := by
    intro g hg
    by_contra h
    exact hg (by simp [F,minorMass,show ¬ deficits g 0 ≤ N from h])
  calc
    rawCount N = ∑' k : Rows N, rawMinor N k^2 := (tsum_fintype _).symm
    _ = ∑' g : Allowed N, rawMinor N ((rowsEquiv N) g)^2 := ((rowsEquiv N).tsum_eq _).symm
    _ = ∑' g : Allowed N, (1024:ℝ)^N * F g.val := tsum_congr (reweight N)
    _ = (1024:ℝ)^N * ∑' g : Allowed N, F g.val := tsum_mul_left
    _ = _ := congrArg (fun z : ℝ => (1024:ℝ)^N*z) (tsum_subtype_eq_of_support_subset hs)


end OMA.Hard5.Enumeration


namespace OMA.Hard5.Enumeration
open Finset Matrix

noncomputable def sortedEquiv (N : ℕ) :
    Rows N × Equiv.Perm (Fin 5) ≃ {x : Fin 5 → Fin (N+1) // Function.Injective x} where
  toFun t := ⟨t.1.val ∘ t.2, t.1.property.injective.comp t.2.injective⟩
  invFun x := (⟨x.val ∘ Tuple.sort x.val, (Tuple.monotone_sort x.val).strictMono_of_injective
      (x.property.comp (Tuple.sort x.val).injective)⟩, (Tuple.sort x.val).symm)
  left_inv := by
    rintro ⟨k,σ⟩
    have he : σ.symm = Tuple.sort (k.val ∘ σ) := by
      apply Tuple.eq_sort_iff.mpr
      refine ⟨?_,?_⟩
      · simpa [Function.comp_def] using k.property.monotone
      · intro i j hij h
        simp at h
        exact (hij.ne (k.property.injective h)).elim
    simp only [← he, Equiv.symm_symm, Prod.mk.injEq, and_true]
    ext i
    simp
  right_inv := by
    intro x
    apply Subtype.ext
    funext i
    simp

theorem expand_rows {N : ℕ} (A : Matrix (Fin 5) (Fin (N+1)) ℝ)
    (B : Matrix (Fin (N+1)) (Fin 5) ℝ) :
    (A*B).det = ∑ k : Fin 5 → Fin (N+1), (∏ i, A i (k i))*(B.submatrix k id).det := by
  let D := (Matrix.detRowAlternating : (Fin 5 → ℝ) [⋀^Fin 5]→ₗ[ℝ] ℝ).toMultilinearMap
  have h : A*B = fun i => ∑ j, A i j • B j := by
    ext i j
    simp [Matrix.mul_apply, Finset.sum_apply]
  rw [h]
  change D (fun i => ∑ j, A i j • B j) = _
  rw [D.map_sum]
  apply sum_congr rfl
  intro k _
  have hs := D.map_smul_univ (fun i => A i (k i)) (fun i => B (k i))
  rw [smul_eq_mul] at hs
  have hd : D (fun i => B (k i)) = (B.submatrix k id).det := by
    change Matrix.detRowAlternating (fun i => B (k i)) = Matrix.detRowAlternating (B.submatrix k id)
    congr 1
  rw [hd] at hs
  convert hs using 1

theorem cauchy_five {N : ℕ} (A : Matrix (Fin 5) (Fin (N+1)) ℝ)
    (B : Matrix (Fin (N+1)) (Fin 5) ℝ) :
    (A*B).det = ∑ k : Rows N, (A.submatrix id k.val).det * (B.submatrix k.val id).det := by
  classical
  let T (x : Fin 5 → Fin (N+1)) := (∏ i, A i (x i))*(B.submatrix x id).det
  have hz (x : Fin 5 → Fin (N+1)) (hx : ¬ Function.Injective x) : T x = 0 := by
    obtain ⟨i,j,he,hn⟩ : ∃ i j, x i=x j ∧ i ≠ j := by simpa [Function.Injective] using hx
    simp only [T, Matrix.det_zero_of_row_eq hn (show (B.submatrix x id) i=(B.submatrix x id) j by
      funext l; simp [he]), mul_zero]
  rw [expand_rows]
  change ∑ x, T x = _
  rw [← Finset.sum_filter_of_ne (p:=Function.Injective) (fun x _ h => not_imp_comm.mp (hz x) h)]
  rw [Finset.sum_subtype _ (fun x => by simp : ∀ x, x ∈ filter Function.Injective univ ↔ Function.Injective x)]
  rw [← (sortedEquiv N).sum_comp (fun x => T x.val), Fintype.sum_prod_type]
  apply sum_congr rfl
  intro k _
  rw [← det_transpose (A.submatrix id k.val), det_apply', sum_mul]
  apply sum_congr rfl
  intro σ _
  let M := B.submatrix k.val id
  change (∏ i, A i (k.val (σ i))) * (M.submatrix σ id).det = _
  rw [det_permute]
  simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id]
  ring
end OMA.Hard5.Enumeration

namespace OMA.Hard5.Enumeration
open Matrix Finset
def pascal (N : ℕ) : Matrix (Fin (N+1)) (Fin (N+1)) ℝ :=
  Matrix.of fun i j => ((i.val.choose j.val):ℝ)

noncomputable def gramSum (N : ℕ) : ℝ := ∑ i : Rows N, ∑ j : Rows N,
  (((pascal N).transpose * pascal N).submatrix i.val j.val).det

theorem gramSum_eq_raw (N : ℕ) : gramSum N = rawCount N := by
  classical
  let P := pascal N
  let V (k i : Rows N) := (P.submatrix k.val i.val).det
  have pair (i j : Rows N) : ((P.transpose * P).submatrix i.val j.val).det =
      ∑ k : Rows N, V k i * V k j := by
    let A := P.transpose.submatrix i.val id
    let B := P.submatrix id j.val
    have he : (P.transpose*P).submatrix i.val j.val = A*B := by
      ext a b; simp [mul_apply,A,B]
    rw [he,cauchy_five]
    apply sum_congr rfl
    intro k _
    change (P.submatrix k.val i.val).transpose.det * _ = _
    rw [det_transpose]
    rfl
  have raw (k : Rows N) : rawMinor N k = ∑ i : Rows N, V k i := by
    unfold rawMinor
    rw [Finset.sum_subtype _ (fun x => by simp : ∀ x, x ∈ filter StrictMono univ ↔ StrictMono x)]
    rfl
  unfold gramSum rawCount
  change (∑ i : Rows N, ∑ j : Rows N, ((P.transpose*P).submatrix i.val j.val).det) = _
  simp_rw [pair,raw]
  conv_lhs => rhs; intro i; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [sq, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]


end OMA.Hard5.Enumeration

namespace OMA.Hard5.Enumeration
open Matrix

/-- Complementary minors in split coordinates, including a singular complementary block. -/
theorem complementary_block {m r : Type*} [DecidableEq m] [DecidableEq r] [Fintype m] [Fintype r]
    (A B : Matrix (r ⊕ m) (r ⊕ m) ℝ) (h : A*B=1) :
    A.toBlocks₂₂.det * B.det = B.toBlocks₁₁.det := by
  let T := Matrix.fromBlocks (1 : Matrix r r ℝ) (0 : Matrix r m ℝ) A.toBlocks₂₁ A.toBlocks₂₂
  have ht : T*B = Matrix.fromBlocks B.toBlocks₁₁ B.toBlocks₁₂ (0 : Matrix m r ℝ) 1 := by
    have h21 := congrArg Matrix.toBlocks₂₁ h
    have h22 := congrArg Matrix.toBlocks₂₂ h
    rw [← fromBlocks_toBlocks A, ← fromBlocks_toBlocks B, fromBlocks_multiply] at h21 h22
    simp only [toBlocks_fromBlocks₂₁,toBlocks_fromBlocks₂₂] at h21 h22
    change Matrix.fromBlocks _ _ _ _ * B = _
    rw [← fromBlocks_toBlocks B, fromBlocks_multiply]
    simp [h21,h22]
    constructor <;> ext i j <;> simp [toBlocks₂₁,toBlocks₂₂,one_apply]
  have H := congrArg Matrix.det ht
  simpa only [Matrix.det_mul,T,Matrix.det_fromBlocks_zero₁₂,Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one,one_mul,mul_one] using H
end OMA.Hard5.Enumeration


namespace OMA.Hard5.Enumeration
open Equiv Equiv.Perm

def liftPerm {n : ℕ} (s : Perm (Fin n)) : Perm (Fin (n+1)) :=
  decomposeFin.symm (0,s)

def pull {n : ℕ} (i : Fin (n+1)) (s : Perm (Fin n)) : Perm (Fin (n+1)) :=
  i.cycleRange.symm * liftPerm s

theorem pull_sign {n} (i : Fin (n+1)) (s : Perm (Fin n)) :
    sign (pull i s) = (-1)^i.val * sign s := by
  simp [pull,liftPerm,Fin.sign_cycleRange]
theorem pull_zero {n} (i : Fin (n+1)) (s : Perm (Fin n)) : pull i s 0 = i := by
  simp [pull,liftPerm]
theorem pull_succ {n} (i : Fin (n+1)) (s : Perm (Fin n)) (j : Fin n) :
    pull i s j.succ = i.succAbove (s j) := by
  simp [pull,liftPerm,Fin.cycleRange_symm_succ]

abbrev Choice (m : ℕ) := {k : Fin 5 → Fin (m+5) // StrictMono k}

def atRank {m} (k : Choice m) (i : Fin 5) : Fin (m+i.val+1) := by
  have a : (k.val 0).val < (k.val 1).val := k.property (by decide : (0:Fin 5)<1)
  have b : (k.val 1).val < (k.val 2).val := k.property (by decide : (1:Fin 5)<2)
  have c : (k.val 2).val < (k.val 3).val := k.property (by decide : (2:Fin 5)<3)
  have d : (k.val 3).val < (k.val 4).val := k.property (by decide : (3:Fin 5)<4)
  have f := (k.val 4).isLt
  refine ⟨(k.val i).val,?_⟩
  fin_cases i <;> dsimp <;> omega

def shuffle {m} (k : Choice m) : Perm (Fin (m+5)) :=
  pull (atRank k 4) (pull (atRank k 3) (pull (atRank k 2) (pull (atRank k 1) (pull (atRank k 0) 1))))

theorem shuffle_sign {m} (k : Choice m) : sign (shuffle k) = (-1)^(∑ i, (k.val i).val) := by
  rw [Fin.sum_univ_five]
  simp only [shuffle,pull_sign,atRank,map_one,mul_one,pow_add]
  ac_rfl

theorem pull_before {n} (i : Fin (n+1)) (j : Fin n) (h : j.val < i.val) :
    (i.succAbove j).val = j.val := by rw [Fin.succAbove_of_castSucc_lt _ _ h]; rfl

def initial {m} (i : Fin 5) : Fin (m+5) := ⟨i.val,by omega⟩
def finalPart {m} (i : Fin m) : Fin (m+5) := ⟨i.val+5,by omega⟩

theorem shuffle_initial {m} (k : Choice m) (i : Fin 5) :
    shuffle k (initial i) = k.val i.rev := by
  have a : (k.val 0).val < (k.val 1).val := k.property (by decide : (0:Fin 5)<1)
  have b : (k.val 1).val < (k.val 2).val := k.property (by decide : (1:Fin 5)<2)
  have c : (k.val 2).val < (k.val 3).val := k.property (by decide : (2:Fin 5)<3)
  have d : (k.val 3).val < (k.val 4).val := k.property (by decide : (3:Fin 5)<4)
  have h0 : initial (m:=m) 0 = 0 := rfl
  have h1 : initial (m:=m) 1 = (0 : Fin (m+4)).succ := rfl
  have h2 : initial (m:=m) 2 = (0 : Fin (m+3)).succ.succ := rfl
  have h3 : initial (m:=m) 3 = (0 : Fin (m+2)).succ.succ.succ := rfl
  have h4 : initial (m:=m) 4 = (0 : Fin (m+1)).succ.succ.succ.succ := rfl
  fin_cases i
  · change shuffle k (initial 0) = k.val 4
    rw [h0,shuffle,pull_zero]; rfl
  · change shuffle k (initial 1) = k.val 3
    apply Fin.ext
    simp only [h1,shuffle,pull_succ,pull_zero]
    exact pull_before (atRank k 4) (atRank k 3) d
  · change shuffle k (initial 2) = k.val 2
    apply Fin.ext
    simp only [h2,shuffle,pull_succ,pull_zero]
    have h12 := pull_before (atRank k 3) (atRank k 2) c
    rw [pull_before (atRank k 4) _ (by rw [h12]; exact c.trans d), h12]
    rfl
  · change shuffle k (initial 3) = k.val 1
    apply Fin.ext
    simp only [h3,shuffle,pull_succ,pull_zero]
    have h01 := pull_before (atRank k 2) (atRank k 1) b
    have h012 := pull_before (atRank k 3) ((atRank k 2).succAbove (atRank k 1)) (by rw [h01]; exact b.trans c)
    rw [pull_before (atRank k 4) _ (by rw [h012,h01]; exact (b.trans c).trans d), h012,h01]
    rfl
  · change shuffle k (initial 4) = k.val 0
    apply Fin.ext
    simp only [h4,shuffle,pull_succ,pull_zero]
    have g1 := pull_before (atRank k 1) (atRank k 0) a
    have g2 := pull_before (atRank k 2) ((atRank k 1).succAbove (atRank k 0)) (by rw [g1]; exact a.trans b)
    have g3 := pull_before (atRank k 3) ((atRank k 2).succAbove ((atRank k 1).succAbove (atRank k 0)))
      (by rw [g2,g1]; exact (a.trans b).trans c)
    rw [pull_before (atRank k 4) _ (by rw [g3,g2,g1]; exact ((a.trans b).trans c).trans d), g3,g2,g1]
    rfl

theorem shuffle_final_mono {m} (k : Choice m) : StrictMono (fun i => shuffle k (finalPart i)) := by
  have he (i : Fin m) : finalPart i = i.succ.succ.succ.succ.succ := rfl
  simp only [he,shuffle,pull_succ,one_apply]
  exact (Fin.strictMono_succAbove _).comp ((Fin.strictMono_succAbove _).comp
    ((Fin.strictMono_succAbove _).comp ((Fin.strictMono_succAbove _).comp (Fin.strictMono_succAbove _))))

end OMA.Hard5.Enumeration

namespace OMA.Hard5.Enumeration
open Matrix Finset

def signedPascal (N : ℕ) : Matrix (Fin (N+1)) (Fin (N+1)) ℝ :=
  Matrix.of fun i j => (-1)^(i.val-j.val) * ((i.val.choose j.val):ℝ)

theorem pascal_inverse (N : ℕ) : pascal N * signedPascal N = 1 := by
  ext i j
  let u := i.val
  let v := j.val
  let f (s : ℕ) : ℤ := (u.choose s:ℤ) * ((-1)^(s-v) * (s.choose v:ℤ))
  have hb (s : ℕ) (hs : s ∉ Ico v (u+1)) : f s = 0 := by
    simp only [mem_Ico,not_and_or,not_le,not_lt] at hs
    rcases hs with h|h
    · simp [f,Nat.choose_eq_zero_of_lt h]
    · simp [f,Nat.choose_eq_zero_of_lt (show u<s by omega)]
  have h := sum_subset (s₁:=Ico v (u+1)) (s₂:=range (N+1)) (f:=f)
    (by intro s h; simp only [mem_Ico] at h; simp only [mem_range]; exact lt_of_lt_of_le h.2 (by dsimp [u]; omega))
    (fun s _ hs => hb s hs)
  have eval : (∑ s ∈ range (N+1), f s) = if u=v then 1 else 0 := by
    rw [← h,sum_Ico_eq_sum_range]
    by_cases le : v ≤ u
    · rw [show u+1-v=u-v+1 by omega]
      have term (s : ℕ) : f (v+s) = (u.choose v : ℤ) * ((-1)^s * ((u-v).choose s:ℤ)) := by
        have x := Nat.choose_mul (n:=u) (k:=v+s) (show v≤v+s by omega)
        simp only [Nat.add_sub_cancel_left] at x
        have y : (u.choose (v+s):ℤ) * ((v+s).choose v:ℤ) =
            (u.choose v:ℤ)*((u-v).choose s:ℤ) := by exact_mod_cast x
        dsimp [f]
        rw [Nat.add_sub_cancel_left]
        linear_combination (-1:ℤ)^s * y
      simp_rw [term]
      rw [←mul_sum, Int.alternating_sum_range_choose]
      by_cases e : u=v
      · simp [e]
      · simp [e, show u-v≠0 by omega]
    · simp [show u+1-v=0 by omega, show u ≠ v by omega]
  rw [mul_apply]
  change (∑ l : Fin (N+1), (u.choose l.val:ℝ)*((-1:ℝ)^(l.val-v)*(l.val.choose v:ℝ))) = _
  rw [Fin.sum_univ_eq_sum_range (fun s => (u.choose s:ℝ)*((-1:ℝ)^(s-v)*(s.choose v:ℝ)))]
  rw [one_apply]
  have hi : (i=j) ↔ u=v := Fin.ext_iff
  simp only [hi]
  dsimp [f] at eval
  exact_mod_cast eval

theorem det_pascal (N : ℕ) : (pascal N).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp [pascal]
  · intro i j hij
    change i.val < j.val at hij
    simp [pascal,Nat.choose_eq_zero_of_lt hij]

theorem symmetric_pascal (N : ℕ) (i j : Fin (N+1)) :
    (pascal N * (pascal N).transpose) i j = ((i.val+j.val).choose i.val:ℝ) := by
  have t := Nat.add_choose_eq j.val i.val i.val
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at t
  have H : (∑ s ∈ range (N+1), i.val.choose s * j.val.choose s) = (i.val+j.val).choose i.val := by
    rw [Nat.add_comm i.val j.val,t]
    rw [←sum_subset (s₁:=range (i.val+1)) (s₂:=range (N+1)) (range_mono (by omega))
      (f:= fun s => i.val.choose s*j.val.choose s)
      (fun s _ hs => by simp only [mem_range,not_lt] at hs; simp [Nat.choose_eq_zero_of_lt (show i.val<s by omega)])]
    apply sum_congr rfl
    intro s hs
    simp only [mem_range] at hs
    rw [Nat.choose_symm (show s ≤ i.val by omega),Nat.mul_comm]
  rw [mul_apply]
  change (∑ k : Fin (N+1), (i.val.choose k.val:ℝ)*(j.val.choose k.val:ℝ)) = _
  rw [Fin.sum_univ_eq_sum_range (fun s => (i.val.choose s:ℝ)*(j.val.choose s:ℝ))]
  exact_mod_cast H

end OMA.Hard5.Enumeration

namespace OMA.Hard5.Enumeration
open Equiv Matrix

def baseSplit (m : ℕ) : (Fin 5 ⊕ Fin m) ≃ Fin (m+5) :=
  finSumFinEquiv.trans (finCongr (by omega))

def layout {m} (k : Choice m) := (baseSplit m).trans (shuffle k)
def keep {m} (k : Choice m) (j : Fin m) := shuffle k (finalPart j)

theorem left_slot {m} (k : Choice m) (i : Fin 5) : layout k (.inl i) = k.val i.rev := by
  exact shuffle_initial k i

theorem right_slot {m} (k : Choice m) (i : Fin m) : layout k (.inr i) = keep k i := by
  change shuffle k _ = shuffle k _
  congr 1
  apply Fin.ext
  change 5+i.val=i.val+5
  omega

theorem keep_range {m} (k : Choice m) : Set.range (keep k) = (Set.range k.val)ᶜ := by
  ext a
  constructor
  · rintro ⟨i,rfl⟩ ⟨j,hj⟩
    have h : layout k (.inl j.rev) = layout k (.inr i) := by simpa [left_slot,right_slot] using hj
    exact Sum.inl_ne_inr ((layout k).injective h)
  · intro ha
    obtain ⟨q,hq⟩ := (layout k).surjective a
    cases q with
    | inl i => exact False.elim (ha ⟨i.rev, (left_slot k i).symm.trans hq⟩)
    | inr j => exact ⟨j, (right_slot k j).symm.trans hq⟩

theorem det_layout {m} (A : Matrix (Fin (m+5)) (Fin (m+5)) ℝ) (i j : Choice m) :
    (A.submatrix (layout j) (layout i)).det =
      (-1)^(∑ a, (i.val a).val) * (-1)^(∑ a, (j.val a).val) * A.det := by
  change (((A.submatrix (shuffle j) (shuffle i)).submatrix (baseSplit m) (baseSplit m))).det = _
  rw [det_submatrix_equiv_self]
  change (((A.submatrix (shuffle j) id).submatrix id (shuffle i))).det = _
  rw [det_permute',det_permute,shuffle_sign,shuffle_sign]
  push_cast
  ring

/-- Signed Jacobi identity for four deleted rows and columns. The maps keep i,keep j
list their literal complements in increasing order. -/
theorem complement_five {m} (A B : Matrix (Fin (m+5)) (Fin (m+5)) ℝ) (h : A*B=1)
    (hdet : B.det=1) (i j : Choice m) :
    (A.submatrix (keep i) (keep j)).det *
        ((-1)^(∑ a, (i.val a).val) * (-1)^(∑ a, (j.val a).val)) =
      (B.submatrix j.val i.val).det := by
  let S := A.submatrix (layout i) (layout j)
  let T := B.submatrix (layout j) (layout i)
  have hp : S*T=1 := by
    rw [show S*T=(A*B).submatrix (layout i) (layout i) from
      submatrix_mul_equiv A B (layout i) (layout j) (layout i),h,submatrix_one_equiv]
  have hB := complementary_block S T hp
  have h22 : S.toBlocks₂₂ = A.submatrix (keep i) (keep j) := by
    ext a b; change A (layout i (.inr a)) (layout j (.inr b)) = _; rw [right_slot,right_slot]; rfl
  have h11 : T.toBlocks₁₁ = (B.submatrix j.val i.val).submatrix Fin.revPerm Fin.revPerm := by
    ext a b; change B (layout j (.inl a)) (layout i (.inl b)) = _; rw [left_slot,left_slot]; rfl
  rw [h22,h11,det_submatrix_equiv_self,show T.det = _ from det_layout B i j,hdet,mul_one] at hB
  exact hB
end OMA.Hard5.Enumeration

namespace OMA.Hard5.Enumeration
open Matrix Finset

def checker (N : ℕ) := diagonal (fun i : Fin (N+1) => (-1:ℝ)^i.val)

theorem unit_sq (s : ℕ) : (-1:ℝ)^s * (-1)^s = 1 := by rw [←mul_pow]; norm_num

theorem signed_eq (N : ℕ) : signedPascal N = checker N * pascal N * checker N := by
  ext i j
  simp only [checker,mul_diagonal,diagonal_mul,signedPascal,pascal,of_apply]
  by_cases h : j.val ≤ i.val
  · have he : (-1:ℝ)^i.val = (-1)^(i.val-j.val) * (-1)^j.val := by rw [←pow_add,Nat.sub_add_cancel h]
    rw [he]
    linear_combination -( (-1:ℝ)^(i.val-j.val) * (i.val.choose j.val:ℝ)) * unit_sq j.val
  · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h)]

theorem signed_right (N : ℕ) : signedPascal N * pascal N = 1 :=
  mul_eq_one_comm.mp (pascal_inverse N)

theorem inverse_gram (N : ℕ) :
    (pascal N * (pascal N).transpose) *
    ((signedPascal N).transpose * signedPascal N) = 1 := by
  let P := pascal N
  let Q := signedPascal N
  change (P*P.transpose)*(Q.transpose*Q)=1
  calc
    _ = P * ((Q*P).transpose * Q) := by rw [transpose_mul]; noncomm_ring
    _ = _ := by rw [show Q*P=1 from signed_right N,transpose_one,one_mul,pascal_inverse]

theorem det_inverse_gram (N : ℕ) : ((signedPascal N).transpose * signedPascal N).det = 1 := by
  have he := congrArg Matrix.det (pascal_inverse N)
  simp only [det_mul, det_pascal,one_mul,det_one] at he
  rw [det_mul,det_transpose,he,one_mul]

theorem checker_gram (N : ℕ) : (signedPascal N).transpose * signedPascal N =
    checker N * ((pascal N).transpose * pascal N) * checker N := by
  let J := checker N
  let P := pascal N
  have js : J.transpose=J := by simp [J,checker]
  have jj : J*J=1 := by
    dsimp [J,checker]
    rw [diagonal_mul_diagonal]
    simp only [unit_sq]
    exact diagonal_one
  rw [signed_eq]
  change (J*P*J).transpose*(J*P*J)=J*(P.transpose*P)*J
  simp only [transpose_mul, js]
  calc
    _ = J*(P.transpose*((J*J)*P))*J := by noncomm_ring
    _ = _ := by rw [jj,one_mul]

theorem det_checker {N} (G : Matrix (Fin (N+1)) (Fin (N+1)) ℝ)
    (i j : Fin 5 → Fin (N+1)) :
    ((checker N * G * checker N).submatrix j i).det =
        ((-1:ℝ)^(∑ a, (i a).val) * (-1)^(∑ a, (j a).val)) * (G.submatrix j i).det := by
  let V := G.submatrix j i
  let T := Matrix.of (fun a b => (-1:ℝ)^(i b).val * V a b)
  have he : (checker N * G * checker N).submatrix j i =
    Matrix.of fun a b => (-1:ℝ)^(j a).val*T a b := by
    ext a b
    dsimp [V,T,checker,submatrix_apply]
    rw [mul_diagonal,diagonal_mul]
    ring
  rw [he,det_mul_column,show T.det = _ from det_mul_row _ V]
  simp only [prod_pow_eq_pow_sum]
  ring
end OMA.Hard5.Enumeration

namespace OMA.Hard5.Enumeration
open Matrix

def pathMatrix (m : ℕ) : Matrix (Fin (m+5)) (Fin (m+5)) ℝ :=
  Matrix.of fun i j => ((i.val+j.val).choose i.val : ℝ)

theorem complementary_pascal_minor {m} (i j : Choice m) :
    ((pathMatrix m).submatrix (keep i) (keep j)).det =
      (((pascal (m+4)).transpose * pascal (m+4)).submatrix j.val i.val).det := by
  let N := m+4
  let P := pascal N
  let Q := signedPascal N
  have eq : pathMatrix m = P*P.transpose := by ext a b; exact (symmetric_pascal N a b).symm
  have hj := complement_five (P*P.transpose) (Q.transpose*Q) (inverse_gram N) (det_inverse_gram N) i j
  rw [show Q.transpose*Q= _ from checker_gram N, det_checker] at hj
  let s := (-1:ℝ)^(∑ a, (i.val a).val) * (-1)^(∑ a, (j.val a).val)
  have hsign : s ≠ 0 := by dsimp [s]; positivity
  rw [eq]
  apply mul_right_cancel₀ hsign
  change _ * s = s * _ at hj
  rw [mul_comm s _] at hj
  exact hj

/-- Dougherty-Bliss–Kauers' sum over four deleted rows and four deleted columns of
the Pascal path matrix. Each complement is enumerated in its original increasing order. -/
noncomputable def complementCount (m : ℕ) : ℝ :=
  ∑ i : Choice m, ∑ j : Choice m, ((pathMatrix m).submatrix (keep i) (keep j)).det

theorem complement_to_gram (m : ℕ) : complementCount m = gramSum (m+4) := by
  unfold complementCount gramSum
  simp_rw [complementary_pascal_minor]
  rw [Finset.sum_comm]


end OMA.Hard5.Enumeration

namespace OMA.Hard5.Enumeration
open Finset
abbrev Paths (m : ℕ) := {k : Fin m → Fin (m+5) // StrictMono k}

noncomputable def allKeeps (m : ℕ) : Choice m ≃ Paths m := by
  classical
  let f (k : Choice m) : Paths m := ⟨keep k,shuffle_final_mono k⟩
  apply Equiv.ofBijective f
  constructor
  · intro i j hij
    apply Subtype.ext
    apply (i.property.range_inj j.property).mp
    have hr : Set.range (keep i) = Set.range (keep j) := congrArg (fun b : Paths m => Set.range b.val) hij
    simpa [keep_range] using hr
  · intro k
    let s := (univ.image k.val)ᶜ
    have hc : s.card = 5 := by
      simp [s,Finset.card_compl,card_image_of_injective _ k.property.injective]
    let e := s.orderEmbOfFin hc
    let i : Choice m := ⟨e,e.strictMono⟩
    refine ⟨i,Subtype.ext ?_⟩
    apply ((shuffle_final_mono i).range_inj k.property).mp
    change Set.range (keep i) = Set.range k.val
    rw [keep_range]
    change (Set.range (s.orderEmbOfFin hc))ᶜ = Set.range k.val
    rw [Finset.range_orderEmbOfFin]
    simp [s]

/-- The published finite path determinant from Hardinian Arrays, Section 3. -/
noncomputable def pathSum (m : ℕ) : ℝ := ∑ r : Paths m, ∑ c : Paths m,
  (Matrix.of fun i j : Fin m =>
    (((r.val i).val + (c.val j).val).choose (r.val i).val : ℝ)).det

theorem pathSum_eq_complementCount (m : ℕ) : pathSum m = complementCount m := by
  unfold pathSum complementCount
  rw [← (allKeeps m).sum_comp (fun r : Paths m => ∑ c : Paths m,
      (Matrix.of fun i j : Fin m =>
        (((r.val i).val+(c.val j).val).choose (r.val i).val:ℝ)).det)]
  apply sum_congr rfl
  intro r _
  rw [← (allKeeps m).sum_comp (fun c : Paths m => (Matrix.of fun i j : Fin m =>
    (((((allKeeps m) r).val i).val+(c.val j).val).choose (((allKeeps m) r).val i).val:ℝ)).det)]
  rfl


theorem pathSum_eq_raw (m : ℕ) : pathSum m = rawCount (m+4) := by
  rw [pathSum_eq_complementCount, complement_to_gram, gramSum_eq_raw]

end OMA.Hard5.Enumeration

namespace OMA.Hard5.Geometry

abbrev side (m : ℕ) := m+5
abbrev BoardIx (m : ℕ) := Fin (side m+1)
def Rules {m : ℕ} (f : BoardIx m → BoardIx m → ℕ) : Prop :=
    (∀ i j : BoardIx m, i.val=0 → j.val=0 → f i j=0) ∧
    (∀ i j : BoardIx m, i.val+1=m+6 → j.val+1=m+6 → (f i j:ℤ)=(m+6:ℕ)-6) ∧
    (∀ i j : BoardIx m, |(f i j:ℤ)-(max i.val j.val:ℕ)| ≤ 5) ∧
    (∀ i j i' j' : BoardIx m,
      ((i'.val=i.val ∧ j'.val=j.val+1) ∨ (i'.val=i.val+1 ∧ j'.val=j.val+1) ∨
       (i'.val=i.val+1 ∧ j'.val=j.val)) → f i j ≤ f i' j' ∧ f i' j' ≤ f i j+1)

abbrev Boards (m : ℕ) := {f : BoardIx m → BoardIx m → ℕ // Rules f}

theorem boards_count (m : ℕ) : Nat.card (Boards m) = OMA.S_oeis_a365469.a (m+6) := by
  classical
  have key : ∀ f : BoardIx m → BoardIx m → ℕ, Rules f → ∀ i j, f i j < m+6+5 := by
    intro f hf i j
    have h := (abs_le.mp (hf.2.2.1 i j)).2
    have hi := i.isLt
    have hj := j.isLt
    have : max i.val j.val < m+6 := by dsimp [side] at hi hj; omega
    omega
  rw [OMA.S_oeis_a365469.a, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr
    { toFun := fun f => ⟨fun i j => ⟨f.val i j, key f.val f.property i j⟩, ?_⟩
      invFun := fun f => ⟨fun i j => (f.val i j).val, ?_⟩
      left_inv := fun f => rfl
      right_inv := fun f => rfl }
  · obtain ⟨h1,h2,h3,h4⟩ := f.property
    refine ⟨fun i j hi hj => ?_, fun i j hi hj => ?_, fun i j => ?_, fun i j i' j' h => ?_⟩
    · have := h1 i j hi hj
      simp [this]
    · simpa using h2 i j hi hj
    · simpa using h3 i j
    · have := h4 i j i' j' (by tauto)
      dsimp only
      omega
  · obtain ⟨h1,h2,h3,h4⟩ := f.property
    refine ⟨fun i j hi hj => ?_, fun i j hi hj => ?_, fun i j => ?_, fun i j i' j' h => ?_⟩
    · have := h1 i j hi hj
      dsimp only
      exact_mod_cast this
    · simpa using h2 i j hi hj
    · exact h3 i j
    · have := h4 i j i' j' (by tauto)
      dsimp only
      omega

structure Grid (m : ℕ) where
  value : ℕ → ℕ → ℕ
  origin : value 0 0=0
  edge : ∀ i j, side m ≤ i ∨ side m ≤ j → value i j=m
  mono : ∀ {i j u v}, i ≤ u → j ≤ v → value i j ≤ value u v
  diag : ∀ i j, value (i+1) (j+1)  ≤  value i j+1

theorem Grid.ext_value {m} {F G : Grid m} (h : F.value=G.value) : F=G := by
  cases F; cases G; simp_all

def clamp (m i : ℕ) : BoardIx m := ⟨min i (side m), by omega⟩
theorem cl_mono {m i j} (h : i ≤ j) : clamp m i ≤ clamp m j :=
  min_le_min_right _ h
theorem cl_next (m i : ℕ) :
    (clamp m (i+1)).val=(clamp m i).val ∨ (clamp m (i+1)).val=(clamp m i).val+1 := by
  dsimp [clamp]; omega

theorem board_mono {m} {f : BoardIx m → BoardIx m → ℕ} (h : Rules f)
    {i j u v : BoardIx m} (hi : i ≤ u) (hj : j ≤ v) : f i j ≤ f u v := by
  have hr (s : BoardIx m) : Monotone (fun t => f s t) :=
    Fin.monotone_iff_le_succ.mpr fun t => (h.2.2.2 s t.castSucc s t.succ (Or.inl ⟨rfl,rfl⟩)).1
  have hc (s : BoardIx m) : Monotone (fun t => f t s) :=
    Fin.monotone_iff_le_succ.mpr fun t => (h.2.2.2 t.castSucc s t.succ s (Or.inr (.inr ⟨rfl,rfl⟩))).1
  exact (hc j hi).trans (hr u hj)

def extend {m : ℕ} (f : Boards m) : Grid m where
  value i j := f.val (clamp m i) (clamp m j)
  origin := f.property.1 _ _ rfl rfl
  edge i j hij := by
    let last := Fin.last (side m)
    have hE := f.property.2.1 last last rfl rfl
    have hu := board_mono f.property (u:=last) (v:=last) (Fin.le_last (clamp m i)) (Fin.le_last (clamp m j))
    have hL := (abs_le.mp (f.property.2.2.1 (clamp m i) (clamp m j))).1
    have hm : max (clamp m i).val (clamp m j).val = side m := by dsimp [clamp]; omega
    rw [hm] at hL
    dsimp [side] at hL
    omega
  mono a b := board_mono f.property (cl_mono a) (cl_mono b)
  diag i j := by
    rcases cl_next m i with hi|hi <;> rcases cl_next m j with hj|hj
    · rw [Fin.ext hi,Fin.ext hj]; omega
    · exact (f.property.2.2.2 _ _ _ _ (.inl ⟨hi,hj⟩)).2
    · exact (f.property.2.2.2 _ _ _ _ (.inr (.inr ⟨hi,hj⟩))).2
    · exact (f.property.2.2.2 _ _ _ _ (.inr (.inl ⟨hi,hj⟩))).2

theorem Grid.diag_iter {m} (G : Grid m) (i j k : ℕ) :
    G.value (i+k) (j+k)  ≤  G.value i j+k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hh := G.diag (i+k) (j+k)
    simp only [←Nat.add_assoc] at ⊢
    omega

theorem Grid.bound {m} (G : Grid m) (i j : ℕ) : G.value i j  ≤  m := by
  have h := G.mono (Nat.le_add_right i (side m)) (le_refl j)
  rw [G.edge (i+side m) j (Or.inl (by omega))] at h
  exact h

def restrict {m} (G : Grid m) : Boards m := by
  refine ⟨fun i j => G.value i.val j.val, ?_, ?_, ?_, ?_⟩
  · intro i j hi hj; dsimp; rw [hi,hj,G.origin]
  · intro i j hi hj
    dsimp
    rw [G.edge _ _ (Or.inl (by dsimp [side]; omega))]
    omega
  · intro i j
    dsimp
    have hlo := G.mono (le_max_left i.val j.val) (le_max_right i.val j.val)
    have hup : G.value (max i.val j.val) (max i.val j.val) ≤ G.value 0 0 + max i.val j.val := by simpa only [zero_add] using G.diag_iter 0 0 (max i.val j.val)
    simp only [zero_add,G.origin] at hup
    let d := side m - max i.val j.val
    have hd := G.diag_iter i.val j.val d
    rw [G.edge _ _ (by dsimp [d]; omega)] at hd
    have hmax : max i.val j.val  ≤  side m := by have := i.isLt; have := j.isLt; omega
    apply abs_le.mpr
    dsimp [d,side] at hd hmax
    omega
  · intro i j u v h
    have h' : i.val ≤ u.val ∧ j.val ≤ v.val ∧ u.val ≤ i.val+1 ∧ v.val ≤ j.val+1 := by rcases h with h|h|h <;> omega
    exact ⟨G.mono h'.1 h'.2.1, (G.mono h'.2.2.1 h'.2.2.2).trans (G.diag i j)⟩

def gridEquiv (m : ℕ) : Boards m ≃ Grid m where
  toFun := extend
  invFun := restrict
  left_inv f := by
    apply Subtype.ext
    funext i j
    have hi : clamp m i.val=i := Fin.ext (min_eq_left (by have := i.isLt; omega))
    have hj : clamp m j.val=j := Fin.ext (min_eq_left (by have := j.isLt; omega))
    change f.val _ _ = _
    rw [hi,hj]
  right_inv G := by
    apply Grid.ext_value
    funext i j
    change G.value (min i (side m)) (min j (side m)) = _
    by_cases hi : side m  ≤  i
    · rw [G.edge _ _ (Or.inl (by omega)),G.edge _ _ (Or.inl hi)]
    by_cases hj : side m  ≤  j
    · rw [G.edge _ _ (Or.inr (by omega)),G.edge _ _ (Or.inr hj)]
    rw [min_eq_left (by omega),min_eq_left (by omega)]
end OMA.Hard5.Geometry

namespace OMA.Hard5.Paths
/-- Doubled-time lattice coordinates: t=actual_time+N, x=actual_column+N. -/
def step (N t x y : ℕ) : Prop := (y=x ∨ y=x+1) ∧ (x<N → y=x+1) ∧ (x<t → y=x)
abbrev Ends (N m : ℕ) := {e : Fin m → Fin (N+1) // StrictMono e}
abbrev Row (N m : ℕ) := {x : Fin m → Fin (2*N+1) // StrictMono x}
/-- An ordered family of disjoint paths from r to c; starts/ends are padded to common diagonals. -/
def Family {N m : ℕ} (r c : Ends N m) := {v : Fin (2*N+1) → Row N m //
  (∀ i, ((v 0).val i).val=(r.val i).val) ∧
  (∀ i, ((v (Fin.last (2*N))).val i).val=N+(c.val i).val) ∧
  ∀ t : Fin (2*N), ∀ i, step N t.val ((v t.castSucc).val i).val ((v t.succ).val i).val}
end OMA.Hard5.Paths

namespace OMA.Hard5.Geometry
open Finset
abbrev span (m : ℕ) := m+4
structure Tracks (m : ℕ) where
  pos : ℕ → Fin m → ℕ
  ordered : ∀ t, StrictMono (pos t)
  high : ∀ t s, pos t s ≤ 2*span m
  start : ∀ s, pos 0 s ≤ span m
  finish : ∀ s, span m ≤ pos (2*span m) s
  move : ∀ t s, OMA.Hard5.Paths.step (span m) t (pos t s) (pos (t+1) s)
  hold : ∀ t s, 2*span m ≤ t → pos t s=pos (2*span m) s

theorem Tracks.ext_pos {m} {p q : Tracks m} (h : p.pos=q.pos) : p=q := by cases p; cases q; simp_all

def sample {m} (G : Grid m) (t x : ℕ) := G.value (x-t) (x-span m)

theorem sample_mono {m} (G : Grid m) (t : ℕ) : Monotone (sample G t) := by
  intro x y h
  exact G.mono (by omega) (by omega)

theorem sample_sat {m} (G : Grid m) (t x : ℕ) (h : 2*span m < x ∨ t+span m<x) : sample G t x=m := by
  apply G.edge
  dsimp [side,span] at *
  omega

def tracePos {m} (G : Grid m) (t : ℕ) (s : Fin m) :=
  ((range (2*span m+1)).filter (fun x => sample G t x ≤ s.val)).sup id

theorem trace_iff {m} (G : Grid m) (t x : ℕ) (s : Fin m) :
    x ≤ tracePos G t s ↔ sample G t x ≤ s.val := by
  let S := (range (2*span m+1)).filter (fun x => sample G t x ≤ s.val)
  have hz : 0 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega), by simp [sample,G.origin]⟩
  constructor
  · intro h
    obtain ⟨y,hy,he⟩ := Finset.sup_mem_of_nonempty (f:=id) (show S.Nonempty from ⟨0,hz⟩)
    change y=tracePos G t s at he
    exact ((sample_mono G t) (h.trans he.ge)).trans (mem_filter.mp hy).2
  · intro h
    have hx : x < 2*span m+1 := by
      by_contra! hf
      rw [sample_sat G t x (Or.inl (by omega))] at h
      exact (not_le_of_gt s.isLt) h
    apply Finset.le_sup (f:=id) (s:=S)
    exact mem_filter.mpr ⟨mem_range.mpr hx,h⟩

theorem trace_here {m} (G : Grid m) (t : ℕ) (s : Fin m) :
    sample G t (tracePos G t s) ≤ s.val := (trace_iff ..).mp le_rfl
theorem trace_after {m} (G : Grid m) (t : ℕ) (s : Fin m) :
    s.val < sample G t (tracePos G t s+1) := by
  exact lt_of_not_ge (fun h => Nat.not_succ_le_self _ ((trace_iff ..).mpr h))

theorem cutBounds {m} (G : Grid m) (t : ℕ) (s : Fin m) :
    tracePos G t s ≤ 2*span m ∧ tracePos G t s ≤ t+span m := by
  have h := trace_here G t s
  by_contra! hf
  have hu : 2*span m < tracePos G t s ∨ t+span m < tracePos G t s := by omega
  rw [sample_sat G _ _ hu] at h
  exact s.isLt.not_ge h

theorem regularMove {m} (G : Grid m) (t : ℕ) (s : Fin m) :
    OMA.Hard5.Paths.step (span m) t (tracePos G t s) (tracePos G (t+1) s) := by
  let x := tracePos G t s
  let y := tracePos G (t+1) s
  have h0 := trace_here G t s
  have h1 := trace_after G t s
  have h2 := trace_here G (t+1) s
  change sample G t x ≤ _ at h0
  change _ < sample G t (x+1) at h1
  change sample G (t+1) y ≤ _ at h2
  have hxy : x ≤ y := (trace_iff ..).mpr ((G.mono (by omega : x-(t+1) ≤ x-t) le_rfl).trans h0)
  have hyx : y ≤ x+1 := by
    by_contra! h
    have h' : sample G t (x+1) ≤ sample G (t+1) y := G.mono (by omega) (by omega)
    omega
  refine ⟨by change y=x ∨ y=x+1; omega, ?_, ?_⟩
  · intro hx
    change x < span m at hx
    have h : x+1 ≤ y := (trace_iff ..).mpr (by
      simpa [sample,Nat.sub_eq_zero_of_le (by omega : x+1 ≤ span m),Nat.sub_eq_zero_of_le hx.le] using h0)
    change y=x+1
    omega
  · intro hx
    change x<t at hx
    by_contra! h
    have he : y=x+1 := by change y≠x at h; omega
    rw [he] at h2
    dsimp [sample] at h1 h2
    rw [Nat.sub_eq_zero_of_le (by omega : x+1 ≤ t)] at h1
    rw [Nat.sub_eq_zero_of_le (by omega : x+1 ≤ t+1)] at h2
    omega

def trace {m} (G : Grid m) : Tracks m where
  pos := tracePos G
  ordered t := by
    intro i j hij
    let x := tracePos G t i
    have h := trace_here G t i
    have d := G.diag (x-t) (x-span m)
    have z : sample G t (x+1) ≤ G.value ((x-t)+1) ((x-span m)+1) := G.mono (by omega) (by omega)
    have : x+1 ≤ tracePos G t j := (trace_iff ..).mpr (by
      change sample G t x ≤ i.val at h
      dsimp only [sample] at h
      have hij' : i.val < j.val := hij
      omega)
    exact this
  high t s := (cutBounds G t s).1
  start s := by simpa using (cutBounds G 0 s).2
  finish s := (trace_iff ..).mpr (by simp [sample,G.origin])
  move := regularMove G
  hold t s ht := by
    apply le_antisymm
    · apply (trace_iff ..).mpr
      have h := trace_here G t s
      have le := (cutBounds G t s).1
      simpa only [sample,Nat.sub_eq_zero_of_le (le.trans ht),Nat.sub_eq_zero_of_le le] using h
    · apply (trace_iff ..).mpr
      have h := trace_here G (2*span m) s
      have le := (cutBounds G (2*span m) s).1
      simpa only [sample,Nat.sub_eq_zero_of_le le,Nat.sub_eq_zero_of_le (le.trans ht)] using h
end OMA.Hard5.Geometry

namespace OMA.Hard5.Geometry
open Finset

def fill {m} (p : Tracks m) (t x : ℕ) := (univ.filter (fun s => p.pos t s<x)).card

theorem fill_le {m} (p : Tracks m) (t x : ℕ) : fill p t x ≤ m := by
  simpa [fill] using (card_filter_le (s:=univ) (fun s => p.pos t s<x))

theorem fill_iff {m} (p : Tracks m) (t x : ℕ) (s : Fin m) :
    fill p t x ≤ s.val ↔ x ≤ p.pos t s := by
  constructor
  · intro h
    by_contra! hf
    have sub : Iic s ⊆ univ.filter (fun i => p.pos t i<x) := by
      intro a ha; exact mem_filter.mpr ⟨mem_univ _, ((p.ordered t).monotone (mem_Iic.mp ha)).trans_lt hf⟩
    have hc := card_le_card sub
    rw [Fin.card_Iic] at hc
    change _ ≤ (univ.filter (fun i => p.pos t i<x)).card at hc
    dsimp [fill] at h
    omega
  · intro h
    have sub : univ.filter (fun i => p.pos t i<x) ⊆ Iio s := by
      intro i hi; exact mem_Iio.mpr ((p.ordered t).lt_iff_lt.mp ((mem_filter.mp hi).2.trans_le h))
    simpa only [fill,Fin.card_Iio] using card_le_card sub

theorem le_values {m a b : ℕ} (hm : b ≤ m) (ha : a ≤ m)
    (h : ∀ s : Fin m, b ≤ s.val → a ≤ s.val) : a ≤ b := by
  by_cases hb : b < m
  · exact h ⟨b,hb⟩ le_rfl
  · omega

theorem speed {m} (p : Tracks m) (t : ℕ) (s : Fin m) :
    p.pos t s ≤ p.pos (t+1) s ∧ p.pos (t+1) s ≤ p.pos t s+1 := by
  rcases (p.move t s).1 with h|h <;> omega

theorem global_pos {m} (p : Tracks m) (t : ℕ) (s : Fin m) :
    min t (span m) ≤ p.pos t s ∧ p.pos t s ≤ t+span m := by
  induction t with
  | zero => simpa using p.start s
  | succ t ih =>
    have h := speed p t s
    by_cases hw : p.pos t s < span m
    · have he := (p.move t s).2.1 hw
      omega
    · omega

theorem fill_low {m} (p : Tracks m) {t x : ℕ} (ht : x ≤ t) (hn : x ≤ span m) : fill p t x=0 := by
  apply Nat.eq_zero_of_le_zero
  apply le_values (Nat.zero_le _) (fill_le ..)
  intro s _
  apply (fill_iff ..).mpr
  exact (le_min ht hn).trans (global_pos p t s).1

theorem fill_sat {m} (p : Tracks m) {t x : ℕ} (h : 2*span m<x ∨ t+span m<x) : fill p t x=m := by
  have hh (s : Fin m) : p.pos t s<x := by have := p.high t s; have := (global_pos p t s).2; omega
  simp [fill,hh]

theorem fill_stepX {m} (p : Tracks m) (t x : ℕ) : fill p t (x+1) ≤ fill p t x+1 := by
  let A := univ.filter (fun s => p.pos t s < x)
  let B := univ.filter (fun s => p.pos t s < x+1)
  have sub : A ⊆ B := by intro s hs; apply mem_filter.mpr; exact ⟨mem_univ _,(mem_filter.mp hs).2.trans_le (Nat.le_succ _)⟩
  have hcard : (B \ A).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    have hi' := mem_sdiff.mp hi
    have hj' := mem_sdiff.mp hj
    simp [A,B] at hi' hj'
    apply (p.ordered t).injective
    omega
  have := card_sdiff_add_card_eq_card sub
  change B.card ≤ A.card+1
  omega

theorem fill_NE {m} (p : Tracks m) (t x : ℕ) :
    fill p (t+1) x ≤ fill p t x ∧ fill p t x ≤ fill p (t+1) (x+1) := by
  constructor
  · apply le_values (fill_le ..) (fill_le ..)
    intro s hs
    exact (fill_iff ..).mpr (((fill_iff ..).mp hs).trans (speed p t s).1)
  · apply le_values (fill_le ..) (fill_le ..)
    intro s hs
    apply (fill_iff ..).mpr
    have := (fill_iff ..).mp hs
    have := (speed p t s).2
    omega

theorem fill_before {m} (p : Tracks m) {t x : ℕ} (hx : x<span m) :
    fill p (t+1) (x+1) = fill p t x := by
  apply le_antisymm _ (fill_NE p t x).2
  apply le_values (fill_le ..) (fill_le ..)
  intro s hs
  apply (fill_iff ..).mpr
  have h := (fill_iff ..).mp hs
  by_cases hl : p.pos t s<span m
  · rw [(p.move t s).2.1 hl]; omega
  · have := (speed p t s).1; omega

theorem fill_after {m} (p : Tracks m) {t x : ℕ} (hx : x ≤ t) :
    fill p (t+1) x = fill p t x := by
  apply le_antisymm (fill_NE p t x).1
  apply le_values (fill_le ..) (fill_le ..)
  intro s hs
  apply (fill_iff ..).mpr
  have h := (fill_iff ..).mp hs
  by_contra! hf
  have := (p.move t s).2.2 (show p.pos t s<t by omega)
  omega

theorem before_iter {m} (p : Tracks m) (t x d : ℕ) (h : x+d ≤ span m) :
    fill p (t+d) (x+d) = fill p t x := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show t+(d+1)=(t+d)+1 by omega,show x+(d+1)=(x+d)+1 by omega,fill_before p (by omega)]
    exact ih (by omega)

theorem after_iter {m} (p : Tracks m) (t x d : ℕ) (h : x ≤ t) :
    fill p (t+d) x = fill p t x := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show t+(d+1)=(t+d)+1 by omega,fill_after p (by omega)]
    exact ih

end OMA.Hard5.Geometry

namespace OMA.Hard5.Geometry
open Finset

def cell {m} (p : Tracks m) (i j : ℕ) :=
  if i ≤ span m ∧ j ≤ span m then fill p (span m+j-i) (span m+j) else m

theorem cell_bound {m} (p : Tracks m) (i j : ℕ) : cell p i j ≤ m := by
  unfold cell; split <;> first | exact fill_le .. | exact le_rfl

theorem sample_cell {m} (p : Tracks m) (t x : ℕ) :
    cell p (x-t) (x-span m) = fill p t x := by
  unfold cell
  split_ifs with h
  · rcases le_total t x with ht|ht <;> rcases le_total (span m) x with hx|hx
    · simp only [show span m+(x-span m)=x by omega,show x-(x-t)=t by omega]
    · rw [Nat.sub_eq_zero_of_le hx,Nat.add_zero]
      have he := before_iter p t x (span m-x) (by omega)
      simpa only [show t+(span m-x) = span m-(x-t) by omega, show x+(span m-x)=span m by omega] using he
    · rw [Nat.sub_eq_zero_of_le ht,Nat.sub_zero,show span m+(x-span m)=x by omega]
      simpa only [show x+(t-x)=t by omega] using (after_iter p x x (t-x) le_rfl).symm
    · rw [Nat.sub_eq_zero_of_le ht,Nat.sub_eq_zero_of_le hx,Nat.add_zero,Nat.sub_zero,
        fill_low p le_rfl le_rfl,fill_low p ht hx]
  · rw [fill_sat p (by omega)]

theorem cell_axis {m} (p : Tracks m) (i j : ℕ) (hi : i ≤ span m+j) :
    cell p i j = fill p (span m+j-i) (span m+j) := by
  have he := sample_cell p (span m+j-i) (span m+j)
  simpa only [show span m+j-(span m+j-i)=i by omega,Nat.add_sub_cancel_left] using he

def decode {m} (p : Tracks m) : Grid m where
  value := cell p
  origin := by rw [cell_axis p 0 0 (by omega)]; simp [fill_low]
  edge i j h := by apply if_neg; dsimp [span,side] at *; omega
  mono := by
    have row (i : ℕ) : Monotone (cell p i) := by
      apply monotone_nat_of_le_succ
      intro j
      by_cases hi : i ≤ span m
      · rw [cell_axis p i j (by omega),cell_axis p i (j+1) (by omega)]
        simpa only [show span m+j+1-i=(span m+j-i)+1 by omega, show span m+(j+1)=(span m+j)+1 by omega]
          using (fill_NE p (span m+j-i) (span m+j)).2
      · simp [cell,hi]
    have col (j : ℕ) : Monotone (fun i => cell p i j) := by
      apply monotone_nat_of_le_succ
      intro i
      by_cases hi : i+1 ≤ span m
      · rw [cell_axis p i j (by omega),cell_axis p (i+1) j (by omega)]
        simpa only [show span m+j-(i+1)+1=span m+j-i by omega] using
          (fill_NE p (span m+j-(i+1)) (span m+j)).1
      · change cell p i j ≤ cell p (i+1) j
        rw [show cell p (i+1) j=m by simp [cell,hi]]
        apply cell_bound
    intro i j u v h1 h2
    exact ((col j) h1).trans ((row u) h2)
  diag i j := by
    by_cases h : i ≤ span m+j
    · rw [cell_axis p i j h,cell_axis p (i+1) (j+1) (by omega)]
      simpa only [show span m+j+1-(i+1)=span m+j-i by omega,show span m+(j+1)=span m+j+1 by omega] using
        (fill_stepX p (span m+j-i) (span m+j))
    · have hi : ¬i ≤ span m := by omega
      simp [cell,hi,show ¬ i+1 ≤ span m by omega]

theorem nat_ext_by_thresholds {m a b : ℕ} (ha : a ≤ m) (hb : b ≤ m)
    (he : ∀ s : Fin m, a ≤ s.val ↔ b ≤ s.val) : a=b := by
  rcases lt_trichotomy a b with h|h|h
  · have hh := (he ⟨a,by omega⟩).mp le_rfl; change b ≤ a at hh; omega
  · exact h
  · have hh := (he ⟨b,by omega⟩).mpr le_rfl; change a ≤ b at hh; omega

def tracksEquiv (m : ℕ) : Grid m ≃ Tracks m where
  toFun := trace
  invFun := decode
  left_inv G := by
    apply Grid.ext_value
    funext i j
    change cell (trace G) i j=G.value i j
    by_cases h : i ≤ span m+j
    · rw [cell_axis _ _ _ h]
      apply nat_ext_by_thresholds (fill_le ..) (G.bound ..)
      intro s
      rw [fill_iff]
      change _ ≤ tracePos G _ s ↔ _
      rw [trace_iff]
      simp only [sample,show span m+j-(span m+j-i)=i by omega,Nat.add_sub_cancel_left]
    · have hi : ¬i ≤ span m := by omega
      rw [G.edge _ _ (Or.inl (by dsimp [side,span] at *; omega))]
      simp [cell,hi]
  right_inv p := by
    apply Tracks.ext_pos
    funext t s
    change tracePos (decode p) t s = p.pos t s
    apply Nat.le_antisymm
    · apply (fill_iff p t _ s).mp
      rw [←sample_cell]
      exact (trace_iff (decode p) t _ s).mp le_rfl
    · apply (trace_iff ..).mpr
      change cell p _ _ ≤ _
      rw [sample_cell]
      exact (fill_iff ..).mpr le_rfl

end OMA.Hard5.Geometry

namespace OMA.Hard5.Geometry
open OMA.Hard5.Paths

abbrev Complete (m : ℕ) := (r : Ends (span m) m) × (c : Ends (span m) m) × Family r c

def startE {m} (p : Tracks m) : Ends (span m) m :=
  ⟨fun i => ⟨p.pos 0 i, Nat.lt_succ_of_le (p.start i)⟩,fun _ _ h => p.ordered _ h⟩
def endE {m} (p : Tracks m) : Ends (span m) m :=
  ⟨fun i => ⟨p.pos (2*span m) i-span m, by have := p.high (2*span m) i; omega⟩,
    fun i j h => by
      have h' : p.pos (2*span m) i < p.pos (2*span m) j := p.ordered _ h
      have h0 := p.finish i
      change p.pos (2*span m) i-span m < p.pos (2*span m) j-span m
      omega⟩

def pack {m} (p : Tracks m) : Complete m := by
  let v (t : Fin (2*span m+1)) : Row (span m) m :=
    ⟨fun i => ⟨p.pos t.val i,by have := p.high t.val i; omega⟩,fun _ _ h => p.ordered t.val h⟩
  refine ⟨startE p,endE p,v,fun _ => rfl,?_,fun t s => p.move _ s⟩
  intro i
  change p.pos (2*span m) i = span m+(p.pos (2*span m) i-span m)
  have := p.finish i
  omega

def time {m : ℕ} (t : ℕ) : Fin (2*span m+1) := ⟨min t (2*span m),by omega⟩
def unpack {m} (z : Complete m) : Tracks m where
  pos t i := ((z.2.2.val (time t)).val i).val
  ordered t := fun _ _ h => (z.2.2.val (time t)).property h
  high t i := by have := ((z.2.2.val (time t)).val i).isLt; omega
  start i := by
    change ((z.2.2.val 0).val i).val ≤ _
    rw [z.2.2.property.1]
    exact Nat.le_of_lt_succ (z.1.val i).isLt
  finish i := by
    have he : time (m:=m) (2*span m) = Fin.last (2*span m) := Fin.ext (min_self _)
    rw [he,z.2.2.property.2.1]
    omega
  move t i := by
    by_cases h : t < 2*span m
    · let t' : Fin (2*span m) := ⟨t,h⟩
      have e0 : time t=t'.castSucc := Fin.ext (min_eq_left h.le)
      have e1 : time (t+1)=t'.succ := Fin.ext (min_eq_left (by omega))
      rw [e0,e1]
      exact z.2.2.property.2.2 _ _
    · have e0 : time (m:=m) t=Fin.last (2*span m) := Fin.ext (min_eq_right (by omega))
      have e1 : time (m:=m) (t+1)=Fin.last (2*span m) := Fin.ext (min_eq_right (by omega))
      rw [e0,e1,z.2.2.property.2.1]
      exact ⟨Or.inl rfl,by omega,fun _ => rfl⟩
  hold t i ht := by
    have he : time (m:=m) t = time (2*span m) := Fin.ext (by dsimp [time]; omega)
    rw [he]

theorem complete_ext {m} {a b : Complete m} (hr : a.1=b.1) (hc : a.2.1=b.2.1)
    (hv : ∀ t i, ((a.2.2.val t).val i).val=((b.2.2.val t).val i).val) : a=b := by
  obtain ⟨r,c,v⟩ := a
  obtain ⟨r',c',w⟩ := b
  dsimp at hr hc
  subst r' c'
  have h : v=w := by
    apply Subtype.ext; funext t; apply Subtype.ext; funext i; exact Fin.ext (hv t i)
  rw [h]

def completeEquiv (m : ℕ) : Tracks m ≃ Complete m where
  toFun := pack
  invFun := unpack
  left_inv p := by
    apply Tracks.ext_pos
    funext t i
    change p.pos (min t (2*span m)) i = p.pos t i
    rcases le_total t (2*span m) with h|h
    · rw [min_eq_left h]
    · rw [min_eq_right h,p.hold t i h]
  right_inv z := by
    obtain ⟨r,c,v⟩ := z
    have hr : startE (unpack ⟨r,c,v⟩)=r := by
      apply Subtype.ext; funext i; apply Fin.ext
      exact v.property.1 _
    have hc : endE (unpack ⟨r,c,v⟩)=c := by
      apply Subtype.ext; funext i; apply Fin.ext
      change ((v.val (time (2*span m))).val i).val - span m = _
      have he : time (m:=m) (2*span m)=Fin.last (2*span m) := Fin.ext (min_self _)
      rw [he,v.property.2.1]; omega
    apply complete_ext hr hc
    intro t i
    change ((v.val (time t.val)).val i).val = _
    have he : time (m:=m) t.val=t := Fin.ext (min_eq_left (by have := t.isLt; omega))
    rw [he]

end OMA.Hard5.Geometry

namespace OMA.Hard5.Geometry
open OMA.Hard5.Paths

/-- The original Hardinian board is in bijection with the ordered family of padded
north/east paths. Both endpoint sets are part of the output. -/
def sourceEquivPaths (m : ℕ) : Boards m ≃ Complete m :=
  ((gridEquiv m).trans (tracksEquiv m)).trans (completeEquiv m)

theorem count_families (m : ℕ) : OMA.S_oeis_a365469.a (m+6) =
    ∑ r : Ends (span m) m, ∑ c : Ends (span m) m, Nat.card (Family r c) := by
  classical
  let (r c : Ends (span m) m) : Finite (Family r c) :=
    Subtype.finite
  rw [←boards_count,Nat.card_congr (sourceEquivPaths m)]
  change Nat.card ((r : Ends (span m) m) × (c : Ends (span m) m) × Family r c) = _
  simp_rw [Nat.card_sigma]

theorem pathFormula_of_lgv (h : ∀ (m : ℕ) (r c : Ends (span m) m),
    (Nat.card (Family r c) : ℝ) = (Matrix.of fun i j : Fin m =>
      (((r.val i).val+(c.val j).val).choose (r.val i).val:ℝ)).det) :
    ∀ m : ℕ, (OMA.S_oeis_a365469.a (m+6):ℝ) = OMA.Hard5.Enumeration.pathSum m := by
  intro m
  rw [count_families]
  push_cast
  simp_rw [h]
  rfl

end OMA.Hard5.Geometry

namespace OMA.Hard5.Paths
/-- The number of partial paths ending at the shifted column x at time t. -/
def scalar (N r t x : ℕ) : ℕ :=
  if x<N then if x=r+t then 1 else 0
  else if r+t<N then 0 else (min t x+r-N).choose (x-N)

@[simp] theorem step_hold (N t x : ℕ) : step N t x x ↔ N ≤ x := by unfold step; omega
@[simp] theorem step_add (N t x : ℕ) : step N t x (x+1) ↔ t ≤ x := by unfold step; omega

theorem scalar_initial (N r x : ℕ) (hr : r ≤ N) : scalar N r 0 x = if x=r then 1 else 0 := by
  unfold scalar
  split_ifs <;> simp_all <;> try omega
  all_goals apply Nat.choose_eq_zero_of_lt; omega

theorem scalar_end (N r c : ℕ) (hc : c≤N) : scalar N r (2*N) (N+c)=(r+c).choose r := by
  unfold scalar
  rw [if_neg (by omega),if_neg (by omega),min_eq_right (by omega),show N+c+r-N=r+c by omega,
    show N+c-N=c by omega]
  simpa using (Nat.choose_symm (show c≤r+c by omega)).symm

theorem scalar_zero (N r t : ℕ) : scalar N r (t+1) 0 = if N≤0 then scalar N r t 0 else 0 := by
  by_cases h : N=0
  · subst N;simp [scalar]
  · simp [scalar,show 0<N by omega,show ¬N≤0 by omega]

theorem scalar_succ (N r t x : ℕ) : scalar N r (t+1) (x+1) =
    (if N≤x+1 then scalar N r t (x+1) else 0) + (if t≤x then scalar N r t x else 0) := by
  by_cases hi : x+1<N
  · have h := show x<N by omega
    simp only [scalar,if_pos hi,if_pos h,if_neg (by omega : ¬N≤x+1),zero_add]
    split_ifs <;> omega
  by_cases he : x+1=N
  · subst N
    simp only [scalar,lt_self_iff_false,↓reduceIte,le_refl,Nat.sub_self,Nat.choose_zero_right,
      Nat.lt_succ_self]
    split_ifs <;> omega
  have hx : N≤x := by omega
  have hxx : N≤x+1 := by omega
  simp only [scalar,if_neg (by omega : ¬ x+1<N),if_neg (by omega : ¬x<N),if_pos hxx]
  by_cases ht : t≤x
  · simp only [if_pos ht,min_eq_left ht,min_eq_left (show t≤x+1 by omega),
      min_eq_left (show t+1≤x+1 by omega)]
    by_cases hs : r+t<N
    · rw [if_pos hs,if_pos hs,zero_add]
      split_ifs with h
      · rfl
      apply Nat.choose_eq_zero_of_lt
      omega
    · rw [if_neg hs,if_neg hs,if_neg (by omega : ¬r+(t+1)<N)]
      rw [show t+1+r-N=(t+r-N)+1 by omega,show x+1-N=(x-N)+1 by omega,Nat.choose_succ_succ']
      omega
  · have htx : x+1≤t := by omega
    simp only [if_neg ht,add_zero,min_eq_right htx,min_eq_right (show x+1≤t+1 by omega)]
    rw [if_neg (by omega : ¬ r+t<N),if_neg (by omega : ¬ r+(t+1)<N)]
end OMA.Hard5.Paths

namespace OMA.Hard5.Paths
open Finset Classical
/-- The scalar formula solves the one-particle transition on every column. -/
theorem scalar_recurrence (N r t : ℕ) (y : Fin (2*N+1)) :
    (scalar N r (t+1) y.val:ℝ) = ∑ x : Fin (2*N+1),
      (scalar N r t x.val:ℝ) * (if step N t x.val y.val then 1 else 0) := by
  classical
  have split (x : Fin (2*N+1)) : (scalar N r t x.val:ℝ) * (if step N t x.val y.val then 1 else 0) =
      (if x=y then if N≤y.val then (scalar N r t y.val:ℝ) else 0 else 0) +
      (if x.val+1=y.val then if t≤x.val then (scalar N r t x.val:ℝ) else 0 else 0) := by
    by_cases same : x=y
    · subst x; simp [step_hold]
    by_cases near : x.val+1=y.val
    · have ns : x.val≠y.val := fun eq => same (Fin.ext eq)
      rw [if_neg same,if_pos near,←near,step_add]
      split_ifs <;> ring
    · have ns : x.val≠y.val := fun eq => same (Fin.ext eq)
      have no : ¬step N t x.val y.val := fun h => h.1.elim (fun h => ns h.symm) (fun h => near h.symm)
      simp [no,same,near]
  simp_rw [split]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rcases y with ⟨y,hy⟩
  cases y with
  | zero => simp [scalar_zero]
  | succ z =>
    let a : Fin (2*N+1) := ⟨z,by omega⟩
    have eq (x:Fin (2*N+1)) : (x.val+1=z+1) ↔ x=a := by simp [a,Fin.ext_iff]
    simp only [eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    rw [scalar_succ]
    push_cast
    split_ifs <;> rfl
end OMA.Hard5.Paths

namespace OMA.Hard5.Paths
open Finset Classical
noncomputable def link (N t x y : ℕ) : ℝ := if step N t x y then 1 else 0
noncomputable def volume {m : ℕ} {X : Type} (A : Fin m → X → ℝ) (v : Fin m → X) :=
  (Matrix.of fun i j => A i (v j)).det

theorem expand {m : ℕ} {X : Type} [Fintype X] (A : Fin m → X → ℝ) (W : X → Fin m → ℝ) :
    (Matrix.of fun i j => ∑ x, A i x*W x j).det =
      ∑ v : Fin m → X, volume A v * ∏ j, W (v j) j := by
  classical
  simp only [Matrix.det_apply',volume,Matrix.of_apply,Finset.sum_mul]
  have exp (a : Fin m → X → ℝ) : (∏ i, ∑ x, a i x) = ∑ v : Fin m → X, ∏ i, a i (v i) := by
    simpa using Finset.prod_univ_sum (fun _ : Fin m => (univ : Finset X)) a
  simp_rw [exp]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl; intro v _
  apply sum_congr rfl; intro σ _
  rw [Finset.prod_mul_distrib]; ring

theorem monotone_inputs {m N t : ℕ} {y : Row N m} {x : Fin m → Fin (2*N+1)}
    (h : ∀ i, step N t (x i).val (y.val i).val) : Monotone x := by
  intro i j hij
  rcases lt_or_eq_of_le hij with hlt|rfl
  · have hi := (h i).1
    have hj := (h j).1
    have ht : (y.val i).val < (y.val j).val := y.property hlt
    change (x i).val ≤ (x j).val
    omega
  · rfl

theorem weight {m N t : ℕ} (x : Fin m → Fin (2*N+1)) (y : Row N m) :
    (∏ i, link N t (x i).val (y.val i).val) = if ∀ i, step N t (x i).val (y.val i).val then 1 else 0 := by
  classical
  split_ifs with h
  · simp [link,h]
  · push Not at h
    obtain ⟨j,hj⟩ := h
    apply prod_eq_zero (Finset.mem_univ j)
    simp [link,hj]

/-- One diagonal of the square grid: sorted predecessor vectors give the
full alternating determinant expansion; colliding predecessor columns vanish. -/
theorem det_step {m N t : ℕ} (A : Fin m → Fin (2*N+1) → ℝ) (y : Row N m) :
    (Matrix.of fun i j => ∑ x : Fin (2*N+1), A i x*(if step N t x.val (y.val j).val then 1 else 0)).det =
      ∑ x : Row N m, if ∀ i, step N t (x.val i).val (y.val i).val then
        (Matrix.of fun i j => A i (x.val j)).det else 0 := by
  classical
  change (Matrix.of fun i j => ∑ x : Fin (2*N+1), A i x*link N t x.val (y.val j).val).det = _
  rw [expand]
  simp_rw [weight]
  let valid (x : Fin m → Fin (2*N+1)) := ∀ i, step N t (x i).val (y.val i).val
  let F (x : Fin m → Fin (2*N+1)) := if valid x then volume A x else 0
  have eq := Finset.sum_subtype (F := (inferInstance : Fintype (Row N m))) (p := fun x : Fin m → Fin (2*N+1) => StrictMono x)
    (univ.filter (fun x => StrictMono x)) (by simp) F
  change _ = ∑ x : Row N m, F x.val
  rw [←eq,Finset.sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases h : valid x
  · change (volume A x * (if valid x then 1 else 0)) = _
    simp only [if_pos h,mul_one]
    by_cases hs : StrictMono x
    · simp [hs,F,h]
    · rw [if_neg hs]
      have hn : ¬Function.Injective x := fun hi => hs ((monotone_inputs (y:=y) h).strictMono_of_injective hi)
      obtain ⟨i,j,he,hne⟩ := Function.not_injective_iff.mp hn
      exact Matrix.det_zero_of_column_eq hne fun k => by simp [he]
  · change (volume A x * (if valid x then 1 else 0)) = _
    simp [F,h]
end OMA.Hard5.Paths

namespace OMA.Hard5.Paths
open Finset
open Classical in
def Hist {R : Type*} (rel : ℕ → R → R → Prop) (s : R) (t : ℕ) (y : R) :=
  {v : Fin (t+1) → R // v 0=s ∧ v (Fin.last t)=y ∧
    ∀ i : Fin t, rel i.val (v i.castSucc) (v i.succ)}

def shortened {R : Type*} {rel : ℕ → R → R → Prop} {s y : R} {t : ℕ}
    (v : Hist rel s (t+1) y) :
    (x : {x : R // rel t x y}) × Hist rel s t x.val := by
  let u (i : Fin (t+1)) := v.val i.castSucc
  have h := v.property.2.2 (Fin.last t)
  have he : rel t (u (Fin.last t)) y := by simpa [u,v.property.2.1] using h
  refine ⟨⟨_,he⟩,u,v.property.1,rfl,?_⟩
  intro i
  exact v.property.2.2 i.castSucc

def lengthened {R : Type*} {rel : ℕ → R → R → Prop} {s y : R} {t : ℕ}
    (z : (x : {x : R // rel t x y}) × Hist rel s t x.val) :
    Hist rel s (t+1) y := by
  obtain ⟨x,u⟩ := z
  refine ⟨Fin.snoc (α:=fun _ : Fin (t+2) => R) u.val y,by simp [u.property.1],by simp,?_⟩
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa [u.property.2.1] using x.property
  · change rel j.val (Fin.snoc (α:=fun _ : Fin (t+2) => R) u.val y (j.castSucc.castSucc)) (Fin.snoc (α:=fun _ : Fin (t+2) => R) u.val y j.succ.castSucc)
    simp only [Fin.snoc_castSucc]
    exact u.property.2.2 j

def histSplit {R : Type*} (rel : ℕ → R → R → Prop) (s : R) (t : ℕ) (y : R) :
    Hist rel s (t+1) y ≃ ((x : {x : R // rel t x y}) × Hist rel s t x.val) where
  toFun := shortened
  invFun := lengthened
  left_inv v := by
    apply Subtype.ext
    change Fin.snoc (Fin.init v.val) y=v.val
    exact (congrArg (fun a => Fin.snoc (α:=fun _ : Fin (t+2) => R) (Fin.init v.val) a) v.property.2.1.symm).trans (Fin.snoc_init_self v.val)
  right_inv z := by
    obtain ⟨x,v⟩ := z
    have he : (shortened (lengthened ⟨x,v⟩)).1=x := by
      apply Subtype.ext
      change Fin.snoc (α:=fun _ : Fin (t+2) => R) v.val y (Fin.last t).castSucc = x.val
      rw [Fin.snoc_castSucc,v.property.2.1]
    apply Sigma.ext he
    apply (Subtype.heq_iff_coe_eq ?_).mpr
    · funext i
      change Fin.snoc (α:=fun _ : Fin (t+2) => R) v.val y i.castSucc = v.val i
      rw [Fin.snoc_castSucc]
    · rw [he]
      exact fun _ => Iff.rfl

open Classical in
theorem hist_zero {R : Type*} (rel : ℕ → R → R → Prop) (s y : R) :
    Nat.card (Hist rel s 0 y) = if s=y then 1 else 0 := by
  by_cases e : s=y
  · subst y
    let z : Hist rel s 0 s := ⟨fun _ => s,rfl,rfl,fun i => Fin.elim0 i⟩
    have : Unique (Hist rel s 0 s) := ⟨⟨z⟩,fun v => by
      apply Subtype.ext; funext i
      have hi : i=0 := Fin.ext (by have := i.isLt; omega)
      rw [hi]; exact v.property.1⟩
    simp
  · have : IsEmpty (Hist rel s 0 y) := ⟨fun z => e (z.property.1.symm.trans z.property.2.1)⟩
    simp [e]

open Classical in
theorem hist_succ {R : Type*} [Fintype R] (rel : ℕ → R → R → Prop) (s : R) (t : ℕ) (y : R) :
    Nat.card (Hist rel s (t+1) y) = ∑ x : R, if rel t x y then Nat.card (Hist rel s t x) else 0 := by
  classical
  let (x : {x : R // rel t x y}) : Finite (Hist rel s t x.val) := Subtype.finite
  rw [Nat.card_congr (histSplit rel s t y),Nat.card_sigma,← Finset.sum_filter]
  exact (Finset.sum_subtype _ (fun x => by simp : ∀ x, x ∈ filter (fun w => rel t w y) univ ↔ rel t x y) (fun x => Nat.card (Hist rel s t x))).symm

end OMA.Hard5.Paths

namespace OMA.Hard5.Paths
open Finset Classical
def startRow {N m : ℕ} (r : Ends N m) : Row N m :=
  ⟨fun i => ⟨(r.val i).val,by have := (r.val i).isLt; omega⟩,fun _ _ h => r.property h⟩

def finishRow {N m : ℕ} (c : Ends N m) : Row N m :=
  ⟨fun i => ⟨N+(c.val i).val,by have := (c.val i).isLt; omega⟩,by
    intro i j hij
    change N+(c.val i).val<N+(c.val j).val
    exact Nat.add_lt_add_left (c.property hij) N⟩

theorem det_indicator {N m : ℕ} (s y : Row N m) :
    (Matrix.of fun i j => (if y.val j=s.val i then 1 else 0 : ℝ)).det =
      if s=y then 1 else 0 := by
  classical
  by_cases h : s=y
  · subst y
    rw [if_pos rfl]
    have eq : (Matrix.of fun i j => (if s.val j=s.val i then 1 else 0 : ℝ)) = 1 := by
      ext i j
      by_cases he : i=j
      · subst j; simp
      · simp [s.property.injective.eq_iff,he,Ne.symm he]
    rw [eq,Matrix.det_one]
  · rw [if_neg h,Matrix.det_apply']
    apply Finset.sum_eq_zero
    intro σ _
    have missing : ∃ j, y.val j ≠ s.val (σ j) := by
      by_contra! all
      have mono : StrictMono (⇑σ) := by
        intro i j hij
        apply s.property.lt_iff_lt.mp
        rw [←all i,←all j]
        exact y.property hij
      have hi := mono.eq_id
      apply h
      apply Subtype.ext
      funext j
      simpa using (show s.val ((id : Fin m → Fin m) j) = y.val j by rw [←hi]; exact (all j).symm)
    obtain ⟨j,hj⟩ := missing
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])]
    simp

theorem det_initial {N m : ℕ} (r : Ends N m) (y : Row N m) :
    (Matrix.of fun i j => (scalar N (r.val i).val 0 (y.val j).val : ℝ)).det =
      if startRow r=y then 1 else 0 := by
  classical
  rw [←det_indicator]
  congr 1
  ext i j
  have h := (r.val i).isLt
  simp [scalar_initial N _ _ (by omega : (r.val i).val ≤ N),startRow,Fin.ext_iff]

end OMA.Hard5.Paths

namespace OMA.Hard5.Paths
open Finset Classical

def linked {N m : ℕ} (t : ℕ) (x y : Row N m) : Prop :=
  ∀ i, step N t (x.val i).val (y.val i).val

theorem hist_det {N m : ℕ} (r : Ends N m) (t : ℕ) (y : Row N m) :
    (Nat.card (Hist linked (startRow r) t y) : ℝ) =
      (Matrix.of fun i j => (scalar N (r.val i).val t (y.val j).val : ℝ)).det := by
  classical
  induction t generalizing y with
  | zero => rw [hist_zero,det_initial]; split_ifs <;> norm_num
  | succ t ih =>
    rw [hist_succ]
    simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_zero]
    have eq : (Matrix.of fun i j => (scalar N (r.val i).val (t+1) (y.val j).val : ℝ)) =
        (Matrix.of fun i j => ∑ x : Fin (2*N+1), (scalar N (r.val i).val t x.val : ℝ) *
          (if step N t x.val (y.val j).val then 1 else 0)) := by
      ext i j
      exact scalar_recurrence N _ _ _
    rw [eq,det_step]
    simp_rw [ih]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : linked t x y <;> simp_all only [linked]

def familyHist {N m : ℕ} (r c : Ends N m) :
    Family r c ≃ Hist linked (startRow r) (2*N) (finishRow c) where
  toFun v := ⟨v.val,Subtype.ext (funext fun i => Fin.ext (v.property.1 i)),
    Subtype.ext (funext fun i => Fin.ext (v.property.2.1 i)),v.property.2.2⟩
  invFun v := ⟨v.val,fun i => by rw [v.property.1]; rfl,
    fun i => by rw [v.property.2.1]; rfl,v.property.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Finite, padded nonintersecting paths are counted by the binomial minor. -/
theorem family_det {N m : ℕ} (r c : Ends N m) :
    (Nat.card (Family r c) : ℝ) =
      (Matrix.of fun i j : Fin m => (((r.val i).val+(c.val j).val).choose (r.val i).val : ℝ)).det := by
  classical
  rw [Nat.card_congr (familyHist r c),hist_det]
  congr 1
  ext i j
  change (scalar N (r.val i).val (2*N) (N+(c.val j).val) : ℝ) = _
  rw [scalar_end N _ _ (by have := (c.val j).isLt; omega)]
  rfl

end OMA.Hard5.Paths

namespace OMA.Hard5.Five
open Finset
def sgn {α : Type*} [LinearOrder α] (a b : α) : ℤ :=
  if a < b then 1 else if b < a then -1 else 0

/-- The fifteen terms of the Pfaffian of a `5 × 5` antisymmetric matrix bordered by ones. -/
def bpf {R : Type*} [Ring R] (b : Fin 5 → Fin 5 → R) : R :=
  b 1 2 * b 3 4 - b 1 3 * b 2 4 + b 1 4 * b 2 3 - b 0 2 * b 3 4 + b 0 3 * b 2 4 - b 0 4 * b 2 3 + b 0 1 * b 3 4 - b 0 3 * b 1 4 + b 0 4 * b 1 3 - b 0 1 * b 2 4 + b 0 2 * b 1 4 - b 0 4 * b 1 2 + b 0 1 * b 2 3 - b 0 2 * b 1 3 + b 0 3 * b 1 2

def rank {α : Type*} [LinearOrder α] (x : Fin 5 → α) (a : Fin 5) : Fin 5 :=
  ⟨(univ.filter (fun i => x i < x a)).card, by
    have : (univ.filter (fun i => x i < x a)) ⊂ univ := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨by simp, ?_⟩
      intro he
      have : a ∈ univ.filter (fun i => x i < x a) := by rw [he]; exact mem_univ _
      simp at this
    simpa using card_lt_card this⟩

theorem rank_lt {α : Type*} [LinearOrder α] (x : Fin 5 → α) (a b) :
    rank x a < rank x b ↔ x a < x b := by
  have mono : ∀ i j, x i < x j → rank x i < rank x j := by
    intro i j h
    change (univ.filter (fun k => x k < x i)).card < (univ.filter (fun k => x k < x j)).card
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
    · intro k hk
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hk).2.trans h⟩
    · intro eq
      have hi : i ∈ univ.filter (fun k => x k < x j) := by simp [h]
      rw [← eq] at hi
      simp at hi
  refine ⟨fun h => ?_, mono _ _⟩
  rcases lt_trichotomy (x a) (x b) with h'|h'|h'
  · exact h'
  · have he : rank x a = rank x b := by unfold rank; ext; simp [h']
    exact False.elim ((ne_of_lt h) he)
  · exact False.elim (asymm h (mono _ _ h'))

def inversions (x : Fin 5 → Fin 5) : ℤ :=
  sgn (x 0) (x 1) * sgn (x 0) (x 2) * sgn (x 0) (x 3) * sgn (x 0) (x 4) * sgn (x 1) (x 2) *
    sgn (x 1) (x 3) * sgn (x 1) (x 4) * sgn (x 2) (x 3) * sgn (x 2) (x 4) * sgn (x 3) (x 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem finite_check : ∀ a b c d e : Fin 5, inversions ![a,b,c,d,e] =
    bpf (fun i j => sgn ((![a,b,c,d,e] : Fin 5 → Fin 5) i) ((![a,b,c,d,e] : Fin 5 → Fin 5) j)) := by
  decide +kernel

theorem finite_check' (x : Fin 5 → Fin 5) : inversions x = bpf (fun i j => sgn (x i) (x j)) := by
  have h : x = ![x 0, x 1, x 2, x 3, x 4] := by ext i; fin_cases i <;> rfl
  rw [h]
  exact finite_check _ _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem perm_check : ∀ σ : Equiv.Perm (Fin 5), inversions σ = (Equiv.Perm.sign σ : ℤ) := by
  decide +kernel

theorem inversions_zero (x : Fin 5 → Fin 5) (i j : Fin 5) (hij : i < j) (h : x i = x j) :
    inversions x = 0 := by
  have hz : ∀ a : Fin 5, sgn a a = 0 := by decide
  fin_cases i <;> fin_cases j <;> first | (exfalso; revert hij; decide) | (simp at h; simp [inversions, h, hz])

theorem sgn_rank {α : Type*} [LinearOrder α] (x : Fin 5 → α) (a b : Fin 5) :
    sgn (rank x a) (rank x b) = sgn (x a) (x b) := by simp only [sgn, rank_lt]

theorem bpf_noninj {α : Type*} [LinearOrder α] (x : Fin 5 → α) (hx : ¬ Function.Injective x) :
    bpf (fun i j => sgn (x i) (x j)) = 0 := by
  have he : bpf (fun i j => sgn (x i) (x j)) = inversions (rank x) := by
    rw [finite_check']; simp only [sgn_rank]
  rw [he]
  obtain ⟨i,j,h,hn⟩ : ∃ i j, x i=x j ∧ i ≠ j := by simpa [Function.Injective] using hx
  have hr : rank x i = rank x j := by unfold rank; ext; simp [h]
  rcases lt_or_gt_of_ne hn with g|g
  · exact inversions_zero _ i j g hr
  · exact inversions_zero _ j i g hr.symm

theorem bpf_perm {α : Type*} [LinearOrder α] (k : Fin 5 → α) (hk : StrictMono k)
    (σ : Equiv.Perm (Fin 5)) :
    bpf (fun i j => sgn (k (σ i)) (k (σ j))) = (Equiv.Perm.sign σ : ℤ) := by
  rw [← perm_check, finite_check']
  simp only [sgn, hk.lt_iff_lt]

open OMA.Hard5.Enumeration in
theorem reindex {N : ℕ} (f : Fin 5 → Fin (N+1) → ℝ) :
    (∑ i ∈ (univ : Finset (Fin 5 → Fin (N+1))).filter StrictMono,
      Matrix.det (Matrix.of fun a b : Fin 5 => f a (i b))) =
      ∑ x : Fin 5 → Fin (N+1), (bpf (fun i j => sgn (x i) (x j)) : ℝ) * ∏ a, f a (x a) := by
  classical
  let T (x : Fin 5 → Fin (N+1)) : ℝ := ((bpf (fun i j => sgn (x i) (x j)) : ℤ) : ℝ) * ∏ a, f a (x a)
  have hz (x : Fin 5 → Fin (N+1)) (hx : ¬ Function.Injective x) : T x = 0 := by
    simp only [T, bpf_noninj x hx]; simp
  have hc : ∀ x : Fin 5 → Fin (N+1), T x =
      (bpf (fun i j => (sgn (x i) (x j) : ℝ))) * ∏ a, f a (x a) := by
    intro x; simp only [T, bpf]; push_cast; rfl
  simp_rw [← hc]
  rw [← Finset.sum_filter_of_ne (p:=Function.Injective) (fun x _ h => not_imp_comm.mp (hz x) h)]
  rw [Finset.sum_subtype _ (fun x => by simp : ∀ x, x ∈ filter Function.Injective univ ↔ Function.Injective x)]
  rw [← (sortedEquiv N).sum_comp (fun x => T x.val), Fintype.sum_prod_type]
  rw [Finset.sum_subtype _ (fun x => by simp : ∀ x, x ∈ filter StrictMono univ ↔ StrictMono x)]
  apply sum_congr rfl
  intro k _
  rw [Matrix.det_apply']
  rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin 5)))]
  apply sum_congr rfl
  intro σ _
  change _ = ((bpf (fun i j => sgn (k.val (σ i)) (k.val (σ j))) : ℤ) : ℝ) * ∏ a, f a (k.val (σ a))
  rw [bpf_perm k.val k.property]
  simp only [Equiv.inv_apply, Equiv.Perm.sign_inv, Matrix.of_apply]
  congr 1
  rw [← Equiv.prod_comp σ]
  simp

def tupleEquiv (α : Type*) : (α × α × α × α × α) ≃ (Fin 5 → α) where
  toFun p := ![p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2]
  invFun f := (f 0,f 1,f 2,f 3,f 4)
  left_inv p := by rfl
  right_inv f := by ext i; fin_cases i <;> rfl

theorem sum_five {α : Type*} [Fintype α] (F : (Fin 5 → α) → ℝ) :
    ∑ x : Fin 5 → α, F x = ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, F ![a,b,c,d,e] := by
  rw [← (tupleEquiv α).sum_comp F]
  simp only [Fintype.sum_prod_type]
  rfl

noncomputable def pair {α : Type*} [Fintype α] [LinearOrder α] (f h : α → ℝ) : ℝ :=
  ∑ a, ∑ b, (sgn a b : ℝ) * (f a * h b)

theorem paired {α : Type*} [Fintype α] [LinearOrder α] (f : Fin 5 → α → ℝ) :
    (∑ x : Fin 5 → α, ((sgn (x 0) (x 1) : ℝ) * sgn (x 2) (x 3)) * ∏ a, f a (x a)) =
    pair (f 0) (f 1) * pair (f 2) (f 3) * ∑ i, f 4 i := by
  rw [sum_five]
  have h1 : pair (f 0) (f 1) * pair (f 2) (f 3) * ∑ i, f 4 i =
      pair (f 0) (f 1) * (pair (f 2) (f 3) * ∑ i, f 4 i) := by ring
  rw [h1]
  simp only [pair]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro e _
  simp [Fin.prod_univ_succ]
  ring

theorem contracted {α : Type*} [Fintype α] [LinearOrder α] (f : Fin 5 → α → ℝ)
    (s : Fin 5 → Fin 5) (hs : Function.Bijective s) :
    (∑ x : Fin 5 → α, ((sgn (x (s 0)) (x (s 1)) : ℝ) * sgn (x (s 2)) (x (s 3))) *
       ∏ a, f a (x a)) = pair (f (s 0)) (f (s 1)) * pair (f (s 2)) (f (s 3)) * ∑ i, f (s 4) i := by
  let σ := Equiv.ofBijective s hs
  rw [← paired (fun i => f (s i))]
  apply Fintype.sum_equiv (σ.symm.arrowCongr (Equiv.refl α))
  intro x
  simp only [Equiv.arrowCongr_apply, Function.comp_apply, Equiv.symm_symm, Equiv.refl_apply]
  rw [← Equiv.prod_comp σ (fun a => f a (x a))]
  rfl

theorem pfaffian {N : ℕ} (f : Fin 5 → Fin (N+1) → ℝ) (h1 : ∀ a, ∑ i, f a i = 1) :
    (∑ i ∈ (univ : Finset (Fin 5 → Fin (N+1))).filter StrictMono,
      Matrix.det (Matrix.of fun a b : Fin 5 => f a (i b))) = bpf (fun a b => pair (f a) (f b)) := by
  rw [reindex]
  simp only [bpf, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have e0 := contracted f ![1,2,3,4,0] (by decide)
  have e1 := contracted f ![1,3,2,4,0] (by decide)
  have e2 := contracted f ![1,4,2,3,0] (by decide)
  have e3 := contracted f ![0,2,3,4,1] (by decide)
  have e4 := contracted f ![0,3,2,4,1] (by decide)
  have e5 := contracted f ![0,4,2,3,1] (by decide)
  have e6 := contracted f ![0,1,3,4,2] (by decide)
  have e7 := contracted f ![0,3,1,4,2] (by decide)
  have e8 := contracted f ![0,4,1,3,2] (by decide)
  have e9 := contracted f ![0,1,2,4,3] (by decide)
  have e10 := contracted f ![0,2,1,4,3] (by decide)
  have e11 := contracted f ![0,4,1,2,3] (by decide)
  have e12 := contracted f ![0,1,2,3,4] (by decide)
  have e13 := contracted f ![0,2,1,3,4] (by decide)
  have e14 := contracted f ![0,3,1,2,4] (by decide)
  simp only [h1, mul_one] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
  erw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14]
  rfl

end OMA.Hard5.Five

namespace OMA.Hard5.Five
open Finset

noncomputable def expectB (n : ℕ) (F : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (n+1), (n.choose i:ℝ) * F i

theorem expect_succ (n : ℕ) (F : ℕ → ℝ) :
    expectB (n+1) F = expectB n F + expectB n (fun i => F (i+1)) := by
  exact Finset.sum_choose_succ_mul (fun i _ => F i) n

theorem expect_add (u v : ℕ) (F : ℕ → ℝ) :
    expectB u (fun i => expectB v (fun j => F (i+j))) = expectB (u+v) F := by
  induction u generalizing F with
  | zero => simp [expectB]
  | succ u ih =>
    rw [expect_succ, Nat.succ_add, expect_succ, ih]
    congr 1
    simpa only [Nat.succ_add, Nat.succ_eq_add_one] using ih (fun s => F (s+1))

theorem expect_reflect (n : ℕ) (F : ℕ → ℝ) :
    expectB n F = expectB n (fun i => F (n-i)) := by
  unfold expectB
  rw [← sum_range_reflect (fun i => (n.choose i:ℝ) * F i)]
  apply sum_congr rfl
  intro i hi
  simp only [Nat.add_sub_cancel]
  rw [Nat.choose_symm (by simpa using mem_range.mp hi : i ≤ n)]

theorem counter_pair (u v : ℕ) :
    expectB u (fun i => expectB v (fun j => (sgn i j : ℝ))) =
      expectB (u+v) (fun s => (sgn u s : ℝ)) := by
  rw [expect_reflect u, ← expect_add]
  unfold expectB
  apply sum_congr rfl
  intro i hi
  obtain hi : i ≤ u := Nat.le_of_lt_succ (mem_range.mp hi)
  congr 1
  apply sum_congr rfl
  intro j _
  have h1 : u-i < j ↔ u < i+j := by omega
  have h2 : j < u-i ↔ i+j < u := by omega
  simp [sgn,h1,h2]

/-- The signed pair comparison for two different row lengths equals a single
central binomial interval. -/
theorem counter_interval (u v : ℕ) (huv : u ≤ v) :
    expectB u (fun i => expectB v (fun j => (sgn i j : ℝ))) =
      ∑ s ∈ Ioc u v, ((u+v).choose s : ℝ) := by
  rw [counter_pair]
  let p := u+v
  have his (s : ℕ) : (sgn u s : ℝ) =
      (if u < s then (1:ℝ) else 0) - (if s < u then 1 else 0) := by
    rcases lt_trichotomy u s with h|h|h
    · simp [sgn,h,not_lt_of_gt h]
    · simp [sgn,h]
    · simp [sgn,h,not_lt_of_gt h]
  simp_rw [his,expectB,mul_sub,Finset.sum_sub_distrib]
  have ref := expect_reflect p (fun s => if s < u then (1:ℝ) else 0)
  change _ = _ at ref
  unfold expectB at ref
  rw [ref]
  rw [← sum_sub_distrib]
  have eq1 : ∀ s ∈ range (p+1), p-s < u ↔ v < s := by
    intro s hs
    have hle : s ≤ p := Nat.le_of_lt_succ (mem_range.mp hs)
    dsimp [p] at *
    omega
  have eq2 : Ioc u v = (range (p+1)).filter (fun s => u < s ∧ s ≤ v) := by
    ext s
    simp [p]
    omega
  rw [eq2, sum_filter]
  apply sum_congr rfl
  intro s hs
  change _ - ((p.choose s:ℝ) * if p-s < u then 1 else 0) = _
  simp only [eq1 s hs]
  by_cases h : u < s <;> by_cases k : v < s <;> simp [p,h,k,show (s ≤ v) ↔ ¬ v < s by omega]
  omega

end OMA.Hard5.Five
namespace OMA.Hard5.Five
open Finset

theorem weighted_fin (k N : ℕ) (hk : k ≤ N) (F : ℕ → ℝ) :
    ∑ i : Fin (N+1), binomialMass k i.val * F i.val = expectB k F / 2^k := by
  rw [Fin.sum_univ_eq_sum_range (fun i => binomialMass k i * F i)]
  rw [← Finset.sum_subset (f := fun i => binomialMass k i * F i)
       (range_mono (show k+1 ≤ N+1 by omega)) (by
         intro i _ hi
         simp only [mem_range, not_lt] at hi
         simp [binomialMass,Nat.choose_eq_zero_of_lt (show k < i by omega)])]
  unfold expectB
  rw [Finset.sum_div]
  exact sum_congr rfl (fun i _ => by unfold binomialMass; ring)

noncomputable def interval (u v : ℕ) : ℝ :=
  (∑ s ∈ Ioc u v, ((u+v).choose s:ℝ)) / 2^(u+v)

theorem pair_binomial (u v N : ℕ) (huv : u ≤ v) (hv : v ≤ N) :
    pair (fun i : Fin (N+1) => binomialMass u i.val)
      (fun i : Fin (N+1) => binomialMass v i.val) = interval u v := by
  unfold pair
  have hs (a b : Fin (N+1)) : sgn a b = sgn a.val b.val := by rfl
  simp_rw [hs]
  calc
    _ = ∑ a : Fin (N+1), binomialMass u a.val *
        (∑ b : Fin (N+1), binomialMass v b.val * (sgn a.val b.val : ℝ)) := by
      apply sum_congr rfl
      intro a _
      rw [mul_sum]
      exact sum_congr rfl (fun b _ => by ring)
    _ = ∑ a : Fin (N+1), (binomialMass u a.val *
        expectB v (fun j => (sgn a.val j : ℝ))) / 2^v := by
      apply sum_congr rfl
      intro a _
      rw [weighted_fin v N hv (fun j => (sgn a.val j : ℝ))]
      ring
    _ = _ := by
      rw [← Finset.sum_div, weighted_fin u N (huv.trans hv) (fun i => expectB v (fun j => (sgn i j:ℝ))), counter_interval u v huv]
      simp [interval,pow_add,div_div]

theorem mass_total (k N : ℕ) (hk : k ≤ N) : ∑ i : Fin (N+1), binomialMass k i.val = 1 := by
  have h := weighted_fin k N hk (fun _ => 1)
  simp only [mul_one, expectB] at h
  rw [h]
  have h2 : (∑ i ∈ range (k+1), (k.choose i : ℝ)) = 2^k := by exact_mod_cast Nat.sum_range_choose k
  rw [h2, div_self (by positivity)]

theorem exact_minor {N : ℕ} (g : Gaps) (hg : deficits g 0 ≤ N) :
    minorMass N g = bpf (fun a b => interval (N-deficits g a) (N-deficits g b)) := by
  classical
  unfold minorMass
  rw [if_pos hg]
  change (∑ i ∈ (univ : Finset (Fin 5 → Fin (N+1))).filter StrictMono,
      Matrix.det (Matrix.of fun a b : Fin 5 => binomialMass (N-deficits g a) (i b).val)) = _
  have e : (univ : Finset (Fin 5 → Fin (N+1))).filter StrictMono =
      (univ : Finset (Fin 5 → Fin (N+1))).filter StrictMono := rfl
  have hp := pfaffian (fun a (i : Fin (N+1)) => binomialMass (N-deficits g a) i.val)
    (fun a => mass_total _ N (Nat.sub_le _ _))
  convert hp using 1
  unfold bpf
  dsimp only
  have hq (a b : Fin 5) (hb : deficits g b ≤ deficits g a) :=
    pair_binomial (N-deficits g a) (N-deficits g b) N (Nat.sub_le_sub_left hb N) (Nat.sub_le _ _)
  rw [hq 0 1 (by simp [deficits]; try omega)]
  rw [hq 0 2 (by simp [deficits]; try omega)]
  rw [hq 0 3 (by simp [deficits]; try omega)]
  rw [hq 0 4 (by simp [deficits]; try omega)]
  rw [hq 1 2 (by simp [deficits]; try omega)]
  rw [hq 1 3 (by simp [deficits]; try omega)]
  rw [hq 1 4 (by simp [deficits]; try omega)]
  rw [hq 2 3 (by simp [deficits]; try omega)]
  rw [hq 2 4 (by simp [deficits]; try omega)]
  rw [hq 3 4 (by simp [deficits]; try omega)]

end OMA.Hard5.Five

namespace OMA.Hard5.Five
open Filter Topology

noncomputable def center (n : ℕ) := binomialMass (2*n) n

theorem mass_factorial (p q : ℕ) :
    binomialMass (p+q) p = ((p+q).factorial:ℝ) /
      ((p.factorial:ℝ)*q.factorial * 2^(p+q)) := by
  have h := Nat.choose_mul_factorial_mul_factorial (show p ≤ p+q by omega)
  rw [show p+q-p=q by omega] at h
  have eq : (((p+q).choose p : ℕ):ℝ)*p.factorial*q.factorial = (p+q).factorial := by
    exact_mod_cast h
  unfold binomialMass
  rw [← eq]
  field_simp

theorem center_eq (n : ℕ) :
    center n = ((2*n).factorial:ℝ) / ((n.factorial:ℝ)^2 * 2^(2*n)) := by
  unfold center
  rw [two_mul, mass_factorial]
  ring

theorem wallis_center : Tendsto (fun n : ℕ => (n:ℝ) * center n ^ 2) atTop (𝓝 (1/Real.pi)) := by
  have h := Stirling.tendsto_self_div_two_mul_self_add_one.div Real.Wallis.tendsto_W_nhds_pi_div_two
    (show Real.pi/2 ≠ 0 by positivity)
  have hv : (1/2:ℝ)/(Real.pi/2) = 1/Real.pi := by ring
  rw [hv] at h
  apply h.congr
  intro n
  change ((n:ℝ)/(2*n+1)) / Real.Wallis.W n = _
  rw [center_eq, Real.Wallis.W_eq_factorial_ratio, show 4*n = (2*n)*2 by omega, pow_mul]
  field_simp
end OMA.Hard5.Five

namespace OMA.Hard5.Five
noncomputable def rise (a b : ℕ) (x : ℝ) := (1+((a:ℝ)+b+1)/2*x) * (1+((a:ℝ)+1)*x)⁻¹
noncomputable def side : ℕ → ℝ → ℝ
  | 0,_ => 1
  | b+1,x => side b x * rise b 0 x
noncomputable def shift : ℕ → ℕ → ℝ → ℝ
  | 0,b,x => side b x
  | a+1,b,x => shift a b x * rise a b x

theorem mass_step (t a b : ℕ) (ht : 0 < t) :
    binomialMass ((t+(a+1))+(t+b)) (t+(a+1)) =
      binomialMass ((t+a)+(t+b)) (t+a) * rise a b (t:ℝ)⁻¹ := by
  rw [mass_factorial, mass_factorial]
  rw [show t+(a+1)+(t+b) = (t+a+(t+b))+1 by omega,
    show t+(a+1) = (t+a)+1 by omega]
  simp only [Nat.factorial_succ, pow_succ, Nat.cast_add, Nat.cast_mul,Nat.cast_one,rise]
  have hn : (t:ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem side_eq (t b : ℕ) (ht : 0 < t) :
    binomialMass ((t+b)+t) (t+b) = center t * side b (t:ℝ)⁻¹ := by
  induction b with
  | zero => simp [side,center,two_mul]
  | succ b ih =>
    simpa [side,←mul_assoc,←ih] using mass_step t b 0 ht

theorem shift_eq (t a b : ℕ) (ht : 0 < t) :
    binomialMass ((t+a)+(t+b)) (t+a) = center t * shift a b (t:ℝ)⁻¹ := by
  induction a with
  | zero =>
    simp only [Nat.add_zero,shift]
    rw [Nat.add_comm t (t+b)]
    have he : binomialMass (t+b+t) t = binomialMass (t+b+t) (t+b) := by
      unfold binomialMass
      rw [Nat.choose_symm_of_eq_add (show t+b+t = t+(t+b) by omega)]
    rw [he, side_eq t b ht]
  | succ a ih =>
    rw [mass_step t a b ht, ih]
    simp [shift,mul_assoc]
end OMA.Hard5.Five

namespace OMA.Hard5.Five
open Finset Filter Topology
noncomputable def kernel (a b : ℕ) (x : ℝ) := ∑ j ∈ Ioc a b, shift j (a+b-j) x

theorem kernel_eq (a b t : ℕ) (ht : 0 < t) :
    interval (t+a) (t+b) = center t * kernel a b (t:ℝ)⁻¹ := by
  unfold interval kernel
  rw [Finset.sum_div,mul_sum]
  symm
  refine sum_nbij' (·+t) (·-t) ?_ ?_ ?_ ?_ ?_
  · intro x hx; simp only [mem_Ioc] at *; omega
  · intro x hx; simp only [mem_Ioc] at *; omega
  · intro x _; omega
  · intro x hx; simp only [mem_Ioc] at hx; omega
  · intro j hj
    simp only [mem_Ioc] at hj
    rw [← shift_eq t j (a+b-j) ht]
    change binomialMass _ _ = binomialMass _ _
    congr 1 <;> omega

theorem antidif (P : ℕ → ℝ) (a b : ℕ) (h : a ≤ b) :
    ∑ j ∈ Ioc a b, (P j-P (j-1)) = P b-P a := by
  induction b,h using Nat.le_induction with
  | base => simp
  | succ b h ih =>
    have he : Ioc a (b+1) = insert (b+1) (Ioc a b) := by ext j; simp only [mem_Ioc, mem_insert]; omega
    rw [he, Finset.sum_insert (by simp), ih]
    simp

end OMA.Hard5.Five

namespace OMA.Hard5.Five
open Finset

theorem abs_Ioc_le (a b : ℕ) (hab : a ≤ b) (f : ℕ → ℝ) (Z : ℝ)
    (h : ∀ j ∈ Ioc a b, |f j| ≤ Z) :
    |∑ j ∈ Ioc a b, f j| ≤ ((b:ℝ)-a)*Z := by
  apply (abs_sum_le_sum_abs _ _).trans
  simpa [nsmul_eq_mul,Nat.cast_sub hab] using
    (Ioc a b).sum_le_card_nsmul (fun j => |f j|) Z h

end OMA.Hard5.Five

namespace OMA.Hard5.Five

theorem abs_interval (u v : ℕ) : |interval u v| ≤ 1 := by
  unfold interval
  rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
  exact_mod_cast (show ∑ s ∈ Finset.Ioc u v, (u+v).choose s ≤ 2^(u+v) by
    rw [← Nat.sum_range_choose]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi
      simp only [Finset.mem_Ioc] at hi
      simp only [Finset.mem_range]
      omega
    · intros; positivity)

end OMA.Hard5.Five

namespace OMA.Hard5.Five

theorem center_pos (t : ℕ) : 0 < center t := by
  rw [center_eq]
  positivity

theorem binomial_nonneg (n i : ℕ) : 0 ≤ binomialMass n i := by unfold binomialMass; positivity

theorem binomial_le_center (t k j : ℕ) : binomialMass (2*t+k) j ≤ center t := by
  induction k generalizing j with
  | zero =>
    simp only [Nat.add_zero]
    unfold binomialMass center
    unfold binomialMass
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast Nat.choose_le_centralBinom j t
  | succ k ih =>
    change binomialMass ((2*t+k)+1) j ≤ _
    cases j with
    | zero =>
      calc
        binomialMass ((2*t+k)+1) 0 = binomialMass (2*t+k) 0 / 2 := by
          simp [binomialMass,pow_succ]; ring
        _ ≤ binomialMass (2*t+k) 0 := by linarith [binomial_nonneg (2*t+k) 0]
        _ ≤ _ := ih 0
    | succ j =>
      have eq : binomialMass ((2*t+k)+1) (j+1) =
          (binomialMass (2*t+k) j + binomialMass (2*t+k) (j+1))/2 := by
        unfold binomialMass
        rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]
        ring
      rw [eq]
      linarith [ih j,ih (j+1)]

theorem shift_abs_le_one (t a b : ℕ) (ht : 0 < t) : |shift a b (t:ℝ)⁻¹| ≤ 1 := by
  have he := shift_eq t a b ht
  have hm := binomial_le_center t (a+b) (t+a)
  rw [show 2*t+(a+b)=(t+a)+(t+b) by omega, he] at hm
  have hpos := center_pos t
  have hn := binomial_nonneg ((t+a)+(t+b)) (t+a)
  rw [he] at hn
  have h : 0 ≤ shift a b (t:ℝ)⁻¹ := nonneg_of_mul_nonneg_right hn hpos
  rw [abs_of_nonneg h]
  nlinarith
end OMA.Hard5.Five

/-! Power series with a geometric majorant, keeping the five lowest coefficients. -/
namespace OMA.Hard5.Maj
open Finset

/-- `f` is, on `0 ≤ x`, `A x ≤ 1/2`, the sum of a power series whose coefficients are at most
`K A^i` in absolute value and whose first five coefficients are `q0, …, q4`. -/
def Good (f : ℝ → ℝ) (q0 q1 q2 q3 q4 K A : ℝ) : Prop :=
  ∃ c : ℕ → ℝ, (c 0 = q0 ∧ c 1 = q1 ∧ c 2 = q2 ∧ c 3 = q3 ∧ c 4 = q4) ∧
    (∀ i, |c i| ≤ K * A^i) ∧ ∀ x : ℝ, 0 ≤ x → A * x ≤ 1/2 → HasSum (fun i => c i * x^i) (f x)

theorem maj_summable {K A x : ℝ} (hA : 0 ≤ A) (hx : 0 ≤ x) (h : A * x ≤ 1/2) :
    Summable fun i : ℕ => K * A^i * x^i := by
  have hs := (summable_geometric_of_lt_one (mul_nonneg hA hx) (by linarith : A * x < 1)).mul_left K
  exact hs.congr fun i => by rw [mul_pow]; ring

theorem norm_summable {c : ℕ → ℝ} {K A x : ℝ} (hc : ∀ i, |c i| ≤ K * A^i) (hA : 0 ≤ A) (hx : 0 ≤ x)
    (h : A * x ≤ 1/2) : Summable fun i => ‖c i * x^i‖ := by
  refine Summable.of_nonneg_of_le (fun i => norm_nonneg _) (fun i => ?_) (maj_summable (K := K) hA hx h)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hx i)]
  exact mul_le_mul_of_nonneg_right (hc i) (pow_nonneg hx i)

theorem mono {f q0 q1 q2 q3 q4 K A K' A'} (h : Good f q0 q1 q2 q3 q4 K A) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hKK : K ≤ K') (hAA : A ≤ A') : Good f q0 q1 q2 q3 q4 K' A' := by
  obtain ⟨c, hq, hc, hs⟩ := h
  refine ⟨c, hq, fun i => (hc i).trans ?_, fun x hx hAx => hs x hx ?_⟩
  · exact mul_le_mul hKK (pow_le_pow_left₀ hA hAA i) (pow_nonneg hA i) (hK.trans hKK)
  · exact (mul_le_mul_of_nonneg_right hAA hx).trans hAx

theorem add {f g p0 p1 p2 p3 p4 q0 q1 q2 q3 q4 K L A} (hf : Good f p0 p1 p2 p3 p4 K A)
    (hg : Good g q0 q1 q2 q3 q4 L A) :
    Good (fun x => f x + g x) (p0+q0) (p1+q1) (p2+q2) (p3+q3) (p4+q4) (K+L) A := by
  obtain ⟨c, ⟨c0,c1,c2,c3,c4⟩, hc, hs⟩ := hf
  obtain ⟨d, ⟨d0,d1,d2,d3,d4⟩, hd, ht⟩ := hg
  refine ⟨fun i => c i + d i, ⟨by simp [c0,d0], by simp [c1,d1], by simp [c2,d2], by simp [c3,d3], by simp [c4,d4]⟩,
    fun i => ?_, fun x hx hA => ?_⟩
  · calc |c i + d i| ≤ |c i| + |d i| := abs_add_le _ _
      _ ≤ K*A^i + L*A^i := add_le_add (hc i) (hd i)
      _ = _ := by ring
  · exact ((hs x hx hA).add (ht x hx hA)).congr_fun fun i => by ring

theorem neg {f p0 p1 p2 p3 p4 K A} (hf : Good f p0 p1 p2 p3 p4 K A) :
    Good (fun x => - f x) (-p0) (-p1) (-p2) (-p3) (-p4) K A := by
  obtain ⟨c, ⟨c0,c1,c2,c3,c4⟩, hc, hs⟩ := hf
  refine ⟨fun i => - c i, ⟨by simp [c0], by simp [c1], by simp [c2], by simp [c3], by simp [c4]⟩,
    fun i => by rw [abs_neg]; exact hc i, fun x hx hA => ?_⟩
  exact (hs x hx hA).neg.congr_fun fun i => by ring

theorem sub {f g p0 p1 p2 p3 p4 q0 q1 q2 q3 q4 K L A} (hf : Good f p0 p1 p2 p3 p4 K A)
    (hg : Good g q0 q1 q2 q3 q4 L A) :
    Good (fun x => f x - g x) (p0-q0) (p1-q1) (p2-q2) (p3-q3) (p4-q4) (K+L) A := by
  have h := add hf (neg hg)
  simpa only [sub_eq_add_neg] using h

theorem mul {f g p0 p1 p2 p3 p4 q0 q1 q2 q3 q4 K L A B} (hf : Good f p0 p1 p2 p3 p4 K A)
    (hg : Good g q0 q1 q2 q3 q4 L B) (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 0 ≤ K) (hL : 0 ≤ L) :
    Good (fun x => f x * g x) (p0*q0) (p0*q1+p1*q0) (p0*q2+p1*q1+p2*q0)
      (p0*q3+p1*q2+p2*q1+p3*q0) (p0*q4+p1*q3+p2*q2+p3*q1+p4*q0) (K*L) (A+B) := by
  obtain ⟨c, ⟨c0,c1,c2,c3,c4⟩, hc, hs⟩ := hf
  obtain ⟨d, ⟨d0,d1,d2,d3,d4⟩, hd, ht⟩ := hg
  refine ⟨fun n => ∑ k ∈ antidiagonal n, c k.1 * d k.2, ⟨?_,?_,?_,?_,?_⟩, fun n => ?_, fun x hx hAB => ?_⟩
  · simp [c0,d0]
  · simp [Finset.Nat.antidiagonal_succ, c0,d0,c1,d1]
  · simp [Finset.Nat.antidiagonal_succ, c0,d0,c1,d1,c2,d2]; ring
  · simp [Finset.Nat.antidiagonal_succ, c0,d0,c1,d1,c2,d2,c3,d3]; ring
  · simp [Finset.Nat.antidiagonal_succ, c0,d0,c1,d1,c2,d2,c3,d3,c4,d4]; ring
  · calc |∑ k ∈ antidiagonal n, c k.1 * d k.2| ≤ ∑ k ∈ antidiagonal n, |c k.1 * d k.2| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ antidiagonal n, K * L * (A^k.1 * B^k.2 * (n.choose k.1 : ℝ)) := by
          apply sum_le_sum
          intro k hk
          have hkn : k.1 ≤ n := by have := mem_antidiagonal.mp hk; omega
          have h1 : (1:ℝ) ≤ n.choose k.1 := by exact_mod_cast Nat.choose_pos hkn
          rw [abs_mul]
          calc |c k.1| * |d k.2| ≤ (K * A^k.1) * (L * B^k.2) :=
                mul_le_mul (hc _) (hd _) (abs_nonneg _) (by positivity)
            _ = K * L * (A^k.1 * B^k.2 * 1) := by ring
            _ ≤ _ := by gcongr
      _ = K * L * (A+B)^n := by
          rw [← mul_sum, Commute.add_pow' (Commute.all A B)]
          congr 1
          apply sum_congr rfl
          intro k _
          rw [nsmul_eq_mul]; ring
  · have hA' : A * x ≤ 1/2 := by nlinarith [mul_nonneg hB hx]
    have hB' : B * x ≤ 1/2 := by nlinarith [mul_nonneg hA hx]
    have n1 := norm_summable hc hA hx hA'
    have n2 := norm_summable hd hB hx hB'
    have e : ∀ n, ∑ k ∈ antidiagonal n, (c k.1 * x^k.1) * (d k.2 * x^k.2) =
        (∑ k ∈ antidiagonal n, c k.1 * d k.2) * x^n := by
      intro n
      rw [sum_mul]
      apply sum_congr rfl
      intro k hk
      rw [← mem_antidiagonal.mp hk, pow_add]
      ring
    have hsum := summable_norm_sum_mul_antidiagonal_of_summable_norm n1 n2
    have hval := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm n1 n2
    simp_rw [e] at hsum hval
    rw [(hs x hx hA').tsum_eq, (ht x hx hB').tsum_eq] at hval
    show HasSum _ (f x * g x)
    rw [hval]
    exact hsum.of_norm.hasSum

theorem const (a : ℝ) : Good (fun _ => a) a 0 0 0 0 |a| 0 := by
  refine ⟨fun i => if i = 0 then a else 0, by simp, fun i => ?_, fun x _ _ => ?_⟩
  · by_cases h : i = 0 <;> simp [h]
  · convert hasSum_ite_eq (α := ℝ) 0 a using 1
    ext i
    by_cases h : i = 0 <;> simp [h]

theorem sum {s : Finset ℕ} {F : ℕ → ℝ → ℝ} {q0 q1 q2 q3 q4 : ℕ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ j ∈ s, Good (F j) (q0 j) (q1 j) (q2 j) (q3 j) (q4 j) 1 A) :
    Good (fun x => ∑ j ∈ s, F j x) (∑ j ∈ s, q0 j) (∑ j ∈ s, q1 j) (∑ j ∈ s, q2 j)
      (∑ j ∈ s, q3 j) (∑ j ∈ s, q4 j) s.card A := by
  induction s using Finset.induction_on with
  | empty => simpa using mono (const 0) le_rfl (by simp) (le_refl _) hA
  | @insert j s hj ih =>
    have E := add (h j (by simp)) (ih (fun k hk => h k (by simp [hk])))
    simpa [Finset.sum_insert hj,Finset.card_insert_of_notMem hj,add_comm (1:ℝ)] using E

/-- `(1 + α x) / (1 + β x)`. -/
theorem ratio {α β H : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαH : α ≤ H) (hβH : β ≤ H) :
    Good (fun x => (1 + α*x) * (1+β*x)⁻¹) 1 (α-β) (-β*(α-β)) (β^2*(α-β)) (-β^3*(α-β)) 1 H := by
  have hH : 0 ≤ H := hα.trans hαH
  refine ⟨fun i => if i = 0 then 1 else (-β)^(i-1) * (α-β), ?_, fun i => ?_, fun x hx hA => ?_⟩
  · refine ⟨by simp, by simp, by simp, ?_, ?_⟩
    all_goals simp
    all_goals ring
  · rcases Nat.eq_zero_or_pos i with h|h
    · simp [h]
    · obtain ⟨j, rfl⟩ : ∃ j, i = j+1 := ⟨i-1, by omega⟩
      simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, abs_mul, abs_pow, abs_neg, abs_of_nonneg hβ,
        one_mul, pow_succ]
      exact mul_le_mul (pow_le_pow_left₀ hβ hβH j) (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _) (by positivity)
  · have hb : β * x ≤ 1/2 := (mul_le_mul_of_nonneg_right hβH hx).trans hA
    have hb0 : 0 ≤ β * x := mul_nonneg hβ hx
    have g := hasSum_geometric_of_abs_lt_one (r := -(β*x)) (by rw [abs_neg, abs_of_nonneg hb0]; linarith)
    have g2 := g.mul_left ((α-β)*x)
    rw [← hasSum_nat_add_iff' 1]
    have e2 : (1 + α*x) * (1 + β*x)⁻¹ -
        ∑ i ∈ range 1, (if i = 0 then 1 else (-β) ^ (i - 1) * (α - β)) * x ^ i =
        (α-β)*x*(1 - -(β*x))⁻¹ := by
      simp only [range_one, sum_singleton, if_true, pow_zero, mul_one]
      have : (1 + β*x) ≠ 0 := by positivity
      rw [show (1 - -(β*x)) = 1 + β*x by ring]
      field_simp
      ring
    show HasSum _ ((1 + α*x) * (1 + β*x)⁻¹ - ∑ i ∈ range 1, (if i = 0 then 1 else (-β) ^ (i - 1) * (α - β)) * x ^ i)
    rw [e2]
    refine g2.congr_fun fun i => ?_
    simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
    rw [show -(β*x) = (-β)*x by ring, mul_pow, pow_succ]
    ring

theorem tail_bound {f : ℝ → ℝ} {v K A : ℝ} (h : Good f 0 0 0 0 v K A) (hA : 0 ≤ A) (hK : 0 ≤ K)
    {x : ℝ} (hx : 0 ≤ x) (hAx : A*x ≤ 1/2) : |f x| ≤ 2*K*A^4*x^4 ∧ |f x - v*x^4| ≤ 2*K*A^5*x^5 := by
  obtain ⟨c, ⟨c0,c1,c2,c3,c4⟩, hc, hs⟩ := h
  have hf := hs x hx hAx
  have key : ∀ m : ℕ, |f x - ∑ i ∈ range m, c i * x^i| ≤ 2*K*A^m*x^m := by
    intro m
    have h1 := (hasSum_nat_add_iff' m).mpr hf
    have hg : HasSum (fun i : ℕ => K*A^m*x^m*(A*x)^i) (K*A^m*x^m*(1-A*x)⁻¹) :=
      (hasSum_geometric_of_lt_one (mul_nonneg hA hx) (by linarith)).mul_left _
    have hb : ‖f x - ∑ i ∈ range m, c i * x^i‖ ≤ K*A^m*x^m*(1-A*x)⁻¹ := by
      rw [← h1.tsum_eq]
      refine (tsum_of_norm_bounded hg fun i => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hx _)]
      calc |c (i+m)| * x^(i+m) ≤ K*A^(i+m)*x^(i+m) := mul_le_mul_of_nonneg_right (hc _) (pow_nonneg hx _)
        _ = _ := by rw [mul_pow, pow_add, pow_add]; ring
    rw [Real.norm_eq_abs] at hb
    refine hb.trans ?_
    have h2 : (1-A*x)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have h3 : 0 ≤ K*A^m*x^m := by positivity
    nlinarith
  refine ⟨?_, ?_⟩
  · have := key 4
    simpa [sum_range_succ, c0, c1, c2, c3] using this
  · have := key 5
    simpa [sum_range_succ, c0, c1, c2, c3, c4] using this

end OMA.Hard5.Maj

namespace OMA.Hard5.Five
open OMA.Hard5.Maj Finset

noncomputable def p1 (a b : ℝ) : ℝ := (-a^2 + 2*a*b - a - b^2 - b)/4
noncomputable def p2 (a b : ℝ) : ℝ := (a^4 - 4*a^3*b + 6*a^3 + 6*a^2*b^2 - 6*a^2*b + 7*a^2 - 4*a*b^3 - 6*a*b^2 - 2*a*b + 2*a + b^4 + 6*b^3 + 7*b^2 + 2*b)/32
noncomputable def p3 (a b : ℝ) : ℝ := (-a^6 + 6*a^5*b - 15*a^5 - 15*a^4*b^2 + 45*a^4*b - 61*a^4 + 20*a^3*b^3 - 30*a^3*b^2 + 64*a^3*b - 81*a^3 - 15*a^2*b^4 - 30*a^2*b^3 - 6*a^2*b^2 + 21*a^2*b - 34*a^2 + 6*a*b^5 + 45*a*b^4 + 64*a*b^3 + 21*a*b^2 - 4*a*b - b^6 - 15*b^5 - 61*b^4 - 81*b^3 - 34*b^2)/384
noncomputable def p4 (a b : ℝ) : ℝ := (a^8 - 8*a^7*b + 28*a^7 + 28*a^6*b^2 - 140*a^6*b + 250*a^6 - 56*a^5*b^3 + 252*a^5*b^2 - 660*a^5*b + 880*a^5 + 70*a^4*b^4 - 140*a^4*b^3 + 390*a^4*b^2 - 960*a^4*b + 1273*a^4 - 56*a^3*b^5 - 140*a^3*b^4 + 40*a^3*b^3 + 80*a^3*b^2 - 412*a^3*b + 676*a^3 + 28*a^2*b^6 + 252*a^2*b^5 + 390*a^2*b^4 + 80*a^2*b^3 - 42*a^2*b^2 + 44*a^2*b + 12*a^2 - 8*a*b^7 - 140*a*b^6 - 660*a*b^5 - 960*a*b^4 - 412*a*b^3 + 44*a*b^2 + 24*a*b - 48*a + b^8 + 28*b^7 + 250*b^6 + 880*b^5 + 1273*b^4 + 676*b^3 + 12*b^2 - 48*b)/6144
noncomputable def prim1 (h j : ℝ) : ℝ := (-3*h^2*j + 6*h*j^2 + 3*h*j - 4*j^3 - 6*j^2 - 2*j)/12
noncomputable def prim2 (h j : ℝ) : ℝ := (15*h^4*j - 60*h^3*j^2 + 30*h^3*j + 120*h^2*j^3 - 15*h^2*j - 120*h*j^4 - 120*h*j^3 - 60*h*j^2 - 30*h*j + 48*j^5 + 120*j^4 + 160*j^3 + 120*j^2 + 32*j)/480
noncomputable def prim3 (h j : ℝ) : ℝ := (-35*h^6*j + 210*h^5*j^2 - 315*h^5*j - 700*h^4*j^3 + 1050*h^4*j^2 - 385*h^4*j + 1400*h^3*j^4 - 1400*h^3*j^3 + 490*h^3*j^2 + 455*h^3*j - 1680*h^2*j^5 - 980*h^2*j^3 - 1050*h^2*j^2 + 420*h^2*j + 1120*h*j^6 + 1680*h*j^5 + 3080*h*j^4 + 3080*h*j^3 + 420*h*j^2 - 140*h*j - 320*j^7 - 1120*j^6 - 2912*j^5 - 4480*j^4 - 3360*j^3 - 1120*j^2 - 128*j)/13440
noncomputable def prim4 (h j : ℝ) : ℝ := (315*h^8*j - 2520*h^7*j^2 + 6300*h^7*j + 11760*h^6*j^3 - 35280*h^6*j^2 + 31710*h^6*j - 35280*h^5*j^4 + 105840*h^5*j^3 - 110880*h^5*j^2 + 25200*h^5*j + 70560*h^4*j^5 - 176400*h^4*j^4 + 193200*h^4*j^3 - 25200*h^4*j^2 - 64365*h^4*j - 94080*h^3*j^6 + 141120*h^3*j^5 - 210000*h^3*j^4 - 25200*h^3*j^3 + 150360*h^3*j^2 - 56700*h^3*j + 80640*h^2*j^7 + 252000*h^2*j^5 + 176400*h^2*j^4 - 124320*h^2*j^3 + 60480*h^2*j^2 + 32340*h^2*j - 40320*h*j^8 - 80640*h*j^7 - 309120*h*j^6 - 463680*h*j^5 - 278880*h*j^4 - 161280*h*j^3 - 36960*h*j^2 + 25200*h*j + 8960*j^9 + 40320*j^8 + 168960*j^7 + 403200*j^6 + 575232*j^5 + 524160*j^4 + 232960*j^3 - 18432*j)/1935360
noncomputable def K1 (a b : ℝ) : ℝ := prim1 (a+b) b - prim1 (a+b) a
noncomputable def K2 (a b : ℝ) : ℝ := prim2 (a+b) b - prim2 (a+b) a
noncomputable def K3 (a b : ℝ) : ℝ := prim3 (a+b) b - prim3 (a+b) a
noncomputable def K4 (a b : ℝ) : ℝ := prim4 (a+b) b - prim4 (a+b) a

set_option maxHeartbeats 1000000 in
theorem step_good (a b : ℕ) (f : ℝ → ℝ) (A H : ℝ) (hA : 0 ≤ A) (hH : (a:ℝ)+b+1 ≤ H)
    (h : Good f 1 (p1 a b) (p2 a b) (p3 a b) (p4 a b) 1 A) :
    Good (fun x => f x * rise a b x) 1 (p1 ((a:ℝ)+1) b) (p2 ((a:ℝ)+1) b) (p3 ((a:ℝ)+1) b)
      (p4 ((a:ℝ)+1) b) 1 (A+H) := by
  have ha : (0:ℝ) ≤ a := Nat.cast_nonneg a
  have hb : (0:ℝ) ≤ b := Nat.cast_nonneg b
  have r := ratio (α := ((a:ℝ)+b+1)/2) (β := (a:ℝ)+1) (H := H) (by positivity) (by positivity)
    (by linarith) (by linarith)
  have q := Maj.mul h r hA (by linarith) zero_le_one zero_le_one
  convert q using 1
  · rfl
  · ring
  · unfold p1; ring
  · unfold p2 p1; ring
  · unfold p3 p2 p1; ring
  · unfold p4 p3 p2 p1; ring
  · ring

theorem side_good (b : ℕ) (H : ℝ) (hH : (b:ℝ)+1 ≤ H) :
    Good (side b) 1 (p1 b 0) (p2 b 0) (p3 b 0) (p4 b 0) 1 (b*H) := by
  have hH0 : 0 ≤ H := by have : (0:ℝ) ≤ b := Nat.cast_nonneg b; linarith
  induction b with
  | zero => simpa [side,p1,p2,p3,p4] using (const (1:ℝ))
  | succ b ih =>
    push_cast at hH
    have h := step_good b 0 (side b) (b*H) H (by positivity) (by push_cast; linarith)
      (by simpa using ih (by linarith))
    have e : ((b+1:ℕ):ℝ)*H = b*H+H := by push_cast; ring
    rw [e]
    simpa only [Nat.cast_succ,Nat.cast_zero, side] using h

theorem shift_good (a b : ℕ) (H : ℝ) (hH : (a:ℝ)+b+1 ≤ H) :
    Good (shift a b) 1 (p1 a b) (p2 a b) (p3 a b) (p4 a b) 1 ((a+b)*H) := by
  have hb : (0:ℝ) ≤ b := Nat.cast_nonneg b
  have hH0 : 0 ≤ H := by have : (0:ℝ) ≤ a := Nat.cast_nonneg a; linarith
  induction a with
  | zero =>
    have h := side_good b H (by push_cast at hH; linarith)
    convert h using 1 <;> simp [shift,p1,p2,p3,p4]
  | succ a ih =>
    push_cast at hH
    have h := step_good a b (shift a b) ((a+b)*H) H (by positivity) (by linarith) (ih (by linarith))
    have e : ((a+1:ℕ):ℝ)+b = (a+b)+1 := by push_cast; ring
    rw [e, add_mul, one_mul]
    simpa only [Nat.cast_succ,shift] using h

set_option maxHeartbeats 1000000 in
theorem k1_sum (a b : ℕ) (hab : a ≤ b) :
    (∑ j ∈ Ioc a b, p1 j (a+b-j:ℕ)) = K1 a b := by
  have h1 (j : ℕ) (hj : j ∈ Ioc a b) :
      p1 j (a+b-j:ℕ) = prim1 (a+b) j - prim1 (a+b) (j-1:ℕ) := by
    obtain ⟨hja,hjb⟩ := mem_Ioc.mp hj
    rw [Nat.cast_sub (by omega : j ≤ a+b),Nat.cast_sub (by omega : 1 ≤ j)]
    push_cast
    unfold prim1 p1
    ring
  rw [sum_congr rfl h1, antidif (fun j => prim1 (a+b) j) a b hab]
  rfl

set_option maxHeartbeats 1000000 in
theorem k2_sum (a b : ℕ) (hab : a ≤ b) :
    (∑ j ∈ Ioc a b, p2 j (a+b-j:ℕ)) = K2 a b := by
  have h1 (j : ℕ) (hj : j ∈ Ioc a b) :
      p2 j (a+b-j:ℕ) = prim2 (a+b) j - prim2 (a+b) (j-1:ℕ) := by
    obtain ⟨hja,hjb⟩ := mem_Ioc.mp hj
    rw [Nat.cast_sub (by omega : j ≤ a+b),Nat.cast_sub (by omega : 1 ≤ j)]
    push_cast
    unfold prim2 p2
    ring
  rw [sum_congr rfl h1, antidif (fun j => prim2 (a+b) j) a b hab]
  rfl

set_option maxHeartbeats 1000000 in
theorem k3_sum (a b : ℕ) (hab : a ≤ b) :
    (∑ j ∈ Ioc a b, p3 j (a+b-j:ℕ)) = K3 a b := by
  have h1 (j : ℕ) (hj : j ∈ Ioc a b) :
      p3 j (a+b-j:ℕ) = prim3 (a+b) j - prim3 (a+b) (j-1:ℕ) := by
    obtain ⟨hja,hjb⟩ := mem_Ioc.mp hj
    rw [Nat.cast_sub (by omega : j ≤ a+b),Nat.cast_sub (by omega : 1 ≤ j)]
    push_cast
    unfold prim3 p3
    ring
  rw [sum_congr rfl h1, antidif (fun j => prim3 (a+b) j) a b hab]
  rfl

set_option maxHeartbeats 1000000 in
theorem k4_sum (a b : ℕ) (hab : a ≤ b) :
    (∑ j ∈ Ioc a b, p4 j (a+b-j:ℕ)) = K4 a b := by
  have h1 (j : ℕ) (hj : j ∈ Ioc a b) :
      p4 j (a+b-j:ℕ) = prim4 (a+b) j - prim4 (a+b) (j-1:ℕ) := by
    obtain ⟨hja,hjb⟩ := mem_Ioc.mp hj
    rw [Nat.cast_sub (by omega : j ≤ a+b),Nat.cast_sub (by omega : 1 ≤ j)]
    push_cast
    unfold prim4 p4
    ring
  rw [sum_congr rfl h1, antidif (fun j => prim4 (a+b) j) a b hab]
  rfl

theorem kernel_good (a b : ℕ) (hab : a ≤ b) (H : ℝ) (hH : (a:ℝ)+b+1 ≤ H) :
    Good (kernel a b) ((b:ℝ)-a) (K1 a b) (K2 a b) (K3 a b) (K4 a b) H (H^2) := by
  have ha : (0:ℝ) ≤ a := Nat.cast_nonneg a
  have hb : (0:ℝ) ≤ b := Nat.cast_nonneg b
  have hH0 : 0 ≤ H := by linarith
  have h := Maj.sum (s := Ioc a b) (F := fun j => shift j (a+b-j)) (q0 := fun _ => 1)
    (q1 := fun j => p1 j (a+b-j:ℕ)) (q2 := fun j => p2 j (a+b-j:ℕ))
    (q3 := fun j => p3 j (a+b-j:ℕ)) (q4 := fun j => p4 j (a+b-j:ℕ)) (A := H^2) (by positivity)
    (fun j hj => by
      obtain ⟨hja,hjb⟩ := mem_Ioc.mp hj
      have e : (j:ℝ) + ((a+b-j:ℕ):ℝ) = a+b := by
        rw [Nat.cast_sub (by omega : j ≤ a+b)]; push_cast; ring
      refine mono (shift_good j (a+b-j) H (by rw [e]; linarith)) ?_ zero_le_one le_rfl ?_
      · rw [e]; positivity
      · rw [e, sq]; exact mul_le_mul_of_nonneg_right (by linarith) hH0)
  rw [k1_sum a b hab, k2_sum a b hab, k3_sum a b hab, k4_sum a b hab] at h
  simp only [sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one] at h
  have h2 := mono h (by positivity) (by positivity) (show ((b-a:ℕ):ℝ) ≤ H by
    rw [Nat.cast_sub hab]; linarith) (le_refl (H^2))
  rw [Nat.cast_sub hab] at h2
  exact h2

end OMA.Hard5.Five

namespace OMA.Hard5.Five
open OMA.Hard5.Maj Finset

set_option maxHeartbeats 8000000 in
theorem coef0 (a b c d : ℝ) : ((b-a)*(d-c)) - ((c-a)*(d-b)) + ((d-a)*(c-b)) - ((b-0)*(d-c)) + ((c-0)*(d-b)) - ((d-0)*(c-b)) + ((a-0)*(d-c)) - ((c-0)*(d-a)) + ((d-0)*(c-a)) - ((a-0)*(d-b)) + ((b-0)*(d-a)) - ((d-0)*(b-a)) + ((a-0)*(c-b)) - ((b-0)*(c-a)) + ((c-0)*(b-a)) = 0 := by
  ring

set_option maxHeartbeats 8000000 in
theorem coef1 (a b c d : ℝ) : ((b-a)*K1 c d + K1 a b*(d-c)) - ((c-a)*K1 b d + K1 a c*(d-b)) + ((d-a)*K1 b c + K1 a d*(c-b)) - ((b-0)*K1 c d + K1 0 b*(d-c)) + ((c-0)*K1 b d + K1 0 c*(d-b)) - ((d-0)*K1 b c + K1 0 d*(c-b)) + ((a-0)*K1 c d + K1 0 a*(d-c)) - ((c-0)*K1 a d + K1 0 c*(d-a)) + ((d-0)*K1 a c + K1 0 d*(c-a)) - ((a-0)*K1 b d + K1 0 a*(d-b)) + ((b-0)*K1 a d + K1 0 b*(d-a)) - ((d-0)*K1 a b + K1 0 d*(b-a)) + ((a-0)*K1 b c + K1 0 a*(c-b)) - ((b-0)*K1 a c + K1 0 b*(c-a)) + ((c-0)*K1 a b + K1 0 c*(b-a)) = 0 := by
  unfold K1 prim1
  ring

set_option maxHeartbeats 8000000 in
theorem coef2 (a b c d : ℝ) : ((b-a)*K2 c d + K1 a b*K1 c d + K2 a b*(d-c)) - ((c-a)*K2 b d + K1 a c*K1 b d + K2 a c*(d-b)) + ((d-a)*K2 b c + K1 a d*K1 b c + K2 a d*(c-b)) - ((b-0)*K2 c d + K1 0 b*K1 c d + K2 0 b*(d-c)) + ((c-0)*K2 b d + K1 0 c*K1 b d + K2 0 c*(d-b)) - ((d-0)*K2 b c + K1 0 d*K1 b c + K2 0 d*(c-b)) + ((a-0)*K2 c d + K1 0 a*K1 c d + K2 0 a*(d-c)) - ((c-0)*K2 a d + K1 0 c*K1 a d + K2 0 c*(d-a)) + ((d-0)*K2 a c + K1 0 d*K1 a c + K2 0 d*(c-a)) - ((a-0)*K2 b d + K1 0 a*K1 b d + K2 0 a*(d-b)) + ((b-0)*K2 a d + K1 0 b*K1 a d + K2 0 b*(d-a)) - ((d-0)*K2 a b + K1 0 d*K1 a b + K2 0 d*(b-a)) + ((a-0)*K2 b c + K1 0 a*K1 b c + K2 0 a*(c-b)) - ((b-0)*K2 a c + K1 0 b*K1 a c + K2 0 b*(c-a)) + ((c-0)*K2 a b + K1 0 c*K1 a b + K2 0 c*(b-a)) = 0 := by
  unfold K1 prim1 K2 prim2
  ring

set_option maxHeartbeats 8000000 in
theorem coef3 (a b c d : ℝ) : ((b-a)*K3 c d + K1 a b*K2 c d + K2 a b*K1 c d + K3 a b*(d-c)) - ((c-a)*K3 b d + K1 a c*K2 b d + K2 a c*K1 b d + K3 a c*(d-b)) + ((d-a)*K3 b c + K1 a d*K2 b c + K2 a d*K1 b c + K3 a d*(c-b)) - ((b-0)*K3 c d + K1 0 b*K2 c d + K2 0 b*K1 c d + K3 0 b*(d-c)) + ((c-0)*K3 b d + K1 0 c*K2 b d + K2 0 c*K1 b d + K3 0 c*(d-b)) - ((d-0)*K3 b c + K1 0 d*K2 b c + K2 0 d*K1 b c + K3 0 d*(c-b)) + ((a-0)*K3 c d + K1 0 a*K2 c d + K2 0 a*K1 c d + K3 0 a*(d-c)) - ((c-0)*K3 a d + K1 0 c*K2 a d + K2 0 c*K1 a d + K3 0 c*(d-a)) + ((d-0)*K3 a c + K1 0 d*K2 a c + K2 0 d*K1 a c + K3 0 d*(c-a)) - ((a-0)*K3 b d + K1 0 a*K2 b d + K2 0 a*K1 b d + K3 0 a*(d-b)) + ((b-0)*K3 a d + K1 0 b*K2 a d + K2 0 b*K1 a d + K3 0 b*(d-a)) - ((d-0)*K3 a b + K1 0 d*K2 a b + K2 0 d*K1 a b + K3 0 d*(b-a)) + ((a-0)*K3 b c + K1 0 a*K2 b c + K2 0 a*K1 b c + K3 0 a*(c-b)) - ((b-0)*K3 a c + K1 0 b*K2 a c + K2 0 b*K1 a c + K3 0 b*(c-a)) + ((c-0)*K3 a b + K1 0 c*K2 a b + K2 0 c*K1 a b + K3 0 c*(b-a)) = 0 := by
  unfold K1 prim1 K2 prim2 K3 prim3
  ring

set_option maxHeartbeats 8000000 in
theorem coef4 (a b c d : ℝ) : ((b-a)*K4 c d + K1 a b*K3 c d + K2 a b*K2 c d + K3 a b*K1 c d + K4 a b*(d-c)) - ((c-a)*K4 b d + K1 a c*K3 b d + K2 a c*K2 b d + K3 a c*K1 b d + K4 a c*(d-b)) + ((d-a)*K4 b c + K1 a d*K3 b c + K2 a d*K2 b c + K3 a d*K1 b c + K4 a d*(c-b)) - ((b-0)*K4 c d + K1 0 b*K3 c d + K2 0 b*K2 c d + K3 0 b*K1 c d + K4 0 b*(d-c)) + ((c-0)*K4 b d + K1 0 c*K3 b d + K2 0 c*K2 b d + K3 0 c*K1 b d + K4 0 c*(d-b)) - ((d-0)*K4 b c + K1 0 d*K3 b c + K2 0 d*K2 b c + K3 0 d*K1 b c + K4 0 d*(c-b)) + ((a-0)*K4 c d + K1 0 a*K3 c d + K2 0 a*K2 c d + K3 0 a*K1 c d + K4 0 a*(d-c)) - ((c-0)*K4 a d + K1 0 c*K3 a d + K2 0 c*K2 a d + K3 0 c*K1 a d + K4 0 c*(d-a)) + ((d-0)*K4 a c + K1 0 d*K3 a c + K2 0 d*K2 a c + K3 0 d*K1 a c + K4 0 d*(c-a)) - ((a-0)*K4 b d + K1 0 a*K3 b d + K2 0 a*K2 b d + K3 0 a*K1 b d + K4 0 a*(d-b)) + ((b-0)*K4 a d + K1 0 b*K3 a d + K2 0 b*K2 a d + K3 0 b*K1 a d + K4 0 b*(d-a)) - ((d-0)*K4 a b + K1 0 d*K3 a b + K2 0 d*K2 a b + K3 0 d*K1 a b + K4 0 d*(b-a)) + ((a-0)*K4 b c + K1 0 a*K3 b c + K2 0 a*K2 b c + K3 0 a*K1 b c + K4 0 a*(c-b)) - ((b-0)*K4 a c + K1 0 b*K3 a c + K2 0 b*K2 a c + K3 0 b*K1 a c + K4 0 b*(c-a)) + ((c-0)*K4 a b + K1 0 c*K3 a b + K2 0 c*K2 a b + K3 0 c*K1 a b + K4 0 c*(b-a)) = a*b*c*d*(b-a)*(c-a)*(d-a)*(c-b)*(d-b)*(d-c)/768 := by
  unfold K1 prim1 K2 prim2 K3 prim3 K4 prim4
  ring

end OMA.Hard5.Five

namespace OMA.Hard5.Five
open OMA.Hard5.Maj Finset Filter Topology

noncomputable def scaled (a b c d : ℕ) (x : ℝ) : ℝ :=
  bpf (fun i j => kernel ((![0,a,b,c,d] : Fin 5 → ℕ) i) ((![0,a,b,c,d] : Fin 5 → ℕ) j) x)

noncomputable def vand (a b c d : ℝ) : ℝ := a*b*c*d*(b-a)*(c-a)*(d-a)*(c-b)*(d-b)*(d-c)

set_option maxHeartbeats 2000000 in
theorem scaled_good (a b c d : ℕ) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (H : ℝ)
    (hH : 2*(d:ℝ)+1 ≤ H) :
    Good (scaled a b c d) 0 0 0 0 (vand a b c d/768) (15*H^2) (2*H^2) := by
  have hd : (0:ℝ) ≤ d := Nat.cast_nonneg d
  have hH0 : 0 ≤ H := by linarith
  have k (u w : ℕ) (huw : u ≤ w) (hw : w ≤ d) :
      Good (kernel u w) ((w:ℝ)-u) (K1 u w) (K2 u w) (K3 u w) (K4 u w) H (H^2) := by
    refine kernel_good u w huw H ?_
    have h1 : (u:ℝ) ≤ d := by exact_mod_cast huw.trans hw
    have h2 : (w:ℝ) ≤ d := by exact_mod_cast hw
    linarith
  have m (u w p q : ℕ) (h1 : u ≤ w) (h2 : w ≤ d) (h3 : p ≤ q) (h4 : q ≤ d) :=
    Maj.mul (k u w h1 h2) (k p q h3 h4) (sq_nonneg H) (sq_nonneg H) hH0 hH0
  have t0 := m a b c d (by omega) (by omega) (by omega) (by omega)
  have t1 := m a c b d (by omega) (by omega) (by omega) (by omega)
  have t2 := m a d b c (by omega) (by omega) (by omega) (by omega)
  have t3 := m 0 b c d (by omega) (by omega) (by omega) (by omega)
  have t4 := m 0 c b d (by omega) (by omega) (by omega) (by omega)
  have t5 := m 0 d b c (by omega) (by omega) (by omega) (by omega)
  have t6 := m 0 a c d (by omega) (by omega) (by omega) (by omega)
  have t7 := m 0 c a d (by omega) (by omega) (by omega) (by omega)
  have t8 := m 0 d a c (by omega) (by omega) (by omega) (by omega)
  have t9 := m 0 a b d (by omega) (by omega) (by omega) (by omega)
  have t10 := m 0 b a d (by omega) (by omega) (by omega) (by omega)
  have t11 := m 0 d a b (by omega) (by omega) (by omega) (by omega)
  have t12 := m 0 a b c (by omega) (by omega) (by omega) (by omega)
  have t13 := m 0 b a c (by omega) (by omega) (by omega) (by omega)
  have t14 := m 0 c a b (by omega) (by omega) (by omega) (by omega)
  have r0 := t0
  have r1 := Maj.sub r0 t1
  have r2 := Maj.add r1 t2
  have r3 := Maj.sub r2 t3
  have r4 := Maj.add r3 t4
  have r5 := Maj.sub r4 t5
  have r6 := Maj.add r5 t6
  have r7 := Maj.sub r6 t7
  have r8 := Maj.add r7 t8
  have r9 := Maj.sub r8 t9
  have r10 := Maj.add r9 t10
  have r11 := Maj.sub r10 t11
  have r12 := Maj.add r11 t12
  have r13 := Maj.sub r12 t13
  have r14 := Maj.add r13 t14
  have e0 := coef0 a b c d
  have e1 := coef1 a b c d
  have e2 := coef2 a b c d
  have e3 := coef3 a b c d
  have e4 := coef4 a b c d
  convert r14 using 1
  · rfl
  · rw [← e0]; push_cast; rfl
  · rw [← e1]; push_cast; rfl
  · rw [← e2]; push_cast; rfl
  · rw [← e3]; push_cast; rfl
  · unfold vand; rw [← e4]; push_cast; rfl
  · ring
  · ring

end OMA.Hard5.Five

namespace OMA.Hard5.Five
open OMA.Hard5.Maj Finset Filter Topology

theorem rebase (x y z w v t : ℕ) (ht : 0<t) :
    minorMass (t+(x+y+z+w+v+4)) (x,y,z,w,v) =
      center t ^ 2 * scaled (v+1) (v+w+2) (v+w+z+3) (v+w+z+y+4) (t:ℝ)⁻¹ := by
  let D := x+y+z+w+v+4
  let g : Gaps := (x,y,z,w,v)
  change minorMass (t+D) g = _
  rw [exact_minor g (by dsimp [D,g,deficits]; omega)]
  have h0 : t+D-deficits g 0=t+0 := by dsimp [D,g,deficits]; omega
  have h1 : t+D-deficits g 1=t+(v+1) := by dsimp [D,g,deficits]; omega
  have h2 : t+D-deficits g 2=t+(v+w+2) := by dsimp [D,g,deficits]; omega
  have h3 : t+D-deficits g 3=t+(v+w+z+3) := by dsimp [D,g,deficits]; omega
  have h4 : t+D-deficits g 4=t+(v+w+z+y+4) := by dsimp [D,g,deficits]; omega
  unfold scaled bpf
  dsimp only
  rw [h0,h1,h2,h3,h4]
  simp_rw [kernel_eq _ _ _ ht]
  simp only [Matrix.cons_val]
  ring

theorem vand_gap (x y z w v : ℕ) :
    vand ((v+1:ℕ):ℝ) ((v+w+2:ℕ):ℝ) ((v+w+z+3:ℕ):ℝ) ((v+w+z+y+4:ℕ):ℝ) = gapDelta (x,y,z,w,v) := by
  unfold vand gapDelta deltaG
  push_cast
  ring

/-- `n^5` times the minor tends to `Δ/(768 π)`. -/
theorem pointwise (g : Gaps) :
    Tendsto (fun n : ℕ => (n:ℝ)^5 * minorMass (n-2) g) atTop
      (𝓝 (gapDelta g / (768*Real.pi))) := by
  obtain ⟨x,y,z,w,v⟩ := g
  let D := x+y+z+w+v+4
  let a := v+1
  let b := v+w+2
  let c := v+w+z+3
  let d := v+w+z+y+4
  let H : ℝ := 2*(d:ℝ)+1
  have hg := scaled_good a b c d (by dsimp [a,b]; omega) (by dsimp [b,c]; omega)
    (by dsimp [c,d]; omega) H le_rfl
  have hv : vand (a:ℝ) b c d = gapDelta (x,y,z,w,v) := vand_gap x y z w v
  rw [hv] at hg
  set V := gapDelta (x,y,z,w,v)
  have hH0 : 0 ≤ H := by dsimp [H]; positivity
  have hi : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hj : Tendsto (fun t : ℕ => (t:ℝ)^4 * scaled a b c d (t:ℝ)⁻¹) atTop (𝓝 (V/768)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hz : Tendsto (fun t : ℕ => 2*(15*H^2)*(2*H^2)^5 * (t:ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using hi.const_mul (2*(15*H^2)*(2*H^2)^5)
    have hsm : ∀ᶠ t : ℕ in atTop, 2*H^2*(t:ℝ)⁻¹ ≤ 1/2 := by
      have h0 := hi.const_mul (2*H^2)
      rw [mul_zero] at h0
      exact h0.eventually (ge_mem_nhds (by norm_num))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
      (Eventually.of_forall fun t => norm_nonneg _) ?_
    filter_upwards [hsm, eventually_ge_atTop 1] with t ht ht1
    have tp : (0:ℝ) < t := by exact_mod_cast ht1
    have hb := (tail_bound hg (by positivity) (by positivity) (inv_nonneg.mpr tp.le) ht).2
    rw [Real.norm_eq_abs]
    have e : (t:ℝ)^4 * scaled a b c d (t:ℝ)⁻¹ - V/768 =
        (t:ℝ)^4 * (scaled a b c d (t:ℝ)⁻¹ - V/768*((t:ℝ)⁻¹)^4) := by field_simp
    rw [e, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (t:ℝ)^4)]
    calc _ ≤ (t:ℝ)^4 * (2*(15*H^2)*(2*H^2)^5*((t:ℝ)⁻¹)^5) := by gcongr
      _ = _ := by field_simp
  have hcombined := wallis_center.mul hj
  have hr := (tendsto_const_nhds (x := (1:ℝ))).add ((tendsto_const_nhds (x := ((D+2:ℕ):ℝ))).mul hi)
  have hl := (hr.pow 5).mul hcombined
  convert (tendsto_add_atTop_iff_nat (D+2)).mp (hl.congr' ?_) using 1
  · congr 1; simp; ring
  filter_upwards [eventually_ge_atTop 1] with t ht
  have tm : (t:ℝ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by omega)
  have hb := rebase x y z w v t ht
  change (1+((D+2:ℕ):ℝ)*(t:ℝ)⁻¹)^5 *
    (((t:ℝ)*center t^2)*(t^4 * scaled a b c d (t:ℝ)⁻¹)) =
      ((t+(D+2):ℕ):ℝ)^5 * minorMass (t+(D+2)-2) (x,y,z,w,v)
  rw [show t+(D+2)-2=t+D by omega, show minorMass (t+D) (x,y,z,w,v) = center t ^ 2 * scaled a b c d (t:ℝ)⁻¹ from hb]
  push_cast
  field_simp

end OMA.Hard5.Five

namespace OMA.Hard5.Five
open OMA.Hard5.Maj Finset Filter Topology

theorem stepA {x y n : ℝ} (hx : |x| ≤ n) (hy : |y| ≤ 1) : |x + y| ≤ n + 1 :=
  (abs_add_le x y).trans (add_le_add hx hy)

theorem stepS {x y n : ℝ} (hx : |x| ≤ n) (hy : |y| ≤ 1) : |x - y| ≤ n + 1 :=
  (abs_sub x y).trans (add_le_add hx hy)

theorem minor_bounded (N : ℕ) (g : Gaps) : |minorMass N g| ≤ 15 := by
  by_cases hg : deficits g 0 ≤ N
  · rw [exact_minor g hg]
    have h (i j k l : Fin 5) : |interval (N-deficits g i) (N-deficits g j) *
        interval (N-deficits g k) (N-deficits g l)| ≤ 1 := by
      rw [abs_mul]
      simpa using mul_le_mul (abs_interval (N-deficits g i) (N-deficits g j))
        (abs_interval (N-deficits g k) (N-deficits g l)) (abs_nonneg _) zero_le_one
    unfold bpf
    dsimp only
    have a0 := h 1 2 3 4
    have b1 := stepS a0 (h 1 3 2 4)
    have b2 := stepA b1 (h 1 4 2 3)
    have b3 := stepS b2 (h 0 2 3 4)
    have b4 := stepA b3 (h 0 3 2 4)
    have b5 := stepS b4 (h 0 4 2 3)
    have b6 := stepA b5 (h 0 1 3 4)
    have b7 := stepS b6 (h 0 3 1 4)
    have b8 := stepA b7 (h 0 4 1 3)
    have b9 := stepS b8 (h 0 1 2 4)
    have b10 := stepA b9 (h 0 2 1 4)
    have b11 := stepS b10 (h 0 4 1 2)
    have b12 := stepA b11 (h 0 1 2 3)
    have b13 := stepS b12 (h 0 2 1 3)
    have b14 := stepA b13 (h 0 3 1 2)
    exact b14.trans (by norm_num)
  · unfold minorMass
    rw [if_neg hg, abs_zero]
    norm_num

noncomputable def height (g : Gaps) : ℝ :=
  ((g.1:ℝ)+1)^20 * ((g.2.1:ℝ)+1)^20 * ((g.2.2.1:ℝ)+1)^20 * ((g.2.2.2.1:ℝ)+1)^20 *
    ((g.2.2.2.2:ℝ)+1)^20

theorem small_case {n P L m : ℝ} (hP : 1 ≤ P) (hL : 0 ≤ L) (hn : 0 ≤ n) (hs : n ≤ 1000*P^2)
    (hm : |m| ≤ 15) : |n^5*m| ≤ (10^20*(L+1))*P^20 := by
  have h1 : |n^5*m| ≤ (1000*P^2)^5*15 := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hn 5)]
    exact mul_le_mul (pow_le_pow_left₀ hn hs 5) hm (abs_nonneg _) (by positivity)
  have h2 : (1000*P^2)^5*15 = 15000000000000000*P^10 := by ring
  have h3 : P^10 ≤ P^20 := pow_le_pow_right₀ hP (by norm_num)
  have h4 : 0 ≤ P^20 := by positivity
  have h5 : (15000000000000000:ℝ) ≤ 10^20*(L+1) := by norm_num; linarith
  have h6 := mul_le_mul h5 h3 (by positivity) (by positivity)
  linarith

theorem large_case {n t P L m F : ℝ} (hP : 1 ≤ P) (hL : 0 ≤ L) (hn : 0 ≤ n) (_ht : 0 ≤ t) (hnt : n ≤ 2*t)
    (hm : t*m^2 ≤ L) (hf : t^4*|F| ≤ 2*(15*(10*P)^2)*(2*(10*P)^2)^4) :
    |n^5*(m^2*F)| ≤ (10^20*(L+1))*P^20 := by
  have h1 : |n^5*(m^2*F)| ≤ 32*(t*m^2)*(t^4*|F|) := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hn 5), abs_mul, abs_of_nonneg (sq_nonneg m)]
    calc n^5*(m^2*|F|) ≤ (2*t)^5*(m^2*|F|) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn hnt 5) (by positivity)
      _ = _ := by ring
  have h2 : 32*(t*m^2)*(t^4*|F|) ≤ (32*L)*(2*(15*(10*P)^2)*(2*(10*P)^2)^4) :=
    mul_le_mul (by linarith) hf (by positivity) (by positivity)
  have h3 : (32*L)*(2*(15*(10*P)^2)*(2*(10*P)^2)^4) = (153600000000000*L)*P^10 := by ring
  have h4 : P^10 ≤ P^20 := pow_le_pow_right₀ hP (by norm_num)
  have h5 : (153600000000000*L:ℝ) ≤ 10^20*(L+1) := by norm_num; linarith
  have h6 := mul_le_mul h5 h4 (by positivity) (by positivity)
  linarith

theorem gap_product {x y z w v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) (hv : 0 ≤ v) :
    x+y+z+w+v+1 ≤ (x+1)*(y+1)*(z+1)*(w+1)*(v+1) := by
  have s1 : x+y+1 ≤ (x+1)*(y+1) := by linarith only [mul_nonneg hx hy]
  have s2 : x+y+z+1 ≤ (x+1)*(y+1)*(z+1) := by
    linarith only [mul_le_mul_of_nonneg_right s1 (by linarith : (0:ℝ) ≤ z+1), mul_nonneg (add_nonneg hx hy) hz]
  have s3 : x+y+z+w+1 ≤ (x+1)*(y+1)*(z+1)*(w+1) := by
    linarith only [mul_le_mul_of_nonneg_right s2 (by linarith : (0:ℝ) ≤ w+1),
      mul_nonneg (add_nonneg (add_nonneg hx hy) hz) hw]
  have s4 := mul_le_mul_of_nonneg_right s3 (by linarith : (0:ℝ) ≤ v+1)
  have s5 := mul_nonneg (add_nonneg (add_nonneg (add_nonneg hx hy) hz) hw) hv
  linarith only [s4, s5]

theorem uniform : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ g : Gaps,
    |(n:ℝ)^5 * minorMass (n-2) g| ≤ C*height g := by
  obtain ⟨L,hL⟩ := wallis_center.bddAbove_range
  have hbound (t : ℕ) : (t:ℝ)*center t ^ 2 ≤ L := hL (Set.mem_range_self t)
  have hL0 : 0 ≤ L := by simpa using hbound 0
  refine ⟨10^20*(L+1), by positivity, ?_⟩
  intro n g
  obtain ⟨x,y,z,w,v⟩ := g
  have hx0 : (0:ℝ) ≤ x := Nat.cast_nonneg x
  have hy0 : (0:ℝ) ≤ y := Nat.cast_nonneg y
  have hz0 : (0:ℝ) ≤ z := Nat.cast_nonneg z
  have hw0 : (0:ℝ) ≤ w := Nat.cast_nonneg w
  have hv0 : (0:ℝ) ≤ v := Nat.cast_nonneg v
  have hpr := gap_product hx0 hy0 hz0 hw0 hv0
  have hheight : height (x,y,z,w,v) = (((x:ℝ)+1)*(y+1)*(z+1)*(w+1)*(v+1))^20 := by
    unfold height
    dsimp only
    rw [mul_pow, mul_pow, mul_pow, mul_pow]
  rw [hheight]
  generalize ((x:ℝ)+1)*(y+1)*(z+1)*(w+1)*(v+1) = P at hpr
  have hP : 1 ≤ P := by linarith only [hpr, hx0, hy0, hz0, hw0, hv0]
  by_cases hs : (n:ℝ) ≤ 1000*P^2
  · exact small_case hP hL0 (Nat.cast_nonneg n) hs (minor_bounded _ _)
  · have hs2 := not_le.mp hs
    have hP2 : P ≤ P^2 := by nlinarith only [hP]
    have hnD : 2*(x+y+z+w+v+4+2) ≤ n := by
      have : ((2*(x+y+z+w+v+4+2) : ℕ):ℝ) ≤ n := by
        push_cast
        linarith only [hpr, hP2, hs2, hP]
      exact_mod_cast this
    obtain ⟨t, ht⟩ : ∃ t, n-2 = t+(x+y+z+w+v+4) := ⟨n-2-(x+y+z+w+v+4), by omega⟩
    have ht0 : 0 < t := by omega
    have hn2 : (n:ℝ) ≤ 2*t := by exact_mod_cast (show n ≤ 2*t by omega)
    have tp : (0:ℝ) < t := by exact_mod_cast ht0
    have hH : 2*((v+w+z+y+4:ℕ):ℝ)+1 ≤ 10*P := by
      push_cast
      linarith only [hpr, hP, hx0]
    have hg := scaled_good (v+1) (v+w+2) (v+w+z+3) (v+w+z+y+4) (by omega) (by omega) (by omega) (10*P) hH
    have hsm : 2*(10*P)^2*(t:ℝ)⁻¹ ≤ 1/2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ tp]
      have e : 2*(10*P)^2 = 200*P^2 := by ring
      rw [e]
      linarith only [hs2, hn2]
    have hf := (tail_bound hg (by positivity) (by positivity) (inv_nonneg.mpr tp.le) hsm).1
    rw [ht, rebase x y z w v t ht0]
    generalize scaled (v+1) (v+w+2) (v+w+z+3) (v+w+z+y+4) (t:ℝ)⁻¹ = F at hf ⊢
    refine large_case hP hL0 (Nat.cast_nonneg n) tp.le hn2 (hbound t) ?_
    calc (t:ℝ)^4*|F| ≤ (t:ℝ)^4*(2*(15*(10*P)^2)*(2*(10*P)^2)^4*((t:ℝ)⁻¹)^4) :=
          mul_le_mul_of_nonneg_left hf (by positivity)
      _ = _ := by
        have : (t:ℝ)^4*((t:ℝ)⁻¹)^4 = 1 := by rw [← mul_pow, mul_inv_cancel₀ tp.ne', one_pow]
        linear_combination (2*(15*(10*P)^2)*(2*(10*P)^2)^4)*this

end OMA.Hard5.Five

namespace OMA.Hard5.Five
open Finset Filter Topology OMA.Hard5.Enumeration Polynomial

theorem poly_geom (P : ℝ[X]) {q : ℝ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ => P.eval (n : ℝ) * q^n := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq' => simpa only [Polynomial.eval_add, add_mul] using hp.add hq'
  | monomial k a =>
    simpa only [Polynomial.eval_monomial, mul_assoc] using
      (summable_pow_mul_geometric_of_norm_lt_one k hq).mul_left a

theorem telescoped (P : ℝ[X]) {f : ℕ → ℝ} {q : ℝ} (hq : ‖q‖ < 1)
    (he : ∀ n : ℕ, f n = P.eval (n:ℝ) - q * P.eval ((n:ℝ)+1)) :
    HasSum (fun n : ℕ => f n * q^n) (P.eval 0) := by
  let g : ℕ → ℝ := fun n => P.eval (n:ℝ) * q^n
  have h : Summable g := poly_geom P hq
  have h' := (summable_nat_add_iff 1).2 h
  have hv : (∑' n, g n) - (∑' n, g (n+1)) = P.eval 0 := by
    rw [h.tsum_eq_zero_add]
    simp [g]
  rw [← hv]
  apply (h.hasSum.sub h'.hasSum).congr_fun
  intro n
  simp only [he, g, Nat.cast_add, Nat.cast_one, pow_succ]
  ring

theorem sum_bound (C : ℝ) :
    Summable fun g : Gaps => gapWeight g * (C * height g)^2 := by
  let F (q : ℝ) (j : ℕ) := ((j:ℝ)+1)^40 * q^j
  have hf {q : ℝ} (hq : ‖q‖ < 1) : Summable (F q) := by
    apply (poly_geom ((Polynomial.X + 1)^40) hq).congr
    intro n
    dsimp only [F]
    rw [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  have nn {q : ℝ} (h : 0 ≤ q) : 0 ≤ F q := by intro i; dsimp [F]; positivity
  have s1 := (hf (q := 1/16) (by norm_num)).mul_of_nonneg (hf (q := 1/4) (by norm_num))
        (nn (by norm_num)) (nn (by norm_num))
  have n1 : 0 ≤ fun u : ℕ × ℕ => F (1/16) u.1 * F (1/4) u.2 :=
    fun u => mul_nonneg (nn (by norm_num) _) (nn (by norm_num) _)
  have s2 := (hf (q := 1/64) (by norm_num)).mul_of_nonneg s1 (nn (by norm_num)) n1
  have n2 : 0 ≤ fun u : ℕ × ℕ × ℕ => F (1/64) u.1 * (F (1/16) u.2.1 * F (1/4) u.2.2) :=
    fun u => mul_nonneg (nn (by norm_num) _) (n1 _)
  have s3 := (hf (q := 1/256) (by norm_num)).mul_of_nonneg s2 (nn (by norm_num)) n2
  have n3 : 0 ≤ fun u : ℕ × ℕ × ℕ × ℕ =>
      F (1/256) u.1 * (F (1/64) u.2.1 * (F (1/16) u.2.2.1 * F (1/4) u.2.2.2)) :=
    fun u => mul_nonneg (nn (by norm_num) _) (n2 _)
  have s4 := (hf (q := 1/1024) (by norm_num)).mul_of_nonneg s3 (nn (by norm_num)) n3
  apply (s4.mul_left ((1/4:ℝ)^10*C^2)).congr
  intro g
  dsimp only [F, height, gapWeight]
  simp only [mul_pow, ← pow_mul, show 20 * 2 = 40 by decide]
  generalize (g.1:ℝ) + 1 = a
  generalize (g.2.1:ℝ) + 1 = b
  generalize (g.2.2.1:ℝ) + 1 = c
  generalize (g.2.2.2.1:ℝ) + 1 = d
  generalize (g.2.2.2.2:ℝ) + 1 = e
  ring

/-! ### The normalization -/

/-- Moments of the geometric weight. -/
noncomputable def moment (k : ℕ) : ℝ := ∑' s : ℕ, (s:ℝ)^k * (1/4:ℝ)^s

theorem moment_hasSum (k : ℕ) : HasSum (fun s : ℕ => (s:ℝ)^k * (1/4:ℝ)^s) (moment k) :=
  (summable_pow_mul_geometric_of_norm_lt_one k (by norm_num)).hasSum

theorem moment_of_cert (k : ℕ) (P : ℝ[X]) (v : ℝ)
    (h : ∀ n : ℕ, (n:ℝ)^k = P.eval (n:ℝ) - (1/4) * P.eval ((n:ℝ)+1)) (hv : P.eval 0 = v) :
    moment k = v := by
  have := telescoped P (f := fun n : ℕ => (n:ℝ)^k) (q := 1/4) (by norm_num) h
  rw [hv] at this
  exact (moment_hasSum k).unique this

noncomputable def gram (N : ℕ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j => ∑ s ∈ range (N+1), (s:ℝ)^(i.val+j.val) * (1/4:ℝ)^s

theorem gram_tendsto : Tendsto (fun N => (gram N).det) atTop
    (𝓝 (Matrix.of fun i j : Fin 5 => moment (i.val+j.val)).det) := by
  have h : Tendsto gram atTop (𝓝 (Matrix.of fun i j : Fin 5 => moment (i.val+j.val))) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    exact (tendsto_add_atTop_iff_nat 1).mpr (moment_hasSum (i.val+j.val)).tendsto_sum_nat
  have hc : Continuous fun M : Matrix (Fin 5) (Fin 5) ℝ => M.det := Continuous.matrix_det continuous_id
  exact (hc.tendsto _).comp h

/-- Cauchy–Binet (Andréief) for the Vandermonde in the deficits. -/
theorem gram_det (N : ℕ) : (gram N).det =
    ∑ k : Rows N, (1/4:ℝ)^(∑ a, (N-(k.val a).val)) *
      (Matrix.of fun a b : Fin 5 => ((N-(k.val a).val : ℕ):ℝ)^b.val).det^2 := by
  let A : Matrix (Fin 5) (Fin (N+1)) ℝ := Matrix.of fun i k => ((N-k.val:ℕ):ℝ)^i.val * (1/4:ℝ)^(N-k.val)
  let B : Matrix (Fin (N+1)) (Fin 5) ℝ := Matrix.of fun k j => ((N-k.val:ℕ):ℝ)^j.val
  have hAB : A * B = gram N := by
    ext i j
    rw [Matrix.mul_apply]
    change (∑ k : Fin (N+1), ((N-k.val:ℕ):ℝ)^i.val * (1/4:ℝ)^(N-k.val) * ((N-k.val:ℕ):ℝ)^j.val) =
      ∑ s ∈ range (N+1), (s:ℝ)^(i.val+j.val) * (1/4:ℝ)^s
    rw [Fin.sum_univ_eq_sum_range (fun k => ((N-k:ℕ):ℝ)^i.val * (1/4:ℝ)^(N-k) * ((N-k:ℕ):ℝ)^j.val)]
    rw [← sum_range_reflect (fun s => (s:ℝ)^(i.val+j.val) * (1/4:ℝ)^s)]
    apply sum_congr rfl
    intro s _
    rw [show N+1-1-s = N-s by omega, pow_add]
    ring
  rw [← hAB, cauchy_five]
  apply sum_congr rfl
  intro k _
  let V : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun a b : Fin 5 => ((N-(k.val a).val : ℕ):ℝ)^b.val
  have hB : B.submatrix k.val id = V := rfl
  have hA : (A.submatrix id k.val).det = (1/4:ℝ)^(∑ a, (N-(k.val a).val)) * V.det := by
    have e : (A.submatrix id k.val) = (Matrix.of fun a b : Fin 5 => (1/4:ℝ)^(N-(k.val a).val) * V a b).transpose := by
      ext i a
      change ((N-(k.val a).val:ℕ):ℝ)^i.val * (1/4:ℝ)^(N-(k.val a).val) =
        (1/4:ℝ)^(N-(k.val a).val) * ((N-(k.val a).val:ℕ):ℝ)^i.val
      ring
    rw [e, Matrix.det_transpose, Matrix.det_mul_column, prod_pow_eq_pow_sum]
  rw [hA, hB]
  change _ = _ * V.det^2
  ring

theorem vand_order (a b c d e : ℝ) :
    ((b-a)*((c-a)*((d-a)*(e-a))))*((c-b)*((d-b)*(e-b)))*((d-c)*(e-c))*(e-d) =
      (d-e)*(c-d)*(b-c)*(a-b)*(c-e)*(b-d)*(a-c)*(b-e)*(a-d)*(a-e) := by
  have k : ∀ p q r s t u v w x y : ℝ,
      ((-p)*((-q)*((-r)*(-s))))*((-t)*((-u)*(-v)))*((-w)*(-x))*(-y) = y*w*t*p*x*u*q*v*r*s := by
    intros; ring
  have h := k (a-b) (a-c) (a-d) (a-e) (b-c) (b-d) (b-e) (c-d) (c-e) (d-e)
  simp only [neg_sub] at h
  exact h

theorem vandermonde_gap (N : ℕ) (g : Allowed N) :
    (1/4:ℝ)^(∑ a, (N-((indices N g).val a).val)) *
      (Matrix.of fun a b : Fin 5 => ((N-((indices N g).val a).val : ℕ):ℝ)^b.val).det^2 =
    gapWeight g.val * gapDelta g.val^2 := by
  have hd : ∀ a, N-((indices N g).val a).val = deficits g.val a := by
    intro a
    change N-(N-deficits g.val a) = deficits g.val a
    have h1 := g.property
    obtain ⟨⟨x,y,z,w,v⟩,hg⟩ := g
    dsimp [deficits] at h1 ⊢
    fin_cases a <;> dsimp <;> omega
  simp_rw [hd]
  have hs : ∑ a, deficits g.val a = deficitSum g.val := by
    obtain ⟨⟨x,y,z,w,v⟩,hg⟩ := g
    rw [Fin.sum_univ_five]
    dsimp [deficits, deficitSum]
    omega
  rw [hs, weight_eq]
  have hv : (Matrix.of fun a b : Fin 5 => ((deficits g.val a : ℕ):ℝ)^b.val).det^2 = gapDelta g.val^2 := by
    change (Matrix.vandermonde fun a : Fin 5 => ((deficits g.val a : ℕ):ℝ)).det^2 = _
    rw [Matrix.det_vandermonde]
    obtain ⟨⟨x,y,z,w,v⟩,hg⟩ := g
    have i0 : Finset.Ioi (0:Fin 5) = {1,2,3,4} := by decide
    have i1 : Finset.Ioi (1:Fin 5) = {2,3,4} := by decide
    have i2 : Finset.Ioi (2:Fin 5) = {3,4} := by decide
    have i3 : Finset.Ioi (3:Fin 5) = {4} := by decide
    have i4 : Finset.Ioi (4:Fin 5) = ∅ := by decide
    rw [Fin.prod_univ_five, i0, i1, i2, i3, i4]
    simp only [prod_singleton, prod_empty, mul_one]
    rw [prod_insert (by decide), prod_insert (by decide), prod_insert (by decide), prod_singleton,
      prod_insert (by decide), prod_insert (by decide), prod_singleton,
      prod_insert (by decide), prod_singleton]
    rw [vand_order]
    congr 1
    dsimp [deficits, gapDelta, deltaG]
    push_cast
    congr 1; congr 1; congr 1; congr 1; congr 1; congr 1; congr 1; congr 1; congr 1
    all_goals ring
  rw [hv, one_div, inv_pow]

noncomputable instance (N : ℕ) : Fintype (Allowed N) := Fintype.ofEquiv _ (rowsEquiv N).symm

theorem partial_sum (N : ℕ) :
    ∑ g : Allowed N, gapWeight g.val * gapDelta g.val^2 = (gram N).det := by
  rw [gram_det, ← (rowsEquiv N).sum_comp]
  exact sum_congr rfl fun g _ => (vandermonde_gap N g).symm

end OMA.Hard5.Five

namespace OMA.Hard5.Five
open Finset Filter Topology OMA.Hard5.Enumeration Polynomial

theorem moment0 : moment 0 = 4/3 := by
  refine moment_of_cert 0 (C (4/3) * X^0) _ (fun n => ?_) ?_
  · simp only [eval_mul, eval_C, eval_pow, eval_X]
    ring
  · simp [eval_C]

theorem moment1 : moment 1 = 4/9 := by
  refine moment_of_cert 1 (C (4/9) * X^0 + C (4/3) * X^1) _ (fun n => ?_) ?_
  · simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
    ring
  · simp [eval_add, eval_mul, eval_C, eval_X]

theorem moment2 : moment 2 = 20/27 := by
  refine moment_of_cert 2 (C (20/27) * X^0 + C (8/9) * X^1 + C (4/3) * X^2) _ (fun n => ?_) ?_
  · simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
    ring
  · simp [eval_add, eval_mul, eval_C, eval_pow, eval_X]

theorem moment3 : moment 3 = 44/27 := by
  refine moment_of_cert 3 (C (44/27) * X^0 + C (20/9) * X^1 + C (4/3) * X^2 + C (4/3) * X^3) _ (fun n => ?_) ?_
  · simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
    ring
  · simp [eval_add, eval_mul, eval_C, eval_pow, eval_X]

theorem moment4 : moment 4 = 380/81 := by
  refine moment_of_cert 4 (C (380/81) * X^0 + C (176/27) * X^1 + C (40/9) * X^2 + C (16/9) * X^3 + C (4/3) * X^4) _ (fun n => ?_) ?_
  · simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
    ring
  · simp [eval_add, eval_mul, eval_C, eval_pow, eval_X]

theorem moment5 : moment 5 = 4108/243 := by
  refine moment_of_cert 5 (C (4108/243) * X^0 + C (1900/81) * X^1 + C (440/27) * X^2 + C (200/27) * X^3 + C (20/9) * X^4 + C (4/3) * X^5) _ (fun n => ?_) ?_
  · simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
    ring
  · simp [eval_add, eval_mul, eval_C, eval_pow, eval_X]

theorem moment6 : moment 6 = 17780/243 := by
  refine moment_of_cert 6 (C (17780/243) * X^0 + C (8216/81) * X^1 + C (1900/27) * X^2 + C (880/27) * X^3 + C (100/9) * X^4 + C (8/3) * X^5 + C (4/3) * X^6) _ (fun n => ?_) ?_
  · simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
    ring
  · simp [eval_add, eval_mul, eval_C, eval_pow, eval_X]

theorem moment7 : moment 7 = 269348/729 := by
  refine moment_of_cert 7 (C (269348/729) * X^0 + C (124460/243) * X^1 + C (28756/81) * X^2 + C (13300/81) * X^3 + C (1540/27) * X^4 + C (140/9) * X^5 + C (28/9) * X^6 + C (4/3) * X^7) _ (fun n => ?_) ?_
  · simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
    ring
  · simp [eval_add, eval_mul, eval_C, eval_pow, eval_X]

theorem moment8 : moment 8 = 4663060/2187 := by
  refine moment_of_cert 8 (C (4663060/2187) * X^0 + C (2154784/729) * X^1 + C (497840/243) * X^2 + C (230048/243) * X^3 + C (26600/81) * X^4 + C (2464/27) * X^5 + C (560/27) * X^6 + C (32/9) * X^7 + C (4/3) * X^8) _ (fun n => ?_) ?_
  · simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
    ring
  · simp [eval_add, eval_mul, eval_C, eval_pow, eval_X]

theorem moment_matrix : (Matrix.of fun i j : Fin 5 => moment (i.val+j.val)) =
    (!![1, 0, 0, 0, 0; 1/3, 1, 0, 0, 0; 5/9, 7/3, 1, 0, 0; 11/9, 7, 6, 1, 0; 95/27, 233/9, 33, 34/3, 1] : Matrix (Fin 5) (Fin 5) ℝ) * !![4/3, 4/9, 20/27, 44/27, 380/81; 0, 16/27, 112/81, 112/27, 3728/243; 0, 0, 256/243, 512/81, 2816/81; 0, 0, 0, 1024/243, 34816/729; 0, 0, 0, 0, 65536/2187] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_five, moment0, moment1, moment2, moment3, moment4, moment5, moment6,
      moment7, moment8] <;> norm_num

theorem moment_det : (Matrix.of fun i j : Fin 5 => moment (i.val+j.val)).det = 2^40/3^21 := by
  rw [moment_matrix, Matrix.det_mul, Matrix.det_of_isLowerTriangular, Matrix.det_of_isUpperTriangular]
  · simp [Fin.prod_univ_five]
    norm_num
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | (exact absurd hij (by decide))
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | (exact absurd hij (by decide))

theorem gap_nonneg (g : Gaps) : 0 ≤ gapWeight g * gapDelta g^2 := by
  unfold gapWeight
  positivity

theorem geometric_normalization :
    HasSum (fun g : Gaps => gapWeight g * gapDelta g ^ 2) (2^40/3^21 : ℝ) := by
  classical
  let f : Gaps → ℝ := fun g => gapWeight g * gapDelta g ^ 2
  let T (N : ℕ) : Finset Gaps := (univ : Finset (Allowed N)).map (Function.Embedding.subtype _)
  have hT (N : ℕ) (g : Gaps) : g ∈ T N ↔ deficits g 0 ≤ N := by
    simp [T]
  have hm : Monotone T := by
    intro M N h g hg
    exact (hT N g).mpr (((hT M g).mp hg).trans h)
  have hex : ∀ g : Gaps, ∃ N, g ∈ T N := fun g => ⟨deficits g 0, (hT _ g).mpr le_rfl⟩
  have ht : Tendsto T atTop atTop := tendsto_atTop_finset_of_monotone hm hex
  have hs : ∀ N, ∑ g ∈ T N, f g = (gram N).det := by
    intro N
    rw [← partial_sum]
    simp [T, f]
  have hlim : Tendsto (fun N => ∑ g ∈ T N, f g) atTop (𝓝 (2^40/3^21 : ℝ)) := by
    simp_rw [hs]
    rw [← moment_det]
    exact gram_tendsto
  have hmono : Monotone fun N => ∑ g ∈ T N, f g := by
    intro M N h
    exact sum_le_sum_of_subset_of_nonneg (hm h) (fun g _ _ => gap_nonneg g)
  have hsum : Summable f := by
    refine summable_of_sum_le (c := (2^40/3^21 : ℝ)) gap_nonneg fun s => ?_
    obtain ⟨N, hN⟩ := (ht.eventually (eventually_ge_atTop s)).exists
    exact (sum_le_sum_of_subset_of_nonneg hN (fun g _ _ => gap_nonneg g)).trans (hmono.ge_of_tendsto hlim N)
  have := hsum.hasSum.comp ht
  rw [← tendsto_nhds_unique this hlim]
  exact hsum.hasSum

theorem count_formula (n : ℕ) (hn : 6 ≤ n) : (OMA.S_oeis_a365469.a n : ℝ) = (1024:ℝ)^n / 4^10 *
      ∑' g : Gaps, gapWeight g * minorMass (n-2) g ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m+6 := ⟨n-6, by omega⟩
  rw [OMA.Hard5.Geometry.pathFormula_of_lgv (fun m r c => OMA.Hard5.Paths.family_det r c) m,
    pathSum_eq_raw, finite_formula]
  rw [show m+6-2 = m+4 by omega]
  congr 1
  rw [eq_div_iff (by positivity), show (4:ℝ)^10 = 1024^2 by norm_num, ← pow_add]

theorem final : type_of% @OMA.S_oeis_a365469.main := by
  obtain ⟨C, hc, env⟩ := uniform
  let f (n : ℕ) (g : Gaps) := gapWeight g * ((n:ℝ)^5 * minorMass (n-2) g)^2
  have hd := tendsto_tsum_of_dominated_convergence (f := f) (sum_bound C)
    (fun g => tendsto_const_nhds.mul ((pointwise g).pow 2)) (by
      filter_upwards with n
      intro g
      have hw : 0 ≤ gapWeight g := by dsimp [gapWeight]; positivity
      have ne := env n g
      dsimp only [f]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw (sq_nonneg _))]
      refine mul_le_mul_of_nonneg_left ?_ hw
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ne 2)
  have normalize : (∑' g : Gaps, gapWeight g * (gapDelta g / (768*Real.pi))^2) =
      (2^40/3^21 : ℝ) / (768*Real.pi)^2 := by
    simp_rw [div_pow, ← mul_div_assoc]
    rw [tsum_div_const, geometric_normalization.tsum_eq]
  rw [normalize] at hd
  let L : ℝ := (2^40/3^21 : ℝ) / (768*Real.pi)^2
  have hL : L ≠ 0 := by dsimp [L]; positivity
  change Tendsto (fun n => ∑' g, f n g) atTop (𝓝 L) at hd
  have hquot : Tendsto (fun n => (∑' g, f n g) / L) atTop (𝓝 1) := by
    simpa only [div_self hL] using (hd.div_const L)
  apply Asymptotics.isEquivalent_of_tendsto_one
  apply hquot.congr'
  filter_upwards [eventually_ge_atTop 6] with n hn
  change (∑' g, f n g) / L = (OMA.S_oeis_a365469.a n : ℝ) /
    ((2^4 / (3^23 * Real.pi^2)) * (1024:ℝ)^n / (n:ℝ)^10)
  have hr : ∀ g, f n g = (n:ℝ)^10 * (gapWeight g * minorMass (n-2) g^2) := by
    intro g; dsimp [f]; ring
  simp_rw [hr]
  rw [tsum_mul_left, count_formula n hn]
  have hpos : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  dsimp [L]
  field_simp [Real.pi_ne_zero,hpos]
  ring

end OMA.Hard5.Five

theorem OMA.solution : type_of% @OMA.S_oeis_a365469.main := OMA.Hard5.Five.final

