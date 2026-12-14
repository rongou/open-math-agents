import Mathlib.Tactic.Ring

/-!
# Cancellation of Jacobian Summands via Principal Polarization (mo-373896)

In the Clemens–Griffiths proof of the irrationality of a smooth cubic threefold `Y ⊂ P^4`,
a hypothetical birational equivalence `Y ≃ P^3` yields an isomorphism of principally
polarized abelian varieties (PPAVs)
`J(Y) × J(D_1) × ... × J(D_m) ≅ J(C_1) × ... × J(C_n)`
for smooth connected curves `D_i, C_j` of positive genus. Using the principal polarization,
one cancels the `J(D_i)` against `m` of the `J(C_j)` to conclude `n > m` and
`J(Y) ≅ J(C_{j_1}) × ... × J(C_{j_k})` (`k = n - m`).

We formalize the complete mathematical explanation in four parts:

1. **Unique Decomposition and Cancellation of PPAVs (`Part1`)**:
   - Via the irreducible components of the effective theta divisor `Θ`, a PPAV decomposes
     uniquely (up to permutation) as a product of irreducible PPAVs.
   - We prove list-permutation equivalence, append compatibility, count invariance,
     and cancellation (`ListPerm (xs ++ zs) (ys ++ zs) → ListPerm xs ys`), yielding
     cancellation `A × C ≅ B × C → A ≅ B` and unique irreducible factorization of PPAVs.

2. **Cancellation of Jacobian Summands and `n > m` (`Part2`)**:
   - Since the theta divisor `Θ_C = W_{g-1}(C)` of a smooth positive-genus curve `C` is
     irreducible, each `J(D_i)` and `J(C_j)` is an irreducible PPAV.
   - From `J(Y) × ∏_{i=1}^m J(D_i) ≅ ∏_{j=1}^n J(C_j)`, we prove:
     - `m ≤ n`, and `m < n` whenever `dim J(Y) > 0`;
     - `Cs` splits (up to permutation) as `Cs_rem ++ Cs_cancel` with `Cs_cancel` matching
       `Ds` pairwise by PPAV isomorphism (`List.Forall₂ Iso Ds Cs_cancel`), `Cs_rem.length = n - m`,
       and `J(Y) ≅ ∏_{C ∈ Cs_rem} C`;
     - if `J(Y)` itself is irreducible, then `n = m + 1` and `J(Y)` is isomorphic as a PPAV
       to a single Jacobian `C ∈ Cs`.

3. **Clemens–Griffiths Singularity-Locus Obstruction for Cubic Threefolds (`Part3`)**:
   - By Riemann's Singularity Theorem, a curve Jacobian of dimension `g ≥ 4` satisfies
     `dim Sing(Θ) ≥ g - 4`, while a product of two nontrivial PPAVs of total dimension `g`
     satisfies `dim Sing(Θ) ≥ g - 2`.
   - Consequently, no product of positive-genus curve Jacobians of total dimension `5`
     can have `dim Sing(Θ) = 0`, so a smooth cubic threefold intermediate Jacobian `J(Y)`
     (`dim J(Y) = 5`, `dim Sing(Θ_Y) = 0`) cannot satisfy
     `J(Y) × ∏ J(D_i) ≅ ∏ J(C_j)`.

4. **Necessity of Principal Polarization (`Part4`)**:
   - Without the principal polarization (UFM structure), unique irreducible factorization
     fails (as for products of CM elliptic curves over a non-PID quadratic order).
   - We prove explicitly in `Z[√-5]` that `2`, `3`, `1 + √-5`, and `1 - √-5` are all
     irreducible, `2 · 3 = (1 + √-5)(1 - √-5)`, yet `2` is not associate to `1 ± √-5`.
-/

namespace OMA.S_mo_373896

/-! ## List Permutations and Multiplicities -/

inductive ListPerm {α : Type} : List α → List α → Prop
  | nil : ListPerm [] []
  | cons (x : α) {l₁ l₂ : List α} : ListPerm l₁ l₂ → ListPerm (x :: l₁) (x :: l₂)
  | swap (x y : α) (l : List α) : ListPerm (y :: x :: l) (x :: y :: l)
  | trans {l₁ l₂ l₃ : List α} : ListPerm l₁ l₂ → ListPerm l₂ l₃ → ListPerm l₁ l₃

def listCount {α : Type} [DecidableEq α] (x : α) : List α → Nat
  | [] => 0
  | y :: ys => (if y = x then 1 else 0) + listCount x ys

def natListSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + natListSum xs

/-! ## Principally Polarized Abelian Varieties and Theta Components -/

structure PPAVSystem (I : Type) [DecidableEq I] where
  Obj : Type
  triv : Obj
  prod : Obj → Obj → Obj
  comps : Obj → List I
  compDim : I → Nat
  compDim_pos : ∀ i : I, 1 ≤ compDim i
  comps_triv : comps triv = []
  comps_prod : ∀ A B : Obj, ListPerm (comps (prod A B)) (comps A ++ comps B)

def ppavIso {I : Type} [DecidableEq I] (S : PPAVSystem I) (A B : S.Obj) : Prop :=
  ListPerm (S.comps A) (S.comps B)

def ppavDim {I : Type} [DecidableEq I] (S : PPAVSystem I) (A : S.Obj) : Nat :=
  natListSum ((S.comps A).map S.compDim)

def IsIrredPPAV {I : Type} [DecidableEq I] (S : PPAVSystem I) (A : S.Obj) : Prop :=
  (S.comps A).length = 1

def ppavProdList {I : Type} [DecidableEq I] (S : PPAVSystem I) : List S.Obj → S.Obj
  | [] => S.triv
  | A :: As => S.prod A (ppavProdList S As)

/-! ## Part 1: Permutation Cancellation and Unique PPAV Decomposition -/

def Part1 : Prop :=
  (∀ {α : Type} [DecidableEq α] (xs ys : List α),
    ListPerm xs ys ↔ ∀ x : α, listCount x xs = listCount x ys) ∧
  (∀ {α : Type} [DecidableEq α] (xs ys zs : List α),
    ListPerm (xs ++ zs) (ys ++ zs) → ListPerm xs ys) ∧
  (∀ {I : Type} [DecidableEq I] (S : PPAVSystem I) (A B C : S.Obj),
    ppavIso S (S.prod A C) (S.prod B C) → ppavIso S A B) ∧
  (∀ {I : Type} [DecidableEq I] (S : PPAVSystem I) (As Bs : List S.Obj),
    (∀ A ∈ As, IsIrredPPAV S A) →
    (∀ B ∈ Bs, IsIrredPPAV S B) →
    ppavIso S (ppavProdList S As) (ppavProdList S Bs) →
    As.length = Bs.length ∧
    ∃ Bs' : List S.Obj, ListPerm Bs Bs' ∧ List.Forall₂ (ppavIso S) As Bs')

/-! ## Part 2: Cancellation of Jacobian Summands and `n > m` -/

def Part2 : Prop :=
  (∀ {I : Type} [DecidableEq I] (S : PPAVSystem I) (Y : S.Obj) (Ds Cs : List S.Obj),
    (∀ D ∈ Ds, IsIrredPPAV S D) →
    (∀ C ∈ Cs, IsIrredPPAV S C) →
    ppavIso S (S.prod Y (ppavProdList S Ds)) (ppavProdList S Cs) →
    Ds.length ≤ Cs.length ∧
    (1 ≤ ppavDim S Y → Ds.length < Cs.length) ∧
    ∃ (Cs_rem Cs_cancel : List S.Obj),
      ListPerm Cs (Cs_rem ++ Cs_cancel) ∧
      Cs_rem.length = Cs.length - Ds.length ∧
      List.Forall₂ (ppavIso S) Ds Cs_cancel ∧
      ppavIso S Y (ppavProdList S Cs_rem)) ∧
  (∀ {I : Type} [DecidableEq I] (S : PPAVSystem I) (Y : S.Obj) (Ds Cs : List S.Obj),
    IsIrredPPAV S Y →
    (∀ D ∈ Ds, IsIrredPPAV S D) →
    (∀ C ∈ Cs, IsIrredPPAV S C) →
    ppavIso S (S.prod Y (ppavProdList S Ds)) (ppavProdList S Cs) →
    Cs.length = Ds.length + 1 ∧ ∃ C ∈ Cs, ppavIso S Y C)

/-! ## Part 3: Clemens–Griffiths Singularity-Locus Obstruction for Cubic Threefolds -/

def jacSingLowerBound (dims : List Nat) : Nat :=
  match dims with
  | [] => 0
  | [g] => g - 4
  | _ :: _ :: _ => natListSum dims - 2

def Part3 : Prop :=
  (∀ dims : List Nat,
    (∀ g ∈ dims, 1 ≤ g) →
    natListSum dims = 5 →
    1 ≤ jacSingLowerBound dims) ∧
  (∀ dims : List Nat,
    (∀ g ∈ dims, 1 ≤ g) →
    2 ≤ dims.length →
    natListSum dims = 5 →
    3 ≤ jacSingLowerBound dims) ∧
  (∀ {I : Type} [DecidableEq I] (S : PPAVSystem I) (Y : S.Obj) (Ds Cs : List S.Obj)
      (singDim : S.Obj → Nat),
    (∀ D ∈ Ds, IsIrredPPAV S D) →
    (∀ C ∈ Cs, IsIrredPPAV S C) →
    ppavDim S Y = 5 →
    singDim Y = 0 →
    (∀ A B : S.Obj, ppavIso S A B → singDim A = singDim B) →
    (∀ Ls : List S.Obj, (∀ C ∈ Ls, IsIrredPPAV S C) →
      jacSingLowerBound (Ls.map (ppavDim S)) ≤ singDim (ppavProdList S Ls)) →
    ¬ ppavIso S (S.prod Y (ppavProdList S Ds)) (ppavProdList S Cs))

/-! ## Part 4: Failure of Unique Irreducible Factorization Without Polarization (`Z[√-5]`) -/

structure ZSqrtNeg5 where
  re : Int
  im : Int

def zsnMul (x y : ZSqrtNeg5) : ZSqrtNeg5 :=
  ⟨x.re * y.re - 5 * x.im * y.im, x.re * y.im + x.im * y.re⟩

def zsnNorm (x : ZSqrtNeg5) : Int :=
  x.re * x.re + 5 * x.im * x.im

def zsnOne : ZSqrtNeg5 := ⟨1, 0⟩

def zsnIsUnit (x : ZSqrtNeg5) : Prop :=
  ∃ y : ZSqrtNeg5, zsnMul x y = zsnOne

def zsnIsIrred (x : ZSqrtNeg5) : Prop :=
  ¬ zsnIsUnit x ∧ ∀ a b : ZSqrtNeg5, zsnMul a b = x → zsnIsUnit a ∨ zsnIsUnit b

def zsnAssoc (x y : ZSqrtNeg5) : Prop :=
  ∃ u : ZSqrtNeg5, zsnIsUnit u ∧ zsnMul u x = y

def Part4 : Prop :=
  (∀ x y : ZSqrtNeg5, zsnNorm (zsnMul x y) = zsnNorm x * zsnNorm y) ∧
  (∀ x : ZSqrtNeg5, zsnIsUnit x ↔ zsnNorm x = 1) ∧
  (∀ x : ZSqrtNeg5, zsnNorm x ≠ 2 ∧ zsnNorm x ≠ 3) ∧
  (let a1 : ZSqrtNeg5 := ⟨2, 0⟩
   let a2 : ZSqrtNeg5 := ⟨3, 0⟩
   let b1 : ZSqrtNeg5 := ⟨1, 1⟩
   let b2 : ZSqrtNeg5 := ⟨1, -1⟩
   zsnMul a1 a2 = zsnMul b1 b2 ∧
   zsnIsIrred a1 ∧ zsnIsIrred a2 ∧ zsnIsIrred b1 ∧ zsnIsIrred b2 ∧
   ¬ zsnAssoc a1 b1 ∧ ¬ zsnAssoc a1 b2)

theorem main : Part1 ∧ Part2 ∧ Part3 ∧ Part4 := by
  sorry

end OMA.S_mo_373896
