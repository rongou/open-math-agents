import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Field.Defs

/-!
# MathOverflow 196537: Counting Points on Hessenberg Varieties over a Finite Field

Formalization of counting $F$-rational points on regular semisimple Hessenberg varieties
$\mathcal{H}_{X,\mathfrak{h}}(F) = \{ B g \in B \backslash \mathrm{GL}_n(F) \mid g X g^{-1} \in \mathfrak{h} \}$
over a finite field $F$ with $q = |F|$, covering:
1. $\mathrm{Ad}(B)$-invariance of every Hessenberg subspace $\mathfrak{h}_h \supseteq \mathfrak{b}$,
   positivity of $|B(F)|$, and $\mathrm{GL}_n(F)$-conjugacy invariance of $|\mathcal{H}_{X,h}(F)|$.
2. The general finite-field Bruhat / Tymoczko affine-paving formula for all $n$, all Hessenberg
   functions $h$, and all split regular semisimple $X = \mathrm{diag}(\lambda_0, \dots, \lambda_{n-1})$:
   $|\{g \in \mathrm{GL}_n(F) \mid g X g^{-1} \in \mathfrak{h}_h\}| = |B(F)| \cdot \sum_{w \in S_n} q^{d_h(w)}$.
3. Complete $n = 2$ split vs. non-split classification for both $h = (1, 1)$ (full flag variety,
   count $q + 1$) and $h = (0, 1)$ (Borel / Springer fiber, count equal to the number of
   $F$-eigenlines: $2$ for split regular semisimple $X$ and $0$ for elliptic non-split $X$).
4. Exact $n = 3$ permutohedral Hessenberg variety $h = (1, 2, 2)$ point count for every
   $X \in \mathrm{Mat}_3(F)$:
   $|\mathcal{H}_{X,(1,2,2)}(F)| = (q^2 + q + 1) + q \cdot e(X)$,
   yielding exact closed forms across all three Frobenius cycle types of regular semisimple
   elements: $q^2 + 4q + 1$ (split), $q^2 + 2q + 1$ (partially split), and $q^2 + q + 1$
   (elliptic / non-split).
-/

namespace OMA.S_mo_196537

/-- Matrix multiplication on `Fin n → Fin n → F`. -/
def matMul {F : Type 0} [Field F] {n : ℕ}
    (A B : Fin n → Fin n → F) : Fin n → Fin n → F :=
  fun i j => ∑ k : Fin n, A i k * B k j

/-- Identity matrix on `Fin n → Fin n → F`. -/
def matId {F : Type 0} [Field F] {n : ℕ} : Fin n → Fin n → F :=
  fun i j => if i = j then 1 else 0

/-- Membership in `GL_n(F)` via existence of a two-sided matrix inverse. -/
abbrev IsGL {F : Type 0} [Field F] {n : ℕ} (g : Fin n → Fin n → F) : Prop :=
  ∃ gInv : Fin n → Fin n → F, matMul g gInv = matId ∧ matMul gInv g = matId

/-- Membership in the standard upper-triangular Borel subgroup `B(F) ⊆ GL_n(F)`. -/
abbrev IsBorel {F : Type 0} [Field F] {n : ℕ} (b : Fin n → Fin n → F) : Prop :=
  IsGL b ∧ ∀ i j : Fin n, j < i → b i j = 0

/-- A Hessenberg function `h : Fin n → Fin n` satisfies `i ≤ h i` and monotonicity. -/
def IsHessFn {n : ℕ} (h : Fin n → Fin n) : Prop :=
  (∀ i : Fin n, i ≤ h i) ∧ (∀ i j : Fin n, i ≤ j → h i ≤ h j)

/-- The Hessenberg subspace `𝔟 ⊆ 𝔥_h ⊆ 𝔤𝔩_n(F)` defined by `A i j = 0` for `h j < i`. -/
abbrev InHessenberg {F : Type 0} [Field F] {n : ℕ}
    (h : Fin n → Fin n) (A : Fin n → Fin n → F) : Prop :=
  ∀ i j : Fin n, h j < i → A i j = 0

/-- Cardinality of the upper-triangular Borel subgroup `B(F) ⊆ GL_n(F)`. -/
def borelCard (F : Type 0) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun b : Fin n → Fin n → F => IsBorel b)).card

/-- Number of elements `g ∈ GL_n(F)` with `g X g⁻¹ ∈ 𝔥_h` (i.e. `|B(F)| · |𝓗_{X,h}(F)|`). -/
def hessLiftCount {F : Type 0} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (h : Fin n → Fin n) (X : Fin n → Fin n → F) : ℕ :=
  (Finset.univ.filter (fun g : Fin n → Fin n → F =>
    ∃ gInv : Fin n → Fin n → F,
      matMul g gInv = matId ∧ matMul gInv g = matId ∧
      InHessenberg h (matMul (matMul g X) gInv))).card

/-- Tymoczko affine-cell dimension `d_h(w) = |{(i, j) | j < i ≤ h(j) ∧ w(i) < w(j)}|`. -/
def hessCellDim {n : ℕ} (h : Fin n → Fin n) (w : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (fun p : Fin n × Fin n =>
    p.2 < p.1 ∧ p.1 ≤ h p.2 ∧ w p.1 < w p.2)).card

/-- Canonical projective-line representative in `ℙ^{n-1}(F)` (first nonzero entry equals `1`). -/
abbrev IsProjRep {F : Type 0} [Field F] {n : ℕ} (v : Fin n → F) : Prop :=
  ∃ i : Fin n, v i = 1 ∧ ∀ j : Fin n, j < i → v j = 0

/-- Number of `F`-rational eigenlines of `X ∈ Mat_n(F)` in `ℙ^{n-1}(F)`. -/
def eigenlineCount {F : Type 0} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (X : Fin n → Fin n → F) : ℕ :=
  (Finset.univ.filter (fun v : Fin n → F =>
    IsProjRep v ∧ ∃ lam : F, ∀ i : Fin n, (∑ j : Fin n, X i j * v j) = lam * v i)).card

/-- The permutohedral Hessenberg function `h = (1, 2, 2)` on `Fin 3`. -/
def hPerm3 : Fin 3 → Fin 3 :=
  fun i => if i = 0 then 1 else 2

/-- Main theorem for MathOverflow 196537: counting `F`-rational points on regular semisimple
Hessenberg varieties over a finite field `F` in both split and non-split cases. -/
theorem main :
    -- (1) Ad(B)-invariance of every Hessenberg subspace, |B(F)| > 0, and GL_n(F)-conjugacy invariance
    (∀ (F : Type 0) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) (h : Fin n → Fin n),
      IsHessFn h →
      (∀ (b bInv A : Fin n → Fin n → F),
        IsBorel b → matMul b bInv = matId → matMul bInv b = matId →
        InHessenberg h A → InHessenberg h (matMul (matMul b A) bInv)) ∧
      0 < borelCard F n ∧
      (∀ (X p pInv : Fin n → Fin n → F),
        matMul p pInv = matId → matMul pInv p = matId →
        hessLiftCount h (matMul (matMul p X) pInv) = hessLiftCount h X)) ∧
    -- (2) General split regular semisimple Tymoczko formula for all n and all Hessenberg functions h
    (∀ (F : Type 0) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) (h : Fin n → Fin n)
      (lam : Fin n → F),
      IsHessFn h → Function.Injective lam →
      hessLiftCount h (fun i j => if i = j then lam i else 0) =
        borelCard F n * ∑ w : Equiv.Perm (Fin n), (Fintype.card F) ^ (hessCellDim h w)) ∧
    -- (3) Complete n = 2 split vs. non-split classification
    (∀ (F : Type 0) [Field F] [Fintype F] [DecidableEq F] (X : Fin 2 → Fin 2 → F),
      hessLiftCount (fun _ : Fin 2 => (1 : Fin 2)) X = borelCard F 2 * (Fintype.card F + 1) ∧
      hessLiftCount (fun i : Fin 2 => i) X = borelCard F 2 * eigenlineCount X ∧
      ((∀ v : Fin 2 → F, IsProjRep v →
          ¬ ∃ lam : F, ∀ i : Fin 2, (∑ j : Fin 2, X i j * v j) = lam * v i) →
        hessLiftCount (fun i : Fin 2 => i) X = 0)) ∧
    -- (4) Exact n = 3 permutohedral Hessenberg count for all X and all 3 Frobenius cycle types
    (∀ (F : Type 0) [Field F] [Fintype F] [DecidableEq F] (X : Fin 3 → Fin 3 → F),
      let q := Fintype.card F
      hessLiftCount hPerm3 X =
        borelCard F 3 * (q ^ 2 + q + 1 + q * eigenlineCount X)) ∧
    (∀ (F : Type 0) [Field F] [Fintype F] [DecidableEq F],
      let q := Fintype.card F
      -- (4a) Split regular semisimple (3 distinct eigenvalues in F): q^2 + 4q + 1
      (∀ (lam : Fin 3 → F), Function.Injective lam →
        hessLiftCount hPerm3 (fun i j => if i = j then lam i else 0) =
          borelCard F 3 * (q ^ 2 + 4 * q + 1)) ∧
      -- (4b) Partially split regular semisimple (1 linear factor + irreducible quadratic): q^2 + 2q + 1
      (∀ (a b c : F), (∀ t : F, t ^ 2 + b * t + c ≠ 0) →
        let X : Fin 3 → Fin 3 → F := fun i j =>
          match i.val, j.val with
          | 0, 0 => a
          | 1, 2 => -c
          | 2, 1 => 1
          | 2, 2 => -b
          | _, _ => 0
        hessLiftCount hPerm3 X = borelCard F 3 * (q ^ 2 + 2 * q + 1)) ∧
      -- (4c) Elliptic / non-split regular semisimple (irreducible cubic): q^2 + q + 1
      (∀ (b c d : F), (∀ t : F, t ^ 3 + b * t ^ 2 + c * t + d ≠ 0) →
        let X : Fin 3 → Fin 3 → F := fun i j =>
          match i.val, j.val with
          | 0, 2 => -d
          | 1, 0 => 1
          | 1, 2 => -c
          | 2, 1 => 1
          | 2, 2 => -b
          | _, _ => 0
        hessLiftCount hPerm3 X = borelCard F 3 * (q ^ 2 + q + 1))) := by
  sorry

end OMA.S_mo_196537
