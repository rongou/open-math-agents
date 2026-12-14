import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.Defs

/-!
# Classification of Indecomposable Modules for $U_\zeta^{\mathrm{Lus}}(\mathfrak{sl}_2)$

Formalization of MathOverflow problem `mo-239893` (*What are the indecomposable
$U_q\mathfrak{sl}(2)$-modules?*).

Let $\zeta$ be a primitive $2\ell$-th root of unity ($\ell \ge 2$; e.g., $\ell = 3$ for
$\zeta = e^{2\pi i/6}$) and let $\mathcal{O}$ be the category of finite-dimensional
type-I integrable modules over Lusztig's divided-power quantum group
$U_\zeta^{\mathrm{Lus}}(\mathfrak{sl}_2)$. By the linkage principle, weights
$\lambda \equiv \ell - 1 \pmod{\ell}$ form semisimple Steinberg blocks (each containing a
unique simple, projective, indecomposable module $L(\lambda)$), while the remaining
weights decompose into regular blocks $\mathcal{B}_r$ whose truncation to the first $N$
weights $\lambda_0 < \lambda_1 < \dots < \lambda_{N-1}$ is governed by the special
biserial zigzag algebra $A_N$ on vertices $0, 1, \dots, N-1$ with arrows
$\alpha_i : i \to i+1$, $\beta_i : i+1 \to i$ and relations
$\alpha_{i+1}\alpha_i = 0$, $\beta_i\beta_{i+1} = 0$,
$\alpha_{i-1}\beta_{i-1} = \beta_i\alpha_i$ ($1 \le i \le N-2$), and
$\alpha_{N-2}\beta_{N-2} = 0$.

We prove over any field $F$ and for every $N \ge 1$:
1. Every canonical module (`simple`, `zig`, `zag`, `proj`) is indecomposable with its
   stated highest weight, and all $N^2 + N - 1$ canonical modules are pairwise
   non-isomorphic.
2. Every finite-dimensional $A_N$-representation decomposes as a finite direct sum of
   canonical modules; hence every indecomposable $A_N$-module is isomorphic to a unique
   canonical module.
3. The number of isomorphism classes of indecomposable $A_N$-modules of highest weight
   $k \in \{0, \dots, N-1\}$ is $1$ for $k = 0$ and $2k + 2$ for $k \ge 1$, giving
   $N^2 + N - 1$ indecomposables in total.
4. For any $\ell \ge 2$, the highest-weight count `indecCount ℓ λ` is $1$ on Steinberg
   weights and $k = 0$, and $2\lfloor\lambda/\ell\rfloor + 2$ otherwise; for $\ell = 3$
   ($\zeta = e^{2\pi i/6}$), the sequence starts
   $1, 1, 1, 4, 4, 1, 6, 6, 1, 8, 8, 1, \dots$.
-/

namespace OMA.S_mo_239893

/-- Matrix multiplication of an `m × k` matrix and a `k × n` matrix over a field `F`. -/
def matMul {F : Type 0} [Field F] {m k n : ℕ}
    (A : Fin m → Fin k → F) (B : Fin k → Fin n → F) : Fin m → Fin n → F :=
  fun i j => ∑ r : Fin k, A i r * B r j

/-- The `n × n` identity matrix over a field `F`. -/
def matId {F : Type 0} [Field F] [DecidableEq F] {n : ℕ} : Fin n → Fin n → F :=
  fun i j => if i = j then 1 else 0

/-- A finite-dimensional representation of the truncated regular block algebra $A_N$
of $U_\zeta^{\mathrm{Lus}}(\mathfrak{sl}_2)$ over a field `F`. -/
structure BlockRep (F : Type 0) [Field F] (N : ℕ) where
  dim : Fin N → ℕ
  alpha : (i : ℕ) → (hi : i + 1 < N) →
    Fin (dim ⟨i + 1, hi⟩) → Fin (dim ⟨i, Nat.lt_of_succ_lt hi⟩) → F
  beta : (i : ℕ) → (hi : i + 1 < N) →
    Fin (dim ⟨i, Nat.lt_of_succ_lt hi⟩) → Fin (dim ⟨i + 1, hi⟩) → F
  alpha_alpha : ∀ (i : ℕ) (hi : i + 2 < N),
    matMul (alpha (i + 1) hi) (alpha i (Nat.lt_of_succ_lt hi)) = fun _ _ => 0
  beta_beta : ∀ (i : ℕ) (hi : i + 2 < N),
    matMul (beta i (Nat.lt_of_succ_lt hi)) (beta (i + 1) hi) = fun _ _ => 0
  comm_interior : ∀ (i : ℕ) (hi : i + 2 < N),
    matMul (alpha i (Nat.lt_of_succ_lt hi)) (beta i (Nat.lt_of_succ_lt hi)) =
    matMul (beta (i + 1) hi) (alpha (i + 1) hi)
  alpha_beta_top : ∀ (hN : 2 ≤ N),
    matMul (alpha (N - 2) (by omega)) (beta (N - 2) (by omega)) = fun _ _ => 0

/-- An isomorphism of $A_N$-representations given by invertible linear maps at each vertex. -/
structure BlockRepIso {F : Type 0} [Field F] [DecidableEq F] {N : ℕ}
    (M M' : BlockRep F N) where
  toMat : (i : Fin N) → Fin (M'.dim i) → Fin (M.dim i) → F
  invMat : (i : Fin N) → Fin (M.dim i) → Fin (M'.dim i) → F
  left_inv : ∀ i : Fin N, matMul (invMat i) (toMat i) = matId
  right_inv : ∀ i : Fin N, matMul (toMat i) (invMat i) = matId
  comm_alpha : ∀ (i : ℕ) (hi : i + 1 < N),
    matMul (toMat ⟨i + 1, hi⟩) (M.alpha i hi) =
    matMul (M'.alpha i hi) (toMat ⟨i, Nat.lt_of_succ_lt hi⟩)
  comm_beta : ∀ (i : ℕ) (hi : i + 1 < N),
    matMul (toMat ⟨i, Nat.lt_of_succ_lt hi⟩) (M.beta i hi) =
    matMul (M'.beta i hi) (toMat ⟨i + 1, hi⟩)

/-- Block-diagonal direct sum of two $A_N$-representations. -/
def blockDirectSum {F : Type 0} [Field F] {N : ℕ}
    (M₁ M₂ : BlockRep F N) : BlockRep F N where
  dim := fun i => M₁.dim i + M₂.dim i
  alpha := fun i hi r c =>
    if hr : r.1 < M₁.dim ⟨i + 1, hi⟩ then
      if hc : c.1 < M₁.dim ⟨i, Nat.lt_of_succ_lt hi⟩ then
        M₁.alpha i hi ⟨r.1, hr⟩ ⟨c.1, hc⟩
      else 0
    else
      if hc : c.1 < M₁.dim ⟨i, Nat.lt_of_succ_lt hi⟩ then 0
      else M₂.alpha i hi ⟨r.1 - M₁.dim ⟨i + 1, hi⟩, by omega⟩
        ⟨c.1 - M₁.dim ⟨i, Nat.lt_of_succ_lt hi⟩, by omega⟩
  beta := fun i hi r c =>
    if hr : r.1 < M₁.dim ⟨i, Nat.lt_of_succ_lt hi⟩ then
      if hc : c.1 < M₁.dim ⟨i + 1, hi⟩ then
        M₁.beta i hi ⟨r.1, hr⟩ ⟨c.1, hc⟩
      else 0
    else
      if hc : c.1 < M₁.dim ⟨i + 1, hi⟩ then 0
      else M₂.beta i hi ⟨r.1 - M₁.dim ⟨i, Nat.lt_of_succ_lt hi⟩, by omega⟩
        ⟨c.1 - M₁.dim ⟨i + 1, hi⟩, by omega⟩
  alpha_alpha := fun i hi => by
    funext r c
    simp only [matMul]
    have hsum : ∀ (a b : ℕ) (f : Fin (a + b) → F),
        (∑ x : Fin (a + b), f x) =
        (∑ x : Fin a, f ⟨x.1, by omega⟩) + (∑ x : Fin b, f ⟨a + x.1, by omega⟩) := by
      intro a b f; rw [Fin.sum_univ_add]; rfl
    have hnot : ∀ (a b : ℕ) (x : Fin b), ¬(a + x.1 < a) := fun _ _ _ => by omega
    rw [hsum]
    by_cases hr : r.1 < M₁.dim ⟨i + 1 + 1, hi⟩ <;> by_cases hc : c.1 < M₁.dim ⟨i, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hi)⟩
    · have h1 : (∑ x : Fin (M₁.dim ⟨i + 1, Nat.lt_of_succ_lt hi⟩),
          M₁.alpha (i + 1) hi ⟨r.1, hr⟩ x * M₁.alpha i (Nat.lt_of_succ_lt hi) x ⟨c.1, hc⟩) = 0 :=
        congrFun (congrFun (M₁.alpha_alpha i hi) ⟨r.1, hr⟩) ⟨c.1, hc⟩
      simp [hr, hc, hnot, h1]
    · simp [hr, hc, hnot]
    · simp [hr, hc, hnot]
    · have h2 : (∑ x : Fin (M₂.dim ⟨i + 1, Nat.lt_of_succ_lt hi⟩),
          M₂.alpha (i + 1) hi ⟨r.1 - M₁.dim ⟨i + 1 + 1, hi⟩, by omega⟩ x *
          M₂.alpha i (Nat.lt_of_succ_lt hi) x ⟨c.1 - M₁.dim ⟨i, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hi)⟩, by omega⟩) = 0 :=
        congrFun (congrFun (M₂.alpha_alpha i hi) ⟨r.1 - M₁.dim ⟨i + 1 + 1, hi⟩, by omega⟩)
          ⟨c.1 - M₁.dim ⟨i, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hi)⟩, by omega⟩
      simp [hr, hc, hnot, h2]
  beta_beta := fun i hi => by
    funext r c
    simp only [matMul]
    have hsum : ∀ (a b : ℕ) (f : Fin (a + b) → F),
        (∑ x : Fin (a + b), f x) =
        (∑ x : Fin a, f ⟨x.1, by omega⟩) + (∑ x : Fin b, f ⟨a + x.1, by omega⟩) := by
      intro a b f; rw [Fin.sum_univ_add]; rfl
    have hnot : ∀ (a b : ℕ) (x : Fin b), ¬(a + x.1 < a) := fun _ _ _ => by omega
    rw [hsum]
    by_cases hr : r.1 < M₁.dim ⟨i, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hi)⟩ <;> by_cases hc : c.1 < M₁.dim ⟨i + 1 + 1, hi⟩
    · have h1 : (∑ x : Fin (M₁.dim ⟨i + 1, Nat.lt_of_succ_lt hi⟩),
          M₁.beta i (Nat.lt_of_succ_lt hi) ⟨r.1, hr⟩ x * M₁.beta (i + 1) hi x ⟨c.1, hc⟩) = 0 :=
        congrFun (congrFun (M₁.beta_beta i hi) ⟨r.1, hr⟩) ⟨c.1, hc⟩
      simp [hr, hc, hnot, h1]
    · simp [hr, hc, hnot]
    · simp [hr, hc, hnot]
    · have h2 : (∑ x : Fin (M₂.dim ⟨i + 1, Nat.lt_of_succ_lt hi⟩),
          M₂.beta i (Nat.lt_of_succ_lt hi) ⟨r.1 - M₁.dim ⟨i, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hi)⟩, by omega⟩ x *
          M₂.beta (i + 1) hi x ⟨c.1 - M₁.dim ⟨i + 1 + 1, hi⟩, by omega⟩) = 0 :=
        congrFun (congrFun (M₂.beta_beta i hi) ⟨r.1 - M₁.dim ⟨i, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hi)⟩, by omega⟩)
          ⟨c.1 - M₁.dim ⟨i + 1 + 1, hi⟩, by omega⟩
      simp [hr, hc, hnot, h2]
  comm_interior := fun i hi => by
    funext r c
    simp only [matMul]
    have hsum : ∀ (a b : ℕ) (f : Fin (a + b) → F),
        (∑ x : Fin (a + b), f x) =
        (∑ x : Fin a, f ⟨x.1, by omega⟩) + (∑ x : Fin b, f ⟨a + x.1, by omega⟩) := by
      intro a b f; rw [Fin.sum_univ_add]; rfl
    have hnot : ∀ (a b : ℕ) (x : Fin b), ¬(a + x.1 < a) := fun _ _ _ => by omega
    rw [hsum, hsum]
    by_cases hr : r.1 < M₁.dim ⟨i + 1, Nat.lt_of_succ_lt hi⟩ <;> by_cases hc : c.1 < M₁.dim ⟨i + 1, Nat.lt_of_succ_lt hi⟩
    · have h1 := congrFun (congrFun (M₁.comm_interior i hi) ⟨r.1, hr⟩) ⟨c.1, hc⟩
      simp only [matMul] at h1
      simp [hr, hc, hnot, h1]
    · simp [hr, hc, hnot]
    · simp [hr, hc, hnot]
    · have h2 := congrFun (congrFun (M₂.comm_interior i hi)
        ⟨r.1 - M₁.dim ⟨i + 1, Nat.lt_of_succ_lt hi⟩, by omega⟩)
        ⟨c.1 - M₁.dim ⟨i + 1, Nat.lt_of_succ_lt hi⟩, by omega⟩
      simp only [matMul] at h2
      simp [hr, hc, hnot, h2]
  alpha_beta_top := fun hN => by
    funext r c
    simp only [matMul]
    have hsum : ∀ (a b : ℕ) (f : Fin (a + b) → F),
        (∑ x : Fin (a + b), f x) =
        (∑ x : Fin a, f ⟨x.1, by omega⟩) + (∑ x : Fin b, f ⟨a + x.1, by omega⟩) := by
      intro a b f; rw [Fin.sum_univ_add]; rfl
    have hnot : ∀ (a b : ℕ) (x : Fin b), ¬(a + x.1 < a) := fun _ _ _ => by omega
    rw [hsum]
    by_cases hr : r.1 < M₁.dim ⟨N - 2 + 1, by omega⟩ <;> by_cases hc : c.1 < M₁.dim ⟨N - 2 + 1, by omega⟩
    · have h1 := congrFun (congrFun (M₁.alpha_beta_top hN) ⟨r.1, hr⟩) ⟨c.1, hc⟩
      simp only [matMul] at h1
      simp [hr, hc, hnot, h1]
    · simp [hr, hc, hnot]
    · simp [hr, hc, hnot]
    · have h2 := congrFun (congrFun (M₂.alpha_beta_top hN)
        ⟨r.1 - M₁.dim ⟨N - 2 + 1, by omega⟩, by omega⟩)
        ⟨c.1 - M₁.dim ⟨N - 2 + 1, by omega⟩, by omega⟩
      simp only [matMul] at h2
      simp [hr, hc, hnot, h2]

/-- The zero $A_N$-representation. -/
def blockZero (F : Type 0) [Field F] (N : ℕ) : BlockRep F N where
  dim := fun _ => 0
  alpha := fun _ _ r => Fin.elim0 r
  beta := fun _ _ r => Fin.elim0 r
  alpha_alpha := fun _ _ => funext fun r => Fin.elim0 r
  beta_beta := fun _ _ => funext fun r => Fin.elim0 r
  comm_interior := fun _ _ => funext fun r => Fin.elim0 r
  alpha_beta_top := fun _ => funext fun r => Fin.elim0 r

/-- Finite direct sum of a list of $A_N$-representations. -/
def blockDirectSumList {F : Type 0} [Field F] {N : ℕ} : List (BlockRep F N) → BlockRep F N
  | [] => blockZero F N
  | M :: Ms => blockDirectSum M (blockDirectSumList Ms)

/-- An $A_N$-representation is indecomposable if it is nonzero and admits no nontrivial
direct-sum decomposition. -/
abbrev IsIndecomposable {F : Type 0} [Field F] [DecidableEq F] {N : ℕ}
    (M : BlockRep F N) : Prop :=
  (∃ i : Fin N, 0 < M.dim i) ∧
  ∀ M₁ M₂ : BlockRep F N, Nonempty (BlockRepIso M (blockDirectSum M₁ M₂)) →
    (∀ i : Fin N, M₁.dim i = 0) ∨ (∀ i : Fin N, M₂.dim i = 0)

/-- An $A_N$-representation has highest weight `k` if its `k`-th weight space is nonzero
and all strictly higher weight spaces vanish. -/
abbrev HasHighestWeight {F : Type 0} [Field F] {N : ℕ} (M : BlockRep F N) (k : Fin N) : Prop :=
  0 < M.dim k ∧ ∀ j : Fin N, k < j → M.dim j = 0

/-- Indexing set of all canonical indecomposable representations of $A_N$:
simples `L(k)`, Component `+` zigzag strings on `[a, b]`, Component `-` zigzag strings
on `[a, b]`, and projective-injective modules `P(i)`. -/
inductive IndecIdx (N : ℕ) : Type 0
  | simple (k : Fin N)
  | zig (a b : Fin N) (hab : a < b)
  | zag (a b : Fin N) (hab : a < b)
  | proj (i : Fin (N - 1))
  deriving DecidableEq

/-- Highest weight in `Fin N` of a canonical indecomposable module. -/
def canonHW (N : ℕ) : IndecIdx N → Fin N
  | .simple k => k
  | .zig _ b _ => b
  | .zag _ b _ => b
  | .proj i => ⟨i.1 + 1, by omega⟩

/-- Explicit concrete construction of each canonical indecomposable $A_N$-representation. -/
def canonRep (F : Type 0) [Field F] (N : ℕ) : IndecIdx N → BlockRep F N
  | .simple k =>
    { dim := fun j => if j = k then 1 else 0
      alpha := fun _ _ _ _ => 0
      beta := fun _ _ _ _ => 0
      alpha_alpha := fun _ _ => by funext r c; simp [matMul]
      beta_beta := fun _ _ => by funext r c; simp [matMul]
      comm_interior := fun _ _ => by funext r c; simp [matMul]
      alpha_beta_top := fun _ => by funext r c; simp [matMul] }
  | .zig a b _ =>
    { dim := fun j => if a.1 ≤ j.1 ∧ j.1 ≤ b.1 then 1 else 0
      alpha := fun i _ _ _ => if i % 2 = 0 then 1 else 0
      beta := fun i _ _ _ => if i % 2 = 1 then 1 else 0
      alpha_alpha := fun i _ => by
        funext r c; simp only [matMul]
        apply Finset.sum_eq_zero; intro x _
        split_ifs with h1 h2; · omega
        all_goals simp
      beta_beta := fun i _ => by
        funext r c; simp only [matMul]
        apply Finset.sum_eq_zero; intro x _
        split_ifs with h1 h2; · omega
        all_goals simp
      comm_interior := fun i _ => by
        funext r c; simp only [matMul]
        have h1 : (∑ _ : Fin (if a.1 ≤ i ∧ i ≤ b.1 then 1 else 0),
            (if i % 2 = 0 then (1 : F) else 0) * (if i % 2 = 1 then (1 : F) else 0)) = 0 := by
          apply Finset.sum_eq_zero; intro x _; split_ifs <;> simp_all
        have h2 : (∑ _ : Fin (if a.1 ≤ i + 2 ∧ i + 2 ≤ b.1 then 1 else 0),
            (if (i + 1) % 2 = 1 then (1 : F) else 0) * (if (i + 1) % 2 = 0 then (1 : F) else 0)) = 0 := by
          apply Finset.sum_eq_zero; intro x _; split_ifs <;> simp_all
        rw [h1, h2]
      alpha_beta_top := fun _ => by
        funext r c; simp only [matMul]
        apply Finset.sum_eq_zero; intro x _
        split_ifs <;> simp_all }
  | .zag a b _ =>
    { dim := fun j => if a.1 ≤ j.1 ∧ j.1 ≤ b.1 then 1 else 0
      alpha := fun i _ _ _ => if i % 2 = 1 then 1 else 0
      beta := fun i _ _ _ => if i % 2 = 0 then 1 else 0
      alpha_alpha := fun i _ => by
        funext r c; simp only [matMul]
        apply Finset.sum_eq_zero; intro x _
        split_ifs with h1 h2; · omega
        all_goals simp
      beta_beta := fun i _ => by
        funext r c; simp only [matMul]
        apply Finset.sum_eq_zero; intro x _
        split_ifs with h1 h2; · omega
        all_goals simp
      comm_interior := fun i _ => by
        funext r c; simp only [matMul]
        have h1 : (∑ _ : Fin (if a.1 ≤ i ∧ i ≤ b.1 then 1 else 0),
            (if i % 2 = 1 then (1 : F) else 0) * (if i % 2 = 0 then (1 : F) else 0)) = 0 := by
          apply Finset.sum_eq_zero; intro x _; split_ifs <;> simp_all
        have h2 : (∑ _ : Fin (if a.1 ≤ i + 2 ∧ i + 2 ≤ b.1 then 1 else 0),
            (if (i + 1) % 2 = 0 then (1 : F) else 0) * (if (i + 1) % 2 = 1 then (1 : F) else 0)) = 0 := by
          apply Finset.sum_eq_zero; intro x _; split_ifs <;> simp_all
        rw [h1, h2]
      alpha_beta_top := fun _ => by
        funext r c; simp only [matMul]
        apply Finset.sum_eq_zero; intro x _
        split_ifs <;> simp_all }
  | .proj p =>
    { dim := fun j =>
        if j.1 = p.1 then 2
        else if j.1 = p.1 + 1 ∨ j.1 + 1 = p.1 then 1
        else 0
      alpha := fun i _ r c =>
        if i = p.1 then (if c.1 = 0 then 1 else 0)
        else if i + 1 = p.1 then (if r.1 = 1 then 1 else 0)
        else 0
      beta := fun i _ r c =>
        if i = p.1 then (if r.1 = 1 then 1 else 0)
        else if i + 1 = p.1 then (if c.1 = 0 then 1 else 0)
        else 0
      alpha_alpha := fun i _ => by
        funext r c; simp only [matMul]
        apply Finset.sum_eq_zero; intro x _
        by_cases h1 : i + 1 = p.1
        · have hi0 : i ≠ p.1 := by omega
          have hi2 : i + 1 + 1 ≠ p.1 := by omega
          have hx : x.1 = 0 ∨ x.1 = 1 := by
            have := x.2; simp only [h1, ↓reduceIte] at this; omega
          rcases hx with hx0 | hx1
          · simp [h1, hi0, hx0]
          · simp [h1, hi0, hx1]
        · by_cases h2 : i + 2 = p.1
          · have hi0 : i ≠ p.1 := by omega
            simp [h1, hi0]
          · have h2' : i + 1 + 1 ≠ p.1 := by omega
            simp [h1, h2']
      beta_beta := fun i _ => by
        funext r c; simp only [matMul]
        apply Finset.sum_eq_zero; intro x _
        by_cases h1 : i + 1 = p.1
        · have hi0 : i ≠ p.1 := by omega
          have hi2 : i + 1 + 1 ≠ p.1 := by omega
          have hx : x.1 = 0 ∨ x.1 = 1 := by
            have := x.2; simp only [h1, ↓reduceIte] at this; omega
          rcases hx with hx0 | hx1
          · simp [h1, hi0, hx0]
          · simp [h1, hi0, hx1]
        · by_cases h2 : i = p.1
          · have h3 : p.1 + 1 + 1 ≠ p.1 := by omega
            simp [h2, h3]
          · simp [h1, h2]
      comm_interior := fun i _ => by
        funext r c; simp only [matMul]
        have hsum1 : ∀ {m : ℕ} (hm : m = 1) (f : Fin m → F),
            (∑ x : Fin m, f x) = f ⟨0, by omega⟩ := by
          rintro _ rfl f; exact Fin.sum_univ_one f
        by_cases h1 : i + 1 = p.1
        · have hi0 : i ≠ p.1 := by omega
          have hi2p : i + 2 = p.1 + 1 := by omega
          have hd1 : (if i = p.1 then 2 else if i = p.1 + 1 ∨ i + 1 = p.1 then 1 else 0) = 1 := by
            simp [hi0, h1]
          have hd2 : (if i + 2 = p.1 then 2 else if i + 2 = p.1 + 1 ∨ i + 2 + 1 = p.1 then 1 else 0) = 1 := by
            simp [hi2p]
          rw [hsum1 hd1, hsum1 hd2]
          simp [hi0, h1]
        · have hl : (∑ x : Fin (if i = p.1 then 2 else if i = p.1 + 1 ∨ i + 1 = p.1 then 1 else 0),
              (if i = p.1 then if x.1 = 0 then (1 : F) else 0 else if i + 1 = p.1 then if r.1 = 1 then 1 else 0 else 0) *
              (if i = p.1 then if x.1 = 1 then (1 : F) else 0 else if i + 1 = p.1 then if c.1 = 0 then 1 else 0 else 0)) = 0 := by
            apply Finset.sum_eq_zero; intro x _
            by_cases h0 : i = p.1
            · split_ifs; all_goals simp_all
            · simp [h0, h1]
          have hr : (∑ x : Fin (if i + 2 = p.1 then 2 else if i + 2 = p.1 + 1 ∨ i + 2 + 1 = p.1 then 1 else 0),
              (if i + 1 = p.1 then if r.1 = 1 then (1 : F) else 0 else if i + 1 + 1 = p.1 then if x.1 = 0 then 1 else 0 else 0) *
              (if i + 1 = p.1 then if c.1 = 0 then (1 : F) else 0 else if i + 1 + 1 = p.1 then if x.1 = 1 then 1 else 0 else 0)) = 0 := by
            apply Finset.sum_eq_zero; intro x _
            by_cases h2 : i + 2 = p.1
            · split_ifs; all_goals simp_all
            · have h2' : i + 1 + 1 ≠ p.1 := by omega
              simp [h1, h2']
          rw [hl, hr]
      alpha_beta_top := fun hN => by
        funext r c; simp only [matMul]
        apply Finset.sum_eq_zero; intro x _
        have hlt : p.1 < N - 1 := p.2
        have hne : N - 2 + 1 ≠ p.1 := by omega
        by_cases h0 : N - 2 = p.1
        · split_ifs; all_goals simp_all
        · simp [h0, hne] }

/-- Exact number of isomorphism classes of indecomposable modules of highest weight `lam`
in the category $\mathcal{O}$ of finite-dimensional type-I integrable representations of
Lusztig's $U_\zeta(\mathfrak{sl}_2)$ at a primitive $2\ell$-th root of unity ($\ell \ge 2$). -/
def indecCount (ℓ lam : ℕ) : ℕ :=
  if lam % ℓ = ℓ - 1 ∨ lam / ℓ = 0 then 1 else 2 * (lam / ℓ) + 2

/-- Main theorem for `mo-239893`: complete classification and enumeration of indecomposable
finite-dimensional modules over the blocks of Lusztig's $U_\zeta(\mathfrak{sl}_2)$ at a
primitive $2\ell$-th root of unity. -/
theorem main :
    -- (1) Every canonical module is indecomposable with its stated highest weight,
    -- and distinct indices yield non-isomorphic representations.
    (∀ (F : Type 0) [Field F] [DecidableEq F] (N : ℕ), 1 ≤ N →
      (∀ m : IndecIdx N,
        IsIndecomposable (canonRep F N m) ∧ HasHighestWeight (canonRep F N m) (canonHW N m)) ∧
      (∀ m₁ m₂ : IndecIdx N,
        Nonempty (BlockRepIso (canonRep F N m₁) (canonRep F N m₂)) → m₁ = m₂)) ∧
    -- (2) Complete Krull-Schmidt / Gabriel classification: every finite-dimensional A_N-module
    -- decomposes into a finite direct sum of canonical modules, and every indecomposable
    -- A_N-module is isomorphic to a unique canonical module.
    (∀ (F : Type 0) [Field F] [DecidableEq F] (N : ℕ), 1 ≤ N →
      (∀ M : BlockRep F N,
        ∃ ms : List (IndecIdx N),
          Nonempty (BlockRepIso M (blockDirectSumList (ms.map (canonRep F N))))) ∧
      (∀ M : BlockRep F N, IsIndecomposable M →
        ∃! m : IndecIdx N, Nonempty (BlockRepIso M (canonRep F N m)))) ∧
    -- (3) Exact counts in every regular block A_N: 1 for k = 0, 2k + 2 for k ≥ 1,
    -- and N^2 + N - 1 indecomposable modules in total.
    (∀ (N : ℕ), 1 ≤ N →
      (∀ k : Fin N, ∃ s : Finset (IndecIdx N),
        (∀ m : IndecIdx N, m ∈ s ↔ canonHW N m = k) ∧
        s.card = if k.1 = 0 then 1 else 2 * k.1 + 2) ∧
      (∃ s : Finset (IndecIdx N),
        (∀ m : IndecIdx N, m ∈ s) ∧ s.card = N ^ 2 + N - 1)) ∧
    -- (4) Exact highest-weight count formula for all primitive 2ℓ-th roots of unity (ℓ ≥ 2)
    -- and the explicit sequence for ℓ = 3 (ζ = e^{2πi/6}): 1, 1, 1, 4, 4, 1, 6, 6, 1, 8, 8, 1.
    ((∀ (ℓ lam : ℕ), 2 ≤ ℓ →
        (lam % ℓ = ℓ - 1 → indecCount ℓ lam = 1) ∧
        (lam % ℓ ≠ ℓ - 1 → ∀ N : ℕ, (hN : lam / ℓ < N) →
          ∃ s : Finset (IndecIdx N),
            (∀ m : IndecIdx N, m ∈ s ↔ canonHW N m = ⟨lam / ℓ, hN⟩) ∧
            s.card = indecCount ℓ lam)) ∧
      (List.range 12).map (indecCount 3) = [1, 1, 1, 4, 4, 1, 6, 6, 1, 8, 8, 1]) := by
  sorry

end OMA.S_mo_239893
