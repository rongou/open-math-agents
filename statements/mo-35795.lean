import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Field.Basic

/-!
# Highest Weights of Levi Restrictions of Irreducible Representations (mo-35795)

Let $G$ be a simple/reductive algebraic group with Weyl group $W$, parabolic subgroup $P_I \supset B$
and Levi subgroup $L_I \subset P_I$. For $P = B$ ($L = T$), the weights of the irreducible
representation $V_G^\lambda$ lie in the Weyl convex hull $\mathrm{Conv}(W \cdot \lambda)$
(characterized by Hardy–Littlewood–Pólya majorization in type $A$).

For a maximal parabolic Levi subgroup $L = \mathrm{GL}_n \times \mathrm{GL}_1 \subset \mathrm{GL}_{n+1}$
(type $A_n$, Weyl group $W = S_{n+1}$, Levi Weyl group $W_I = S_n$, minimal coset representatives
$W^I = \{w_0, \dots, w_n\}$), the highest weights of irreducible $L$-summands of
$(V_G^\lambda)|_L$ are governed by the Gelfand–Tsetlin interlacing polytope $\mathcal{P}_{\mathrm{Levi}}(\lambda)$:
1. **Weyl Convex Hull and Majorization**: For any $G$-dominant weight $\lambda \in K^m$, every weight
   in $\mathrm{Conv}(S_m \cdot \lambda)$ is majorized by $\lambda$.
2. **General Rank-$n$ Levi Branching Sandwich and Box Decomposition**: For any $G$-dominant
   $\lambda \in K^{n+1}$, every minimal coset representative $w_k(\lambda) \in W^I \cdot \lambda$
   is $L$-dominant and interlacing; the Levi branching polytope $\mathcal{P}_{\mathrm{Levi}}(\lambda)$
   is convex, satisfies
   $$\mathrm{Conv}(W^I \cdot \lambda) \subseteq \mathcal{P}_{\mathrm{Levi}}(\lambda) \subseteq \{\mu \trianglelefteq \lambda\} \cap C_I^+,$$
   and every $\mu \in \mathcal{P}_{\mathrm{Levi}}(\lambda)$ is a convex combination of its $2^n$
   Gelfand–Tsetlin box vertices.
3. **Exact $\mathrm{GL}_3 \downarrow \mathrm{GL}_2 \times \mathrm{GL}_1$ Containment and Two-Sided Strictness**:
   For $n = 2$, $\mathcal{P}_{\mathrm{Levi}}(\lambda) \subseteq \mathrm{Conv}(S_3 \cdot \lambda) \cap C_I^+$,
   and BOTH inclusions in the sandwich
   $$\mathrm{Conv}(W^I \cdot \lambda) \subsetneq \mathcal{P}_{\mathrm{Levi}}(\lambda) \subsetneq \mathrm{Conv}(S_3 \cdot \lambda) \cap C_I^+$$
   are strict, witnessed by $\lambda = (2, 0, 0), \mu = (1, 1, 0)$ (upper strictness) and
   $\lambda = (2, 1, 0), \mu = (1, 1, 1)$ (lower strictness).
-/

namespace OMA.S_mo_35795

/-- A weight vector in $K^n$ (type $A_{n-1}$ weight lattice / Cartan dual). -/
abbrev Weight (K : Type*) (n : ℕ) := Fin n → K

/-- $G$-dominance for $\mathrm{GL}_n$: $\lambda_0 \ge \lambda_1 \ge \dots \ge \lambda_{n-1}$. -/
def IsDominant {K : Type*} [LinearOrder K] {n : ℕ} (lam : Weight K n) : Prop :=
  ∀ i j : Fin n, i ≤ j → lam j ≤ lam i

/-- $L$-dominance for the maximal Levi subgroup $L = \mathrm{GL}_n \times \mathrm{GL}_1 \subset \mathrm{GL}_{n+1}$:
$\mu_0 \ge \mu_1 \ge \dots \ge \mu_{n-1}$ (with $\mu_n$ unconstrained). -/
def IsLeviDominant {K : Type*} [LinearOrder K] {n : ℕ} (mu : Weight K (n + 1)) : Prop :=
  ∀ i j : Fin n, i ≤ j → mu j.castSucc ≤ mu i.castSucc

/-- Hardy–Littlewood–Pólya majorization $\mu \trianglelefteq \lambda$ for a $G$-dominant weight
$\lambda$: equal trace $\sum \mu_i = \sum \lambda_i$, and every $k$-subset sum of $\mu$ is bounded
by the sum of the $k$ largest entries of $\lambda$. -/
def IsMajorized {K : Type*} [AddCommMonoid K] [LE K] {n : ℕ}
    (mu lam : Weight K n) : Prop :=
  (∑ i : Fin n, mu i = ∑ i : Fin n, lam i) ∧
  ∀ S : Finset (Fin n), ∑ i ∈ S, mu i ≤ ∑ j : Fin n, if j.1 < S.card then lam j else 0

/-- Membership in the Weyl convex hull $\mathrm{Conv}(S_n \cdot \lambda)$. -/
def InWeylConvHull {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K] {n : ℕ}
    (lam mu : Weight K n) : Prop :=
  ∃ (m : ℕ) (c : Fin m → K) (σ : Fin m → Equiv.Perm (Fin n)),
    (∀ t, 0 ≤ c t) ∧
    (∑ t : Fin m, c t = 1) ∧
    ∀ i : Fin n, mu i = ∑ t : Fin m, c t * lam (σ t i)

/-- The Gelfand–Tsetlin interlacing condition defining the maximal Levi branching polytope
$\mathcal{P}_{\mathrm{Levi}}(\lambda)$ for $\mathrm{GL}_{n+1} \downarrow \mathrm{GL}_n \times \mathrm{GL}_1$:
$\lambda_0 \ge \mu_0 \ge \lambda_1 \ge \dots \ge \mu_{n-1} \ge \lambda_n$ and
$\sum \mu_i = \sum \lambda_i$. -/
def IsInterlacing {K : Type*} [AddCommMonoid K] [LE K] {n : ℕ}
    (mu lam : Weight K (n + 1)) : Prop :=
  (∑ i : Fin (n + 1), mu i = ∑ i : Fin (n + 1), lam i) ∧
  ∀ i : Fin n, lam i.succ ≤ mu i.castSucc ∧ mu i.castSucc ≤ lam i.castSucc

/-- The $k$-th minimal coset representative $w_k(\lambda) = (\lambda_0, \dots, \widehat{\lambda_k},
\dots, \lambda_n; \lambda_k) \in W^I \cdot \lambda$ for $L = \mathrm{GL}_n \times \mathrm{GL}_1$. -/
def minimalCosetRep {K : Type*} {n : ℕ} (lam : Weight K (n + 1)) (k : Fin (n + 1)) :
    Weight K (n + 1) :=
  Fin.snoc (α := fun _ => K) (fun i : Fin n => lam (k.succAbove i)) (lam k)

/-- Membership in the minimal-coset Weyl convex hull $\mathrm{Conv}(W^I \cdot \lambda)$. -/
def InMinCosetConvHull {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K] {n : ℕ}
    (lam mu : Weight K (n + 1)) : Prop :=
  ∃ c : Fin (n + 1) → K,
    (∀ k, 0 ≤ c k) ∧
    (∑ k : Fin (n + 1), c k = 1) ∧
    ∀ i : Fin (n + 1), mu i = ∑ k : Fin (n + 1), c k * minimalCosetRep lam k i

/-- The $2^n$ corner vertices of the Gelfand–Tsetlin interlacing box $\mathcal{P}_{\mathrm{Levi}}(\lambda)$,
indexed by $\varepsilon : \mathrm{Fin}\,n \to \mathrm{Bool}$. -/
def boxVertex {K : Type*} [AddCommGroup K] {n : ℕ}
    (lam : Weight K (n + 1)) (ε : Fin n → Bool) : Weight K (n + 1) :=
  let first : Fin n → K := fun i => if ε i then lam i.castSucc else lam i.succ
  Fin.snoc (α := fun _ => K) first ((∑ j : Fin (n + 1), lam j) - ∑ i : Fin n, first i)

/-- Explicit 3-coordinate weight vector $(a, b, c) \in K^3$. -/
def vec3 {K : Type*} (a b c : K) : Weight K 3
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c

/-- Complete characterization of highest weight restrictions for Levi branching in type $A$,
establishing the Weyl convex hull majorization bound, the general rank-$n$ sandwich
$\mathrm{Conv}(W^I \cdot \lambda) \subseteq \mathcal{P}_{\mathrm{Levi}}(\lambda) \subseteq
\{\mu \trianglelefteq \lambda\} \cap C_I^+$ with box vertex decomposition, and the two-sided
strictness of both inclusions for $\mathrm{GL}_3 \downarrow \mathrm{GL}_2 \times \mathrm{GL}_1$. -/
theorem main :
    -- Part 1: Every weight in the Weyl convex hull Conv(S_m · λ) is majorized by λ
    (∀ {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K] {m : ℕ}
      (lam mu : Weight K m),
      IsDominant lam → InWeylConvHull lam mu → IsMajorized mu lam) ∧
    -- Part 2: General rank-n Levi branching polytope sandwich and 2^n box vertex decomposition
    (∀ {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K] {n : ℕ}
      (lam : Weight K (n + 1)),
      IsDominant lam →
      (∀ k : Fin (n + 1),
        IsLeviDominant (minimalCosetRep lam k) ∧ IsInterlacing (minimalCosetRep lam k) lam) ∧
      (∀ mu : Weight K (n + 1), InMinCosetConvHull lam mu → IsInterlacing mu lam) ∧
      (∀ mu : Weight K (n + 1), IsInterlacing mu lam →
        IsLeviDominant mu ∧ IsMajorized mu lam) ∧
      (∀ mu : Weight K (n + 1), IsInterlacing mu lam →
        ∃ w : (Fin n → Bool) → K,
          (∀ ε, 0 ≤ w ε) ∧
          (∑ ε : Fin n → Bool, w ε = 1) ∧
          (∀ ε, IsInterlacing (boxVertex lam ε) lam) ∧
          ∀ i : Fin (n + 1), mu i = ∑ ε : Fin n → Bool, w ε * boxVertex lam ε i)) ∧
    -- Part 3: GL_3 -> GL_2 x GL_1 exact Weyl hull containment and two-sided strictness
    (∀ {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K],
      (∀ (lam mu : Weight K 3),
        IsDominant lam → IsInterlacing mu lam →
        InWeylConvHull lam mu ∧ IsLeviDominant mu) ∧
      (let lam : Weight K 3 := vec3 2 0 0
       let mu : Weight K 3 := vec3 1 1 0
       IsDominant lam ∧ IsLeviDominant mu ∧ InWeylConvHull lam mu ∧
       IsMajorized mu lam ∧ ¬ IsInterlacing mu lam) ∧
      (let lam : Weight K 3 := vec3 2 1 0
       let mu : Weight K 3 := vec3 1 1 1
       IsDominant lam ∧ IsInterlacing mu lam ∧ ¬ InMinCosetConvHull lam mu)) := by
  sorry

end OMA.S_mo_35795
