import Mathlib.Logic.Equiv.Defs

/-!
# MathOverflow #365843: Boundary differences in two graphs

Source: https://mathoverflow.net/questions/365843/boundary-differences-in-two-graphs

Let $\Gamma, \Xi$ be two simple undirected graphs on the same $n$-element vertex set $V$,
with $\Gamma$ connected. Write $\Gamma \cup \Xi$ and $\Gamma \cap \Xi$ for the edge-union
and edge-intersection graphs, and for $S \subseteq V$ write
$$\partial_\Gamma S = \{ v \in V \setminus S : \exists w \in S,\ \{v, w\} \in E(\Gamma) \}.$$

Question: Under what local conditions must there exist a subset $S \subseteq V$ that is
connected in $\Gamma \cup \Xi$ such that $|\partial_\Gamma S \setminus \partial_{\Gamma \cap \Xi} S| \ge \varepsilon n$?

Main Result (`OMA.S_mo_365843.main`):
1. **Parametric Local Degree Sufficiency**: For any $n \ge 1$, $b \in \mathbb{N}$, $c \ge 1$,
   and simple graphs $\Gamma, \Xi$ on `Fin n` with $\Gamma$ connected, if
   $\Delta(\Gamma \cap \Xi) \le b$ and $\delta(\Gamma) + 1 \ge (6 c (b + 1))^2$, then
   there exists a non-empty subset $S \subseteq V$ connected in $\Gamma \cup \Xi$ such that
   $c \cdot |\partial_\Gamma S \setminus \partial_{\Gamma \cap \Xi} S| \ge (c - 1) n$.
2. **Concrete $\varepsilon = 1/2$ Specialization ($c = 2$)**: If $\Delta(\Gamma \cap \Xi) \le b$
   and $\delta(\Gamma) + 1 \ge 144 (b + 1)^2$, then $|\partial_\Gamma S \setminus \partial_{\Gamma \cap \Xi} S| \ge n / 2$.
3. **Non-Vacuity**: For every $b \in \mathbb{N}$ and $n \ge 144 (b + 1)^2$, graphs $\Gamma, \Xi$
   on `Fin n` satisfying the local hypothesis exist.
4. **Necessity of Bounding $\Gamma \cap \Xi$**: Whenever $E(\Gamma) \subseteq E(\Xi)$, the
   boundary difference $\partial_\Gamma S \setminus \partial_{\Gamma \cap \Xi} S$ is empty
   for every subset $S$, regardless of $\delta(\Gamma)$.
-/

namespace OMA.S_mo_365843

/-- Count the number of indices `i : Fin n` where `P i = true`. -/
def countFin : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, P =>
      (if P ⟨n, Nat.lt_succ_self n⟩ then 1 else 0) +
        countFin n (fun i => P ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

/-- Decidable existential check over `Fin n`. -/
def anyFin : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, P =>
      P ⟨n, Nat.lt_succ_self n⟩ ||
        anyFin n (fun i => P ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

/-- A simple undirected graph on `Fin n`. -/
structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v : Fin n, adj u v = adj v u
  loopless : ∀ v : Fin n, adj v v = false

/-- Edge-union graph `Γ ∪ Ξ`. -/
def graphUnion {n : Nat} (Γ Ξ : SimpleGraph n) : SimpleGraph n where
  adj u v := Γ.adj u v || Ξ.adj u v
  symm u v := by rw [Γ.symm u v, Ξ.symm u v]
  loopless v := by rw [Γ.loopless v, Ξ.loopless v]; rfl

/-- Edge-intersection graph `Γ ∩ Ξ`. -/
def graphInter {n : Nat} (Γ Ξ : SimpleGraph n) : SimpleGraph n where
  adj u v := Γ.adj u v && Ξ.adj u v
  symm u v := by rw [Γ.symm u v, Ξ.symm u v]
  loopless v := by rw [Γ.loopless v, Ξ.loopless v]; rfl

/-- Degree of vertex `v` in `G`. -/
def deg {n : Nat} (G : SimpleGraph n) (v : Fin n) : Nat :=
  countFin n (fun u => G.adj v u)

/-- Outer vertex boundary `∂_G S = { v ∉ S | ∃ w ∈ S, {v, w} ∈ E(G) }`. -/
def boundary {n : Nat} (G : SimpleGraph n) (S : Fin n → Bool) (v : Fin n) : Bool :=
  (!S v) && anyFin n (fun w => S w && G.adj v w)

/-- Boundary difference `∂_Γ S \ ∂_{Γ ∩ Ξ} S`. -/
def boundaryDiff {n : Nat} (Γ Ξ : SimpleGraph n) (S : Fin n → Bool) (v : Fin n) : Bool :=
  boundary Γ S v && !(boundary (graphInter Γ Ξ) S v)

/-- Reachability inside the induced subgraph `G[S]`. -/
inductive IndReach {n : Nat} (G : SimpleGraph n) (S : Fin n → Bool) : Fin n → Fin n → Prop where
  | refl {v : Fin n} : S v = true → IndReach G S v v
  | step {u v w : Fin n} : IndReach G S u v → S w = true → G.adj v w = true → IndReach G S u w

/-- `S` is a non-empty connected vertex subset of `G`. -/
def IsConnectedSubset {n : Nat} (G : SimpleGraph n) (S : Fin n → Bool) : Prop :=
  (∃ v : Fin n, S v = true) ∧
    ∀ u v : Fin n, S u = true → S v = true → IndReach G S u v

/-- `G` is a connected graph on `Fin n`. -/
def IsConnected {n : Nat} (G : SimpleGraph n) : Prop :=
  ∀ u v : Fin n, IndReach G (fun _ => true) u v

theorem main :
    (∀ (n b c : Nat), 0 < n → 1 ≤ c →
      ∀ (Γ Ξ : SimpleGraph n),
        IsConnected Γ →
        (∀ v : Fin n, (6 * c * (b + 1)) * (6 * c * (b + 1)) ≤ deg Γ v + 1) →
        (∀ v : Fin n, deg (graphInter Γ Ξ) v ≤ b) →
        ∃ S : Fin n → Bool,
          IsConnectedSubset (graphUnion Γ Ξ) S ∧
          (c - 1) * n ≤ c * countFin n (boundaryDiff Γ Ξ S)) ∧
    (∀ (n b : Nat), 0 < n →
      ∀ (Γ Ξ : SimpleGraph n),
        IsConnected Γ →
        (∀ v : Fin n, 144 * (b + 1) * (b + 1) ≤ deg Γ v + 1) →
        (∀ v : Fin n, deg (graphInter Γ Ξ) v ≤ b) →
        ∃ S : Fin n → Bool,
          IsConnectedSubset (graphUnion Γ Ξ) S ∧
          n ≤ 2 * countFin n (boundaryDiff Γ Ξ S)) ∧
    (∀ (n b : Nat), 144 * (b + 1) * (b + 1) ≤ n →
      ∃ Γ Ξ : SimpleGraph n,
        IsConnected Γ ∧
        (∀ v : Fin n, 144 * (b + 1) * (b + 1) ≤ deg Γ v + 1) ∧
        (∀ v : Fin n, deg (graphInter Γ Ξ) v ≤ b)) ∧
    (∀ (n : Nat) (Γ Ξ : SimpleGraph n),
      (∀ u v : Fin n, Γ.adj u v = true → Ξ.adj u v = true) →
      ∀ S : Fin n → Bool, countFin n (boundaryDiff Γ Ξ S) = 0) := by
  sorry

end OMA.S_mo_365843
