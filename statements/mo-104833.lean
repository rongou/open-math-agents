import Mathlib.Init

/-!
# MathOverflow 104833: Perfect $P_6$-free graphs with further properties

We formalize the exact finite simple graph class studied in MathOverflow 104833:
Berge graphs (no odd hole or odd antihole of length $\ge 5$) that additionally
forbid the antihole $\overline{C_6}$, all even holes and even antiholes of
length $\ge 8$, and the induced path $P_6$.

The main theorem establishes:
1. Exact minimal characterization: the class coincides with graphs that are
   $(P_6, C_5)$-free and contain no antihole $\overline{C_k}$ for any $k \ge 6$.
2. Structural closure under induced subgraphs, disjoint union, and adding a
   universal vertex (apex join).
3. Membership of the motivating friendship graph family $F_m$ for all $m$.
4. Inclusion of all cographs ($P_4$-free graphs) and all split graphs.
5. Exact boundary of allowed holes: both $C_4$ and $C_6$ belong to the class.
6. Four-way sharp separation: $P_6$, $C_5$, $\overline{C_6}$, and $\overline{C_8}$
   witness the mutual independence of the forbidden obstructions.
-/

namespace OMA.S_mo_104833

/-- A finite simple undirected graph on `n` vertices `Fin n`. -/
structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Prop
  symm : ∀ u v, adj u v → adj v u
  loopless : ∀ u, ¬ adj u u

/-- `H` occurs as an induced subgraph of `G`. -/
def HasInduced {n m : Nat} (G : SimpleGraph n) (H : SimpleGraph m) : Prop :=
  ∃ f : Fin m → Fin n,
    (∀ i j, f i = f j → i = j) ∧
    (∀ i j, G.adj (f i) (f j) ↔ H.adj i j)

/-- The complement graph `Ḡ` of a simple graph `G`. -/
def complGraph {n : Nat} (G : SimpleGraph n) : SimpleGraph n where
  adj u v := u ≠ v ∧ ¬ G.adj u v
  symm _ _ h := ⟨h.1.symm, fun hadj => h.2 (G.symm _ _ hadj)⟩
  loopless _ h := h.1 rfl

/-- The path graph `P_k` on `k` vertices. -/
def pathGraph (k : Nat) : SimpleGraph k where
  adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm _ _ h := h.symm
  loopless _ h := by omega

/-- The cycle graph `C_k` on `k` vertices (for `k ≥ 3`). -/
def cycleGraph (k : Nat) : SimpleGraph k where
  adj i j :=
    k ≥ 3 ∧
      (i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
        (i.val = 0 ∧ j.val + 1 = k) ∨ (j.val = 0 ∧ i.val + 1 = k))
  symm _ _ h := ⟨h.1, by omega⟩
  loopless _ h := by omega

/-- The antihole graph `C̄_k`, complement of the `k`-cycle. -/
def antiholeGraph (k : Nat) : SimpleGraph k := complGraph (cycleGraph k)

/-- A graph is Berge if it contains no induced odd hole or odd antihole of length `≥ 5`. -/
def IsBerge {n : Nat} (G : SimpleGraph n) : Prop :=
  ∀ k, k ≥ 5 → k % 2 = 1 →
    ¬ HasInduced G (cycleGraph k) ∧ ¬ HasInduced G (antiholeGraph k)

/-- The exact graph class of MathOverflow 104833: Berge, no `C̄_6`,
    no even hole or antihole of length `≥ 8`, and `P_6`-free. -/
def IsMO104833 {n : Nat} (G : SimpleGraph n) : Prop :=
  IsBerge G ∧
  ¬ HasInduced G (antiholeGraph 6) ∧
  (∀ k, k ≥ 8 → k % 2 = 0 →
    ¬ HasInduced G (cycleGraph k) ∧ ¬ HasInduced G (antiholeGraph k)) ∧
  ¬ HasInduced G (pathGraph 6)

/-- Disjoint union of two finite simple graphs. -/
def disjointUnion {n m : Nat} (G : SimpleGraph n) (H : SimpleGraph m) : SimpleGraph (n + m) where
  adj u v :=
    (∃ (hu : u.val < n) (hv : v.val < n), G.adj ⟨u.val, hu⟩ ⟨v.val, hv⟩) ∨
    (∃ (hu : n ≤ u.val) (hv : n ≤ v.val),
      H.adj ⟨u.val - n, by omega⟩ ⟨v.val - n, by omega⟩)
  symm _ _ h := by
    rcases h with ⟨hu, hv, hadj⟩ | ⟨hu, hv, hadj⟩
    · exact Or.inl ⟨hv, hu, G.symm _ _ hadj⟩
    · exact Or.inr ⟨hv, hu, H.symm _ _ hadj⟩
  loopless _ h := by
    rcases h with ⟨hu, _, hadj⟩ | ⟨hu, _, hadj⟩
    · exact G.loopless _ hadj
    · exact H.loopless _ hadj

/-- Adding a universal vertex (join with `K_1`) to a finite simple graph. -/
def addUniversal {n : Nat} (G : SimpleGraph n) : SimpleGraph (n + 1) where
  adj u v :=
    (∃ (hu : u.val < n) (hv : v.val < n), G.adj ⟨u.val, hu⟩ ⟨v.val, hv⟩) ∨
    (u.val = n ∧ v.val < n) ∨
    (v.val = n ∧ u.val < n)
  symm _ _ h := by
    rcases h with ⟨hu, hv, hadj⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨hv, hu, G.symm _ _ hadj⟩
    · exact Or.inr (Or.inr ⟨h1, h2⟩)
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
  loopless _ h := by
    rcases h with ⟨hu, _, hadj⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact G.loopless _ hadj
    · omega
    · omega

/-- The friendship graph `F_m` on `2m + 1` vertices: `m` triangles sharing one hub vertex. -/
def friendshipGraph (m : Nat) : SimpleGraph (2 * m + 1) where
  adj u v :=
    (u.val = 2 * m ∧ v.val < 2 * m) ∨
    (v.val = 2 * m ∧ u.val < 2 * m) ∨
    (u.val < 2 * m ∧ v.val < 2 * m ∧
      ((u.val % 2 = 0 ∧ v.val = u.val + 1) ∨ (v.val % 2 = 0 ∧ u.val = v.val + 1)))
  symm _ _ h := by omega
  loopless _ h := by omega

/-- A graph is a split graph if its vertices partition into a clique and an independent set. -/
def IsSplit {n : Nat} (G : SimpleGraph n) : Prop :=
  ∃ inClique : Fin n → Prop,
    (∀ u v, u ≠ v → inClique u → inClique v → G.adj u v) ∧
    (∀ u v, ¬ inClique u → ¬ inClique v → ¬ G.adj u v)

/-- Structural characterization, closure laws, classical inclusions, and sharp
    obstruction independence for the perfect `P_6`-free graph class of MO 104833. -/
theorem main :
    (∀ {n : Nat} (G : SimpleGraph n),
      IsMO104833 G ↔
        ¬ HasInduced G (pathGraph 6) ∧
        ¬ HasInduced G (cycleGraph 5) ∧
        (∀ k, k ≥ 6 → ¬ HasInduced G (antiholeGraph k))) ∧
    (∀ {n m : Nat} (G : SimpleGraph n) (H : SimpleGraph m),
      IsMO104833 G → HasInduced G H → IsMO104833 H) ∧
    (∀ {n m : Nat} (G : SimpleGraph n) (H : SimpleGraph m),
      IsMO104833 G → IsMO104833 H → IsMO104833 (disjointUnion G H)) ∧
    (∀ {n : Nat} (G : SimpleGraph n),
      IsMO104833 G → IsMO104833 (addUniversal G)) ∧
    (∀ m : Nat, IsMO104833 (friendshipGraph m)) ∧
    (∀ {n : Nat} (G : SimpleGraph n), ¬ HasInduced G (pathGraph 4) → IsMO104833 G) ∧
    (∀ {n : Nat} (G : SimpleGraph n), IsSplit G → IsMO104833 G) ∧
    (IsMO104833 (cycleGraph 4) ∧ IsMO104833 (cycleGraph 6)) ∧
    ((IsBerge (pathGraph 6) ∧ (∀ k, k ≥ 5 → ¬ HasInduced (pathGraph 6) (antiholeGraph k)) ∧
        ¬ IsMO104833 (pathGraph 6)) ∧
     (¬ HasInduced (cycleGraph 5) (pathGraph 6) ∧
        (∀ k, k ≥ 6 → ¬ HasInduced (cycleGraph 5) (antiholeGraph k)) ∧
        ¬ IsMO104833 (cycleGraph 5)) ∧
     (IsBerge (antiholeGraph 6) ∧ ¬ HasInduced (antiholeGraph 6) (pathGraph 6) ∧
        ¬ IsMO104833 (antiholeGraph 6)) ∧
     (IsBerge (antiholeGraph 8) ∧ ¬ HasInduced (antiholeGraph 8) (pathGraph 6) ∧
        ¬ HasInduced (antiholeGraph 8) (antiholeGraph 6) ∧
        ¬ IsMO104833 (antiholeGraph 8))) := by
  sorry

end OMA.S_mo_104833
