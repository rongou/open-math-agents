import OMAReductions.R_arxiv_2008_00561_R1

namespace PathCuts

open Matrix OMA.S_arxiv_2008_00561

variable {n : ℕ}

/-- The vertex set in the first k positions, including all vertices if k ≥ n. -/
def prefixSet (order : Equiv.Perm (Fin n)) (k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun v => (order.symm v).val < k

/-- The cut matrix in vertex coordinates, padded by zeros outside its cut block. -/
def cutMat (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (X : Finset (Fin n)) :
    Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun x y => if x ∈ X ∧ y ∉ X ∧ G.Adj x y then 1 else 0

/-- Reindexing by the layout permutation leaves the rank unchanged. -/
theorem cutRank_eq_prefix (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (order : Equiv.Perm (Fin n)) (k : ℕ) :
    cutRank G order k = (cutMat G (prefixSet order k)).rank := by
  classical
  unfold cutRank
  rw [← Matrix.rank_submatrix (cutMat G (prefixSet order k)) order order]
  congr 1
  ext i j
  simp [cutMat, prefixSet, Matrix.submatrix]

theorem rank_add_le (A B : Matrix (Fin n) (Fin n) (ZMod 2)) :
    (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- A prefix of a path in any pivoted graph witnesses every shorter path. -/
theorem hasPath_of_le {G : SimpleGraph (Fin n)} {k l : ℕ} (kl : k ≤ l)
    (h : HasPathPivotMinor G l) : HasPathPivotMinor G k := by
  obtain ⟨H,chain,f,path⟩ := h
  let first := Fin.castLEEmb kl
  exact ⟨H,chain,first.trans f,fun i j => path (first i) (first j)⟩

/-- Three distinct vertices with exactly the two consecutive edges give a path
pivot-minor with zero pivots. -/
private theorem hasThree (G : SimpleGraph (Fin n)) {a b c : Fin n}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hac : a ≠ c) (hn : ¬ G.Adj a c) :
    HasPathPivotMinor G 3 := by
  let f : Fin 3 → Fin n := ![a, b, c]
  have hba := hab.symm
  have hcb := hbc.symm
  have hca : ¬ G.Adj c a := fun h => hn h.symm
  have hf : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [f, hab.ne, hbc.ne, Ne.symm]
  refine ⟨G, .refl, ⟨f, hf⟩, ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> simp [f, hab, hbc, hba, hcb, hn, hca]

/-- In a graph excluding the three-vertex path, the closed neighborhoods
are equivalence classes. -/
private def cliqueSetoid (G : SimpleGraph (Fin n)) (h : ¬ HasPathPivotMinor G 3) :
    Setoid (Fin n) where
  r a b := a = b ∨ G.Adj a b
  iseqv := {
    refl := fun _ => Or.inl rfl
    symm := fun h => h.elim (fun e => Or.inl e.symm) (fun adj => Or.inr adj.symm)
    trans := by
      intro a b c hab hbc
      rcases hab with rfl | hab
      · exact hbc
      rcases hbc with rfl | hbc
      · exact Or.inr hab
      by_contra! contra
      exact h (hasThree G hab hbc contra.1 contra.2) }

/-- For a disjoint union of cliques, an order sorted by clique label has cut
rank at most one. Only the clique at the boundary can straddle the cut. -/
theorem rank_le_one_of_clique_labels {α : Type*} [LinearOrder α]
    (G : SimpleGraph (Fin n)) (label : Fin n → α)
    (adj_iff : ∀ x y, x ≠ y → (G.Adj x y ↔ label x = label y))
    (k : ℕ) : cutRank G (Tuple.sort label) k ≤ 1 := by
  classical
  let order := Tuple.sort label
  let X := prefixSet order k
  change cutRank G order k ≤ 1
  rw [cutRank_eq_prefix]
  change (cutMat G X).rank ≤ 1
  by_cases hk : k < n
  · let boundary : α := label (order ⟨k, hk⟩)
    let left : Fin n → ZMod 2 := fun x => if x ∈ X ∧ label x = boundary then 1 else 0
    let right : Fin n → ZMod 2 := fun y => if y ∉ X ∧ label y = boundary then 1 else 0
    have mono : Monotone (label ∘ order) := Tuple.monotone_sort label
    have factor : cutMat G X = Matrix.vecMulVec left right := by
      ext x y
      by_cases hx : x ∈ X
      · by_cases hy : y ∈ X
        · simp [cutMat, Matrix.vecMulVec, left, right, hy]
        · have hx' : (order.symm x).val < k := (Finset.mem_filter.mp hx).2
          have hy' : k ≤ (order.symm y).val := by simpa [X, prefixSet] using hy
          have hl : label x ≤ boundary := by
            simpa [Function.comp_def, boundary] using
              (mono (show order.symm x ≤ ⟨k, hk⟩ from hx'.le))
          have hr : boundary ≤ label y := by
            simpa [Function.comp_def, boundary] using
              (mono (show (⟨k, hk⟩ : Fin n) ≤ order.symm y from hy'))
          have hxy : x ≠ y := fun e => hy (e ▸ hx)
          rw [show cutMat G X x y =
              (if label x = label y then 1 else 0) by
                simp [cutMat, hx, hy, adj_iff x y hxy]]
          by_cases eq : label x = label y
          · have hxb := le_antisymm hl (eq ▸ hr)
            have hyb := eq ▸ hxb
            simp [left, right, Matrix.vecMulVec, hx, hy, hxb, hyb]
          · by_cases hxb : label x = boundary
            · have hyb : label y ≠ boundary := fun e => eq (hxb.trans e.symm)
              simp [left, right, Matrix.vecMulVec, eq, hyb]
            · simp [left, right, Matrix.vecMulVec, eq, hxb]
      · simp [cutMat, Matrix.vecMulVec, left, hx]
    rw [factor]
    exact Matrix.rank_vecMulVec_le _ _
  · have all : X = Finset.univ := by
      ext x
      simp only [X, prefixSet, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact lt_of_lt_of_le (order.symm x).isLt (Nat.le_of_not_gt hk)
    have zero : cutMat G X = 0 := by
      ext x y
      simp [all, cutMat]
    simp [zero]

/-- The catalog conjecture for the three-vertex path, with bound one. -/
theorem excludes_three (G : SimpleGraph (Fin n)) (h : ¬ HasPathPivotMinor G 3) :
    ∃ order : Equiv.Perm (Fin n), ∀ j ≤ n, cutRank G order j ≤ 1 := by
  classical
  let s := cliqueSetoid G h
  let label := fun x : Fin n => (Quotient.mk s x).out
  have adj_iff (x y : Fin n) (hne : x ≠ y) : G.Adj x y ↔ label x = label y := by
    constructor
    · intro adj
      exact congrArg Quotient.out (Quotient.sound (s := s) (show s.r x y from Or.inr adj))
    · intro eq
      have rel : s.r x y := Quotient.exact (Quotient.out_injective eq)
      exact (show x = y ∨ G.Adj x y from rel).resolve_left hne
  exact ⟨Tuple.sort label, fun j _ => rank_le_one_of_clique_labels G label adj_iff j⟩

section Pivot

open scoped Classical

private theorem local_adj (G : SimpleGraph (Fin n)) (v x y : Fin n) (hne : x ≠ y) :
    (localComplement G v).Adj x y ↔
      (if G.Adj v x ∧ G.Adj v y then ¬ G.Adj x y else G.Adj x y) := by
  classical
  by_cases a : G.Adj v x <;> by_cases b : G.Adj v y <;>
    simp [localComplement, SimpleGraph.fromRel_adj, hne, a, b, G.adj_comm y x]

private theorem local_incident (G : SimpleGraph (Fin n)) (v x : Fin n) :
    (localComplement G v).Adj v x ↔ G.Adj v x := by
  by_cases e : v = x
  · subst x; simp
  · simpa using local_adj G v v x e

/-- Pivoting swaps the incidences at the two endpoints. -/
theorem pivot_incident (G : SimpleGraph (Fin n)) {u v x : Fin n} (uv : G.Adj u v)
    (ux : u ≠ x) (vx : v ≠ x) :
    (localComplement (localComplement (localComplement G u) v) u).Adj u x ↔ G.Adj v x := by
  rw [local_incident,local_adj _ _ _ _ ux]
  rw [(localComplement G u).adj_comm v u,local_incident,local_incident,local_adj _ _ _ _ vx]
  by_cases a : G.Adj u x <;> by_cases b : G.Adj v x <;> simp [uv,a,b]

/-- At two other vertices, an edge is toggled by the determinant of their
two incidence vectors at the pivot endpoints over the binary field. -/
theorem pivot_outside (G : SimpleGraph (Fin n)) {u v x y : Fin n} (uv : G.Adj u v)
    (ux : u ≠ x) (uy : u ≠ y) (vx : v ≠ x) (vy : v ≠ y) (xy : x ≠ y) :
    (localComplement (localComplement (localComplement G u) v) u).Adj x y ↔
      (if (G.Adj u x ∧ G.Adj v y) ↔ ¬ (G.Adj v x ∧ G.Adj u y) then ¬ G.Adj x y else G.Adj x y) := by
  have swap (z : Fin n) (uz : u ≠ z) (vz : v ≠ z) :
      (localComplement (localComplement G u) v).Adj u z ↔ G.Adj v z :=
    (local_incident _ u z).symm.trans (pivot_incident G uv uz vz)
  rw [local_adj _ _ _ _ xy,swap x ux vx,swap y uy vy,local_adj _ _ _ _ xy,
    local_adj _ _ _ _ vx,local_adj _ _ _ _ vy,local_adj _ _ _ _ xy]
  by_cases a : G.Adj u x <;> by_cases b : G.Adj v x <;>
    by_cases c : G.Adj u y <;> by_cases d : G.Adj v y <;> simp [uv,a,b,c,d]

private theorem local_twice (G : SimpleGraph (Fin n)) (v : Fin n) :
    localComplement (localComplement G v) v = G := by
  ext x y
  by_cases h : x = y
  · subst y; simp
  · rw [local_adj _ _ _ _ h, local_incident, local_incident, local_adj _ _ _ _ h]
    split <;> simp_all

/-- On the side holding v, local complementation adds row v to each
neighbor's row. Express this as left multiplication, even for an empty cut. -/
private theorem local_rank_le (G : SimpleGraph (Fin n)) (X : Finset (Fin n))
    (v : Fin n) (hv : v ∈ X) :
    (cutMat (localComplement G v) X).rank ≤ (cutMat G X).rank := by
  classical
  let rowOp : Matrix (Fin n) (Fin n) (ZMod 2) := Matrix.of fun x i =>
    if i = v then (if x ∈ X ∧ G.Adj v x then 1 else 0) else 0
  have factor : cutMat (localComplement G v) X = (1 + rowOp) * cutMat G X := by
    ext x y
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply]
    simp only [rowOp, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    by_cases hx : x ∈ X <;> by_cases hy : y ∈ X
    all_goals simp [cutMat, hx, hy]
    have hne : x ≠ y := fun e => hy (e ▸ hx)
    by_cases h₁ : G.Adj v x <;> by_cases h₂ : G.Adj v y <;> by_cases h₃ : G.Adj x y <;>
      simp [hv, local_adj _ _ _ _ hne, h₁, h₂, h₃]
    decide
  rw [factor]
  exact Matrix.rank_mul_le_right _ _

private theorem rank_compl (G : SimpleGraph (Fin n)) (X : Finset (Fin n)) :
    (cutMat G Xᶜ).rank = (cutMat G X).rank := by
  classical
  have transpose : cutMat G Xᶜ = (cutMat G X).transpose := by
    ext x y
    simp [cutMat, G.adj_comm y x, and_left_comm]
  rw [transpose, Matrix.rank_transpose]

theorem cutRank_localComplement (G : SimpleGraph (Fin n)) (v : Fin n)
    (order : Equiv.Perm (Fin n)) (k : ℕ) :
    cutRank (localComplement G v) order k = cutRank G order k := by
  classical
  rw [cutRank_eq_prefix, cutRank_eq_prefix]
  let X := prefixSet order k
  change (cutMat (localComplement G v) X).rank = (cutMat G X).rank
  have onSide (Y : Finset (Fin n)) (hv : v ∈ Y) :
      (cutMat (localComplement G v) Y).rank = (cutMat G Y).rank :=
    le_antisymm (local_rank_le G Y v hv) (by
      have back := local_rank_le (localComplement G v) Y v hv
      have eq := congrArg (fun J : SimpleGraph (Fin n) => (cutMat J Y).rank) (local_twice G v)
      exact eq.ge.trans back)
  by_cases hv : v ∈ X
  · exact onSide X hv
  · rw [← rank_compl (localComplement G v) X, ← rank_compl G X]
    exact onSide Xᶜ (Finset.mem_compl.mpr hv)

/-- Every pivot sequence preserves the entire cut-rank profile for the same
vertex ordering, before any vertices are deleted. -/
theorem cutRank_of_pivots {G H : SimpleGraph (Fin n)}
    (pivots : Relation.ReflTransGen IsPivot G H) (order : Equiv.Perm (Fin n)) (k : ℕ) :
    cutRank H order k = cutRank G order k := by
  induction pivots with
  | refl => rfl
  | tail _ step ih =>
    obtain ⟨u, v, _, rfl⟩ := step
    simpa only [cutRank_localComplement] using ih

/-- Local complementation commutes with restricting to an induced copy
containing the pivot vertex. Vertices outside the copy may have arbitrary edges. -/
private def liftLocal {m : ℕ} {S : SimpleGraph (Fin m)} {G : SimpleGraph (Fin n)}
    (f : S ↪g G) (v : Fin m) : localComplement S v ↪g localComplement G (f v) where
  toEmbedding := f.toEmbedding
  map_rel_iff' := by
    intro x y
    change (localComplement G (f v)).Adj (f x) (f y) ↔ (localComplement S v).Adj x y
    by_cases h : x = y
    · subst y; simp
    · rw [local_adj _ _ _ _ (f.injective.ne h), local_adj _ _ _ _ h]
      simp only [f.map_adj_iff]

/-- Lift a sequence of edge pivots inside an induced copy to the ambient graph. -/
theorem lift_pivots {m : ℕ} {S T : SimpleGraph (Fin m)} {G : SimpleGraph (Fin n)}
    (f : S ↪g G) (pivots : Relation.ReflTransGen IsPivot S T) :
    ∃ H, Relation.ReflTransGen IsPivot G H ∧ Nonempty (T ↪g H) := by
  induction pivots with
  | refl => exact ⟨G, .refl, ⟨f⟩⟩
  | tail _ step ih =>
    obtain ⟨H, chain, ⟨g⟩⟩ := ih
    obtain ⟨u, v, huv, rfl⟩ := step
    let g₁ := liftLocal g u
    let g₂ := liftLocal g₁ v
    exact ⟨_, chain.tail ⟨g u, g v, g.map_adj_iff.mpr huv, rfl⟩, ⟨liftLocal g₂ u⟩⟩

/-- A path pivot-minor inside an induced subgraph is also one in the ambient graph. -/
theorem hasPath_of_induced {m k : ℕ} {S : SimpleGraph (Fin m)} {G : SimpleGraph (Fin n)}
    (f : S ↪g G) (h : HasPathPivotMinor S k) : HasPathPivotMinor G k := by
  obtain ⟨T, pivots, path, hp⟩ := h
  obtain ⟨H, chain, ⟨g⟩⟩ := lift_pivots f pivots
  exact ⟨H, chain, path.trans g.toEmbedding, fun i j => g.map_adj_iff.trans (hp i j)⟩

/-- A removed edge between two neighbors can be replaced by a walk through the center. -/
private theorem connected_local {G : SimpleGraph (Fin n)} (conn : G.Connected) (v : Fin n) :
    (localComplement G v).Connected := by
  let := conn.nonempty
  refine ⟨fun x y => ?_⟩
  obtain ⟨p⟩ := conn x y
  induction p with
  | nil => exact .rfl
  | @cons x y z e _ ih =>
    apply SimpleGraph.Reachable.trans (v := y) _ ih
    by_cases h : G.Adj v x ∧ G.Adj v y
    · exact ((local_incident G v x).mpr h.1).symm.reachable.trans
        ((local_incident G v y).mpr h.2).reachable
    · exact ((local_adj G v x y e.ne).mpr (by simpa [h] using e)).reachable

theorem connected_of_pivots {G H : SimpleGraph (Fin n)} (conn : G.Connected)
    (chain : Relation.ReflTransGen IsPivot G H) : H.Connected := by
  induction chain with
  | refl => exact conn
  | tail _ step ih =>
    obtain ⟨u,v,_,rfl⟩ := step
    exact connected_local (connected_local (connected_local ih u) v) u

/-- Boolean adjacency table for a local complement. This lets small witnesses
be checked by kernel reduction with the catalog's classical graph operation. -/
def toggleTable {m : ℕ} (a : Fin m → Fin m → Bool) (v x y : Fin m) : Bool :=
  x != y && (if a v x && a v y then !a x y else a x y)

theorem local_table {m : ℕ} (G : SimpleGraph (Fin m)) (a : Fin m → Fin m → Bool)
    (table : ∀ x y, G.Adj x y ↔ a x y = true) (v x y : Fin m) :
    (localComplement G v).Adj x y ↔ toggleTable a v x y = true := by
  by_cases h : x = y
  · subst y; simp [toggleTable]
  · rw [local_adj _ _ _ _ h]
    simp only [table, toggleTable]
    cases a v x <;> cases a v y <;> cases a x y <;> simp [h]

/-- Four-cycle with bipartition {0,1} and {2,3}. -/
def square : SimpleGraph (Fin 4) where
  Adj i j := i.val / 2 ≠ j.val / 2
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ => not_ne_iff.mpr rfl⟩

instance : DecidableRel square.Adj := fun i j => inferInstanceAs (Decidable (i.val / 2 ≠ j.val / 2))

/-- One pivot on edge 02 of the four-cycle exposes the induced
path in the order 1, 0, 2, 3. This works inside any induced copy. -/
theorem hasFour_of_square {G : SimpleGraph (Fin n)} (f : square ↪g G) :
    HasPathPivotMinor G 4 := by
  apply hasPath_of_induced f
  let S := square
  let a := fun x y : Fin 4 => decide (square.Adj x y)
  have init (x y : Fin 4) : S.Adj x y ↔ a x y = true := by simp [S, a]
  let S₁ := localComplement S 0
  let S₂ := localComplement S₁ 2
  have t₁ := local_table S a init 0
  have t₂ := local_table S₁ _ t₁ 2
  have t₃ := local_table S₂ _ t₂ 0
  let path : Fin 4 ↪ Fin 4 := ⟨![1, 0, 2, 3], by decide⟩
  refine ⟨localComplement S₂ 0, Relation.ReflTransGen.single ⟨0, 2, by decide, rfl⟩, path, ?_⟩
  intro i j
  have cert : ∀ l r : Fin 4,
    toggleTable (toggleTable (toggleTable a 0) 2) 0 (path l) (path r) = true ↔
      l.val + 1 = r.val ∨ r.val + 1 = l.val := by decide
  exact (t₃ (path i) (path j)).trans (cert i j)

end Pivot


end PathCuts

namespace PathAttachments

open OMA.S_arxiv_2008_00561

/-- Two cliques with half-graph cross edges, plus one outside vertex (none).
Bit s of letter i records adjacency of that vertex to side s of pair i.
The cross edge from side 0 of i to side 1 of j exists exactly when i ≤ j. -/
def adjacency {m : ℕ} (letter : Fin m → Fin 4) :
    Option (Fin m × Fin 2) → Option (Fin m × Fin 2) → Bool
  | none, none => false
  | some (i,s), none | none, some (i,s) => (letter i).val.testBit s.val
  | some (i,s), some (j,t) =>
    if s = t then decide (i ≠ j) else if s = 0 then decide (i ≤ j) else decide (j ≤ i)

private def seven : Fin 7 ↪ Option (Fin 3 × Fin 2) :=
  ⟨![some (0,0), some (0,1), some (1,0), some (1,1), some (2,0), some (2,1), none], by decide⟩

abbrev Table (m : ℕ) := Fin m → Fin m → Bool

private def smallTable (a b c : Fin 4) : Table 7 := fun i j =>
  adjacency ![a,b,c] (seven i) (seven j)

structure Certificate (m : ℕ) (k : ℕ := 5) where
  edge : Option (Fin m × Fin m)
  path : Fin k → Fin m

private def pivotTable {m : ℕ} (t : Table m) (u v : Fin m) : Table m :=
  PathCuts.toggleTable (PathCuts.toggleTable (PathCuts.toggleTable t u) v) u

private def isPath {m k : ℕ} (t : Table m) (p : Fin k → Fin m) : Bool :=
  decide (Function.Injective p ∧ ∀ i j, t (p i) (p j) = true ↔
    i.val + 1 = j.val ∨ j.val + 1 = i.val)

def verifies {m k : ℕ} (t : Table m) (c : Certificate m k) : Bool :=
  match c.edge with
  | none => isPath t c.path
  | some (u,v) => t u v && isPath (pivotTable t u v) c.path

theorem certificate_sound {m k : ℕ} (G : SimpleGraph (Fin m)) (t : Table m)
    (ht : ∀ i j, G.Adj i j ↔ t i j = true) (cert : Certificate m k)
    (hc : verifies t cert = true) : HasPathPivotMinor G k := by
  obtain ⟨edge,p⟩ := cert
  rcases edge with _ | ⟨u,v⟩
  · obtain ⟨inj,hp⟩ := of_decide_eq_true (show isPath t p = true from hc)
    exact ⟨G, .refl, ⟨p,inj⟩, fun i j => (ht _ _).trans (hp i j)⟩
  · obtain ⟨he,hp⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨inj,hp⟩ := of_decide_eq_true (show isPath (pivotTable t u v) p = true from hp)
    have h₁ := PathCuts.local_table G t ht u
    have h₂ := PathCuts.local_table _ _ h₁ v
    have h₃ := PathCuts.local_table _ _ h₂ u
    exact ⟨_, Relation.ReflTransGen.single ⟨u,v,(ht u v).mpr he,rfl⟩,
      ⟨p,inj⟩, fun i j => (h₃ _ _).trans (hp i j)⟩

/-- A path certificate allowing an additional initial edge pivot. -/
structure Trace (m : ℕ) (k : ℕ := 5) where
  first : Option (Fin m × Fin m)
  last : Certificate m k

def Trace.check {m k : ℕ} (t : Table m) (w : Trace m k) : Bool :=
  match w.first with
  | none => verifies t w.last
  | some (u,v) => t u v && verifies (pivotTable t u v) w.last

theorem Trace.sound {m k : ℕ} (G : SimpleGraph (Fin m)) (t : Table m)
    (ht : ∀ i j, G.Adj i j ↔ t i j = true) (w : Trace m k) (hc : w.check t) :
    HasPathPivotMinor G k := by
  obtain ⟨first,last⟩ := w
  rcases first with _ | ⟨u,v⟩
  · exact certificate_sound _ _ ht last hc
  · obtain ⟨he,hp⟩ := Bool.and_eq_true_iff.mp hc
    have h₁ := PathCuts.local_table G t ht u
    have h₂ := PathCuts.local_table _ _ h₁ v
    have h₃ := PathCuts.local_table _ _ h₂ u
    obtain ⟨H,steps,path⟩ := certificate_sound _ _ h₃ last hp
    exact ⟨H, steps.head (show IsPivot G _ from ⟨u,v,(ht u v).mpr he,rfl⟩), path⟩

private def witness (a b c : Fin 4) : Option (Trace 7) :=
  match a.val,b.val,c.val with
  | 0,0,1 => some ⟨none, ⟨none, ![1,3,2,4,6]⟩⟩
  | 0,0,2 => some ⟨none, ⟨some (0,1), ![2,4,3,5,6]⟩⟩
  | 0,0,3 => some ⟨none, ⟨none, ![1,3,2,4,6]⟩⟩
  | 0,1,0 => some ⟨none, ⟨some (0,1), ![0,3,4,2,6]⟩⟩
  | 0,1,2 => some ⟨none, ⟨some (0,1), ![0,3,4,2,6]⟩⟩
  | 0,2,0 => some ⟨none, ⟨some (0,2), ![1,4,0,3,6]⟩⟩
  | 0,2,1 => some ⟨none, ⟨some (2,3), ![1,4,3,0,6]⟩⟩
  | 0,2,2 => some ⟨none, ⟨some (0,2), ![1,4,0,3,6]⟩⟩
  | 0,2,3 => some ⟨none, ⟨some (0,1), ![0,5,6,4,2]⟩⟩
  | 0,3,0 => some ⟨some (0,1), ⟨some (2,4), ![0,3,2,4,6]⟩⟩
  | 0,3,1 => some ⟨none, ⟨some (2,4), ![3,1,0,2,6]⟩⟩
  | 0,3,2 => some ⟨none, ⟨some (0,1), ![0,5,6,2,4]⟩⟩
  | 0,3,3 => some ⟨none, ⟨some (0,2), ![3,5,4,1,6]⟩⟩
  | 1,0,0 => some ⟨none, ⟨some (1,5), ![2,4,3,0,6]⟩⟩
  | 1,0,1 => some ⟨none, ⟨none, ![1,3,2,4,6]⟩⟩
  | 1,0,2 => some ⟨none, ⟨some (2,3), ![1,4,3,0,6]⟩⟩
  | 1,0,3 => some ⟨none, ⟨none, ![1,3,2,4,6]⟩⟩
  | 1,1,0 => some ⟨none, ⟨some (0,1), ![0,5,6,2,4]⟩⟩
  | 1,1,2 => some ⟨some (0,1), ⟨some (2,4), ![0,3,2,4,6]⟩⟩
  | 1,2,0 => some ⟨none, ⟨some (0,1), ![2,4,3,5,6]⟩⟩
  | 1,2,1 => some ⟨none, ⟨some (0,1), ![0,5,6,4,2]⟩⟩
  | 1,2,2 => some ⟨some (0,1), ⟨some (3,4), ![0,2,3,1,6]⟩⟩
  | 1,2,3 => some ⟨none, ⟨some (2,4), ![1,3,4,2,6]⟩⟩
  | 1,3,0 => some ⟨none, ⟨some (0,1), ![0,3,4,2,6]⟩⟩
  | 1,3,1 => some ⟨none, ⟨some (0,3), ![4,1,5,2,6]⟩⟩
  | 1,3,2 => some ⟨none, ⟨some (0,1), ![0,3,4,2,6]⟩⟩
  | 2,0,0 => some ⟨none, ⟨none, ![4,2,3,1,6]⟩⟩
  | 2,0,2 => some ⟨none, ⟨none, ![4,2,3,1,6]⟩⟩
  | 2,0,3 => some ⟨none, ⟨some (0,1), ![4,2,6,0,5]⟩⟩
  | 2,1,0 => some ⟨none, ⟨some (1,3), ![4,2,1,3,6]⟩⟩
  | 2,1,2 => some ⟨none, ⟨some (0,1), ![2,4,6,0,5]⟩⟩
  | 2,1,3 => some ⟨none, ⟨some (0,2), ![1,4,5,3,6]⟩⟩
  | 2,2,3 => some ⟨none, ⟨some (0,1), ![4,2,6,0,5]⟩⟩
  | 2,3,0 => some ⟨none, ⟨some (1,3), ![2,4,0,3,6]⟩⟩
  | 2,3,1 => some ⟨none, ⟨some (0,1), ![2,4,3,0,6]⟩⟩
  | 2,3,2 => some ⟨none, ⟨some (0,1), ![2,4,6,0,5]⟩⟩
  | 2,3,3 => some ⟨none, ⟨some (0,1), ![2,4,3,0,6]⟩⟩
  | 3,0,0 => some ⟨none, ⟨none, ![4,2,3,1,6]⟩⟩
  | 3,0,1 => some ⟨none, ⟨some (0,1), ![4,2,6,0,5]⟩⟩
  | 3,0,2 => some ⟨none, ⟨none, ![4,2,3,1,6]⟩⟩
  | 3,1,0 => some ⟨none, ⟨some (0,1), ![2,4,6,0,5]⟩⟩
  | 3,1,1 => some ⟨none, ⟨some (0,1), ![2,4,3,0,6]⟩⟩
  | 3,1,2 => some ⟨none, ⟨some (1,3), ![2,4,0,3,6]⟩⟩
  | 3,1,3 => some ⟨none, ⟨some (0,1), ![2,4,3,0,6]⟩⟩
  | 3,2,1 => some ⟨none, ⟨some (0,1), ![4,2,6,0,5]⟩⟩
  | 3,2,3 => some ⟨none, ⟨some (0,2), ![3,0,4,1,6]⟩⟩
  | 3,3,0 => some ⟨none, ⟨some (0,1), ![2,4,6,0,5]⟩⟩
  | 3,3,1 => some ⟨none, ⟨some (1,5), ![2,4,3,5,6]⟩⟩
  | _,_,_ => none

/-- Necessary three-pair patterns for an outside vertex in a P₅-pivot-minor-free host. -/
def permitted (a b c : Fin 4) : Bool :=
  match a.val,b.val,c.val with
  | 0,0,0 => true
  | 0,1,1 => true
  | 0,1,3 => true
  | 1,1,1 => true
  | 1,1,3 => true
  | 1,3,3 => true
  | 2,0,1 => true
  | 2,1,1 => true
  | 2,2,0 => true
  | 2,2,1 => true
  | 2,2,2 => true
  | 3,0,3 => true
  | 3,2,0 => true
  | 3,2,2 => true
  | 3,3,2 => true
  | 3,3,3 => true
  | _,_,_ => false

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem certificates : ∀ a b c : Fin 4,
    (witness a b c).all (Trace.check (smallTable a b c)) = true := by decide

private theorem witness_none : ∀ a b c : Fin 4,
    (witness a b c).isNone = permitted a b c := by decide

theorem restrict_adjacency {d m : ℕ} (letter : Fin m → Fin 4)
    (q : Fin d ↪o Fin m) (x y : Option (Fin d × Fin 2)) :
    let lift := (q.toEmbedding.prodMap (Function.Embedding.refl (Fin 2))).optionMap
    adjacency letter (lift x) (lift y) = adjacency (letter ∘ q) x y := by
  cases x with
  | none => cases y <;> rfl
  | some x =>
    rcases x with ⟨i,s⟩
    cases y with
    | none => rfl
    | some y =>
      rcases y with ⟨j,t⟩
      change (if s = t then decide (q i ≠ q j) else if s = 0 then decide (q i ≤ q j)
        else decide (q j ≤ q i)) = _
      simp [adjacency]

theorem triple {m n : ℕ} (G : SimpleGraph (Fin n)) (letter : Fin m → Fin 4)
    (vertices : Option (Fin m × Fin 2) ↪ Fin n)
    (representation : ∀ x y, G.Adj (vertices x) (vertices y) ↔ adjacency letter x y = true)
    (noPath : ¬ HasPathPivotMinor G 5) {i j k : Fin m} (hij : i < j) (hjk : j < k) :
    permitted (letter i) (letter j) (letter k) = true := by
  rw [← witness_none]
  let select : Fin 3 → Fin m := ![i,j,k]
  have increasing : StrictMono select := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro x
    fin_cases x <;> first | exact hij | exact hjk
  let q := OrderEmbedding.ofStrictMono select increasing
  let lift := (q.toEmbedding.prodMap (Function.Embedding.refl (Fin 2))).optionMap
  let e := (seven.trans lift).trans vertices
  have tags : letter ∘ q = ![letter i,letter j,letter k] := by
    funext x; fin_cases x <;> rfl
  have ht (x y : Fin 7) : (G.comap e).Adj x y ↔ smallTable (letter i) (letter j) (letter k) x y = true := by
    change G.Adj (vertices (lift (seven x))) (vertices (lift (seven y))) ↔ _
    rw [representation, show adjacency letter (lift (seven x)) (lift (seven y)) =
      adjacency (letter ∘ q) (seven x) (seven y) from restrict_adjacency .., tags]
    rfl
  cases h : witness (letter i) (letter j) (letter k) with
  | none => rfl
  | some cert =>
    have hv := certificates (letter i) (letter j) (letter k)
    rw [h] at hv
    exact False.elim (noPath (PathCuts.hasPath_of_induced (SimpleGraph.Embedding.comap e G)
      (Trace.sound _ _ ht cert hv)))

set_option maxRecDepth 8192 in
private theorem cover : ∀ a b c d : Fin 4,
    permitted a b c → permitted a b d →
    permitted a c d → permitted b c d → a = b ∨ b = c ∨ c = d := by decide

/-- In a graph excluding the five-vertex path as a pivot-minor, an outside
vertex has at most three consecutive runs of pair-neighborhood types along
any induced pair of half-graph-joined cliques. -/
theorem attachment_runs {m n : ℕ} (G : SimpleGraph (Fin n)) (letter : Fin m → Fin 4)
    (vertices : Option (Fin m × Fin 2) ↪ Fin n)
    (representation : ∀ x y, G.Adj (vertices x) (vertices y) ↔ adjacency letter x y = true)
    (noPath : ¬ HasPathPivotMinor G 5) {i j k l : Fin m}
    (hij : i < j) (hjk : j < k) (hkl : k < l) :
    letter i = letter j ∨ letter j = letter k ∨ letter k = letter l := by
  apply cover
  · exact triple G letter vertices representation noPath hij hjk
  · exact triple G letter vertices representation noPath hij (hjk.trans hkl)
  · exact triple G letter vertices representation noPath (hij.trans hjk) hkl
  · exact triple G letter vertices representation noPath hjk hkl

/-- Pairwise description of the entire interior between any two endpoints.
The 1→3 and 3→2 interiors are monotone in the indicated two letters.
The 2→1 interior consists of 2s, optionally one 0, then 1s.
Every other admissible endpoint pair forces the indicated constant interior. -/
def interiorShape (a d x y : Fin 4) : Bool :=
  match a.val,d.val with
  | 1,3 => decide ((x = 1 ∧ y = 1) ∨ (x = 1 ∧ y = 3) ∨ (x = 3 ∧ y = 3))
  | 3,2 => decide ((x = 3 ∧ y = 3) ∨ (x = 3 ∧ y = 2) ∨ (x = 2 ∧ y = 2))
  | 2,1 => decide ((x = 2 ∧ (y = 2 ∨ y = 0 ∨ y = 1)) ∨ ((x = 0 ∨ x = 1) ∧ y = 1))
  | 0,0 => decide (x = 0 ∧ y = 0)
  | 0,1 | 0,3 | 1,1 => decide (x = 1 ∧ y = 1)
  | 2,0 | 2,2 | 3,0 => decide (x = 2 ∧ y = 2)
  | 3,3 => decide (x = 3 ∧ y = 3)
  | _,_ => false

private theorem shape_of_four : ∀ a x y d : Fin 4,
    permitted a x y → permitted a x d → permitted a y d → permitted x y d →
      interiorShape a d x y = true := by decide

/-- On a staircase of length at least four, fix its first and last pairs
and apply this to every ordered pair of interior indices. Their allowed
values give the word families in `interiorShape`, independent of length. -/
theorem attachment_shape {m n : ℕ} (G : SimpleGraph (Fin n)) (letter : Fin m → Fin 4)
    (vertices : Option (Fin m × Fin 2) ↪ Fin n)
    (representation : ∀ x y, G.Adj (vertices x) (vertices y) ↔ adjacency letter x y = true)
    (noPath : ¬ HasPathPivotMinor G 5) {i j k l : Fin m}
    (hij : i < j) (hjk : j < k) (hkl : k < l) :
    interiorShape (letter i) (letter l) (letter j) (letter k) = true := by
  have P := @triple m n G letter vertices representation noPath
  exact shape_of_four _ _ _ _ (P hij hjk) (P hij (hjk.trans hkl)) (P (hij.trans hjk) hkl) (P hjk hkl)

/-- The anchor words 1133, 3322 and 2211 are the three classes covered by
the common width-two ordering. Digits encode adjacency to a staircase pair. -/
def anchoredSwitch (a b c d : Fin 4) : Bool :=
  decide (a = b ∧ c = d ∧ ((a = 1 ∧ c = 3) ∨ (a = 3 ∧ c = 2) ∨ (a = 2 ∧ c = 1)))

-- Test the ten three-point subsequences of the five sampled pairs.
set_option maxRecDepth 8192 in
private theorem middle_of_five : ∀ a b x c d : Fin 4,
    permitted a b x → permitted a x c → permitted a x d →
    permitted b x c → permitted b x d → permitted x c d →
    permitted a b c → permitted a b d → permitted a c d → permitted b c d →
    anchoredSwitch a b c d = true ∨ x = (if b = 0 then c else b) := by decide

/-- For four fixed anchors, every attachment outside the three switch classes
has one explicit, constant mask on every pair strictly between the middle anchors. -/
theorem middle_mask {m n : ℕ} (G : SimpleGraph (Fin n)) (letter : Fin m → Fin 4)
    (vertices : Option (Fin m × Fin 2) ↪ Fin n)
    (representation : ∀ x y, G.Adj (vertices x) (vertices y) ↔ adjacency letter x y = true)
    (noPath : ¬ HasPathPivotMinor G 5) {i j k l : Fin m}
    (hij : i < j) (hjk : j < k) (hkl : k < l)
    (fixed : anchoredSwitch (letter i) (letter j) (letter k) (letter l) = false) :
    ∀ x, j < x → x < k → letter x = (if letter j = 0 then letter k else letter j) := by
  intro x hjx hxk
  have P := @triple m n G letter vertices representation noPath
  apply (middle_of_five _ _ _ _ _ (P hij hjx) (P (hij.trans hjx) hxk)
    (P (hij.trans hjx) (hxk.trans hkl)) (P hjx hxk) (P hjx (hxk.trans hkl))
    (P hxk hkl) (P hij hjk) (P hij (hjk.trans hkl)) (P (hij.trans hjk) hkl) (P hjk hkl)).resolve_left
  simp [fixed]



end PathAttachments

namespace ObstructionCores

open OMA.S_arxiv_2008_00561 PathAttachments

inductive Shape | pentagon | house | gem deriving DecidableEq

/-- Adjacency rows, with bit i denoting vertex i. The house has square 0123
and roof 4 over edge 01. The gem has path 0123 and universal vertex 4. -/
def row : Shape → Fin 5 → Fin 32
  | .pentagon => ![18,5,10,20,9]
  | .house => ![26,21,10,5,3]
  | .gem => ![18,21,26,20,15]

def bit (w : Fin 32) (i : Fin 5) : Bool := w.val.testBit i.val

structure Core {n : ℕ} (G : SimpleGraph (Fin n)) where
  shape : Shape
  vertex : Fin 5 ↪ Fin n
  core : ∀ i j, G.Adj (vertex i) (vertex j) ↔ bit (row shape i) j

private def pack (a b c d e : Bool) : Fin 32 :=
  (if a then 1 else 0) + (if b then 2 else 0) + (if c then 4 else 0) +
  (if d then 8 else 0) + (if e then 16 else 0)

private theorem bits : ∀ a b c d e : Bool, ∀ i : Fin 5,
    bit (pack a b c d e) i = ![a,b,c,d,e] i := by decide

def sample {d : ℕ} (s : Shape) (word : Fin d → Fin 32) (edge : Table d) : Table (5+d) :=
  let step : (Fin 5 ⊕ Fin d) → (Fin 5 ⊕ Fin d) → Bool
    | .inl i, .inl j => bit (row s i) j
    | .inr a, .inl i | .inl i, .inr a => bit (word a) i
    | .inr a, .inr b => edge a b
  fun i j => step (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)

namespace Core

variable {n : ℕ} {G : SimpleGraph (Fin n)}

noncomputable def mask (S : Core G) (x : Fin n) : Fin 32 := by
  classical
  exact pack (decide (G.Adj x (S.vertex 0))) (decide (G.Adj x (S.vertex 1)))
    (decide (G.Adj x (S.vertex 2))) (decide (G.Adj x (S.vertex 3))) (decide (G.Adj x (S.vertex 4)))

theorem mask_spec (S : Core G) (x : Fin n) (i : Fin 5) :
    G.Adj x (S.vertex i) ↔ bit (S.mask x) i := by
  classical
  unfold mask
  rw [bits]
  fin_cases i <;> simp

def onCore (S : Core G) (x : Fin n) : Prop := ∃ i, S.vertex i = x

theorem forbidden (S : Core G) {k : ℕ} (hn : ¬ HasPathPivotMinor G k) {d : ℕ}
    (outside : Fin d ↪ Fin n) (apart : ∀ j, ¬ S.onCore (outside j))
    (words : Fin d → Fin 32) (hw : ∀ j, S.mask (outside j) = words j)
    (edges : Table d) (he : ∀ i j, G.Adj (outside i) (outside j) ↔ edges i j)
    (c : Trace (5+d) k) (hc : c.check (sample S.shape words edges)) : False := by
  let join : (Fin 5 ⊕ Fin d) ↪ Fin n := ⟨Sum.elim S.vertex outside, by
    intro x y h
    cases x with
    | inl i =>
      cases y with
      | inl j => exact congrArg Sum.inl (S.vertex.injective h)
      | inr j => exact (apart j ⟨i,h⟩).elim
    | inr i =>
      cases y with
      | inl j => exact (apart i ⟨j,h.symm⟩).elim
      | inr j => exact congrArg Sum.inr (outside.injective h)⟩
  let f := finSumFinEquiv.symm.toEmbedding.trans join
  apply hn
  apply PathCuts.hasPath_of_induced (SimpleGraph.Embedding.comap f G)
  apply Trace.sound _ (sample S.shape words edges) _ c hc
  intro i j
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  change G.Adj (join (finSumFinEquiv.symm (finSumFinEquiv i)))
    (join (finSumFinEquiv.symm (finSumFinEquiv j))) ↔ _
  simp only [sample, Equiv.symm_apply_apply]
  cases i with
  | inl i =>
    cases j with
    | inl j => exact S.core i j
    | inr j => exact (G.adj_comm _ _).trans ((S.mask_spec (outside j) i).trans (by rw [hw]))
  | inr i =>
    cases j with
    | inl j => exact (S.mask_spec (outside i) j).trans (by rw [hw])
    | inr j => exact he i j

private def boundaryEdges : Table 2 := fun i j => decide (i ≠ j)

private def boundaryCert (s : Shape) (w : Fin 32) : Certificate 7 :=
  match s,w.val with
  | .pentagon,4 | .pentagon,12 | .pentagon,20 | .pentagon,28 => ⟨none, ![0,1,2,5,6]⟩
  | .pentagon,8 | .pentagon,9 | .pentagon,24 | .pentagon,25 => ⟨none, ![1,2,3,5,6]⟩
  | .pentagon,16 | .pentagon,17 | .pentagon,18 | .pentagon,19 => ⟨none, ![2,3,4,5,6]⟩
  | .pentagon,1 | .pentagon,3 | .pentagon,5 | .pentagon,7 => ⟨none, ![3,4,0,5,6]⟩
  | .pentagon,2 | .pentagon,6 | .pentagon,11 | .pentagon,15 => ⟨some (0,4), ![0,3,1,5,6]⟩
  | .pentagon,13 | .pentagon,23 | .pentagon,31 => ⟨some (0,1), ![2,4,1,5,6]⟩
  | .pentagon,10 | .pentagon,14 => ⟨none, ![0,4,3,5,6]⟩
  | .pentagon,21 | .pentagon,29 => ⟨some (0,1), ![0,2,4,5,6]⟩
  | .pentagon,22 | .pentagon,30 => ⟨some (0,1), ![1,4,2,5,6]⟩
  | .pentagon,26 => ⟨some (0,1), ![1,4,3,5,6]⟩
  | .pentagon,27 => ⟨some (0,4), ![1,3,0,5,6]⟩
  | .house,4 | .house,12 | .house,20 | .house,28 => ⟨none, ![0,1,2,5,6]⟩
  | .house,8 | .house,9 | .house,24 | .house,25 => ⟨none, ![1,2,3,5,6]⟩
  | .house,1 | .house,3 | .house,17 | .house,19 => ⟨none, ![2,3,0,5,6]⟩
  | .house,2 | .house,6 | .house,18 | .house,22 => ⟨none, ![3,0,1,5,6]⟩
  | .house,5 | .house,13 | .house,21 | .house,29 => ⟨some (0,1), ![2,0,1,5,6]⟩
  | .house,10 | .house,14 | .house,26 | .house,30 => ⟨some (0,1), ![3,1,0,5,6]⟩
  | .house,7 | .house,15 => ⟨some (0,1), ![2,4,1,5,6]⟩
  | .house,16 | .house,23 => ⟨some (0,3), ![0,2,4,5,6]⟩
  | .house,11 => ⟨some (0,1), ![3,4,0,5,6]⟩
  | .house,31 => ⟨some (0,3), ![1,4,2,0,5]⟩
  | .house,27 => ⟨some (0,3), ![1,4,2,5,6]⟩
  | .gem,4 | .gem,12 | .gem,20 | .gem,28 => ⟨none, ![0,1,2,5,6]⟩
  | .gem,8 | .gem,9 | .gem,24 | .gem,25 => ⟨none, ![1,2,3,5,6]⟩
  | .gem,2 | .gem,3 | .gem,18 | .gem,19 => ⟨none, ![3,2,1,5,6]⟩
  | .gem,5 | .gem,13 | .gem,21 | .gem,29 => ⟨some (0,1), ![2,0,1,5,6]⟩
  | .gem,1 | .gem,11 | .gem,17 | .gem,27 => ⟨some (1,2), ![1,3,0,5,6]⟩
  | .gem,6 | .gem,14 => ⟨none, ![0,4,2,5,6]⟩
  | .gem,26 | .gem,30 => ⟨some (0,1), ![1,4,3,5,6]⟩
  | .gem,16 | .gem,23 => ⟨some (0,1), ![2,3,4,5,6]⟩
  | .gem,7 | .gem,15 => ⟨some (0,4), ![2,0,4,5,6]⟩
  | .gem,10 => ⟨none, ![0,4,3,5,6]⟩
  | .gem,22 => ⟨some (0,1), ![1,4,3,2,5]⟩
  | .gem,31 => ⟨some (0,4), ![2,3,1,5,6]⟩
  | _,_ => ⟨none, ![0,1,2,3,4]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem boundaries (s : Shape) : ∀ w : Fin 32, w ≠ 0 →
    verifies (sample s ![w,0] boundaryEdges) (boundaryCert s w) := by
  cases s <;> decide

/-- A nonzero attachment cannot have an edge to a vertex missing the core. -/
private theorem closed_at_edge (S : Core G) (hn : ¬ HasPathPivotMinor G 5) {x y : Fin n}
    (hx : S.onCore x ∨ S.mask x ≠ 0) (xy : G.Adj x y) : S.onCore y ∨ S.mask y ≠ 0 := by
  classical
  by_contra! h
  obtain ⟨outY,zero⟩ := h
  have misses (i : Fin 5) : ¬ G.Adj y (S.vertex i) := by
    rw [S.mask_spec, zero]
    fin_cases i <;> decide
  have outX : ¬ S.onCore x := by
    rintro ⟨i,rfl⟩
    exact misses i xy.symm
  have nonzero := hx.resolve_left outX
  let v : Fin 2 ↪ Fin n := ⟨![x,y], by
    intro i j e
    fin_cases i <;> fin_cases j <;> simp_all [xy.ne, Ne.symm]⟩
  have v0 : v 0 = x := rfl
  have v1 : v 1 = y := rfl
  refine forbidden S hn v ?_ ![S.mask x,0] ?_ boundaryEdges ?_ ⟨none,_⟩ (boundaries _ _ nonzero)
  · intro j; fin_cases j <;> first | exact outX | exact outY
  · intro j; fin_cases j <;> simp [v0,v1,zero]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [v0,v1,boundaryEdges,xy,xy.symm]

/-- Every vertex in the component of a pentagon, house, or gem is on that core
or has a neighbor on it whenever the host excludes P₅ as a pivot-minor. -/
theorem dominates_component (S : Core G) (hn : ¬ HasPathPivotMinor G 5) {x : Fin n}
    (reach : G.Reachable (S.vertex 0) x) : S.onCore x ∨ ∃ i, G.Adj x (S.vertex i) := by
  have localBound : S.onCore x ∨ S.mask x ≠ 0 := by
    rw [SimpleGraph.reachable_iff_reflTransGen] at reach
    induction reach with
    | refl => exact Or.inl ⟨0,rfl⟩
    | tail _ step ih => exact closed_at_edge S hn ih step
  rcases localBound with h | h
  · exact Or.inl h
  · right
    have nonempty : ∀ w : Fin 32, w ≠ 0 → ∃ i : Fin 5, bit w i = true := by decide
    obtain ⟨i,hi⟩ := nonempty _ h
    exact ⟨i,(S.mask_spec x i).mpr hi⟩

/-- The nonzero neighborhood masks retained on each of the three cores. -/
def profile : Shape → Fin 11 → Fin 32
  | .pentagon => ![7,14,15,19,23,25,27,28,29,30,31]
  | .house => ![12,13,14,19,22,23,25,27,28,29,30]
  | .gem => ![3,9,11,12,13,19,23,25,28,30,31]

private def singleCert (s : Shape) (w : Fin 32) : Trace 6 :=
  match s,w.val with
  | .pentagon,1 => ⟨none, ⟨none, ![2,3,4,0,5]⟩⟩
  | .pentagon,2 => ⟨none, ⟨none, ![3,4,0,1,5]⟩⟩
  | .pentagon,3 => ⟨none, ⟨none, ![2,3,4,0,5]⟩⟩
  | .pentagon,4 => ⟨none, ⟨none, ![0,4,3,2,5]⟩⟩
  | .pentagon,5 => ⟨none, ⟨some (0,1), ![3,2,0,1,5]⟩⟩
  | .pentagon,6 => ⟨none, ⟨none, ![0,4,3,2,5]⟩⟩
  | .pentagon,8 => ⟨none, ⟨none, ![0,1,2,3,5]⟩⟩
  | .pentagon,9 => ⟨none, ⟨some (0,4), ![2,3,0,4,5]⟩⟩
  | .pentagon,10 => ⟨none, ⟨some (1,2), ![4,3,1,2,5]⟩⟩
  | .pentagon,11 => ⟨none, ⟨some (0,4), ![2,3,0,4,5]⟩⟩
  | .pentagon,12 => ⟨none, ⟨none, ![1,0,4,3,5]⟩⟩
  | .pentagon,13 => ⟨none, ⟨some (1,2), ![4,0,2,1,5]⟩⟩
  | .pentagon,16 => ⟨none, ⟨none, ![1,2,3,4,5]⟩⟩
  | .pentagon,17 => ⟨none, ⟨none, ![1,2,3,4,5]⟩⟩
  | .pentagon,18 => ⟨none, ⟨some (0,1), ![3,4,1,0,5]⟩⟩
  | .pentagon,20 => ⟨none, ⟨some (2,3), ![0,4,2,3,5]⟩⟩
  | .pentagon,21 => ⟨none, ⟨some (0,1), ![3,2,0,1,5]⟩⟩
  | .pentagon,22 => ⟨none, ⟨some (0,1), ![3,4,1,0,5]⟩⟩
  | .pentagon,24 => ⟨none, ⟨none, ![0,1,2,3,5]⟩⟩
  | .pentagon,26 => ⟨none, ⟨some (0,4), ![2,1,4,0,5]⟩⟩
  | .house,1 => ⟨none, ⟨some (1,2), ![1,3,4,0,5]⟩⟩
  | .house,2 => ⟨none, ⟨some (0,3), ![0,2,4,1,5]⟩⟩
  | .house,3 => ⟨some (0,1), ⟨some (2,4), ![1,3,0,4,5]⟩⟩
  | .house,4 => ⟨none, ⟨none, ![4,0,3,2,5]⟩⟩
  | .house,5 => ⟨none, ⟨some (2,3), ![0,4,1,3,5]⟩⟩
  | .house,6 => ⟨none, ⟨none, ![4,0,3,2,5]⟩⟩
  | .house,7 => ⟨none, ⟨some (0,3), ![0,2,4,1,5]⟩⟩
  | .house,8 => ⟨none, ⟨none, ![4,1,2,3,5]⟩⟩
  | .house,9 => ⟨none, ⟨none, ![4,1,2,3,5]⟩⟩
  | .house,10 => ⟨none, ⟨some (2,3), ![1,4,0,2,5]⟩⟩
  | .house,11 => ⟨none, ⟨some (1,2), ![1,3,4,0,5]⟩⟩
  | .house,15 => ⟨none, ⟨some (2,3), ![0,4,1,3,5]⟩⟩
  | .house,16 => ⟨none, ⟨none, ![2,3,0,4,5]⟩⟩
  | .house,17 => ⟨none, ⟨none, ![3,2,1,4,5]⟩⟩
  | .house,18 => ⟨none, ⟨none, ![2,3,0,4,5]⟩⟩
  | .house,20 => ⟨none, ⟨some (0,1), ![3,1,0,2,5]⟩⟩
  | .house,21 => ⟨none, ⟨some (1,2), ![0,4,3,1,5]⟩⟩
  | .house,24 => ⟨none, ⟨some (0,1), ![2,0,1,3,5]⟩⟩
  | .house,26 => ⟨none, ⟨some (0,3), ![1,4,2,0,5]⟩⟩
  | .house,31 => ⟨none, ⟨some (0,3), ![1,4,2,0,5]⟩⟩
  | .gem,1 => ⟨none, ⟨none, ![3,2,1,0,5]⟩⟩
  | .gem,2 => ⟨none, ⟨some (2,3), ![2,4,0,1,5]⟩⟩
  | .gem,4 => ⟨none, ⟨some (0,1), ![1,4,3,2,5]⟩⟩
  | .gem,5 => ⟨none, ⟨some (0,1), ![3,2,0,1,5]⟩⟩
  | .gem,6 => ⟨some (0,1), ⟨some (2,3), ![1,4,2,3,5]⟩⟩
  | .gem,7 => ⟨none, ⟨some (0,1), ![2,3,4,1,5]⟩⟩
  | .gem,8 => ⟨none, ⟨none, ![0,1,2,3,5]⟩⟩
  | .gem,10 => ⟨none, ⟨some (1,2), ![0,3,1,4,5]⟩⟩
  | .gem,14 => ⟨none, ⟨some (2,3), ![1,0,4,2,5]⟩⟩
  | .gem,15 => ⟨none, ⟨some (0,4), ![2,3,1,4,5]⟩⟩
  | .gem,16 => ⟨none, ⟨some (1,2), ![0,3,1,4,5]⟩⟩
  | .gem,17 => ⟨none, ⟨none, ![3,2,1,0,5]⟩⟩
  | .gem,18 => ⟨some (0,1), ⟨some (2,3), ![2,4,1,0,5]⟩⟩
  | .gem,20 => ⟨some (0,1), ⟨some (2,3), ![1,4,2,3,5]⟩⟩
  | .gem,21 => ⟨none, ⟨some (0,1), ![2,3,4,1,5]⟩⟩
  | .gem,22 => ⟨none, ⟨some (0,1), ![1,4,3,2,5]⟩⟩
  | .gem,24 => ⟨none, ⟨none, ![0,1,2,3,5]⟩⟩
  | .gem,26 => ⟨none, ⟨some (2,3), ![0,1,3,2,5]⟩⟩
  | .gem,27 => ⟨none, ⟨some (1,2), ![4,1,3,0,5]⟩⟩
  | .gem,29 => ⟨none, ⟨some (0,4), ![2,3,1,4,5]⟩⟩
  | _,_ => ⟨none, ⟨none, ![0,1,2,3,4]⟩⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem singles (s : Shape) : ∀ w : Fin 32, w = 0 ∨
    (∃ i : Fin 11, w = profile s i) ∨ (singleCert s w).check (sample s ![w] (fun _ _ => false)) := by
  cases s <;> decide

/-- All outside vertices in the component have one of eleven explicit profiles. -/
theorem attachment_profile (S : Core G) (hn : ¬ HasPathPivotMinor G 5) {x : Fin n}
    (reach : G.Reachable (S.vertex 0) x) (apart : ¬ S.onCore x) :
    ∃ a : Fin 11, S.mask x = profile S.shape a := by
  obtain ⟨i,hi⟩ := (dominates_component S hn reach).resolve_left apart
  have ne : S.mask x ≠ 0 := by
    intro h
    have e := (S.mask_spec x i).mp hi
    rw [h] at e
    fin_cases i <;> contradiction
  rcases (singles S.shape (S.mask x)).resolve_left ne with good | bad
  · exact good
  · let v : Fin 1 ↪ Fin n := ⟨fun _ => x, fun _ _ _ => Subsingleton.elim _ _⟩
    exact (forbidden S hn v (fun _ => apart) ![S.mask x] (fun j => by fin_cases j; rfl)
      (fun _ _ => false) (fun _ _ => by change G.Adj x x ↔ false = true; simp)
      _ bad).elim

-- A zero entry retains a possible independent pair. Every nonzero entry
-- selects a checked pivot certificate for the induced seven-vertex sample.
private def pairCode : Shape → Fin 11 → Fin 11 → Fin 59
  | .pentagon, a, b =>
    ![![7,25,3,23,7,0,0,0,0,0,3],
      ![26,15,15,0,0,0,0,19,0,14,14],
      ![2,15,1,0,2,0,0,0,0,14,1],
      ![24,0,0,27,5,17,17,0,0,0,5],
      ![7,0,3,4,7,0,4,0,0,0,3],
      ![0,0,0,16,0,6,6,21,12,0,12],
      ![0,0,0,16,5,6,6,0,12,0,5],
      ![0,20,0,0,0,22,0,10,9,10,9],
      ![0,0,0,0,0,11,11,8,1,8,18],
      ![0,13,13,0,0,0,0,10,9,10,9],
      ![2,13,1,4,2,11,4,8,18,8,1]] a b
  | .house, a, b =>
    ![![33,26,33,0,30,0,32,0,30,32,30],
      ![25,44,25,0,0,0,32,0,32,32,0],
      ![33,26,33,0,30,0,0,0,30,0,30],
      ![0,0,0,47,37,37,35,35,43,0,0],
      ![29,0,29,36,10,40,0,0,10,0,10],
      ![0,0,0,36,41,45,0,0,0,0,41],
      ![31,31,0,34,0,0,28,38,28,28,0],
      ![0,0,0,34,0,0,39,46,0,39,0],
      ![29,31,29,42,10,0,28,0,10,28,10],
      ![31,31,0,0,0,0,28,38,28,28,0],
      ![29,0,29,0,10,40,0,0,10,0,10]] a b
  | .gem, a, b =>
    ![![48,17,17,50,52,48,24,17,0,0,0],
      ![16,6,6,21,11,16,0,6,21,0,0],
      ![16,6,6,50,11,16,0,6,0,0,0],
      ![51,22,51,49,22,0,0,22,49,20,0],
      ![53,12,12,21,1,0,0,55,21,0,0],
      ![48,17,17,0,0,48,24,17,0,0,0],
      ![23,0,0,0,0,23,27,0,0,0,3],
      ![16,6,6,21,54,16,0,6,21,0,11],
      ![0,22,0,49,22,0,0,22,49,20,0],
      ![0,0,0,19,0,0,0,0,19,58,56],
      ![0,0,0,0,0,0,2,12,0,57,1]] a b

private def pairCert : Fin 59 → Trace 7 :=
  ![⟨none, ⟨none, ![0,1,2,3,4]⟩⟩,
    ⟨none, ⟨some (0,5), ![2,3,1,5,6]⟩⟩,
    ⟨none, ⟨some (0,1), ![2,3,5,1,6]⟩⟩,
    ⟨none, ⟨some (0,1), ![2,3,6,1,5]⟩⟩,
    ⟨none, ⟨some (0,4), ![1,2,5,0,6]⟩⟩,
    ⟨none, ⟨some (0,4), ![1,2,6,0,5]⟩⟩,
    ⟨none, ⟨some (0,5), ![2,3,0,5,6]⟩⟩,
    ⟨none, ⟨some (0,5), ![3,2,0,5,6]⟩⟩,
    ⟨none, ⟨some (2,3), ![4,0,5,3,6]⟩⟩,
    ⟨none, ⟨some (2,3), ![4,0,6,3,5]⟩⟩,
    ⟨none, ⟨some (2,5), ![0,4,2,5,6]⟩⟩,
    ⟨none, ⟨some (0,4), ![3,2,5,4,6]⟩⟩,
    ⟨none, ⟨some (0,4), ![3,2,6,4,5]⟩⟩,
    ⟨none, ⟨some (1,2), ![3,4,5,2,6]⟩⟩,
    ⟨none, ⟨some (1,2), ![3,4,6,2,5]⟩⟩,
    ⟨none, ⟨some (1,5), ![4,3,1,5,6]⟩⟩,
    ⟨none, ⟨none, ![2,3,5,0,6]⟩⟩,
    ⟨none, ⟨none, ![2,3,6,0,5]⟩⟩,
    ⟨none, ⟨some (0,5), ![3,2,4,5,6]⟩⟩,
    ⟨none, ⟨none, ![0,1,5,3,6]⟩⟩,
    ⟨none, ⟨none, ![0,1,6,3,5]⟩⟩,
    ⟨none, ⟨none, ![1,0,5,3,6]⟩⟩,
    ⟨none, ⟨none, ![1,0,6,3,5]⟩⟩,
    ⟨none, ⟨none, ![3,2,5,0,6]⟩⟩,
    ⟨none, ⟨none, ![3,2,6,0,5]⟩⟩,
    ⟨none, ⟨none, ![4,0,5,2,6]⟩⟩,
    ⟨none, ⟨none, ![4,0,6,2,5]⟩⟩,
    ⟨none, ⟨some (0,5), ![2,3,4,5,6]⟩⟩,
    ⟨none, ⟨some (3,5), ![1,4,3,5,6]⟩⟩,
    ⟨none, ⟨none, ![0,4,5,2,6]⟩⟩,
    ⟨none, ⟨none, ![0,4,6,2,5]⟩⟩,
    ⟨none, ⟨none, ![1,4,5,3,6]⟩⟩,
    ⟨none, ⟨none, ![1,4,6,3,5]⟩⟩,
    ⟨none, ⟨some (2,5), ![4,0,3,5,6]⟩⟩,
    ⟨none, ⟨none, ![2,3,5,4,6]⟩⟩,
    ⟨none, ⟨none, ![2,3,6,4,5]⟩⟩,
    ⟨none, ⟨none, ![3,2,5,4,6]⟩⟩,
    ⟨none, ⟨none, ![3,2,6,4,5]⟩⟩,
    ⟨none, ⟨some (0,3), ![4,1,5,0,6]⟩⟩,
    ⟨none, ⟨some (0,3), ![4,1,6,0,5]⟩⟩,
    ⟨none, ⟨some (1,2), ![4,0,5,1,6]⟩⟩,
    ⟨none, ⟨some (1,2), ![4,0,6,1,5]⟩⟩,
    ⟨some (0,1), ⟨some (2,4), ![3,1,5,4,6]⟩⟩,
    ⟨some (0,1), ⟨some (2,4), ![3,1,6,4,5]⟩⟩,
    ⟨none, ⟨some (2,5), ![0,4,1,5,6]⟩⟩,
    ⟨none, ⟨some (2,5), ![0,4,3,5,6]⟩⟩,
    ⟨none, ⟨some (3,5), ![1,4,2,5,6]⟩⟩,
    ⟨none, ⟨some (4,5), ![2,3,0,5,6]⟩⟩,
    ⟨none, ⟨some (0,5), ![3,2,1,5,6]⟩⟩,
    ⟨none, ⟨some (3,5), ![0,1,2,5,6]⟩⟩,
    ⟨none, ⟨none, ![5,0,4,2,6]⟩⟩,
    ⟨none, ⟨none, ![5,2,4,0,6]⟩⟩,
    ⟨none, ⟨none, ![5,1,4,3,6]⟩⟩,
    ⟨none, ⟨none, ![5,3,4,1,6]⟩⟩,
    ⟨none, ⟨some (0,1), ![5,2,0,4,6]⟩⟩,
    ⟨none, ⟨some (0,1), ![5,4,0,2,6]⟩⟩,
    ⟨none, ⟨some (1,2), ![3,0,5,4,6]⟩⟩,
    ⟨none, ⟨some (1,2), ![3,0,6,4,5]⟩⟩,
    ⟨none, ⟨some (3,5), ![0,1,3,5,6]⟩⟩]

private def tripleCode (s : Shape) (a b c : Fin 11) : Fin 25 :=
  match s,a.val,b.val,c.val with
  | .pentagon,3,2,7 | .pentagon,3,8,1 | .pentagon,5,0,9
  | .pentagon,5,4,1 | .pentagon,5,4,9 | .pentagon,6,0,7
  | .pentagon,6,0,9 | .pentagon,6,2,7 => 1
  | .pentagon,3,1,8 | .pentagon,3,7,2 | .pentagon,5,1,4
  | .pentagon,5,9,0 | .pentagon,5,9,4 | .pentagon,6,7,0
  | .pentagon,6,7,2 | .pentagon,6,9,0 => 2
  | .pentagon,0,6,7 | .pentagon,0,9,5 | .pentagon,1,3,8
  | .pentagon,1,4,5 | .pentagon,1,4,8 | .pentagon,2,3,7
  | .pentagon,2,3,8 | .pentagon,2,6,7 => 3
  | .pentagon,0,5,9 | .pentagon,0,7,6 | .pentagon,1,5,4
  | .pentagon,1,8,3 | .pentagon,1,8,4 | .pentagon,2,7,3
  | .pentagon,2,7,6 | .pentagon,2,8,3 => 4
  | .pentagon,7,0,6 | .pentagon,7,2,3 | .pentagon,7,2,6
  | .pentagon,9,0,5 | .pentagon,9,0,6 | .pentagon,9,4,5 => 5
  | .pentagon,7,3,2 | .pentagon,7,6,0 | .pentagon,7,6,2
  | .pentagon,9,5,0 | .pentagon,9,5,4 | .pentagon,9,6,0 => 6
  | .pentagon,0,6,9 | .pentagon,4,5,1 | .pentagon,4,5,9
  | .pentagon,4,8,1 => 7
  | .pentagon,0,9,6 | .pentagon,4,1,5 | .pentagon,4,1,8
  | .pentagon,4,9,5 => 8
  | .pentagon,8,1,3 | .pentagon,8,1,4 | .pentagon,8,2,3 => 9
  | .pentagon,8,3,1 | .pentagon,8,3,2 | .pentagon,8,4,1 => 10
  | .pentagon,3,2,8 => 11
  | .pentagon,3,8,2 => 12
  | .house,3,1,10 | .house,3,9,2 | .house,3,9,10
  | .house,6,5,2 | .house,7,1,4 | .house,7,1,10
  | .house,7,5,0 | .house,7,5,2 | .house,7,5,8 => 1
  | .house,3,2,9 | .house,3,10,1 | .house,3,10,9
  | .house,6,2,5 | .house,7,0,5 | .house,7,2,5
  | .house,7,4,1 | .house,7,8,5 | .house,7,10,1 => 2
  | .house,0,5,7 | .house,2,5,6 | .house,2,5,7
  | .house,2,9,3 | .house,4,1,7 | .house,8,5,7
  | .house,10,1,3 | .house,10,1,7 | .house,10,9,3 => 5
  | .house,0,7,5 | .house,2,3,9 | .house,2,6,5
  | .house,2,7,5 | .house,4,7,1 | .house,8,7,5
  | .house,10,3,1 | .house,10,3,9 | .house,10,7,1 => 6
  | .house,1,7,4 | .house,1,7,5 | .house,1,10,3
  | .house,9,2,3 | .house,9,2,5 | .house,9,10,3 => 9
  | .house,1,3,10 | .house,1,4,7 | .house,1,5,7
  | .house,9,3,2 | .house,9,3,10 | .house,9,5,2 => 10
  | .house,5,2,6 | .house,5,2,9 | .house,5,7,0
  | .house,5,7,1 | .house,5,7,8 => 11
  | .house,5,0,7 | .house,5,1,7 | .house,5,6,2
  | .house,5,8,7 | .house,5,9,2 => 12
  | .house,1,10,7 => 13
  | .house,1,7,10 => 14
  | .house,2,9,5 => 15
  | .house,2,5,9 => 16
  | .house,7,5,1 => 17
  | .house,5,7,2 => 18
  | .house,7,1,5 => 19
  | .house,5,2,7 => 20
  | .gem,0,10,8 | .gem,1,6,9 | .gem,2,6,8
  | .gem,2,6,9 | .gem,2,10,8 | .gem,5,4,9
  | .gem,5,10,3 | .gem,5,10,8 | .gem,7,6,9 => 1
  | .gem,0,8,10 | .gem,1,9,6 | .gem,2,8,6
  | .gem,2,8,10 | .gem,2,9,6 | .gem,5,3,10
  | .gem,5,8,10 | .gem,5,9,4 | .gem,7,9,6 => 2
  | .gem,3,10,5 | .gem,8,6,2 | .gem,8,10,0
  | .gem,8,10,2 | .gem,8,10,5 | .gem,9,4,5
  | .gem,9,6,1 | .gem,9,6,2 | .gem,9,6,7 => 5
  | .gem,3,5,10 | .gem,8,0,10 | .gem,8,2,6
  | .gem,8,2,10 | .gem,8,5,10 | .gem,9,1,6
  | .gem,9,2,6 | .gem,9,5,4 | .gem,9,7,6 => 6
  | .gem,4,9,6 | .gem,4,10,5 => 9
  | .gem,4,5,10 | .gem,4,6,9 => 10
  | .gem,5,10,4 | .gem,6,9,4 => 11
  | .gem,5,4,10 | .gem,6,4,9 => 12
  | .gem,4,5,9 | .gem,6,1,9 | .gem,6,2,8
  | .gem,6,2,9 | .gem,6,7,9 | .gem,10,0,8
  | .gem,10,2,8 | .gem,10,5,3 | .gem,10,5,8 => 21
  | .gem,4,9,5 | .gem,6,8,2 | .gem,6,9,1
  | .gem,6,9,2 | .gem,6,9,7 | .gem,10,3,5
  | .gem,10,8,0 | .gem,10,8,2 | .gem,10,8,5 => 22
  | .gem,9,6,4 | .gem,10,5,4 => 23
  | .gem,9,4,6 | .gem,10,4,5 => 24
  | _,_,_,_ => 0

private def tripleCert : Fin 25 → Trace 8 :=
  ![⟨none, ⟨none, ![0,1,2,3,4]⟩⟩,
    ⟨none, ⟨none, ![5,0,6,2,7]⟩⟩,
    ⟨none, ⟨none, ![5,0,7,2,6]⟩⟩,
    ⟨none, ⟨none, ![5,1,6,4,7]⟩⟩,
    ⟨none, ⟨none, ![5,1,7,4,6]⟩⟩,
    ⟨none, ⟨none, ![5,2,6,0,7]⟩⟩,
    ⟨none, ⟨none, ![5,2,7,0,6]⟩⟩,
    ⟨none, ⟨none, ![5,0,6,3,7]⟩⟩,
    ⟨none, ⟨none, ![5,0,7,3,6]⟩⟩,
    ⟨none, ⟨none, ![5,3,6,1,7]⟩⟩,
    ⟨none, ⟨none, ![5,3,7,1,6]⟩⟩,
    ⟨none, ⟨none, ![5,1,6,3,7]⟩⟩,
    ⟨none, ⟨none, ![5,1,7,3,6]⟩⟩,
    ⟨none, ⟨none, ![5,2,6,4,7]⟩⟩,
    ⟨none, ⟨none, ![5,2,7,4,6]⟩⟩,
    ⟨none, ⟨none, ![5,3,6,4,7]⟩⟩,
    ⟨none, ⟨none, ![5,3,7,4,6]⟩⟩,
    ⟨none, ⟨none, ![5,4,6,2,7]⟩⟩,
    ⟨none, ⟨none, ![5,4,6,3,7]⟩⟩,
    ⟨none, ⟨none, ![5,4,7,2,6]⟩⟩,
    ⟨none, ⟨none, ![5,4,7,3,6]⟩⟩,
    ⟨none, ⟨none, ![6,0,5,2,7]⟩⟩,
    ⟨none, ⟨none, ![6,2,5,0,7]⟩⟩,
    ⟨none, ⟨none, ![6,1,5,3,7]⟩⟩,
    ⟨none, ⟨none, ![6,3,5,1,7]⟩⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem pairs (s : Shape) : ∀ a b : Fin 11, pairCode s a b ≠ 0 →
    (pairCert (pairCode s a b)).check (sample s ![profile s a,profile s b] (fun _ _ => false)) := by
  cases s <;> decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem triples (s : Shape) : ∀ a b c : Fin 11,
    pairCode s a b = 0 → pairCode s a c = 0 → pairCode s b c = 0 →
    (tripleCert (tripleCode s a b c)).check
      (sample s ![profile s a,profile s b,profile s c] (fun _ _ => false)) := by
  cases s <;> decide

private theorem compatible (S : Core G) (hn : ¬ HasPathPivotMinor G 5) {x y : Fin n}
    (dx : ¬ S.onCore x) (dy : ¬ S.onCore y) (ne : x ≠ y) (none : ¬ G.Adj x y)
    {a b : Fin 11} (ha : S.mask x = profile S.shape a) (hb : S.mask y = profile S.shape b) :
    pairCode S.shape a b = 0 := by
  by_contra nonzero
  let v : Fin 2 ↪ Fin n := ⟨![x,y], by
    intro i j h; fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]⟩
  have v0 : v 0 = x := rfl
  have v1 : v 1 = y := rfl
  refine forbidden S hn v ?_ _ ?_ _ ?_ _ (pairs _ _ _ nonzero)
  · intro j; fin_cases j <;> first | exact dx | exact dy
  · intro j; fin_cases j <;> first | exact ha | exact hb
  · intro i j; fin_cases i <;> fin_cases j <;> simp [v0,v1,none,G.adj_comm y x]

private theorem no_three_outside (S : Core G) (hn : ¬ HasPathPivotMinor G 5)
    {x y z : Fin n} (dx : ¬ S.onCore x) (dy : ¬ S.onCore y) (dz : ¬ S.onCore z)
    (nxy : x ≠ y) (nxz : x ≠ z) (nyz : y ≠ z)
    (xy : ¬ G.Adj x y) (xz : ¬ G.Adj x z) (yz : ¬ G.Adj y z)
    {a b c : Fin 11} (ha : S.mask x = profile S.shape a)
    (hb : S.mask y = profile S.shape b) (hc : S.mask z = profile S.shape c) : False := by
  let v : Fin 3 ↪ Fin n := ⟨![x,y,z], by
    intro i j h; fin_cases i <;> fin_cases j <;> simp_all⟩
  have v0 : v 0 = x := rfl
  have v1 : v 1 = y := rfl
  have v2 : v 2 = z := rfl
  have ab := compatible S hn dx dy nxy xy ha hb
  have ac := compatible S hn dx dz nxz xz ha hc
  have bc := compatible S hn dy dz nyz yz hb hc
  refine forbidden S hn v ?_ _ ?_ _ ?_ _ (triples _ _ _ _ ab ac bc)
  · intro j; fin_cases j <;> first | exact dx | exact dy | exact dz
  · intro j; fin_cases j <;> first | exact ha | exact hb | exact hc
  · intro i j; fin_cases i <;> fin_cases j <;>
      simp [v0,v1,v2,xy,xz,yz,G.adj_comm y x,G.adj_comm z x,G.adj_comm z y]

private theorem inside_three (s : Shape) : ∀ i j k : Fin 5, i ≠ j → i ≠ k → j ≠ k →
    bit (row s i) j = true ∨ bit (row s i) k = true ∨ bit (row s j) k = true := by
  cases s <;> decide

private theorem inside_two (s : Shape) : ∀ i j : Fin 5, ∀ a : Fin 11, i ≠ j →
    bit (row s i) j = true ∨ bit (profile s a) i = true ∨ bit (profile s a) j = true := by
  cases s <;> decide

private theorem inside_one (s : Shape) : ∀ a b : Fin 11, pairCode s a b = 0 →
    ∀ i : Fin 5, bit (profile s a) i = true ∨ bit (profile s b) i = true := by
  cases s <;> decide

/-- The component of an induced pentagon, house, or gem in a P₅-pivot-minor-free
graph has independence number at most two. The three selected vertices may
overlap the core in any way. -/
theorem component_has_no_independent_triple (S : Core G) (hn : ¬ HasPathPivotMinor G 5)
    (v : Fin 3 ↪ Fin n) (reach : ∀ i, G.Reachable (S.vertex 0) (v i)) :
    ∃ i j : Fin 3, G.Adj (v i) (v j) := by
  classical
  by_contra! ind
  have inside {i j : Fin 3} {p q : Fin 5} (hp : S.vertex p = v i) (hq : S.vertex q = v j) :
      ¬ bit (row S.shape p) q = true := by
    intro e
    exact ind i j (hp ▸ hq ▸ (S.core p q).mpr e)
  have cross {i j : Fin 3} {p : Fin 5} {a : Fin 11}
      (hp : S.vertex p = v i) (h : S.mask (v j) = profile S.shape a) :
      ¬ bit (profile S.shape a) p = true := by
    intro e
    rw [← h] at e
    exact ind j i (hp ▸ (S.mask_spec _ _).mpr e)
  have diff {i j : Fin 3} {p q : Fin 5} (ij : i ≠ j) (hp : S.vertex p = v i)
      (hq : S.vertex q = v j) : p ≠ q := by
    rintro rfl
    exact ij (v.injective (hp.symm.trans hq))
  have inThree {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
      (hi : S.onCore (v i)) (hj : S.onCore (v j)) (hk : S.onCore (v k)) : False := by
    obtain ⟨p,hp⟩ := hi
    obtain ⟨q,hq⟩ := hj
    obtain ⟨r,hr⟩ := hk
    rcases inside_three _ _ _ _ (diff ij hp hq) (diff ik hp hr) (diff jk hq hr) with e | e | e
    · exact inside hp hq e
    · exact inside hp hr e
    · exact inside hq hr e
  have inTwo {i j k : Fin 3} (ij : i ≠ j)
      (hi : S.onCore (v i)) (hj : S.onCore (v j)) (hk : ¬ S.onCore (v k)) : False := by
    obtain ⟨p,hp⟩ := hi
    obtain ⟨q,hq⟩ := hj
    obtain ⟨a,ha⟩ := attachment_profile S hn (reach k) hk
    rcases inside_two S.shape _ _ a (diff ij hp hq) with e | e | e
    · exact inside hp hq e
    · exact cross hp ha e
    · exact cross hq ha e
  have inOne {i j k : Fin 3} (jk : j ≠ k)
      (hi : S.onCore (v i)) (hj : ¬ S.onCore (v j)) (hk : ¬ S.onCore (v k)) : False := by
    obtain ⟨p,hp⟩ := hi
    obtain ⟨a,ha⟩ := attachment_profile S hn (reach j) hj
    obtain ⟨b,hb⟩ := attachment_profile S hn (reach k) hk
    have allowed := compatible S hn hj hk (v.injective.ne jk) (ind _ _) ha hb
    rcases inside_one _ _ _ allowed p with e | e
    · exact cross hp ha e
    · exact cross hp hb e
  by_cases h0 : S.onCore (v 0) <;> by_cases h1 : S.onCore (v 1) <;> by_cases h2 : S.onCore (v 2)
  · exact inThree (by decide) (by decide) (by decide) h0 h1 h2
  · exact inTwo (by decide) h0 h1 h2
  · exact inTwo (by decide) h0 h2 h1
  · exact inOne (by decide) h0 h1 h2
  · exact inTwo (by decide) h1 h2 h0
  · exact inOne (by decide) h1 h0 h2
  · exact inOne (by decide) h2 h0 h1
  · obtain ⟨a,ha⟩ := attachment_profile S hn (reach 0) h0
    obtain ⟨b,hb⟩ := attachment_profile S hn (reach 1) h1
    obtain ⟨c,hc⟩ := attachment_profile S hn (reach 2) h2
    exact no_three_outside S hn h0 h1 h2 (v.injective.ne (by decide)) (v.injective.ne (by decide))
      (v.injective.ne (by decide)) (ind _ _) (ind _ _) (ind _ _) ha hb hc

/-- The triangle-free hypothesis for the complement in the connected core branch. -/
theorem complement_triangle_free (S : Core G) (hn : ¬ HasPathPivotMinor G 5)
    (connected : G.Connected) : Gᶜ.CliqueFree 3 := by
  by_contra bad
  let f := SimpleGraph.topEmbeddingOfNotCliqueFree bad
  obtain ⟨i,j,h⟩ := component_has_no_independent_triple S hn f.toEmbedding
    (fun i => connected _ (f i))
  have ne : i ≠ j := fun eq => h.ne (congrArg f eq)
  have both := f.map_adj_iff.mpr (show (SimpleGraph.completeGraph (Fin 3)).Adj i j from ne)
  exact (G.compl_adj _ _).mp both |>.2 h


end Core
end ObstructionCores

namespace LayoutOperations

open Matrix OMA.S_arxiv_2008_00561

/-- Linear rank-width bounded by w, in the coordinates of the catalog target. -/
def WidthAtMost {n : ℕ} (G : SimpleGraph (Fin n)) (w : ℕ) : Prop :=
  ∃ order : Equiv.Perm (Fin n), ∀ k ≤ n, cutRank G order k ≤ w

private def wordCut {n q : ℕ} (color : Fin n → Fin q) (decode : Fin q → Fin q → Bool) (k : ℕ) :
    Matrix (Fin n) (Fin n) (ZMod 2) := Matrix.of fun i j =>
      if i.val < k ∧ k ≤ j.val ∧ decode (color i) (color j) then 1 else 0

private theorem wordCut_rank {n q : ℕ} (color : Fin n → Fin q) (decode : Fin q → Fin q → Bool) (k : ℕ) :
    (wordCut color decode k).rank ≤ q := by
  let L : Matrix (Fin n) (Fin q) (ZMod 2) := Matrix.of fun i c =>
    if i.val < k ∧ color i = c then 1 else 0
  let R : Matrix (Fin q) (Fin n) (ZMod 2) := Matrix.of fun c j =>
    if k ≤ j.val ∧ decode c (color j) then 1 else 0
  have eq : wordCut color decode k = L*R := by
    ext i j
    rw [Matrix.mul_apply]
    by_cases hi : i.val < k <;> by_cases hj : k ≤ j.val
    all_goals try solve | simp [wordCut,L,R,hi,hj]
    rw [Finset.sum_eq_single (color i)]
    · simp [wordCut,L,R,hi,hj]
    · intro c _ ne
      simp [L,Ne.symm ne]
    · simp
  rw [eq]
  exact (rank_mul_le_left L R).trans L.rank_le_width

/-- A graph given by a word on q letters has linear rank-width at most q,
since each prefix cut factors through the colors of the vertices on its left. -/
theorem width_of_word {n q : ℕ} (G : SimpleGraph (Fin n)) (order : Equiv.Perm (Fin n))
    (color : Fin n → Fin q) (decode : Fin q → Fin q → Bool)
    (adj : ∀ i j, i < j → (G.Adj (order i) (order j) ↔ decode (color (order i)) (color (order j)))) :
    WidthAtMost G q := by
  classical
  refine ⟨order,fun k _ => ?_⟩
  unfold cutRank
  convert wordCut_rank (color ∘ order) decode k using 2
  ext i j
  by_cases hi : i.val < k <;> by_cases hj : k ≤ j.val
  all_goals try solve | simp [wordCut,hi,hj]
  simp [wordCut,hi,hj,adj i j (by omega)]

/-- Toggling adjacency according to q vertex colors increases the width of
any given layout by at most q. This allows unboundedly many connected pieces. -/
theorem width_of_flips {n q w : ℕ} (G H : SimpleGraph (Fin n))
    (color : Fin n → Fin q) (flip : Fin q → Fin q → Bool)
    (adj : ∀ x y, x ≠ y → (G.Adj x y ↔ if flip (color x) (color y) then ¬ H.Adj x y else H.Adj x y))
    (bound : WidthAtMost H w) : WidthAtMost G (w+q) := by
  classical
  obtain ⟨order,small⟩ := bound
  refine ⟨order,fun k hk => ?_⟩
  let M (K : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) (ZMod 2) := Matrix.of fun i j =>
    if i.val < k ∧ k ≤ j.val ∧ K.Adj (order i) (order j) then 1 else 0
  let F := wordCut (color ∘ order) flip k
  have eq : M G = M H + F := by
    ext i j
    by_cases hi : i.val < k <;> by_cases hj : k ≤ j.val
    all_goals try solve | simp [M,F,wordCut,hi,hj]
    have ne := order.injective.ne (show i ≠ j by intro e; subst j; omega)
    rw [show M G i j = (if G.Adj (order i) (order j) then 1 else 0) by simp [M,hi,hj],adj _ _ ne]
    cases h : flip (color (order i)) (color (order j)) <;> by_cases e : H.Adj (order i) (order j) <;>
      simp [M,F,wordCut,hi,hj,h,e]
    decide
  change (M G).rank ≤ _
  rw [eq]
  exact (PathCuts.rank_add_le (M H) F).trans (Nat.add_le_add (small k hk) (wordCut_rank ..))

/-- Combine word layouts on the color groups. When different groups have fixed
adjacencies, their orders may even be interleaved by local position. -/
theorem width_of_group_words {n q : ℕ} {β : Type*} (G : SimpleGraph (Fin n))
    (color : Fin n → Fin q) (group : Fin q → β) (decode : Fin q → Fin q → Bool)
    (between : ∀ x y, group (color x) ≠ group (color y) →
      (G.Adj x y ↔ decode (color x) (color y)))
    (within : ∀ (g : β) {m : ℕ} (f : Fin m ↪ Fin n), (∀ i, group (color (f i)) = g) →
      ∃ order : Equiv.Perm (Fin m), ∀ i j, i < j →
        (G.Adj (f (order i)) (f (order j)) ↔ decode (color (f (order i))) (color (f (order j))))) :
    WidthAtMost G q := by
  classical
  have local_order (g : β) : ∃ pos : Fin n → ℕ, ∀ x y, group (color x) = g →
      group (color y) = g → x ≠ y → pos x ≤ pos y → (G.Adj x y ↔ decode (color x) (color y)) := by
    let V := {v : Fin n // group (color v) = g}
    let e := Fintype.equivFin V
    let f := e.symm.toEmbedding.trans (Function.Embedding.subtype (fun v => group (color v) = g))
    obtain ⟨o,h⟩ := within g f (fun i => (e.symm i).property)
    let pos (v : Fin n) : ℕ := if hv : group (color v) = g then (o.symm (e ⟨v,hv⟩)).val else 0
    refine ⟨pos,fun x y hx hy ne le => ?_⟩
    let ix := o.symm (e ⟨x,hx⟩)
    let iy := o.symm (e ⟨y,hy⟩)
    have rep (v : Fin n) (hv : group (color v) = g) : f (o (o.symm (e ⟨v,hv⟩))) = v := by
      simp only [f,Equiv.apply_symm_apply,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,Equiv.symm_apply_apply]
      rfl
    have distinct : ix ≠ iy := fun eq => ne ((rep x hx).symm.trans ((congrArg (fun i => f (o i)) eq).trans (rep y hy)))
    have lt : ix < iy := lt_of_le_of_ne (by simpa [pos,hx,hy,ix,iy] using le) distinct
    simpa only [ix,iy,rep] using h ix iy lt
  choose pos ordered using local_order
  let score (v : Fin n) := pos (group (color v)) v
  let order := Tuple.sort score
  refine width_of_word G order color decode (fun i j ij => ?_)
  by_cases same : group (color (order i)) = group (color (order j))
  · apply ordered _ _ _ rfl same.symm (order.injective.ne ij.ne)
    have le : score (order i) ≤ score (order j) := Tuple.monotone_sort score ij.le
    simpa only [score,← same] using le
  · exact between _ _ same

/-- Complementing changes one cut matrix by the outer product of the
indicator vectors of its two sides. This works also for an empty side. -/
theorem cutRank_le_complement_add_one {n : ℕ} (G : SimpleGraph (Fin n))
    (order : Equiv.Perm (Fin n)) (k : ℕ) : cutRank G order k ≤ cutRank Gᶜ order k + 1 := by
  classical
  let X := PathCuts.prefixSet order k
  let u := fun x : Fin n => if x ∈ X then (1 : ZMod 2) else 0
  let v := fun y : Fin n => if y ∈ X then (0 : ZMod 2) else 1
  have factor : PathCuts.cutMat G X = PathCuts.cutMat Gᶜ X + vecMulVec u v := by
    ext x y
    by_cases hx : x ∈ X <;> by_cases hy : y ∈ X
    all_goals try solve | simp [PathCuts.cutMat,vecMulVec,u,v,hx,hy]
    have ne : x ≠ y := fun e => hy (e ▸ hx)
    by_cases h : G.Adj x y <;> simp [PathCuts.cutMat,vecMulVec,u,v,hx,hy,G.compl_adj,ne,h]
    decide
  rw [PathCuts.cutRank_eq_prefix, PathCuts.cutRank_eq_prefix]
  change (PathCuts.cutMat G X).rank ≤ (PathCuts.cutMat Gᶜ X).rank + 1
  rw [factor]
  exact (PathCuts.rank_add_le _ _).trans (Nat.add_le_add_left (rank_vecMulVec_le _ _) _)

theorem width_of_complement {n w : ℕ} {G : SimpleGraph (Fin n)}
    (known : WidthAtMost Gᶜ w) : WidthAtMost G (w+1) := by
  obtain ⟨order,h⟩ := known
  exact ⟨order,fun k hk => (cutRank_le_complement_add_one G order k).trans (Nat.add_le_add_right (h k hk) 1)⟩

private noncomputable def entries {n : ℕ} (G : SimpleGraph (Fin n)) (o : Equiv.Perm (Fin n))
    (k : ℕ) : Matrix (Fin n) (Fin n) (ZMod 2) := by
  classical
  exact Matrix.of fun i j => if i.val < k ∧ k ≤ j.val ∧ G.Adj (o i) (o j) then 1 else 0

private theorem left_block {a b : ℕ} (A : Matrix (Fin a) (Fin a) (ZMod 2)) :
    (fromBlocks A 0 0 (0 : Matrix (Fin b) (Fin b) (ZMod 2))).rank ≤ A.rank := by
  let P : Matrix (Fin a ⊕ Fin b) (Fin a) (ZMod 2) := fromRows 1 0
  let Q : Matrix (Fin a) (Fin a ⊕ Fin b) (ZMod 2) := fromCols 1 0
  have factor : fromBlocks A 0 0 (0 : Matrix (Fin b) (Fin b) (ZMod 2)) = (P*A)*Q := by
    dsimp only [P,Q]
    rw [fromRows_mul (1 : Matrix (Fin a) (Fin a) (ZMod 2)) 0 A,fromRows_mul_fromCols]
    simp
  rw [factor]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

private theorem right_block {a b : ℕ} (B : Matrix (Fin b) (Fin b) (ZMod 2)) :
    (fromBlocks (0 : Matrix (Fin a) (Fin a) (ZMod 2)) 0 0 B).rank ≤ B.rank := by
  let P : Matrix (Fin a ⊕ Fin b) (Fin b) (ZMod 2) := fromRows 0 1
  let Q : Matrix (Fin b) (Fin a ⊕ Fin b) (ZMod 2) := fromCols 0 1
  have factor : fromBlocks (0 : Matrix (Fin a) (Fin a) (ZMod 2)) 0 0 B = (P*B)*Q := by
    dsimp only [P,Q]
    rw [fromRows_mul (0 : Matrix (Fin a) (Fin b) (ZMod 2)) 1 B,fromRows_mul_fromCols]
    simp
  rw [factor]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

/-- Concatenate layouts of two anticomplete sets. At a prefix cut at most one
of the two diagonal blocks contributes to rank. -/
theorem concatenate {n a b w : ℕ} (G : SimpleGraph (Fin n))
    (e : Fin a ⊕ Fin b ≃ Fin n) (separate : ∀ i j, ¬ G.Adj (e (.inl i)) (e (.inr j)))
    (left : WidthAtMost (G.comap (Function.Embedding.inl.trans e.toEmbedding)) w)
    (right : WidthAtMost (G.comap (Function.Embedding.inr.trans e.toEmbedding)) w) : WidthAtMost G w := by
  classical
  have size : a+b = n := by simpa using Fintype.card_congr e
  subst n
  let L := G.comap (Function.Embedding.inl.trans e.toEmbedding)
  let R := G.comap (Function.Embedding.inr.trans e.toEmbedding)
  obtain ⟨ol,hl⟩ := left
  obtain ⟨or',hr⟩ := right
  let f : Fin a ⊕ Fin b ≃ Fin (a+b) := finSumFinEquiv
  let order := f.symm.trans ((ol.sumCongr or').trans e)
  refine ⟨order, fun k hk => ?_⟩
  let A := entries L ol k
  let B := entries R or' (k-a)
  let M := entries G order k
  change M.rank ≤ w
  have blocks : M.submatrix f f = fromBlocks A 0 0 B := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => simp [M,A,entries,L,f,order,Matrix.submatrix]; rfl
      | inr j => simp [M,entries,f,order,Matrix.submatrix,separate]
    | inr i =>
      cases j with
      | inl j =>
        have ne : ¬ G.Adj (e (.inr (or' i))) (e (.inl (ol j))) := fun h => separate _ _ h.symm
        simp [M,entries,f,order,Matrix.submatrix,ne]
      | inr j =>
        have p : a+i.val < k ↔ i.val < k-a := by omega
        have q : k ≤ a+j.val ↔ k-a ≤ j.val := by omega
        simp [M,B,entries,R,f,order,Matrix.submatrix,p,q]
  rw [← rank_submatrix M f f,blocks]
  by_cases side : k ≤ a
  · have zero : B = 0 := by
      ext i j
      simp [B,entries,Nat.sub_eq_zero_of_le side]
    rw [zero]
    exact (left_block A).trans (hl k side)
  · have zero : A = 0 := by
      ext i j
      have h : ¬ k ≤ j.val := by omega
      simp [A,entries,h]
    rw [zero]
    exact (right_block B).trans (hr (k-a) (by omega))

/-- A uniform width bound for the connected members of a hereditary class
extends to all its members with the same bound. -/
theorem of_hereditary_connected {w : ℕ} (P : ∀ {m : ℕ}, SimpleGraph (Fin m) → Prop)
    (closed : ∀ {a b : ℕ} {S : SimpleGraph (Fin a)} {T : SimpleGraph (Fin b)},
      (S ↪g T) → P T → P S)
    (known : ∀ {m : ℕ} (H : SimpleGraph (Fin m)), H.Connected → P H → WidthAtMost H w)
    {n : ℕ} (G : SimpleGraph (Fin n)) (hn : P G) : WidthAtMost G w := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases zero : n = 0
    · subst n
      refine ⟨Equiv.refl _,fun j _ => ?_⟩
      change (entries G _ j).rank ≤ w
      exact (entries G _ j).rank_le_width.trans (Nat.zero_le _)
    have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
    by_cases conn : G.Connected
    · exact known G conn hn
    have split : ∃ u v, ¬ G.Reachable u v := by
      by_contra! h
      exact conn ⟨h⟩
    obtain ⟨u,v,uv⟩ := split
    let X : Set (Fin n) := {x | G.Reachable u x}
    let Y := Xᶜ
    have hu : u ∈ X := SimpleGraph.Reachable.rfl
    have hv : v ∉ X := uv
    have lu : Fintype.card X < n := by
      simpa only [Fintype.card_fin] using (Fintype.card_subtype_lt (p := fun x => x ∈ X) hv)
    have rv : Fintype.card Y < n := by
      have uout : u ∉ Y := fun h => h hu
      simpa only [Fintype.card_fin] using (Fintype.card_subtype_lt (p := fun x => x ∈ Y) uout)
    let l := (Fintype.equivFin X).symm
    let r := (Fintype.equivFin Y).symm
    let e := (l.sumCongr r).trans (Equiv.Set.sumCompl X)
    apply concatenate G e
    · intro i j edge
      change G.Adj (l i).val (r j).val at edge
      exact (r j).property ((show G.Reachable u (l i).val from (l i).property).trans edge.reachable)
    · apply ih _ lu
      exact closed (SimpleGraph.Embedding.comap _ G) hn
    · apply ih _ rv
      exact closed (SimpleGraph.Embedding.comap _ G) hn

/-- A common width bound for connected Pₖ-pivot-minor-free graphs extends
to arbitrary finite graphs, including the empty graph, with the same bound. -/
theorem of_connected {k w : ℕ}
    (known : ∀ {m : ℕ} (H : SimpleGraph (Fin m)), H.Connected →
      ¬ HasPathPivotMinor H k → WidthAtMost H w)
    {n : ℕ} (G : SimpleGraph (Fin n)) (hn : ¬ HasPathPivotMinor G k) : WidthAtMost G w := by
  exact of_hereditary_connected (fun H => ¬ HasPathPivotMinor H k)
    (fun f h hp => h (PathCuts.hasPath_of_induced f hp)) known G hn


end LayoutOperations

namespace CographLayouts

open SimpleGraph OMA.S_arxiv_2008_00561 LayoutOperations

variable {V : Type*}

/-- Four consecutive vertices with exactly the edges of a path. The six edge
conditions already force distinct vertices. -/
def NoFour (G : SimpleGraph V) : Prop :=
  ∀ a b c d, G.Adj a b → G.Adj b c → G.Adj c d → ¬ G.Adj a c → ¬ G.Adj b d → ¬ G.Adj a d → False

theorem NoFour.of_embedding {U : Type*} {G : SimpleGraph V} {H : SimpleGraph U}
    (h : NoFour G) (f : H ↪g G) : NoFour H := by
  intro a b c d ab bc cd ac bd ad
  apply h (f a) (f b) (f c) (f d) <;> simpa only [f.map_adj_iff]

theorem NoFour.complement {G : SimpleGraph V} (h : NoFour G) : NoFour Gᶜ := by
  intro a b c d ab bc cd ac bd ad
  have nac : a ≠ c := fun eq => ad (eq ▸ cd)
  have nbd : b ≠ d := fun eq => ad (eq ▸ ab)
  have nad : a ≠ d := fun eq => bd (eq ▸ ab.symm)
  have edge {x y : V} (ne : x ≠ y) (miss : ¬ Gᶜ.Adj x y) : G.Adj x y := by
    by_contra absent
    exact miss ⟨ne,absent⟩
  exact h c a d b (edge nac ac).symm (edge nad ad) (edge nbd bd).symm cd.2 ab.2 (fun e => bc.2 e.symm)

theorem boundary {G : SimpleGraph V} {x y : V} (reach : G.Reachable x y)
    (P : V → Prop) (start : P x) (stop : ¬ P y) :
    ∃ a b, G.Reachable x a ∧ P a ∧ ¬ P b ∧ G.Adj a b := by
  rw [reachable_iff_reflTransGen] at reach
  induction reach with
  | refl => exact (stop start).elim
  | @tail a b prev edge ih =>
    by_cases pa : P a
    · exact ⟨a,b,(reachable_iff_reflTransGen ..).mpr prev,pa,stop,edge⟩
    · exact ih pa

private theorem missed_in_component (G : SimpleGraph V) (r : V) (conn : Gᶜ.Connected)
    (x : ({r}ᶜ : Set V)) : ∃ y : ({r}ᶜ : Set V), (G.induce {r}ᶜ)ᶜ.Reachable x y ∧ ¬ G.Adj r y := by
  let W : Set V := {r}ᶜ
  let K := (G.induce W)ᶜ
  let P (v : V) := ∃ hv : v ∈ W, K.Reachable x ⟨v,hv⟩
  have stop : ¬ P r := by simp [P,W]
  obtain ⟨a,b,_,⟨ha,ra⟩,nb,e⟩ := boundary (conn x.val r) P ⟨x.property,.rfl⟩ stop
  have br : b = r := by
    by_contra ne
    have hb : b ∈ W := ne
    have lift : K.Adj ⟨a,ha⟩ ⟨b,hb⟩ := ⟨fun eq => e.ne (congrArg Subtype.val eq),e.2⟩
    exact nb ⟨hb,ra.trans lift.reachable⟩
  subst b
  exact ⟨⟨a,ha⟩,ra,fun h => e.2 h.symm⟩

/-- Seinsche's decomposition: a connected nontrivial cograph has disconnected
complement. Delete a vertex preserving connectivity and follow a shortest
color change inside a component of the smaller complement. -/
theorem disconnected_complement {V : Type*} [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (h : NoFour G) (conn : G.Connected) : ¬ Gᶜ.Connected := by
  classical
  intro opp
  obtain ⟨r,connK⟩ := conn.exists_connected_induce_compl_singleton_of_finite_nontrivial
  let W : Set V := {r}ᶜ
  let K := G.induce W
  obtain ⟨v,rv⟩ := conn.preconnected.exists_adj_of_nontrivial r
  let x : W := ⟨v,rv.ne.symm⟩
  have rx : G.Adj r x := rv
  by_cases nt : Nontrivial W
  · have := nt
    let f : K ↪g G := Embedding.comap (.subtype W) G
    have dis := disconnected_complement (V := W) (G := K) (h.of_embedding f) connK
    obtain ⟨z,hz⟩ : ∃ z, ¬ Kᶜ.Reachable x z := by
      by_contra! all
      exact dis ((connected_iff_exists_forall_reachable _).mpr ⟨x,all⟩)
    obtain ⟨y,ry,my⟩ := missed_in_component G r opp x
    obtain ⟨w,rw',mw⟩ := missed_in_component G r opp z
    obtain ⟨a,b,ra,yes,no,e⟩ := boundary ry (fun u : W => G.Adj r u.val) rx my
    have sep : ¬ Kᶜ.Reachable x w := fun reach => hz (reach.trans rw'.symm)
    have complete {u : W} (ru : Kᶜ.Reachable x u) : G.Adj u.val w.val := by
      by_contra absent
      have ne : u ≠ w := fun eq => sep (eq ▸ ru)
      exact sep (ru.trans (show Kᶜ.Adj u w from ⟨ne,absent⟩).reachable)
    exact h r a w b yes (complete ra) (complete (ra.trans e.reachable)).symm mw e.2 no
  · have := not_nontrivial_iff_subsingleton.mp nt
    obtain ⟨y,ry⟩ := opp.preconnected.exists_adj_of_nontrivial r
    have eq : x = (⟨y,ry.ne.symm⟩ : W) := Subsingleton.elim _ _
    have veq : v = y := congrArg Subtype.val eq
    exact ry.2 (veq ▸ rv)
termination_by Nat.card V
decreasing_by
  classical
  let := Fintype.ofFinite V
  simp only [Nat.card_eq_fintype_card]
  exact Fintype.card_subtype_lt (p := fun v : V => v ∈ W) (show r ∉ W by simp [W])

/-- The alternating threshold graph. On adding a last vertex, the old graph
is complemented and the new vertex is universal. -/
def threshold (m : ℕ) : SimpleGraph (Fin m) :=
  SimpleGraph.fromRel fun i j => (m + max i.val j.val) % 2 = 1

theorem threshold_adj {m : ℕ} (i j : Fin m) :
    (threshold m).Adj i j ↔ i ≠ j ∧ (m + max i.val j.val) % 2 = 1 := by
  simp [threshold,SimpleGraph.fromRel_adj,max_comm j.val i.val]

theorem extend_threshold {m : ℕ} (G : SimpleGraph V) (f : threshold m ↪g Gᶜ) (r : V)
    (out : ∀ i, r ≠ f i ∧ ¬ Gᶜ.Adj r (f i)) : Nonempty (threshold (m+1) ↪g G) := by
  let v : Fin (m+1) → V := Fin.lastCases r f
  have old (i : Fin m) : v i.castSucc = f i := Fin.lastCases_castSucc ..
  have last : v (Fin.last m) = r := Fin.lastCases_last ..
  have inj : Function.Injective v := by
    intro i j
    refine Fin.lastCases ?_ (fun a => ?_) i <;> refine Fin.lastCases ?_ (fun b => ?_) j
    · simp
    · simp [old,last,(out _).1]
    · simp [old,last,Ne.symm (out _).1]
    · simp [old,f.injective.eq_iff]
  have sees (i : Fin m) : G.Adj r (f i) := by
    by_contra miss
    exact (out i).2 ⟨(out i).1,miss⟩
  refine ⟨⟨⟨v,inj⟩,fun {i j} => ?_⟩⟩
  change G.Adj (v i) (v j) ↔ _
  refine Fin.lastCases ?_ (fun a => ?_) i <;> refine Fin.lastCases ?_ (fun b => ?_) j
  · simp
  · simp [last,old,sees,threshold_adj,ne_of_gt (Fin.castSucc_lt_last _)]
    omega
  · simp [last,old,(sees _).symm,threshold_adj,ne_of_lt (Fin.castSucc_lt_last _)]
    omega
  · rw [old,old,threshold_adj]
    have h : Gᶜ.Adj (f a) (f b) ↔ (threshold m).Adj a b := f.map_adj_iff
    rw [G.compl_adj,threshold_adj] at h
    simp only [ne_eq,f.injective.eq_iff,Fin.castSucc_inj,Fin.val_castSucc] at *
    by_cases ne : a = b
    · subst b; simp
    · simp only [ne,not_false_eq_true,true_and] at h ⊢
      have flip (q : ℕ) : (m+1+q)%2 = 1 ↔ ¬ (m+q)%2 = 1 := by omega
      rw [flip,← h,not_not]

/-- A disconnected graph has a vertex outside any given connected induced
subgraph, with no neighbors in that subgraph. -/
private theorem outside_connected {W : Type*} {G : SimpleGraph V} {K : SimpleGraph W}
    (dis : ¬ G.Connected) (conn : K.Connected) (f : K ↪g G) :
    ∃ r, ∀ i, r ≠ f i ∧ ¬ G.Adj r (f i) := by
  let a := Classical.choice conn.nonempty
  obtain ⟨r,sep⟩ : ∃ r, ¬ G.Reachable (f a) r := by
    by_contra! h
    exact dis ((connected_iff_exists_forall_reachable _).mpr ⟨_,h⟩)
  refine ⟨r,fun i => ?_⟩
  have reach := (conn a i).map f.toHom
  exact ⟨fun eq => sep (eq.symm ▸ reach),fun e => sep (reach.trans e.symm.reachable)⟩

/-- In a cograph, exclusion of the alternating m-vertex threshold graph as
an induced subgraph bounds linear rank-width by m. -/
theorem threshold_bound (m : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) (hc : NoFour G)
    (ex : IsEmpty (threshold m ↪g G)) : WidthAtMost G m := by
  induction m generalizing n with
  | zero =>
    exact (ex.false ⟨⟨Fin.elim0,fun {i} => i.elim0⟩,fun {i} => i.elim0⟩).elim
  | succ m ih =>
    apply of_hereditary_connected (fun K => NoFour K ∧ IsEmpty (threshold (m+1) ↪g K)) _ _ G ⟨hc,ex⟩
    · intro a b S T f h
      exact ⟨h.1.of_embedding f,⟨fun p => h.2.false (p.trans f)⟩⟩
    · intro b H conn h
      by_cases small : b ≤ 1
      · refine ⟨Equiv.refl _,fun j _ => ?_⟩
        unfold cutRank
        exact Matrix.rank_le_width _ |>.trans (by simpa using small.trans (Nat.succ_pos m))
      have : Nontrivial (Fin b) := Fin.nontrivial_iff_two_le.mpr (by omega)
      have dis := disconnected_complement h.1 conn
      apply width_of_complement
      apply of_hereditary_connected (fun K => Nonempty (K ↪g Hᶜ)) _ _ Hᶜ ⟨RelEmbedding.refl _⟩
      · intro a b S T f emb; exact ⟨f.trans emb.some⟩
      · intro a K kconn ⟨f⟩
        obtain ⟨r,out⟩ := outside_connected dis kconn f
        refine ih K (h.1.complement.of_embedding f) ⟨fun p => ?_⟩
        exact h.2.false (extend_threshold H (p.trans f) r (fun i => out (p i))).some


end CographLayouts

namespace PathFourClasses

open SimpleGraph OMA.S_arxiv_2008_00561 PathAttachments ObstructionCores CographLayouts LayoutOperations

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- An induced four-vertex path in the branch without a pentagon, house or gem. -/
structure Anchor (G : SimpleGraph (Fin n)) where
  vertex : Fin 4 ↪ Fin n
  path : ∀ i j, G.Adj (vertex i) (vertex j) ↔ i.val+1 = j.val ∨ j.val+1 = i.val
  no_five : ¬ HasPathPivotMinor G 5
  no_core : IsEmpty (Core G)

namespace Anchor

abbrev Outside (S : Anchor G) := {v : Fin n // ∀ i, S.vertex i ≠ v}

private def bit4 (w : Fin 16) (i : Fin 4) := w.val.testBit i.val

private def packed (a b c d : Bool) : Fin 16 :=
  (if a then 1 else 0) + (if b then 2 else 0) + (if c then 4 else 0) + (if d then 8 else 0)

noncomputable def mask (S : Anchor G) (v : S.Outside) : Fin 16 := by
  classical
  exact packed (decide (G.Adj (S.vertex 0) v)) (decide (G.Adj (S.vertex 1) v))
    (decide (G.Adj (S.vertex 2) v)) (decide (G.Adj (S.vertex 3) v))

theorem mask_spec (S : Anchor G) (x : S.Outside) (i : Fin 4) :
    G.Adj (S.vertex i) x ↔ bit4 (S.mask x) i := by
  classical
  have bits : ∀ a b c d i, bit4 (packed a b c d) i = ![a,b,c,d] i := by decide
  unfold mask
  rw [bits]
  fin_cases i <;> simp

def sample {d : ℕ} (word : Fin d → Fin 16) (edges : Table d) : Table (4+d) :=
  let step : (Fin 4 ⊕ Fin d) → (Fin 4 ⊕ Fin d) → Bool
    | .inl i, .inl j => decide (i.val+1 = j.val ∨ j.val+1 = i.val)
    | .inr a, .inl i | .inl i, .inr a => bit4 (word a) i
    | .inr a,.inr b => edges a b
  fun i j => step (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)

inductive Obstruction (d : ℕ)
  | path (trace : Trace d)
  | core (shape : Shape) (pick : Fin 5 → Fin d)

def Obstruction.check {d : ℕ} (t : Table d) : Obstruction d → Bool
  | .path trace => trace.check t
  | .core s pick => decide (Function.Injective pick ∧ ∀ i j, t (pick i) (pick j) = bit (row s i) j)

private theorem forbidden (S : Anchor G) {d : ℕ} (points : Fin d ↪ S.Outside)
    (word : Fin d → Fin 16) (masks : ∀ i, S.mask (points i) = word i) (edges : Table d)
    (adj : ∀ i j, G.Adj (points i) (points j) ↔ edges i j)
    (q : Obstruction (4+d)) (bad : q.check (sample word edges)) : False := by
  let join : (Fin 4 ⊕ Fin d) ↪ Fin n := ⟨Sum.elim S.vertex (fun i => (points i).val),by
    intro x y h
    cases x with
    | inl i =>
      cases y with
      | inl j => exact congrArg Sum.inl (S.vertex.injective h)
      | inr j => exact ((points j).property i h).elim
    | inr i =>
      cases y with
      | inl j => exact ((points i).property j h.symm).elim
      | inr j => exact congrArg Sum.inr (points.injective (Subtype.ext h))⟩
  let f := finSumFinEquiv.symm.toEmbedding.trans join
  have repr (i j) : G.Adj (f i) (f j) ↔ sample word edges i j := by
    obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
    change G.Adj (join (finSumFinEquiv.symm (finSumFinEquiv i))) (join (finSumFinEquiv.symm (finSumFinEquiv j))) ↔ _
    simp only [sample,Equiv.symm_apply_apply]
    cases i with
    | inl i =>
      cases j with
      | inl j => exact (S.path i j).trans (by simp)
      | inr j => exact (S.mask_spec _ i).trans (by rw [masks])
    | inr i =>
      cases j with
      | inl j => exact (G.adj_comm _ _).trans ((S.mask_spec _ j).trans (by rw [masks]))
      | inr j => exact adj i j
  cases q with
  | path trace =>
    exact S.no_five (PathCuts.hasPath_of_induced (Embedding.comap f G) (Trace.sound _ _ repr trace bad))
  | core s pick =>
    obtain ⟨inj,h⟩ := of_decide_eq_true (show decide _ = true from bad)
    exact S.no_core.false ⟨s,(⟨pick,inj⟩ : Fin 5 ↪ Fin (4+d)).trans f,
      fun i j => (repr (pick i) (pick j)).trans (by rw [h i j])⟩

/-- A forbidden configuration specified by the masks and adjacency matrix of
outside vertices. Only entries above the diagonal need to be supplied. -/
theorem exclude_rows (S : Anchor G) {d : ℕ} (v : Fin d → S.Outside)
    (inj : Function.Injective v) (words : Fin d → Fin 16) (rows : Fin d → ℕ)
    (masks : ∀ i, S.mask (v i) = words i)
    (upper : ∀ i j, i < j → (G.Adj (v i) (v j) ↔ (rows i).testBit j.val))
    (q : Obstruction (4+d)) (bad : q.check (sample words (fun i j =>
      decide (i ≠ j) && (rows (min i j)).testBit (max i.val j.val)))) : False := by
  apply forbidden S ⟨v,inj⟩ words masks _ _ _ bad
  intro i j
  change G.Adj (v i) (v j) ↔ _
  rcases lt_trichotomy i j with lt | rfl | gt
  · simpa [lt.ne,min_eq_left lt.le,max_eq_right (show i.val ≤ j.val from lt.le)] using upper i j lt
  · simp
  · simpa [gt.ne',min_eq_right gt.le,max_eq_left (show j.val ≤ i.val from gt.le)]
      using (G.adj_comm _ _).trans (upper j i gt)

/-- All possible neighborhoods on the ordered path, read as four-bit masks. -/
def profile : Fin 8 → Fin 16 := ![0,2,3,4,6,7,12,14]

private def pairEdges (e : Bool) (i j : Fin 2) := (i != j) && e
private def singleCert (w : Fin 16) : Obstruction 5 :=
  match w.val with
  | 1 => .path ⟨none,⟨none,![3,2,1,0,4]⟩⟩
  | 5 => .path ⟨none,⟨some (0,1),![3,2,0,1,4]⟩⟩
  | 8 => .path ⟨none,⟨none,![0,1,2,3,4]⟩⟩
  | 9 => .core .pentagon ![0,1,2,3,4]
  | 10 => .path ⟨none,⟨some (2,3),![0,1,3,2,4]⟩⟩
  | 11 => .core .house ![1,4,3,2,0]
  | 13 => .core .house ![2,4,0,1,3]
  | 15 => .core .gem ![0,1,2,3,4]
  | _ => .core .pentagon id

/-- Fixed adjacencies for distinct vertices of the eight classes. -/
def pairRule : Fin 8 → Fin 8 → Option Bool :=
  ![![none,some false,some false,some false,none,some false,some false,some false],
    ![some false,none,some false,some false,some false,some true,some false,some false],
    ![some false,some false,some true,some false,some false,some true,some false,some false],
    ![some false,some false,some false,none,some false,some false,some false,some true],
    ![none,some false,some false,some false,none,some true,some false,some true],
    ![some false,some true,some true,some false,some true,some true,some false,some true],
    ![some false,some false,some false,some false,some false,some false,some true,some true],
    ![some false,some false,some false,some true,some true,some true,some true,some true]]

private def pairCert (a b : Fin 8) : Obstruction 6 :=
  match a.val,b.val with
  | 0,1 => .path ⟨none,⟨none,![3,2,1,5,4]⟩⟩
  | 0,2 => .path ⟨none,⟨none,![3,2,1,5,4]⟩⟩
  | 0,3 => .path ⟨none,⟨none,![0,1,2,5,4]⟩⟩
  | 0,5 => .path ⟨none,⟨some (0,1),![3,2,0,5,4]⟩⟩
  | 0,6 => .path ⟨none,⟨none,![0,1,2,5,4]⟩⟩
  | 0,7 => .path ⟨none,⟨some (2,3),![0,1,3,5,4]⟩⟩
  | 1,0 => .path ⟨none,⟨none,![3,2,1,4,5]⟩⟩
  | 1,2 => .path ⟨none,⟨some (0,5),![3,2,1,0,4]⟩⟩
  | 1,3 => .path ⟨none,⟨some (1,4),![3,2,4,0,5]⟩⟩
  | 1,4 => .path ⟨none,⟨some (4,5),![0,1,4,2,3]⟩⟩
  | 1,5 => .path ⟨none,⟨some (0,5),![3,2,0,1,4]⟩⟩
  | 1,6 => .core .house ![2,5,4,1,3]
  | 1,7 => .core .gem ![3,2,1,4,5]
  | 2,0 => .path ⟨none,⟨none,![3,2,1,4,5]⟩⟩
  | 2,1 => .path ⟨none,⟨some (0,4),![3,2,1,0,5]⟩⟩
  | 2,2 => .path ⟨none,⟨some (0,4),![3,2,1,4,5]⟩⟩
  | 2,3 => .core .house ![1,4,5,2,0]
  | 2,4 => .core .gem ![0,4,5,2,1]
  | 2,5 => .core .gem ![2,5,0,4,1]
  | 2,6 => .core .house ![1,4,5,2,0]
  | 2,7 => .core .gem ![0,4,5,2,1]
  | 3,0 => .path ⟨none,⟨none,![0,1,2,4,5]⟩⟩
  | 3,1 => .path ⟨none,⟨some (1,5),![3,2,5,0,4]⟩⟩
  | 3,2 => .core .house ![1,5,4,2,0]
  | 3,4 => .path ⟨none,⟨some (4,5),![0,1,4,2,3]⟩⟩
  | 3,5 => .core .gem ![0,1,2,4,5]
  | 3,6 => .path ⟨none,⟨some (3,5),![0,1,2,3,4]⟩⟩
  | 3,7 => .path ⟨none,⟨some (3,5),![0,1,3,2,4]⟩⟩
  | 4,1 => .path ⟨none,⟨some (4,5),![0,1,5,2,3]⟩⟩
  | 4,2 => .core .gem ![0,5,4,2,1]
  | 4,3 => .path ⟨none,⟨some (4,5),![0,1,5,2,3]⟩⟩
  | 4,5 => .core .gem ![0,5,2,4,1]
  | 4,6 => .core .gem ![1,4,5,3,2]
  | 4,7 => .core .gem ![3,5,1,4,2]
  | 5,0 => .path ⟨none,⟨some (0,1),![3,2,0,4,5]⟩⟩
  | 5,1 => .path ⟨none,⟨some (0,4),![3,2,0,1,5]⟩⟩
  | 5,2 => .core .gem ![2,4,0,5,1]
  | 5,3 => .core .gem ![0,1,2,5,4]
  | 5,4 => .core .gem ![0,4,2,5,1]
  | 5,5 => .path ⟨none,⟨some (0,4),![3,2,0,4,5]⟩⟩
  | 5,6 => .core .gem ![0,1,2,5,4]
  | 5,7 => .core .gem ![0,4,2,5,1]
  | 6,0 => .path ⟨none,⟨none,![0,1,2,4,5]⟩⟩
  | 6,1 => .core .house ![2,4,5,1,3]
  | 6,2 => .core .house ![1,5,4,2,0]
  | 6,3 => .path ⟨none,⟨some (3,4),![0,1,2,3,5]⟩⟩
  | 6,4 => .core .gem ![1,5,4,3,2]
  | 6,5 => .core .gem ![0,1,2,4,5]
  | 6,6 => .path ⟨none,⟨some (3,4),![0,1,2,4,5]⟩⟩
  | 6,7 => .core .gem ![1,5,3,4,2]
  | 7,0 => .path ⟨none,⟨some (2,3),![0,1,3,4,5]⟩⟩
  | 7,1 => .core .gem ![3,2,1,5,4]
  | 7,2 => .core .gem ![0,5,4,2,1]
  | 7,3 => .path ⟨none,⟨some (3,4),![0,1,3,2,5]⟩⟩
  | 7,4 => .core .gem ![3,4,1,5,2]
  | 7,5 => .core .gem ![0,5,2,4,1]
  | 7,6 => .core .gem ![1,4,3,5,2]
  | 7,7 => .path ⟨none,⟨some (3,4),![0,1,3,4,5]⟩⟩
  | _,_ => .core .pentagon Fin.castSucc

set_option maxRecDepth 8192 in
private theorem singles : ∀ w, (∃ i, w = profile i) ∨ (singleCert w).check
    (sample ![w] (fun _ _ => false)) := by decide

theorem classified (S : Anchor G) (x : S.Outside) : ∃ i, S.mask x = profile i := by
  apply (singles _).resolve_right
  intro bad
  let f : Fin 1 ↪ S.Outside := ⟨fun _ => x,fun _ _ _ => Subsingleton.elim _ _⟩
  exact forbidden S f _ (fun i => by fin_cases i; rfl) _ (fun i j => by change G.Adj x x ↔ false = true; simp) _ bad

noncomputable def kind (S : Anchor G) (x : S.Outside) : Fin 8 := (classified S x).choose

theorem kind_spec (S : Anchor G) (x : S.Outside) : S.mask x = profile (S.kind x) :=
  (classified S x).choose_spec

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem pairs : ∀ a b e, pairRule a b = some (!e) → (pairCert a b).check
    (sample ![profile a,profile b] (pairEdges e)) := by decide

theorem fixed_pair (S : Anchor G) {x y : S.Outside} (distinct : x ≠ y) {v : Bool}
    (hv : pairRule (S.kind x) (S.kind y) = some v) : G.Adj x y ↔ v = true := by
  classical
  by_contra absent
  let e := decide (G.Adj x.val y.val)
  have he : G.Adj x y ↔ e = true := by simp [e]
  have wrong : v = !e := by cases v <;> cases h : e <;> simp_all
  let f : Fin 2 ↪ S.Outside := ⟨![x,y],by intro i j h; fin_cases i <;> fin_cases j <;> simp_all⟩
  apply forbidden S f _ _ _ _ _ (pairs _ _ e (wrong ▸ hv))
  · intro i; fin_cases i <;> apply kind_spec
  · intro i j
    fin_cases i <;> fin_cases j
    · simp [pairEdges]
    · change G.Adj x y ↔ e = true
      exact he
    · change G.Adj y x ↔ e = true
      exact (G.adj_comm _ _).trans he
    · simp [pairEdges]

private def pathBits (i j : Fin 4) := decide (i.val+1 = j.val ∨ j.val+1 = i.val)
private def thresholdBits (i j : Fin 5) := decide (i ≠ j ∧ (5 + max i.val j.val) % 2 = 1)

/-- Every induced subgraph of the class adjacent to both internal path vertices
and neither endpoint has linear rank-width at most five. -/
theorem middle_width (S : Anchor G) {m : ℕ} (K : SimpleGraph (Fin m)) (f : Fin m ↪ S.Outside)
    (edges : ∀ i j, G.Adj (f i) (f j) ↔ K.Adj i j)
    (masks : ∀ i, S.mask (f i) = 6) : WidthAtMost K 5 := by
  apply threshold_bound
  · intro a b c d ab bc cd ac bd ad
    have nac : a ≠ c := fun eq => ad (eq ▸ cd)
    have nbd : b ≠ d := fun eq => ad (eq ▸ ab)
    have nad : a ≠ d := fun eq => bd (eq ▸ ab.symm)
    let v : Fin 4 → Fin m := ![a,b,c,d]
    have inj : Function.Injective v := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [v,ab.ne,bc.ne,cd.ne,ne_comm]
    let t : Fin 4 ↪ S.Outside := (⟨v,inj⟩ : Fin 4 ↪ Fin m).trans f
    apply forbidden S t (fun _ => 6) (fun i => masks (v i)) pathBits _
      (.core .gem ![4,5,6,7,1]) (by decide)
    intro i j
    apply (edges (v i) (v j)).trans
    fin_cases i <;> fin_cases j <;> simp [v,pathBits,ab,bc,cd,ac,bd,ad,
      K.adj_comm b a,K.adj_comm c b,K.adj_comm d c,K.adj_comm c a,K.adj_comm d b,K.adj_comm d a]
  · constructor
    intro g
    apply forbidden S (g.toEmbedding.trans f) (fun _ => 6) (fun i => masks (g i)) thresholdBits _
      (.path ⟨some (1,4),⟨some (6,7),![3,2,7,4,5]⟩⟩) (by decide)
    intro i j
    exact (edges (g i) (g j)).trans (g.map_adj_iff.trans ((threshold_adj i j).trans (by simp [thresholdBits])))



end Anchor
end PathFourClasses

namespace PathFourClasses.Anchor

open SimpleGraph OMA.S_arxiv_2008_00561 LayoutOperations

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/- Paths, houses and gems that determine adjacency between the remaining
classes. In each certificate the first four indices denote the anchor path. -/
private theorem p3_two (S : Anchor G) (p q r : S.Outside)
    (mp : S.mask p = 2) (mq : S.mask q = 2) (mr : S.mask r = 2)
    (epq : G.Adj p q)
    (npr : p ≠ r) (epr : ¬ G.Adj p r)
    (eqr : G.Adj q r)
    : False := by
  let v : Fin 3 → S.Outside := ![p,q,r]
  apply S.exclude_rows v _ ![2,2,2] ![2,4,0] _ _
    (.path ⟨none,⟨some (4,5),![3,2,1,4,6]⟩⟩) (by decide)
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp [v] at h ⊢
    all_goals (subst_vars; simp_all)
  · intro i; fin_cases i <;> assumption
  · intro i j lt
    fin_cases i <;> fin_cases j <;> first
      | exact (absurd lt (by decide))
      | exact iff_of_true (by assumption) (by decide)
      | exact iff_of_false (by assumption) (by decide)

private theorem p3_four (S : Anchor G) (p q r : S.Outside)
    (mp : S.mask p = 4) (mq : S.mask q = 4) (mr : S.mask r = 4)
    (epq : G.Adj p q)
    (npr : p ≠ r) (epr : ¬ G.Adj p r)
    (eqr : G.Adj q r)
    : False := by
  let v : Fin 3 → S.Outside := ![p,q,r]
  apply S.exclude_rows v _ ![4,4,4] ![2,4,0] _ _
    (.path ⟨none,⟨some (4,5),![0,1,2,4,6]⟩⟩) (by decide)
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp [v] at h ⊢
    all_goals (subst_vars; simp_all)
  · intro i; fin_cases i <;> assumption
  · intro i j lt
    fin_cases i <;> fin_cases j <;> first
      | exact (absurd lt (by decide))
      | exact iff_of_true (by assumption) (by decide)
      | exact iff_of_false (by assumption) (by decide)

private theorem zero_adjacent_uniform (S : Anchor G) (p q r : S.Outside)
    (mp : S.mask p = 6) (mq : S.mask q = 0) (mr : S.mask r = 0)
    (epq : G.Adj p q)
    (epr : ¬ G.Adj p r)
    (eqr : G.Adj q r)
    : False := by
  let v : Fin 3 → S.Outside := ![p,q,r]
  apply S.exclude_rows v _ ![6,0,0] ![2,4,0] _ _
    (.path ⟨none,⟨none,![0,1,4,5,6]⟩⟩) (by decide)
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp [v] at h ⊢
    all_goals (subst_vars; simp_all)
  · intro i; fin_cases i <;> assumption
  · intro i j lt
    fin_cases i <;> fin_cases j <;> first
      | exact (absurd lt (by decide))
      | exact iff_of_true (by assumption) (by decide)
      | exact iff_of_false (by assumption) (by decide)

private theorem zero_induced_p3 (S : Anchor G) (p q r s : S.Outside)
    (mp : S.mask p = 6) (mq : S.mask q = 0) (mr : S.mask r = 0) (ms : S.mask s = 0)
    (epq : G.Adj p q)
    (epr : G.Adj p r)
    (eps : G.Adj p s)
    (eqr : G.Adj q r)
    (nqs : q ≠ s) (eqs : ¬ G.Adj q s)
    (ers : G.Adj r s)
    : False := by
  let v : Fin 4 → S.Outside := ![p,q,r,s]
  apply S.exclude_rows v _ ![6,0,0,0] ![14,4,8,0] _ _
    (.path ⟨none,⟨some (5,6),![0,1,4,5,7]⟩⟩) (by decide)
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp [v] at h ⊢
    all_goals (subst_vars; simp_all)
  · intro i; fin_cases i <;> assumption
  · intro i j lt
    fin_cases i <;> fin_cases j <;> first
      | exact (absurd lt (by decide))
      | exact iff_of_true (by assumption) (by decide)
      | exact iff_of_false (by assumption) (by decide)

private theorem overlap_nonedge (S : Anchor G) (p q r s : S.Outside)
    (mp : S.mask p = 6) (mq : S.mask q = 6) (mr : S.mask r = 0) (ms : S.mask s = 0)
    (npq : p ≠ q) (epq : ¬ G.Adj p q)
    (epr : G.Adj p r)
    (eps : G.Adj p s)
    (eqr : G.Adj q r)
    (eqs : ¬ G.Adj q s)
    (nrs : r ≠ s) (ers : ¬ G.Adj r s)
    : False := by
  let v : Fin 4 → S.Outside := ![p,q,r,s]
  apply S.exclude_rows v _ ![6,6,0,0] ![12,4,0,0] _ _
    (.path ⟨none,⟨some (1,5),![3,2,5,4,7]⟩⟩) (by decide)
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp [v] at h ⊢
    all_goals (subst_vars; simp_all)
  · intro i; fin_cases i <;> assumption
  · intro i j lt
    fin_cases i <;> fin_cases j <;> first
      | exact (absurd lt (by decide))
      | exact iff_of_true (by assumption) (by decide)
      | exact iff_of_false (by assumption) (by decide)

private theorem overlap_edge (S : Anchor G) (p q r s : S.Outside)
    (mp : S.mask p = 6) (mq : S.mask q = 6) (mr : S.mask r = 0) (ms : S.mask s = 0)
    (epq : G.Adj p q)
    (epr : G.Adj p r)
    (eps : G.Adj p s)
    (eqr : G.Adj q r)
    (eqs : ¬ G.Adj q s)
    (nrs : r ≠ s) (ers : ¬ G.Adj r s)
    : False := by
  let v : Fin 4 → S.Outside := ![p,q,r,s]
  apply S.exclude_rows v _ ![6,6,0,0] ![14,4,0,0] _ _
    (.path ⟨none,⟨some (5,6),![0,1,6,4,7]⟩⟩) (by decide)
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp [v] at h ⊢
    all_goals (subst_vars; simp_all)
  · intro i; fin_cases i <;> assumption
  · intro i j lt
    fin_cases i <;> fin_cases j <;> first
      | exact (absurd lt (by decide))
      | exact iff_of_true (by assumption) (by decide)
      | exact iff_of_false (by assumption) (by decide)

private theorem disjoint_nonedge (S : Anchor G) (p q r s : S.Outside)
    (mp : S.mask p = 6) (mq : S.mask q = 6) (mr : S.mask r = 0) (ms : S.mask s = 0)
    (npq : p ≠ q) (epq : ¬ G.Adj p q)
    (epr : G.Adj p r)
    (eps : ¬ G.Adj p s)
    (eqr : ¬ G.Adj q r)
    (eqs : G.Adj q s)
    (nrs : r ≠ s) (ers : ¬ G.Adj r s)
    : False := by
  let v : Fin 4 → S.Outside := ![p,q,r,s]
  apply S.exclude_rows v _ ![6,6,0,0] ![4,8,0,0] _ _
    (.path ⟨none,⟨none,![6,4,1,5,7]⟩⟩) (by decide)
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp [v] at h ⊢
    all_goals (subst_vars; simp_all)
  · intro i; fin_cases i <;> assumption
  · intro i j lt
    fin_cases i <;> fin_cases j <;> first
      | exact (absurd lt (by decide))
      | exact iff_of_true (by assumption) (by decide)
      | exact iff_of_false (by assumption) (by decide)

private theorem inactive_equal_nonedge (S : Anchor G) (p q r s : S.Outside)
    (mp : S.mask p = 6) (mq : S.mask q = 6) (mr : S.mask r = 6) (ms : S.mask s = 0)
    (npq : p ≠ q) (epq : ¬ G.Adj p q)
    (epr : G.Adj p r)
    (eps : G.Adj p s)
    (nqr : q ≠ r) (eqr : ¬ G.Adj q r)
    (eqs : G.Adj q s)
    (ers : ¬ G.Adj r s)
    : False := by
  let v : Fin 4 → S.Outside := ![p,q,r,s]
  apply S.exclude_rows v _ ![6,6,6,0] ![12,8,0,0] _ _
    (.core .house ![1,4,7,5,6]) (by decide)
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp [v] at h ⊢
    all_goals (subst_vars; simp_all)
  · intro i; fin_cases i <;> assumption
  · intro i j lt
    fin_cases i <;> fin_cases j <;> first
      | exact (absurd lt (by decide))
      | exact iff_of_true (by assumption) (by decide)
      | exact iff_of_false (by assumption) (by decide)

private theorem inactive_equal_edge (S : Anchor G) (p q r s : S.Outside)
    (mp : S.mask p = 6) (mq : S.mask q = 6) (mr : S.mask r = 6) (ms : S.mask s = 0)
    (epq : G.Adj p q)
    (epr : G.Adj p r)
    (eps : G.Adj p s)
    (nqr : q ≠ r) (eqr : ¬ G.Adj q r)
    (eqs : G.Adj q s)
    (ers : ¬ G.Adj r s)
    : False := by
  let v : Fin 4 → S.Outside := ![p,q,r,s]
  apply S.exclude_rows v _ ![6,6,6,0] ![14,8,0,0] _ _
    (.core .gem ![6,1,5,7,4]) (by decide)
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp [v] at h ⊢
    all_goals (subst_vars; simp_all)
  · intro i; fin_cases i <;> assumption
  · intro i j lt
    fin_cases i <;> fin_cases j <;> first
      | exact (absurd lt (by decide))
      | exact iff_of_true (by assumption) (by decide)
      | exact iff_of_false (by assumption) (by decide)

private theorem inactive_disjoint (S : Anchor G) (p q r s t : S.Outside)
    (mp : S.mask p = 6) (mq : S.mask q = 6) (mr : S.mask r = 6) (ms : S.mask s = 0) (mt : S.mask t = 0)
    (epq : G.Adj p q)
    (epr : G.Adj p r)
    (eps : G.Adj p s)
    (ept : ¬ G.Adj p t)
    (nqr : q ≠ r) (eqr : ¬ G.Adj q r)
    (eqs : ¬ G.Adj q s)
    (eqt : G.Adj q t)
    (ers : ¬ G.Adj r s)
    (ert : ¬ G.Adj r t)
    (nst : s ≠ t) (est : ¬ G.Adj s t)
    : False := by
  let v : Fin 5 → S.Outside := ![p,q,r,s,t]
  apply S.exclude_rows v _ ![6,6,6,0,0] ![14,16,0,0,0] _ _
    (.path ⟨none,⟨some (1,6),![3,2,6,5,8]⟩⟩) (by decide)
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp [v] at h ⊢
    all_goals (subst_vars; simp_all)
  · intro i; fin_cases i <;> assumption
  · intro i j lt
    fin_cases i <;> fin_cases j <;> first
      | exact (absurd lt (by decide))
      | exact iff_of_true (by assumption) (by decide)
      | exact iff_of_false (by assumption) (by decide)

/-- The mask-zero neighbors of an outside vertex. -/
def leaves (S : Anchor G) (p : S.Outside) : Set S.Outside :=
  {z | S.mask z = 0 ∧ G.Adj p z}

theorem zero_propagate (S : Anchor G) {p q r : S.Outside} (mp : S.mask p = 6)
    (qr : G.Adj q r) (qmem : q ∈ S.leaves p) (mr : S.mask r = 0) : r ∈ S.leaves p := by
  refine ⟨mr,?_⟩
  by_contra miss
  exact zero_adjacent_uniform S p q r mp qmem.1 mr qmem.2 miss qr

private theorem overlap_subset (S : Anchor G) {p q r : S.Outside}
    (mp : S.mask p = 6) (mq : S.mask q = 6) (hr : r ∈ S.leaves p) (jr : r ∈ S.leaves q) :
    S.leaves p ⊆ S.leaves q := by
  intro s hs
  refine ⟨hs.1,?_⟩
  by_contra miss
  have pq : p ≠ q := fun eq => miss (eq ▸ hs.2)
  have rs : r ≠ s := fun eq => miss (eq ▸ jr.2)
  have absent : ¬ G.Adj r s := fun e => miss (S.zero_propagate mq e jr hs.1).2
  by_cases adj : G.Adj p q
  · exact overlap_edge S p q r s mp mq hr.1 hs.1 adj hr.2 hs.2 jr.2 miss rs absent
  · exact overlap_nonedge S p q r s mp mq hr.1 hs.1 pq adj hr.2 hs.2 jr.2 miss rs absent

/-- Two middle-class vertices that share one mask-zero neighbor share all of them. -/
theorem leaves_eq_of_overlap (S : Anchor G) {p q r : S.Outside} (mp : S.mask p = 6)
    (mq : S.mask q = 6) (hr : r ∈ S.leaves p) (jr : r ∈ S.leaves q) : S.leaves p = S.leaves q :=
  Set.Subset.antisymm (overlap_subset S mp mq hr jr) (overlap_subset S mq mp jr hr)

private theorem separate_leaves (S : Anchor G) {p q r s : S.Outside} (mp : S.mask p = 6)
    (mq : S.mask q = 6) (hr : r ∈ S.leaves p) (hs : s ∈ S.leaves q)
    (diff : S.leaves p ≠ S.leaves q) :
    ¬ G.Adj p s ∧ ¬ G.Adj q r ∧ r ≠ s ∧ ¬ G.Adj r s := by
  have ps : ¬ G.Adj p s := fun e => diff (S.leaves_eq_of_overlap mp mq ⟨hs.1,e⟩ hs)
  have qr : ¬ G.Adj q r := fun e => diff (S.leaves_eq_of_overlap mp mq hr ⟨hr.1,e⟩)
  exact ⟨ps,qr,fun eq => ps (eq ▸ hr.2),fun e => ps (S.zero_propagate mp e hr hs.1).2⟩

/-- Distinct nonempty neighborhoods are completely joined on the middle side. -/
theorem active_join (S : Anchor G) {p q : S.Outside} (mp : S.mask p = 6)
    (mq : S.mask q = 6) (ap : (S.leaves p).Nonempty) (aq : (S.leaves q).Nonempty)
    (diff : S.leaves p ≠ S.leaves q) : G.Adj p q := by
  obtain ⟨r,hr⟩ := ap
  obtain ⟨s,hs⟩ := aq
  obtain ⟨ps,qr,rs,miss⟩ := S.separate_leaves mp mq hr hs diff
  by_contra absent
  exact disjoint_nonedge S p q r s mp mq hr.1 hs.1 (fun eq => diff (congrArg S.leaves eq))
    absent hr.2 ps qr hs.2 rs miss

/-- A middle-class vertex with no mask-zero neighbor sees all active middle
vertices as soon as it sees any one of them. -/
theorem inactive_uniform (S : Anchor G) {p q r : S.Outside} (mp : S.mask p = 6)
    (mq : S.mask q = 6) (mr : S.mask r = 6) (ap : (S.leaves p).Nonempty)
    (aq : (S.leaves q).Nonempty) (inactive : ¬ (S.leaves r).Nonempty)
    (pr : G.Adj p r) : G.Adj q r := by
  by_contra qr
  have neq : q ≠ r := fun eq => inactive (eq ▸ aq)
  obtain ⟨s,hs⟩ := ap
  have rs : ¬ G.Adj r s := fun e => inactive ⟨s,hs.1,e⟩
  by_cases same : S.leaves p = S.leaves q
  · have js : s ∈ S.leaves q := same ▸ hs
    by_cases pq : G.Adj p q
    · exact inactive_equal_edge S p q r s mp mq mr hs.1 pq pr hs.2 neq qr js.2 rs
    · exact inactive_equal_nonedge S p q r s mp mq mr hs.1 (fun eq => qr (eq ▸ pr)) pq pr hs.2 neq qr js.2 rs
  · obtain ⟨t,ht⟩ := aq
    obtain ⟨pt,qs,st,miss⟩ := S.separate_leaves mp mq hs ht same
    have pq := S.active_join mp mq ⟨s,hs⟩ ⟨t,ht⟩ same
    exact inactive_disjoint S p q r s t mp mq mr hs.1 ht.1 pq pr hs.2 pt neq qr qs ht.2 rs
      (fun e => inactive ⟨t,ht.1,e⟩) st miss

/-- Within either single-internal-neighbor class every connected component is a clique. -/
theorem side_transitive (S : Anchor G) {p q r : S.Outside} {w : Fin 16}
    (mw : w = 2 ∨ w = 4) (mp : S.mask p = w) (mq : S.mask q = w) (mr : S.mask r = w)
    (pq : G.Adj p q) (qr : G.Adj q r) (pr : p ≠ r) : G.Adj p r := by
  by_contra miss
  rcases mw with rfl | rfl
  · exact p3_two S p q r mp mq mr pq pr miss qr
  · exact p3_four S p q r mp mq mr pq pr miss qr

/-- Each mask-zero neighborhood induces a disjoint union of cliques. -/
theorem leaves_transitive (S : Anchor G) {p x y z : S.Outside} (mp : S.mask p = 6)
    (hx : x ∈ S.leaves p) (hy : y ∈ S.leaves p) (hz : z ∈ S.leaves p)
    (xy : G.Adj x y) (yz : G.Adj y z) (ne : x ≠ z) : G.Adj x z := by
  by_contra miss
  exact zero_induced_p3 S p x y z mp hx.1 hy.1 hz.1 hx.2 hy.2 hz.2 xy ne miss yz


private theorem zero_neighbor (S : Anchor G) {u z : S.Outside} (mz : S.mask z = 0)
    (edge : G.Adj u z) : S.mask u = 0 ∨ S.mask u = 6 := by
  by_contra! h
  have rule : ∀ a b, profile b = 0 → profile a ≠ 0 → profile a ≠ 6 →
      pairRule a b = some false := by decide
  have bad := S.fixed_pair (show u ≠ z from fun eq => edge.ne (congrArg Subtype.val eq))
    (rule _ _ ((S.kind_spec z).symm.trans mz) (S.kind_spec u ▸ h.1) (S.kind_spec u ▸ h.2))
  exact Bool.noConfusion (bad.mp edge)

private theorem zero_misses_path (S : Anchor G) {z : S.Outside} (mz : S.mask z = 0)
    (i : Fin 4) : ¬ G.Adj (S.vertex i) z := by
  intro adj
  have e := (S.mask_spec z i).mp adj
  rw [mz] at e
  change (0 : ℕ).testBit i.val = true at e
  simp at e

/-- In a connected anchored graph each mask-zero vertex belongs to exactly
one of the distinct nonempty middle-class neighborhoods. -/
theorem zero_covered (S : Anchor G) (conn : G.Connected) {z : S.Outside}
    (mz : S.mask z = 0) : ∃ p : S.Outside, S.mask p = 6 ∧ z ∈ S.leaves p := by
  let P (a : Fin n) := ∀ t : S.Outside, t.val = a → S.mask t = 0 →
    ∃ p : S.Outside, S.mask p = 6 ∧ t ∈ S.leaves p
  have start : P (S.vertex 0) := fun t eq _ => (t.property 0 eq.symm).elim
  have step {a b : Fin n} (ha : P a) (edge : G.Adj a b) : P b := by
    intro t eq mt
    subst b
    by_cases onPath : ∃ i, S.vertex i = a
    · obtain ⟨i,rfl⟩ := onPath
      exact (S.zero_misses_path mt i edge).elim
    · let u : S.Outside := ⟨a,fun i h => onPath ⟨i,h⟩⟩
      rcases S.zero_neighbor mt (show G.Adj u t from edge) with mu | mu
      · obtain ⟨p,mp,hp⟩ := ha u rfl mu
        exact ⟨p,mp,S.zero_propagate mp edge hp mt⟩
      · exact ⟨u,mu,mt,edge⟩
  have allgood (v : Fin n) : P v := by
    have reach := (reachable_iff_reflTransGen ..).mp (conn (S.vertex 0) v)
    induction reach with
    | refl => exact start
    | tail _ e ih => exact step ih e
  exact allgood z z rfl mz


end PathFourClasses.Anchor

namespace LayoutOperations

open SimpleGraph OMA.S_arxiv_2008_00561

theorem WidthAtMost.mono {n u v : ℕ} {G : SimpleGraph (Fin n)} (h : WidthAtMost G u)
    (le : u ≤ v) : WidthAtMost G v := by
  obtain ⟨o,ho⟩ := h
  exact ⟨o,fun k hk => (ho k hk).trans le⟩

private def flipGraph {n q : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → Fin q)
    (d : Fin q → Fin q → Bool) (sym : ∀ i j, d i j = d j i) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ (if d (c x) (c y) then ¬ G.Adj x y else G.Adj x y)
  symm := ⟨by intro x y h; rw [sym (c y) (c x),G.adj_comm y x]; exact ⟨h.1.symm,h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem width_of_split {n q w : ℕ} {β : Type*} (G : SimpleGraph (Fin n))
    (group : Fin n → β) (c : Fin n → Fin q) (d : Fin q → Fin q → Bool)
    (sym : ∀ i j, d i j = d j i)
    (between : ∀ x y, group x ≠ group y → (G.Adj x y ↔ d (c x) (c y)))
    (within : ∀ {m : ℕ} (K : SimpleGraph (Fin m)) (f : K ↪g flipGraph G c d sym) (b : β),
      (∀ i, group (f i) = b) → WidthAtMost K w) : WidthAtMost G (w+q) := by
  classical
  let H := flipGraph G c d sym
  apply width_of_flips G H c d
  · intro x y ne
    change G.Adj x y ↔ if d (c x) (c y) then ¬ (x ≠ y ∧ _) else (x ≠ y ∧ _)
    cases flag : d (c x) (c y) <;> simp [ne]
  apply of_hereditary_connected (fun K => Nonempty (K ↪g H)) _ _ H ⟨RelEmbedding.refl _⟩
  · intro a b S T f h; exact ⟨f.trans h.some⟩
  · intro m K conn ⟨f⟩
    let a := Classical.choice conn.nonempty
    have same {x y : Fin m} (edge : K.Adj x y) : group (f x) = group (f y) := by
      by_contra diff
      have eh := f.map_adj_iff.mpr edge
      change _ ∧ (if d (c (f x)) (c (f y)) then ¬ G.Adj _ _ else G.Adj _ _) at eh
      have dg := between _ _ diff
      cases flag : d (c (f x)) (c (f y)) <;> simp_all
    have gr (x : Fin m) : group (f x) = group (f a) := by
      have reach := (reachable_iff_reflTransGen ..).mp (conn a x)
      induction reach with
      | refl => rfl
      | tail _ e ih => exact (same e).symm.trans ih
    exact within K f _ gr

/-- If every part has hereditary width w and adjacency between different parts
is specified by q colors, the whole graph has width at most w+2q. There is no
bound on the number of parts. Flip the color pairs to disconnect them, then use
the same rank bound on the restriction of the flip to each component. -/
theorem width_of_blocks {n q w : ℕ} {β : Type*} (G : SimpleGraph (Fin n))
    (group : Fin n → β) (c : Fin n → Fin q) (d : Fin q → Fin q → Bool)
    (sym : ∀ i j, d i j = d j i)
    (between : ∀ x y, group x ≠ group y → (G.Adj x y ↔ d (c x) (c y)))
    (within : ∀ {m : ℕ} (f : Fin m ↪ Fin n) (b : β), (∀ i, group (f i) = b) →
      WidthAtMost (G.comap f) w) : WidthAtMost G (w+q+q) := by
  apply width_of_split G group c d sym between
  intro m K f b gr
  apply width_of_flips K (G.comap f.toEmbedding) (c ∘ f) d _ (within _ _ gr)
  intro x y ne
  exact f.map_adj_iff.symm.trans (and_iff_right (f.injective.ne ne))

/-- If the colors also determine which part a vertex belongs to, there is
only one rank penalty. The flip leaves the induced graph on each part intact. -/
theorem width_of_colored_parts {n q w : ℕ} {β : Type*} (G : SimpleGraph (Fin n))
    (c : Fin n → Fin q) (part : Fin q → β) (d : Fin q → Fin q → Bool)
    (sym : ∀ i j, d i j = d j i)
    (between : ∀ x y, part (c x) ≠ part (c y) → (G.Adj x y ↔ d (c x) (c y)))
    (within : ∀ {m : ℕ} (f : Fin m ↪ Fin n) (b : β), (∀ i, part (c (f i)) = b) →
      WidthAtMost (G.comap f) w) : WidthAtMost G (w+q) := by
  classical
  let D (i j : Fin q) := decide (part i ≠ part j) && d i j
  have ds i j : D i j = D j i := by by_cases h : part i = part j <;> simp [D,h,eq_comm (a := part j) (b := part i),sym i j]
  apply width_of_split G (part ∘ c) c D ds
  · intro x y ne; simpa [D,show part (c x) ≠ part (c y) from ne] using between x y ne
  · intro m K f b gr
    have eq : K = G.comap f.toEmbedding := by
      ext x y
      erw [← f.map_adj_iff]
      change (f x ≠ f y ∧ (if D (c (f x)) (c (f y)) then ¬ G.Adj (f x) (f y) else G.Adj (f x) (f y))) ↔ G.Adj (f x) (f y)
      have same : part (c (f x)) = part (c (f y)) := (gr x).trans (gr y).symm
      simp only [D,same,ne_self_iff_false,decide_false,Bool.false_and,Bool.false_eq_true,if_false]
      exact and_iff_right_of_imp fun e => e.ne
    rw [eq]
    exact within _ b gr

/-- Across a complete join, every induced part of width at most w can be
combined into one layout of width at most w+2. -/
theorem width_of_join_blocks {n w : ℕ} {β : Type*} (G : SimpleGraph (Fin n)) (group : Fin n → β)
    (between : ∀ x y, group x ≠ group y → G.Adj x y)
    (within : ∀ {m : ℕ} (f : Fin m ↪ Fin n) (b : β), (∀ i, group (f i) = b) →
      WidthAtMost (G.comap f) w) : WidthAtMost G (w+2) :=
  width_of_blocks G group (fun _ => (0 : Fin 1)) (fun _ _ => true) (fun _ _ => rfl)
    (fun x y ne => iff_of_true (between x y ne) rfl) within

/-- A graph whose components are cliques has width at most one. -/
theorem width_of_cluster {n : ℕ} (G : SimpleGraph (Fin n))
    (cl : ∀ x y z, G.Adj x y → G.Adj y z → x ≠ z → G.Adj x z) : WidthAtMost G 1 := by
  apply of_hereditary_connected (fun K => ∀ x y z, K.Adj x y → K.Adj y z → x ≠ z → K.Adj x z) _ _ G cl
  · intro a b S T f h x y z xy yz ne
    exact f.map_adj_iff.mp (h _ _ _ (f.map_adj_iff.mpr xy) (f.map_adj_iff.mpr yz) (f.injective.ne ne))
  · intro m K conn h
    apply width_of_word K (Equiv.refl _) (fun _ => (0 : Fin 1)) (fun _ _ => true)
    intro x y lt
    apply iff_of_true _ rfl
    change K.Adj x y
    have reach := (reachable_iff_reflTransGen ..).mp (conn x y)
    have r : x = y ∨ K.Adj x y := by
      clear lt
      induction reach with
      | refl => exact Or.inl rfl
      | @tail a b _ e ih =>
        by_cases eq : x = b
        · exact Or.inl eq
        · exact Or.inr (ih.elim (fun ax => ax ▸ e) (fun xa => h _ _ _ xa e eq))
    exact r.resolve_left lt.ne


end LayoutOperations

namespace PathFourClasses.Anchor

open SimpleGraph LayoutOperations

variable {n : ℕ} {G : SimpleGraph (Fin n)} {S : Anchor G}

/-- A block consists either of all inactive middle vertices, or of one
nonempty mask-zero neighborhood together with its middle vertices. -/
private inductive Role (S : Anchor G) (z : S.Outside) where
  | leaf (p : S.Outside) (mp : S.mask p = 6) (hz : z ∈ S.leaves p)
  | active (mz : S.mask z = 6) (nz : (S.leaves z).Nonempty)
  | idle (mz : S.mask z = 6) (empty : ¬ (S.leaves z).Nonempty)

private noncomputable def role (S : Anchor G) (conn : G.Connected) {z : S.Outside}
    (m : S.mask z = 0 ∨ S.mask z = 6) : Role S z := by
  classical
  by_cases mz : S.mask z = 0
  · let h := S.zero_covered conn mz
    exact .leaf h.choose h.choose_spec.1 h.choose_spec.2
  · by_cases nz : (S.leaves z).Nonempty
    · exact .active (m.resolve_left mz) nz
    · exact .idle (m.resolve_left mz) nz

private def Role.block {z : S.Outside} : Role S z → Option (Set S.Outside)
  | .leaf p _ _ => some (S.leaves p)
  | .active _ _ => some (S.leaves z)
  | .idle _ _ => none

private def Role.isLeaf {z : S.Outside} : Role S z → Bool
  | .leaf .. => true
  | _ => false

private def seesActive (S : Anchor G) (z : S.Outside) : Prop :=
  ∃ x : S.Outside, S.mask x = 6 ∧ (S.leaves x).Nonempty ∧ G.Adj x z

private noncomputable def Role.color {z : S.Outside} (r : Role S z) : Fin 4 := by
  classical
  exact match r with
    | .leaf .. => 0
    | .active .. => 1
    | .idle .. => if seesActive S z then 2 else 3

private def pairBit (i j : Fin 4) : Bool :=
  decide ((i = 1 ∧ (j = 1 ∨ j = 2)) ∨ (i = 2 ∧ j = 1))

private theorem idle_sees {p r : S.Outside} (mp : S.mask p = 6) (ap : (S.leaves p).Nonempty)
    (mr : S.mask r = 6) (inactive : ¬ (S.leaves r).Nonempty) : G.Adj p r ↔ seesActive S r := by
  refine ⟨fun e => ⟨p,mp,ap,e⟩,?_⟩
  rintro ⟨q,mq,aq,qr⟩
  exact S.inactive_uniform mq mp mr aq ap inactive qr

private theorem Role.between {x y : S.Outside} (a : Role S x) (b : Role S y)
    (diff : a.block ≠ b.block) : G.Adj x y ↔ pairBit a.color b.color := by
  classical
  cases a with
  | leaf p mp xp =>
    cases b with
    | leaf q mq yq =>
      apply iff_of_false _ (by simp [Role.color,pairBit])
      intro e
      exact diff (congrArg some (S.leaves_eq_of_overlap mp mq (S.zero_propagate mp e xp yq.1) yq))
    | active my ay =>
      apply iff_of_false _ (by simp [Role.color,pairBit])
      intro e
      exact diff (congrArg some (S.leaves_eq_of_overlap mp my xp ⟨xp.1,e.symm⟩))
    | idle my iy =>
      have miss : ¬ G.Adj x y := fun e => iy ⟨x,xp.1,e.symm⟩
      by_cases flag : seesActive S y <;> simp [Role.color,pairBit,flag,miss]
  | active mx ax =>
    cases b with
    | leaf q mq yq =>
      apply iff_of_false _ (by simp [Role.color,pairBit])
      intro e
      exact diff (congrArg some (S.leaves_eq_of_overlap mx mq ⟨yq.1,e⟩ yq))
    | active my ay =>
      exact iff_of_true (S.active_join mx my ax ay (fun eq => diff (congrArg some eq))) (by simp [Role.color,pairBit])
    | idle my iy =>
      rw [idle_sees mx ax my iy]
      by_cases flag : seesActive S y <;> simp [Role.color,pairBit,flag]
  | idle mx ix =>
    cases b with
    | leaf q mq yq =>
      have miss : ¬ G.Adj x y := fun e => ix ⟨y,yq.1,e⟩
      by_cases flag : seesActive S x <;> simp [Role.color,pairBit,flag,miss]
    | active my ay =>
      rw [G.adj_comm,idle_sees my ay mx ix]
      by_cases flag : seesActive S x <;> simp [Role.color,pairBit,flag]
    | idle my iy => exact (diff rfl).elim

private theorem Role.leaf_mem {z : S.Outside} (r : Role S z) {B : Set S.Outside}
    (hb : r.block = some B) (hl : r.isLeaf = true) :
    z ∈ B ∧ ∃ p, S.mask p = 6 ∧ S.leaves p = B := by
  cases r with
  | leaf p mp hz =>
    obtain rfl : S.leaves p = B := Option.some.inj hb
    exact ⟨hz,p,mp,rfl⟩
  | active _ _ => contradiction
  | idle _ _ => contradiction

private theorem Role.middle_mask {z : S.Outside} (r : Role S z) (hl : r.isLeaf = false) :
    S.mask z = 6 := by cases r <;> first | assumption | contradiction

private theorem Role.active_leaves {z : S.Outside} (r : Role S z) {B : Set S.Outside}
    (hb : r.block = some B) (hl : r.isLeaf = false) : S.leaves z = B := by
  cases r with
  | active _ _ => exact Option.some.inj hb
  | leaf _ _ _ => contradiction
  | idle _ _ => contradiction

private theorem Role.none_mask {z : S.Outside} (r : Role S z) (hb : r.block = none) :
    S.mask z = 6 := by cases r <;> first | assumption | contradiction

/-- The subgraph on masks zero and six has width at most fifteen. Within a
neighborhood block the two sides form a complete join. Between distinct
blocks a four-color adjacency table suffices. -/
theorem residual_width (S : Anchor G) (conn : G.Connected) {m : ℕ} (K : SimpleGraph (Fin m))
    (v : Fin m ↪ S.Outside) (edges : ∀ i j, G.Adj (v i) (v j) ↔ K.Adj i j)
    (masks : ∀ i, S.mask (v i) = 0 ∨ S.mask (v i) = 6) : WidthAtMost K 15 := by
  let R (i : Fin m) := role S conn (masks i)
  apply width_of_blocks (w := 7) K (fun i => (R i).block) (fun i => (R i).color) pairBit (by decide)
  · intro x y diff; exact (edges x y).symm.trans ((R x).between (R y) diff)
  · intro j f b gr
    cases b with
    | none =>
      exact (S.middle_width _ (f.trans v) (fun i k => edges _ _) (fun i => (R _).none_mask (gr i))).mono (by decide)
    | some B =>
      let side (i : Fin j) := (R (f i)).isLeaf
      apply width_of_join_blocks (w := 5) _ side
      · intro x y ne
        apply (edges _ _).mp
        by_cases xl : side x = true
        · have yl : side y = false := by cases h : side y <;> simp_all
          have mem := ((R _).leaf_mem (gr x) xl).1
          have eq := (R _).active_leaves (gr y) yl
          exact (show v (f x) ∈ S.leaves (v (f y)) from eq.symm ▸ mem).2.symm
        · have xl' : side x = false := by cases h : side x <;> simp_all
          have yl : side y = true := by cases h : side y <;> simp_all
          have mem := ((R _).leaf_mem (gr y) yl).1
          have eq := (R _).active_leaves (gr x) xl'
          exact (show v (f y) ∈ S.leaves (v (f x)) from eq.symm ▸ mem).2
      · intro l g s hs
        cases s with
        | false =>
          exact S.middle_width _ ((g.trans f).trans v) (fun i k => edges _ _) (fun i => (R _).middle_mask (hs i))
        | true =>
          apply WidthAtMost.mono (u := 1) _ (by decide)
          apply width_of_cluster
          intro x y z xy yz ne
          obtain ⟨hx,p,mp,hp⟩ := (R _).leaf_mem (gr (g x)) (hs x)
          have hy := ((R _).leaf_mem (gr (g y)) (hs y)).1
          have hz := ((R _).leaf_mem (gr (g z)) (hs z)).1
          rw [← hp] at hx hy hz
          apply (edges _ _).mp
          exact S.leaves_transitive mp hx hy hz ((edges _ _).mpr xy) ((edges _ _).mpr yz)
            (v.injective.ne (f.injective.ne (g.injective.ne ne)))


end PathFourClasses.Anchor

namespace FourVertexPath

open SimpleGraph Matrix OMA.S_arxiv_2008_00561 LayoutOperations
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)}

private noncomputable def closed (G : SimpleGraph (Fin n)) (x : Fin n) : Finset (Fin n) :=
  insert x (G.neighborFinset x)

private theorem mem_closed {x y : Fin n} : y ∈ closed G x ↔ y = x ∨ G.Adj x y := by
  simp [closed]

/-- In a P₄-pivot-minor-free graph, adjacent vertices have comparable closed
neighborhoods. Two witnesses to incomparability give a four-cycle or a path. -/
theorem nested (hn : ¬ HasPathPivotMinor G 4) {a b : Fin n} (e : G.Adj a b) :
    closed G a ⊆ closed G b ∨ closed G b ⊆ closed G a := by
  by_contra! h
  obtain ⟨x,hxa,hxb⟩ := Finset.not_subset.mp h.1
  obtain ⟨y,hyb,hya⟩ := Finset.not_subset.mp h.2
  simp only [mem_closed,not_or] at hxa hxb hyb hya
  have xa : G.Adj a x := hxa.resolve_left (fun eq => hxb.2 (eq ▸ e.symm))
  have yb : G.Adj b y := hyb.resolve_left (fun eq => hya.2 (eq ▸ e))
  have xy : x ≠ y := fun eq => hya.2 (eq ▸ xa)
  by_cases link : G.Adj x y
  · let f : Fin 4 → Fin n := ![x,b,a,y]
    have inj : Function.Injective f := by
      intro i j eq
      fin_cases i <;> fin_cases j <;> simp [f] at eq ⊢ <;> grind [xa.ne,yb.ne,e.ne]
    apply hn (PathCuts.hasFour_of_square ⟨⟨f,inj⟩,?_⟩)
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [f,xa,xa.symm,yb,yb.symm,e,e.symm,
        link,link.symm,hxb.2,hya.2,G.adj_comm x b,G.adj_comm y a] <;> decide
  · let f : Fin 4 → Fin n := ![x,a,b,y]
    have inj : Function.Injective f := by
      intro i j eq
      fin_cases i <;> fin_cases j <;> simp [f] at eq ⊢ <;> grind [xa.ne,yb.ne,e.ne]
    apply hn ⟨G,.refl,⟨f,inj⟩,?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [f,xa,xa.symm,yb,yb.symm,e,e.symm,
        link,hxb.2,hya.2,G.adj_comm y x,G.adj_comm x b,G.adj_comm y a]

/-- A maximum closed neighborhood in a connected graph of this class contains
every vertex, since it is closed under moving along edges. -/
theorem exists_universal (hn : ¬ HasPathPivotMinor G 4) (conn : G.Connected) :
    ∃ r, G.IsUniversal r := by
  have := conn.nonempty
  obtain ⟨r,_,maximal⟩ := Finset.univ.exists_max_image (fun x => (closed G x).card) Finset.univ_nonempty
  have covers (x : Fin n) (edge : G.Adj r x) : closed G x ⊆ closed G r := by
    rcases nested hn edge with sub | sub
    · exact (Finset.eq_of_subset_of_card_le sub (maximal x (Finset.mem_univ _))).symm.subset
    · exact sub
  refine ⟨r,fun {y} ne => ?_⟩
  have reach := (reachable_iff_reflTransGen r y).mp (conn r y)
  have every : y ∈ closed G r := by
    clear ne
    induction reach with
    | refl => exact mem_closed.mpr (Or.inl rfl)
    | tail _ edge ih =>
      rcases mem_closed.mp ih with rfl | adj
      · exact mem_closed.mpr (Or.inr edge)
      · exact covers _ adj (mem_closed.mpr (Or.inr edge))
  exact (mem_closed.mp every).resolve_left ne.symm

private def dartRows : Fin 5 → Fin 32 := ![30,13,3,3,1]
private def dart (i j : Fin 5) : Bool := (dartRows i).val.testBit j.val

private theorem dart_forces_four (f : Fin 5 ↪ Fin n)
    (repr : ∀ i j, G.Adj (f i) (f j) ↔ dart i j = true) : HasPathPivotMinor G 4 := by
  let S := G.comap f
  apply PathCuts.hasPath_of_induced (Embedding.comap f G)
  have h : ∀ i j, S.Adj i j ↔ dart i j = true := repr
  have h₁ := PathCuts.local_table S _ h 1
  have h₂ := PathCuts.local_table _ _ h₁ 2
  have h₃ := PathCuts.local_table _ _ h₂ 1
  let p : Fin 4 ↪ Fin 5 := ⟨![3,2,0,4],by decide⟩
  refine ⟨_,.single ⟨1,2,(h 1 2).mpr (by decide),rfl⟩,p,fun i j => (h₃ _ _).trans ?_⟩
  exact (by decide : ∀ i j : Fin 4,
    PathCuts.toggleTable (PathCuts.toggleTable (PathCuts.toggleTable dart 1) 2) 1 (p i) (p j) = true ↔
      i.val+1 = j.val ∨ j.val+1 = i.val) i j

/-- After removing universal vertices, no induced three-vertex path remains.
Such a path, a universal vertex, and a nonneighbor of its center induce a dart. -/
theorem cluster_after_universals (hn : ¬ HasPathPivotMinor G 4) {r : Fin n} (univ : G.IsUniversal r)
    {a b c : Fin n} (non : ¬ G.IsUniversal b) (ab : G.Adj a b) (bc : G.Adj b c) :
    a = c ∨ G.Adj a c := by
  by_contra! miss
  obtain ⟨d,bd,absent⟩ : ∃ d, b ≠ d ∧ ¬ G.Adj b d := by simpa [IsUniversal] using non
  have dominates {x y : Fin n} (bx : G.Adj b x) (by' : G.Adj b y) (xy : x ≠ y)
      (noedge : ¬ G.Adj x y) : closed G x ⊆ closed G b := by
    apply (nested hn bx).resolve_left
    intro sub
    exact noedge ((mem_closed.mp (sub (mem_closed.mpr (Or.inr by')))).resolve_left xy.symm)
  have adom := dominates ab.symm bc miss.1 miss.2
  have cdom := dominates bc ab.symm miss.1.symm (fun e => miss.2 e.symm)
  have outside : d ∉ closed G b := fun h => ((mem_closed.mp h).resolve_left bd.symm) |> absent
  have da : d ∉ closed G a := fun h => outside (adom h)
  have dc : d ∉ closed G c := fun h => outside (cdom h)
  simp only [mem_closed,not_or] at da dc
  have rb : r ≠ b := fun eq => non (eq ▸ univ)
  have ra : r ≠ a := fun eq => miss.2 (eq ▸ univ (eq ▸ miss.1))
  have rc : r ≠ c := fun eq => miss.2 ((eq ▸ univ (eq ▸ miss.1.symm)).symm)
  have rd : r ≠ d := fun eq => absent ((eq ▸ univ (eq ▸ bd.symm)).symm)
  let f : Fin 5 → Fin n := ![r,b,a,c,d]
  have inj : Function.Injective f := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp [f] at eq ⊢ <;> grind [ab.ne,bc.ne]
  apply hn (dart_forces_four ⟨f,inj⟩ ?_)
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [f,univ ra,univ rb,univ rc,univ rd,
      (univ ra).symm,(univ rb).symm,(univ rc).symm,(univ rd).symm,ab,ab.symm,bc,bc.symm,
      da.2,dc.2,absent,miss.2,G.adj_comm d a,G.adj_comm d c,G.adj_comm d b,G.adj_comm c a] <;> decide

/-- The nonuniversal vertices of each clique have identical closed neighborhoods. -/
private theorem same_closed (hn : ¬ HasPathPivotMinor G 4) {r : Fin n} (u : G.IsUniversal r)
    {x y : Fin n} (nx : ¬ G.IsUniversal x) (ny : ¬ G.IsUniversal y) (xy : G.Adj x y) :
    closed G x = closed G y := by
  have sub {a b : Fin n} (na : ¬ G.IsUniversal a) (ab : G.Adj a b) : closed G a ⊆ closed G b := by
    intro z hz
    rcases mem_closed.mp hz with rfl | az
    · exact mem_closed.mpr (Or.inr ab.symm)
    · exact mem_closed.mpr ((cluster_after_universals hn u na az.symm ab).imp_right Adj.symm)
  exact Finset.Subset.antisymm (sub nx xy) (sub ny xy.symm)

/-- Place the universal clique first, followed by the remaining cliques in
contiguous blocks. At a cut, the only extra rectangle joins universal vertices
on the left to nonuniversal vertices on the right. -/
theorem width_two (G : SimpleGraph (Fin n)) (hn : ¬ HasPathPivotMinor G 4) : WidthAtMost G 2 := by
  apply of_connected (k := 4) _ G hn
  intro m H conn noFour
  classical
  obtain ⟨r,u⟩ := exists_universal noFour conn
  let code := Fintype.equivFin (Finset (Fin m))
  let key (v : Fin m) : ℕ := if H.IsUniversal v then 0 else (code (closed H v)).val + 1
  have zero (v : Fin m) : key v = 0 ↔ H.IsUniversal v := by
    by_cases h : H.IsUniversal v <;> simp [key,h]
  have equal {x y : Fin m} (ne : x ≠ y) (nx : ¬ H.IsUniversal x) (ny : ¬ H.IsUniversal y) :
      key x = key y ↔ H.Adj x y := by
    simp only [key,if_neg nx,if_neg ny,Nat.add_right_cancel_iff,Fin.val_inj,code.injective.eq_iff]
    constructor
    · intro eq
      have hy : y ∈ closed H y := mem_closed.mpr (Or.inl rfl)
      exact (mem_closed.mp (eq.symm ▸ hy)).resolve_left ne.symm
    · exact same_closed noFour u nx ny
  let order := Tuple.sort key
  let K : SimpleGraph (Fin m) := SimpleGraph.fromRel fun x y => key x = key y
  have adjK (x y : Fin m) (ne : x ≠ y) : K.Adj x y ↔ key x = key y := by
    simp [K,SimpleGraph.fromRel_adj,ne,or_iff_left_of_imp (Eq.symm : key y = key x → key x = key y)]
  refine ⟨order,fun k _ => ?_⟩
  let : DecidableRel K.Adj := Classical.decRel _
  let A : Matrix (Fin m) (Fin m) (ZMod 2) := Matrix.of fun i j =>
    if i.val < k ∧ k ≤ j.val ∧ K.Adj (order i) (order j) then 1 else 0
  let L (i : Fin m) : ZMod 2 := if i.val < k ∧ key (order i) = 0 then 1 else 0
  let R (j : Fin m) : ZMod 2 := if k ≤ j.val ∧ key (order j) ≠ 0 then 1 else 0
  have small : A.rank ≤ 1 := PathCuts.rank_le_one_of_clique_labels K key adjK k
  have matrix : (Matrix.of fun i j : Fin m =>
      if i.val < k ∧ k ≤ j.val ∧ H.Adj (order i) (order j) then (1 : ZMod 2) else 0) =
      A + vecMulVec L R := by
    ext i j
    by_cases hi : i.val < k <;> by_cases hj : k ≤ j.val
    all_goals try solve | simp [A,L,R,vecMulVec,hi,hj]
    have ij : i < j := by omega
    have ne := order.injective.ne ij.ne
    have le : key (order i) ≤ key (order j) := Tuple.monotone_sort key ij.le
    by_cases zi : key (order i) = 0
    · have edge := ((zero _).mp zi) ne
      by_cases zj : key (order j) = 0
      · simp [A,L,R,vecMulVec,hi,hj,adjK _ _ ne,zi,zj,edge]
      · simp [A,L,R,vecMulVec,hi,hj,adjK _ _ ne,zi,zj,Ne.symm zj,edge]
    · have zj : key (order j) ≠ 0 := by omega
      have eq := equal ne (fun h => zi ((zero _).mpr h)) (fun h => zj ((zero _).mpr h))
      simp [A,L,R,vecMulVec,hi,hj,adjK _ _ ne,eq,zi]
  unfold cutRank
  rw [matrix]
  exact (PathCuts.rank_add_le A _).trans (Nat.add_le_add small (rank_vecMulVec_le L R))

theorem width_two_of_le_four {k : ℕ} (hk : k ≤ 4) (G : SimpleGraph (Fin n))
    (hn : ¬ HasPathPivotMinor G k) : WidthAtMost G 2 :=
  width_two G (fun h => hn (PathCuts.hasPath_of_le hk h))


end FourVertexPath

namespace FiveVertexPath

open OMA.S_arxiv_2008_00561 PathAttachments

/-- Edges of the tree with three arms of lengths one, two and two. -/
def subdividedClaw : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel fun i j =>
    (i = 0 ∧ (j = 1 ∨ j = 2 ∨ j = 3)) ∨ (i = 2 ∧ j = 4) ∨ (i = 3 ∧ j = 5)

private instance : DecidableRel subdividedClaw.Adj := fun i j => by
  unfold subdividedClaw
  change Decidable (i ≠ j ∧ _)
  infer_instance

/-- Pivot on 12 in the complement of the subdivided claw. The vertices
3,1,5,0,4 then induce a path in that order. -/
theorem hasFive_of_compl_subdividedClaw {n : ℕ} {G : SimpleGraph (Fin n)}
    (copy : subdividedClawᶜ ↪g G) : HasPathPivotMinor G 5 := by
  apply PathCuts.hasPath_of_induced copy
  let a : Table 6 := fun i j => decide (subdividedClawᶜ.Adj i j)
  exact certificate_sound _ a (by simp [a]) ⟨some (1,2), ![3,1,5,0,4]⟩ (by decide)

/-- The complement of every P₅-pivot-minor-free host excludes the subdivided claw. -/
theorem complement_excludes_subdividedClaw {n : ℕ} (G : SimpleGraph (Fin n))
    (hn : ¬ HasPathPivotMinor G 5) : IsEmpty (subdividedClaw ↪g Gᶜ) := by
  refine ⟨fun f => hn (hasFive_of_compl_subdividedClaw ?_)⟩
  simpa only [compl_compl] using SimpleGraph.Embedding.complEquiv f


end FiveVertexPath

namespace FiveVertexPath

open SimpleGraph OMA.S_arxiv_2008_00561 ObstructionCores LayoutOperations

/-- Every induced path realizes the distance between its endpoints. This is
the induced-path characterization of distance-hereditary graphs. -/
def IsometricPaths {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ (m : ℕ) (f : pathGraph (m+1) ↪g G), G.edist (f 0) (f (Fin.last m)) = m

private def extra (b c : Bool) : Fin 5 → Bool := ![true,b,c,true,false]

private def shortcutEdge (b c : Bool) (i j : Fin 5) : Bool :=
  if i = 4 then extra b c j else if j = 4 then extra b c i
  else decide (i.val+1 = j.val ∨ j.val+1 = i.val)

private def shortcutShape : Bool → Bool → Shape
  | false,false => .pentagon
  | true,true => .gem
  | _,_ => .house

private def labels : Bool → Bool → Fin 5 → Fin 5
  | false,true => ![2,4,0,1,3]
  | true,false => ![1,4,3,2,0]
  | _,_ => id

private theorem labels_ok : ∀ b c : Bool, Function.Injective (labels b c) ∧
    ∀ i j, shortcutEdge b c (labels b c i) (labels b c j) = bit (row (shortcutShape b c) i) j := by decide

/-- A common neighbor of the endpoints of an induced three-edge path makes a
pentagon, a house or a gem according to its two interior adjacencies. -/
private theorem core_of_shortcut {n : ℕ} {G : SimpleGraph (Fin n)} (f : pathGraph 4 ↪g G)
    {z : Fin n} (hz0 : G.Adj (f 0) z) (hz3 : G.Adj (f 3) z) : Nonempty (Core G) := by
  classical
  have edges (i j : Fin 4) := f.map_adj_iff.trans (pathGraph_adj (u := i) (v := j))
  have distinct (i : Fin 4) : f i ≠ z := by
    fin_cases i
    · exact hz0.ne
    · rintro rfl; exact (by decide : ¬ ((3:Fin 4).val+1 = (1:Fin 4).val ∨ (1:Fin 4).val+1 = (3:Fin 4).val)) ((edges _ _).mp hz3)
    · rintro rfl; exact (by decide : ¬ ((0:Fin 4).val+1 = (2:Fin 4).val ∨ (2:Fin 4).val+1 = (0:Fin 4).val)) ((edges _ _).mp hz0)
    · exact hz3.ne
  let points : Fin 5 → Fin n := ![f 0,f 1,f 2,f 3,z]
  have inj : Function.Injective points := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [points] at h ⊢ <;> grind [f.injective.eq_iff]
  let b := decide (G.Adj (f 1) z)
  let c := decide (G.Adj (f 2) z)
  have repr (i j : Fin 5) : G.Adj (points i) (points j) ↔ shortcutEdge b c i j := by
    fin_cases i <;> fin_cases j <;>
      simp [points,shortcutEdge,extra,b,c,edges,hz0,hz3,
        G.adj_comm z (f 0),G.adj_comm z (f 1),G.adj_comm z (f 2),G.adj_comm z (f 3)]
  obtain ⟨hl,shape⟩ := labels_ok b c
  exact ⟨⟨shortcutShape b c,⟨points ∘ labels b c,inj.comp hl⟩,fun i j => by
    change G.Adj (points (labels b c i)) (points (labels b c j)) ↔ _
    rw [repr,shape]⟩⟩

private theorem short_of_no_five {n m : ℕ} {G : SimpleGraph (Fin n)}
    (hn : ¬ HasPathPivotMinor G 5) (f : pathGraph (m+1) ↪g G) : m ≤ 3 := by
  by_contra! h
  let first : Fin 5 ↪ Fin (m+1) := Fin.castLEEmb (by omega)
  apply hn
  refine ⟨G,.refl,first.trans f.toEmbedding,fun i j => ?_⟩
  exact f.map_adj_iff.trans (pathGraph_adj (u := first i) (v := first j))

/-- The no-core branch is distance-hereditary directly: paths with at least
four edges contain P₅, and a shortcut on three edges creates a core. -/
theorem isometric_of_no_core {n : ℕ} {G : SimpleGraph (Fin n)} (hn : ¬ HasPathPivotMinor G 5)
    (none : IsEmpty (Core G)) : IsometricPaths G := by
  intro m f
  have bound := short_of_no_five hn f
  interval_cases m
  · simp
  · exact edist_eq_one_iff_adj.mpr (f.map_adj_iff.mpr (pathGraph_adj.mpr (by decide)))
  · apply edist_eq_two_iff.mpr
    exact ⟨f.injective.ne (by decide),fun h => (by rw [pathGraph_adj]; decide : ¬ (pathGraph 3).Adj 0 2) (f.map_adj_iff.mp h),
      f 1,f.map_adj_iff.mpr (pathGraph_adj.mpr (by decide)),f.map_adj_iff.mpr (pathGraph_adj.mpr (by decide))⟩
  · have step (i j : Fin 4) (h : i.val+1 = j.val) : G.Adj (f i) (f j) :=
      f.map_adj_iff.mpr (pathGraph_adj.mpr (Or.inl h))
    let p : G.Walk (f 0) (f 3) := .cons (step 0 1 rfl) (.cons (step 1 2 rfl) (.cons (step 2 3 rfl) .nil))
    have top : G.edist (f 0) (f 3) ≤ 3 := p.edist_le
    have low : 2 < G.edist (f 0) (f 3) := by
      apply two_lt_edist_iff.mpr
      refine ⟨f.injective.ne (by decide),fun h => (by rw [pathGraph_adj]; decide : ¬ (pathGraph 4).Adj 0 3) (f.map_adj_iff.mp h),?_⟩
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨l,r⟩ := G.mem_commonNeighbors.mp hz
      exact none.false (core_of_shortcut f l r).some
    exact le_antisymm top ((ENat.natCast_add_one_le_iff (m := 2)).mpr low)

/-- The two width estimates from Theorems 1.5 (at k=5) and 1.10 of
Dabrowski et al. suffice for the five-vertex instance of the catalog problem.
They are explicit hypotheses of this reduction. -/
theorem five_of_width_bounds {d t : ℕ}
    (distance_bound : ∀ {m : ℕ} (H : SimpleGraph (Fin m)), H.Connected →
      IsometricPaths H → ¬ HasPathPivotMinor H 5 → WidthAtMost H d)
    (triangle_bound : ∀ {m : ℕ} (H : SimpleGraph (Fin m)), H.CliqueFree 3 →
      IsEmpty (subdividedClaw ↪g H) → WidthAtMost H t)
    {n : ℕ} (G : SimpleGraph (Fin n)) (hn : ¬ HasPathPivotMinor G 5) :
    WidthAtMost G (max d (t+1)) := by
  refine of_connected (k := 5) ?_ G hn
  intro m H conn noPath
  by_cases cores : Nonempty (Core H)
  · obtain ⟨S⟩ := cores
    have comp := triangle_bound Hᶜ (S.complement_triangle_free noPath conn)
      (complement_excludes_subdividedClaw H noPath)
    obtain ⟨order,h⟩ := width_of_complement comp
    exact ⟨order,fun k hk => (h k hk).trans (Nat.le_max_right _ _)⟩
  · have iso := isometric_of_no_core noPath (not_nonempty_iff.mp cores)
    obtain ⟨order,h⟩ := distance_bound H conn iso noPath
    exact ⟨order,fun k hk => (h k hk).trans (Nat.le_max_left _ _)⟩


end FiveVertexPath

namespace PentagonReduction

open OMA.S_arxiv_2008_00561 ObstructionCores LayoutOperations FiveVertexPath

private def table (s : Shape) (i j : Fin 5) : Bool := bit (row s i) j

private theorem table_symm : ∀ s i j, table s i j = table s j i := by
  intro s
  cases s <;> decide

private theorem table_diag : ∀ s i, table s i i = false := by
  intro s
  cases s <;> decide

def model (s : Shape) : SimpleGraph (Fin 5) where
  Adj i j := table s i j = true
  symm := ⟨fun i j h => (table_symm s j i).trans h⟩
  loopless := ⟨fun i h => by simp [table_diag] at h⟩

private abbrev pivotAt (G : SimpleGraph (Fin 5)) (u v : Fin 5) :=
  localComplement (localComplement (localComplement G u) v) u

private def pivotRows (a : PathAttachments.Table 5) (u v : Fin 5) :=
  PathCuts.toggleTable (PathCuts.toggleTable (PathCuts.toggleTable a u) v) u

private theorem pivot_rows (G : SimpleGraph (Fin 5)) (a : PathAttachments.Table 5)
    (h : ∀ i j, G.Adj i j ↔ a i j = true) (u v : Fin 5) :
    ∀ i j, (pivotAt G u v).Adj i j ↔ pivotRows a u v i j = true :=
  PathCuts.local_table _ _ (PathCuts.local_table _ _ (PathCuts.local_table _ _ h u) v) u

/-- A house becomes a pentagon after pivoting on edge 23. A gem becomes a
pentagon after pivoting first on 01 and then on 23. -/
private theorem model_to_pentagon (s : Shape) : ∃ T, Relation.ReflTransGen IsPivot (model s) T ∧
    Nonempty (model .pentagon ↪g T) := by
  cases s with
  | pentagon => exact ⟨_,.refl,⟨RelEmbedding.refl _⟩⟩
  | house =>
    let f : Fin 5 ↪ Fin 5 := ⟨![0,2,3,1,4],by decide⟩
    have h := pivot_rows (model .house) (table .house) (fun _ _ => Iff.rfl) 2 3
    refine ⟨_,.single ⟨2,3,(show table .house 2 3 = true from rfl),rfl⟩,⟨⟨f,?_⟩⟩⟩
    exact fun {i j} => (h (f i) (f j)).trans (((by decide) :
      ∀ i j, pivotRows (table .house) 2 3 (f i) (f j) = true ↔ table .pentagon i j = true) i j)
  | gem =>
    let f : Fin 5 ↪ Fin 5 := ⟨![0,1,4,2,3],by decide⟩
    let T := pivotAt (model .gem) 0 1
    have first : IsPivot (model .gem) T := ⟨0,1,(show table .gem 0 1 = true from rfl),rfl⟩
    have h := pivot_rows (model .gem) (table .gem) (fun _ _ => Iff.rfl) 0 1
    have second : IsPivot T (pivotAt T 2 3) := ⟨2,3,(h 2 3).mpr (by decide),rfl⟩
    have last := pivot_rows T _ h 2 3
    refine ⟨_,(Relation.ReflTransGen.single first).tail second,⟨⟨f,?_⟩⟩⟩
    exact fun {i j} => (last (f i) (f j)).trans (((by decide) :
      ∀ i j, pivotRows (pivotRows (table .gem) 0 1) 2 3 (f i) (f j) = true ↔
        table .pentagon i j = true) i j)

theorem core_to_pentagon {n : ℕ} {G : SimpleGraph (Fin n)} (S : Core G) :
    ∃ H, Relation.ReflTransGen IsPivot G H ∧ Nonempty (model .pentagon ↪g H) := by
  let f : model S.shape ↪g G := ⟨S.vertex, fun {i j} => S.core i j⟩
  obtain ⟨T,chain,⟨p⟩⟩ := model_to_pentagon S.shape
  obtain ⟨H,steps,⟨g⟩⟩ := PathCuts.lift_pivots f chain
  exact ⟨H,steps,⟨p.trans g⟩⟩

/-- It suffices to bound connected distance-hereditary hosts and connected
hosts with an induced pentagon. Both bounds concern P₅-pivot-minor-free graphs. -/
theorem five_of_pentagon_and_isometric {d p : ℕ}
    (distance_bound : ∀ {m : ℕ} (H : SimpleGraph (Fin m)), H.Connected →
      IsometricPaths H → ¬ HasPathPivotMinor H 5 → WidthAtMost H d)
    (pentagon_bound : ∀ {m : ℕ} (H : SimpleGraph (Fin m)), H.Connected →
      (model .pentagon ↪g H) → ¬ HasPathPivotMinor H 5 → WidthAtMost H p)
    {n : ℕ} (G : SimpleGraph (Fin n)) (hn : ¬ HasPathPivotMinor G 5) :
    WidthAtMost G (max d p) := by
  refine of_connected (k := 5) ?_ G hn
  intro m H conn noPath
  by_cases cores : Nonempty (Core H)
  · obtain ⟨J,chain,⟨copy⟩⟩ := core_to_pentagon cores.some
    have hJ : ¬ HasPathPivotMinor J 5 := by
      rintro ⟨T,next,path⟩
      exact noPath ⟨T,chain.trans next,path⟩
    obtain ⟨order,bound⟩ := pentagon_bound J (PathCuts.connected_of_pivots conn chain) copy hJ
    exact ⟨order,fun k hk => (PathCuts.cutRank_of_pivots chain order k) ▸
      (bound k hk).trans (Nat.le_max_right d p)⟩
  · obtain ⟨order,bound⟩ := distance_bound H conn
      (isometric_of_no_core noPath (not_nonempty_iff.mp cores)) noPath
    exact ⟨order,fun k hk => (bound k hk).trans (Nat.le_max_left d p)⟩


end PentagonReduction

namespace MultipartiteOrder

/-- An orientation of all pairs of distinct colors, with no directed cycles
of length three or four. -/
structure Orientation (n : ℕ) (α : Type*) where
  kind : Fin n → α
  precedes : Fin n → Fin n → Prop
  different : ∀ {x y}, precedes x y → kind x ≠ kind y
  reverse_iff : ∀ {x y}, kind x ≠ kind y → (precedes y x ↔ ¬ precedes x y)
  no_triangle : ∀ {x y z}, precedes x y → precedes y z → precedes z x → False
  no_square : ∀ {x y z w}, precedes x y → precedes y z → precedes z w → precedes w x → False

variable {n : ℕ} {α : Type*}

/-- Complete the orientation by adding within-type comparisons witnessed by
a two-edge directed path. Three- and four-cycle exclusion makes it transitive. -/
private def prior (S : Orientation n α) (a b : Fin n) : Prop :=
  S.precedes a b ∨ (S.kind a = S.kind b ∧ ∃ c, S.precedes a c ∧ S.precedes c b)

private theorem prior_edge (S : Orientation n α)
    {x y z : Fin n} (xy : prior S x y) (yz : S.precedes y z) (ne : S.kind x ≠ S.kind z) :
    S.precedes x z := by
  by_contra absent
  have zx := (S.reverse_iff ne).mpr absent
  rcases xy with h | ⟨_,u,xu,uy⟩
  · exact S.no_triangle h yz zx
  · exact S.no_square xu uy yz zx

private theorem prior_trans (S : Orientation n α)
    {x y z : Fin n} (xy : prior S x y) (yz : prior S y z) : prior S x z := by
  rcases yz with edge | ⟨same,u,yu,uz⟩
  · by_cases ne : S.kind x = S.kind z
    · rcases xy with h | ⟨h,_⟩
      · exact Or.inr ⟨ne,y,h,edge⟩
      · exact False.elim ((S.different edge) (h.symm.trans ne))
    · exact Or.inl (prior_edge S xy edge ne)
  · by_cases eq : S.kind x = S.kind z
    · have ne : S.kind x ≠ S.kind u := fun h => (S.different yu) (same.trans (eq.symm.trans h))
      exact Or.inr ⟨eq,u,prior_edge S xy yu ne,uz⟩
    · have yx : S.kind x ≠ S.kind y := fun h => eq (h.trans same)
      have edge := xy.resolve_right (fun h => yx h.1)
      by_contra absent
      have zx := (S.reverse_iff eq).mpr (fun h => absent (Or.inl h))
      exact S.no_square edge yu uz zx

/-- In a multipartite tournament with no directed triangles or squares,
sorting by the number of strict predecessors extends every directed edge. -/
theorem exists_order (S : Orientation n α) :
    ∃ order : Equiv.Perm (Fin n), ∀ i j, i < j → S.kind (order i) ≠ S.kind (order j) →
      S.precedes (order i) (order j) := by
  classical
  let pred (v : Fin n) := Finset.univ.filter fun u => prior S u v
  let score := fun v => (pred v).card
  have irrefl (v : Fin n) : ¬ prior S v v := by
    rintro (h | ⟨_,u,vu,uv⟩)
    · exact S.different h rfl
    · exact (S.reverse_iff (S.different vu)).mp uv vu
  have strict {x y : Fin n} (h : S.precedes x y) : score x < score y := by
    apply Finset.card_lt_card
    have sub : pred x ⊆ pred y := by
      intro z hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, prior_trans S (Finset.mem_filter.mp hz).2 (Or.inl h)⟩
    apply (Finset.ssubset_iff_of_subset sub).mpr
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h⟩,
          fun mem => irrefl x (Finset.mem_filter.mp mem).2⟩
  let order := Tuple.sort score
  refine ⟨order,fun i j ij ne => ?_⟩
  have le : score (order i) ≤ score (order j) := Tuple.monotone_sort score ij.le
  by_contra absent
  exact (not_lt_of_ge le) (strict ((S.reverse_iff ne).mpr absent))

end MultipartiteOrder

namespace ThreePartiteLayouts

open SimpleGraph OMA.S_arxiv_2008_00561 Matrix LayoutOperations

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- The three independent classes in Theorem 5.8 of Dabrowski et al.
Every transversal triple has both an edge and a nonedge, and every
two classes induce a chain graph. Empty classes are allowed. -/
structure Nice (G : SimpleGraph (Fin n)) where
  color : Fin n → Fin 3
  independent : ∀ {x y}, color x = color y → ¬ G.Adj x y
  mixed : ∀ {x y z}, color x ≠ color y → color y ≠ color z → color z ≠ color x →
    ¬ ((G.Adj x y ↔ G.Adj y z) ∧ (G.Adj x y ↔ G.Adj z x))
  no_matching : ∀ {x y z w}, color x = color z → color y = color w → color x ≠ color y →
    G.Adj x y → G.Adj z w → ¬ G.Adj x w → ¬ G.Adj z y → False

def successor (a b : Fin 3) : Bool := decide (b = a+1)

private theorem opposite : ∀ a b, a ≠ b → successor b a = !(successor a b) := by decide

private theorem cyclic : ∀ a b c, a ≠ b → b ≠ c → c ≠ a →
    successor a b = successor b c ∧ successor a b = successor c a := by decide

private def before (S : Nice G) (x y : Fin n) : Prop :=
  S.color x ≠ S.color y ∧ (G.Adj x y ↔ successor (S.color x) (S.color y) = true)

private theorem reverse_iff (S : Nice G) {x y : Fin n} (ne : S.color x ≠ S.color y) :
    before S y x ↔ ¬ before S x y := by
  rw [before,before,G.adj_comm y x,opposite _ _ ne]
  cases successor (S.color x) (S.color y) <;> simp [ne,Ne.symm ne]

private theorem no_triangle (S : Nice G) {x y z : Fin n}
    (xy : before S x y) (yz : before S y z) (zx : before S z x) : False := by
  obtain ⟨eq₁,eq₂⟩ := cyclic _ _ _ xy.1 yz.1 zx.1
  apply S.mixed xy.1 yz.1 zx.1
  simp only [xy.2,yz.2,zx.2,← eq₁,← eq₂,iff_self,and_self]

private theorem no_square (S : Nice G) {x y z w : Fin n}
    (xy : before S x y) (yz : before S y z) (zw : before S z w) (wx : before S w x) : False := by
  by_cases xz : S.color x = S.color z
  · by_cases yw : S.color y = S.color w
    · have a := xy.2
      have b := yz.2
      have c := zw.2
      have d := wx.2
      rw [← xz,opposite _ _ xy.1] at b
      rw [← xz,← yw] at c
      rw [← yw,opposite _ _ xy.1] at d
      cases h : successor (S.color x) (S.color y) <;> simp [h] at a b c d
      · exact S.no_matching xz yw.symm (fun e => xy.1 (e.trans yw.symm)) d.symm b.symm a c
      · exact S.no_matching xz yw xy.1 a c (fun e => d e.symm) (fun e => b e.symm)
    · by_cases chord : before S y w
      · exact no_triangle S xy chord wx
      · exact no_triangle S yz zw ((reverse_iff S yw).mpr chord)
  · by_cases chord : before S x z
    · exact no_triangle S chord zw wx
    · exact no_triangle S xy yz ((reverse_iff S xz).mpr chord)

/-- In this order adjacency is read by moving forward one color modulo three. -/
theorem letter_order (S : Nice G) : ∃ order : Equiv.Perm (Fin n), ∀ i j, i < j →
    (G.Adj (order i) (order j) ↔ successor (S.color (order i)) (S.color (order j))) := by
  let R : MultipartiteOrder.Orientation n (Fin 3) :=
    ⟨S.color,before S,fun h => h.1,reverse_iff S,no_triangle S,no_square S⟩
  obtain ⟨order,h⟩ := MultipartiteOrder.exists_order R
  refine ⟨order,fun i j ij => ?_⟩
  by_cases same : S.color (order i) = S.color (order j)
  · have diag : ∀ a, successor a a = false := by decide
    simp [S.independent same,same,diag]
  · exact (show before S (order i) (order j) from h i j ij same).2

/-- Each cut factors through the three colors of its left endpoints. -/
theorem width_three (S : Nice G) : WidthAtMost G 3 := by
  obtain ⟨order,adj⟩ := letter_order S
  exact width_of_word G order S.color successor adj


end ThreePartiteLayouts

namespace PentagonClasses

open SimpleGraph PathAttachments ObstructionCores FiveVertexPath PentagonReduction ThreePartiteLayouts
open LayoutOperations

variable {n : ℕ} {H : SimpleGraph (Fin n)}

/-- An induced pentagon in a triangle-free graph with no induced S₁,₂,₂. -/
structure Setting (H : SimpleGraph (Fin n)) where
  cycle : model .pentagon ↪g H
  triangle_free : H.CliqueFree 3
  no_claw : IsEmpty (subdividedClaw ↪g H)

/-- The complement of a connected P₅-pivot-minor-free host containing a
pentagon has the required two exclusions. The same vertices in star order
form its induced pentagon. -/
def of_pentagon {G : SimpleGraph (Fin n)} (conn : G.Connected)
    (hn : ¬ OMA.S_arxiv_2008_00561.HasPathPivotMinor G 5) (C : model .pentagon ↪g G) : Setting Gᶜ := by
  let core : Core G := ⟨.pentagon,C.toEmbedding,fun _ _ => C.map_adj_iff⟩
  let p : Fin 5 ↪ Fin 5 := ⟨![0,2,4,1,3],by decide⟩
  refine ⟨⟨p.trans C.toEmbedding,fun {i j} => ?_⟩,
    core.complement_triangle_free hn conn,complement_excludes_subdividedClaw G hn⟩
  change Gᶜ.Adj (C (p i)) (C (p j)) ↔ _
  rw [G.compl_adj,C.map_adj_iff]
  simp only [ne_eq,C.injective.eq_iff,p.injective.eq_iff]
  exact (by decide : ∀ i j : Fin 5, (i ≠ j ∧ ¬ bit (row .pentagon (p i)) (p j) = true) ↔
    bit (row .pentagon i) j = true) i j

def HasMask (S : Setting H) (x : Fin n) (w : Fin 32) : Prop :=
  ∀ i, H.Adj (S.cycle i) x ↔ bit w i

private def sample {d : ℕ} (word : Fin d → Fin 32) (edges : Table d) : Table (5+d) :=
  let step : (Fin 5 ⊕ Fin d) → (Fin 5 ⊕ Fin d) → Bool
    | .inl i, .inl j => bit (row .pentagon i) j
    | .inr a, .inl i | .inl i, .inr a => bit (word a) i
    | .inr a, .inr b => edges a b
  fun i j => step (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)

private def clawEdge (i j : Fin 6) : Bool := (![14,1,17,33,4,8] i : ℕ).testBit j.val

private theorem represents_claw : ∀ i j, subdividedClaw.Adj i j ↔ clawEdge i j = true := by
  let : DecidableRel subdividedClaw.Adj := fun i j => by
    unfold subdividedClaw
    change Decidable (i ≠ j ∧ _)
    infer_instance
  decide

private inductive Obstruction (m : ℕ)
  | triangle (a b c : Fin m)
  | claw (points : Fin 6 → Fin m)

private def Obstruction.check {m : ℕ} (a : Table m) : Obstruction m → Bool
  | .triangle x y z => a x y && a x z && a y z
  | .claw p => decide (∀ i j, a (p i) (p j) = clawEdge i j)

private def vertices (S : Setting H) {d : ℕ} (points : Fin d → Fin n) (i : Fin (5+d)) : Fin n :=
  Sum.elim S.cycle points (finSumFinEquiv.symm i)

private theorem represents_sample (S : Setting H) {d : ℕ} (points : Fin d → Fin n) (word : Fin d → Fin 32)
    (edges : Table d) (masks : ∀ i, HasMask S (points i) (word i))
    (adj : ∀ i j, H.Adj (points i) (points j) ↔ edges i j) (i j : Fin (5+d)) :
    H.Adj (vertices S points i) (vertices S points j) ↔ sample word edges i j := by
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  simp only [vertices,sample,Equiv.symm_apply_apply]
  cases i with
  | inl i =>
    cases j with
    | inl j => exact S.cycle.map_adj_iff
    | inr j => exact masks j i
  | inr i =>
    cases j with
    | inl j => exact (H.adj_comm _ _).trans (masks i j)
    | inr j => exact adj i j

/-- Any adjacency-preserving realization of the claw is injective, since its six
open neighborhoods are distinct. This also handles repeated sample vertices. -/
private theorem impossible (S : Setting H) {d : ℕ} (points : Fin d → Fin n) (word : Fin d → Fin 32)
    (edges : Table d) (masks : ∀ i, HasMask S (points i) (word i))
    (adj : ∀ i j, H.Adj (points i) (points j) ↔ edges i j)
    (q : Obstruction (5+d)) (bad : q.check (sample word edges)) : False := by
  let f := vertices S points
  have repr (i j) : H.Adj (f i) (f j) ↔ sample word edges i j :=
    represents_sample S points word edges masks adj i j
  cases q with
  | triangle x y z =>
    obtain ⟨⟨xy,xz⟩,yz⟩ := (Bool.and_eq_true_iff.mp bad).imp_left Bool.and_eq_true_iff.mp
    exact S.triangle_free _ (is3Clique_triple_iff.mpr ⟨(repr _ _).mpr xy,(repr _ _).mpr xz,(repr _ _).mpr yz⟩)
  | claw p =>
    have h := of_decide_eq_true (show decide (∀ i j, sample word edges (p i) (p j) = clawEdge i j) = true from bad)
    have iso (i j : Fin 6) : H.Adj (f (p i)) (f (p j)) ↔ subdividedClaw.Adj i j := by
      rw [repr,h,represents_claw]
    have separate : ∀ i j, (∀ k, clawEdge i k = clawEdge j k) → i = j := by decide
    refine S.no_claw.false ⟨⟨f ∘ p,fun {i j} eq => separate i j (fun k => ?_)⟩,fun {i j} => iso i j⟩
    apply Bool.eq_iff_iff.mpr
    rw [← represents_claw,← represents_claw,← iso,← iso]
    exact (show f (p i) = f (p j) from eq) ▸ Iff.rfl

/-- For each position there is a singleton-neighbor class and a class
adjacent to both neighbors of that position on the cycle. -/
abbrev Kind := Bool × Fin 5

def mask : Kind → Fin 32
  | (false,i) => ![1,2,4,8,16] i
  | (true,i) => ![18,5,10,20,9] i

def InClass (S : Setting H) (x : Fin n) (k : Kind) := HasMask S x (mask k)

private def rotateVertex {d : ℕ} (t : Fin 5) (i : Fin (5+d)) : Fin (5+d) :=
  if h : i.val < 5 then (show Fin 5 from ⟨i.val,h⟩ + t).castLE (by omega) else i

private def Obstruction.rotate {d : ℕ} (q : Obstruction (5+d)) (t : Fin 5) : Obstruction (5+d) :=
  match q with
  | .triangle a b c => .triangle (rotateVertex t a) (rotateVertex t b) (rotateVertex t c)
  | .claw p => .claw (rotateVertex t ∘ p)
/-- The two relevant triples at position i. Both are taken in the original
triangle-free graph, so the two singleton classes of the second triple are complete to one another. -/
def groupKind (second : Bool) (i : Fin 5) : Fin 3 → Kind :=
  if second then ![(false,i),(false,i-1),(true,i+2)]
  else ![(false,i),(true,i+2),(true,i-2)]

private def tripleMask (second : Bool) (i : Fin 5) (a : Fin 3) : Fin 32 :=
  mask (groupKind second i a)

private def matchEdges (i j : Fin 4) : Bool := decide (i ≠ j ∧ i.val / 2 = j.val / 2)
private def emptyTriple (a b c : Fin 3) : Obstruction 8 :=
  match a.val,b.val,c.val with
  | 0,1,2 => .claw ![0,5,1,4,6,7]
  | 0,2,1 => .claw ![0,5,1,4,7,6]
  | 1,0,2 => .claw ![0,6,1,4,5,7]
  | 1,2,0 => .claw ![0,7,1,4,5,6]
  | 2,0,1 => .claw ![0,6,1,4,7,5]
  | 2,1,0 => .claw ![0,7,1,4,6,5]
  | _,_,_ => .triangle 0 0 0


private def matching (a b : Fin 3) : Obstruction 9 :=
  match a.val,b.val with
  | 0,1 => .claw ![0,4,5,7,6,8]
  | 0,2 => .claw ![0,1,5,7,6,8]
  | 1,0 => .claw ![0,4,6,8,5,7]
  | 1,2 => .claw ![1,0,5,7,6,8]
  | 2,0 => .claw ![0,1,6,8,5,7]
  | 2,1 => .claw ![1,0,6,8,5,7]
  | _,_ => .triangle 0 0 0


private def emptySecond (a b c : Fin 3) : Obstruction 8 :=
  match a.val,b.val,c.val with
  | 0,1,2 => .claw ![0,5,1,4,2,6]
  | 0,2,1 => .claw ![0,5,1,4,2,7]
  | 1,0,2 => .claw ![0,6,1,4,2,5]
  | 1,2,0 => .claw ![0,7,1,4,2,5]
  | 2,0,1 => .claw ![0,6,1,4,2,7]
  | 2,1,0 => .claw ![0,7,1,4,2,6]
  | _,_,_ => .triangle 0 0 0

private def matchingSecond (a b : Fin 3) : Obstruction 9 :=
  match a.val,b.val with
  | 0,1 => .claw ![0,1,5,7,6,8]
  | 0,2 => .claw ![0,4,5,7,6,8]
  | 1,0 => .claw ![0,1,6,8,5,7]
  | 1,2 => .claw ![1,0,6,8,5,7]
  | 2,0 => .claw ![0,4,6,8,5,7]
  | 2,1 => .claw ![1,0,5,7,6,8]
  | _,_ => .triangle 0 0 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem empty_bad : ∀ (s : Bool) i a b c, a ≠ b → b ≠ c → c ≠ a →
    (((if s then emptySecond else emptyTriple) a b c).rotate i).check
      (sample ![tripleMask s i a,tripleMask s i b,tripleMask s i c] (fun _ _ => false)) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem matching_bad : ∀ (s : Bool) i a b, a ≠ b →
    (((if s then matchingSecond else matching) a b).rotate i).check
      (sample ![tripleMask s i a,tripleMask s i b,tripleMask s i a,tripleMask s i b] matchEdges) := by decide

/-- Each of the two attachment triples at each of the five cyclic positions
induces a nice three-partite graph, including arbitrary induced restrictions. -/
def nice (S : Setting H) (s : Bool) (t : Fin 5) {m : ℕ} (f : Fin m ↪ Fin n) (color : Fin m → Fin 3)
    (profile : ∀ x, InClass S (f x) (groupKind s t (color x))) : Nice (H.comap f) := by
  have indep {x y : Fin m} (same : color x = color y) : ¬ H.Adj (f x) (f y) := by
    obtain ⟨i,hi⟩ := (by decide : ∀ s t a, ∃ i, bit (tripleMask s t a) i = true) s t (color x)
    exact fun e => S.triangle_free _ (is3Clique_triple_iff.mpr ⟨(profile x i).mpr hi,
      (profile y i).mpr (same ▸ hi),e⟩)
  refine ⟨color,fun eq => indep eq,?_,?_⟩
  · intro x y z xy yz zx h
    change (H.Adj (f x) (f y) ↔ H.Adj (f y) (f z)) ∧ (H.Adj (f x) (f y) ↔ H.Adj (f z) (f x)) at h
    by_cases e : H.Adj (f x) (f y)
    · exact S.triangle_free _ (is3Clique_triple_iff.mpr ⟨e,(h.2.mp e).symm,h.1.mp e⟩)
    · let v : Fin 3 → Fin m := ![x,y,z]
      apply impossible S (f ∘ v) _ _ _ _ _ (empty_bad s t _ _ _ xy yz zx)
      · intro i; fin_cases i <;> apply profile
      · intro i j
        have a := (not_congr h.1).mp e
        have b := (not_congr h.2).mp e
        fin_cases i <;> fin_cases j <;>
          simp [v,e,a,b,H.adj_comm (f y) (f x),H.adj_comm (f z) (f y),H.adj_comm (f x) (f z)]
  · intro x y z w xz yw xy a b c d
    change H.Adj (f x) (f y) at a
    change H.Adj (f z) (f w) at b
    change ¬ H.Adj (f x) (f w) at c
    change ¬ H.Adj (f z) (f y) at d
    let v : Fin 4 → Fin m := ![x,y,z,w]
    apply impossible S (f ∘ v) _ _ _ _ _ (matching_bad s t _ _ xy)
    · intro i
      fin_cases i
      · exact profile x
      · exact profile y
      · exact xz.symm ▸ profile z
      · exact yw.symm ▸ profile w
    · have xx := indep xz
      have yy := indep yw
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [v,a,a.symm,b,b.symm,c,d,xx,yy,
          H.adj_comm (f w) (f x),H.adj_comm (f y) (f z),H.adj_comm (f z) (f x),H.adj_comm (f w) (f y)] <;> decide

theorem width_three (S : Setting H) (s : Bool) (t : Fin 5) {m : ℕ} (f : Fin m ↪ Fin n) (color : Fin m → Fin 3)
    (profile : ∀ x, InClass S (f x) (groupKind s t (color x))) : WidthAtMost (H.comap f) 3 :=
  ThreePartiteLayouts.width_three (nice S s t f color profile)


private theorem classify_mask (S : Setting H) (x : Fin n) :
    HasMask S x 0 ∨ ∃ k, InClass S x k := by
  let C : Core H := ⟨.pentagon,S.cycle.toEmbedding,fun _ _ => S.cycle.map_adj_iff⟩
  let w := C.mask x
  have hw : HasMask S x w := fun i => (H.adj_comm _ _).trans (C.mask_spec x i)
  have cases : ∀ w : Fin 32, w = 0 ∨ (∃ k, w = mask k) ∨
      ∃ i j, bit w i = true ∧ bit w j = true ∧ bit (row .pentagon i) j = true := by decide
  rcases cases w with eq | ⟨k,eq⟩ | ⟨i,j,hi,hj,e⟩
  · exact Or.inl (eq ▸ hw)
  · exact Or.inr ⟨k,show HasMask S x (mask k) from eq ▸ hw⟩
  · exact (S.triangle_free _ (is3Clique_triple_iff.mpr ⟨S.cycle.map_adj_iff.mpr e,(hw i).mpr hi,(hw j).mpr hj⟩)).elim

/-- Adjacency between two classes. A missing table entry permits either value. -/
def prescribed (k l : Kind) : Option Bool :=
  let d := l.2-k.2
  if !k.1 && !l.1 then some (decide (d = 1 ∨ d = 4))
  else if k.1 && l.1 then (if d = 1 ∨ d = 4 then none else some false)
  else if d = 0 then some true else if d = 1 ∨ d = 4 then some false else none

private def pairEdges (e : Bool) (i j : Fin 2) := (i != j) && e

private def basePair (a b : Bool) (d : Fin 5) : Obstruction 7 :=
  match a,b,d.val with
  | false,false,0 => .triangle 0 5 6
  | false,false,1 => .claw ![0,5,1,4,6,3]
  | false,false,2 => .claw ![0,1,4,5,3,6]
  | false,false,3 => .claw ![0,4,1,5,2,6]
  | false,false,4 => .claw ![0,5,1,4,2,6]
  | false,true,0 => .claw ![1,6,0,2,5,3]
  | false,true,1 => .triangle 0 5 6
  | false,true,4 => .triangle 0 5 6
  | true,false,0 => .claw ![1,5,0,2,6,3]
  | true,false,1 => .triangle 1 5 6
  | true,false,4 => .triangle 4 5 6
  | true,true,0 => .triangle 1 5 6
  | true,true,2 => .triangle 1 5 6
  | true,true,3 => .triangle 4 5 6
  | _,_,_ => .triangle 0 0 0

private def boundary (a : Bool) : Obstruction 7 :=
  if a then .claw ![1,0,2,6,3,5] else .claw ![0,1,4,6,3,5]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem bad_pair : ∀ k l e, prescribed k l = some (!e) →
    ((basePair k.1 l.1 (l.2-k.2)).rotate k.2).check (sample ![mask k,mask l] (pairEdges e)) := by decide

private theorem pair_impossible (S : Setting H) {x y : Fin n} {a b : Fin 32} (hx : HasMask S x a)
    (hy : HasMask S y b) (e : Bool) (he : H.Adj x y ↔ e = true) (cert : Obstruction 7)
    (bad : cert.check (sample ![a,b] (pairEdges e))) : False := by
  let v : Fin 2 → Fin n := ![x,y]
  apply impossible S v _ _ _ _ cert bad
  · intro i; fin_cases i
    · exact hx
    · exact hy
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [v,pairEdges,H.adj_comm y x,he]

theorem adjacency_between_classes (S : Setting H) {x y : Fin n} {k l : Kind}
    (hx : InClass S x k) (hy : InClass S y l) {v : Bool} (hv : prescribed k l = some v) :
    H.Adj x y ↔ v = true := by
  classical
  by_contra absent
  let e := decide (H.Adj x y)
  have he : H.Adj x y ↔ e = true := by simp [e]
  have wrong : v = !e := by cases v <;> cases h : e <;> simp_all
  exact pair_impossible S hx hy e he _ (bad_pair k l e (wrong ▸ hv))

set_option maxRecDepth 8192 in
private theorem bad_boundary : ∀ k : Kind, ((boundary k.1).rotate k.2).check
    (sample ![0,mask k] (pairEdges true)) := by decide

/-- The nonzero classes are closed under taking neighbors. -/
theorem classified_neighbor (S : Setting H) {x y : Fin n} {k : Kind}
    (hx : InClass S x k) (e : H.Adj x y) : ∃ l, InClass S y l := by
  apply (classify_mask S y).resolve_left
  intro zero
  exact pair_impossible S zero hx true (by simp [e.symm]) _ (bad_boundary k)

private def isolatedEdge := sample ![0,0] (pairEdges true)

private theorem zero_edge (S : Setting H) {x y : Fin n} (hx : HasMask S x 0) (hy : HasMask S y 0)
    (e : H.Adj x y) : OMA.S_arxiv_2008_00561.HasPathPivotMinor Hᶜ 5 := by
  let v : Fin 2 → Fin n := ![x,y]
  let f := vertices S v
  have repr (i j) : H.Adj (f i) (f j) ↔ isolatedEdge i j := by
    refine represents_sample S v _ _ ?_ ?_ i j
    · intro l; fin_cases l
      · exact hx
      · exact hy
    · intro l m; fin_cases l <;> fin_cases m <;> simp [v,pairEdges,e,e.symm]
  have sep : ∀ i j, (∀ k, isolatedEdge i k = isolatedEdge j k) → i = j := by decide
  have inj : Function.Injective f := by
    intro i j h
    apply sep i j
    intro k
    apply Bool.eq_iff_iff.mpr
    rw [← repr,← repr,h]
  let emb : Fin 7 ↪ Fin n := ⟨f,inj⟩
  let t : Table 7 := fun i j => (i != j) && !(isolatedEdge i j)
  apply PathCuts.hasPath_of_induced (Embedding.comap emb Hᶜ)
  apply certificate_sound _ t _ ⟨some (0,5), ![1,4,3,5,6]⟩ (by decide)
  intro i j
  change Hᶜ.Adj (f i) (f j) ↔ _
  simp [H.compl_adj,t,repr,inj.eq_iff]

/-- Every nonisolated vertex belongs to one of the ten pentagon classes.
This includes the cycle vertices and does not require the complement to be connected. -/
theorem classified_of_neighbor (S : Setting H) (hn : ¬ OMA.S_arxiv_2008_00561.HasPathPivotMinor Hᶜ 5)
    {x y : Fin n} (e : H.Adj x y) : ∃ k, InClass S x k := by
  apply (classify_mask S x).resolve_left
  intro zero
  rcases classify_mask S y with zero' | ⟨k,hy⟩
  · exact hn (zero_edge S zero zero' e)
  · exact pair_impossible S zero hy true (by simp [e]) _ (bad_boundary k)

/-- A vertex of Wᵢ which misses a vertex of Wⱼ. -/
def Misses (S : Setting H) (x : Fin n) (j : Fin 5) : Prop :=
  ∃ y, InClass S y (true,j) ∧ ¬ H.Adj x y

private def threeEdges (ab ac bc : Bool) (i j : Fin 3) : Bool :=
  ![![false,ab,ac],![ab,false,bc],![ac,bc,false]] i j

private theorem three_impossible (S : Setting H) {x y z : Fin n} {k l m : Kind}
    (hx : InClass S x k) (hy : InClass S y l) (hz : InClass S z m)
    {ab ac bc : Bool} (xy : H.Adj x y ↔ ab) (xz : H.Adj x z ↔ ac) (yz : H.Adj y z ↔ bc)
    (q : Obstruction 8) (bad : q.check (sample ![mask k,mask l,mask m] (threeEdges ab ac bc))) : False := by
  let v : Fin 3 → Fin n := ![x,y,z]
  apply impossible S v _ _ _ _ _ bad
  · intro i; fin_cases i
    · exact hx
    · exact hy
    · exact hz
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [v,threeEdges,xy,xz,yz,H.adj_comm y x,H.adj_comm z x,H.adj_comm z y]

private theorem separated : ∀ i : Fin 5, prescribed (true,i-1) (true,i+1) = some false := by decide

private theorem wing_bad : ∀ i : Fin 5, ((Obstruction.claw ![0,6,4,7,5,2]).rotate i).check
    (sample ![mask (true,i),mask (true,i-1),mask (true,i+1)] (threeEdges false false false)) := by decide

/-- A W vertex has nonneighbors on at most one neighboring W class. -/
theorem one_side (S : Setting H) {x : Fin n} {i : Fin 5} (hx : InClass S x (true,i)) :
    ¬ (Misses S x (i-1) ∧ Misses S x (i+1)) := by
  rintro ⟨⟨y,hy,xy⟩,⟨z,hz,xz⟩⟩
  apply three_impossible S hx hy hz _ _ (adjacency_between_classes S hy hz (separated i)) _ (wing_bad i)
  · simp [xy]
  · simp [xz]

/-- Signed offsets from the singleton class Vᵢ. -/
def near (i : Fin 5) (right : Bool) : Fin 5 := if right then i+1 else i-1
def far (i : Fin 5) (right : Bool) : Fin 5 := if right then i+2 else i-2

private theorem close_rule : ∀ i r, prescribed (false,i) (true,near i r) = some false := by decide

private def closeCert (r : Bool) : Obstruction 8 :=
  if r then .claw ![0,4,5,7,6,2] else .claw ![0,1,5,7,6,3]

private theorem close_bad : ∀ i r, ((closeCert r).rotate i).check
    (sample ![mask (false,i),mask (true,far i r),mask (true,near i r)] (threeEdges true false false)) := by decide

/-- If Vᵢ meets a vertex of Wᵢ₊₂, that vertex sees every vertex of Wᵢ₊₁.
Reflection gives the assertion on the other side. -/
theorem singleton_neighbor (S : Setting H) {x y : Fin n} {i : Fin 5} {r : Bool}
    (hx : InClass S x (false,i)) (hy : InClass S y (true,far i r)) (xy : H.Adj x y) :
    ¬ Misses S y (near i r) := by
  rintro ⟨z,hz,yz⟩
  apply three_impossible S hx hy hz _ (adjacency_between_classes S hx hz (close_rule i r)) _ _ (close_bad i r)
  · simp [xy]
  · simp [yz]

private def independentCert (r : Bool) : Obstruction 8 :=
  if r then emptyTriple 0 1 2 else emptyTriple 0 2 1

private theorem independent_bad : ∀ i r, ((independentCert r).rotate i).check
    (sample ![mask (false,i),mask (true,far i r),mask (true,far i (!r))] (threeEdges false false false)) := by decide

/-- A neighbor in the W class that is complete across the other flank
determines the singleton vertex's adjacencies to the two noncentral pieces. -/
theorem complete_neighbor (S : Setting H) {x y : Fin n} {i : Fin 5} {r : Bool}
    (hx : InClass S x (false,i)) (xy : H.Adj x y)
    (full : ¬ Misses S y (far i (!r))) :
    (∀ w, InClass S w (true,far i (!r)) → ¬ H.Adj x w) ∧
    (∀ z, InClass S z (true,far i r) → Misses S z (far i (!r)) → H.Adj x z) := by
  have far_side (w : Fin n) (hw : InClass S w (true,far i (!r))) : ¬ H.Adj x w := by
    intro xw
    have yw : H.Adj y w := by
      by_contra absent
      exact full ⟨w,hw,absent⟩
    exact S.triangle_free _ (is3Clique_triple_iff.mpr ⟨xy,xw,yw⟩)
  refine ⟨far_side,fun z hz ⟨w,hw,zw⟩ => ?_⟩
  by_contra xz
  apply three_impossible S hx hz hw _ _ _ _ (independent_bad i r)
  · simp [xz]
  · simp [far_side w hw]
  · simp [zw]


end PentagonClasses

/-! The refinement of the five singleton and five double-neighbor classes
follows Proposition 5.10 of Dabrowski et al., *Tree Pivot-Minors and Linear
Rank-Width* (https://arxiv.org/abs/2008.00561). We encode the refined classes
as letters, verify all adjacencies between different groups, and combine the
ten local orders in the original graph. -/

namespace PentagonLayout

open SimpleGraph OMA.S_arxiv_2008_00561 LayoutOperations PentagonClasses

variable {n : ℕ} {H : SimpleGraph (Fin n)}

/-- In a double-neighbor class the sign designates the side on which a
nonneighbor occurs. In a singleton class it designates the side with a central neighbor. -/
abbrev Tag := Kind × Option Bool

private def centralNeighbor (S : Setting H) (x : Fin n) (i : Fin 5) (r : Bool) : Prop :=
  ∃ y, InClass S y (true,far i r) ∧ H.Adj x y ∧ ¬ Misses S y (far i (!r))

private def active (S : Setting H) (x : Fin n) : Kind → Bool → Prop
  | (true,i), r => Misses S x (near i r)
  | (false,i), r => centralNeighbor S x i r

private def Fits (S : Setting H) (x : Fin n) (t : Tag) : Prop :=
  InClass S x t.1 ∧ ∀ r, active S x t.1 r ↔ t.2 = some r

private theorem tag_exists (S : Setting H) {x : Fin n} {k : Kind} (hx : InClass S x k) :
    ∃ sign, Fits S x (k,sign) := by
  classical
  have unique : ¬ (active S x k false ∧ active S x k true) := by
    obtain ⟨b,i⟩ := k
    cases b
    · rintro ⟨⟨y,_,xy,full⟩,⟨z,hz,xz,_⟩⟩
      exact (complete_neighbor S (i := i) (r := false) hx xy full).1 z hz xz
    · exact one_side S hx
  by_cases l : active S x k false
  · have r : ¬ active S x k true := fun h => unique ⟨l,h⟩
    exact ⟨some false,hx,fun s => by cases s <;> simp [l,r]⟩
  · by_cases r : active S x k true
    · exact ⟨some true,hx,fun s => by cases s <;> simp [l,r]⟩
    · exact ⟨none,hx,fun s => by cases s <;> simp [l,r]⟩

private def block : Tag → Bool × Fin 5
  | ((false,i),none) => (false,i)
  | ((false,i),some true) => (true,i)
  | ((false,i),some false) => (true,i+1)
  | ((true,i),none) => (true,i-2)
  | ((true,i),some true) => (false,i-2)
  | ((true,i),some false) => (false,i+2)

private def letter : Tag → Fin 3
  | ((false,_),none) | ((false,_),some true) => 0
  | ((false,_),some false) | ((true,_),some true) => 1
  | _ => 2

private theorem block_kind : ∀ t, t.1 = groupKind (block t).1 (block t).2 (letter t) := by decide

private def allows (t u : Tag) (r e : Bool) : Bool := decide (
  (t.1.1 = true → u.1 = (true,near t.1.2 r) → e = false → t.2 = some r) ∧
  (t.1.1 = false → u.1 = (true,far t.1.2 r) →
    (u.2 = some (!r) → e = false) ∧ (t.2 = some (!r) → e = false) ∧
    (t.2 = some r → u.2 = some r → e = true) ∧ (e = true → u.2 ≠ some r → t.2 = some r)))

private theorem near_inner : ∀ i r, near (far i r) (!r) = near i r := by decide
private theorem near_outer : ∀ i r, near (far i r) r = far i (!r) := by decide

private theorem allowed (S : Setting H) {x y : Fin n} {t u : Tag} (ht : Fits S x t) (hu : Fits S y u)
    {e : Bool} (edge : H.Adj x y ↔ e = true) (r : Bool) : allows t u r e = true := by
  apply decide_eq_true
  constructor
  · intro dbl k off
    apply (ht.2 r).mp
    have base : t.1 = (true,t.1.2) := Prod.ext dbl rfl
    rw [base]
    exact ⟨y,k ▸ hu.1,fun h => Bool.noConfusion (off.symm.trans (edge.mp h))⟩
  · intro single k
    let i := t.1.2
    have base : t.1 = (false,i) := Prod.ext single rfl
    have vx : InClass S x (false,i) := base ▸ ht.1
    have wy : InClass S y (true,far i r) := k ▸ hu.1
    have signV (s : Bool) : centralNeighbor S x i s ↔ t.2 = some s := by
      have h := ht.2 s
      rw [base] at h
      exact h
    have signW (s : Bool) : Misses S y (near (far i r) s) ↔ u.2 = some s := by
      have h := hu.2 s
      rw [k] at h
      exact h
    have noEdge (h : ¬ H.Adj x y) : e = false := Bool.eq_false_iff.mpr (fun z => h (edge.mpr z))
    refine ⟨fun h => noEdge (fun xy => singleton_neighbor S vx wy xy ?_),
      fun h => noEdge ?_,fun h m => edge.mp ?_,fun e' m => (signV r).mp ?_⟩
    · exact near_inner i r ▸ (signW (!r)).mpr h
    · obtain ⟨z,_,xz,full⟩ := (signV (!r)).mpr h
      exact (complete_neighbor S (r := !r) vx xz full).1 y (by simpa using wy)
    · obtain ⟨z,_,xz,full⟩ := (signV r).mpr h
      exact (complete_neighbor S (r := r) vx xz full).2 y wy (near_outer i r ▸ (signW r).mpr m)
    · refine ⟨y,wy,edge.mpr e',fun miss => m ((signW r).mp ?_)⟩
      simpa only [near_outer] using miss

private def compatible (t u : Tag) (e : Bool) : Bool :=
  (prescribed t.1 u.1 != some (!e)) && allows t u false e && allows t u true e &&
    allows u t false e && allows u t true e

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem determined : ∀ t u, block t ≠ block u →
    ¬ (compatible t u false = true ∧ compatible t u true = true) := by decide

private theorem fixed (S : Setting H) {x y : Fin n} {t u : Tag} (ht : Fits S x t) (hu : Fits S y u)
    (diff : block t ≠ block u) : H.Adj x y ↔ compatible t u true := by
  classical
  let e := decide (H.Adj x y)
  have he : H.Adj x y ↔ e = true := by simp [e]
  have rev : H.Adj y x ↔ e = true := (H.adj_comm _ _).trans he
  have valid : prescribed t.1 u.1 ≠ some (!e) := by
    intro mismatch
    have bad := (adjacency_between_classes S ht.1 hu.1 mismatch).symm.trans he
    cases e <;> simp_all
  have comp : compatible t u e = true := by
    simp [compatible,valid,allowed S ht hu he,allowed S hu ht rev]
  cases val : e
  · have off := fun on => determined t u diff ⟨val ▸ comp,on⟩
    simp [he,val,Bool.eq_false_iff.mpr off]
  · simp [he,val,val ▸ comp]

private def decoder : Option Tag → Option Tag → Bool
  | some t,some u =>
    if block t = block u then ThreePartiteLayouts.successor (letter t) (letter u) else compatible t u true
  | _,_ => false

private def realizes (S : Setting H) (x : Fin n) : Option Tag → Prop
  | none => ∀ y, ¬ H.Adj x y
  | some t => Fits S x t

/-- Thirty refinement classes, together with a letter for isolated vertices,
give a word layout of the graph containing the induced pentagon. -/
theorem width_thirty_one (S : Setting H) (hn : ¬ HasPathPivotMinor Hᶜ 5) : WidthAtMost H 31 := by
  classical
  have exists_tag (x : Fin n) : ∃ t, realizes S x t := by
    by_cases nonisolated : ∃ y, H.Adj x y
    · obtain ⟨y,e⟩ := nonisolated
      obtain ⟨k,hk⟩ := classified_of_neighbor S hn e
      obtain ⟨sign,h⟩ := tag_exists S hk
      exact ⟨some (k,sign),h⟩
    · exact ⟨none,fun y h => nonisolated ⟨y,h⟩⟩
  choose tag valid using exists_tag
  let group := Option.map block
  have between (x y) (diff : group (tag x) ≠ group (tag y)) :
      H.Adj x y ↔ decoder (tag x) (tag y) := by
    have vx := valid x
    have vy := valid y
    cases ex : tag x with
    | none =>
      rw [ex] at vx
      simp [decoder,(show ∀ z, ¬ H.Adj x z from vx) y]
    | some t =>
      rw [ex] at vx
      cases ey : tag y with
      | none =>
        rw [ey] at vy
        simp [decoder,H.adj_comm x y,(show ∀ z, ¬ H.Adj y z from vy) x]
      | some u =>
        rw [ey] at vy
        have d : block t ≠ block u := by simpa [group,ex,ey] using diff
        simpa [decoder,d] using fixed S vx vy d
  have local_word (g : Option (Bool × Fin 5)) {m : ℕ} (f : Fin m ↪ Fin n)
      (in_group : ∀ i, group (tag (f i)) = g) : ∃ o : Equiv.Perm (Fin m), ∀ i j, i < j →
      (H.Adj (f (o i)) (f (o j)) ↔ decoder (tag (f (o i))) (tag (f (o j)))) := by
    cases g with
    | none =>
      have empty (i) : tag (f i) = none := by simpa [group] using in_group i
      refine ⟨Equiv.refl _,fun i j _ => ?_⟩
      have vi := valid (f i)
      rw [empty] at vi
      simpa [empty,decoder] using (show ¬ H.Adj (f i) (f j) from vi _)
    | some g =>
      have get_tag (i) : ∃ t, tag (f i) = some t ∧ block t = g := by
        cases e : tag (f i) with
        | none => simpa [group,e] using in_group i
        | some t => exact ⟨t,rfl,by simpa [group,e] using in_group i⟩
      choose t vt bt using get_tag
      let col := fun i => letter (t i)
      have profile (i) : InClass S (f i) (groupKind g.1 g.2 (col i)) := by
        have v := valid (f i)
        rw [vt] at v
        have eq := block_kind (t i)
        rw [bt] at eq
        exact (show (t i).1 = groupKind g.1 g.2 (col i) from eq) ▸ (show Fits S (f i) (t i) from v).1
      obtain ⟨o,ho⟩ := ThreePartiteLayouts.letter_order (nice S g.1 g.2 f col profile)
      refine ⟨o,fun i j ij => ?_⟩
      simpa [vt,bt,decoder,col,nice] using ho i j ij
  let code := Fintype.equivFin (Option Tag)
  have w := width_of_group_words H (fun x => code (tag x)) (fun k => group (code.symm k))
    (fun a b => decoder (code.symm a) (code.symm b))
    (by simpa only [Equiv.symm_apply_apply] using between)
    (by simpa only [Equiv.symm_apply_apply] using @local_word)
  exact w

/-- An induced pentagon in a connected P₅-pivot-minor-free host gives a
uniform bound directly, with no external width theorem as a hypothesis. -/
theorem pentagon_bound {G : SimpleGraph (Fin n)} (conn : G.Connected)
    (C : PentagonReduction.model .pentagon ↪g G) (hn : ¬ HasPathPivotMinor G 5) : WidthAtMost G 32 := by
  apply width_of_complement (w := 31)
  exact width_thirty_one (of_pentagon conn hn C) (by simpa only [compl_compl] using hn)

/-- Only the distance-hereditary case remains for the five-vertex instance. -/
theorem five_of_distance_hereditary {d : ℕ}
    (distance_bound : ∀ {m : ℕ} (H : SimpleGraph (Fin m)), H.Connected →
      FiveVertexPath.IsometricPaths H → ¬ HasPathPivotMinor H 5 → WidthAtMost H d)
    (G : SimpleGraph (Fin n)) (hn : ¬ HasPathPivotMinor G 5) : WidthAtMost G (max d 32) :=
  PentagonReduction.five_of_pentagon_and_isometric distance_bound (fun _ => pentagon_bound) G hn


end PentagonLayout

namespace PathFourClasses.Anchor

open SimpleGraph OMA.S_arxiv_2008_00561 LayoutOperations

variable {n : ℕ} {G : SimpleGraph (Fin n)}

private abbrev Label := Fin 4 ⊕ Fin 8

private def group : Label → Label
  | .inl i => .inl i
  | .inr j => .inr (if j = 4 then 0 else j)

private def decode : Label → Label → Bool
  | .inl i,.inl j => decide (i.val+1 = j.val ∨ j.val+1 = i.val)
  | .inl i,.inr j | .inr j,.inl i => (profile j).val.testBit i.val
  | .inr i,.inr j => (pairRule i j).getD false

private def Fits (S : Anchor G) (x : Fin n) : Label → Prop
  | .inl i => S.vertex i = x
  | .inr j => ∃ z : S.Outside, z.val = x ∧ S.kind z = j

private theorem labeled (S : Anchor G) (x : Fin n) : ∃ t, Fits S x t := by
  by_cases h : ∃ i, S.vertex i = x
  · obtain ⟨i,hi⟩ := h; exact ⟨.inl i,hi⟩
  · let z : S.Outside := ⟨x,fun i eq => h ⟨i,eq⟩⟩
    exact ⟨.inr (S.kind z),z,rfl,rfl⟩

private theorem core_outside (S : Anchor G) (i : Fin 4) (z : S.Outside) :
    G.Adj (S.vertex i) z ↔ decode (.inl i) (.inr (S.kind z)) := by
  have eq := S.mask_spec z i
  rw [S.kind_spec z] at eq
  exact eq

private theorem between (S : Anchor G) {x y : Fin n} {a b : Label}
    (hx : Fits S x a) (hy : Fits S y b) (diff : group a ≠ group b) :
    G.Adj x y ↔ decode a b := by
  cases a with
  | inl i =>
    change S.vertex i = x at hx; subst x
    cases b with
    | inl j =>
      change S.vertex j = y at hy; subst y
      exact (S.path i j).trans (by simp [decode])
    | inr j =>
      obtain ⟨z,rfl,rfl⟩ := hy
      exact S.core_outside i z
  | inr i =>
    obtain ⟨u,rfl,rfl⟩ := hx
    cases b with
    | inl j =>
      change S.vertex j = y at hy; subst y
      exact (G.adj_comm _ _).trans (S.core_outside j u)
    | inr j =>
      obtain ⟨v,rfl,rfl⟩ := hy
      have rule : ∀ i j, group (.inr i) ≠ group (.inr j) → pairRule i j = some (decode (.inr i) (.inr j)) := by decide
      have ne : u ≠ v := fun eq => diff (congrArg (fun z : S.Outside => group (.inr (S.kind z))) eq)
      exact S.fixed_pair ne (rule _ _ diff)

private theorem homogeneous_outside (S : Anchor G) (conn : G.Connected) {m : ℕ}
    (H : SimpleGraph (Fin m)) (v : Fin m ↪ S.Outside) (edges : ∀ i j, G.Adj (v i) (v j) ↔ H.Adj i j)
    (b : Fin 8) (same : ∀ i, group (.inr (S.kind (v i))) = .inr b) : WidthAtMost H 15 := by
  by_cases zero : b = 0
  · subst b
    have test : ∀ t, group (.inr t) = .inr 0 → profile t = 0 ∨ profile t = 6 := by decide
    apply S.residual_width conn H v edges
    intro i; rw [S.kind_spec]; exact test _ (same i)
  · have unique : ∀ a b, group (.inr a) = .inr b → b ≠ 0 → a = b := by decide
    have cls i : S.kind (v i) = b := unique _ _ (same i) zero
    have mask i : S.mask (v i) = profile b := (S.kind_spec _).trans (congrArg profile (cls i))
    have test : ∀ a, group (.inr a) ≠ .inr 0 → (profile a = 2 ∨ profile a = 4) ∨ pairRule a a = some true := by decide
    apply WidthAtMost.mono (u := 1) _ (by decide)
    apply width_of_cluster H
    intro x y z xy yz ne
    have poss := test _ (show group (.inr (S.kind (v x))) ≠ .inr 0 by rw [same]; exact fun h => zero (Sum.inr.inj h))
    rw [cls] at poss
    rcases poss with side | clique
    · exact (edges _ _).mp (S.side_transitive side (mask x) (mask y) (mask z) ((edges _ _).mpr xy)
        ((edges _ _).mpr yz) (v.injective.ne ne))
    · exact (edges _ _).mp ((S.fixed_pair (v.injective.ne ne) (by rwa [cls,cls])).mpr rfl)

/-- In an anchored graph the only two classes with unrestricted cross
adjacencies are treated together. The twelve anchor and mask labels account
for at most twelve more units of cut-rank. -/
theorem anchored_width (S : Anchor G) (conn : G.Connected) : WidthAtMost G 27 := by
  let tag (x : Fin n) := (S.labeled x).choose
  have ht x : Fits S x (tag x) := (S.labeled x).choose_spec
  let code : Label ≃ Fin 12 := finSumFinEquiv
  apply width_of_colored_parts (w := 15) G (code ∘ tag) (group ∘ code.symm)
    (fun a b => decode (code.symm a) (code.symm b))
  · exact fun i j => (show ∀ x y, decode x y = decode y x by decide) _ _
  · intro x y diff; simpa [code] using S.between (ht x) (ht y) (by simpa using diff)
  · intro m f b gr
    have same i : group (tag (f i)) = b := by simpa using gr i
    cases b with
    | inl i =>
      have eq j : S.vertex i = f j := by
        have h := ht (f j)
        have g := same j
        cases e : tag (f j) with
        | inl k =>
          rw [e] at h g
          exact (Sum.inl.inj g) ▸ h
        | inr k => simp [e,group] at g
      apply WidthAtMost.mono (u := 1) _ (by decide)
      apply width_of_cluster
      intro x y z _ _ ne
      exact (ne (f.injective ((eq x).symm.trans (eq z)))).elim
    | inr j =>
      have exist (i : Fin m) : ∃ z : S.Outside, z.val = f i ∧ group (.inr (S.kind z)) = .inr j := by
        have h := ht (f i)
        have g := same i
        cases e : tag (f i) with
        | inl k => simp [e,group] at g
        | inr k =>
          rw [e] at h g
          obtain ⟨z,hz,rfl⟩ := h
          exact ⟨z,hz,g⟩
      choose v hv hg using exist
      let g : Fin m ↪ S.Outside := ⟨v,fun {i k} eq => f.injective ((hv i).symm.trans ((congrArg Subtype.val eq).trans (hv k)))⟩
      apply S.homogeneous_outside conn _ g _ j hg
      intro i k; change G.Adj (v i).val (v k).val ↔ G.Adj (f i) (f k)
      rw [hv,hv]

end PathFourClasses.Anchor

namespace FiveVertexPath

open SimpleGraph OMA.S_arxiv_2008_00561 LayoutOperations ObstructionCores

/-- All finite graphs excluding the five-vertex path as a pivot-minor have
linear rank-width at most 32. -/
theorem width_thirty_two {n : ℕ} (G : SimpleGraph (Fin n)) (hn : ¬ HasPathPivotMinor G 5) : WidthAtMost G 32 := by
  apply of_connected (k := 5) _ G hn
  intro m H conn noFive
  by_cases has : HasPathPivotMinor H 4
  · obtain ⟨J,chain,v,path⟩ := has
    have jc := PathCuts.connected_of_pivots conn chain
    have jn : ¬ HasPathPivotMinor J 5 := by
      rintro ⟨T,more,t⟩; exact noFive ⟨T,chain.trans more,t⟩
    have bound : WidthAtMost J 32 := by
      by_cases cores : Nonempty (Core J)
      · obtain ⟨T,more,⟨f⟩⟩ := PentagonReduction.core_to_pentagon cores.some
        have tn : ¬ HasPathPivotMinor T 5 := by
          rintro ⟨R,last,t⟩; exact jn ⟨R,more.trans last,t⟩
        obtain ⟨o,ho⟩ := PentagonLayout.pentagon_bound (PathCuts.connected_of_pivots jc more) f tn
        exact ⟨o,fun k hk => (PathCuts.cutRank_of_pivots more o k) ▸ ho k hk⟩
      · let S : PathFourClasses.Anchor J := ⟨v,path,jn,not_nonempty_iff.mp cores⟩
        exact (S.anchored_width jc).mono (by decide)
    obtain ⟨o,ho⟩ := bound
    exact ⟨o,fun k hk => (PathCuts.cutRank_of_pivots chain o k) ▸ ho k hk⟩
  · exact (FourVertexPath.width_two H has).mono (by decide)

theorem width_of_le_five {n k : ℕ} (hk : k ≤ 5) (G : SimpleGraph (Fin n))
    (hn : ¬ HasPathPivotMinor G k) : WidthAtMost G 32 :=
  width_thirty_two G (fun h => hn (PathCuts.hasPath_of_le hk h))


end FiveVertexPath

theorem OMA.solution : OMA.R_arxiv_2008_00561_R1.H1 := by
  exact fun _ G ex => FiveVertexPath.width_thirty_two G ex
