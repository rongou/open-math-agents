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

namespace PrimeQuotients

open SimpleGraph

/-- Every outside vertex sees either the whole set or none of it. -/
def IsModule {V : Type*} (G : SimpleGraph V) (M : Set V) : Prop :=
  ∀ z, z ∉ M → ∀ x ∈ M, ∀ y ∈ M, G.Adj z x ↔ G.Adj z y

def IsPrime {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ M, IsModule G M → M = Set.univ ∨ M.Subsingleton

theorem module_compl {V : Type*} {G : SimpleGraph V} {M : Set V} (h : IsModule G M) :
    IsModule Gᶜ M := by
  intro z hz x hx y hy
  have zx : z ≠ x := fun e => hz (e ▸ hx)
  have zy : z ≠ y := fun e => hz (e ▸ hy)
  rw [G.compl_adj,G.compl_adj,and_iff_right zx,and_iff_right zy,h z hz x hx y hy]

theorem prime_compl {V : Type*} {G : SimpleGraph V} (h : IsPrime G) : IsPrime Gᶜ := by
  intro M hm
  exact h M (by simpa using module_compl hm)

/-- Representatives and a retraction onto them, with uniform adjacency across fibers. -/
structure Partition {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ) where
  rep : Fin q ↪ Fin n
  group : Fin n → Fin q
  section_eq : ∀ i, group (rep i) = i
  between : ∀ x y, group x ≠ group y → (G.Adj x y ↔ G.Adj (rep (group x)) (rep (group y)))

def Partition.compose {n q t : ℕ} {G : SimpleGraph (Fin n)} (P : Partition G q)
    (R : Partition (G.comap P.rep) t) : Partition G t where
  rep := R.rep.trans P.rep
  group := R.group ∘ P.group
  section_eq i := by simp [P.section_eq,R.section_eq]
  between x y ne := (P.between x y (fun e => ne (congrArg R.group e))).trans
    (R.between (P.group x) (P.group y) ne)

/-- Contract a proper module containing two distinct vertices, keeping one of them
as its representative. At least one outside vertex survives the contraction. -/
private theorem contract {n : ℕ} {G : SimpleGraph (Fin n)} {M : Set (Fin n)} (hm : IsModule G M)
    (proper : M ≠ Set.univ) (large : ¬ M.Subsingleton) :
    ∃ q, 2 ≤ q ∧ q < n ∧ Nonempty (Partition G q) := by
  classical
  obtain ⟨r,hr,s,hs,rs⟩ := Set.not_subsingleton_iff.mp large
  obtain ⟨z,hz⟩ : ∃ z, z ∉ M := by
    by_contra! h
    exact proper (Set.eq_univ_of_forall h)
  let U : Set (Fin n) := {v | v ∉ M ∨ v = r}
  let rr : U := ⟨r,Or.inr rfl⟩
  let zz : U := ⟨z,Or.inl hz⟩
  have distinct : zz ≠ rr := by
    intro eq
    have zr : z = r := congrArg Subtype.val eq
    exact hz (zr ▸ hr)
  let : Nontrivial U := ⟨⟨zz,rr,distinct⟩⟩
  have omitted : s ∉ U := fun h => h.elim (fun h => h hs) (fun e => rs e.symm)
  let e := Fintype.equivFin U
  let proj (v : Fin n) : U := if h : v ∈ M then rr else ⟨v,Or.inl h⟩
  have fix (u : U) : proj u.val = u := by
    apply Subtype.ext
    by_cases h : u.val ∈ M
    · simpa [proj,h,rr] using (show u.val = r from u.property.resolve_left (not_not.mpr h)).symm
    · simp [proj,h]
  refine ⟨Fintype.card U,Fintype.one_lt_card,(by simpa using Fintype.card_subtype_lt omitted),
    ⟨⟨e.symm.toEmbedding.trans (.subtype U),fun v => e (proj v),?_,?_⟩⟩⟩
  · intro i
    change e (proj (e.symm i).val) = i
    simp [fix]
  · intro x y ne
    change G.Adj x y ↔ G.Adj (e.symm (e (proj x))).val (e.symm (e (proj y))).val
    simp only [Equiv.symm_apply_apply]
    by_cases hx : x ∈ M <;> by_cases hy : y ∈ M
    · exact (ne (by simp [proj,hx,hy])).elim
    · simpa [proj,hx,hy,rr,G.adj_comm y] using hm y hy x hx r hr
    · simpa [proj,hx,hy,rr] using hm x hx y hy r hr
    · simp [proj,hx,hy]

/-- Every graph with at least two vertices is a substitution into an induced
prime quotient with at least two vertices. -/
theorem exists_prime_partition {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 2 ≤ n) :
    ∃ q, 2 ≤ q ∧ ∃ P : Partition G q, IsPrime (G.comap P.rep) := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases prime : IsPrime G
    · exact ⟨n,hn,⟨.refl _,id,fun _ => rfl,fun _ _ _ => Iff.rfl⟩,prime⟩
    · obtain ⟨M,hm,hp,hl⟩ : ∃ M, IsModule G M ∧ M ≠ Set.univ ∧ ¬ M.Subsingleton := by
        simpa [IsPrime,not_or] using prime
      obtain ⟨q,hq,lt,⟨P⟩⟩ := contract hm hp hl
      obtain ⟨t,ht,R,primeR⟩ := ih q lt (G.comap P.rep) hq
      exact ⟨t,ht,P.compose R,primeR⟩


end PrimeQuotients

namespace SubstitutionLayouts

open Matrix OMA.S_arxiv_2008_00561 LayoutOperations
open scoped Classical

private noncomputable def masked {n m : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod 2))
    (index : Fin n → Fin m) (row col : Fin n → Prop) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun x y => if row x ∧ col y then A (index x) (index y) else 0

private theorem masked_rank {n m : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod 2))
    (index : Fin n → Fin m) (row col : Fin n → Prop) : (masked A index row col).rank ≤ A.rank := by
  let L : Matrix (Fin n) (Fin n) (ZMod 2) := diagonal fun x => if row x then 1 else 0
  let R : Matrix (Fin n) (Fin n) (ZMod 2) := diagonal fun y => if col y then 1 else 0
  have eq : masked A index row col = (L * A.submatrix index index) * R := by
    ext x y
    by_cases hx : row x <;> by_cases hy : col y <;>
      simp [masked,L,R,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.submatrix,hx,hy]
  rw [eq]
  exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans (rank_submatrix_le ..))

private noncomputable def innerCut {n q : ℕ} (G : SimpleGraph (Fin n)) (group : Fin n → Fin q)
    (b : Fin q) (pos : Fin n → ℕ) (j : ℕ) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun x y =>
    if group x = b ∧ group y = b ∧ pos x < j ∧ j ≤ pos y ∧ G.Adj x y then 1 else 0

private theorem fiber_order {n q w : ℕ} (G : SimpleGraph (Fin n)) (group : Fin n → Fin q)
    (b : Fin q) (within : ∀ {m : ℕ} (f : Fin m ↪ Fin n), (∀ i, group (f i) = b) →
      WidthAtMost (G.comap f) w) :
    ∃ pos : Fin n → ℕ, (∀ x y, group x = b → group y = b → pos x = pos y → x = y) ∧
      ∀ v, group v = b → (innerCut G group b pos (pos v)).rank ≤ w := by
  let V := {x : Fin n // group x = b}
  let e := Fintype.equivFin V
  let f := e.symm.toEmbedding.trans (Function.Embedding.subtype (fun x => group x = b))
  obtain ⟨o,ho⟩ := within f (fun i => (e.symm i).property)
  let a := e.trans o.symm
  let pos (v : Fin n) : ℕ := if h : group v = b then (a ⟨v,h⟩).val else 0
  refine ⟨pos,?_,?_⟩
  · intro x y hx hy eq
    have same : a ⟨x,hx⟩ = a ⟨y,hy⟩ := Fin.ext (by simpa [pos,hx,hy] using eq)
    exact congrArg Subtype.val (a.injective same)
  · intro v hv
    let idx (x : Fin n) := if hx : group x = b then a ⟨x,hx⟩ else a ⟨v,hv⟩
    let K := G.comap f
    let M : Matrix (Fin (Fintype.card V)) (Fin (Fintype.card V)) (ZMod 2) := Matrix.of fun i j =>
      if i.val < pos v ∧ pos v ≤ j.val ∧ K.Adj (o i) (o j) then 1 else 0
    have rep (x : Fin n) (hx : group x = b) : f (o (a ⟨x,hx⟩)) = x := by
      simp [a,f]
      rfl
    have eq : innerCut G group b pos (pos v) = masked M idx (fun x => group x = b) (fun y => group y = b) := by
      ext x y
      by_cases hx : group x = b <;> by_cases hy : group y = b
      all_goals try solve | simp [innerCut,masked,hx,hy]
      have adj : K.Adj (o (a ⟨x,hx⟩)) (o (a ⟨y,hy⟩)) ↔ G.Adj x y := by
        change G.Adj (f _) (f _) ↔ _
        rw [rep x hx,rep y hy]
      simp [innerCut,masked,M,idx,hx,hy,pos,hv,adj]
    rw [eq]
    exact (masked_rank ..).trans (ho (pos v) (by simp [pos,hv]))

/-- Order the fibers consecutively in quotient order. At a cut through one fiber,
the quotient cut after that fiber accounts for all edges into later fibers.
One rectangle accounts for earlier fibers seeing the unfinished fiber. -/
theorem width_of_substitution {n q p w : ℕ} (G : SimpleGraph (Fin n)) (Q : SimpleGraph (Fin q))
    (group : Fin n → Fin q)
    (between : ∀ x y, group x ≠ group y → (G.Adj x y ↔ Q.Adj (group x) (group y)))
    (quotient : WidthAtMost Q p)
    (within : ∀ b {m : ℕ} (f : Fin m ↪ Fin n), (∀ i, group (f i) = b) → WidthAtMost (G.comap f) w) :
    WidthAtMost G (p+w+1) := by
  classical
  obtain ⟨qo,hq⟩ := quotient
  choose pos unique small using fun b => fiber_order G group b (within b)
  let block (x : Fin n) := qo.symm (group x)
  let key (x : Fin n) := toLex (block x,pos (group x) x)
  have inject : Function.Injective key := by
    intro x y eq
    have eqp := congrArg ofLex eq
    have hg : group x = group y := qo.symm.injective (congrArg Prod.fst eqp)
    have hp : pos (group x) x = pos (group y) y := congrArg Prod.snd eqp
    exact unique _ x y rfl hg.symm (by simpa only [← hg] using hp)
  let o := Tuple.sort key
  have increasing : StrictMono (key ∘ o) :=
    (Tuple.monotone_sort key).strictMono_of_injective (inject.comp o.injective)
  refine ⟨o,fun k _ => ?_⟩
  let X := PathCuts.prefixSet o k
  rw [PathCuts.cutRank_eq_prefix]
  change (PathCuts.cutMat G X).rank ≤ _
  by_cases hk : k < n
  case neg =>
    have zero : PathCuts.cutMat G X = 0 := by
      ext x y
      have hy : y ∈ X := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(o.symm y).isLt.trans_le (Nat.le_of_not_gt hk)⟩
      simp [PathCuts.cutMat,hy]
    simp [zero]
  let mid : Fin n := ⟨k,hk⟩
  let v := o mid
  let b := group v
  have left (x : Fin n) : x ∈ X ↔ key x < key v := by
    change x ∈ (Finset.univ.filter _) ↔ _
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    change o.symm x < mid ↔ key x < key (o mid)
    have eq := increasing.lt_iff_lt (a := o.symm x) (b := mid)
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using eq.symm
  have here (x : Fin n) (hx : group x = b) : x ∈ X ↔ pos b x < pos b v := by
    rw [left,Prod.Lex.toLex_lt_toLex]
    simp [block,hx,b]
  have prior (x : Fin n) (hx : x ∈ X) : block x ≤ block v :=
    (Prod.Lex.toLex_lt_toLex'.mp ((left x).mp hx)).1
  have later (y : Fin n) (hy : y ∉ X) : block v ≤ block y :=
    (Prod.Lex.toLex_le_toLex'.mp (le_of_not_gt (fun e => hy ((left y).mpr e)))).1
  let t := (block v).val + 1
  let Y := PathCuts.prefixSet qo t
  let A := masked (PathCuts.cutMat Q Y) group (fun x => x ∈ X) (fun y => y ∉ X)
  let B := innerCut G group b (pos b) (pos b v)
  let u (x : Fin n) : ZMod 2 := if x ∈ X ∧ Q.Adj (group x) b then 1 else 0
  let z (y : Fin n) : ZMod 2 := if y ∉ X ∧ group y = b then 1 else 0
  let C := vecMulVec u z
  have inY (x : Fin n) : group x ∈ Y ↔ block x ≤ block v := by
    simp [Y,PathCuts.prefixSet,t,block]
  have inner (x y : Fin n) : B x y =
      (if x ∈ X ∧ y ∉ X ∧ group x = b ∧ group y = b ∧ G.Adj x y then 1 else 0) := by
    by_cases hx : group x = b <;> by_cases hy : group y = b
    all_goals try solve | simp [B,innerCut,hx,hy]
    simp [B,innerCut,hx,hy,here x hx,here y hy]
  have eq : PathCuts.cutMat G X = A + B + C := by
    ext x y
    simp only [Matrix.add_apply,inner]
    by_cases hx : x ∈ X <;> by_cases hy : y ∈ X
    all_goals try solve | simp [A,C,masked,PathCuts.cutMat,u,z,vecMulVec,hx,hy]
    have hX := (inY x).mpr (prior x hx)
    by_cases gy : group y = b
    · have hY : group y ∈ Y := (inY y).mpr (by simp [block,gy,b])
      by_cases gx : group x = b
      · simp [A,C,masked,PathCuts.cutMat,u,z,vecMulVec,hx,hy,gx,gy,show b ∈ Y from gy ▸ hY]
      · have diff : group x ≠ group y := fun e => gx (e.trans gy)
        simp [A,C,masked,PathCuts.cutMat,u,z,vecMulVec,hx,hy,gx,gy,show b ∈ Y from gy ▸ hY,between x y diff]
    · have hY : group y ∉ Y := fun h => gy (qo.symm.injective (le_antisymm ((inY y).mp h) (later y hy)))
      have diff : group x ≠ group y := fun e => hY (e ▸ hX)
      simp [A,C,masked,PathCuts.cutMat,u,z,vecMulVec,hx,hy,gy,hX,hY,between x y diff]
  have ha : A.rank ≤ p := by
    apply (masked_rank ..).trans
    rw [← PathCuts.cutRank_eq_prefix]
    exact hq t (block v).isLt
  have hb : B.rank ≤ w := small b v rfl
  have hc : C.rank ≤ 1 := rank_vecMulVec_le _ _
  rw [eq]
  exact (PathCuts.rank_add_le _ C).trans (Nat.add_le_add
    ((PathCuts.rank_add_le A B).trans (Nat.add_le_add ha hb)) hc)


end SubstitutionLayouts

namespace ThresholdPaths

open SimpleGraph OMA.S_arxiv_2008_00561 LayoutOperations CographLayouts

/-- A path on the first p vertices, followed by alternating leaf/center pairs.
Only its last vertex sees the centers. Each center sees all previous tail vertices. -/
private def forward (p x y : ℕ) : Prop :=
  (y < p ∧ x+1 = y) ∨ (p ≤ y ∧ p ≤ x+1 ∧ y%2 ≠ p%2)

private def state (p n : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun x y => x < y ∧ forward p x.val y.val

private theorem ordered {p n : ℕ} {x y : Fin n} (lt : x < y) :
    (state p n).Adj x y ↔ forward p x.val y.val := by
  simp [state,SimpleGraph.fromRel_adj,lt,lt.ne,not_lt_of_ge lt.le]

private def skip (p x : ℕ) := if x ≤ p then x else x+1

private theorem monotone_skip (p : ℕ) : StrictMono (skip p) := by
  intro x y h
  simp only [skip]
  split <;> split <;> omega

/-- Pivot on the first tail pair and delete its center. Its leaf becomes a
new endpoint of the path. -/
private theorem peel (p n : ℕ) (room : p+1 < n) :
    ∃ T, IsPivot (state p n) T ∧ Nonempty (state (p+1) (n-1) ↪g T) := by
  let G := state p n
  let u : Fin n := ⟨p,by omega⟩
  let v : Fin n := ⟨p+1,room⟩
  let f : Fin (n-1) ↪ Fin n := ⟨fun x => ⟨skip p x.val,by have := x.isLt; unfold skip; split <;> omega⟩,
    fun {x y} h => Fin.ext ((monotone_skip p).injective (congrArg Fin.val h))⟩
  have uv : G.Adj u v := (ordered (show u < v from Nat.lt_succ_self p)).mpr (by unfold forward; dsimp [u,v]; omega)
  let T := localComplement (localComplement (localComplement G u) v) u
  have fval (x : Fin (n-1)) : (f x).val = skip p x.val := rfl
  have increasing {x y : Fin (n-1)} (lt : x < y) : f x < f y := monotone_skip p lt
  have skips_center (x : Fin (n-1)) : v ≠ f x := by
    intro eq
    have := congrArg Fin.val eq
    simp only [v,fval,skip] at this
    split at this <;> omega
  have retained (x : Fin (n-1)) (h : x.val ≠ p) : u ≠ f x := by
    intro eq
    have := congrArg Fin.val eq
    simp only [u,fval,skip] at this
    split at this <;> omega
  let common (x : Fin (n-1)) := p < x.val ∧ x.val%2 = p%2
  have leaf (x : Fin (n-1)) (h : x.val ≠ p) : G.Adj u (f x) ↔ common x := by
    by_cases small : x.val < p
    · have lt : f x < u := by change skip p x.val < p; simp [skip,small.le,small]
      rw [G.adj_comm,ordered lt]
      simp only [forward,u,common,fval,skip,if_pos small.le]
      omega
    · have big : p < x.val := by omega
      have lt : u < f x := by change p < skip p x.val; simp [skip,not_le.mpr big]; omega
      rw [ordered lt]
      simp only [forward,u,common,fval,skip,if_neg (not_le.mpr big)]
      omega
  have center (x : Fin (n-1)) (h : x.val ≠ p) : G.Adj v (f x) ↔ common x ∨ x.val+1 = p := by
    by_cases small : x.val < p
    · have lt : f x < v := by change skip p x.val < p+1; simp [skip,small.le]
      rw [G.adj_comm,ordered lt]
      simp only [forward,v,common,fval,skip,if_pos small.le]
      omega
    · have big : p < x.val := by omega
      have lt : v < f x := by change p+1 < skip p x.val; simp [skip,not_le.mpr big,big]
      rw [ordered lt]
      simp only [forward,v,common,fval,skip,if_neg (not_le.mpr big)]
      omega
  have compare (x y : Fin (n-1)) (lt : x < y) : T.Adj (f x) (f y) ↔ (state (p+1) (n-1)).Adj x y := by
    rw [ordered lt]
    have xy : x.val < y.val := lt
    by_cases atx : x.val = p
    · have ex : f x = u := Fin.ext (by simp [fval,atx,u,skip])
      rw [ex,PathCuts.pivot_incident G uv (retained y (by omega)) (skips_center y),center y (by omega)]
      unfold common forward
      omega
    by_cases aty : y.val = p
    · have ey : f y = u := Fin.ext (by simp [fval,aty,u,skip])
      rw [ey,T.adj_comm,PathCuts.pivot_incident G uv (retained x atx) (skips_center x),center x atx]
      unfold common forward
      omega
    rw [PathCuts.pivot_outside G uv (retained x atx) (retained y aty) (skips_center x) (skips_center y) (increasing lt).ne,
      leaf x atx,leaf y aty,center x atx,center y aty,ordered (increasing lt)]
    simp only [fval,skip,forward,common]
    split <;> split <;> split <;> omega
  refine ⟨T,⟨u,v,uv,rfl⟩,⟨⟨f,fun {x y} => ?_⟩⟩⟩
  rcases lt_trichotomy x y with lt | rfl | gt
  · exact compare x y lt
  · simp
  · exact (T.adj_comm _ _).trans ((compare y x gt).trans ((state _ _).adj_comm _ _))

/-- Successive pivots turn every remaining pair into one more path vertex. -/
private theorem grow (m p : ℕ) : HasPathPivotMinor (state p (p+2*m)) (p+m) := by
  induction m generalizing p with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    refine ⟨_,.refl,Function.Embedding.refl _,fun i j => ?_⟩
    change (state p p).Adj i j ↔ _
    rcases lt_trichotomy i j with lt | rfl | gt
    · rw [ordered lt]; simp [forward,j.isLt]; omega
    · simp
    · rw [(state p p).adj_comm,ordered gt]; simp [forward,i.isLt]; omega
  | succ m ih =>
    obtain ⟨T,step,⟨f⟩⟩ := peel p (p+2*(m+1)) (by omega)
    have h : HasPathPivotMinor (state (p+1) (p+2*(m+1)-1)) (p+(m+1)) := by
      rw [show p+2*(m+1)-1 = p+1+2*m by omega,show p+(m+1) = p+1+m by omega]
      exact ih (p+1)
    obtain ⟨R,steps,witness⟩ := PathCuts.hasPath_of_induced f h
    exact ⟨R,steps.head step,witness⟩

/-- The alternating threshold graph on 2m+1 vertices contains a path on
m+1 vertices as a pivot-minor. -/
theorem threshold_path (m : ℕ) : HasPathPivotMinor (threshold (1+2*m)) (1+m) := by
  have eq : threshold (1+2*m) = state 1 (1+2*m) := by
    ext x y
    have increasing (i j : Fin (1+2*m)) (lt : i < j) : (threshold _).Adj i j ↔ (state 1 _).Adj i j := by
      rw [threshold_adj,ordered lt,max_eq_right (show i.val ≤ j.val from lt.le)]
      unfold forward
      have less : i.val < j.val := lt
      omega
    rcases lt_trichotomy x y with lt | rfl | gt
    · exact increasing x y lt
    · simp
    · exact ((threshold _).adj_comm _ _).trans ((increasing y x gt).trans ((state _ _).adj_comm _ _))
  rw [eq]
  exact grow m 1

/-- For every positive path order k, cographs excluding Pₖ as a pivot-minor
have linear rank-width at most 2k−1. -/
theorem cograph_path_bound {n k : ℕ} (G : SimpleGraph (Fin n)) (pos : 0 < k)
    (hc : NoFour G) (hn : ¬ HasPathPivotMinor G k) : WidthAtMost G (2*k-1) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have ex : IsEmpty (threshold (1+2*m) ↪g G) := ⟨fun f =>
    hn (by simpa only [Nat.add_comm 1 m] using PathCuts.hasPath_of_induced f (threshold_path m))⟩
  convert threshold_bound (1+2*m) G hc ex using 1; omega


end ThresholdPaths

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

namespace PrimeQuotients

open SimpleGraph OMA.S_arxiv_2008_00561 LayoutOperations CographLayouts

private def PrimeWidth {n : ℕ} (G : SimpleGraph (Fin n)) (p : ℕ) : Prop :=
  ∀ {a : ℕ} (H : SimpleGraph (Fin a)), (H ↪g G) → IsPrime H → WidthAtMost H p

private theorem PrimeWidth.induced {a n p : ℕ} {S : SimpleGraph (Fin a)} {G : SimpleGraph (Fin n)}
    (h : PrimeWidth G p) (f : S ↪g G) : PrimeWidth S p :=
  fun H g prime => h H (g.trans f) prime

/-- In a connected graph every proper fiber has a common neighbor outside it. -/
private theorem outside_fiber {n q : ℕ} {G : SimpleGraph (Fin n)} (P : Partition G q)
    (hq : 2 ≤ q) (conn : G.Connected) (b : Fin q) : ∃ r, P.group r ≠ b ∧
      ∀ x, P.group x = b → G.Adj r x := by
  let : Nontrivial (Fin q) := Fin.nontrivial_iff_two_le.mpr hq
  obtain ⟨c,ne⟩ := exists_ne b
  obtain ⟨x,r,_,hx,hr,edge⟩ := boundary (conn (P.rep b) (P.rep c)) (fun v => P.group v = b)
    (P.section_eq b) (by simpa only [P.section_eq] using ne)
  refine ⟨r,hr,fun y hy => ?_⟩
  have rx := (P.between r x (fun e => hr (e.trans hx))).mp edge.symm
  apply (P.between r y (fun e => hr (e.trans hy))).mpr
  simpa only [hx,hy] using rx

/-- A bound for the prime induced subgraphs in both orientations gives a width
bound for every graph excluding an alternating threshold graph. -/
private theorem threshold_prime_bound (t p : ℕ) {n : ℕ} (G : SimpleGraph (Fin n))
    (prime : PrimeWidth G p) (opp : PrimeWidth Gᶜ p) (ex : IsEmpty (threshold t ↪g G)) :
    WidthAtMost G (t*(p+2)) := by
  induction t generalizing n with
  | zero =>
    exact (ex.false ⟨⟨Fin.elim0,fun {i} => i.elim0⟩,fun {i} => i.elim0⟩).elim
  | succ t ih =>
    apply of_hereditary_connected
      (fun K => PrimeWidth K p ∧ PrimeWidth Kᶜ p ∧ IsEmpty (threshold (t+1) ↪g K)) _ _ G
      ⟨prime,opp,ex⟩
    · intro a b S T f h
      exact ⟨PrimeWidth.induced h.1 f,PrimeWidth.induced h.2.1 (Embedding.complEquiv f),⟨fun g => h.2.2.false (g.trans f)⟩⟩
    · intro m H conn ⟨primeH,oppH,absent⟩
      by_cases small : m ≤ 1
      · refine ⟨Equiv.refl _,fun j _ => ?_⟩
        unfold cutRank
        apply Matrix.rank_le_width _ |>.trans
        simp only [Nat.succ_mul]
        omega
      obtain ⟨q,hq,P,hP⟩ := exists_prime_partition H (by omega)
      have boundQ := primeH _ (Embedding.comap P.rep H) hP
      have fibers (b : Fin q) {a : ℕ} (f : Fin a ↪ Fin m) (fiber : ∀ i, P.group (f i) = b) :
          WidthAtMost (H.comap f) (t*(p+2)+1) := by
        let K := H.comap f
        let g : K ↪g H := Embedding.comap f H
        let g' : Kᶜ ↪g Hᶜ := Embedding.complEquiv g
        obtain ⟨r,out,all⟩ := outside_fiber P hq conn b
        apply width_of_complement
        apply ih Kᶜ (PrimeWidth.induced oppH g') (by rw [compl_compl]; exact PrimeWidth.induced primeH g)
        refine ⟨fun copy => absent.false (extend_threshold H (copy.trans g') r (fun i => ?_)).some⟩
        have edge := all (f (copy i)) (fiber _)
        exact ⟨edge.ne,fun miss => miss.2 edge⟩
      have bound := SubstitutionLayouts.width_of_substitution H (H.comap P.rep) P.group P.between boundQ fibers
      apply bound.mono
      rw [Nat.succ_mul]
      omega

/-- For a fixed positive path order, a uniform width bound p on the prime
induced subgraphs of a host extends to the host. -/
theorem path_bound_of_prime_induced {k p n : ℕ} (pos : 0 < k) (G : SimpleGraph (Fin n))
    (hn : ¬ HasPathPivotMinor G k)
    (h : ∀ {a : ℕ} (H : SimpleGraph (Fin a)), (H ↪g G) → IsPrime H → WidthAtMost H p) :
    WidthAtMost G ((2*k-1)*(p+3)) := by
  have opp : PrimeWidth Gᶜ (p+1) := by
    intro a K f prime
    have g : Kᶜ ↪g G := by simpa only [compl_compl] using Embedding.complEquiv f
    exact width_of_complement (h _ g (prime_compl prime))
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have ex : IsEmpty (threshold (1+2*m) ↪g G) := ⟨fun f =>
    hn (by simpa only [Nat.add_comm 1 m] using PathCuts.hasPath_of_induced f (ThresholdPaths.threshold_path m))⟩
  have yes : PrimeWidth G (p+1) := fun H f hp => (h H f hp).mono (Nat.le_succ p)
  convert threshold_prime_bound (1+2*m) (p+1) G yes opp ex using 1
  congr 1
  omega

/-- A uniform width bound for the prime members of a path exclusion class extends
to every member of that class. -/
theorem path_bound_of_prime {k p : ℕ} (pos : 0 < k)
    (bound : ∀ {a : ℕ} (H : SimpleGraph (Fin a)), IsPrime H →
      ¬ HasPathPivotMinor H k → WidthAtMost H p)
    {n : ℕ} (G : SimpleGraph (Fin n)) (hn : ¬ HasPathPivotMinor G k) :
    WidthAtMost G ((2*k-1)*(p+3)) :=
  path_bound_of_prime_induced pos G hn (fun H f prime =>
    bound H prime (fun path => hn (PathCuts.hasPath_of_induced f path)))

/-- Equivalence with the modular-prime case, at each positive path order. -/
theorem path_bound_iff_prime (k : ℕ) (pos : 0 < k) :
    (∃ w, ∀ {n : ℕ} (G : SimpleGraph (Fin n)), ¬ HasPathPivotMinor G k → WidthAtMost G w) ↔
    (∃ p, ∀ {n : ℕ} (G : SimpleGraph (Fin n)), IsPrime G →
      ¬ HasPathPivotMinor G k → WidthAtMost G p) := by
  constructor
  · rintro ⟨w,h⟩
    exact ⟨w,fun G _ => h G⟩
  · rintro ⟨p,h⟩
    exact ⟨_,fun G => path_bound_of_prime pos h G⟩


end PrimeQuotients

theorem OMA.solution : OMA.R_arxiv_2008_00561_R1.H3 := by
  intro k hk p n G ex bound
  apply PrimeQuotients.path_bound_of_prime_induced (by omega) G ex
  intro a K f prime
  exact bound a K f (fun path => ex (PathCuts.hasPath_of_induced f path)) prime
