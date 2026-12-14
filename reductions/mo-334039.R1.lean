import OMAStatements.S_mo_334039
import Mathlib

/-!
A fixed six-vertex graph detects whether an edge can be unlocked by a
Kempe switch. It is the join of an edge and two disjoint edges. Distinguish
vertices 0 and 1 in different components of the latter matching.
The twelve-vertex completion below is Tilley's Figure 2, using the
numbering of the Birkhoff diamond in the problem statement.
-/
-- Credit: @Deldor14; the finite configuration is from James Tilley (2018).
namespace OMA.R_mo_334039_R1
open OMA.S_mo_334039 SimpleGraph Finset

private def shade : Fin 6 → Fin 4 := ![0,0,1,1,2,3]
private def side (i : Fin 6) : Bool := i = 1 ∨ i = 3
private def label (a : Fin 4) (s : Bool) : Fin 6 :=
  if s then (![1,3,4,5] : Fin 4 → Fin 6) a else (![0,2,4,5] : Fin 4 → Fin 6) a

private def link (i j : Fin 6) : Prop :=
  shade i ≠ shade j ∧ (shade i < 2 → shade j < 2 → side i = side j)

private instance (i j : Fin 6) : Decidable (link i j) := by unfold link; infer_instance

private lemma label_link : ∀ (a b : Fin 4) (s t : Bool),
    a ≠ b → (a < 2 → b < 2 → s = t) → link (label a s) (label b t) := by decide

private def Test {V : Type} (G : SimpleGraph V) (x y : V) : Prop :=
  ∃ f : V → Fin 6, f x = 0 ∧ f y = 1 ∧ ∀ u v, G.Adj u v → link (f u) (f v)

private lemma constant_of_reachable {V A : Type} {G : SimpleGraph V} (f : V → A)
    (constant : ∀ u v, G.Adj u v → f u = f v) {x y} (h : G.Reachable x y) : f x = f y := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons e _ ih => exact (constant _ _ e).trans ih

/-- The two pins have the same shade and opposite sides. A switch witness
is equivalently a homomorphism to a single fixed six-vertex target. -/
theorem locked_iff_no_test {V : Type} {T : SimpleGraph V} (d : T.Dart) :
    KempeLocked d ↔ ¬Test (T.deleteEdges {d.edge}) d.fst d.snd := by
  classical
  let G := T.deleteEdges {d.edge}
  constructor
  · intro locked
    rintro ⟨f,hx,hy,edges⟩
    let c := shade ∘ f
    have cx : c d.fst = 0 := by simp [c,hx,shade]
    have cy : c d.snd = 0 := by simp [c,hy,shade]
    obtain ⟨x,y,px,py,path⟩ := locked c (fun u v h => (edges u v h).1)
      (cx.trans cy.symm) 1 (by rw [cx]; decide)
    have low {z : V} (hz : c z = c d.fst ∨ c z = 1) : shade (f z) < 2 := by
      change c z < 2; rw [cx] at hz; rcases hz with h|h <;> rw [h] <;> decide
    have eq := constant_of_reachable (fun z => side (f z.val)) (G := G.induce {z | c z = c d.fst ∨ c z = 1})
      (fun z w h => (edges z.val w.val h).2 (low z.property) (low w.property)) path
    rw [px,py,hx,hy] at eq
    exact (by decide : side 0 ≠ side 1) eq
  · intro none c proper same b diff
    let a := c d.fst
    let S : Set V := {z | c z = a ∨ c z = b}
    let x : S := ⟨d.fst,Or.inl rfl⟩
    let y : S := ⟨d.snd,Or.inl same.symm⟩
    suffices h : (G.induce S).Reachable x y from ⟨x,y,rfl,rfl,h⟩
    by_contra no
    let p := Equiv.swap a 0
    have p0 : p a = 0 := Equiv.swap_apply_left ..
    have bp : p b ≠ 0 := fun eq => diff (p.injective (eq.trans p0.symm))
    let q := Equiv.swap (p b) 1
    have q0 : q 0 = 0 := by simp [q,Equiv.swap_apply_def,Ne.symm bp]
    let norm := p.trans q
    have na : norm a = 0 := by simp [norm,p0,q0]
    have nb : norm b = 1 := by simp [norm,q]
    let seen (z : V) : Prop := ∃ w : S, w.val = z ∧ (G.induce S).Reachable x w
    have xs : seen d.fst := ⟨x,rfl,Reachable.refl _⟩
    have ys : ¬seen d.snd := by
      rintro ⟨w,hw,path⟩
      exact no ((show w = y from Subtype.ext hw) ▸ path)
    have pass {u v} (e : G.Adj u v) (hv : v ∈ S) (hu : seen u) : seen v := by
      obtain ⟨w,rfl,hw⟩ := hu
      exact ⟨⟨v,hv⟩,rfl,hw.trans ((show (G.induce S).Adj w ⟨v,hv⟩ from e).reachable)⟩
    have marked {z} (h : norm (c z) < 2) : z ∈ S := by
      have aux : ∀ i : Fin 4, i < 2 → i = 0 ∨ i = 1 := by decide
      rcases aux _ h with hz|hz
      · exact Or.inl (norm.injective (hz.trans na.symm))
      · exact Or.inr (norm.injective (hz.trans nb.symm))
    apply none
    refine ⟨fun z => label (norm (c z)) (decide (¬seen z)),?_,?_,?_⟩
    · change label (norm a) _ = _; simp [na,xs,label]
    · change label (norm (c d.snd)) _ = _; rw [← same]; change label (norm a) _ = _; simp [na,ys,label]
    · intro u v e
      apply label_link _ _ _ _ (norm.injective.ne (proper u v e))
      intro lo hi
      have iff : seen u ↔ seen v := ⟨pass e (marked hi),pass e.symm (marked lo)⟩
      simp [iff]


private def mask : Fin 12 → ℕ := ![3158,3625,1225,1670,2401,2834,405,844,752,426,15,51]
private def T : SimpleGraph (Fin 12) where
  Adj i j := (mask i).testBit j.val = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩
private instance adjDec : DecidableRel T.Adj := fun i j => inferInstanceAs (Decidable ((mask i).testBit j.val = true))
private def dart : T.Dart := ⟨(0,1),by decide⟩

-- Cyclic successor and predecessor of a neighbor about the first vertex.
private def turn : Fin 12 → Fin 12 → Fin 12 :=
  ![![0,11,10,3,6,5,2,7,8,9,1,4],
    ![10,1,2,9,4,11,6,7,8,5,3,0],
    ![6,1,2,10,4,5,7,3,8,9,0,11],
    ![0,10,7,3,4,5,6,9,8,1,2,11],
    ![11,1,2,3,4,8,0,7,6,9,10,5],
    ![0,9,2,3,11,5,6,7,4,8,10,1],
    ![4,1,0,3,8,5,6,2,7,9,10,11],
    ![0,1,6,2,4,5,8,7,9,3,10,11],
    ![0,1,2,3,5,9,4,6,8,7,10,11],
    ![0,3,2,7,4,1,6,8,5,9,10,11],
    ![2,0,3,1,4,5,6,7,8,9,10,11],
    ![1,5,2,3,0,4,6,7,8,9,10,11]]
private def back : Fin 12 → Fin 12 → Fin 12 :=
  ![![0,10,6,3,11,5,4,7,8,9,2,1],
    ![11,1,2,10,4,9,6,7,8,3,0,5],
    ![10,1,2,7,4,5,0,6,8,9,3,11],
    ![0,9,10,3,4,5,6,2,8,7,1,11],
    ![6,1,2,3,4,11,8,7,5,9,10,0],
    ![0,11,2,3,8,5,6,7,9,1,10,4],
    ![2,1,7,3,0,5,6,8,4,9,10,11],
    ![0,1,3,9,4,5,2,7,6,8,10,11],
    ![0,1,2,3,6,4,7,9,8,5,10,11],
    ![0,5,2,1,4,8,6,3,7,9,10,11],
    ![1,3,0,2,4,5,6,7,8,9,10,11],
    ![4,0,2,3,5,1,6,7,8,9,10,11]]
private lemma turn_adj : ∀ i j, T.Adj i j → T.Adj i (turn i j) := by decide
private lemma back_adj : ∀ i j, T.Adj i j → T.Adj i (back i j) := by decide
private def rot : Equiv.Perm T.Dart where
  toFun d := ⟨(d.fst, turn d.fst d.snd),turn_adj _ _ d.adj⟩
  invFun d := ⟨(d.fst, back d.fst d.snd),back_adj _ _ d.adj⟩
  left_inv d := Dart.ext _ _ (Prod.ext rfl ((by decide : ∀ i j, back i (turn i j) = j) _ _))
  right_inv d := Dart.ext _ _ (Prod.ext rfl ((by decide : ∀ i j, turn i (back i j) = j) _ _))

private lemma orbits (d e : T.Dart) : d.fst = e.fst ↔ ∃ j : ℕ, (rot : T.Dart → T.Dart)^[j] d = e := by
  have act (k : ℕ) (u : T.Dart) :
      ((rot : T.Dart → T.Dart)^[k] u).toProd = (u.fst,(turn u.fst)^[k] u.snd) := by
    induction k generalizing u with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply,ih,Function.iterate_succ_apply]; rfl
  constructor
  · intro eq
    have finite_cycle : ∀ i j l, T.Adj i j → T.Adj i l →
        ∃ k : Fin 6, (turn i)^[k.val] j = l := by decide
    obtain ⟨k,h⟩ := finite_cycle d.fst d.snd e.snd d.adj (eq ▸ e.adj)
    exact ⟨k,Dart.ext _ _ ((act _ _).trans (Prod.ext eq h))⟩
  · rintro ⟨k,h⟩
    exact (congrArg Prod.fst (act k d)).symm.trans (congrArg (fun u : T.Dart => u.fst) h)

private lemma faces : ∀ d : T.Dart, (faceNext rot)^[3] d = d ∧ faceNext rot d ≠ d := by
  have check : ∀ i j, T.Adj i j → turn (turn j i) j = i ∧ turn i (turn j i) = j := by decide
  intro d
  obtain ⟨a,b⟩ := check d.fst d.snd d.adj
  refine ⟨Dart.ext _ _ ?_,fun eq => d.snd_ne_fst (congrArg (fun u : T.Dart => u.fst) eq)⟩
  change (turn (turn d.snd d.fst) d.snd, turn (turn (turn d.snd d.fst) d.snd) (turn d.snd d.fst)) = _
  rw [a,b]

private def punctured := T.deleteEdges {dart.edge}
private instance : DecidableRel punctured.Adj := fun i j =>
  decidable_of_iff (T.Adj i j ∧ s(i,j) ≠ s(0,1)) (by simp [punctured,dart,Dart.edge])

-- Each quantifier tests one new vertex after all edges to earlier vertices.
private def step9 (_a10 _a2 _a3 _a6 _a7 _a9 _a8 a4 a5 : Fin 6) : Prop :=
  ∀ a11 : Fin 6, link 0 a11 → link 1 a11 → link a4 a11 → link a5 a11 → False
private instance (a10 a2 a3 a6 a7 a9 a8 a4 a5 : Fin 6) : Decidable (step9 a10 a2 a3 a6 a7 a9 a8 a4 a5) := by unfold step9; infer_instance
private def step8 (a10 a2 a3 a6 a7 a9 a8 a4 : Fin 6) : Prop :=
  ∀ a5 : Fin 6, link 1 a5 → link a9 a5 → link a8 a5 → link a4 a5 → step9 a10 a2 a3 a6 a7 a9 a8 a4 a5
private instance (a10 a2 a3 a6 a7 a9 a8 a4 : Fin 6) : Decidable (step8 a10 a2 a3 a6 a7 a9 a8 a4) := by unfold step8; infer_instance
private def step7 (a10 a2 a3 a6 a7 a9 a8 : Fin 6) : Prop :=
  ∀ a4 : Fin 6, link 0 a4 → link a6 a4 → link a8 a4 → step8 a10 a2 a3 a6 a7 a9 a8 a4
private instance (a10 a2 a3 a6 a7 a9 a8 : Fin 6) : Decidable (step7 a10 a2 a3 a6 a7 a9 a8) := by unfold step7; infer_instance
private def step6 (a10 a2 a3 a6 a7 a9 : Fin 6) : Prop :=
  ∀ a8 : Fin 6, link a6 a8 → link a7 a8 → link a9 a8 → step7 a10 a2 a3 a6 a7 a9 a8
private instance (a10 a2 a3 a6 a7 a9 : Fin 6) : Decidable (step6 a10 a2 a3 a6 a7 a9) := by unfold step6; infer_instance
private def step5 (a10 a2 a3 a6 a7 : Fin 6) : Prop :=
  ∀ a9 : Fin 6, link 1 a9 → link a3 a9 → link a7 a9 → step6 a10 a2 a3 a6 a7 a9
private instance (a10 a2 a3 a6 a7 : Fin 6) : Decidable (step5 a10 a2 a3 a6 a7) := by unfold step5; infer_instance
private def step4 (a10 a2 a3 a6 : Fin 6) : Prop :=
  ∀ a7 : Fin 6, link a2 a7 → link a3 a7 → link a6 a7 → step5 a10 a2 a3 a6 a7
private instance (a10 a2 a3 a6 : Fin 6) : Decidable (step4 a10 a2 a3 a6) := by unfold step4; infer_instance
private def step3 (a10 a2 a3 : Fin 6) : Prop :=
  ∀ a6 : Fin 6, link 0 a6 → link a2 a6 → step4 a10 a2 a3 a6
private instance (a10 a2 a3 : Fin 6) : Decidable (step3 a10 a2 a3) := by unfold step3; infer_instance
private def step2 (a10 a2 : Fin 6) : Prop :=
  ∀ a3 : Fin 6, link 1 a3 → link a10 a3 → link a2 a3 → step3 a10 a2 a3
private instance (a10 a2 : Fin 6) : Decidable (step2 a10 a2) := by unfold step2; infer_instance
private def step1 (a10 : Fin 6) : Prop :=
  ∀ a2 : Fin 6, link 0 a2 → link a10 a2 → step2 a10 a2
private instance (a10 : Fin 6) : Decidable (step1 a10) := by unfold step1; infer_instance
private def step0 : Prop :=
  ∀ a10 : Fin 6, link 0 a10 → link 1 a10 → step1 a10
private instance : Decidable (step0 ) := by unfold step0; infer_instance

private lemma finite_obstruction : step0 := by decide

private lemma finite_locked : KempeLocked dart := by
  apply (locked_iff_no_test dart).mpr
  rintro ⟨f,x,y,edges⟩
  change f 0 = 0 at x
  change f 1 = 1 at y
  have mapEdge (i j : Fin 12) (e : punctured.Adj i j) := edges i j e
  apply finite_obstruction
    (f 10) (by simpa only [x] using mapEdge 0 10 (by decide)) (by simpa only [y] using mapEdge 1 10 (by decide))
    (f 2) (by simpa only [x] using mapEdge 0 2 (by decide)) (mapEdge 10 2 (by decide))
    (f 3) (by simpa only [y] using mapEdge 1 3 (by decide)) (mapEdge 10 3 (by decide)) (mapEdge 2 3 (by decide))
    (f 6) (by simpa only [x] using mapEdge 0 6 (by decide)) (mapEdge 2 6 (by decide))
    (f 7) (mapEdge 2 7 (by decide)) (mapEdge 3 7 (by decide)) (mapEdge 6 7 (by decide))
    (f 9) (by simpa only [y] using mapEdge 1 9 (by decide)) (mapEdge 3 9 (by decide)) (mapEdge 7 9 (by decide))
    (f 8) (mapEdge 6 8 (by decide)) (mapEdge 7 8 (by decide)) (mapEdge 9 8 (by decide))
    (f 4) (by simpa only [x] using mapEdge 0 4 (by decide)) (mapEdge 6 4 (by decide)) (mapEdge 8 4 (by decide))
    (f 5) (by simpa only [y] using mapEdge 1 5 (by decide)) (mapEdge 9 5 (by decide)) (mapEdge 8 5 (by decide)) (mapEdge 4 5 (by decide))
    (f 11) (by simpa only [x] using mapEdge 0 11 (by decide)) (by simpa only [y] using mapEdge 1 11 (by decide)) (mapEdge 4 11 (by decide)) (mapEdge 5 11 (by decide))

-- Four internally disjoint paths for each nonadjacent unordered pair.
private def middle (i j : Fin 12) : Fin 4 → List (Fin 12) :=
  match i.val, j.val with
  | 0, 3 => ![[1],[2],[10],[6,7]]
  | 0, 5 => ![[1],[4],[11],[6,8]]
  | 0, 7 => ![[2],[6],[1,3],[4,8]]
  | 0, 8 => ![[4],[6],[1,5],[2,7]]
  | 0, 9 => ![[1],[2,3],[4,5],[6,7]]
  | 1, 2 => ![[0],[3],[10],[9,7]]
  | 1, 4 => ![[0],[5],[11],[9,8]]
  | 1, 6 => ![[0],[3,2],[5,4],[9,7]]
  | 1, 7 => ![[3],[9],[0,2],[5,8]]
  | 1, 8 => ![[5],[9],[0,4],[3,7]]
  | 2, 4 => ![[0],[6],[7,8],[3,1,5]]
  | 2, 5 => ![[0,1],[3,9],[6,4],[7,8]]
  | 2, 8 => ![[6],[7],[0,4],[3,9]]
  | 2, 9 => ![[3],[7],[0,1],[6,8]]
  | 2, 11 => ![[0],[3,1],[6,4],[7,8,5]]
  | 3, 4 => ![[1,0],[2,6],[7,8],[9,5]]
  | 3, 5 => ![[1],[9],[7,8],[2,0,4]]
  | 3, 6 => ![[2],[7],[1,0],[9,8]]
  | 3, 8 => ![[7],[9],[1,5],[2,6]]
  | 3, 11 => ![[1],[2,0],[9,5],[7,6,4]]
  | 4, 7 => ![[6],[8],[0,2],[5,9]]
  | 4, 9 => ![[5],[8],[0,1],[6,7]]
  | 4, 10 => ![[0],[5,1],[6,2],[8,7,3]]
  | 5, 6 => ![[4],[8],[1,0],[9,7]]
  | 5, 7 => ![[8],[9],[1,3],[4,6]]
  | 5, 10 => ![[1],[4,0],[9,3],[8,6,2]]
  | 6, 9 => ![[7],[8],[0,1],[2,3]]
  | 6, 10 => ![[0],[2],[7,3],[4,5,1]]
  | 6, 11 => ![[0],[4],[8,5],[2,3,1]]
  | 7, 10 => ![[2],[3],[6,0],[9,1]]
  | 7, 11 => ![[2,0],[3,1],[6,4],[8,5]]
  | 8, 10 => ![[4,0],[5,1],[6,2],[7,3]]
  | 8, 11 => ![[4],[5],[6,0],[9,1]]
  | 9, 10 => ![[1],[3],[7,2],[5,4,0]]
  | 9, 11 => ![[1],[5],[8,4],[3,2,0]]
  | 10, 11 => ![[0],[1],[2,6,4],[3,9,5]]
  | _, _ => fun _ => []

private lemma paths_ok : ∀ i j : Fin 12, i < j → ¬T.Adj i j →
    (∀ k, (i :: (middle i j k ++ [j])).IsChain T.Adj) ∧
    ∀ k l, k ≠ l → ∀ w ∈ middle i j k, w ∉ middle i j l := by decide

private lemma walk_chain {V : Type} {G : SimpleGraph V} {allowed : Set V} (x y : V)
    (hx : x ∈ allowed) (hy : y ∈ allowed) (l : List V) (inside : ∀ z ∈ l, z ∈ allowed)
    (chain : (x :: (l ++ [y])).IsChain G.Adj) :
    (G.induce allowed).Reachable ⟨x,hx⟩ ⟨y,hy⟩ := by
  induction l generalizing x with
  | nil => exact (show (G.induce allowed).Adj ⟨x,hx⟩ ⟨y,hy⟩ from (List.isChain_cons_cons.mp chain).1).reachable
  | cons z zs ih =>
    obtain ⟨e,tail⟩ := List.isChain_cons_cons.mp chain
    have hz := inside z List.mem_cons_self
    exact (show (G.induce allowed).Adj ⟨x,hx⟩ ⟨z,hz⟩ from e).reachable.trans
      (ih z hz (fun u hu => inside u (List.mem_cons_of_mem _ hu)) tail)

private lemma four_conn (removed : Finset (Fin 12)) (small : removed.card < 4) :
    (T.induce {z | z ∉ removed}).Connected := by
  classical
  have oriented (i j : Fin 12) (lt : i < j) (hi : i ∉ removed) (hj : j ∉ removed) :
      (T.induce {z | z ∉ removed}).Reachable ⟨i,hi⟩ ⟨j,hj⟩ := by
    by_cases edge : T.Adj i j
    · exact (show (T.induce {z | z ∉ removed}).Adj ⟨i,hi⟩ ⟨j,hj⟩ from edge).reachable
    obtain ⟨paths,disj⟩ := paths_ok i j lt edge
    suffices free : ∃ k, ∀ z ∈ middle i j k, z ∉ removed by
      obtain ⟨k,avoid⟩ := free
      exact walk_chain i j hi hj _ avoid (paths k)
    by_contra! blocked
    choose w hw hit using blocked
    have inj : Function.Injective w := by
      intro k l eq
      by_contra ne
      exact disj k l ne (w k) (hw k) (eq ▸ hw l)
    have le := card_le_card_of_injOn (s := (univ : Finset (Fin 4))) (t := removed)
      w (fun k _ => hit k) inj.injOn
    simp at le
    omega
  have inhabit : Nonempty {z : Fin 12 // z ∉ removed} := by
    suffices ∃ z, z ∉ removed by obtain ⟨z,hz⟩ := this; exact ⟨⟨z,hz⟩⟩
    by_contra! all
    have eq := eq_univ_of_forall all
    simp [eq] at small
  refine @SimpleGraph.Connected.mk _ _ ?_ inhabit
  intro x y
  rcases lt_trichotomy x.val y.val with h|h|h
  · exact oriented _ _ h x.property y.property
  · exact (Subtype.ext h) ▸ Reachable.refl _
  · exact (oriented _ _ h y.property x.property).symm

private def sphere : SphereTriangulation T where
  rotate := rot
  vertex_orbits := orbits
  triangular := faces
  euler := by rw [Nat.card_eq_fintype_card]; decide
  four_connected := four_conn

private def region := configurationVertices sphere dart
private lemma region_iff : ∀ i : Fin 12, i ∈ region ↔ i.val < 10 := by
  change ∀ i : Fin 12, (i ≠ 10 ∧ i ≠ 11) ↔ _
  decide

private def incl (i : Fin 10) : Fin 12 := ⟨i.val,by omega⟩
private def regionEquiv : Fin 10 ≃ region where
  toFun i := ⟨incl i,(region_iff _).mpr i.isLt⟩
  invFun v := ⟨v.val.val,(region_iff _).mp v.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance decDiamond : DecidableRel birkhoffDiamond.Adj := fun i j => by
  unfold birkhoffDiamond
  rw [fromEdgeSet_adj]
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  infer_instance

private def diamondIso : birkhoffDiamond ≃g punctured.induce region where
  toEquiv := regionEquiv
  map_rel_iff' := by
    have entries : ∀ i j : Fin 10, punctured.Adj (incl i) (incl j) ↔ birkhoffDiamond.Adj i j := by decide
    exact fun {i j} => entries i j

/-- The order-twelve example of Tilley, Figures 2 and 3, realizes the
specific labeled diamond under the problem's dart-rotation convention. -/
theorem diamond_configuration : IsConfiguration birkhoffDiamond 0 1 :=
  ⟨12,T,sphere,dart,by decide,finite_locked,diamondIso,rfl,rfl⟩

private lemma minimal_iso {V : Type} {H : SimpleGraph V} {x y : V}
    (fund : IsFundamental H x y) (f : Fin 10 ↪ V)
    (fx : f 0 = x) (fy : f 1 = y) (map : ∀ a b, birkhoffDiamond.Adj a b → H.Adj (f a) (f b)) :
    ∃ e : birkhoffDiamond ≃g H, e 0 = x ∧ e 1 = y := by
  classical
  have maximal : ¬(¬Function.Surjective f ∨ ∃ a b, H.Adj (f a) (f b) ∧ ¬birkhoffDiamond.Adj a b) :=
    fun h => fund.2 ⟨Fin 10,birkhoffDiamond,0,1,f,diamond_configuration,fx,fy,map,h⟩
  have onto := not_not.mp (not_or.mp maximal).1
  let e : birkhoffDiamond ≃g H :=
    { toEquiv := Equiv.ofBijective f ⟨f.injective,onto⟩
      map_rel_iff' := fun {a b} => ⟨fun h => by
        by_contra absent
        exact maximal (Or.inr ⟨a,b,h,absent⟩),map a b⟩ }
  exact ⟨e,fx,fy⟩

private lemma link_iff : ∀ i j : Fin 6, link i j ↔ i ≠ j ∧
    (4 ≤ i.val ∨ 4 ≤ j.val ∨ i.val+2=j.val ∨ j.val+2=i.val) := by decide

private def Contains {V : Type} (H : SimpleGraph V) (x y : V) : Prop :=
  ∃ f : Fin 10 ↪ V, f 0 = x ∧ f 1 = y ∧
    ∀ a b, birkhoffDiamond.Adj a b → H.Adj (f a) (f b)

private noncomputable def orderSize {V : Type} (H : SimpleGraph V) :=
  Nat.card V + Nat.card {p : V × V // H.Adj p.1 p.2}

private lemma strict_card {A B : Type} [Finite A] [Finite B] (f : A → B)
    (inj : Function.Injective f) (notOnto : ¬Function.Surjective f) : Nat.card A < Nat.card B := by
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  simpa only [Nat.card_eq_fintype_card] using Fintype.card_lt_of_injective_not_surjective f inj notOnto

private lemma size_decreases {V W : Type} [Finite V] (H : SimpleGraph V) (K : SimpleGraph W)
    (f : W ↪ V) (map : ∀ a b, K.Adj a b → H.Adj (f a) (f b))
    (proper : ¬Function.Surjective f ∨ ∃ a b, H.Adj (f a) (f b) ∧ ¬K.Adj a b) :
    orderSize K < orderSize H := by
  classical
  let _ : Finite W := Finite.of_injective f f.injective
  let D (X : Type) (G : SimpleGraph X) := {p : X × X // G.Adj p.1 p.2}
  let g : D W K → D V H := fun p => ⟨(f p.val.1,f p.val.2),map _ _ p.property⟩
  have gi : Function.Injective g := fun p q eq => Subtype.ext (Prod.ext
    (f.injective (congrArg (fun t => t.val.1) eq)) (f.injective (congrArg (fun t => t.val.2) eq)))
  change Nat.card W + Nat.card (D W K) < Nat.card V + Nat.card (D V H)
  rcases proper with miss|⟨a,b,edge,missing⟩
  · exact Nat.add_lt_add_of_lt_of_le (strict_card f f.injective miss) (Nat.card_le_card_of_injective g gi)
  · apply Nat.add_lt_add_of_le_of_lt (Nat.card_le_card_of_injective f f.injective)
    apply strict_card g gi
    intro onto
    obtain ⟨p,h⟩ := onto ⟨(f a,f b),edge⟩
    have left := f.injective (congrArg (fun t => t.val.1) h)
    have right := f.injective (congrArg (fun t => t.val.2) h)
    exact missing (left ▸ right ▸ p.property)

private lemma unavoidable (classified : type_of% @OMA.S_mo_334039.main) {V : Type}
    {H : SimpleGraph V} {x y : V} (config : IsConfiguration H x y) : Contains H x y := by
  classical
  by_cases minimal : IsFundamental H x y
  · obtain ⟨e,ex,ey⟩ := classified V H x y minimal
    exact ⟨e.toEquiv.toEmbedding,ex,ey,fun _ _ h => e.map_adj_iff.mpr h⟩
  obtain ⟨W,K,u,v,f,hk,fx,fy,map,proper⟩ := not_not.mp (fun h => minimal ⟨config,h⟩)
  obtain ⟨g,g0,g1,gm⟩ := unavoidable classified hk
  exact ⟨g.trans f,(congrArg f g0).trans fx,(congrArg f g1).trans fy,fun a b edge => map _ _ (gm a b edge)⟩
termination_by orderSize H
decreasing_by
  obtain ⟨n,T,r,d,_,_,e,_,_⟩ := config
  let _ : Finite V := Finite.of_injective e e.injective
  exact size_decreases H K f map proper

private def Criterion (n : ℕ) (T : SimpleGraph (Fin n)) (r : SphereTriangulation T) (d : T.Dart) :=
  (∃ f : Fin 10 ↪ Fin n, f 0 = d.fst ∧ f 1 = d.snd ∧ (∀ i, f i ∈ configurationVertices r d) ∧
    ∀ i j, birkhoffDiamond.Adj i j → (T.deleteEdges {d.edge}).Adj (f i) (f j)) ∨
    Test (T.deleteEdges {d.edge}) d.fst d.snd

private lemma necessary (classified : type_of% @OMA.S_mo_334039.main)
    {n : ℕ} (T : SimpleGraph (Fin n)) (r : SphereTriangulation T) (d : T.Dart) (sz : 5 ≤ n) :
    Criterion n T r d := by
  classical
  by_cases test : Test (T.deleteEdges {d.edge}) d.fst d.snd
  · exact Or.inr test
  have lock := (locked_iff_no_test d).mpr test
  let S := configurationVertices r d
  let H := (T.deleteEdges {d.edge}).induce S
  by_cases members : d.fst ∈ S ∧ d.snd ∈ S
  · let x : S := ⟨d.fst,members.1⟩
    let y : S := ⟨d.snd,members.2⟩
    have cfg : IsConfiguration H x y := by
      refine ⟨n,T,r,d,sz,lock,(SimpleGraph.Iso.refl : H ≃g H),?_,?_⟩ <;> rfl
    obtain ⟨e,ex,ey,map⟩ := unavoidable classified cfg
    exact Or.inl ⟨e.trans (Function.Embedding.subtype _),congrArg Subtype.val ex,
      congrArg Subtype.val ey,fun i => (e i).property,map⟩
  · exfalso
    apply members
    have along (a : T.Dart) : (r.rotate a).fst = a.fst :=
      ((r.vertex_orbits a (r.rotate a)).mpr ⟨1,rfl⟩).symm
    have ap (a : T.Dart) : (faceNext r.rotate a).snd ≠ a.snd ∧ (faceNext r.rotate a).snd ≠ a.fst := by
      let F := faceNext r.rotate
      have start (u : T.Dart) : (F u).fst = u.snd := along u.symm
      have back3 := (r.triangular a).1
      change F (F (F a)) = a at back3
      constructor
      · exact fun h => (F a).fst_ne_snd ((start a).trans h.symm)
      · intro h
        have h1 := start (F a)
        have h2 := start (F (F a))
        have h3 := congrArg (fun u : T.Dart => u.fst) back3
        exact (F (F a)).fst_ne_snd (h1.trans (h.trans (h3.symm.trans h2)))
    exact ⟨⟨(ap d).2.symm,(ap d.symm).1.symm⟩,⟨(ap d).1.symm,(ap d.symm).2.symm⟩⟩

/-- Finite initial test, up to and including the order of the certified example. -/
def H1 : Prop := ∀ (n : ℕ) (T : SimpleGraph (Fin n)) (r : SphereTriangulation T) (d : T.Dart),
  5 ≤ n → n ≤ 12 →
  (∃ f : Fin 10 ↪ Fin n, f 0 = d.fst ∧ f 1 = d.snd ∧ (∀ i, f i ∈ configurationVertices r d) ∧
    ∀ i j, birkhoffDiamond.Adj i j → (T.deleteEdges {d.edge}).Adj (f i) (f j)) ∨
  ∃ g : Fin n → Fin 6, g d.fst = 0 ∧ g d.snd = 1 ∧ ∀ u v, (T.deleteEdges {d.edge}).Adj u v →
    g u ≠ g v ∧ (4 ≤ (g u).val ∨ 4 ≤ (g v).val ∨ (g u).val+2=(g v).val ∨ (g v).val+2=(g u).val)

/-- The same rooted-subgraph or fixed-target homomorphism test at larger orders. -/
def H2 : Prop := ∀ (n : ℕ) (T : SimpleGraph (Fin n)) (r : SphereTriangulation T) (d : T.Dart),
  5 ≤ n → 12 < n →
  (∃ f : Fin 10 ↪ Fin n, f 0 = d.fst ∧ f 1 = d.snd ∧ (∀ i, f i ∈ configurationVertices r d) ∧
    ∀ i j, birkhoffDiamond.Adj i j → (T.deleteEdges {d.edge}).Adj (f i) (f j)) ∨
  ∃ g : Fin n → Fin 6, g d.fst = 0 ∧ g d.snd = 1 ∧ ∀ u v, (T.deleteEdges {d.edge}).Adj u v →
    g u ≠ g v ∧ (4 ≤ (g u).val ∨ 4 ≤ (g v).val ∨ (g u).val+2=(g v).val ∨ (g v).val+2=(g u).val)

/-- Descent in vertex count plus oriented-edge count gives the converse:
the characterization by the two graph certificates loses no cases. -/
theorem tests_necessary (classified : type_of% @OMA.S_mo_334039.main) : H1 ∧ H2 := by
  constructor <;> intro n T r d sz _ <;> simpa only [Criterion,Test,link_iff] using necessary classified T r d sz

theorem main : H1 → H2 → type_of% @OMA.S_mo_334039.main := by
  intro small large V H x y fund
  obtain ⟨n,T,r,d,sz,lock,e,ex,ey⟩ := fund.1
  have check : Criterion n T r d := by
    by_cases low : n ≤ 12
    · simpa only [Criterion,Test,link_iff] using small n T r d sz low
    · simpa only [Criterion,Test,link_iff] using large n T r d sz (Nat.lt_of_not_ge low)
  obtain ⟨f,fx,fy,inside,map⟩ := check.resolve_right ((locked_iff_no_test d).mp lock)
  let into : Fin 10 ↪ configurationVertices r d :=
    ⟨fun i => ⟨f i,inside i⟩,fun i j h => f.injective (congrArg Subtype.val h)⟩
  apply minimal_iso fund (into.trans e.symm.toEquiv.toEmbedding)
  · change e.symm (into 0) = x
    exact e.symm_apply_eq.mpr (Subtype.ext (fx.trans ex.symm))
  · change e.symm (into 1) = y
    exact e.symm_apply_eq.mpr (Subtype.ext (fy.trans ey.symm))
  · intro i j h
    exact e.symm.map_adj_iff.mpr (show (induce (configurationVertices r d) (T.deleteEdges {d.edge})).Adj
      (into i) (into j) from map _ _ h)

end OMA.R_mo_334039_R1
