import OMAStatements.S_opg_5_local_tensions

/-!
# Simplifying embeddings for DeVos's local-tension conjecture

At edge-width at least three, distinct parallel arcs represent the same
endpoint-relative path class after aligning their directions. A local tension
on one representative per unordered endpoint pair therefore extends to all
parallel copies. Finite-dimensional linear algebra compresses the contractible-walk equations.
The two residuals separate closed surfaces with and without torsion in the
abelianized fundamental group.
-/

namespace OMA.R_opg_5_local_tensions_R1

section

open OMA.S_opg_5_local_tensions Module Submodule

variable {V E S : Type} [TopologicalSpace S]

/-- Signed walk height as a linear functional on rational edge weights. -/
private def heightRow {src dst : E → V} {u v : V} (p : Walk src dst u v) :
    Module.Dual ℚ (E → ℚ) :=
  match p with
  | .nil _ => 0
  | .step e rev tail => (if rev then -(LinearMap.proj e) else LinearMap.proj e) + heightRow tail

private theorem heightRow_apply_int {src dst : E → V} {u v : V} (p : Walk src dst u v)
    (weight : E → ℤ) : heightRow p (fun e => (weight e : ℚ)) = (p.height weight : ℚ) := by
  induction p with
  | nil => rfl
  | step e rev tail ih => cases rev <;> simp [heightRow, Walk.height, ih]

/-- The incidence gradient from vertex potentials to edge weights. -/
private def gradient (src dst : E → V) : (V → ℚ) →ₗ[ℚ] (E → ℚ) where
  toFun c e := c (dst e) - c (src e)
  map_add' c d := by ext e; simp only [Pi.add_apply]; ring
  map_smul' a c := by ext e; simp [mul_sub]

private theorem row_gradient {src dst : E → V} {u v : V} (p : Walk src dst u v)
    (c : V → ℚ) : heightRow p (gradient src dst c) = c v - c u := by
  induction p with
  | nil => simp [heightRow]
  | step e rev tail ih =>
    calc
      _ = (if rev then -(gradient src dst c e) else gradient src dst c e) +
          heightRow tail (gradient src dst c) := by cases rev <;> rfl
      _ = _ := by
        rw [ih]
        cases rev <;> simp [gradient, startVertex, endVertex]

/-- A single finite family of walks tests the local constraints for every integer weight. -/
private theorem finite_null_constraints [Finite E] (G : Embedding V E S) :
    ∃ m : ℕ, m + Module.finrank ℚ (gradient G.src G.dst).range ≤ Nat.card E ∧
      ∃ base : Fin m → V,
      ∃ test : ∀ i, Walk G.src G.dst (base i) (base i),
        (∀ i, IsContractible G (test i)) ∧
        ∀ weight : E → ℤ, (∀ i, (test i).height weight = 0) ↔
          ∀ (u : V) (p : Walk G.src G.dst u u), IsContractible G p → p.height weight = 0 := by
  classical
  let := Fintype.ofFinite E
  let A : Set (Module.Dual ℚ (E → ℚ)) :=
    {row | ∃ (u : V) (p : Walk G.src G.dst u u), IsContractible G p ∧ heightRow p = row}
  let m := Module.finrank ℚ (span ℚ A)
  obtain ⟨rows, hrows, hspan, _⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ A
  choose base test hnull hrow using hrows
  let D := (gradient G.src G.dst).range
  have hsub : span ℚ A ≤ D.dualAnnihilator := by
    rw [span_le]
    rintro _ ⟨u, p, _, rfl⟩
    refine (Submodule.mem_dualAnnihilator _).mpr ?_
    rintro _ ⟨c, rfl⟩
    simp [row_gradient]
  have hm : m + Module.finrank ℚ D ≤ Nat.card E := by
    have hle : m ≤ Module.finrank ℚ D.dualAnnihilator := Submodule.finrank_mono hsub
    have hdim := Subspace.finrank_add_finrank_dualAnnihilator_eq D
    rw [Module.finrank_pi_fintype] at hdim
    rw [Nat.card_eq_fintype_card]
    simp at hdim
    omega
  refine ⟨m, hm, base, test, hnull, fun weight => ⟨?_, fun h i => h (base i) (test i) (hnull i)⟩⟩
  intro h u p hp
  let eval : Module.Dual ℚ (E → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun row => row (fun e => (weight e : ℚ))
      map_add' := by simp
      map_smul' := by simp }
  have hker : span ℚ A ≤ LinearMap.ker eval := by
    rw [← hspan, span_le]
    rintro _ ⟨i, rfl⟩
    change rows i ∈ LinearMap.ker eval
    rw [LinearMap.mem_ker, ← hrow i]
    change heightRow (test i) (fun e => (weight e : ℚ)) = 0
    simp [heightRow_apply_int, h i]
  have hrowp : heightRow p ∈ A := ⟨u,p,hp,rfl⟩
  have hep := LinearMap.mem_ker.mp (hker (subset_span hrowp))
  change heightRow p (fun e => (weight e : ℚ)) = 0 at hep
  exact_mod_cast (heightRow_apply_int p weight).symm.trans hep


end

section

open OMA.S_opg_5_local_tensions

variable {V E S : Type} [TopologicalSpace S]
variable {src dst : E → V}

/-- Concatenation of walks for the edge-indexed multigraph model. -/
private def append {u v z : V} (p : Walk src dst u v) (q : Walk src dst v z) :
    Walk src dst u z :=
  match p with
  | .nil _ => q
  | .step e rev t => .step e rev (append t q)

private theorem height_append (weight : E → ℤ) {u v z : V}
    (p : Walk src dst u v) (q : Walk src dst v z) :
    (append p q).height weight = p.height weight + q.height weight := by
  induction p with
  | nil => simp [append, Walk.height]
  | step e rev t ih => simp [append, Walk.height, ih, add_assoc]

private theorem path_append (G : Embedding V E S) {u v z : V}
    (p : Walk G.src G.dst u v) (q : Walk G.src G.dst v z) :
    ((append p q).toPath G).Homotopic ((p.toPath G).trans (q.toPath G)) := by
  induction p with
  | nil => exact (Path.Homotopic.refl_trans (q.toPath G)).symm
  | step e rev t ih =>
    exact ((Path.Homotopic.refl (G.traverse e rev)).hcomp (ih q)).trans
      (Path.Homotopic.trans_assoc (G.traverse e rev) (t.toPath G) (q.toPath G)).symm


end

section

open OMA.S_opg_5_local_tensions

variable {V E S : Type} [TopologicalSpace S]
variable {src dst : E → V}

private theorem height_gradient {u v : V} (p : Walk src dst u v) (f : V → ℤ) :
    p.height (fun e => f (dst e) - f (src e)) = f v - f u := by
  induction p with
  | nil => simp [Walk.height]
  | step e rev tail ih =>
    change (if rev then -(f (dst e) - f (src e)) else f (dst e) - f (src e)) +
      tail.height _ = _
    rw [ih]
    cases rev <;> simp [startVertex, endVertex]


end

section

open OMA.S_opg_5_local_tensions

variable {V E F S : Type} [TopologicalSpace S]
variable {src dst : E → V}

/-- A single traversal, including its terminal vertex. -/
private def oneStep (e : E) (rev : Bool) :
    Walk src dst (startVertex src dst e rev) (endVertex src dst e rev) :=
  .step e rev (.nil _)

/-- Transport a graph walk while keeping its traversed edges. -/
private def castWalk {u v u' v' : V} (p : Walk src dst u v) (hu : u = u') (hv : v = v') :
    Walk src dst u' v' := by subst u'; subst v'; exact p

@[simp] theorem edges_castWalk {u v u' v' : V} (p : Walk src dst u v) (hu : u = u') (hv : v = v') :
    (castWalk p hu hv).edges = p.edges := by subst u'; subst v'; rfl

private theorem vertices_castWalk {u v u' v' : V} (p : Walk src dst u v) (hu : u = u') (hv : v = v') :
    (castWalk p hu hv).verticesBeforeEnd = p.verticesBeforeEnd := by subst u'; subst v'; rfl

private theorem height_castWalk {u v u' v' : V} (p : Walk src dst u v) (hu : u = u') (hv : v = v')
    (weight : E → ℤ) : (castWalk p hu hv).height weight = p.height weight := by
  subst u'; subst v'; rfl

private def substituteWalk {src' dst' : F → V}
    (f : ∀ e rev, Walk src' dst' (startVertex src dst e rev) (endVertex src dst e rev))
    {u v : V} (p : Walk src dst u v) : Walk src' dst' u v :=
  match p with
  | .nil u => .nil u
  | .step e rev tail => append (f e rev) (substituteWalk f tail)

private theorem substitute_height {src' dst' : F → V}
    (f : ∀ e rev, Walk src' dst' (startVertex src dst e rev) (endVertex src dst e rev))
    (w : E → ℤ) (w' : F → ℤ)
    (h : ∀ e rev, (f e rev).height w' = if rev then -w e else w e)
    {u v : V} (p : Walk src dst u v) : (substituteWalk f p).height w' = p.height w := by
  induction p with
  | nil => rfl
  | step e rev tail ih =>
    calc
      _ = (f e rev).height w' + (substituteWalk f tail).height w' :=
        height_append w' (f e rev) _
      _ = _ := by rw [h, ih]; rfl

private theorem substitute_path (G : Embedding V E S) (H : Embedding V F S)
    (hvertex : H.vertex = G.vertex)
    (f : ∀ e rev, Walk H.src H.dst (startVertex G.src G.dst e rev) (endVertex G.src G.dst e rev))
    (h : ∀ e rev, ((f e rev).toPath H).Homotopic
      ((G.traverse e rev).cast (congrArg (fun j : V ↪ S => j _) hvertex)
        (congrArg (fun j : V ↪ S => j _) hvertex)))
    {u v : V} (p : Walk G.src G.dst u v) :
    ((substituteWalk f p).toPath H).Homotopic
      ((p.toPath G).cast (congrArg (fun j : V ↪ S => j u) hvertex)
        (congrArg (fun j : V ↪ S => j v) hvertex)) := by
  induction p with
  | nil =>
    have hc {x y : S} (e : x = y) : (Path.refl x).Homotopic ((Path.refl y).cast e e) := by
      cases e
      exact Path.Homotopic.refl _
    exact hc (congrArg (fun j : V ↪ S => j _) hvertex)
  | step e rev tail ih =>
    exact (path_append H _ _).trans ((h e rev).hcomp ih)

private theorem path_castWalk (G : Embedding V E S) {u v u' v' : V}
    (p : Walk G.src G.dst u v) (hu : u = u') (hv : v = v') :
    (castWalk p hu hv).toPath G =
      (p.toPath G).cast (congrArg G.vertex hu.symm) (congrArg G.vertex hv.symm) := by
  subst u'; subst v'; rfl

private theorem edges_append {u v z : V} (p : Walk src dst u v) (q : Walk src dst v z) :
    (append p q).edges = p.edges ++ q.edges := by
  induction p with
  | nil => rfl
  | step e rev t ih => simp [append, Walk.edges, ih]

private theorem vertices_append {u v z : V} (p : Walk src dst u v) (q : Walk src dst v z) :
    (append p q).verticesBeforeEnd = p.verticesBeforeEnd ++ q.verticesBeforeEnd := by
  induction p with
  | nil => rfl
  | step e rev t ih => simp [append, Walk.verticesBeforeEnd, ih]

private theorem path_oneStep (G : Embedding V E S) (e : E) (b : Bool) :
    ((oneStep (src := G.src) (dst := G.dst) e b).toPath G).Homotopic (G.traverse e b) :=
  Path.Homotopic.trans_refl _

private theorem reverse_start (e : E) (b : Bool) :
    startVertex src dst e (!b) = endVertex src dst e b := by cases b <;> rfl

private theorem reverse_end (e : E) (b : Bool) :
    endVertex src dst e (!b) = startVertex src dst e b := by cases b <;> rfl

private theorem reverse_path (G : Embedding V E S) (e : E) (b : Bool) :
    G.traverse e (!b) =
      ((G.traverse e b).symm).cast
        (congrArg G.vertex (reverse_start e b)) (congrArg G.vertex (reverse_end e b)) := by
  cases b
  · rfl
  · exact (Path.symm_symm (G.arc e)).symm

private theorem castHomotopic {a b a' b' : S} {p q : Path a b} (h : p.Homotopic q)
    (ha : a' = a) (hb : b' = b) : (p.cast ha hb).Homotopic (q.cast ha hb) := by
  subst a'; subst b'; exact h

/-- At edge-width at least three, two parallel edge traversals agree in the
fundamental groupoid after aligning direction and endpoints. -/
private theorem parallel_paths_homotopic (G : Embedding V E S) (hwidth : HasEdgeWidthAtLeast G 3)
    (e f : E) (b d : Bool) (hne : e ≠ f)
    (ha : startVertex G.src G.dst f d = startVertex G.src G.dst e b)
    (hz : endVertex G.src G.dst f d = endVertex G.src G.dst e b) :
    (G.traverse e b).Homotopic ((G.traverse f d).cast
      (congrArg G.vertex ha.symm) (congrArg G.vertex hz.symm)) := by
  let u := startVertex G.src G.dst e b
  let v := endVertex G.src G.dst e b
  let p : Walk G.src G.dst u v := oneStep e b
  let q : Walk G.src G.dst v u :=
    castWalk (oneStep f (!d)) ((reverse_start f d).trans hz) ((reverse_end f d).trans ha)
  have huv : u ≠ v := by
    cases b
    · exact G.loopless e
    · exact (G.loopless e).symm
  have he : (append p q).edges = [e,f] := by simp [edges_append, p, q, oneStep, Walk.edges]
  have hv : (append p q).verticesBeforeEnd = [u,v] := by
    rw [vertices_append, show q.verticesBeforeEnd = [v] from by
      simp [q, vertices_castWalk, oneStep, Walk.verticesBeforeEnd, reverse_start, hz, v]]
    rfl
  have hloop := hwidth u (append p q) (by simp [he]) (by simp [he])
    (by simp [he,hne]) (by simp [hv,huv])
  let α : Path (G.vertex u) (G.vertex v) := G.traverse e b
  let β : Path (G.vertex u) (G.vertex v) :=
    (G.traverse f d).cast (congrArg G.vertex ha.symm) (congrArg G.vertex hz.symm)
  have hq : (q.toPath G).Homotopic β.symm := by
    dsimp only [q]
    rw [path_castWalk]
    have hcast := castHomotopic (path_oneStep G f (!d))
      (congrArg G.vertex ((reverse_start f d).trans hz).symm)
      (congrArg G.vertex ((reverse_end f d).trans ha).symm)
    rw [reverse_path G f d] at hcast
    exact hcast
  have hαβ := (path_append G p q).trans ((path_oneStep G e b).hcomp hq)
  have hc : (α.trans β.symm).Homotopic (Path.refl (G.vertex u)) := hαβ.symm.trans hloop
  have H := hc.hcomp (Path.Homotopic.refl β)
  exact ((Path.Homotopic.trans_assoc α β.symm β).trans
    ((Path.Homotopic.refl α).hcomp (Path.Homotopic.symm_trans β)) |>.trans
      (Path.Homotopic.trans_refl α)).symm.trans
    (H.trans (Path.Homotopic.refl_trans β))


end

section

open OMA.S_opg_5_local_tensions
open scoped Sym2

variable {V E F S : Type} [TopologicalSpace S]

/-- Retain the edges indexed by an injection. -/
private def restrictEdges (G : Embedding V E S) (i : F ↪ E) : Embedding V F S where
  src := G.src ∘ i
  dst := G.dst ∘ i
  loopless e := G.loopless (i e)
  vertex := G.vertex
  arc e := G.arc (i e)
  arc_injective e := G.arc_injective (i e)
  vertex_on_arc v e t := G.vertex_on_arc v (i e) t
  intersection_at_vertex e f h := G.intersection_at_vertex (i e) (i f) (i.injective.ne h)

private def includeWalk (G : Embedding V E S) (i : F ↪ E) {u v : V}
    (p : Walk (restrictEdges G i).src (restrictEdges G i).dst u v) : Walk G.src G.dst u v :=
  match p with
  | .nil u => .nil u
  | .step e rev t => .step (i e) rev (includeWalk G i t)

private theorem include_edges (G : Embedding V E S) (i : F ↪ E) {u v : V}
    (p : Walk (restrictEdges G i).src (restrictEdges G i).dst u v) :
    (includeWalk G i p).edges = p.edges.map i := by
  induction p with
  | nil => rfl
  | step e b t ih =>
    change i e :: (includeWalk G i t).edges = i e :: t.edges.map i
    exact congrArg (List.cons (i e)) ih

private theorem include_vertices (G : Embedding V E S) (i : F ↪ E) {u v : V}
    (p : Walk (restrictEdges G i).src (restrictEdges G i).dst u v) :
    (includeWalk G i p).verticesBeforeEnd = p.verticesBeforeEnd := by
  induction p with
  | nil => rfl
  | step e b t ih =>
    let a := startVertex G.src G.dst (i e) b
    change a :: (includeWalk G i t).verticesBeforeEnd = a :: t.verticesBeforeEnd
    exact congrArg (List.cons a) ih

private theorem include_path (G : Embedding V E S) (i : F ↪ E) {u v : V}
    (p : Walk (restrictEdges G i).src (restrictEdges G i).dst u v) :
    (includeWalk G i p).toPath G = p.toPath (restrictEdges G i) := by
  induction p with
  | nil => rfl
  | step e b t ih =>
    have he : G.traverse (i e) b = (restrictEdges G i).traverse e b := by cases b <;> rfl
    exact congrArg₂ Path.trans he ih

private theorem include_height (G : Embedding V E S) (i : F ↪ E) {u v : V}
    (p : Walk (restrictEdges G i).src (restrictEdges G i).dst u v) (weight : E → ℤ) :
    (includeWalk G i p).height weight = p.height (weight ∘ i) := by
  induction p with
  | nil => rfl
  | step e b t ih =>
    let a := if b then -weight (i e) else weight (i e)
    change a + (includeWalk G i t).height weight = a + t.height (weight ∘ i)
    exact congrArg (a + ·) ih

private theorem edge_width_restrict (G : Embedding V E S) (i : F ↪ E) (c : ℕ)
    (h : HasEdgeWidthAtLeast G c) : HasEdgeWidthAtLeast (restrictEdges G i) c := by
  intro u p hpos hlt he hv
  have hn := h u (includeWalk G i p) (by simpa [include_edges] using hpos)
    (by simpa [include_edges] using hlt)
    (by rw [include_edges]; exact he.map i.injective)
    (by simpa only [include_vertices] using hv)
  unfold IsContractible at hn ⊢
  exact (include_path G i p) ▸ hn

private theorem tension_restrict (G : Embedding V E S) (i : F ↪ E) (h : HasFiveLocalTension G) :
    HasFiveLocalTension (restrictEdges G i) := by
  obtain ⟨weight, hweight, hz⟩ := h
  refine ⟨weight ∘ i, fun e => hweight (i e), fun u p hp => ?_⟩
  rw [← include_height]
  apply hz u (includeWalk G i p)
  unfold IsContractible at hp ⊢
  exact (include_path G i p).symm ▸ hp

private theorem aligned_traversals (G : Embedding V E S) (hwidth : HasEdgeWidthAtLeast G 3)
    (e f : E) (b d : Bool)
    (ha : startVertex G.src G.dst f d = startVertex G.src G.dst e b)
    (hz : endVertex G.src G.dst f d = endVertex G.src G.dst e b) :
    (G.traverse e b).Homotopic ((G.traverse f d).cast
      (congrArg G.vertex ha.symm) (congrArg G.vertex hz.symm)) := by
  by_cases h : e = f
  · subst f
    have hbd : b = d := by
      cases b <;> cases d <;> first | rfl | exact False.elim (G.loopless e ha) |
        exact False.elim (G.loopless e ha.symm)
    subst d
    exact Path.Homotopic.refl _
  · exact parallel_paths_homotopic G hwidth e f b d h ha hz

/-- One representative from each unordered endpoint pair suffices whenever
two-edge cycles are contractible. -/
private theorem parallel_representatives_equiv [Finite E] (G : Embedding V E S) (c : ℕ)
    (hc : 3 ≤ c) (hwidth : HasEdgeWidthAtLeast G c) :
    ∃ (F : Type) (_ : Finite F) (i : F ↪ E),
      Function.Injective (fun e => s(G.src (i e), G.dst (i e))) ∧
      HasEdgeWidthAtLeast (restrictEdges G i) c ∧
      (HasFiveLocalTension (restrictEdges G i) ↔ HasFiveLocalTension G) := by
  classical
  let ends (e : E) := s(G.src e, G.dst e)
  let F := Set.range ends
  let rep : F ↪ E := ⟨fun x => x.property.choose, fun x y h => by
    apply Subtype.ext
    exact x.property.choose_spec.symm.trans ((congrArg ends h).trans y.property.choose_spec)⟩
  let q (e : E) : F := ⟨ends e, ⟨e,rfl⟩⟩
  have repEnds (e : E) : ends (rep (q e)) = ends e := (q e).property.choose_spec
  let H := restrictEdges G rep
  refine ⟨F, inferInstance, rep, ?_, edge_width_restrict G rep c hwidth,
    ⟨?_,tension_restrict G rep⟩⟩
  · intro x y h
    apply Subtype.ext
    exact x.property.choose_spec.symm.trans (h.trans y.property.choose_spec)
  · rintro ⟨weight, hw, ht⟩
    have homDir (e : E) : ∃ d : Bool,
        startVertex H.src H.dst (q e) d = G.src e ∧
          endVertex H.src H.dst (q e) d = G.dst e := by
      rcases Sym2.eq_iff.mp (repEnds e) with h | h
      · exact ⟨false,h⟩
      · exact ⟨true,h.2,h.1⟩
    choose dir hsrc hdst using homDir
    let d (e : E) (b : Bool) := if b then !(dir e) else dir e
    have hs (e : E) (b : Bool) :
        startVertex H.src H.dst (q e) (d e b) = startVertex G.src G.dst e b := by
      cases b
      · exact hsrc e
      · exact (reverse_start (q e) (dir e)).trans (hdst e)
    have he (e : E) (b : Bool) :
        endVertex H.src H.dst (q e) (d e b) = endVertex G.src G.dst e b := by
      cases b
      · exact hdst e
      · exact (reverse_end (q e) (dir e)).trans (hsrc e)
    let steps (e : E) (b : Bool) : Walk H.src H.dst
        (startVertex G.src G.dst e b) (endVertex G.src G.dst e b) :=
      castWalk (oneStep (q e) (d e b)) (hs e b) (he e b)
    let weights (e : E) := if dir e then -weight (q e) else weight (q e)
    refine ⟨weights, fun e => ?_, fun u p hp => ?_⟩
    · cases h : dir e <;> simpa [weights,h] using hw (q e)
    · have hh (e : E) (b : Bool) :
          (steps e b).height weight = if b then -weights e else weights e := by
        cases hb : b <;> cases hd : dir e <;>
          simp [steps, height_castWalk, weights, oneStep, Walk.height, d, hd]
      have H3 : HasEdgeWidthAtLeast G 3 :=
        fun u w hp hl hn hv => hwidth u w hp (hl.trans_le hc) hn hv
      have hstep (e : E) (b : Bool) :
          ((steps e b).toPath H).Homotopic
            ((G.traverse e b).cast rfl rfl) := by
        dsimp only [steps]
        rw [path_castWalk]
        change ((Walk.toPath H (oneStep (q e) (d e b))).cast
          (congrArg H.vertex (hs e b).symm) (congrArg H.vertex (he e b).symm)).Homotopic
            (G.traverse e b)
        have hlocal := castHomotopic (path_oneStep H (q e) (d e b))
          (congrArg H.vertex (hs e b).symm) (congrArg H.vertex (he e b).symm)
        exact hlocal.trans (aligned_traversals G H3 e (rep (q e)) b (d e b) (hs e b) (he e b)).symm
      have hhomo := substitute_path G H rfl steps hstep p
      change ((substituteWalk steps p).toPath H).Homotopic (p.toPath G) at hhomo
      have hz := ht u (substituteWalk steps p) (hhomo.trans hp)
      rwa [substitute_height steps weights weight hh] at hz


end

open OMA.S_opg_5_local_tensions
open scoped Sym2

private def IsSimple {V E S : Type} [TopologicalSpace S] (G : Embedding V E S) : Prop :=
  Function.Injective fun e => s(G.src e, G.dst e)

private def HasFiveColoring {V E S : Type} [TopologicalSpace S] (G : Embedding V E S) : Prop :=
  ∃ c : V → Fin 5, ∀ e, c (G.src e) ≠ c (G.dst e)

private theorem of_five_coloring {V E S : Type} [TopologicalSpace S] (G : Embedding V E S)
    (hc : HasFiveColoring G) : HasFiveLocalTension G := by
  obtain ⟨c, hc⟩ := hc
  let f (v : V) : ℤ := (c v).val
  refine ⟨fun e => f (G.dst e) - f (G.src e), fun e => ?_, fun u p _ => ?_⟩
  · have ha := (c (G.src e)).isLt
    have hb := (c (G.dst e)).isLt
    have hn : (c (G.src e)).val ≠ (c (G.dst e)).val := fun h => hc e (Fin.ext h)
    constructor
    · apply abs_pos.mpr
      exact sub_ne_zero.mpr (fun h => hn (Int.ofNat.inj h.symm))
    · apply abs_lt.mpr
      dsimp [f]
      omega
  · simpa using height_gradient p f

/-- Detect the nonorientable closed-surface case by torsion in the integral
first homology group, expressed as the abelianized fundamental group. -/
private def HasAmbientTorsion (S : Type) [TopologicalSpace S] : Prop :=
  ∃ x : S, ∃ g : Abelianization (FundamentalGroup S x), g ≠ 1 ∧ IsOfFinOrder g

/-- Satisfy any family of contractible-walk equations no larger than
the edge-space dimension minus the incidence gradient rank. -/
private def FiniteTest {V E S : Type} [TopologicalSpace S] (G : Embedding V E S) : Prop :=
  ∀ m : ℕ, m + Module.finrank ℚ (gradient G.src G.dst).range ≤ Nat.card E →
    ∀ (base : Fin m → V) (test : ∀ i, Walk G.src G.dst (base i) (base i)),
      (∀ i, IsContractible G (test i)) →
      ∃ weight : E → ℤ, (∀ e, 0 < |weight e| ∧ |weight e| < 5) ∧
        ∀ i, (test i).height weight = 0

/-- Torsion-free ambient abelianization, covering the orientable
closed-surface branch. The graph is simple and not ordinarily five-colorable. -/
def H1 : Prop :=
  ∃ c : ℕ, ∀ (S V E : Type)
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [CompactSpace S] [ConnectedSpace S] [ChartedSpace Plane S]
    [Finite V] [Finite E] (G : Embedding V E S),
    ¬ HasAmbientTorsion S → IsSimple G → HasEdgeWidthAtLeast G c →
      ¬ HasFiveColoring G → FiniteTest G

/-- Ambient abelianization with torsion, covering the nonorientable
closed-surface branch. The graph is simple and not ordinarily five-colorable. -/
def H2 : Prop :=
  ∃ c : ℕ, ∀ (S V E : Type)
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [CompactSpace S] [ConnectedSpace S] [ChartedSpace Plane S]
    [Finite V] [Finite E] (G : Embedding V E S),
    HasAmbientTorsion S → IsSimple G → HasEdgeWidthAtLeast G c →
      ¬ HasFiveColoring G → FiniteTest G

theorem main : H1 → H2 → type_of% @OMA.S_opg_5_local_tensions.main := by
  classical
  rintro ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
  let c := max 3 (max c₁ c₂)
  refine ⟨c, ?_⟩
  intro S V E _ _ _ _ _ _ _ _ G h
  obtain ⟨F, hF, i, hinj, hwidth, hiff⟩ :=
    parallel_representatives_equiv G c (le_max_left _ _) h
  letI := hF
  let H := restrictEdges G i
  have hs : IsSimple H := hinj
  have hw (k : ℕ) (hk : k ≤ c) : HasEdgeWidthAtLeast H k :=
    fun u w hp hl hn hv => hwidth u w hp (hl.trans_le hk) hn hv
  apply hiff.mp
  by_cases hf : HasFiveColoring H
  · exact of_five_coloring H hf
  · have htests : FiniteTest H := by
      by_cases hor : HasAmbientTorsion S
      · exact h₂ S V F H hor hs (hw c₂ ((le_max_right _ _).trans (le_max_right _ _))) hf
      · exact h₁ S V F H hor hs (hw c₁ ((le_max_left _ _).trans (le_max_right _ _))) hf
    obtain ⟨m, hm, base, test, hnull, htest⟩ := finite_null_constraints H
    obtain ⟨weight, hweight, hzero⟩ := htests m hm base test hnull
    exact ⟨weight, hweight, (htest weight).mp hzero⟩

end OMA.R_opg_5_local_tensions_R1
