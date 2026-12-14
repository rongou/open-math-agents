import OMAReductions.R_opg_linear_hypergraphs_with_dimension_3_R1

-- Credit: @mrcoven94

/-!
We draw the incidence relation with a segment for each vertex and a marked
point for each hyperedge. Successively removing nodes of degree at most one
leaves a core. We draw the core first and restore the nodes in reverse order.
The construction needs only linearity and the stated restrictions on components.
-/

open OMA.S_opg_linear_hypergraphs_with_dimension_3
open Set SimpleGraph Filter Topology

noncomputable section
namespace SegmentDrawing

variable {X Y : Type}

structure Rod where
  a : Plane
  b : Plane

def Rod.trace (r : Rod) := segment ℝ r.a r.b

lemma Rod.infinite {r : Rod} (h : r.a ≠ r.b) : r.trace.Infinite := by
  rw [Rod.trace, segment_eq_image']
  refine (Icc_infinite (zero_lt_one : (0 : ℝ) < 1)).image ?_
  intro s _ t _ he
  exact smul_left_injective ℝ (sub_ne_zero.mpr h.symm) (add_left_cancel he)

lemma Rod.closed (r : Rod) : IsClosed r.trace := by
  rw [Rod.trace, segment_eq_image']
  exact (isCompact_Icc.image (by fun_prop)).isClosed

lemma Rod.bound (r : Rod) {M : ℝ} (ha : |r.a.1| ≤ M) (hb : |r.b.1| ≤ M)
    {z : Plane} (hz : z ∈ r.trace) : |z.1| ≤ M := by
  obtain ⟨s,t,hs,ht,hst,rfl⟩ := hz
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
  rw [abs_le] at *
  obtain ⟨ha₁,ha₂⟩ := ha
  obtain ⟨hb₁,hb₂⟩ := hb
  constructor <;> nlinarith

def slope (r : Rod) := (r.b.2 - r.a.2) / (r.b.1 - r.a.1)

lemma transversal {r : Rod} (hr : r.a ≠ r.b) {p z : Plane}
    (hp : p ∈ r.trace) (hz : z ∈ r.trace) (hne : z ≠ p)
    {m : ℝ} (h : z.2 - p.2 = m * (z.1 - p.1)) : m = slope r := by
  rw [Rod.trace, segment_eq_image'] at hp hz
  obtain ⟨s,_,rfl⟩ := hp
  obtain ⟨t,_,rfl⟩ := hz
  have ht : t - s ≠ 0 := sub_ne_zero.mpr (by rintro rfl; exact hne rfl)
  simp only [Prod.snd_add, Prod.fst_add, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_sub, Prod.snd_sub, smul_eq_mul] at h
  have he : (t - s) * (r.b.2 - r.a.2 - m * (r.b.1 - r.a.1)) = 0 := by
    linear_combination h
  have he' := (mul_eq_zero.mp he).resolve_left ht
  have hx : r.b.1 - r.a.1 ≠ 0 := by
    intro hx
    rw [hx, mul_zero, sub_zero] at he'
    exact hr (Prod.ext (sub_eq_zero.mp hx).symm (sub_eq_zero.mp he').symm)
  exact (eq_div_iff hx).mpr (sub_eq_zero.mp he').symm

-- A short segment through p can avoid all other marked points and meet old
-- segments only at p. Avoid their finitely many slopes, then use closedness.
lemma sprout (A : Finset X) (B : Finset Y) (r : X → Rod) (q : Y → Plane)
    (hr : ∀ x ∈ A, (r x).a ≠ (r x).b) (p : Plane) :
    ∃ d : Rod, d.a ≠ d.b ∧ p ∈ d.trace ∧
      (∀ x ∈ A, ∀ z ∈ d.trace, z ∈ (r x).trace → z = p) ∧
      ∀ y ∈ B, q y ∈ d.trace → q y = p := by
  obtain ⟨m,hm⟩ := (A.finite_toSet.image (fun x => slope (r x))).exists_notMem
  have hnear : ∀ᶠ z in 𝓝 p, (∀ x ∈ A, z ∈ (r x).trace → p ∈ (r x).trace) ∧
      (∀ y ∈ B, z = q y → p = q y) := by
    apply Filter.Eventually.and
    · apply (eventually_all_finite A.finite_toSet).mpr
      intro x _
      by_cases h : p ∈ (r x).trace
      · exact Eventually.of_forall fun _ _ => h
      exact ((r x).closed.isOpen_compl.eventually_mem h).mono fun _ hz he => (hz he).elim
    · apply (eventually_all_finite B.finite_toSet).mpr
      intro y _
      by_cases h : p = q y
      · exact Eventually.of_forall fun _ _ => h
      exact (isClosed_singleton.isOpen_compl.eventually_mem
        (show p ∈ ({q y} : Set Plane)ᶜ from h)).mono fun _ hz he => (hz he).elim
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff.mp hnear
  let f : ℝ → Plane := fun t => (p.1 + t, p.2 + m * t)
  have hc : Continuous f := by unfold f; fun_prop
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ∈ Metric.ball p ε :=
    (hc.continuousWithinAt.tendsto).eventually
      (show Metric.ball p ε ∈ 𝓝 (f 0) by simpa [f] using Metric.ball_mem_nhds p hε)
  obtain ⟨t,ht,ht'⟩ := (hev.and self_mem_nhdsWithin).exists
  have ht0 : 0 < t := ht'
  have hsub : segment ℝ p (f t) ⊆ Metric.ball p ε :=
    convex_iff_segment_subset.mp (convex_ball p ε) (Metric.mem_ball_self hε) ht
  refine ⟨⟨p, f t⟩, ?_, left_mem_segment .., ?_, ?_⟩
  · intro h
    have he : p.1 = p.1 + t := congrArg Prod.fst h
    linarith
  · intro x hx z hz hz'
    by_contra hne
    have hp := (hball (hsub hz)).1 x hx hz'
    apply hm
    refine ⟨x,hx,(transversal (hr x hx) hp hz' hne ?_).symm⟩
    change z ∈ segment ℝ p (f t) at hz
    rw [segment_eq_image'] at hz
    obtain ⟨u,_,rfl⟩ := hz
    simp [f]
    ring
  · intro y hy hz
    exact ((hball (hsub hz)).2 y hy rfl).symm

structure Valid (I : X → Y → Prop) (A : Finset X) (B : Finset Y)
    (r : X → Rod) (q : Y → Plane) : Prop where
  pos : ∀ x ∈ A, (r x).a ≠ (r x).b
  inj : InjOn q B
  inc : ∀ x ∈ A, ∀ y ∈ B, q y ∈ (r x).trace ↔ I x y
  meet : ∀ x ∈ A, ∀ w ∈ A, x ≠ w → ∀ z ∈ (r x).trace, z ∈ (r w).trace →
    ∃ y ∈ B, q y = z

def Draw (I : X → Y → Prop) (A : Finset X) (B : Finset Y) :=
  ∃ r q, Valid I A B r q


lemma bounded [Finite X] [Finite Y] (r : X → Rod) (q : Y → Plane) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ x, ∀ z ∈ (r x).trace, |z.1| ≤ M) ∧
      ∀ y, |(q y).1| ≤ M := by
  obtain ⟨M,hM⟩ := ((((finite_range fun x => |(r x).a.1|).union
    (finite_range fun x => |(r x).b.1|)).union (finite_range fun y => |(q y).1|)).insert 0).bddAbove
  refine ⟨M, hM (mem_insert ..), fun x _ hz => Rod.bound _ ?_ ?_ hz,
    fun y => hM (Or.inr (Or.inr ⟨y,rfl⟩))⟩
  · exact hM (Or.inr (Or.inl (Or.inl ⟨x,rfl⟩)))
  · exact hM (Or.inr (Or.inl (Or.inr ⟨x,rfl⟩)))

variable {I : X → Y → Prop} {A : Finset X} {B : Finset Y}

lemma restoreVertex [DecidableEq X] (v : X) (e : Y) (he : e ∈ B)
    (hv : ∀ y ∈ B, I v y ↔ y = e) (d : Draw I (A.erase v) B) : Draw I A B := by
  obtain ⟨r,q,H⟩ := d
  obtain ⟨s,hs,hp,hsr,hsq⟩ := sprout _ B _ q H.pos (q e)
  refine ⟨fun x => if x = v then s else r x, q, ?_, H.inj, ?_, ?_⟩
  · intro x hx
    split
    · exact hs
    · exact H.pos x (Finset.mem_erase.mpr ⟨by assumption,hx⟩)
  · intro x hx y hy
    split
    next h =>
      subst x
      rw [hv y hy]
      exact ⟨fun h => H.inj hy he (hsq y hy h), fun h => h.symm ▸ hp⟩
    next h => exact H.inc x (Finset.mem_erase.mpr ⟨h,hx⟩) y hy
  · intro x hx w hw hn z hz hwz
    split at hz <;> split at hwz
    · exact (hn (by grind)).elim
    · exact ⟨e,he,(hsr w (Finset.mem_erase.mpr ⟨by assumption,hw⟩) z hz hwz).symm⟩
    · exact ⟨e,he,(hsr x (Finset.mem_erase.mpr ⟨by assumption,hx⟩) z hwz hz).symm⟩
    · exact H.meet x (Finset.mem_erase.mpr ⟨by assumption,hx⟩)
        w (Finset.mem_erase.mpr ⟨by assumption,hw⟩) hn z hz hwz

lemma restoreEdge [Finite X] [Finite Y] [DecidableEq Y] (e : Y)
    (he : ∀ x ∈ A, I x e → ∀ w ∈ A, I w e → x = w)
    (d : Draw I A (B.erase e)) : Draw I A B := by
  obtain ⟨r,q,H⟩ := d
  have fresh : ∃ p : Plane, p ∉ range q ∧ ∀ x ∈ A, p ∈ (r x).trace ↔ I x e := by
    by_cases h : ∃ v ∈ A, I v e
    · obtain ⟨v,hv,hve⟩ := h
      obtain ⟨p,hp,hq⟩ := (Rod.infinite (H.pos v hv)).exists_notMem_finite (finite_range q)
      refine ⟨p,hq,fun x hx => ⟨fun hpx => ?_, fun hxe => (he x hx hxe v hv hve).symm ▸ hp⟩⟩
      by_cases h : x = v
      · exact h.symm ▸ hve
      obtain ⟨y,_,hy⟩ := H.meet x hx v hv h p hpx hp
      exact (hq ⟨y,hy⟩).elim
    · obtain ⟨M,_,hr,hq⟩ := bounded r q
      refine ⟨(M+1,0),?_,fun x hx => ⟨fun hpx => ?_,fun hi => (h ⟨x,hx,hi⟩).elim⟩⟩
      · rintro ⟨y,hy⟩
        have hy' := hq y
        rw [hy] at hy'
        exact (lt_irrefl M) (lt_of_lt_of_le (lt_add_one M) (abs_le.mp hy').2)
      · exfalso
        exact (lt_irrefl M) (lt_of_lt_of_le (lt_add_one M) (abs_le.mp (hr x _ hpx)).2)
  obtain ⟨p,hp,hi⟩ := fresh
  refine ⟨r, fun y => if y = e then p else q y, H.pos, ?_, ?_, ?_⟩
  · intro y hy z hz h
    dsimp only at h
    split at h <;> split at h
    · exact by grind
    · exact (hp ⟨z,h.symm⟩).elim
    · exact (hp ⟨y,h⟩).elim
    · exact H.inj (Finset.mem_erase.mpr ⟨by assumption,hy⟩)
        (Finset.mem_erase.mpr ⟨by assumption,hz⟩) h
  · intro x hx y hy
    split
    next h => subst y; exact hi x hx
    next h => exact H.inc x hx y (Finset.mem_erase.mpr ⟨h,hy⟩)
  · intro x hx w hw hn z hz hwz
    obtain ⟨y,hy,hyz⟩ := H.meet x hx w hw hn z hz hwz
    obtain ⟨hne,hy'⟩ := Finset.mem_erase.mp hy
    exact ⟨y,hy',by simpa only [if_neg hne] using hyz⟩

def Two (I : X → Y → Prop) (A : Finset X) (B : Finset Y) :=
  ∀ x ∈ A, ∃ y ∈ B, ∃ z ∈ B, y ≠ z ∧ I x y ∧ I x z

-- Remove an edge only after all remaining vertices have degree at least two.
-- This preserves coverage, even if the removed edge is isolated.
lemma prune [Finite X] [Finite Y] [DecidableEq X] [DecidableEq Y] {A : Finset X} {B : Finset Y}
    (cover : ∀ x ∈ A, ∃ y ∈ B, I x y)
    (core : ∀ a ⊆ A, ∀ b ⊆ B, a.Nonempty → Two I a b → Two (flip I) b a → Draw I a b) :
    Draw I A B := by
  classical
  by_cases h : Two I A B
  · by_cases k : Two (flip I) B A
    · by_cases ha : A.Nonempty
      · exact core A le_rfl B le_rfl ha h k
      have hb : ∀ y, y ∉ B := by
        intro y hy
        obtain ⟨x,hx,_⟩ := k y hy
        exact ha ⟨x,hx⟩
      rw [Finset.not_nonempty_iff_eq_empty.mp ha, Finset.eq_empty_of_forall_notMem hb]
      exact ⟨fun _ => ⟨0,0⟩,fun _ => 0,by constructor <;> simp⟩
    unfold Two at k
    push Not at k
    obtain ⟨e,he,hk⟩ := k
    apply restoreEdge e (fun x hx hxe w hw hwe => by
      by_contra hn
      exact hk x hx w hw hn hxe hwe)
    refine prune ?_ (fun a ha b hb => core a ha b (hb.trans (Finset.erase_subset ..)))
    intro x hx
    obtain ⟨y,hy,z,hz,hn,hxy,hxz⟩ := h x hx
    by_cases hy' : y = e
    · subst y
      exact ⟨z,Finset.mem_erase.mpr ⟨hn.symm,hz⟩,hxz⟩
    exact ⟨y,Finset.mem_erase.mpr ⟨hy',hy⟩,hxy⟩
  unfold Two at h
  push Not at h
  obtain ⟨v,hv,h⟩ := h
  obtain ⟨e,he,hi⟩ := cover v hv
  apply restoreVertex v e he (fun y hy => ⟨fun h' => by
    by_contra hn
    exact h y hy e he hn h' hi, fun h' => h'.symm ▸ hi⟩)
  exact prune (fun x hx => cover x (Finset.mem_of_mem_erase hx))
    (fun a ha => core a (ha.trans (Finset.erase_subset ..)))
termination_by A.card + B.card
decreasing_by
  all_goals
    first
    | exact Nat.add_lt_add_left (Finset.card_erase_lt_of_mem (by assumption)) _
    | exact Nat.add_lt_add_right (Finset.card_erase_lt_of_mem (by assumption)) _

-- In the forest left by deleting one edge, a longest active path through
-- any given active node must run between the two endpoints of that edge.
open scoped Sym2

variable {G : SimpleGraph X} {U : Set X}

def Branch (G : SimpleGraph X) (U : Set X) :=
  ∀ v ∈ U, ∀ w, ∃ x ∈ U, G.Adj v x ∧ x ≠ w

lemma through [Finite X] (h : Branch G U) (a b : X)
    (ht : (G.deleteEdges {s(a,b)}).IsAcyclic) (z : X) (hz : z ∈ U) :
    ∃ p : (G.deleteEdges {s(a,b)}).Walk a b, p.IsPath ∧ z ∈ p.support := by
  classical
  let := Fintype.ofFinite X
  let T := G.deleteEdges {s(a,b)}
  let P := fun n : ℕ => ∃ (x y : X) (p : T.Walk x y), p.IsPath ∧
    z ∈ p.support ∧ (∀ v ∈ p.support, v ∈ U) ∧ p.length = n
  let N := Fintype.card X
  let m := Nat.findGreatest P N
  have h0 : P 0 := ⟨z,z,.nil,by simp,by simp,by simpa using hz,rfl⟩
  obtain ⟨x,y,p,hp,hz',hu,hlen⟩ := show P m from Nat.findGreatest_spec (Nat.zero_le _) h0
  have last : ∀ {u v : X} (q : T.Walk u v), q.IsPath → z ∈ q.support →
      (∀ w ∈ q.support, w ∈ U) → q.length = m → ∀ w ∈ U, G.Adj v w →
        (w ∉ q.support ∨ w ≠ q.penultimate) → s(v,w) = s(a,b) := by
    intro u v q hq hqz hqu hl w hw had hd
    by_contra hne
    have ha : T.Adj v w := deleteEdges_adj.mpr ⟨had,hne⟩
    have hn : w ∉ q.support := fun hw' =>
      (hd.resolve_left (not_not.mpr hw')) (ht.eq_penultimate_of_adj_end hq ha hw')
    have hc := hq.concat hn ha
    apply Nat.findGreatest_is_greatest (P := P) (n := N) (k := (q.concat ha).length)
      (by rw [Walk.length_concat,hl]; exact Nat.lt_succ_self m) hc.length_lt.le
    refine ⟨u,w,_,hc,by simp [hqz],?_,rfl⟩
    intro i hi
    rw [Walk.support_concat,List.mem_append,List.mem_singleton] at hi
    exact hi.elim (hqu i) (fun he => he.symm ▸ hw)
  have ends : ∀ {u v : X} (q : T.Walk u v), q.IsPath → z ∈ q.support →
      (∀ w ∈ q.support, w ∈ U) → q.length = m → v = a ∨ v = b := by
    intro u v q hq hqz hqu hl
    obtain ⟨w,hw,had,hne⟩ := h v (hqu v q.end_mem_support) q.penultimate
    exact (Sym2.eq_iff.mp (last q hq hqz hqu hl w hw had (.inr hne))).imp And.left And.left
  have hy := ends p hp hz' hu hlen
  have hx := ends p.reverse hp.reverse (by simpa using hz') (by simpa using hu) (by simpa using hlen)
  have hxy : x ≠ y := by
    rintro rfl
    have hzero : p.length = 0 := hp.getVert_injOn (by simp) (by simp) (by simp)
    have hs : ∀ w ∈ p.support, w = x := by
      intro w hw
      obtain ⟨i,rfl,hi⟩ := Walk.mem_support_iff_exists_getVert.mp hw
      rw [show i = 0 by omega]
      simp
    obtain ⟨w,hw,had,hne⟩ := h x (hu x p.end_mem_support) (if x = a then b else a)
    have he := Sym2.eq_iff.mp (last p hp hz' hu hlen w hw had
      (.inl fun hw' => had.ne (hs w hw').symm))
    grind [Adj.ne]
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact (hxy rfl).elim
  · exact ⟨p,hp,hz'⟩
  · exact ⟨p.reverse,hp.reverse,by simpa using hz'⟩
  · exact (hxy rfl).elim

def Step (n i j : ℕ) := i + 1 = j ∨ j + 1 = i ∨ (i = 0 ∧ j = n) ∨ (j = 0 ∧ i = n)

lemma cyclicOrder [Finite X] (h : Branch G U) (hu : U.Nonempty)
    (d : Sym2 X) (ht : (G.deleteEdges {d}).IsAcyclic) :
    ∃ (n : ℕ) (r : X → ℕ), InjOn r U ∧ (∀ x ∈ U, r x ≤ n) ∧
      ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → Step n (r x) (r y) := by
  classical
  induction d using Sym2.inductionOn with
  | _ a b =>
    obtain ⟨z,hz⟩ := hu
    obtain ⟨p,hp,_⟩ := through h a b ht z hz
    have hs : ∀ x ∈ U, x ∈ p.support := by
      intro x hx
      obtain ⟨q,hq,hqx⟩ := through h a b ht x hx
      have he : q = p := Subtype.mk.inj (ht.subsingleton_path a b |>.elim ⟨q,hq⟩ ⟨p,hp⟩)
      exact he ▸ hqx
    let r := fun x => p.support.idxOf x
    have hr : ∀ x ∈ U, p.getVert (r x) = x := fun x hx => p.getVert_support_idxOf (hs x hx)
    have hb : ∀ x ∈ U, r x ≤ p.length := by
      intro x hx
      have := List.idxOf_lt_length_of_mem (hs x hx)
      rw [Walk.length_support] at this
      exact Nat.le_of_lt_succ this
    refine ⟨p.length,r,fun x hx y hy he => (hr x hx).symm.trans
      ((congrArg p.getVert he).trans (hr y hy)),hb,?_⟩
    intro x hx y hy had
    by_cases hd : s(x,y) = s(a,b)
    · have h1 : ∀ u ∈ U, u = a → r u = 0 := fun u hu he =>
        hp.getVert_injOn (hb u hu) (by simp) (by rw [hr u hu,he]; simp)
      have h2 : ∀ u ∈ U, u = b → r u = p.length := fun u hu he =>
        hp.getVert_injOn (hb u hu) (by simp) (by rw [hr u hu,he]; simp)
      rcases Sym2.eq_iff.mp hd with ⟨hx',hy'⟩ | ⟨hx',hy'⟩
      · exact .inr (.inr (.inl ⟨h1 x hx hx',h2 y hy hy'⟩))
      · exact .inr (.inr (.inr ⟨h1 y hy hy',h2 x hx hx'⟩))
    have ha := (deleteEdges_adj (G := G) (s := {s(a,b)})).mpr ⟨had,hd⟩
    have px := hp.takeUntil (hs x hx)
    have py := hp.takeUntil (hs y hy)
    by_cases hm : x ∈ (p.takeUntil y (hs y hy)).support
    · have he := congrArg Walk.length (ht.path_concat px py ha hm)
      simp only [Walk.length_concat,Walk.length_takeUntil] at he
      exact .inl he.symm
    · have he := congrArg Walk.length (ht.path_concat py px ha.symm
        (ht.mem_support_of_ne_mem_support_of_adj_of_isPath px py ha hm))
      simp only [Walk.length_concat,Walk.length_takeUntil] at he
      exact .inr (.inl he.symm)

-- When each vertex has two incidences, use the segment between their points.
-- Signed areas detect crossings and rule out extra incidences.
def LinearInc (I : X → Y → Prop) :=
  ∀ x w a b, a ≠ b → I x a → I x b → I w a → I w b → x = w

def PairAt (I : X → Y → Prop) (B : Finset Y) (x : X) (a b : Y) :=
  a ∈ B ∧ b ∈ B ∧ a ≠ b ∧ ∀ y ∈ B, I x y ↔ y = a ∨ y = b

def turn {R : Type} [Ring R] (a b z : R × R) :=
  (b.1 - a.1) * (z.2 - a.2) - (b.2 - a.2) * (z.1 - a.1)

lemma onLine {a b z : Plane} (hz : z ∈ segment ℝ a b) : turn a b z = 0 := by
  rw [segment_eq_image'] at hz
  obtain ⟨s,_,rfl⟩ := hz
  simp [turn]
  ring

lemma touch {a b c d z : Plane} (hz : z ∈ segment ℝ a b) (hz' : z ∈ segment ℝ c d)
    (hs : 0 ≤ turn a b c * turn a b d) (hn : turn a b c ≠ 0 ∨ turn a b d ≠ 0) :
    z = c ∨ z = d := by
  have h := onLine hz
  rw [segment_eq_image] at hz'
  obtain ⟨t,⟨ht,ht'⟩,rfl⟩ := hz'
  by_cases h0 : t = 0
  · left; simp [h0]
  by_cases h1 : t = 1
  · right; simp [h1]
  have he : (1-t) * turn a b c + t * turn a b d = 0 := by
    simp only [turn,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at *
    linear_combination h
  have ht0 : 0 < t := lt_of_le_of_ne ht (Ne.symm h0)
  have ht1 : 0 < 1-t := sub_pos.mpr (lt_of_le_of_ne ht' h1)
  rcases hn with hn | hn
  · have hp := mul_pos ht1 (sq_pos_of_ne_zero hn)
    have hq := mul_nonneg ht0.le hs
    exfalso
    apply lt_irrefl (0 : ℝ)
    linear_combination hp + hq + turn a b c * he
  · have hp := mul_pos ht0 (sq_pos_of_ne_zero hn)
    have hq := mul_nonneg ht1.le hs
    exfalso
    apply lt_irrefl (0 : ℝ)
    linear_combination hp + hq + turn a b d * he

lemma drawPairs (lin : LinearInc I) (pair : ∀ x ∈ A, ∃ a b, PairAt I B x a b)
    (q : Y → Plane) (inj : InjOn q B)
    (nc : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, a ≠ b → c ≠ a → c ≠ b →
      turn (q a) (q b) (q c) ≠ 0)
    (sep : ∀ x ∈ A, ∀ a b, PairAt I B x a b → ∀ w ∈ A, ∀ c d, PairAt I B w c d →
      c ≠ a → c ≠ b → d ≠ a → d ≠ b →
      0 ≤ turn (q a) (q b) (q c) * turn (q a) (q b) (q d) ∨
      0 ≤ turn (q c) (q d) (q a) * turn (q c) (q d) (q b)) :
    Draw I A B := by
  classical
  have make : ∀ x, ∃ r : Rod, x ∈ A → ∃ a b, PairAt I B x a b ∧ r = ⟨q a,q b⟩ := by
    intro x
    by_cases hx : x ∈ A
    · obtain ⟨a,b,h⟩ := pair x hx
      exact ⟨_,fun _ => ⟨a,b,h,rfl⟩⟩
    exact ⟨⟨0,0⟩,fun h => (hx h).elim⟩
  choose r hr using make
  have zero : ∀ a b c : Plane, c = a ∨ c = b → turn a b c = 0 := by
    rintro a b c (rfl | rfl) <;> unfold turn <;> ring
  refine ⟨r,q,?_,inj,?_,?_⟩
  · intro x hx
    obtain ⟨a,b,⟨ha,hb,hn,_⟩,he⟩ := hr x hx
    rw [he]
    exact fun h => hn (inj ha hb h)
  · intro x hx y hy
    obtain ⟨a,b,⟨ha,hb,hn,hi⟩,he⟩ := hr x hx
    rw [he,hi y hy]
    constructor
    · intro h
      by_contra! h'
      exact nc a ha b hb y hy hn h'.1 h'.2 (onLine h)
    · rintro (rfl | rfl)
      · exact left_mem_segment ..
      · exact right_mem_segment ..
  · intro x hx w hw hn z hz hz'
    obtain ⟨a,b,hab,he⟩ := hr x hx
    obtain ⟨c,d,hcd,hf⟩ := hr w hw
    rw [he] at hz
    rw [hf] at hz'
    change z ∈ segment ℝ (q a) (q b) at hz
    change z ∈ segment ℝ (q c) (q d) at hz'
    obtain ⟨ha,hb,hnab,hi⟩ := hab
    obtain ⟨hc,hd,hncd,hj⟩ := hcd
    have alt : ∀ u ∈ B, turn (q a) (q b) (q u) = 0 ↔ I x u := by
      intro u hu
      rw [hi u hu]
      constructor
      · intro h
        by_contra! h'
        exact nc a ha b hb u hu hnab h'.1 h'.2 h
      · rintro (rfl | rfl) <;> apply zero <;> simp
    have h1 : turn (q a) (q b) (q c) ≠ 0 ∨ turn (q a) (q b) (q d) ≠ 0 := by
      by_contra! h
      exact hn (lin x w c d hncd ((alt c hc).mp h.1) ((alt d hd).mp h.2)
        ((hj c hc).mpr (.inl rfl)) ((hj d hd).mpr (.inr rfl)))
    by_cases hs : 0 ≤ turn (q a) (q b) (q c) * turn (q a) (q b) (q d)
    · rcases touch hz hz' hs h1 with h | h
      · exact ⟨c,hc,h.symm⟩
      · exact ⟨d,hd,h.symm⟩
    have h2 : ∀ u, u = a ∨ u = b → turn (q a) (q b) (q u) = 0 := by
      rintro u (rfl | rfl) <;> apply zero <;> simp
    have hc' : ¬ (c = a ∨ c = b) := fun h => hs (by rw [h2 c h,zero_mul])
    have hd' : ¬ (d = a ∨ d = b) := fun h => hs (by rw [h2 d h,mul_zero])
    obtain ⟨hca,hcb⟩ := not_or.mp hc'
    obtain ⟨hda,hdb⟩ := not_or.mp hd'
    have hs' := (sep x hx a b ⟨ha,hb,hnab,hi⟩ w hw c d ⟨hc,hd,hncd,hj⟩
      hca hcb hda hdb).resolve_left hs
    rcases touch hz' hz hs' (.inl (nc c hc d hd a ha hncd (Ne.symm hca) (Ne.symm hda))) with h | h
    · exact ⟨a,ha,h.symm⟩
    · exact ⟨b,hb,h.symm⟩

-- In path order the marked points lie on a parabola. The other points are
-- on the same side of each chord, including the chord that closes the cycle.
def arc (i : ℕ) : Plane := (i,(i : ℝ)^2)

lemma arc_turn (a b c : ℕ) : turn (arc a) (arc b) (arc c) =
    ((b : ℝ)-a) * (((c : ℝ)-a) * ((c : ℝ)-b)) := by
  simp only [arc,turn]
  ring

lemma arc_side {n i a b c : ℕ} (hi : i ≤ n) (ha : a ≤ n) (hb : b ≤ n)
    (hc : c ≤ n) (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) (hci : c ≠ i)
    (h1 : Step n i a) (h2 : Step n i b) :
    if i = 0 ∨ i = n then ((c : ℝ)-a)*((c : ℝ)-b) ≤ 0
    else 0 ≤ ((c : ℝ)-a)*((c : ℝ)-b) := by
  unfold Step at h1 h2
  split
  · have : (c ≤ a ∧ b ≤ c) ∨ (a ≤ c ∧ c ≤ b) := by omega
    rcases this with ⟨h,k⟩ | ⟨h,k⟩
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast h))
        (sub_nonneg.mpr (by exact_mod_cast k))
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (by exact_mod_cast h))
        (sub_nonpos.mpr (by exact_mod_cast k))
  · have : (c ≤ a ∧ c ≤ b) ∨ (a ≤ c ∧ b ≤ c) := by omega
    rcases this with ⟨h,k⟩ | ⟨h,k⟩
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))
        (sub_nonpos.mpr (by exact_mod_cast k))
    · exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast h))
        (sub_nonneg.mpr (by exact_mod_cast k))

lemma polygon (lin : LinearInc I) (two : Two I A B)
    (n : ℕ) (i : X → ℕ) (j : Y → ℕ) (hi : ∀ x ∈ A, i x ≤ n)
    (hj : ∀ y ∈ B, j y ≤ n) (inj : InjOn j B)
    (diff : ∀ x ∈ A, ∀ y ∈ B, j y ≠ i x)
    (adj : ∀ x ∈ A, ∀ y ∈ B, I x y → Step n (i x) (j y)) : Draw I A B := by
  have pair : ∀ x ∈ A, ∃ a b, PairAt I B x a b := by
    intro x hx
    obtain ⟨a,ha,b,hb,hn,h1,h2⟩ := two x hx
    refine ⟨a,b,ha,hb,hn,fun y hy => ⟨fun h => ?_,?_⟩⟩
    · have s := adj x hx a ha h1
      have t := adj x hx b hb h2
      have u := adj x hx y hy h
      have ne := inj.ne ha hb hn
      have := hi x hx
      have := hj y hy
      have := hj a ha
      have := hj b hb
      unfold Step at s t u
      exact (show j y = j a ∨ j y = j b by omega).imp (inj hy ha) (inj hy hb)
    · rintro (rfl | rfl) <;> assumption
  refine drawPairs lin pair (fun y => arc (j y)) ?_ ?_ ?_
  · intro a ha b hb he
    have ht : (j a : ℝ) = j b := congrArg Prod.fst he
    exact inj ha hb (by exact_mod_cast ht)
  · intro a ha b hb c hc hn hca hcb
    rw [arc_turn]
    refine mul_ne_zero (sub_ne_zero.mpr ?_) (mul_ne_zero (sub_ne_zero.mpr ?_) (sub_ne_zero.mpr ?_))
    · exact_mod_cast inj.ne hb ha hn.symm
    · exact_mod_cast inj.ne hc ha hca
    · exact_mod_cast inj.ne hc hb hcb
  · intro x hx a b hab w _ c d hcd hca hcb hda hdb
    obtain ⟨ha,hb,hn,h⟩ := hab
    obtain ⟨hc,hd,_⟩ := hcd
    have s := adj x hx a ha ((h a ha).mpr (.inl rfl))
    have t := adj x hx b hb ((h b hb).mpr (.inr rfl))
    have u := arc_side (hi x hx) (hj a ha) (hj b hb) (hj c hc) (inj.ne ha hb hn)
      (inj.ne hc ha hca) (inj.ne hc hb hcb) (diff x hx c hc) s t
    have v := arc_side (hi x hx) (hj a ha) (hj b hb) (hj d hd) (inj.ne ha hb hn)
      (inj.ne hd ha hda) (inj.ne hd hb hdb) (diff x hx d hd) s t
    left
    rw [arc_turn, arc_turn, mul_mul_mul_comm]
    apply mul_nonneg (mul_self_nonneg _)
    split at u <;> rename_i hif
    · rw [if_pos hif] at v
      exact mul_nonneg_of_nonpos_of_nonpos u v
    · rw [if_neg hif] at v
      exact mul_nonneg u v

-- Apply the path order to the active part of the Levi component.
lemma orderCore [Finite X] [Finite Y] (G : SimpleGraph (X ⊕ Y)) (c : G.ConnectedComponent)
    (lin : LinearInc I) (ha : A.Nonempty) (tx : Two I A B) (ty : Two (flip I) B A)
    (lx : ∀ x ∈ A, Sum.inl x ∈ c.supp) (ly : ∀ y ∈ B, Sum.inr y ∈ c.supp)
    (adj : ∀ x y, I x y → G.Adj (.inl x) (.inr y))
    (d : Sym2 c.supp) (ht : (c.toSimpleGraph.deleteEdges {d}).IsAcyclic) : Draw I A B := by
  classical
  obtain ⟨x₀,h₀⟩ := ha
  let z : c.supp := ⟨.inl x₀,lx x₀ h₀⟩
  let l : X → c.supp := fun x => if h : x ∈ A then ⟨.inl x,lx x h⟩ else z
  let r : Y → c.supp := fun y => if h : y ∈ B then ⟨.inr y,ly y h⟩ else z
  have hl : ∀ x ∈ A, (l x).val = .inl x := by intro x hx; simp [l,hx]
  have hr : ∀ y ∈ B, (r y).val = .inr y := by intro y hy; simp [r,hy]
  have il : InjOn l A := by
    intro x hx w hw h
    have he := congrArg Subtype.val h
    rw [hl x hx,hl w hw] at he
    exact Sum.inl.inj he
  have ir : InjOn r B := by
    intro y hy w hw h
    have he := congrArg Subtype.val h
    rw [hr y hy,hr w hw] at he
    exact Sum.inr.inj he
  have edge : ∀ x ∈ A, ∀ y ∈ B, I x y → c.toSimpleGraph.Adj (l x) (r y) := by
    intro x hx y hy h
    apply (c.toSimpleGraph_adj (l x).property (r y).property).mpr
    rw [hl x hx,hr y hy]
    exact adj x y h
  let U := (l '' (A : Set X)) ∪ (r '' (B : Set Y))
  have ul : ∀ x ∈ A, l x ∈ U := fun x hx => .inl ⟨x,hx,rfl⟩
  have ur : ∀ y ∈ B, r y ∈ U := fun y hy => .inr ⟨y,hy,rfl⟩
  have h : Branch c.toSimpleGraph U := by
    rintro v (⟨x,hx,rfl⟩ | ⟨y,hy,rfl⟩) w
    · obtain ⟨a,ha,b,hb,hn,h1,h2⟩ := tx x hx
      by_cases he : r a = w
      · exact ⟨r b,ur b hb,edge x hx b hb h2,fun k => hn (ir ha hb (he.trans k.symm))⟩
      exact ⟨r a,ur a ha,edge x hx a ha h1,he⟩
    · obtain ⟨a,ha,b,hb,hn,h1,h2⟩ := ty y hy
      by_cases he : l a = w
      · exact ⟨l b,ul b hb,(edge b hb y hy h2).symm,fun k => hn (il ha hb (he.trans k.symm))⟩
      exact ⟨l a,ul a ha,(edge a ha y hy h1).symm,he⟩
  obtain ⟨n,f,inj,bound,step⟩ := cyclicOrder h ⟨l x₀,ul x₀ h₀⟩ d ht
  refine polygon lin tx n (fun x => f (l x)) (fun y => f (r y))
    (fun x hx => bound _ (ul x hx)) (fun y hy => bound _ (ur y hy))
    (fun y hy w hw he => ir hy hw (inj (ur y hy) (ur w hw) he)) ?_ ?_
  · intro x hx y hy he
    have he' := congrArg Subtype.val (inj (ur y hy) (ul x hx) he)
    rw [hr y hy,hl x hx] at he'
    contradiction
  · exact fun x hx y hy hi => step _ (ul x hx) _ (ur y hy) (edge x hx y hy hi)

-- If one vertex meets at least three of at most four edges, put their
-- points on a baseline. Every other core vertex joins it to the sole apex.
def base : Rod := ⟨(0,0),(4,0)⟩
def spoke (t : ℝ) : Rod := ⟨(t,0),(0,1)⟩

lemma on_base {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 4) : (t,0) ∈ base.trace := by
  refine ⟨1-t/4,t/4,by linarith,by linarith,by ring,?_⟩
  ext <;> simp [base]

lemma base_height {z : Plane} (hz : z ∈ base.trace) : z.2 = 0 := by
  obtain ⟨s,t,_,_,_,rfl⟩ := hz
  simp [base]

lemma spoke_eq {t : ℝ} {z : Plane} (hz : z ∈ (spoke t).trace) :
    z.1 = (1-z.2)*t := by
  obtain ⟨s,u,_,_,h,rfl⟩ := hz
  simp [spoke,show 1-u = s by linarith]

lemma fanDrawing (lin : LinearInc I) (two : Two I A B) (j : Y → Fin 4)
    (inj : InjOn j B) (v : X) (hv : v ∈ A)
    (out : ∀ a ∈ B, ¬ I v a → ∀ b ∈ B, ¬ I v b → a = b) : Draw I A B := by
  classical
  let t : Y → ℝ := fun y => (j y).val
  have it : InjOn t B := by
    intro a ha b hb h
    apply inj ha hb
    apply Fin.ext
    unfold t at h
    exact_mod_cast h
  let q : Y → Plane := fun y => if I v y then (t y,0) else (0,1)
  have info : ∀ x, ∃ a : Y, x ∈ A → x ≠ v →
      a ∈ B ∧ I v a ∧ I x a ∧ ∃ b ∈ B, ¬ I v b ∧ I x b := by
    intro x
    by_cases h : x ∈ A ∧ x ≠ v
    · obtain ⟨a,ha,b,hb,hn,h1,h2⟩ := two x h.1
      by_cases h3 : I v a
      · exact ⟨a,fun _ _ => ⟨ha,h3,h1,b,hb,fun h4 => h.2 (lin x v a b hn h1 h2 h3 h4),h2⟩⟩
      have h4 : I v b := by
        by_contra k
        exact hn (out a ha h3 b hb k)
      exact ⟨b,fun _ _ => ⟨hb,h4,h2,a,ha,h3,h1⟩⟩
    obtain ⟨a,_,_⟩ := two v hv
    exact ⟨a,fun hx hn => (h ⟨hx,hn⟩).elim⟩
  choose f hf using info
  have cross : ∀ x ∈ A, x ≠ v → ∀ z ∈ base.trace, z ∈ (spoke (t (f x))).trace →
      ∃ y ∈ B, q y = z := by
    intro x hx hn z hz hz'
    obtain ⟨ha,h1,_⟩ := hf x hx hn
    have he := spoke_eq hz'
    rw [base_height hz,sub_zero,one_mul] at he
    refine ⟨f x,ha,?_⟩
    rw [show q (f x) = (t (f x),0) from if_pos h1]
    exact Prod.ext he.symm (base_height hz).symm
  refine ⟨fun x => if x = v then base else spoke (t (f x)),q,?_,?_,?_,?_⟩
  · intro x _
    split <;> simp [base,spoke]
  · intro a ha b hb h
    unfold q at h
    split at h <;> split at h
    · exact it ha hb (congrArg Prod.fst h)
    · simp at h
    · simp at h
    · exact out a ha (by assumption) b hb (by assumption)
  · intro x hx y hy
    split
    next he =>
      subst x
      unfold q
      split
      next h =>
        have hj : (j y).val ≤ 4 := (j y).isLt.le
        exact iff_of_true (on_base (by unfold t; positivity) (by unfold t; exact_mod_cast hj)) h
      next h =>
        exact iff_of_false (fun hz => by simpa using base_height hz) h
    next hn =>
      obtain ⟨ha,h1,h2,b,hb,h3,h4⟩ := hf x hx hn
      unfold q
      split
      next h =>
        constructor
        · intro hz
          have he : y = f x := it hy ha (by simpa using spoke_eq hz)
          exact he.symm ▸ h2
        · intro h'
          have he : y = f x := by
            by_contra k
            exact hn (lin x v y (f x) k h' h2 h h1)
          rw [he]
          exact left_mem_segment ..
      next h =>
        exact iff_of_true (right_mem_segment ..) ((out y hy h b hb h3).symm ▸ h4)
  · intro x hx w hw hn z hz hz'
    split at hz <;> split at hz'
    · exact (hn (by grind)).elim
    · exact cross w hw (by assumption) z hz hz'
    · exact cross x hx (by assumption) z hz' hz
    next h1 h2 =>
      obtain ⟨ha,hva,hxa,b,hb,hvb,hxb⟩ := hf x hx h1
      obtain ⟨hc,_,hwc,d,hd,hvd,hwd⟩ := hf w hw h2
      have ne : t (f x) ≠ t (f w) := by
        intro he
        have he' := it ha hc he
        exact hn (lin x w (f x) b (fun h => hvb (h ▸ hva)) hxa hxb
          (he'.symm ▸ hwc) (out d hd hvd b hb hvb ▸ hwd))
      have he := (spoke_eq hz).symm.trans (spoke_eq hz')
      have h0 : 1-z.2 = 0 := by
        by_contra h
        exact ne (mul_left_cancel₀ h he)
      refine ⟨b,hb,?_⟩
      rw [show q b = (0,1) from if_neg hvb]
      exact Prod.ext (by simpa [h0] using (spoke_eq hz).symm) (sub_eq_zero.mp h0)

-- For four points in general position, place one inside the triangle of the
-- other three. Verify the finite sign conditions over the integers first.
def four : Fin 4 → ℤ × ℤ := ![(0,0),(3,0),(0,3),(1,1)]

lemma four_inj : ∀ a b : Fin 4, four a = four b → a = b := by decide

lemma four_nc : ∀ a b c : Fin 4, a ≠ b → c ≠ a → c ≠ b →
    turn (four a) (four b) (four c) ≠ 0 := by decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma four_sep : ∀ a b c d : Fin 4, a ≠ b → c ≠ d → c ≠ a → c ≠ b → d ≠ a → d ≠ b →
    0 ≤ turn (four a) (four b) (four c) * turn (four a) (four b) (four d) ∨
    0 ≤ turn (four c) (four d) (four a) * turn (four c) (four d) (four b) := by
  decide

def site (i : Fin 4) : Plane := ((four i).1,(four i).2)

lemma site_turn (a b c : Fin 4) :
    turn (site a) (site b) (site c) = ((turn (four a) (four b) (four c) : ℤ) : ℝ) := by
  simp [site,turn]

lemma fourDrawing (lin : LinearInc I) (pair : ∀ x ∈ A, ∃ a b, PairAt I B x a b)
    (j : Y → Fin 4) (inj : InjOn j B) : Draw I A B := by
  refine drawPairs lin pair (fun y => site (j y)) ?_ ?_ ?_
  · intro a ha b hb he
    apply inj ha hb
    apply four_inj
    simp only [site, Prod.mk.injEq, Int.cast_inj] at he
    exact Prod.ext he.1 he.2
  · intro a ha b hb c hc hn hca hcb
    rw [site_turn]
    exact_mod_cast four_nc _ _ _ (inj.ne ha hb hn) (inj.ne hc ha hca) (inj.ne hc hb hcb)
  · intro x _ a b hab w _ c d hcd hca hcb hda hdb
    obtain ⟨ha,hb,hn,_⟩ := hab
    obtain ⟨hc,hd,hm,_⟩ := hcd
    simp only [site_turn]
    exact_mod_cast four_sep _ _ _ _ (inj.ne ha hb hn) (inj.ne hc hd hm)
      (inj.ne hc ha hca) (inj.ne hc hb hcb) (inj.ne hd ha hda) (inj.ne hd hb hdb)

lemma numbering (hB : B.card ≤ 4) : ∃ j : Y → Fin 4, InjOn j B := by
  classical
  let f := Fintype.equivFin ↥B
  have hc : Fintype.card ↥B ≤ 4 := by simpa
  refine ⟨fun y => if h : y ∈ B then (f ⟨y,h⟩).castLE hc else 0, ?_⟩
  intro y hy z hz he
  simp only [dif_pos (show y ∈ B from hy), dif_pos (show z ∈ B from hz)] at he
  exact congrArg Subtype.val (f.injective (Fin.ext (congrArg (Fin.val (n := 4)) he)))

lemma smallDrawing (lin : LinearInc I) (two : Two I A B) (hc : B.card ≤ 4) :
    Draw I A B := by
  classical
  obtain ⟨j,inj⟩ := numbering hc
  by_cases h : ∀ x ∈ A, ∃ a b, PairAt I B x a b
  · exact fourDrawing lin h j inj
  push Not at h
  obtain ⟨v,hv,h⟩ := h
  obtain ⟨a,ha,b,hb,hab,h1,h2⟩ := two v hv
  have third : ∃ c ∈ B, c ≠ a ∧ c ≠ b ∧ I v c := by
    by_contra! hn
    apply h a b
    refine ⟨ha,hb,hab,fun y hy => ⟨fun hi => ?_,?_⟩⟩
    · by_contra! he
      exact hn y hy he.1 he.2 hi
    · rintro (rfl | rfl) <;> assumption
  obtain ⟨c,hc',hca,hcb,h3⟩ := third
  apply fanDrawing lin two j inj v hv
  intro d hd h4 e he h5
  by_contra hde
  have sub : ({d,e,c,a,b} : Finset Y) ⊆ B := by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl <;> assumption
  have big := (Finset.card_le_card sub).trans hc
  have hda : d ≠ a := fun k => h4 (k.symm ▸ h1)
  have hdb : d ≠ b := fun k => h4 (k.symm ▸ h2)
  have hdc : d ≠ c := fun k => h4 (k.symm ▸ h3)
  have hea : e ≠ a := fun k => h5 (k.symm ▸ h1)
  have heb : e ≠ b := fun k => h5 (k.symm ▸ h2)
  have hec : e ≠ c := fun k => h5 (k.symm ▸ h3)
  simp [hde,hda,hdb,hdc,hea,heb,hec,hca,hcb,hab] at big

-- A uniform horizontal bound lets us translate components into disjoint strips.
variable {C : Type}

def move (p : Plane) (r : Rod) : Rod := ⟨p + r.a,p + r.b⟩

lemma moved (p : Plane) (r : Rod) (z : Plane) :
    z ∈ (move p r).trace ↔ ∃ w ∈ r.trace, p + w = z := by
  simp only [Rod.trace,move,segment_eq_image',add_sub_add_left_eq_sub,mem_image]
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨_,⟨t,ht,rfl⟩,(add_assoc ..).symm⟩
  · rintro ⟨w,⟨t,ht,rfl⟩,rfl⟩
    exact ⟨t,ht,add_assoc ..⟩

lemma offsets [Finite C] (M : ℝ) (hM : 0 ≤ M) :
    ∃ p : C → Plane, ∀ i j (z w : Plane), |z.1| ≤ M → |w.1| ≤ M → p i + z = p j + w → i = j := by
  obtain ⟨n,⟨f⟩⟩ := Finite.exists_equiv_fin C
  let p : C → Plane := fun i => ((2*M+1)*(f i).val,0)
  have sep : ∀ i j (z w : Plane), |z.1| ≤ M → |w.1| ≤ M → p i + z = p j + w →
      ¬ (f i).val < (f j).val := by
    intro i j z w hz hw he hlt
    have h : ((f i).val : ℝ) + 1 ≤ (f j).val := by exact_mod_cast hlt
    have he' := congrArg Prod.fst he
    simp only [p,Prod.fst_add] at he'
    nlinarith [(abs_le.mp hz).2,(abs_le.mp hw).1]
  refine ⟨p, fun i j z w hz hw he => f.injective (Fin.ext ?_)⟩
  exact le_antisymm (le_of_not_gt (sep j i w z hw hz he.symm))
    (le_of_not_gt (sep i j z w hz hw he))

lemma glue [Fintype X] [Fintype Y] [Finite C] {I : X → Y → Prop}
    (cx : X → C) (cy : Y → C) (A : C → Finset X) (B : C → Finset Y)
    (ha : ∀ c x, x ∈ A c ↔ cx x = c) (hb : ∀ c y, y ∈ B c ↔ cy y = c)
    (hc : ∀ x y, I x y → cx x = cy y) (d : ∀ c, Draw I (A c) (B c)) :
    Draw I Finset.univ Finset.univ := by
  choose r q H using d
  have ax : ∀ x, x ∈ A (cx x) := fun x => (ha _ _).mpr rfl
  have by' : ∀ y, y ∈ B (cy y) := fun y => (hb _ _).mpr rfl
  obtain ⟨M,hM,hr,hq⟩ := bounded (fun x => r (cx x) x) (fun y => q (cy y) y)
  obtain ⟨p,sep⟩ := offsets (C := C) M hM
  refine ⟨fun x => move (p (cx x)) (r (cx x) x),fun y => p (cy y) + q (cy y) y,?_,?_,?_,?_⟩
  · intro x _
    exact fun h => (H _).pos x (ax x) (add_left_cancel h)
  · intro y _ z _ h
    have he := sep _ _ _ _ (hq y) (hq z) h
    dsimp only at h
    rw [he] at h
    exact (H _).inj ((hb _ _).mpr he) (by' z) (add_left_cancel h)
  · intro x _ y _
    rw [moved]
    constructor
    · rintro ⟨w,hw,he⟩
      have h := sep _ _ _ _ (hr x w hw) (hq y) he
      rw [← h] at he
      rw [add_left_cancel he] at hw
      exact ((H _).inc x (ax x) y ((hb _ _).mpr h.symm)).mp hw
    · intro h
      rw [← hc x y h]
      exact ⟨_, ((H _).inc x (ax x) y ((hb _ _).mpr (hc x y h).symm)).mpr h,rfl⟩
  · intro x _ u _ hn z hx hu
    obtain ⟨w,hw,rfl⟩ := (moved ..).mp hx
    obtain ⟨v,hv,he⟩ := (moved ..).mp hu
    have h := sep _ _ _ _ (hr u v hv) (hr x w hw) he
    rw [h] at he hv
    rw [add_left_cancel he] at hv
    obtain ⟨y,hy,hy'⟩ := (H _).meet x (ax x) u ((ha _ _).mpr h) hn w hw hv
    exact ⟨y,Finset.mem_univ _,by rw [(hb _ _).mp hy,hy']⟩

-- A positive segment is infinite, so two distinct vertices cannot have the
-- same trace when all their common points belong to a finite set.
lemma realize {V : Type} (H : Hypergraph V) [Fintype H.vertexSet] [Fintype H.edgeSet]
    (cover : ∀ x : H.vertexSet, ∃ y : H.edgeSet, x.val ∈ y.val)
    (d : Draw (fun (x : H.vertexSet) (y : H.edgeSet) => x.val ∈ y.val)
      Finset.univ Finset.univ) : hasIntersectionRepresentation H := by
  obtain ⟨r,q,h⟩ := d
  have pos := fun x => h.pos x (Finset.mem_univ x)
  have inc := fun x y => h.inc x (Finset.mem_univ x) y (Finset.mem_univ y)
  have meet := fun x w => h.meet x (Finset.mem_univ x) w (Finset.mem_univ w)
  have inj : Function.Injective (fun x => (r x).trace) := by
    intro x w he
    change (r x).trace = (r w).trace at he
    by_contra hn
    apply Rod.infinite (pos x)
    apply (finite_range q).subset
    intro z hz
    obtain ⟨y,_,hy⟩ := meet x w hn z hz (he ▸ hz)
    exact ⟨y,hy⟩
  refine ⟨⟨_,inj⟩,fun x => .inl ⟨_,_,pos x,rfl⟩,fun y => ⟨q y,fun x => inc x y⟩,?_⟩
  rintro z ⟨x,hx⟩
  by_cases hw : ∃ w, x ≠ w ∧ z ∈ (r w).trace
  · obtain ⟨w,hn,hz⟩ := hw
    obtain ⟨y,_,hy⟩ := meet x w hn z hx hz
    exact ⟨y,fun u hu => (inc u y).mp (by rw [hy]; exact hu)⟩
  · obtain ⟨y,hy⟩ := cover x
    refine ⟨y, fun w hz => ?_⟩
    have he : x = w := by
      by_contra hn
      exact hw ⟨w,hn,hz⟩
    exact he ▸ hy

end SegmentDrawing
end

open SegmentDrawing

theorem OMA.solution : OMA.R_opg_linear_hypergraphs_with_dimension_3_R1.H1 := by
  classical
  intro V H cases hfin _ hcov hlin _
  have hefin : H.edgeSet.Finite := hfin.powerset.subset
    (fun _ he => H.subset_vertexSet_of_mem_edgeSet he)
  let := hfin.fintype
  let := hefin.fintype
  let I := fun (x : H.vertexSet) (y : H.edgeSet) => x.val ∈ y.val
  have cover : ∀ x, ∃ y, I x y := by
    intro x
    have hx : x.val ∈ ⋃₀ H.edgeSet := hcov.symm ▸ x.property
    obtain ⟨e,he,hxe⟩ := mem_sUnion.mp hx
    exact ⟨⟨e,he⟩,hxe⟩
  have lin : LinearInc I := by
    intro x w a b hn h1 h2 h3 h4
    exact Subtype.ext (hlin _ a.property _ b.property (fun he => hn (Subtype.ext he))
      ⟨h1,h2⟩ ⟨h3,h4⟩)
  let G := SimpleGraph.fromRel (incidenceLT H)
  let cx := fun x : H.vertexSet => G.connectedComponentMk (.inl x)
  let cy := fun y : H.edgeSet => G.connectedComponentMk (.inr y)
  let A := fun c : G.ConnectedComponent => {x : H.vertexSet | Sum.inl x ∈ c.supp}.toFinset
  let B := fun c : G.ConnectedComponent => {y : H.edgeSet | Sum.inr y ∈ c.supp}.toFinset
  have ha : ∀ c x, x ∈ A c ↔ cx x = c := by
    intro c x
    simp only [A,Set.mem_toFinset,mem_ofPred_eq,ConnectedComponent.mem_supp_iff,cx]
  have hb : ∀ c y, y ∈ B c ↔ cy y = c := by
    intro c y
    simp only [B,Set.mem_toFinset,mem_ofPred_eq,ConnectedComponent.mem_supp_iff,cy]
  have adj : ∀ x y, I x y → G.Adj (.inl x) (.inr y) := by
    intro x y hi
    exact (fromRel_adj ..).mpr ⟨by simp,.inl hi⟩
  have same : ∀ x y, I x y → cx x = cy y :=
    fun x y hi => ConnectedComponent.connectedComponentMk_eq_of_adj (adj x y hi)
  apply realize H cover
  apply glue cx cy A B ha hb same
  intro c
  apply prune
  · intro x hx
    obtain ⟨y,hy⟩ := cover x
    exact ⟨y,(hb _ _).mpr ((same x y hy).symm.trans ((ha _ _).mp hx)),hy⟩
  intro a ha' b hb' hn tx ty
  rcases cases c with ⟨d,ht⟩ | hc
  · exact orderCore G c lin hn tx ty
      (fun x hx => (c.mem_supp_iff _).mpr ((ha c x).mp (ha' hx)))
      (fun y hy => (c.mem_supp_iff _).mpr ((hb c y).mp (hb' hy))) adj d ht
  · apply smallDrawing lin tx
    apply (Finset.card_le_card hb').trans
    rw [Set.ncard_eq_toFinset_card'] at hc
    exact hc
