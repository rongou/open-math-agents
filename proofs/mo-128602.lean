import OMAStatements.S_mo_128602
import Mathlib

/-!
# Detours from a point to its Delaunay neighbors

The four sides of a large square force a long detour. Nearest-site cells that
meet on one side give Delaunay neighbors. A short tree path between their sites
remains close to that side by the Euclidean MST bottleneck property. On a tree
every antisymmetric edge weight is a difference of vertex potentials. Count
upward crossings of the negative horizontal ray, with the opposite sign for
downward crossings. This potential would be constant on three sides and
change by one on the fourth. A finite closed Voronoi cover propagates each
identity along its side and gives a contradiction.

An empty-ball bound and counting marked sites near the sides turn this
obstruction into a dyadic lower tail. Its harmonic sum diverges. A random
center inside the finite cube controls boundary effects. Uniqueness at
distinct edge lengths and exchangeability identify the result for every
fixed sample label. See D. Aldous, “Route lengths in invariant spatial
tree networks” (2021), for a related Euclidean route-length question.
-/

namespace OMA.S_mo_128602
open MeasureTheory
open scoped ENNReal
/-- Law of the mark at a uniformly sampled site, obtained by averaging the
pushforward laws of the individual labeled sites. -/
noncomputable def rootLaw {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {N : ℕ}
    (H : Ω → Fin N → ℕ) : Measure ℕ :=
  (N:ℝ≥0∞)⁻¹ • ∑ i : Fin N, Measure.map (fun X => H X i) μ
end OMA.S_mo_128602

namespace TreeDetours128602
variable {Pnt : Type*} [NormedAddCommGroup Pnt] 
open SimpleGraph EuclideanMST128602

def threshold {V : Type*} (s : V → Pnt) (r : ℝ) : SimpleGraph V where
  Adj i j := i ≠ j ∧ dist (s i) (s j) ≤ r
  symm := ⟨fun i j h => ⟨h.1.symm, by simpa only [_root_.dist_comm (s j) (s i)] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem nested_forests {V : Type*} (s : V → Pnt) (l : List ℝ) (hl : l.Pairwise (· ≥ ·)) :
    ∃ T : SimpleGraph V, T.IsAcyclic ∧
      (∀ r ∈ l, ∀ i j, (threshold s r).Reachable i j → (T ⊓ threshold s r).Reachable i j) ∧
      (∀ r : ℝ, (∀ x ∈ l, x ≤ r) → T ≤ threshold s r) := by
  induction l with
  | nil => exact ⟨⊥,isAcyclic_bot,by simp,fun _ _ => bot_le⟩
  | cons q l ih =>
    obtain ⟨hsort,hl⟩ := List.pairwise_cons.mp hl
    obtain ⟨T,ht,hd,hb⟩ := ih hl
    obtain ⟨U,hTU,hU,hu,hconn⟩ := (threshold s q).exists_isAcyclic_reachable_eq_le_of_le_of_isAcyclic
      (hb q hsort) ht
    refine ⟨U,hu,?_,?_⟩
    · intro r hr i j hj
      rcases List.mem_cons.mp hr with rfl | hr
      · rwa [inf_eq_left.mpr hU,hconn]
      · exact (hd r hr i j hj).mono (inf_le_inf_right _ hTU)
    · intro r hr i j hij
      exact ⟨(hU hij).1, (hU hij).2.trans (hr q (by simp))⟩

/-- Finite configurations admit a tree with the minimax property, even when
pair distances tie. Nest spanning forests over the finitely many edge thresholds. -/
theorem minTree_exists {V : Type*} [Fintype V] [Nonempty V] (s : V → Pnt) :
    ∃ T, MinTree s T := by
  classical
  let vals := (Finset.univ : Finset (V×V)).image (fun e => dist (s e.1) (s e.2))
  let l := vals.sort (· ≥ ·)
  obtain ⟨T,ht,hd,_⟩ := nested_forests s l (Finset.pairwise_sort _ _)
  have hreach (i j : V) : (T ⊓ threshold s (dist (s i) (s j))).Reachable i j := by
    apply hd
    · simp [l,vals]
    · by_cases h : i=j
      · subst j; exact Reachable.rfl
      · exact Adj.reachable (G := threshold s _) ⟨h,le_rfl⟩
  refine ⟨T,⟨⟨fun i j => (hreach i j).mono inf_le_left⟩,ht⟩,?_⟩
  intro i j
  let G := T ⊓ threshold s (dist (s i) (s j))
  have hle : G ≤ T := inf_le_left
  obtain ⟨p,hp,_⟩ := (hreach i j).exists_path_of_dist
  refine ⟨p.mapLe hle,hp.mapLe hle,?_⟩
  intro d hd'
  change d ∈ (p.map (Hom.ofLE hle)).darts at hd'
  rw [Walk.darts_map,List.mem_map] at hd'
  obtain ⟨b,_,rfl⟩ := hd'
  exact b.adj.2.2
end TreeDetours128602

namespace TreeDetours128602
variable {Pnt : Type*} [NormedAddCommGroup Pnt] [MeasurableSpace Pnt] [BorelSpace Pnt] [SecondCountableTopology Pnt] [ProperSpace Pnt]
open SimpleGraph EuclideanMST128602 MeasureTheory Set
variable {V : Type*} [Fintype V]

omit [Fintype V] [MeasurableSpace Pnt] [BorelSpace Pnt] [SecondCountableTopology Pnt] [ProperSpace Pnt] in
/-- Closedness of the minimum-spanning-tree predicate for any fixed tree.
All its paths are independent of the site positions. -/
lemma closed_tree (T : SimpleGraph V) : IsClosed {s : V→Pnt | MinTree s T} := by
  classical
  by_cases ht : T.IsTree
  · choose p hp using ht.connected.exists_isPath
    have e : {s : V→Pnt | MinTree s T} =
        {s : V→Pnt | ∀ i j, ∀ d ∈ (p i j).darts, dist (s d.fst) (s d.snd) ≤ dist (s i) (s j)} := by
      ext s
      constructor
      · intro h i j
        obtain ⟨q,hq,hs⟩ := h.2 i j
        have eq : (⟨q,hq⟩ : T.Path i j) = ⟨p i j,hp i j⟩ := (ht.isAcyclic.subsingleton_path i j).elim _ _
        rwa [← show q = p i j from congrArg Subtype.val eq]
      · exact fun h => ⟨ht,fun i j => ⟨p i j,hp i j,h i j⟩⟩
    rw [e]
    simp only [Set.ofPred_forall]
    apply isClosed_iInter; intro i
    apply isClosed_iInter; intro j
    apply isClosed_iInter; intro d
    apply isClosed_iInter; intro _
    exact isClosed_le ((continuous_apply _).dist (continuous_apply _)) ((continuous_apply _).dist (continuous_apply _))
  · have e : {s : V→Pnt | MinTree s T} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ h => ht h.1
    rw [e]; exact isClosed_empty

/-- Voronoi neighbors are a Borel relation on finite configurations. Bound the
center of an empty witnessing disk first, making its projection closed. -/
lemma measurable_delaunay (i j : V) : MeasurableSet {s : V→Pnt | Delaunay s i j} := by
  classical
  by_cases hij : i=j
  · subst j; simp [Delaunay]
  let K (n : ℕ) := Metric.closedBall (0:Pnt) (n:ℝ)
  let B (n : ℕ) := {s : V→Pnt | ∃ z ∈ K n, Nearest s z i ∧ Nearest s z j}
  have he : {s : V→Pnt | Delaunay s i j} = ⋃ n, B n := by
    ext s
    constructor
    · rintro ⟨_,z,hi,hj⟩
      obtain ⟨n,hn⟩ := exists_nat_ge (dist z 0)
      exact mem_iUnion.mpr ⟨n,z,hn,hi,hj⟩
    · intro h
      obtain ⟨n,z,_,hi,hj⟩ := mem_iUnion.mp h
      exact ⟨hij,z,hi,hj⟩
  rw [he]
  apply MeasurableSet.iUnion
  intro n
  let S := (V → Pnt) × K n
  let C : Set S := {p | Nearest p.1 p.2 i ∧ Nearest p.1 p.2 j}
  have closedN (i : V) : IsClosed {p : S | Nearest p.1 p.2 i} := by
    change IsClosed {p : S | ∀ j, dist (p.1 i) (p.2:Pnt) ≤ dist (p.1 j) (p.2:Pnt)}
    simp only [Set.ofPred_forall]
    apply isClosed_iInter; intro u
    exact isClosed_le (((continuous_apply _).comp continuous_fst).dist (continuous_subtype_val.comp continuous_snd))
      (((continuous_apply _).comp continuous_fst).dist (continuous_subtype_val.comp continuous_snd))
  have ht : IsClosed C := (closedN i).inter (closedN j)
  have e : B n = Prod.fst '' C := by
    ext s
    exact ⟨fun ⟨z,hm,hi,hj⟩ => ⟨(s,⟨z,hm⟩),⟨hi,hj⟩,rfl⟩,
      fun ⟨⟨_,z⟩,⟨hi,hj⟩,rfl⟩ => ⟨z,z.2,hi,hj⟩⟩
  rw [e]
  exact (isClosedMap_fst_of_compactSpace C ht).measurableSet

omit [ProperSpace Pnt] in
/-- A measurable choice exists even on degenerate configurations. -/
theorem measurable_tree_exists [Nonempty V] :
    ∃ T : (V→Pnt) → SimpleGraph V, (∀ s, MinTree s (T s)) ∧
      ∀ i j, Measurable (fun s => (T s).dist i j) := by
  classical
  let : Encodable (SimpleGraph V) := Encodable.ofCountable _
  let g (n : ℕ) : SimpleGraph V := (Encodable.decode n).getD ⊥
  have existsId (s : V→Pnt) : ∃ k, MinTree s (g k) := by
    obtain ⟨t,ht⟩ := minTree_exists s
    exact ⟨Encodable.encode t,by simpa [g] using ht⟩
  refine ⟨fun s => g (Nat.find (existsId s)),fun s => Nat.find_spec (existsId s),?_⟩
  intro i j
  exact (measurable_of_countable (fun k => (g k).dist i j)).comp
    (measurable_find existsId (fun k => (closed_tree (g k)).measurableSet))
end TreeDetours128602

namespace TreeDetours128602
variable {Pnt : Type*} [NormedAddCommGroup Pnt] [MeasurableSpace Pnt] [BorelSpace Pnt] [SecondCountableTopology Pnt] [ProperSpace Pnt]
open EuclideanMST128602 OMA.S_mo_128602 MeasureTheory Set
open scoped ENNReal
variable {V : Type*} [Fintype V]

omit [MeasurableSpace Pnt] [BorelSpace Pnt] [SecondCountableTopology Pnt] [ProperSpace Pnt] in
theorem le_maxHops {s : V→Pnt} {T : SimpleGraph V} {i j : V} (h : Delaunay s i j) :
    T.dist i j ≤ maxHops s T i := by
  classical
  simpa only [if_pos h,maxHops] using (Finset.le_sup (s := Finset.univ)
    (f := fun j => if Delaunay s i j then T.dist i j else 0) (Finset.mem_univ j))

theorem measurable_hops (T : (V→Pnt) → SimpleGraph V)
    (ht : ∀ i j, Measurable (fun s => (T s).dist i j)) (i : V) :
    Measurable (fun s => maxHops s (T s) i) := by
  classical
  have hm (j : V) : Measurable (fun s => if Delaunay s i j then (T s).dist i j else 0) :=
    Measurable.ite (measurable_delaunay i j) (ht i j) measurable_const
  have hfin (I : Finset V) :
      Measurable (fun s => I.sup (fun j => if Delaunay s i j then (T s).dist i j else 0)) := by
    induction I using Finset.induction_on with
    | empty => simp
    | insert j I hj ih =>
      simpa only [Finset.sup_insert] using (hm j).max ih
  exact hfin _

omit [MeasurableSpace Pnt] [BorelSpace Pnt] [SecondCountableTopology Pnt] [ProperSpace Pnt] in
theorem maxHops_lt_card [Nonempty V] (s : V→Pnt) (T : SimpleGraph V) (h : T.IsTree) (i : V) :
    maxHops s T i < Fintype.card V := by
  classical
  apply Nat.lt_of_succ_le
  rw [Nat.succ_le_iff]
  apply (Finset.sup_lt_iff (by exact Fintype.card_pos : (⊥:ℕ) < Fintype.card V)).mpr
  intro j _
  by_cases hd : Delaunay s i j
  · simp only [if_pos hd]
    obtain ⟨p,hp,hl⟩ := h.connected.exists_path_of_dist i j
    rw [← hl]
    exact hp.length_lt
  · simpa [hd] using (Fintype.card_pos (α:=V))

theorem root_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {N : ℕ}
    (H : Ω → Fin N → ℕ) (hm : ∀ i, Measurable (fun X => H X i)) (L : ℕ) :
    rootLaw μ H {m | L < m} = (∑ i, μ {X | L < H X i}) / (N:ℝ≥0∞) := by
  classical
  simp only [rootLaw,Measure.smul_apply,smul_eq_mul,Measure.finsetSum_apply,Measure.map_apply (hm _)
    (Set.to_countable _).measurableSet]
  rw [div_eq_mul_inv,mul_comm]
  rfl

theorem root_probability {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 0<N) (H : Ω → Fin N → ℕ) (hm : ∀ i, Measurable (fun X => H X i)) :
    IsProbabilityMeasure (rootLaw μ H) := by
  constructor
  simp only [rootLaw,Measure.smul_apply,smul_eq_mul,Measure.finsetSum_apply,
    Measure.map_apply (hm _) MeasurableSet.univ,Set.preimage_univ,measure_univ,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hN.ne') (by finiteness)

end TreeDetours128602

namespace TreeDetours128602
variable {Pnt : Type*} [NormedAddCommGroup Pnt] 
open SimpleGraph EuclideanMST128602
variable {V : Type*}
def NoTies (s : V → Pnt) : Prop :=
  ∀ a b c d, a≠b → c≠d → dist (s a) (s b) = dist (s c) (s d) →
    (a=c ∧ b=d) ∨ (a=d ∧ b=c)

private def strictGraph (s : V→Pnt) (r : ℝ) : SimpleGraph V where
  Adj i j := i≠j ∧ dist (s i) (s j)<r
  symm := ⟨fun i j h => ⟨h.1.symm,by simpa only [_root_.dist_comm (s j) (s i)] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma follow_walk {G K : SimpleGraph V} {a b : V} (p : G.Walk a b)
    (h : ∀ d ∈ p.darts, K.Reachable d.fst d.snd) : K.Reachable a b := by
  induction p with
  | nil => exact Reachable.rfl
  | @cons u v w e p ih =>
    exact (h ⟨(u,v),e⟩ (by simp)).trans (ih (fun d hd => h d (by simp [hd])))

lemma minTree_unique {s : V→Pnt} (hu : NoTies s) {T U : SimpleGraph V}
    (ht : MinTree s T) (hu' : MinTree s U) : T=U := by
  suffices inc : ∀ {T U : SimpleGraph V}, MinTree s T → MinTree s U → T ≤ U from
    le_antisymm (inc ht hu') (inc hu' ht)
  intro T U ht hU a b hab
  by_contra hnot
  let r := dist (s a) (s b)
  let G := T ⊓ strictGraph s r
  have shorter {x y} (hxy : dist (s x) (s y) < r) : G.Reachable x y := by
    obtain ⟨p,_,hw⟩ := ht.2 x y
    apply follow_walk p
    intro d hd
    apply Adj.reachable
    exact ⟨d.adj,d.adj.ne,(hw d hd).trans_lt hxy⟩
  obtain ⟨q,_,hw⟩ := hU.2 a b
  have hg : G.Reachable a b := by
    apply follow_walk q
    intro d hd
    apply shorter
    apply lt_of_le_of_ne (hw d hd)
    intro he
    rcases hu _ _ _ _ d.adj.ne hab.ne he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact hnot (h₁ ▸ h₂ ▸ d.adj)
    · exact hnot (h₂ ▸ h₁ ▸ d.adj.symm)
  obtain ⟨p,hp,_⟩ := hg.exists_path_of_dist
  have hle : G ≤ T := inf_le_left
  have e : (⟨p.mapLe hle,hp.mapLe hle⟩ : T.Path a b) = Path.singleton hab :=
    (ht.1.isAcyclic.subsingleton_path a b).elim _ _
  have hlen := congrArg (fun p : T.Path a b => p.val.length) e
  have hlen' : p.length=1 := by simpa [Path.singleton] using hlen
  exact (lt_irrefl r) (p.adj_of_length_eq_one hlen').2.2

end TreeDetours128602

namespace TreeDetours128602
variable {Pnt : Type*} [NormedAddCommGroup Pnt] [MeasurableSpace Pnt] [BorelSpace Pnt] [SecondCountableTopology Pnt] [ProperSpace Pnt]
open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal
private lemma distinct_one {n : ℕ} (μ : Measure Pnt) [IsProbabilityMeasure μ]
    (hs : ∀ z r, μ (Metric.sphere z r) = 0) (a b c d : Fin (n+1))
    (hb : b≠a) (hc : c≠a) (hd : d≠a) :
    ∀ᵐ X ∂Measure.pi (fun _ : Fin (n+1) => μ), dist (X a) (X b) ≠ dist (X c) (X d) := by
  obtain ⟨b,rfl⟩ := Fin.exists_succAbove_eq hb
  obtain ⟨c,rfl⟩ := Fin.exists_succAbove_eq hc
  obtain ⟨d,rfl⟩ := Fin.exists_succAbove_eq hd
  let τ := Measure.pi (fun _ : Fin n => μ)
  let P (z : Pnt) (w : Fin n→Pnt) := dist z (w b) ≠ dist (w c) (w d)
  have hm : MeasurableSet {x : Pnt × (Fin n→Pnt) | P x.1 x.2} := by
    apply MeasurableSet.compl
    exact (isClosed_eq (by fun_prop) (by fun_prop)).measurableSet
  have hw : ∀ᵐ w ∂τ, ∀ᵐ z ∂μ, P z w := by
    apply Filter.Eventually.of_forall
    intro w
    rw [ae_iff]
    simpa only [P,not_not,Metric.sphere] using hs (w b) (dist (w c) (w d))
  have hv : ∀ᵐ q ∂μ.prod τ, P q.1 q.2 :=
    (ae_prod_iff_ae_ae hm).mpr ((ae_ae_comm hm).mpr hw)
  have hpres := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) a
  exact hpres.quasiMeasurePreserving.ae hv

theorem iid_noTies {N : ℕ} (μ : Measure Pnt) [IsProbabilityMeasure μ]
    (hs : ∀ z r, μ (Metric.sphere z r) = 0) :
    ∀ᵐ X ∂Measure.pi (fun _ : Fin N => μ), NoTies X := by
  cases N with
  | zero => exact Filter.Eventually.of_forall fun _ i => i.elim0
  | succ n =>
    simp only [NoTies, ae_all_iff]
    intro a b c d h₁ h₂
    by_cases e : (a=c ∧ b=d) ∨ (a=d ∧ b=c)
    · simp [e]
    by_cases h₃ : a=c ∨ a=d
    · have hbc : b≠c := by grind
      have hbd : b≠d := by grind
      filter_upwards [distinct_one μ hs b a c d h₁ hbc.symm hbd.symm] with X hx
      simp [e, _root_.dist_comm (X a) (X b), hx]
    · have hac : a≠c := fun h => h₃ (Or.inl h)
      have had : a≠d := fun h => h₃ (Or.inr h)
      filter_upwards [distinct_one μ hs a b c d (Ne.symm h₁) hac.symm had.symm] with X hx
      simp [hx]

end TreeDetours128602

namespace TreeDetours128602
variable {Pnt : Type*} [NormedAddCommGroup Pnt] 
open SimpleGraph EuclideanMST128602

lemma tree_comap {V W : Type*} {s : W→Pnt} {T : SimpleGraph W} (h : MinTree s T) (e : V≃W) :
    MinTree (s ∘ e) (T.comap e) := by
  let f := Iso.comap e T
  refine ⟨f.isTree_iff.mpr h.1,?_⟩
  have lift (x y : W) : ∃ q : (T.comap e).Walk (e.symm x) (e.symm y), q.IsPath ∧
      ∀ d ∈ q.darts, dist (s (e d.fst)) (s (e d.snd)) ≤ dist (s x) (s y) := by
    obtain ⟨p,hp,hb⟩ := h.2 x y
    refine ⟨p.map f.symm.toHom,hp.map f.symm.injective,?_⟩
    intro d hd
    change d ∈ (p.map f.symm.toHom).darts at hd
    rw [Walk.darts_map,List.mem_map] at hd
    obtain ⟨b,hb',rfl⟩ := hd
    change dist (s (e (e.symm b.fst))) (s (e (e.symm b.snd))) ≤ _
    simpa using hb b hb'
  intro x y
  have hxy := lift (e x) (e y)
  rw [e.symm_apply_apply,e.symm_apply_apply] at hxy
  exact hxy

private lemma iso_hops_le {X Y : Type*} {G : SimpleGraph X} {K : SimpleGraph Y} (g : G ≃g K)
      (hc : G.Connected) (i j : X) : K.dist (g i) (g j) ≤ G.dist i j := by
  obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist i j
  simpa [hp] using (dist_le (p.map g.toHom))

lemma iso_hops {V W : Type*} {T : SimpleGraph V} {U : SimpleGraph W} (f : T ≃g U)
    (ht : T.Connected) (a b : V) : U.dist (f a) (f b) = T.dist a b := by
  exact le_antisymm (iso_hops_le f ht a b) (by simpa using iso_hops_le f.symm (f.connected_iff.mp ht) (f a) (f b))

theorem hops_reindex {V : Type*} [Fintype V] (s : V→Pnt) (T : SimpleGraph V)
    (ht : T.IsTree) (e : Equiv.Perm V) (i : V) :
    maxHops (s ∘ e) (T.comap e) i = maxHops s T (e i) := by
  classical
  have shift (z : Pnt) (i : V) : Nearest (s ∘ e) z i ↔ Nearest s z (e i) := by
    constructor
    · intro h j; simpa using h (e.symm j)
    · exact fun h j => h (e j)
  have hd (j : V) : Delaunay (s ∘ e) i j ↔ Delaunay s (e i) (e j) := by
    simp [Delaunay,shift]
  let f := Iso.comap e T
  have he (j : V) : (T.comap e).dist i j = T.dist (e i) (e j) :=
    (iso_hops f (f.connected_iff.mpr ht.connected) i j).symm
  simp only [maxHops,hd,he]
  let g := fun j => if Delaunay s (e i) j then T.dist (e i) j else 0
  change Finset.univ.sup (g ∘ e) = Finset.univ.sup g
  rw [← Finset.sup_image, Finset.image_univ_of_surjective e.surjective]

end TreeDetours128602

namespace TreeDetours128602
variable {Pnt : Type*} [NormedAddCommGroup Pnt] [MeasurableSpace Pnt] [BorelSpace Pnt] [SecondCountableTopology Pnt] [ProperSpace Pnt]
open SimpleGraph EuclideanMST128602 OMA.S_mo_128602 MeasureTheory Set
open scoped ENNReal

lemma reindex_iid {V : Type*} [Fintype V] (μ : Measure Pnt) [IsProbabilityMeasure μ] (e : Equiv.Perm V) :
    MeasurePreserving (fun s : V→Pnt => s ∘ e) (Measure.pi (fun _ => μ)) (Measure.pi (fun _ => μ)) := by
  have h := measurePreserving_piCongrLeft (α := fun _ : V => Pnt) (fun _ => μ) e.symm
  convert! h using 1
  funext s i
  obtain ⟨j,rfl⟩ := e.symm.surjective i
  simp [MeasurableEquiv.piCongrLeft_apply_apply]

theorem law_of_fixed_root {N : ℕ} (μ : Measure Pnt) [IsProbabilityMeasure μ]
    (hs : ∀ z r, μ (Metric.sphere z r) = 0) (T : (Fin N→Pnt) → SimpleGraph (Fin N))
    (hm : ∀ i j, Measurable (fun s => (T s).dist i j))
    (ht : ∀ᵐ s ∂Measure.pi (fun _ : Fin N => μ), MinTree s (T s))
    (i : Fin N) :
    rootLaw (Measure.pi (fun _ : Fin N => μ)) (fun s => maxHops s (T s)) =
      Measure.map (fun s => maxHops s (T s) i) (Measure.pi (fun _ : Fin N => μ)) := by
  classical
  let H (s : Fin N→Pnt) := maxHops s (T s)
  let τ := Measure.pi (fun _ : Fin N => μ)
  have he (j : Fin N) : Measure.map (fun s => H s j) τ = Measure.map (fun s => H s i) τ := by
    let e := Equiv.swap i j
    have hr := reindex_iid μ e
    have heq : (fun s => H (s ∘ e) i) =ᵐ[τ] fun s => H s j := by
      filter_upwards [ht, hr.quasiMeasurePreserving.ae ht, hr.quasiMeasurePreserving.ae (iid_noTies μ hs)] with s h₁ h₂ h₃
      change MinTree (s ∘ e) (T (s ∘ e)) at h₂
      change NoTies (s ∘ e) at h₃
      change maxHops (s ∘ e) (T (s ∘ e)) i = maxHops s (T s) j
      rw [minTree_unique h₃ h₂ (tree_comap h₁ e),hops_reindex s _ h₁.1]
      simp [e]
    calc
      _ = Measure.map ((fun s => H s i) ∘ (fun s => s ∘ e)) τ := Measure.map_congr heq.symm
      _ = Measure.map (fun s => H s i) (Measure.map (fun s => s ∘ e) τ) :=
        (Measure.map_map (measurable_hops T hm i) hr.measurable).symm
      _ = _ := by rw [hr.map_eq]
  change (N:ℝ≥0∞)⁻¹ • ∑ j, Measure.map (fun s => H s j) τ = _
  simp only [he, Finset.sum_const, Finset.card_univ,Fintype.card_fin]
  ext S hS
  have hn : (N:ℝ≥0∞)≠0 := by exact_mod_cast (show N≠0 by have := i.isLt; omega)
  simp [Measure.smul_apply,smul_eq_mul,nsmul_eq_mul,← mul_assoc,ENNReal.inv_mul_cancel hn,H,τ]

end TreeDetours128602

namespace TreeDetours128602
open EuclideanMST128602 SimpleGraph
variable {V : Type*} {T : SimpleGraph V}

private lemma crossing {a b : V} (p : T.Walk a b) (P : V → Prop) (ha : P a) (hb : ¬P b) :
    ∃ d ∈ p.darts, P d.fst ∧ ¬P d.snd := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons x y z e p ih =>
    by_cases hy : P y
    · obtain ⟨d,hd,h⟩ := ih hy hb
      exact ⟨d,by simp [hd],h⟩
    · exact ⟨⟨(x,y),e⟩,by simp,ha,hy⟩

/-- On the real line every Delaunay edge belongs to the minimum spanning tree. -/
theorem line_adjacent (s : V → ℝ) (hs : Function.Injective s) (ht : MinTree s T)
    {a b : V} (hd : Delaunay s a b) : T.dist a b=1 := by
  obtain ⟨hne,z,hza,hzb⟩ := hd
  have oriented (u v : V) (hu : Nearest s z u) (hv : Nearest s z v) (h : s u < s v) : T.Adj u v := by
    have hab := le_antisymm (hu v) (hv u)
    rw [Real.dist_eq,Real.dist_eq,abs_eq_abs] at hab
    have hz : z=(s u+s v)/2 := by rcases hab with h'|h' <;> linarith
    have excluded (w : V) : s w ≤ s u ∨ s v ≤ s w := by
      have h' := hu w
      simp only [Real.dist_eq,hz] at h'
      rw [abs_of_nonpos (by linarith : s u-(s u+s v)/2 ≤ 0)] at h'
      by_cases hw : s w-(s u+s v)/2 ≤ 0
      · rw [abs_of_nonpos hw] at h'; exact Or.inl (by linarith)
      · rw [abs_of_nonneg (le_of_not_ge hw)] at h'; exact Or.inr (by linarith)
    obtain ⟨p,_,hlen⟩ := ht.2 u v
    obtain ⟨d,hd,ha,hb⟩ := crossing p (fun w => s w ≤ s u) le_rfl h.not_ge
    have hvb := (excluded d.snd).resolve_left hb
    have hin := hlen d hd
    change s d.fst ≤ s u at ha
    rw [Real.dist_eq,Real.dist_eq,abs_of_nonpos (by linarith : s d.fst - s d.snd ≤ 0),
      abs_of_nonpos (by linarith : s u - s v ≤ 0)] at hin
    have hx : d.fst=u := hs (by linarith)
    have hy : d.snd=v := hs (by linarith)
    exact hx ▸ hy ▸ d.adj
  apply dist_eq_one_iff_adj.mpr
  rcases lt_or_gt_of_ne (hs.ne hne) with h|h
  · exact oriented a b hza hzb h
  · exact (oriented b a hzb hza h).symm

end TreeDetours128602

namespace TreeDetours128602
open SimpleGraph
variable {V : Type*} {T : SimpleGraph V}

/-- Sum an oriented edge weight on a walk. -/
def walkSum (w : V → V → ℤ) {a b : V} : T.Walk a b → ℤ
  | .nil => 0
  | @Walk.cons _ _ x y _ _ p => w x y + walkSum w p

lemma sum_concat (w : V → V → ℤ) {a b c : V} (p : T.Walk a b) (e : T.Adj b c) :
    walkSum w (p.concat e) = walkSum w p + w b c := by
  induction p with
  | nil => simp [Walk.concat, walkSum]
  | cons _ p ih =>
    change _ + walkSum w (p.concat e) = _
    rw [ih e]
    simp [walkSum, add_assoc]

/-- Every antisymmetric integer edge weight on a tree is the difference of a potential. -/
theorem primitive (ht : T.IsTree) (o : V) (w : V → V → ℤ)
    (hw : ∀ a b, w a b = -w b a) :
    ∃ F : V → ℤ, ∀ a b, T.Adj a b → F b - F a = w a b := by
  classical
  choose p hp using ht.connected.exists_isPath o
  refine ⟨fun v => walkSum w (p v), ?_⟩
  intro a b e
  change walkSum w (p b) - walkSum w (p a) = _
  by_cases h : a ∈ (p b).support
  · rw [ht.isAcyclic.path_concat (hp a) (hp b) e h, sum_concat]
    omega
  · have ha := ht.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath (hp a) (hp b) e h
    rw [ht.isAcyclic.path_concat (hp b) (hp a) e.symm ha, sum_concat]
    have := hw a b
    omega

lemma potential_on_walk (F g : V → ℤ) {a b : V} (p : T.Walk a b)
    (h : ∀ x ∈ p.support, ∀ y ∈ p.support, T.Adj x y → F y-F x = g y-g x) :
    F b - g b = F a - g a := by
  induction p with
  | nil => rfl
  | @cons a c b e p ih =>
    have h₁ := h a (by simp) c (by simp [p.start_mem_support]) e
    have h₂ := ih (fun x hx y hy => h x (by simp [hx]) y (by simp [hy]))
    omega

end TreeDetours128602

namespace TreeDetours128602
open OMA.S_mo_128602
inductive Side | left | right | bottom | top deriving DecidableEq
def pos (k : Side) (R u : ℝ) : ℂ :=
  match k with
  | .left => ⟨-R,u⟩
  | .right => ⟨R,u⟩
  | .bottom => ⟨u,-R⟩
  | .top => ⟨u,R⟩

noncomputable def signY (z : ℂ) : ℤ := if z.im > 0 then 1 else 0
noncomputable def crossWeight (x y : ℂ) : ℤ :=
  if x.re < 0 ∧ y.re < 0 then signY y - signY x else 0
noncomputable def sideLabel (k : Side) (z : ℂ) : ℤ :=
  match k with | .left => signY z | _ => 0

lemma anti_cross (x y : ℂ) : crossWeight x y = -crossWeight y x := by
  by_cases h : x.re < 0 ∧ y.re < 0
  · simp [crossWeight,h]
  · have h' : ¬ (y.re < 0 ∧ x.re < 0) := fun e => h e.symm
    simp [crossWeight,h,h']

lemma re_close {v z : ℂ} {R : ℝ} (h : dist v z < R) :
    z.re-R < v.re ∧ v.re < z.re+R := by
  have h' := (Complex.abs_re_le_norm (v-z)).trans_lt (show ‖v-z‖ < R by simpa [dist_eq_norm] using h)
  simp only [Complex.sub_re, abs_lt] at h'
  constructor <;> linarith [h'.1,h'.2]

lemma im_close {v z : ℂ} {R : ℝ} (h : dist v z < R) :
    z.im-R < v.im ∧ v.im < z.im+R := by
  have h' := (Complex.abs_im_le_norm (v-z)).trans_lt (show ‖v-z‖ < R by simpa [dist_eq_norm] using h)
  simp only [Complex.sub_im, abs_lt] at h'
  constructor <;> linarith [h'.1,h'.2]

lemma side_weight (k : Side) {R u : ℝ} {x y : ℂ}
    (hx : dist x (pos k R u) < R) (hy : dist y (pos k R u) < R) :
    crossWeight x y = sideLabel k y - sideLabel k x := by
  have ax := re_close hx; have ay := re_close hy
  have bx := im_close hx; have by' := im_close hy
  cases k with
  | left =>
    simp only [pos] at ax ay
    simp [crossWeight,sideLabel,show x.re < 0 by linarith,show y.re < 0 by linarith]
  | right =>
    simp only [pos] at ax
    simp [crossWeight,sideLabel,show ¬ x.re < 0 by linarith]
  | top =>
    simp only [pos] at bx by'
    simp [crossWeight,sideLabel,signY,show 0 < x.im by linarith,show 0 < y.im by linarith]
  | bottom =>
    simp only [pos] at bx by'
    simp [crossWeight,sideLabel,signY,show ¬ 0 < x.im by linarith,show ¬ 0 < y.im by linarith]

end TreeDetours128602

namespace TreeDetours128602
open Set
def Bdry (R : ℝ) : Set ℂ :=
  {z | ∃ k : Side, ∃ u ∈ Icc (-R) R, z = pos k R u}

def readSide : Fin 4 → Side := ![Side.left,Side.right,Side.bottom,Side.top]
def sideIndex : Side → Fin 4
  | .left => 0 | .right => 1 | .bottom => 2 | .top => 3
lemma undo_side (k : Side) : readSide (sideIndex k) = k := by cases k <;> rfl

def mesh (L : ℕ) (h : ℝ) (a : Fin (4*(32*L+1))) : ℂ :=
  let ij : Fin 4 × Fin (32*L+1) := finProdFinEquiv.symm a
  pos (readSide ij.1) (16*(L:ℝ)*h) ((ij.2.val:ℝ)*h-16*(L:ℝ)*h)

lemma mesh_coords (L : ℕ) (h : ℝ) (hh : 0≤h) (a : Fin (4*(32*L+1))) :
    |(mesh L h a).re| ≤ 16*(L:ℝ)*h ∧ |(mesh L h a).im| ≤ 16*(L:ℝ)*h := by
  let ij : Fin 4 × Fin (32*L+1) := finProdFinEquiv.symm a
  have h0 : 0 ≤ (ij.2.val:ℝ)*h := by positivity
  have hj : (ij.2.val:ℝ) ≤ 32*(L:ℝ) := by
    exact_mod_cast Nat.le_of_lt_succ ij.2.isLt
  have hi := mul_le_mul_of_nonneg_right hj hh
  have hu : |(ij.2.val:ℝ)*h-16*(L:ℝ)*h| ≤ 16*(L:ℝ)*h := abs_le.mpr (by constructor <;> linarith)
  change |(pos (readSide ij.1) _ _).re| ≤ _ ∧ |(pos (readSide ij.1) _ _).im| ≤ _
  cases readSide ij.1 <;> simp [pos, abs_of_nonneg (show 0 ≤ 16*(L:ℝ)*h by positivity)] <;> exact hu

end TreeDetours128602

namespace EuclideanMST128602
open TreeDetours128602
variable {X : Type*} [PseudoMetricSpace X]

/-- A plane with coordinatewise nonexpanding projection and axial unit-speed lines. -/
structure PlaneChart (X : Type*) [PseudoMetricSpace X] where
  embed : ℂ → X
  project : X → ℂ
  section_eq : ∀ z, project (embed z) = z
  embed_bound : ∀ a b : ℂ, dist (embed a) (embed b) ≤ |a.re-b.re| + |a.im-b.im|
  re_bound : ∀ a b, |(project a).re-(project b).re| ≤ dist a b
  im_bound : ∀ a b, |(project a).im-(project b).im| ≤ dist a b

lemma project_bound (P : PlaneChart X) (x : X) (z : ℂ) :
    dist (P.project x) z ≤ 2*dist x (P.embed z) := by
  have a := P.re_bound x (P.embed z)
  have b := P.im_bound x (P.embed z)
  rw [P.section_eq] at a b
  rw [dist_eq_norm]
  have h := Complex.norm_le_abs_re_add_abs_im (P.project x-z)
  simp only [Complex.sub_re,Complex.sub_im] at h
  linarith

lemma embed_side (P : PlaneChart X) (k : Side) (R u v : ℝ) :
    dist (P.embed (pos k R u)) (P.embed (pos k R v)) ≤ |u-v| := by
  apply (P.embed_bound _ _).trans
  cases k <;> simp [pos]

lemma embed_origin (P : PlaneChart X) (k : Side) {R u : ℝ} (hu : u ∈ Set.Icc (-R) R) :
    dist (P.embed (pos k R u)) (P.embed 0) ≤ 2*R := by
  have hR : 0 ≤ R := by linarith [hu.1,hu.2]
  have h := abs_le.mpr hu
  apply (P.embed_bound _ _).trans
  cases k <;> simp [pos,abs_of_nonneg hR] <;> linarith

lemma embed_side_cont (P : PlaneChart X) (k : Side) (R : ℝ) :
    Continuous (fun u => P.embed (pos k R u)) := by
  apply Metric.continuous_iff.mpr
  intro a ε hε
  exact ⟨ε,hε,fun b hb => (embed_side _ _ _ _ _).trans_lt (by simpa only [Real.dist_eq] using hb)⟩

end EuclideanMST128602

namespace EuclideanMST128602
open Set
variable {V X : Type*} [PseudoMetricSpace X]

lemma nearest_exists (s : V → X) (hs : LocFinite s) (z : X)
    {r : ℝ} (h : ∃ i, dist (s i) z ≤ r) : ∃ i, Nearest s z i ∧ dist (s i) z ≤ r := by
  obtain ⟨i, hi, hm⟩ := Set.exists_min_image _ (fun i => dist (s i) z) (hs z r) h
  exact ⟨i, fun j => by by_cases hj : dist (s j) z ≤ r; exact hm j hj; exact le_trans hi (le_of_not_ge hj), hi⟩

lemma closed_nearest (s : V → X) (i : V) : IsClosed {z | Nearest s z i} := by
  change IsClosed {z | ∀ j, dist (s i) z ≤ dist (s j) z}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter (f := fun j => {z | dist (s i) z ≤ dist (s j) z})
    (fun j => isClosed_le (continuous_const.dist continuous_id) (continuous_const.dist continuous_id))

/-- A label which agrees on overlapping nearest-site cells is constant along a
connected set. Only finitely many cells need to meet that set. -/
lemma cells_constant {s : V → X} {K : Set X} (hK : IsPreconnected K)
    (I : Set V) (hI : I.Finite) (hcov : ∀ z ∈ K, ∃ i ∈ I, Nearest s z i)
    (L : V → ℤ) (hag : ∀ z ∈ K, ∀ i j, Nearest s z i → Nearest s z j → L i = L j)
    {z w : X} (hz : z ∈ K) (hw : w ∈ K) {i j : V} (hi : i ∈ I) (hj : j ∈ I)
    (hiz : Nearest s z i) (hjw : Nearest s w j) : L i = L j := by
  classical
  by_contra h
  let U (p : V → Prop) : Set X := ⋃ k ∈ I ∩ {x | p x}, {z | Nearest s z k}
  have cl (p : V → Prop) : IsClosed (U p) :=
    (hI.subset inter_subset_left).isClosed_biUnion (fun k _ => closed_nearest s k)
  have mem (p : V → Prop) (v : X) : v ∈ U p ↔ ∃ k ∈ I, p k ∧ Nearest s v k := by
    simp [U, and_assoc]
  let a := fun k => L i = L k
  let b := fun k => L i ≠ L k
  have cov : K ⊆ U a ∪ U b := by
    intro v hv
    obtain ⟨k,hk,hn⟩ := hcov v hv
    by_cases e : L i = L k
    · exact Or.inl ((mem _ _).mpr ⟨k,hk,e,hn⟩)
    · exact Or.inr ((mem _ _).mpr ⟨k,hk,e,hn⟩)
  obtain ⟨v,hv,ha,hb⟩ := isPreconnected_closed_iff.mp hK _ _ (cl a) (cl b) cov
    ⟨z,hz,(mem _ _).mpr ⟨i,hi,rfl,hiz⟩⟩ ⟨w,hw,(mem _ _).mpr ⟨j,hj,h,hjw⟩⟩
  obtain ⟨u,_,hu,huv⟩ := (mem _ _).mp ha
  obtain ⟨k,_,hk,hkv⟩ := (mem _ _).mp hb
  exact hk (hu.trans (hag v hv u k huv hkv))

end EuclideanMST128602

namespace EuclideanMST128602
open SimpleGraph
variable {V X : Type*} [PseudoMetricSpace X] {T : SimpleGraph V}
lemma dist_on_walk (site : V → X) {a b : V} (p : T.Walk a b) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ d ∈ p.darts, dist (site d.fst) (site d.snd) ≤ r) :
    ∀ v ∈ p.support, dist (site a) (site v) ≤ (p.length : ℝ)*r := by
  induction p with
  | nil => simp
  | @cons a c b e p ih =>
    intro v hv
    simp only [Walk.support_cons, List.mem_cons] at hv
    rcases hv with rfl | hv
    · rw [_root_.dist_self]
      positivity
    · have hac := h ⟨(a,c),e⟩ (by simp)
      have hcv := ih (fun d hd => h d (by simp [hd])) v hv
      simpa only [Walk.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm] using
        (dist_triangle (site a) (site c) (site v)).trans (add_le_add hac hcv)

end EuclideanMST128602

namespace EuclideanMST128602
open TreeDetours128602 Set
variable {V X : Type*} [PseudoMetricSpace X]
/-- The near-boundary cells cannot all have short tree routes to their
Delaunay neighbors. This uses only nearest-site witnesses, the minimax
property of a Euclidean MST, and acyclicity. -/
theorem square_obstruction (P : PlaneChart X) (s : V → X) (T : SimpleGraph V) (hs : LocFinite s)
    (ht : MinTree s T) (H : V → ℕ) (hH : ∀ i j, Delaunay s i j → T.dist i j ≤ H i)
    {R r : ℝ} (hr : 0 ≤ r) (L : ℕ) (hR : 2*(r + (L:ℝ)*(2*r)) < R)
    (hcov : ∀ z ∈ Bdry R, ∃ i, dist (s i) (P.embed z) ≤ r) :
    ∃ z ∈ Bdry R, ∃ i, dist (s i) (P.embed z) ≤ r ∧ L < H i := by
  classical
  by_contra! hshort
  have hRp : 0 < R := by linarith [show 0 ≤ (L:ℝ)*(2*r) by positivity]
  have hrR : 2*r < R := by linarith [show 0 ≤ (L:ℝ)*(2*r) by positivity]
  have hi (k : Side) {u : ℝ} (hu : u ∈ Icc (-R) R) : pos k R u ∈ Bdry R := ⟨k,u,hu,rfl⟩
  have hmin (z : ℂ) (hz : z ∈ Bdry R) := nearest_exists s hs (P.embed z) (hcov z hz)
  let I : Set V := {i | dist (s i) (P.embed 0) ≤ 2*R+r}
  have inI {k u i} (hu : u ∈ Icc (-R) R) (hn : Nearest s (P.embed (pos k R u)) i) : i ∈ I := by
    obtain ⟨j,hj⟩ := hcov _ (hi k hu)
    exact (dist_triangle (s i) (P.embed (pos k R u)) (P.embed 0)).trans <| by
      linarith [hn j,hj,embed_origin P k hu]
  have negmem : -R ∈ Icc (-R) R := ⟨le_rfl, by linarith⟩
  have posmem : R ∈ Icc (-R) R := ⟨by linarith, le_rfl⟩
  obtain ⟨a,ha,had⟩ := hmin _ (hi .left negmem)
  obtain ⟨b,hb,hbd⟩ := hmin _ (hi .right negmem)
  obtain ⟨c,hc,hcd⟩ := hmin _ (hi .right posmem)
  obtain ⟨d,hd,hdd⟩ := hmin _ (hi .left posmem)
  obtain ⟨F,hF⟩ := primitive ht.1 a (fun i j => crossWeight (P.project (s i)) (P.project (s j))) (fun i j => anti_cross _ _)
  have agree (k : Side) (u : ℝ) (hu : u ∈ Icc (-R) R) (i j : V)
      (hn : Nearest s (P.embed (pos k R u)) i) (hm : Nearest s (P.embed (pos k R u)) j) :
      F i - sideLabel k (P.project (s i)) = F j - sideLabel k (P.project (s j)) := by
    by_cases hij : i=j
    · simp [hij]
    have hz := hi k hu
    obtain ⟨e,he⟩ := hcov _ hz
    have hdi := (hn e).trans he
    have hdj := (hm e).trans he
    have hijr : dist (s i) (s j) ≤ 2*r := by
      linarith [dist_triangle_right (s i) (s j) (P.embed (pos k R u))]
    obtain ⟨p,hp,hbound⟩ := ht.2 i j
    obtain ⟨q,hq,hlen⟩ := ht.1.connected.exists_path_of_dist i j
    have ep : (⟨p,hp⟩ : T.Path i j) = ⟨q,hq⟩ := (ht.1.isAcyclic.subsingleton_path i j).elim _ _
    have hlen' : p.length ≤ L := by
      rw [show p=q from congrArg Subtype.val ep,hlen]
      exact (hH i j ⟨hij,_,hn,hm⟩).trans (hshort _ hz i hdi)
    have small (v : V) (hv : v ∈ p.support) : dist (P.project (s v)) (pos k R u) < R := by
      have hv' := dist_on_walk s p (2*r) (by positivity) (fun e he => (hbound e he).trans hijr) v hv
      have hle : (p.length:ℝ)*(2*r) ≤ (L:ℝ)*(2*r) := by gcongr
      linarith [dist_triangle_left (s v) (P.embed (pos k R u)) (s i),project_bound P (s v) (pos k R u)]
    apply (potential_on_walk F (fun v => sideLabel k (P.project (s v))) p ?_).symm
    intro x hx y hy hxy
    rw [hF x y hxy]
    exact side_weight k (small x hx) (small y hy)
  have ends (k : Side) (i j : V) (h₁ : Nearest s (P.embed (pos k R (-R))) i)
      (h₂ : Nearest s (P.embed (pos k R R)) j) :
      F i-sideLabel k (P.project (s i))=F j-sideLabel k (P.project (s j)) := by
    let K := (fun u => P.embed (pos k R u)) '' Icc (-R) R
    have hK : IsPreconnected K := isPreconnected_Icc.image _ (embed_side_cont P k R).continuousOn
    apply cells_constant hK I (hs (P.embed 0) _) ?_ (fun v => F v-sideLabel k (P.project (s v))) ?_
      (mem_image_of_mem _ negmem) (mem_image_of_mem _ posmem) (inI negmem h₁) (inI posmem h₂) h₁ h₂
    · rintro _ ⟨u,hu,rfl⟩
      obtain ⟨v,hv,_⟩ := hmin _ (hi k hu)
      exact ⟨v,inI hu hv,hv⟩
    · rintro _ ⟨u,hu,rfl⟩
      exact agree k u hu
  have e₁ := ends .bottom a b ha hb
  have e₂ := ends .right b c hb hc
  have e₃ := ends .top d c hd hc
  have e₄ := ends .left a d ha hd
  have ya : ¬ 0 < (P.project (s a)).im := by
    have := (im_close (lt_of_le_of_lt (project_bound P (s a) _) (by linarith : 2*dist (s a) (P.embed (pos .left R (-R))) < R))).2
    simp only [pos] at this
    linarith
  have yd : 0 < (P.project (s d)).im := by
    have := (im_close (lt_of_le_of_lt (project_bound P (s d) _) (by linarith : 2*dist (s d) (P.embed (pos .left R R)) < R))).1
    simp only [pos] at this
    linarith
  simp [sideLabel,signY,ya,yd] at e₁ e₂ e₃ e₄
  omega

end EuclideanMST128602

namespace EuclideanMST128602
open TreeDetours128602 Set
variable {X : Type*} [PseudoMetricSpace X]
lemma near_ambient_mesh (P : PlaneChart X) (L : ℕ) {h : ℝ} (hh : 0 < h) (z : ℂ) (hz : z ∈ Bdry (16*(L:ℝ)*h)) :
    ∃ a, dist (P.embed z) (P.embed (mesh L h a)) ≤ h := by
  obtain ⟨b,u,hu,rfl⟩ := hz
  let R := 16*(L:ℝ)*h
  have hx : 0 ≤ (u+R)/h := div_nonneg (by linarith [hu.1]) hh.le
  have hy : (u+R)/h ≤ (32*L:ℕ) := by
    apply (div_le_iff₀ hh).mpr
    push_cast
    dsimp [R]
    linarith [hu.2]
  let j : ℕ := ⌊(u+R)/h⌋₊
  have hj : j ≤ 32*L := by exact_mod_cast (Nat.floor_le hx).trans hy
  let v : Fin (32*L+1) := ⟨j,by omega⟩
  refine ⟨finProdFinEquiv (sideIndex b,v),?_⟩
  simp only [mesh,Equiv.symm_apply_apply,undo_side]
  apply (embed_side P _ _ _ _).trans
  change |u-((j:ℝ)*h-R)| ≤ h
  have h₁ := (le_div_iff₀ hh).mp (Nat.floor_le hx)
  have h₂ := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one ((u+R)/h))
  change (j:ℝ)*h ≤ u+R at h₁
  change u+R < ((j:ℝ)+1)*h at h₂
  rw [abs_le]
  constructor <;> nlinarith

theorem deterministic_mesh {V : Type*} (L : ℕ) (hL : 1≤L) (h : ℝ) (hh : 0<h)
    (P : PlaneChart X) (s : V → X) (T : SimpleGraph V) (hs : LocFinite s) (ht : MinTree s T)
    (H : V → ℕ) (hH : ∀ i j, Delaunay s i j → T.dist i j ≤ H i) :
    (∃ a, ∀ i, h < dist (s i) (P.embed (mesh L h a))) ∨
    (∃ a i, dist (s i) (P.embed (mesh L h a)) ≤ 3*h ∧ L < H i) := by
  classical
  by_cases hc : ∀ a, ∃ i, dist (s i) (P.embed (mesh L h a)) ≤ h
  · right
    have hR : 2*(2*h+(L:ℝ)*(2*(2*h))) < 16*(L:ℝ)*h := by
      have hL' : (1:ℝ) ≤ L := by exact_mod_cast hL
      nlinarith [mul_le_mul_of_nonneg_right hL' hh.le]
    obtain ⟨z,hz,i,hi,hh'⟩ := square_obstruction P s T hs ht H hH
      (r := 2*h) (by positivity) L hR (by
        intro w hw
        obtain ⟨a,ha⟩ := near_ambient_mesh P L hh w hw
        obtain ⟨j,hj⟩ := hc a
        exact ⟨j,by linarith [dist_triangle_right (s j) (P.embed w) (P.embed (mesh L h a))]⟩)
    obtain ⟨a,ha⟩ := near_ambient_mesh P L hh z hz
    exact ⟨a,i,by linarith [dist_triangle (s i) (P.embed z) (P.embed (mesh L h a))],hh'⟩
  · left
    push Not at hc
    exact hc
end EuclideanMST128602

namespace EuclideanMST128602
open TreeDetours128602

/-- The first two coordinate directions in real Euclidean space. -/
noncomputable def euclideanChart {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) (hij : i ≠ j) :
    PlaneChart (EuclideanSpace ℝ ι) where
  embed z := EuclideanSpace.single i z.re + EuclideanSpace.single j z.im
  project v := ⟨v i,v j⟩
  section_eq z := by
    apply Complex.ext <;> simp [hij, hij.symm, PiLp.add_apply]
  embed_bound a b := by
    simpa only [PiLp.dist_single_same,Real.dist_eq] using
      (dist_add_add_le (EuclideanSpace.single i a.re) (EuclideanSpace.single j a.im)
        (EuclideanSpace.single i b.re) (EuclideanSpace.single j b.im))
  re_bound a b := PiLp.dist_apply_le a b i
  im_bound a b := PiLp.dist_apply_le a b j

noncomputable def euclideanPlane (d : ℕ) (hd : 2 ≤ d) : PlaneChart (EuclideanSpace ℝ (Fin d)) :=
  euclideanChart (⟨0,by omega⟩ : Fin d) (⟨1,by omega⟩ : Fin d) (by simp)

end EuclideanMST128602

namespace EuclideanMST128602
open MeasureTheory Set
open scoped ENNReal

variable {Ω X : Type*} [PseudoMetricSpace X] {d : ℕ} {vol : ℝ} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {s : Ω → ℕ → X} {H : Ω → ℕ → ℕ} {ν : Measure ℕ}

omit [IsProbabilityMeasure μ] in
private theorem disk_hit_le (laws : BallPalmLaws d vol μ s H ν) (z : X) (r : ℝ) (hr : 0<r) (L : ℕ) :
    μ {ω | ∃ i, dist (s ω i) z ≤ r ∧ L < H ω i} ≤ ENNReal.ofReal (vol*r^d)*ν {m | L < m} := by
  rw [←laws.campbell z r hr L,←lintegral_indicator_one (laws.measurable_hit z r L)]
  apply lintegral_mono
  intro ω
  by_cases hw : ω ∈ {y | ∃ i, dist (s y i) z ≤ r ∧ L < H y i}
  · rw [indicator_of_mem hw]
    obtain ⟨i,hi⟩ := hw
    simpa only [Pi.one_apply,if_pos hi] using
      (ENNReal.le_tsum (f := fun i : ℕ => if dist (s ω i) z ≤ r ∧ L < H ω i then (1:ℝ≥0∞) else 0) i)
  · rw [indicator_of_notMem hw]
    exact bot_le

/-- If every realization has an empty disk in the net or a marked site nearby,
the union bound converts Campbell's identity into a one-site Palm tail bound. -/
theorem palm_finite_net_union {ι : Type*} [Fintype ι] (laws : BallPalmLaws d vol μ s H ν)
    (r R : ℝ) (hr : 0<r) (hR : 0<R) (L : ℕ) (c : ι → X)
    (hnet : ∀ᵐ ω ∂μ, (∃ a, ∀ i, r < dist (s ω i) (c a)) ∨
      (∃ a i, dist (s ω i) (c a)≤R ∧ L < H ω i)) :
    1 ≤ (Fintype.card ι : ℝ≥0∞) * (ENNReal.ofReal (Real.exp (-vol*r^d)) +
      ENNReal.ofReal (vol*R^d) * ν {m | L < m}) := by
  classical
  let U (a : ι) := {ω | ∀ i, r < dist (s ω i) (c a)}
  let V (a : ι) := {ω | ∃ i, dist (s ω i) (c a)≤R ∧ L < H ω i}
  have he : (Set.univ : Set Ω) ≤ᵐ[μ] (⋃ a, U a ∪ V a) := by
    filter_upwards [hnet] with ω hw _
    rcases hw with ⟨a,ha⟩|⟨a,i,hi⟩
    · exact mem_iUnion.mpr ⟨a, Or.inl ha⟩
    · exact mem_iUnion.mpr ⟨a, Or.inr ⟨i,hi⟩⟩
  calc
    1 = μ (Set.univ : Set Ω) := (measure_univ).symm
    _ ≤ μ (⋃ a, U a ∪ V a) := measure_mono_ae he
    _ ≤ ∑' a, μ (U a ∪ V a) := measure_iUnion_le _
    _ ≤ ∑' _a : ι, (ENNReal.ofReal (Real.exp (-vol*r^d)) +
        ENNReal.ofReal (vol*R^d)*ν {m | L < m}) := by
      apply ENNReal.tsum_le_tsum
      intro a
      exact (measure_union_le _ _).trans (add_le_add (laws.void (c a) _ hr).le
        (disk_hit_le laws (c a) _ hR _))
    _ = _ := by simp [tsum_fintype, mul_add]

end EuclideanMST128602

namespace TreeDetours128602
open MeasureTheory Set Filter
open scoped ENNReal BigOperators
private lemma dyad_le (n m : ℕ) :
    (∑ j ∈ Finset.range n, if 2^j < m then 2^j else 0) ≤ (2:ℕ)^n ∧
    (∑ j ∈ Finset.range n, if 2^j < m then 2^j else 0) ≤ 2*m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,pow_succ]
    split_ifs with h <;> omega

lemma dyadic_integral (ν : Measure ℕ) (n : ℕ) :
    (∑ j ∈ Finset.range n, (2:ℝ≥0∞)^j * ν {m | (2:ℕ)^j < m}) ≤
      2*(∫⁻ m : ℕ, (m:ℝ≥0∞) ∂ν) := by
  let f (j : ℕ) (m : ℕ) : ℝ≥0∞ := if 2^j < m then 2^j else 0
  have hm (j : ℕ) : Measurable (f j) := measurable_of_countable _
  have he (j : ℕ) : (∫⁻ m, f j m ∂ν) = (2:ℝ≥0∞)^j * ν {m | 2^j < m} := by
    simpa [f,Set.indicator] using (lintegral_indicator_const (μ := ν) (s := {m | 2^j < m}) (Set.to_countable _).measurableSet ((2:ℝ≥0∞)^j))
  calc
    _ = ∫⁻ m, ∑ j ∈ Finset.range n, f j m ∂ν := by simp [lintegral_finsetSum _ (fun j _ => hm j), he]
    _ ≤ ∫⁻ m : ℕ, (2:ℝ≥0∞)*m ∂ν := by
      apply lintegral_mono
      intro m
      change (∑ j ∈ Finset.range n, if 2^j < m then (2:ℝ≥0∞)^j else 0) ≤ _
      change _ ≤ (2:ℝ≥0∞)*(m:ℝ≥0∞)
      have q := Nat.cast_le (α := ℝ≥0∞) |>.mpr (dyad_le n m).2
      simpa only [Nat.cast_sum,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ite,Nat.cast_pow,Nat.cast_zero] using q
    _ = _ := lintegral_const_mul _ (measurable_of_countable _)

end TreeDetours128602

namespace TreeDetours128602
open MeasureTheory Set
open scoped ENNReal

noncomputable def radius (n : ℕ) : ℝ := Real.sqrt (10*((n:ℝ)+1))
lemma radius_pos (n : ℕ) : 0 < radius n := by dsimp [radius]; positivity
lemma radius_sq (n : ℕ) : radius n ^ 2 = 10*((n:ℝ)+1) := Real.sq_sqrt (by positivity)

lemma void_small (n : ℕ) :
    132*(2:ℝ)^n * Real.exp (-Real.pi * radius n ^ 2) ≤ 1/2 := by
  rw [neg_mul,Real.exp_neg,radius_sq]
  have hπ : (1:ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have he : (2:ℝ)^(n+10) ≤ Real.exp (Real.pi * (10 * ((n:ℝ)+1))) := by
    calc
      _ ≤ Real.exp 1 ^ (n+10) := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
      _ = Real.exp ((n:ℝ)+10) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have hn : 0 ≤ (n:ℝ) := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hπ (show 0≤10*((n:ℝ)+1) by positivity)]
  rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  rw [pow_add] at he
  norm_num at he
  linarith [show 0 ≤ (2:ℝ)^n by positivity]

lemma extract_tail (n : ℕ) (p : ℝ) (hp : 0≤p)
    (hr : 1 ≤ (4*(32*(2:ℝ)^n+1)) *
      (Real.exp (-Real.pi * radius n ^ 2) + (Real.pi*(3*radius n)^2)*p)) :
    1/((n:ℝ)+1) ≤ 100000*(2:ℝ)^n*p := by
  have hD := one_le_pow₀ (show (1:ℝ)≤2 by norm_num) (n:=n)
  have hC : 4*(32*(2:ℝ)^n+1) ≤ 132*(2:ℝ)^n := by linarith
  have h₁ := (mul_le_mul_of_nonneg_right hC (Real.exp_nonneg _)).trans (void_small n)
  have harea : Real.pi*(3*radius n)^2 ≤ 360*((n:ℝ)+1) := by
    have h' := mul_le_mul_of_nonneg_right (le_of_lt Real.pi_lt_four) (sq_nonneg (3*radius n))
    nlinarith [radius_sq n]
  have h₂ := mul_le_mul hC (mul_le_mul_of_nonneg_right harea hp)
    (show 0 ≤ Real.pi*(3*radius n)^2*p by positivity) (by positivity)
  rw [div_le_iff₀ (by positivity : 0<(n:ℝ)+1)]
  have hnp : 0 ≤ (2:ℝ)^n * p * ((n:ℝ)+1) := by positivity
  linarith only [show 1 ≤ (4*(32*(2:ℝ)^n+1))*Real.exp (-Real.pi*radius n^2)
      +(4*(32*(2:ℝ)^n+1))*(Real.pi*(3*radius n)^2*p) by simpa only [mul_add] using hr,
    h₁,h₂,hnp]

end TreeDetours128602

namespace EuclideanMST128602
open TreeDetours128602 MeasureTheory Set Filter
open scoped ENNReal BigOperators
lemma harmonic_forces_infinite (ν : Measure ℕ) [IsProbabilityMeasure ν] (C : ℝ) (hC : 0≤C)
    (ht : ∀ n : ℕ, 1 / ((n:ℝ)+1) ≤
      C * (2:ℝ)^n * (ν {m | (2:ℕ)^n < m}).toReal) :
    (∫⁻ m : ℕ, (m:ℝ≥0∞) ∂ν) = ⊤ := by
  by_contra h
  let M := (∫⁻ m : ℕ, (m:ℝ≥0∞) ∂ν).toReal
  have hb (n : ℕ) : (∑ j ∈ Finset.range n, (2:ℝ)^j * (ν {m | (2:ℕ)^j < m}).toReal) ≤ 2*M := by
    have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) h) (dyadic_integral ν n)
    rw [ENNReal.toReal_sum (fun j _ => ENNReal.mul_ne_top (by finiteness) (measure_ne_top _ _))] at h'
    simpa [M,ENNReal.toReal_mul,ENNReal.toReal_pow] using h'
  have hsum (n : ℕ) :
      (∑ j ∈ Finset.range n, 1 / ((j:ℝ)+1)) ≤ C*(2*M) := by
    calc
      _ ≤ ∑ j ∈ Finset.range n, C*((2:ℝ)^j * (ν {m | (2:ℕ)^j < m}).toReal) :=
        Finset.sum_le_sum (fun j _ => by simpa [mul_assoc] using ht j)
      _ = _ * (∑ j ∈ Finset.range n, (2:ℝ)^j * (ν {m | (2:ℕ)^j < m}).toReal) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hb n) hC
  have hbig := (tendsto_atTop.1 Real.tendsto_sum_range_one_div_nat_succ_atTop) (C*(2*M)+1)
  obtain ⟨n,hn⟩ := hbig.exists
  have h₁ := hsum n
  linarith

end EuclideanMST128602

namespace EuclideanMST128602
open TreeDetours128602 MeasureTheory Set
open scoped ENNReal

/-- Unit-intensity Poisson sites in any dimension d≥2 have infinite Palm mean
of the largest tree distance to a Delaunay neighbor. The same conclusion
holds for an ambient metric space with a coordinate plane and ball volume v*r^d. -/
theorem poisson_detours {X Ω : Type*} [PseudoMetricSpace X] [MeasurableSpace Ω]
    (P : PlaneChart X) (d : ℕ) (hd : 0 < d) (v : ℝ) (hv : 0 < v)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (s : Ω → ℕ → X)
    (T : Ω → SimpleGraph ℕ) (H : Ω → ℕ → ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hlaws : BallPalmLaws d v μ s H ν)
    (hg : ∀ᵐ ω ∂μ, LocFinite (s ω) ∧ MinTree (s ω) (T ω) ∧
      ∀ i j, Delaunay (s ω) i j → (T ω).dist i j ≤ H ω i) :
    (∀ n : ℕ, 1 / ((n:ℝ)+1) ≤
      (100000*(3:ℝ)^d/9) * (2:ℝ)^n * (ν {m | (2:ℕ)^n < m}).toReal) ∧
    (∫⁻ m : ℕ, (m:ℝ≥0∞) ∂ν) = ⊤ := by
  suffices h : ∀ n : ℕ, 1 / ((n:ℝ)+1) ≤
      (100000*(3:ℝ)^d/9) * (2:ℝ)^n * (ν {m | (2:ℕ)^n < m}).toReal from
    ⟨h,harmonic_forces_infinite ν _ (by positivity) h⟩
  intro n
  let h := (Real.pi*(radius n)^2/v)^((d:ℝ)⁻¹:ℝ)
  have hr : 0 < h := Real.rpow_pos_of_pos (by positivity [radius_pos n]) _
  have hpow : v*h^d = Real.pi*(radius n)^2 := by
    dsimp [h]
    rw [Real.rpow_inv_natCast_pow (by positivity) hd.ne']
    field_simp
  have hscale : v*(3*h)^d = (3:ℝ)^d * (Real.pi*(radius n)^2) := by
    rw [mul_pow,←hpow]
    ring
  have hn := palm_finite_net_union hlaws h (3*h) hr (by positivity) (2^n)
    (fun a => P.embed (mesh (2^n) h a)) (by
      filter_upwards [hg] with ω hω
      exact deterministic_mesh _ (one_le_pow₀ (by decide)) _ hr P
        (s ω) (T ω) hω.1 hω.2.1 (H ω) hω.2.2)
  have hb := ENNReal.toReal_mono (by finiteness) hn
  rw [ENNReal.toReal_one,ENNReal.toReal_mul,ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_natCast] at hb
  simp only [Fintype.card_fin] at hb
  push_cast at hb
  rw [neg_mul,hpow,←neg_mul,hscale] at hb
  let p := (ν {m | (2:ℕ)^n < m}).toReal
  have htail := extract_tail n ((3:ℝ)^d/9*p) (by dsimp [p]; positivity) (by
    convert hb using 1
    dsimp [p]
    ring)
  convert htail using 1
  ring

/-- The ambient Euclidean space may have any finite dimension at least two. -/
theorem euclidean_poisson_detours {Ω : Type*} [MeasurableSpace Ω] (d : ℕ) (hd : 2 ≤ d)
    (v : ℝ) (hv : 0 < v) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s : Ω → ℕ → EuclideanSpace ℝ (Fin d)) (T : Ω → SimpleGraph ℕ)
    (H : Ω → ℕ → ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hlaws : BallPalmLaws d v μ s H ν)
    (hg : ∀ᵐ ω ∂μ, LocFinite (s ω) ∧ MinTree (s ω) (T ω) ∧
      ∀ i j, Delaunay (s ω) i j → (T ω).dist i j ≤ H ω i) :
    (∀ n : ℕ, 1 / ((n:ℝ)+1) ≤ (100000*(3:ℝ)^d/9) *
      (2:ℝ)^n * (ν {m | (2:ℕ)^n < m}).toReal) ∧
    (∫⁻ m : ℕ, (m:ℝ≥0∞) ∂ν) = ⊤ :=
  poisson_detours (euclideanPlane d hd) d (by omega) v hv μ s T H ν hlaws hg

end EuclideanMST128602

namespace EuclideanMST128602.Cube
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section

lemma mem_box {d : ℕ} {x : E d} {a b : ℝ} : x ∈ box d a b ↔ ∀ i, a ≤ x i ∧ x i ≤ b := by
  simp only [box,Set.mem_preimage,Set.mem_pi,Set.mem_univ,Set.mem_Icc,true_implies]
lemma box_mble (d : ℕ) (a b : ℝ) : MeasurableSet (box d a b) :=
  (MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Icc)).preimage
    (PiLp.volume_preserving_ofLp (Fin d)).measurable
lemma volume_box (d : ℕ) {a b : ℝ} (hab : a ≤ b) :
    volume (box d a b) = ENNReal.ofReal ((b-a)^d) := by
  rw [box,(PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Icc)).nullMeasurableSet]
  change (Measure.pi (fun _ : Fin d => volume)) _ = _
  rw [Measure.pi_pi]
  simp [Real.volume_Icc,ENNReal.ofReal_pow (sub_nonneg.mpr hab)]

theorem law_prob (d : ℕ) {a b : ℝ} (h : a < b) : IsProbabilityMeasure (cubeLaw d a b) := by
  apply cond_isProbabilityMeasure_of_finite
  · rw [volume_box d h.le]
    exact ENNReal.ofReal_ne_zero_iff.mpr (pow_pos (by linarith) _)
  · rw [volume_box d h.le]
    exact ENNReal.ofReal_ne_top
theorem ae_box (d : ℕ) (a b : ℝ) : ∀ᵐ z ∂cubeLaw d a b, z∈box d a b := by
  rw [ae_iff]
  change cubeLaw d a b (box d a b)ᶜ=0
  simp [cubeLaw,cond_apply (box_mble _ _ _)]

theorem unitBallVol_pos (d : ℕ) : 0 < unitBallVol d := by
  apply ENNReal.toReal_pos
  · exact (Metric.measure_ball_pos volume _ (by norm_num : (0:ℝ)<1)).ne'
  · exact measure_ball_ne_top
theorem volume_ball (d : ℕ) (z : E d) (r : ℝ) (hr : 0 ≤ r) :
    volume (Metric.closedBall z r) = ENNReal.ofReal (unitBallVol d * r^d) := by
  rw [Measure.addHaar_closedBall volume z hr, mul_comm (unitBallVol d),
    ENNReal.ofReal_mul (pow_nonneg hr d)]
  simp [E,unitBallVol,measureReal_def,ENNReal.ofReal_toReal measure_ball_ne_top]

instance sample_prob (d N : ℕ) : IsProbabilityMeasure (sample d N) := by
  let := law_prob d (show (0:ℝ)<1 by norm_num)
  unfold sample
  infer_instance

def tail (d N : ℕ) (H : (Fin N → E d) → Fin N → ℕ) (L : ℕ) : ℝ≥0∞ :=
  (∑ i,sample d N {X | L < H X i})/(N:ℝ≥0∞)

theorem unit_disk (d : ℕ) (z : E d) {r : ℝ} (hr : 0 ≤ r)
    (inside : Metric.closedBall z r ⊆ box d 0 1) :
    cubeLaw d 0 1 (Metric.closedBall z r) = ENNReal.ofReal (unitBallVol d * r^d) := by
  rw [cubeLaw,cond_apply (box_mble _ _ _) volume _,inter_eq_right.mpr inside,
    volume_box d (by norm_num),volume_ball d z r hr]
  simp

theorem center_disk (d : ℕ) (z : E d) {r : ℝ} (hr : 0 ≤ r) :
    cubeLaw d (1/4) (3/4) (Metric.closedBall z r) ≤ ENNReal.ofReal ((2:ℝ)^d * unitBallVol d * r^d) := by
  rw [cubeLaw,cond_apply (box_mble _ _ _) volume _,volume_box d (by norm_num)]
  apply (mul_le_mul_right (measure_mono inter_subset_right) _).trans_eq
  rw [volume_ball d z r hr]
  have e : (3/4:ℝ)-1/4 = 2⁻¹ := by norm_num
  rw [e, inv_pow, ENNReal.ofReal_inv_of_pos (by positivity), inv_inv,
    ← ENNReal.ofReal_mul (by positivity), mul_assoc]

theorem disk_subset {d : ℕ} {h : ℝ} {z c : E d} (hz : z ∈ box d (1/4) (3/4))
    (hc : ∀ i, |c i| ≤ 1/4-h) : Metric.closedBall (z+c) h ⊆ box d 0 1 := by
  intro x hx
  apply mem_box.mpr
  intro i
  have hi := PiLp.dist_apply_le x (z+c) i
  have hx' := Metric.mem_closedBall.mp hx
  have hz' := (mem_box.mp hz) i
  have hc' := abs_le.mp (hc i)
  rw [Real.dist_eq, PiLp.add_apply] at hi
  have hi' := abs_le.mp (hi.trans hx')
  constructor <;> linarith [hi'.1,hi'.2]

end
end EuclideanMST128602.Cube

namespace EuclideanMST128602.Cube
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
theorem void_bound (d : ℕ) {N:ℕ} (hN:0<N) (z:E d) {r:ℝ} (hr:0≤r)
    (hsub : Metric.closedBall z r ⊆ box d 0 1) :
    sample d N {X | ∀ i, r<dist (X i) z} ≤ ENNReal.ofReal (Real.exp (-(N:ℝ)*(unitBallVol d*r^d))) := by
  classical
  have hp : 0<(N:ℝ) := by exact_mod_cast hN
  let μ := cubeLaw d 0 1
  let : IsProbabilityMeasure μ := law_prob d (by norm_num)
  let B := Metric.closedBall z r
  have hm : μ B=ENNReal.ofReal (unitBallVol d*r^d) := by
    exact unit_disk d z hr hsub
  let x := unitBallVol d*r^d
  have hx : 0≤x := by dsimp [x]; positivity [unitBallVol_pos d]
  have hx' : x≤1 := by
    have he : ENNReal.ofReal x ≤ 1 := hm ▸ prob_le_one
    simpa [← ENNReal.ofReal_one] using he
  have hvoid : sample d N {X | ∀ i, r<dist (X i) z} = (1-ENNReal.ofReal x)^N := by
    have ev : {X : Fin N→E d | ∀ i, r<dist (X i) z} = Set.univ.pi (fun _ => Bᶜ) := by
      ext X
      simp [B,Metric.mem_closedBall,not_le]
    rw [ev]
    change Measure.pi (fun _ : Fin N => μ) _=_
    rw [Measure.pi_pi]
    simp [measure_compl Metric.isClosed_closedBall.measurableSet (measure_ne_top μ B),hm,x,B]
  rw [hvoid,← ENNReal.ofReal_one,← ENNReal.ofReal_sub _ hx,← ENNReal.ofReal_pow (by linarith)]
  apply ENNReal.ofReal_le_ofReal
  calc (1-x)^N ≤ (Real.exp (-x))^N :=
         pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-x)]) _
       _ = Real.exp (-(N:ℝ)*(unitBallVol d*r^d)) := by
         rw [← Real.exp_nat_mul]
         congr 1
         dsimp [x]
         ring
end
end EuclideanMST128602.Cube

namespace EuclideanMST128602.Cube
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
theorem finite_net (d : ℕ) {N:ℕ} (hN:0<N) {ι:Type*} [Fintype ι] (c:ι→E d) {h R:ℝ}
    (hh:0≤h) (hR:0≤R) (hc:∀ a, ∀ i, |c a i|≤1/4-h)
    (H:(Fin N→E d)→Fin N→ℕ) (hH:∀ i,Measurable (fun X => H X i)) (L:ℕ)
    (net:∀ᵐ X ∂sample d N, ∀ z∈box d (1/4) (3/4),
      (∃ a, ∀ i, h<dist (X i) (z+c a)) ∨
      (∃ a i, dist (X i) (z+c a)≤R ∧ L<H X i)) :
    1 ≤ (Fintype.card ι:ℝ≥0∞) * (ENNReal.ofReal (Real.exp (-(N:ℝ)*(unitBallVol d*h^d)))+
      ENNReal.ofReal ((N:ℝ)*((2:ℝ)^d*unitBallVol d*R^d))*tail d N H L) := by
  classical
  have hp : 0<(N:ℝ) := by exact_mod_cast hN
  let μ := sample d N
  let ν := cubeLaw d (1/4) (3/4)
  let : IsProbabilityMeasure μ := sample_prob d N
  let : IsProbabilityMeasure ν := law_prob d (by norm_num)
  let U (a:ι) : Set ((Fin N→E d) × E d) := {w | ∀ i,h<dist (w.1 i) (w.2+c a)}
  let V (a:ι) (i:Fin N) : Set ((Fin N→E d) × E d) := {w | dist (w.1 i) (w.2+c a)≤R ∧ L<H w.1 i}
  have hmU (a) : MeasurableSet (U a) := by
    simp only [U,ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    apply measurableSet_lt measurable_const
    fun_prop
  have hmV (a i) : MeasurableSet (V a i) := by
    apply MeasurableSet.inter
    · change MeasurableSet {w : (Fin N→E d) × E d | dist (w.1 i) (w.2+c a)≤R}
      exact measurableSet_le (by fun_prop) (by fun_prop)
    · exact measurableSet_lt measurable_const ((hH i).comp measurable_fst)
  have hu (a) : (μ.prod ν) (U a) ≤ ENNReal.ofReal (Real.exp (-(N:ℝ)*(unitBallVol d*h^d))) := by
    rw [Measure.prod_apply_symm (hmU a)]
    calc _ ≤ ∫⁻ (_z:E d), ENNReal.ofReal (Real.exp (-(N:ℝ)*(unitBallVol d*h^d))) ∂ν := by
           apply lintegral_mono_ae
           filter_upwards [ae_box d (1/4) (3/4)] with z hz
           apply void_bound d hN (z+c a) hh
           exact disk_subset hz (hc a)
         _ = _ := by simp
  let B := ENNReal.ofReal ((2:ℝ)^d*unitBallVol d*R^d)
  have hv (a i) : (μ.prod ν) (V a i) ≤ B*μ {X | L<H X i} := by
    rw [Measure.prod_apply (hmV a i),← lintegral_indicator_const (measurableSet_lt measurable_const (hH i))]
    apply lintegral_mono
    intro X
    by_cases hm : L<H X i
    · rw [indicator_of_mem (s:={X | L<H X i}) hm]
      apply (measure_mono ?_).trans (center_disk d (X i-c a) hR)
      intro z hz
      change dist (X i) (z+c a)≤R ∧ _ at hz
      change dist z (X i-c a)≤R
      rw [dist_comm,← dist_add_right (X i-c a) z (c a),sub_add_cancel]
      exact hz.1
    · rw [indicator_of_notMem (s:={X | L<H X i}) hm]
      have he : Prod.mk X ⁻¹' V a i=∅ := by ext z; simp [V,hm]
      change ν (Prod.mk X ⁻¹' V a i) ≤ 0
      rw [he,measure_empty]
  have hcover : (Set.univ : Set ((Fin N→E d) × E d)) ≤ᵐ[μ.prod ν] (⋃ a,U a ∪ ⋃ i,V a i) := by
    have hm : MeasurableSet (⋃ a,U a ∪ ⋃ i,V a i) :=
      MeasurableSet.iUnion (fun a => (hmU a).union (MeasurableSet.iUnion (hmV a)))
    have hfull : ∀ᵐ w ∂μ.prod ν, w∈⋃ a,U a ∪ ⋃ i,V a i := by
      apply (Measure.ae_prod_iff_ae_ae hm).mpr
      filter_upwards [net] with X hX
      filter_upwards [ae_box d (1/4) (3/4)] with z hz
      rcases hX z hz with ⟨a,ha⟩|⟨a,i,hi⟩
      · exact mem_iUnion.mpr ⟨a,Or.inl ha⟩
      · exact mem_iUnion.mpr ⟨a,Or.inr (mem_iUnion.mpr ⟨i,hi⟩)⟩
    filter_upwards [hfull] with w hw _ using hw
  have hsum (a) : (μ.prod ν) (⋃ i,V a i) ≤ ENNReal.ofReal ((N:ℝ)*((2:ℝ)^d*unitBallVol d*R^d))*tail d N H L := by
    calc _ ≤ ∑' i,(μ.prod ν) (V a i) := measure_iUnion_le _
         _ ≤ ∑' i,B*μ {X | L<H X i} := ENNReal.tsum_le_tsum (hv a)
         _ = _ := by
             rw [tsum_fintype,← Finset.mul_sum]
             simp only [tail,B,μ,ENNReal.ofReal_mul hp.le,ENNReal.ofReal_natCast,div_eq_mul_inv]
             have hcancel : (N:ℝ≥0∞)*(N:ℝ≥0∞)⁻¹=1 :=
               ENNReal.mul_inv_cancel (by exact_mod_cast hN.ne') (by finiteness)
             rw [show (N:ℝ≥0∞)*_ * (_ * (N:ℝ≥0∞)⁻¹) =
               ((N:ℝ≥0∞)*(N:ℝ≥0∞)⁻¹) * (ENNReal.ofReal ((2:ℝ)^d*unitBallVol d*R^d) *
                 (∑ i : Fin N, sample d N {X | L < H X i})) by ac_rfl,hcancel,one_mul]
  calc 1 = (μ.prod ν) (Set.univ : Set ((Fin N→E d) × E d)) := measure_univ.symm
       _ ≤ _ := measure_mono_ae hcover
       _ ≤ ∑' a,(μ.prod ν) (U a ∪ ⋃ i,V a i) := measure_iUnion_le _
       _ ≤ ∑' _a:ι, (ENNReal.ofReal (Real.exp (-(N:ℝ)*(unitBallVol d*h^d)))+
                     ENNReal.ofReal ((N:ℝ)*((2:ℝ)^d*unitBallVol d*R^d))*tail d N H L) := by
           exact ENNReal.tsum_le_tsum (fun a => (measure_union_le _ _).trans (add_le_add (hu a) (hsum a)))
       _ = _ := by rw [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
end
end EuclideanMST128602.Cube

namespace EuclideanMST128602.Cube
open TreeDetours128602 MeasureTheory Set OMA.S_mo_128602 Filter
open scoped ENNReal
noncomputable section

private lemma embed_coord {d : ℕ} (hd : 2 ≤ d) (z : ℂ) (j : Fin d)
    {b : ℝ} (hr : |z.re| ≤ b) (hi : |z.im| ≤ b) :
    |(euclideanPlane d hd).embed z j| ≤ b := by
  have hb : 0≤b := (abs_nonneg _).trans hr
  dsimp [euclideanPlane,euclideanChart]
  simp only [Pi.single_apply]
  split_ifs <;> simp_all

lemma centered_mesh {d N : ℕ} (hd : 2 ≤ d) (L : ℕ) (hL : 1≤L) (h : ℝ) (hh : 0<h)
    (s : Fin N → E d) (T : SimpleGraph (Fin N)) (ht : EuclideanMST128602.MinTree s T)
    (H : Fin N → ℕ) (hH : ∀ i j, EuclideanMST128602.Delaunay s i j → T.dist i j ≤ H i) (z : E d) :
    (∃ a, ∀ i, h < dist (s i) (z + (euclideanPlane d hd).embed (mesh L h a))) ∨
    (∃ a i, dist (s i) (z + (euclideanPlane d hd).embed (mesh L h a)) ≤ 3*h ∧ L < H i) := by
  let s' (i : Fin N) := s i-z
  have transd (i : Fin N) (v : E d) : dist (s' i) v = dist (s i) (z+v) := by
    simp only [s',dist_eq_norm]
    congr 1
    abel
  have ht' : EuclideanMST128602.MinTree s' T := by
    refine ⟨ht.1,fun i j => ?_⟩
    simpa only [s',dist_sub_right] using ht.2 i j
  have hH' (i j : Fin N) (hij : EuclideanMST128602.Delaunay s' i j) : T.dist i j ≤ H i := by
    obtain ⟨hne,w,hi,hj⟩ := hij
    apply hH i j ⟨hne,z+w,?_,?_⟩
    · intro a; simpa only [transd] using hi a
    · intro a; simpa only [transd] using hj a
  simpa only [transd] using EuclideanMST128602.deterministic_mesh L hL h hh (euclideanPlane d hd)
    s' T (fun _ _ => Set.toFinite _) ht' H hH'

/-- A finite-sample quantitative bound at a fixed dyadic scale. The explicit
fit condition states that the translated mesh and its test balls fit inside the unit cube. -/
theorem finite_tail {d N : ℕ} (hd : 2 ≤ d) (hN : 0<N) (n : ℕ)
    (fit : Real.pi * (radius n)^2 ≤ (N:ℝ)*(unitBallVol d *
      (1/(4*(16*(2:ℝ)^n+1)))^d))
    (T : (Fin N → E d) → SimpleGraph (Fin N)) (H : (Fin N → E d) → Fin N → ℕ)
    (hm : ∀ i, Measurable (fun s => H s i))
    (hg : ∀ᵐ s ∂sample d N, EuclideanMST128602.MinTree s (T s) ∧
      ∀ i j, EuclideanMST128602.Delaunay s i j → (T s).dist i j ≤ H s i) :
    1/((n:ℝ)+1) ≤ rootTailConstant d * (2:ℝ)^n *
      (rootLaw (sample d N) H {m | (2:ℕ)^n < m}).toReal := by
  let v := unitBallVol d
  have hv : 0 < v := unitBallVol_pos d
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  let B := (1:ℝ)/(4*(16*(2:ℝ)^n+1))
  have hB : 0 < B := by dsimp [B]; positivity
  let h := (Real.pi*(radius n)^2/((N:ℝ)*v))^((d:ℝ)⁻¹:ℝ)
  have hh : 0 < h := Real.rpow_pos_of_pos (by positivity [radius_pos n]) _
  have hpow : h^d = Real.pi*(radius n)^2/((N:ℝ)*v) :=
    Real.rpow_inv_natCast_pow (by positivity) (by omega)
  have hbound : h ≤ B := by
    apply le_of_pow_le_pow_left₀ (by omega : d≠0) hB.le
    rw [hpow]
    apply (div_le_iff₀ (mul_pos hN' hv)).mpr
    calc _ ≤ (N:ℝ)*(v*B^d) := fit
         _ = _ := by ring
  have hmesh : 16*(2:ℝ)^n*h + h ≤ 1/4 := by
    have := (le_div_iff₀ (by positivity : 0<4*(16*(2:ℝ)^n+1))).mp hbound
    linarith
  have hmass : (N:ℝ)*(v*h^d) = Real.pi*(radius n)^2 := by
    rw [hpow]
    field_simp
  have hm3 : (N:ℝ)*((2:ℝ)^d*v*(3*h)^d) = (6:ℝ)^d * (Real.pi*(radius n)^2) := by
    rw [←hmass,mul_pow]
    have e : (6:ℝ)^d = 2^d*3^d := by rw [←mul_pow]; norm_num
    rw [e]
    ring
  let ν := rootLaw (sample d N) H
  let : IsProbabilityMeasure ν := root_probability _ hN H hm
  have hn := finite_net d hN (fun a => (euclideanPlane d hd).embed (mesh (2^n) h a))
    hh.le (show 0≤3*h by positivity) (fun a i => by
      obtain ⟨h₁,h₂⟩ := mesh_coords (2^n) h hh.le a
      push_cast at h₁ h₂
      exact embed_coord hd _ i (by linarith) (by linarith)) H hm (2^n) (by
       filter_upwards [hg] with s hs z _
       exact centered_mesh hd _ (one_le_pow₀ (by decide)) _ hh s (T s) hs.1 (H s) hs.2 z)
  change 1 ≤ _ * (_ + _ * ((∑ i, (sample d N) {s | (2:ℕ)^n < H s i}) / (N:ℝ≥0∞))) at hn
  rw [← root_tail _ _ hm _] at hn
  change 1 ≤ _ * (_ + _ * ν _) at hn
  have hb := ENNReal.toReal_mono (by finiteness) hn
  rw [ENNReal.toReal_one,ENNReal.toReal_mul,ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_ofReal (by positivity [unitBallVol_pos d]),ENNReal.toReal_natCast] at hb
  simp only [Fintype.card_fin] at hb
  push_cast at hb
  change 1 ≤ _*(Real.exp (-(N:ℝ)*(v*h^d)) + ((N:ℝ)*((2:ℝ)^d*v*(3*h)^d)) * _) at hb
  rw [neg_mul,hmass,←neg_mul,hm3] at hb
  let p := (ν {m | (2:ℕ)^n < m}).toReal
  have he := extract_tail n ((6:ℝ)^d/9*p) (by dsimp [p]; positivity) (by
    convert hb using 1
    dsimp [p]
    ring)
  change _ ≤ rootTailConstant d * (2:ℝ)^n * p
  convert he using 1
  dsimp [rootTailConstant]
  ring

end
end EuclideanMST128602.Cube

namespace EuclideanMST128602.Cube
open TreeDetours128602 MeasureTheory Set Filter OMA.S_mo_128602
open scoped ENNReal
noncomputable section

lemma fit_of_size {d n J N : ℕ} (hn : n≤J) (hN : requiredSize d J ≤ N) :
    Real.pi * (radius n)^2 ≤ (N:ℝ)*(unitBallVol d *
      (1/(4*(16*(2:ℝ)^n+1)))^d) := by
  have hv := unitBallVol_pos d
  have hpos : 0 < 4*(16*(2:ℝ)^n+1) := by positivity
  let b := (2:ℝ)^n
  have hb : 1≤b := one_le_pow₀ (by norm_num)
  have he : ∀ j : ℕ, j+1 ≤ (2:ℕ)^j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ]; omega
  have hsum : (n:ℝ)+1 ≤ b := by dsimp [b]; exact_mod_cast he n
  have harea : Real.pi*radius n^2 ≤ 40*b := by
    rw [radius_sq]
    have h := mul_le_mul_of_nonneg_right Real.pi_lt_four.le (show 0 ≤ 10*((n:ℝ)+1) by positivity)
    linarith
  have hside : 4*(16*b+1) ≤ 68*b := by linarith
  have hpow := pow_le_pow_left₀ (by dsimp [b]; positivity) hside d
  have hmono : (2:ℝ)^((d+1)*n) ≤ (2:ℝ)^((d+1)*J) :=
    pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ hn)
  have hid : b * b^d = (2:ℝ)^((d+1)*n) := by
    dsimp [b]
    rw [←pow_mul,←pow_add]
    congr 1
    ring
  have hNV : 40*(68:ℝ)^d*(2:ℝ)^((d+1)*J) ≤ (N:ℝ)*unitBallVol d := by
    calc _ = requiredSize d J * unitBallVol d := by
           dsimp [requiredSize]
           field_simp [hv.ne']
         _ ≤ _ := mul_le_mul_of_nonneg_right hN hv.le
  have ha : Real.pi*radius n^2*(4*(16*b+1))^d ≤ (N:ℝ)*unitBallVol d := by
    calc _ ≤ (40*b)*(68*b)^d := mul_le_mul harea hpow (by positivity) (by dsimp [b]; positivity)
         _ = 40*(68:ℝ)^d*(b*b^d) := by rw [mul_pow]; ring
         _ ≤ 40*(68:ℝ)^d*(2:ℝ)^((d+1)*J) := by rw [hid]; gcongr
         _ ≤ _ := hNV
  rw [one_div,inv_pow,←mul_assoc,←div_eq_mul_inv]
  exact (le_div_iff₀ (pow_pos hpos d)).mpr ha

private lemma finite_harmonic {ν : Measure ℕ} [IsProbabilityMeasure ν] (J : ℕ)
    {C : ℝ} (hC : 0 < C) (ht : ∀ j < J, 1/((j:ℝ)+1) ≤ C*(2:ℝ)^j*(ν {m | (2:ℕ)^j < m}).toReal) :
    ENNReal.ofReal ((∑ j ∈ Finset.range J, 1/((j:ℝ)+1))/(2*C)) ≤ ∫⁻ m : ℕ, (m:ℝ≥0∞) ∂ν := by
  by_cases h : (∫⁻ m : ℕ, (m:ℝ≥0∞) ∂ν) = ⊤
  · simp [h]
  let M := (∫⁻ m : ℕ, (m:ℝ≥0∞) ∂ν).toReal
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) h) (dyadic_integral ν J)
  rw [ENNReal.toReal_sum (fun j _ => ENNReal.mul_ne_top (by finiteness) (measure_ne_top _ _))] at h'
  have hb : (∑ j ∈ Finset.range J, (2:ℝ)^j*(ν {m | (2:ℕ)^j < m}).toReal) ≤ 2*M := by
    simpa [M,ENNReal.toReal_mul,ENNReal.toReal_pow] using h'
  rw [← ENNReal.ofReal_toReal h]
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_iff₀ (by positivity)).mpr
  calc _ ≤ ∑ j ∈ Finset.range J, C*((2:ℝ)^j*(ν {m | (2:ℕ)^j < m}).toReal) :=
          Finset.sum_le_sum (fun j hj => by simpa only [mul_assoc] using ht j (Finset.mem_range.mp hj))
       _ = C*(∑ j ∈ Finset.range J, (2:ℝ)^j*(ν {m | (2:ℕ)^j < m}).toReal) := by rw [Finset.mul_sum]
       _ ≤ C*(2*M) := mul_le_mul_of_nonneg_left hb hC.le
       _ = _ := by dsimp [M]; ring

/-- Quantitative all-dimensional lower bound. A sample size exponential in J
forces a harmonic sum of J terms in the mean mark at a uniformly selected label. -/
theorem finite_mean {d N J : ℕ} (hd : 2≤d) (hN : 0<N) (hfit : requiredSize d J ≤ N)
    (T : (Fin N → E d) → SimpleGraph (Fin N)) (H : (Fin N → E d) → Fin N → ℕ)
    (hm : ∀ i, Measurable (fun s => H s i))
    (hg : ∀ᵐ s ∂sample d N, EuclideanMST128602.MinTree s (T s) ∧
      ∀ i j, EuclideanMST128602.Delaunay s i j → (T s).dist i j ≤ H s i) :
    ENNReal.ofReal ((∑ j ∈ Finset.range J, 1/((j:ℝ)+1))/(2*rootTailConstant d)) ≤
      ∫⁻ m : ℕ, (m:ℝ≥0∞) ∂(rootLaw (sample d N) H) := by
  let : IsProbabilityMeasure (rootLaw (sample d N) H) := root_probability _ hN H hm
  exact finite_harmonic J (by dsimp [rootTailConstant]; positivity) fun j hj =>
    finite_tail hd hN j (fit_of_size hj.le hfit) T H hm hg


end
end EuclideanMST128602.Cube

namespace EuclideanMST128602.Cube
open TreeDetours128602 MeasureTheory Set Filter OMA.S_mo_128602
open scoped ENNReal

theorem fixed_mean {d N : ℕ} (hd : 2≤d) (hN : 0<N)
    (T : (Fin N→E d) → SimpleGraph (Fin N))
    (hm : ∀ i j, Measurable (fun s => (T s).dist i j))
    (hg : ∀ᵐ s ∂sample d N, MinTree s (T s)) (i : Fin N) (J : ℕ) (hfit : requiredSize d J ≤ N) :
    ENNReal.ofReal ((∑ j ∈ Finset.range J, 1/((j:ℝ)+1))/(2*rootTailConstant d)) ≤
      ∫⁻ s, (maxHops s (T s) i:ℝ≥0∞) ∂sample d N := by
  let : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  let : IsProbabilityMeasure (cubeLaw d 0 1) := law_prob d (by norm_num)
  have hnull (z : E d) (r : ℝ) : cubeLaw d 0 1 (Metric.sphere z r) = 0 := by
    apply ProbabilityTheory.cond_absolutelyContinuous
    exact Measure.addHaar_sphere volume z r
  have he := law_of_fixed_root (cubeLaw d 0 1) hnull T hm hg i
  have h := finite_mean hd hN hfit T (fun s => maxHops s (T s)) (measurable_hops T hm) (by
    filter_upwards [hg] with s hs
    exact ⟨hs, fun _ _ h => le_maxHops h⟩)
  change rootLaw (sample d N) _ = Measure.map _ (sample d N) at he
  rw [he, lintegral_map (measurable_of_countable _) (measurable_hops T hm i)] at h
  exact h

theorem uniform_growth (d : ℕ) (hd : 2≤d) (B : ℝ) : ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ (T : (Fin N→E d) → SimpleGraph (Fin N)),
    (∀ i j, Measurable (fun s => (T s).dist i j)) →
    (∀ᵐ s ∂sample d N, MinTree s (T s)) → ∀ i : Fin N,
    ENNReal.ofReal B ≤ ∫⁻ s, (maxHops s (T s) i:ℝ≥0∞) ∂sample d N := by
  have hc : 0 < 2*rootTailConstant d := by dsimp [rootTailConstant]; positivity
  obtain ⟨J,hJ⟩ := ((tendsto_atTop.1 Real.tendsto_sum_range_one_div_nat_succ_atTop)
    (B*(2*rootTailConstant d))).exists
  obtain ⟨K,hK⟩ := exists_nat_ge (requiredSize d J)
  refine ⟨K+1,fun N hN T hm hg i => ?_⟩
  exact (ENNReal.ofReal_le_ofReal ((le_div_iff₀ hc).mpr hJ)).trans
    (fixed_mean hd (by omega) T hm hg i J (hK.trans (by exact_mod_cast (show K≤N by omega))))

end EuclideanMST128602.Cube

open TreeDetours128602 EuclideanMST128602 EuclideanMST128602.Cube in
theorem OMA.solution : type_of% @OMA.S_mo_128602.main := by
  refine ⟨?_,?_,?_,uniform_growth,?_⟩
  · intro V s T hs ht a b hab
    exact line_adjacent s hs ht hab
  · intro d N hN
    let : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
    exact measurable_tree_exists
  · intro d N hd hN T hm hg i
    let : Nonempty (Fin N) := ⟨i⟩
    refine ⟨?_,fixed_mean hd hN T hm hg i⟩
    filter_upwards [hg] with s hs
    simpa using maxHops_lt_card s (T s) hs.1 i
  · intro Ω _ d hd μ _ s T H ν _ hlaws hg
    exact euclidean_poisson_detours d hd _ (unitBallVol_pos d) μ s T H ν hlaws hg
