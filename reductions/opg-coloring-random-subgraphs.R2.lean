import OMAStatements.S_opg_coloring_random_subgraphs
import Mathlib

/-!
# Order and degree reduction for Bukh's random-subgraph coloring question

The bad events can be indexed by connected vertex-minimal obstructions to a
fixed number of colors. Counting their spanning walks gives the conjectured
bound for polynomial maximum degree and quasipolynomial order in the chromatic
number. The two hypotheses cover high-degree hosts and the remaining large
hosts of low maximum degree.
-/

namespace OMA.R_opg_coloring_random_subgraphs_R2

/-! An estimate from vertex-minimal obstructions to a fixed number of colors. -/

section

open Finset SimpleGraph
open scoped Sym2
open S_opg_coloring_random_subgraphs

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Original edges whose two endpoints lie in a specified vertex set. -/
private noncomputable def inside (W : Finset V) : Finset (Sym2 V) := by
  classical
  exact G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ W

private lemma inside_subset (W : Finset V) : inside G W ⊆ G.edgeFinset :=
  Finset.filter_subset _ _

/-- A vertex-minimal induced obstruction to using at most `d` colors. -/
private def Critical (d : ℕ) (W : Finset V) : Prop :=
  ¬ (G.induce (W : Set V)).Colorable d ∧
  ∀ U ⊂ W, (G.induce (U : Set V)).Colorable d

private noncomputable def witnesses (d : ℕ) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter (Critical G d)

/-- The sum of the probabilities of erasing each critical induced subgraph. -/
private noncomputable def witnessMass (d : ℕ) : ℝ :=
  ∑ W ∈ witnesses G d, (1 : ℝ) / 2 ^ (inside G W).card

omit [DecidableEq V] [DecidableRel G.Adj] in
private lemma pick_witness (d : ℕ) (W : Finset V) (hW : ¬ (G.induce (W : Set V)).Colorable d) :
    ∃ U ∈ witnesses G d, U ⊆ W := by
  classical
  let F : Finset (Finset V) := W.powerset.filter fun U : Finset V =>
    ¬ (G.induce (U : Set V)).Colorable d
  have hF : F.Nonempty := ⟨W, by simp [F, hW]⟩
  obtain ⟨U, hU, hmin⟩ := Finset.exists_min_image F Finset.card hF
  have hU' : U ⊆ W ∧ ¬ (G.induce (U : Set V)).Colorable d := by simpa [F] using hU
  refine ⟨U, ?_, hU'.1⟩
  simp only [witnesses, mem_filter, mem_univ, true_and]
  refine ⟨hU'.2, ?_⟩
  intro T hT
  by_contra hcolor
  have hTF : T ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (hT.subset.trans hU'.1),hcolor⟩
  exact (not_le_of_gt (card_lt_card hT)) (hmin T hTF)

omit [Fintype V] in
private lemma avoided_num {E A : Finset (Sym2 V)} (hA : A ⊆ E) :
    (E.powerset.filter fun S => Disjoint S A).card = 2 ^ (E.card - A.card) := by
  classical
  have heq : (E.powerset.filter fun S => Disjoint S A) = (E \ A).powerset := by
    ext S
    simp only [mem_filter, mem_powerset]
    constructor
    · rintro ⟨hSE,hd⟩ e he
      exact mem_sdiff.mpr ⟨hSE he,fun h => Finset.disjoint_left.mp hd he h⟩
    · intro h
      exact ⟨fun e he => (mem_sdiff.mp (h he)).1,
        Finset.disjoint_left.mpr fun e he hA => (mem_sdiff.mp (h he)).2 hA⟩
  rw [heq, card_powerset, card_sdiff_of_subset hA]

private noncomputable def badOutcomes (d : ℕ) : Finset (Finset (Sym2 V)) := by
  classical
  exact (witnesses G d).biUnion fun W =>
    G.edgeFinset.powerset.filter fun S => Disjoint S (inside G W)

private lemma bad_subset (d : ℕ) : badOutcomes G d ⊆ G.edgeFinset.powerset := by
  classical
  intro S hS
  obtain ⟨_,_,h⟩ := mem_biUnion.mp hS
  exact (mem_filter.mp h).1

private lemma bad_normalized_le (d : ℕ) :
    ((badOutcomes G d).card : ℝ) / 2 ^ G.edgeFinset.card ≤ witnessMass G d := by
  classical
  have h := card_biUnion_le (s := witnesses G d) (t := fun W =>
    G.edgeFinset.powerset.filter fun S => Disjoint S (inside G W))
  change (badOutcomes G d).card ≤ ∑ W ∈ witnesses G d,
    (G.edgeFinset.powerset.filter fun S => Disjoint S (inside G W)).card at h
  have hcast : ((badOutcomes G d).card : ℝ) ≤ ∑ W ∈ witnesses G d,
    (((G.edgeFinset.powerset.filter fun S => Disjoint S (inside G W)).card : ℕ) : ℝ) := by
    exact_mod_cast h
  unfold witnessMass
  calc
    _ ≤ (∑ W ∈ witnesses G d,
        (((G.edgeFinset.powerset.filter fun S => Disjoint S (inside G W)).card : ℕ) : ℝ)) /
          2 ^ G.edgeFinset.card := by gcongr
    _ = _ := by
      rw [sum_div]
      apply sum_congr rfl
      intro W hW
      rw [avoided_num (inside_subset G W), Nat.cast_pow, Nat.cast_ofNat]
      have hw := card_le_card (inside_subset G W)
      have hp : (2 : ℝ) ^ G.edgeFinset.card =
          (2 : ℝ) ^ (G.edgeFinset.card - (inside G W).card) * 2 ^ (inside G W).card := by
        rw [← pow_add, Nat.sub_add_cancel hw]
      rw [hp]
      have hpos : (2 : ℝ) ^ (G.edgeFinset.card - (inside G W).card) ≠ 0 := by positivity
      field_simp

private lemma inside_disjoint_of_colorClass {S : Finset (Sym2 V)} {W : Finset V}
    (d : ℕ) (C : (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Coloring (Fin d))
    (i : Fin d) (hW : ∀ v ∈ W, C v = i) : Disjoint S (inside G W) := by
  classical
  rw [Finset.disjoint_left]
  intro e he he'
  have hmem : e ∈ G.edgeFinset ∧ ∀ v ∈ e, v ∈ W := mem_filter.mp he'
  obtain ⟨u,v,rfl⟩ : ∃ u v, e = s(u,v) := Sym2.ind (fun u v => ⟨u,v,rfl⟩) e
  have hu : u ∈ W := hmem.2 u (Sym2.mem_mk_left u v)
  have hv : v ∈ W := hmem.2 v (Sym2.mem_mk_right u v)
  have hG : G.Adj u v := by simpa using hmem.1
  have hS : (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Adj u v :=
    (SimpleGraph.fromEdgeSet_adj _).2 ⟨he,G.ne_of_adj hG⟩
  exact C.valid hS ((hW u hu).trans (hW v hv).symm)

private lemma colorable_from_good {d : ℕ} (hd : d ≠ 0) {S : Finset (Sym2 V)} (hS : S ∈ G.edgeFinset.powerset)
    (hgood : S ∉ badOutcomes G d) :
    G.Colorable ((SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).chromaticNumber.toNat * d) := by
  classical
  let H := SimpleGraph.fromEdgeSet (S : Set (Sym2 V))
  let q := H.chromaticNumber.toNat
  obtain ⟨C⟩ : H.Colorable q := H.colorable_chromaticNumber_of_fintype
  let classes (i : Fin q) := Finset.univ.filter fun v : V => C v = i
  have hcolor : ∀ i : Fin q, (G.induce (classes i : Set V)).Colorable d := by
    intro i
    by_contra hn
    obtain ⟨U,hU,hu⟩ := pick_witness G d (classes i) hn
    have hd := inside_disjoint_of_colorClass G q C i (fun v hv => (mem_filter.mp (hu hv)).2)
    apply hgood
    apply mem_biUnion.mpr
    exact ⟨U,hU,mem_filter.mpr ⟨hS,hd⟩⟩
  let localColor (i : Fin q) : (G.induce (classes i : Set V)).Coloring (Fin d) := (hcolor i).some
  let colorAt (i : Fin q) (v : V) : Fin d :=
    if hv : v ∈ classes i then localColor i ⟨v,hv⟩ else ⟨0,Nat.pos_of_ne_zero hd⟩
  let f (v : V) : Fin q × Fin d := (C v, colorAt (C v) v)
  have hf : ∀ {u v}, G.Adj u v → f u ≠ f v := by
    intro u v h heq
    have hCv : C u = C v := congrArg Prod.fst heq
    have hev := congrArg Prod.snd heq
    have hl := (localColor (C v)).valid (show
      (G.induce (classes (C v) : Set V)).Adj
          ⟨u,by simp [classes,hCv]⟩ ⟨v,by simp [classes]⟩ from h)
    apply hl
    have hev' : colorAt (C v) u = colorAt (C v) v := by simpa only [f, hCv] using hev
    have hu : u ∈ classes (C v) := by simp [classes,hCv]
    have hv : v ∈ classes (C v) := by simp [classes]
    simpa [colorAt, hu, hv] using hev'
  simpa only [Fintype.card_prod, Fintype.card_fin] using (Coloring.mk f hf).colorable

omit [Fintype V] [DecidableEq V] in
private lemma chrom_nat_bound (J : SimpleGraph V) {d : ℕ} (h : J.Colorable d) :
    J.chromaticNumber.toNat ≤ d := by
  have hf : J.chromaticNumber ≠ ⊤ := ne_top_of_le_ne_top (by simp : (d : ENat) ≠ ⊤)
    h.chromaticNumber_le
  exact_mod_cast (ENat.natCast_toNat hf).symm ▸ h.chromaticNumber_le

private theorem witness_mass_bound (d : ℕ) (hd : d ≠ 0) :
    (G.chromaticNumber.toNat : ℝ) / d * (1 - witnessMass G d) ≤
      expectedChromaticHalf G := by
  classical
  let F := G.edgeFinset.powerset
  let B := badOutcomes G d
  let K := F \ B
  let value (S : Finset (Sym2 V)) : ℝ :=
    ((SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).chromaticNumber.toNat : ℝ)
  let a := (G.chromaticNumber.toNat : ℝ) / d
  let denom := (2 : ℝ) ^ G.edgeFinset.card
  have hb : B ⊆ F := bad_subset G d
  have hk : K ⊆ F := Finset.sdiff_subset
  have hval (S : Finset (Sym2 V)) (hS : S ∈ K) : a ≤ value S := by
    have hs := mem_sdiff.mp hS
    have hchrom := chrom_nat_bound G (colorable_from_good G hd hs.1 hs.2)
    have hd' : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd
    apply (div_le_iff₀ hd').mpr
    change (G.chromaticNumber.toNat : ℝ) ≤
      ((fromEdgeSet (S : Set (Sym2 V))).chromaticNumber.toNat : ℝ) * (d : ℝ)
    exact_mod_cast hchrom
  have hsum : a * K.card ≤ ∑ S ∈ F, value S := calc
    _ = ∑ S ∈ K, a := by simp [mul_comm]
    _ ≤ ∑ S ∈ K, value S := sum_le_sum hval
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hk (fun _ _ _ => by simp [value])
  have hden : (F.card : ℝ) = denom := by simp [F,denom]
  have hcard : (K.card : ℝ) = denom - B.card := by
    have hb' := card_le_card hb
    simp only [K, card_sdiff_of_subset hb, Nat.cast_sub hb', hden]
  have hmass := bad_normalized_le G d
  have hpos : 0 < denom := by positivity
  have ha : 0 ≤ a := by positivity
  have hgood : 1 - witnessMass G d ≤ (K.card : ℝ) / denom := by
    rw [hcard, sub_div, div_self hpos.ne']
    linarith
  calc
    _ ≤ a * ((K.card : ℝ) / denom) := mul_le_mul_of_nonneg_left hgood ha
    _ = a * K.card / denom := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hsum hpos.le


end

section

open Finset SimpleGraph
open scoped Sym2

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma witness_card_gt {d : ℕ} {W : Finset V} (h : Critical G d W) : d < W.card := by
  apply lt_of_not_ge
  intro hc
  exact h.1 ((G.induce (W : Set V)).colorable_of_fintype.mono (by simpa using hc))

omit [Fintype V] in
private lemma witness_degree_ge {d : ℕ} {W : Finset V} (h : Critical G d W)
    (v : (W : Set V)) : d ≤ (G.induce (W : Set V)).degree v := by
  classical
  by_contra! hv
  let J := G.induce (W : Set V)
  obtain ⟨C⟩ := h.2 (W.erase v.val) (Finset.erase_ssubset v.property)
  let other (u : (W : Set V)) (hu : u ≠ v) : ((W.erase v.val : Finset V) : Set V) :=
    ⟨u.val, mem_erase.mpr ⟨fun e => hu (Subtype.ext e), u.property⟩⟩
  let g (u : (W : Set V)) : Fin d :=
    if hu : u = v then ⟨0, by omega⟩ else C (other u hu)
  let S := (J.neighborFinset v).image g
  have hS : S.card < d := ((Finset.card_image_le).trans_eq (J.card_neighborFinset_eq_degree v)).trans_lt hv
  obtain ⟨c, hc⟩ : ∃ c : Fin d, c ∉ S := by
    by_contra! he
    have he' := Finset.eq_univ_of_forall he
    simp [he'] at hS
  let f (u : (W : Set V)) := if u = v then c else g u
  have hneq (u : (W : Set V)) (hvu : J.Adj v u) : c ≠ g u := by
    intro e
    apply hc
    exact mem_image.mpr ⟨u, (J.mem_neighborFinset v u).mpr hvu, e.symm⟩
  apply h.1
  refine ⟨Coloring.mk f ?_⟩
  intro x y hxy
  change J.Adj x y at hxy
  by_cases hx : x = v
  · subst x
    have hy := hxy.ne.symm
    simpa [f, hy] using hneq y hxy
  · by_cases hy : y = v
    · subst y
      simpa [f, hx] using (hneq x hxy.symm).symm
    · simpa [f, g, hx, hy] using C.valid (v := other x hx) (w := other y hy) hxy

omit [Fintype V] [DecidableRel G.Adj] in
private lemma witness_connected {d : ℕ} {W : Finset V} (h : Critical G d W) :
    (G.induce (W : Set V)).Connected := by
  classical
  let J := G.induce (W : Set V)
  obtain ⟨c, hc⟩ : ∃ c : J.ConnectedComponent, ¬ c.toSimpleGraph.Colorable d := by
    by_contra! hall
    exact h.1 (SimpleGraph.colorable_iff_forall_connectedComponent.mpr hall)
  let U := W.filter fun x => ∃ hx : x ∈ W, (⟨x,hx⟩ : (W : Set V)) ∈ c.supp
  have hUW : U ⊆ W := filter_subset _ _
  have he : U = W := by
    by_contra hne
    obtain ⟨C⟩ := h.2 U (Finset.ssubset_iff_subset_ne.mpr ⟨hUW, hne⟩)
    let i (x : c.supp) : (U : Set V) :=
      ⟨x.val.val, mem_filter.mpr ⟨x.val.property, x.val.property, x.property⟩⟩
    exact hc ⟨Coloring.mk (C ∘ i) fun {x y} he => C.valid (v := i x) (w := i y) he⟩
  have ha (v : (W : Set V)) : v ∈ c.supp := by
    have hm : v.val ∈ U := by rw [he]; exact v.property
    obtain ⟨_,hv⟩ := (mem_filter.mp hm).2
    exact hv
  obtain ⟨v, hv⟩ := c.nonempty_supp
  exact { preconnected := fun x y => c.reachable_of_mem_supp (ha x) (ha y), nonempty := ⟨v⟩ }

private lemma witness_edge_ge {r : ℕ} {W : Finset V} (h : Critical G (2*r) W) :
    r * W.card ≤ (inside G W).card := by
  classical
  let J := G.induce (W : Set V)
  have hc : (inside G W).card = J.edgeFinset.card := by
    simpa [inside, Finset.subset_iff, Sym2.mem_toFinset] using
      G.card_filter_edgeFinset_toFinset_subset W
  have hsum : (∑ _ : (W : Set V), 2 * r) ≤ ∑ v, J.degree v :=
    sum_le_sum fun v _ => witness_degree_ge G h v
  rw [J.sum_degrees_eq_twice_card_edges, ← hc] at hsum
  have hcard : Fintype.card (W : Set V) = W.card := by simp
  simp only [sum_const, card_univ, hcard, nsmul_eq_mul, Nat.cast_id] at hsum
  rwa [Nat.mul_comm W.card, Nat.mul_assoc, Nat.mul_le_mul_left_iff (by decide : 0 < 2)] at hsum

end

/-! Counting connected induced vertex sets by the supports of short closed walks. -/

section

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

omit [Fintype V] in
private lemma exits {a b : V} (p : G.Walk a b) {S : Finset V} (ha : a ∈ S) (hb : b ∉ S) :
    ∃ u ∈ S, ∃ v ∉ S, G.Adj u v := by
  induction p with
  | nil => contradiction
  | @cons a x b he p ih =>
    by_cases hx : x ∈ S
    · exact ih hx hb
    · exact ⟨a,ha,x,hx,he⟩

omit [Fintype V] in
private lemma add_spur {a b x y : V} (p : G.Walk a b) (hx : x ∈ p.support) (hxy : G.Adj x y) :
    ∃ q : G.Walk a b, q.support.toFinset = insert y p.support.toFinset ∧ q.length = p.length + 2 := by
  induction p with
  | @nil a =>
    have he : x = a := by simpa using hx
    subst x
    exact ⟨.cons hxy (.cons hxy.symm .nil), by
      simp [Walk.support_cons], rfl⟩
  | @cons a c b he p ih =>
    by_cases hxa : x = a
    · subst x
      refine ⟨.cons hxy (.cons hxy.symm (.cons he p)), ?_, by simp⟩
      ext v
      simp only [Walk.support_cons, List.toFinset_cons, mem_insert]
      tauto
    · have hxt : x ∈ p.support := by simpa [Walk.support_cons, hxa] using hx
      obtain ⟨q,hq,hn⟩ := ih hxt
      refine ⟨.cons he q, ?_, by simp [hn]⟩
      rw [Walk.support_cons, Walk.support_cons, List.toFinset_cons, List.toFinset_cons, hq, insert_comm]

private lemma closed_spanning_walk (hG : G.Connected) (a : V) :
    ∃ p : G.Walk a a, p.support.toFinset = Finset.univ ∧
      p.length = 2 * (Fintype.card V - 1) := by
  classical
  have hs (k : ℕ) (hk : k < Fintype.card V) :
      ∃ p : G.Walk a a, p.support.toFinset.card = k + 1 ∧ p.length = 2*k := by
    induction k with
    | zero => exact ⟨.nil,by simp,by simp⟩
    | succ k ih =>
      obtain ⟨p,hp,hL⟩ := ih (by omega)
      have hcard : p.support.toFinset.card < Fintype.card V := by omega
      have hproper : p.support.toFinset ≠ Finset.univ := by
        intro he
        rw [he,card_univ] at hcard
        exact (lt_irrefl _ hcard)
      obtain ⟨v,hn⟩ : ∃ v, v ∉ p.support.toFinset := by
        by_contra! h
        exact hproper (Finset.eq_univ_of_forall h)
      obtain ⟨w⟩ := hG.preconnected a v
      obtain ⟨x,hx,y,hy,hxy⟩ := exits w (by simp) hn
      obtain ⟨q,hq,hl⟩ := add_spur p (List.mem_toFinset.mp hx) hxy
      exact ⟨q,by rw [hq,card_insert_of_notMem hy,hp], by rw [hl,hL]; omega⟩
  have : Nonempty V := ⟨a⟩
  have hn := Fintype.card_pos (α := V)
  obtain ⟨p,hp,hL⟩ := hs (Fintype.card V-1) (by omega)
  refine ⟨p, ?_, hL⟩
  exact eq_univ_of_card _ (hp.trans (Nat.sub_add_cancel hn))

omit [Fintype V] in
private theorem support_of_connected_set (W : Finset V) (hW : (G.induce (W : Set V)).Connected) :
    ∃ a : V, ∃ p : G.Walk a a,
      p.support.toFinset = W ∧ p.length = 2 * (W.card-1) := by
  classical
  obtain ⟨a⟩ := hW.nonempty
  obtain ⟨p,hp,hl⟩ := closed_spanning_walk hW a
  let e := Embedding.induce (G := G) (W : Set V)
  refine ⟨e.toHom a,p.map e.toHom,?_, ?_⟩
  · ext x
    rw [List.mem_toFinset, show (p.map e.toHom).support = p.support.map e.toHom from p.support_map e.toHom, List.mem_map]
    constructor
    · rintro ⟨y,_,rfl⟩
      exact y.property
    · intro hx
      refine ⟨⟨x,hx⟩,?_,rfl⟩
      rw [← List.mem_toFinset, hp]
      exact mem_univ _
  · exact (p.length_map e.toHom).trans (hl.trans (by simp))

variable (G) [DecidableRel G.Adj]

private lemma closed_walk_card_le (D : ℕ) (hD : ∀ v, G.degree v ≤ D) (l : ℕ) (a b : V) :
    (G.finsetWalkLength l a b).card ≤ D ^ l := by
  classical
  induction l generalizing a b with
  | zero =>
    by_cases hab : a = b
    · subst b
      simp [finsetWalkLength]
    · simp [finsetWalkLength,hab]
  | succ l ih =>
    rw [finsetWalkLength]
    apply (card_biUnion_le).trans
    calc
      _ ≤ ∑ _ : G.neighborSet a, D^l := by
        apply sum_le_sum
        intro w _
        rw [card_map]
        exact ih w b
      _ ≤ D^(l+1) := by
        rw [sum_const, card_univ, smul_eq_mul, pow_succ, mul_comm]
        exact Nat.mul_le_mul_left _ (by simpa only [card_neighborSet_eq_degree] using hD a)

private theorem connected_sets_card_le (D r : ℕ) (hD : ∀ v, G.degree v ≤ D) (W : Finset (Finset V))
    (hW : ∀ A ∈ W, A.card = r ∧ (G.induce (A : Set V)).Connected) :
    W.card ≤ Fintype.card V * D ^ (2 * (r-1)) := by
  classical
  let l := 2*(r-1)
  let Walks := Σ a : V, {p : G.Walk a a // p.length = l}
  have h (A : W) : ∃ p : Walks, p.2.val.support.toFinset = A.val := by
    obtain ⟨hc,hconn⟩ := hW _ A.property
    obtain ⟨a,p,hs,hl⟩ := support_of_connected_set A.val hconn
    exact ⟨⟨a,p,by simpa [l,hc] using hl⟩,hs⟩
  choose code hcode using h
  have hinj : Function.Injective code := by
    intro A B hab
    apply Subtype.ext
    calc
      A.val = (code A).2.val.support.toFinset := (hcode A).symm
      _ = (code B).2.val.support.toFinset := congrArg (fun p => p.2.val.support.toFinset) hab
      _ = B.val := hcode B
  have hcount := Fintype.card_le_of_injective code hinj
  change Fintype.card W ≤ Fintype.card (Σ a : V, {p : G.Walk a a // p.length = l}) at hcount
  rw [Fintype.card_coe, Fintype.card_sigma] at hcount
  exact hcount.trans (by
    calc
      _ ≤ ∑ _ : V, D^l := by
        apply sum_le_sum
        intro a _
        change Fintype.card (↥{p : G.Walk a a | p.length = l}) ≤ _
        rw [card_set_walk_length_eq]
        exact closed_walk_card_le G D hD l a a
      _ = _ := by simp [l])


end

section

open Finset SimpleGraph S_opg_coloring_random_subgraphs

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma geometric_bound (n : ℕ) :
    (∑ j ∈ range n, (4 : ℝ)⁻¹ ^ (j+1)) ≤ 1/3 := by
  have eqn : (∑ j ∈ range n, (4 : ℝ)⁻¹ ^ (j+1)) = (1 - (4 : ℝ)⁻¹ ^ n) / 3 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, pow_succ' _ n]
      norm_num
      ring
  rw [eqn]
  have h : 0 ≤ (4 : ℝ)⁻¹ ^ n := by positivity
  linarith

/-- A bound with a quadratic tradeoff in the constraint on graph order. -/
private theorem order_degree_bound (r a D : ℕ) (hr : 0 < r) (hD0 : 0 < D)
    (hdeg : ∀ v, G.degree v ≤ D) (hd : D^2 * 2^(a+2) ≤ 2^r)
    (hn : Fintype.card V ≤ 2^(a*(2*r+1))) :
    (G.chromaticNumber.toNat : ℝ) / (4*r) ≤ expectedChromaticHalf G := by
  classical
  let W := witnesses G (2*r)
  let n := Fintype.card V
  let group (j : ℕ) := W.filter fun U => U.card - 1 = j
  have hmem (U : Finset V) (hU : U ∈ W) : Critical G (2*r) U := by
    simpa [W,witnesses] using hU
  have hf (U : Finset V) (_ : U ∈ W) : U.card-1 ∈ range n := by
    have hu := witness_card_gt G (hmem U ‹U ∈ W›)
    have hu' := card_le_univ U
    exact mem_range.mpr (by dsimp [n]; omega)
  have hblock (j : ℕ) :
      (∑ U ∈ group j, (1 : ℝ) / 2 ^ (inside G U).card) ≤ (4 : ℝ)⁻¹ ^ (j+1) := by
    let s := j + 1
    have hU (U : Finset V) (hu : U ∈ group j) :
        Critical G (2*r) U ∧ U.card = s := by
      have hh := mem_filter.mp hu
      have hk := hmem U hh.1
      have hcard := witness_card_gt G hk
      exact ⟨hk, by dsimp [s]; omega⟩
    by_cases he : (group j).Nonempty
    · obtain ⟨U, hUj⟩ := he
      have hs : 2*r+1 ≤ s := by
        have hc := witness_card_gt G (hU U hUj).1
        rw [(hU U hUj).2] at hc
        omega
      have hc := connected_sets_card_le G D s hdeg (group j)
        (fun U hu => ⟨(hU U hu).2, witness_connected G (hU U hu).1⟩)
      have hc' : (group j).card ≤ n * D^(2*s) :=
        hc.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hD0 (by omega)))
      have hn' : n ≤ 2^(a*s) :=
        hn.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hs))
      have hcount : (group j).card * 4^s ≤ 2^(r*s) := by
        calc
          _ ≤ (2^(a*s) * D^(2*s)) * 4^s :=
            Nat.mul_le_mul_right _ (hc'.trans (Nat.mul_le_mul_right _ hn'))
          _ = (D^2 * 2^(a+2))^s := by
            rw [pow_mul (2 : ℕ) a s, pow_mul D 2 s, pow_add (2 : ℕ) a 2]
            simp only [mul_pow, show (2 : ℕ)^2 = 4 by decide]
            ac_rfl
          _ ≤ (2^r)^s := Nat.pow_le_pow_left hd _
          _ = _ := by rw [pow_mul]
      calc
        _ ≤ ∑ _ ∈ group j, (1 : ℝ) / 2 ^ (r*s) := by
          apply sum_le_sum
          intro T hT
          apply one_div_le_one_div_of_le (by positivity)
          have hm := witness_edge_ge G (hU T hT).1
          rw [(hU T hT).2] at hm
          exact pow_le_pow_right₀ (by norm_num) hm
        _ ≤ _ := by
          simp only [sum_const, nsmul_eq_mul, mul_one_div, inv_pow]
          rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          simp only [one_mul]
          exact_mod_cast hcount
    · simp [Finset.not_nonempty_iff_eq_empty.mp he]
  have hmass : witnessMass G (2*r) ≤ 1/3 := by
    unfold witnessMass
    rw [← Finset.sum_fiberwise_of_maps_to hf]
    exact (Finset.sum_le_sum fun j _ => hblock j).trans (geometric_bound n)
  have h := witness_mass_bound G (2*r) (by omega)
  apply le_trans _ h
  norm_cast at *
  have hnonn : 0 ≤ (G.chromaticNumber.toNat : ℝ) / (2*r) := by positivity
  have hp := mul_le_mul_of_nonneg_left (show (1 : ℝ)/2 ≤ 1 - witnessMass G (2*r) by linarith) hnonn
  convert hp using 1 <;> push_cast <;> ring


end

section

open SimpleGraph S_opg_coloring_random_subgraphs

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The desired logarithmic loss holds uniformly in each fixed polynomial-degree and
quasipolynomial-order regime. -/
private theorem quasipolynomial_bound (b q : ℕ) (hχ : 2 ≤ G.chromaticNumber.toNat)
    (hdeg : ∀ v, G.degree v ≤ G.chromaticNumber.toNat ^ b)
    (hn : Fintype.card V ≤ 2 ^ (q * (Nat.log 2 G.chromaticNumber.toNat)^2)) :
    (Real.log 2 / (8 * (4*b+q+2 : ℕ))) *
      (G.chromaticNumber.toNat : ℝ) / Real.log G.chromaticNumber.toNat <
      expectedChromaticHalf G := by
  let x := G.chromaticNumber.toNat
  let k := Nat.log 2 x
  let m := 4*b+q+2
  let a := q*k
  let r := m*k
  have hk : 0 < k := Nat.log_pos (by decide) hχ
  have hx : 0 < x := by dsimp [x]; omega
  have hm : 0 < m := by dsimp [m]; omega
  have hr : 0 < r := Nat.mul_pos hm hk
  have hxp : x ≤ 2^(2*k) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) x).le.trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hd : (x^b)^2 * 2^(a+2) ≤ 2^r := by
    calc
      _ ≤ ((2^(2*k))^b)^2 * 2^(a+2) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.pow_le_pow_left hxp _) _)
      _ = 2^(4*b*k+a+2) := by rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by
        have h := Nat.mul_le_mul_left 2 hk
        dsimp [r,m,a]
        rw [Nat.add_mul, Nat.add_mul]
        omega)
  have hkn : k ≤ 2*r+1 := by
    have h := Nat.mul_le_mul_right k hm
    change 1*k ≤ r at h
    omega
  have hn' : Fintype.card V ≤ 2^(a*(2*r+1)) := hn.trans (Nat.pow_le_pow_right (by decide) (by
    change q*k^2 ≤ q*k*(2*r+1)
    rw [pow_two, ← mul_assoc]
    exact Nat.mul_le_mul_left _ hkn))
  have hb := order_degree_bound G r a (x^b) hr (pow_pos hx _) hdeg hd hn'
  have hbase : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hklog : (k : ℝ) * Real.log 2 ≤ Real.log (x : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 hx.ne')
  have hlog : 0 < Real.log (x : ℝ) := (mul_pos (by exact_mod_cast hk) hbase).trans_le hklog
  have hstrict : (Real.log 2 / (8 * (m : ℝ))) * (x : ℝ) / Real.log (x : ℝ) <
      (x : ℝ) / (4 * (r : ℝ)) := by
    have hxm : 0 < (x : ℝ) := by exact_mod_cast hx
    have hmr : 0 < (m : ℝ) := by exact_mod_cast hm
    have hrr : 0 < (r : ℝ) := by exact_mod_cast hr
    rw [div_lt_div_iff₀ hlog (by positivity)]
    simp only [div_mul_eq_mul_div]
    rw [div_lt_iff₀ (by positivity : 0 < 8 * (m : ℝ))]
    have hrew : (r : ℝ) = (m : ℝ) * k := by dsimp [r]; push_cast; rfl
    rw [hrew]
    have hpos := mul_pos (mul_pos hxm hmr) hlog
    have hscaled := mul_le_mul_of_nonneg_left hklog (show 0 ≤ (x : ℝ) * m by positivity)
    nlinarith only [hscaled, hpos]
  exact hstrict.trans_le hb


end

open SimpleGraph S_opg_coloring_random_subgraphs

/-- Hosts having a vertex whose degree exceeds the square of the chromatic number. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], 2 ≤ G.chromaticNumber →
    (∃ v, G.chromaticNumber.toNat ^ 2 < G.degree v) →
      c * (G.chromaticNumber.toNat : ℝ) / Real.log (G.chromaticNumber.toNat : ℝ) <
        expectedChromaticHalf G

/-- The low-degree case with more than (2^{\lfloor\log_2 \chi\rfloor^2}) vertices. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], 2 ≤ G.chromaticNumber →
    (∀ v, G.degree v ≤ G.chromaticNumber.toNat ^ 2) →
    2 ^ (Nat.log 2 G.chromaticNumber.toNat)^2 < Fintype.card V →
      c * (G.chromaticNumber.toNat : ℝ) / Real.log (G.chromaticNumber.toNat : ℝ) <
        expectedChromaticHalf G

theorem main : H1 → H2 → type_of% @OMA.S_opg_coloring_random_subgraphs.main := by
  classical
  rintro ⟨c₁, hc₁, HlargeDegree⟩ ⟨c₂, hc₂, HlargeOrder⟩
  let c₀ := Real.log 2 / (8 * (4*2+1+2 : ℕ))
  have hc₀ : 0 < c₀ := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  let c := min c₀ (min c₁ c₂)
  refine ⟨c, lt_min hc₀ (lt_min hc₁ hc₂), ?_⟩
  intro V _ _ G _ hchi
  have hχfin : G.chromaticNumber ≠ ⊤ := (G.chromaticNumber_le_card).trans_lt (by simp) |>.ne
  have hχ : 2 ≤ G.chromaticNumber.toNat := by
    apply ENat.natCast_le_natCast.mp
    rw [ENat.natCast_toNat hχfin]
    exact hchi
  have hχR : (1 : ℝ) < G.chromaticNumber.toNat := by exact_mod_cast (show 1 < _ from hχ)
  have smaller (d : ℝ) (hd : c ≤ d) :
      c * (G.chromaticNumber.toNat : ℝ) / Real.log (G.chromaticNumber.toNat : ℝ) ≤
      d * (G.chromaticNumber.toNat : ℝ) / Real.log (G.chromaticNumber.toNat : ℝ) := by
    gcongr
  by_cases hdeg : ∀ v, G.degree v ≤ G.chromaticNumber.toNat ^ 2
  · by_cases hn : Fintype.card V ≤ 2^(Nat.log 2 G.chromaticNumber.toNat)^2
    · exact (smaller c₀ (min_le_left _ _)).trans_lt (quasipolynomial_bound G 2 1 hχ hdeg (by simpa using hn))
    · exact (smaller c₂ ((min_le_right _ _).trans (min_le_right _ _))).trans_lt
        (HlargeOrder V G hchi hdeg (lt_of_not_ge hn))
  · push Not at hdeg
    exact (smaller c₁ ((min_le_right _ _).trans (min_le_left _ _))).trans_lt
      (HlargeDegree V G hchi hdeg)

end OMA.R_opg_coloring_random_subgraphs_R2
