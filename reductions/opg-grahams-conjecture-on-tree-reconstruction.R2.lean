import OMAStatements.S_opg_grahams_conjecture_on_tree_reconstruction

/-!
# Four Graham orders recognize double stars
Credit: @Deldor14. Source: Open Problem Garden, Graham's tree reconstruction problem.

Write x(v)=deg(v)-1, S=sum x, Q=sum x². The orders of the first four
iterates (including the original tree) give S, Q and
R=sum x³ + 2 sum_{uv in E} x(u)x(v).
A nonnegative polynomial in these data detects the presence of three
internal vertices. We prove sharpness locally by isolating one internal
neighbor, and use the equality case to reconstruct the tree.
-/
namespace OMA.R_opg_grahams_conjecture_on_tree_reconstruction_R2
open OMA.S_opg_grahams_conjecture_on_tree_reconstruction SimpleGraph Finset
open scoped Classical
section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem lineDeg {u v : V} (h : G.Adj u v) :
    (G.lineGraph.degree ⟨s(u,v),h⟩ : ℤ) =
      ((G.degree u : ℤ)-1) + ((G.degree v : ℤ)-1) := by
  let e : G.edgeSet := ⟨s(u,v),h⟩
  let T := G.lineGraph.neighborFinset e
  have ht : (T.image Subtype.val) = (G.incidenceFinset u ∪ G.incidenceFinset v).erase s(u,v) := by
    ext z
    rw [mem_image,mem_erase,mem_union,G.incidenceFinset_eq_filter,G.incidenceFinset_eq_filter,
      mem_filter,mem_filter,mem_edgeFinset]
    constructor
    · rintro ⟨w,hw,rfl⟩
      obtain ⟨ne,t,ht,htw⟩ := lineGraph_adj_iff_exists.mp ((G.lineGraph.mem_neighborFinset e w).mp hw)
      refine ⟨fun eq => ne (Subtype.ext eq.symm),?_⟩
      rcases Sym2.mem_iff.mp ht with rfl|rfl
      · exact Or.inl ⟨w.property,htw⟩
      · exact Or.inr ⟨w.property,htw⟩
    · rintro ⟨ne,⟨he,hu⟩|⟨he,hv⟩⟩
      · exact ⟨⟨z,he⟩,(G.lineGraph.mem_neighborFinset _ _).mpr
          (lineGraph_adj_iff_exists.mpr ⟨fun t => ne (congrArg Subtype.val t.symm),
            u,Sym2.mem_iff.mpr (.inl rfl),hu⟩),rfl⟩
      · exact ⟨⟨z,he⟩,(G.lineGraph.mem_neighborFinset _ _).mpr
          (lineGraph_adj_iff_exists.mpr ⟨fun t => ne (congrArg Subtype.val t.symm),
            v,Sym2.mem_iff.mpr (.inr rfl),hv⟩),rfl⟩
  have hi : G.incidenceFinset u ∩ G.incidenceFinset v = {s(u,v)} := by
    ext z
    rw [mem_inter,mem_singleton,G.incidenceFinset_eq_filter,G.incidenceFinset_eq_filter,
      mem_filter,mem_filter,mem_edgeFinset]
    exact ⟨fun hh => (Sym2.mem_and_mem_iff h.ne).mp ⟨hh.1.2,hh.2.2⟩,
      by rintro rfl; exact ⟨⟨h,Sym2.mem_iff.mpr (.inl rfl)⟩,⟨h,Sym2.mem_iff.mpr (.inr rfl)⟩⟩⟩
  have hc := card_union_add_card_inter (G.incidenceFinset u) (G.incidenceFinset v)
  rw [hi,card_singleton,G.card_incidenceFinset_eq_degree,G.card_incidenceFinset_eq_degree] at hc
  have hm : s(u,v) ∈ G.incidenceFinset u ∪ G.incidenceFinset v :=
    mem_union_left _ ((G.mem_incidenceFinset _ _).mpr ((G.mem_incidenceSet _ _).mpr h))
  have eq := congrArg Finset.card ht
  rw [card_image_of_injective _ Subtype.val_injective,card_erase_of_mem hm] at eq
  change (T.card : ℤ) = _
  have := card_pos.mpr ⟨_,hm⟩
  omega

private theorem edgeSum (g : G.edgeSet → ℤ) (f : V → V → ℤ)
    (h : ∀ u v (a : G.Adj u v), g ⟨s(u,v),a⟩ = f u v + f v u) :
    ∑ e, g e = ∑ u, ∑ v ∈ G.neighborFinset u, f u v := by
  let p := fun d : G.Dart => f d.fst d.snd
  let q := fun d : G.Dart => (⟨d.edge,d.edge_mem⟩ : G.edgeSet)
  trans ∑ d, p d
  · rw [← sum_fiberwise univ q p]
    apply sum_congr rfl
    rintro ⟨⟨u,v⟩,ha⟩ _
    let d : G.Dart := ⟨(u,v),ha⟩
    have hh : univ.filter (fun t => q t = q d) = {d,d.symm} := by
      simpa only [q,Subtype.mk.injEq] using d.edge_fiber
    change g ⟨s(u,v),ha⟩ = ∑ t ∈ univ.filter (fun t => q t = q d), p t
    rw [hh,sum_pair d.symm_ne.symm]
    exact h u v ha
  · rw [← sum_fiberwise univ (fun d : G.Dart => d.fst) p]
    apply sum_congr rfl
    intro u _
    rw [G.dart_fst_fiber,sum_image (G.dartOfNeighborSet_injective u).injOn,
      sum_subtype (G.neighborFinset u) (fun v => G.mem_neighborFinset u v)]
    rfl

omit [DecidableEq V] in
private theorem handshake :
    (∑ u, (G.degree u : ℤ)) = 2 * (Nat.card G.edgeSet : ℤ) := by
  rw [Nat.card_eq_fintype_card,card_edgeSet]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

private theorem two :
    2 * (Nat.card G.lineGraph.edgeSet : ℤ) =
      ∑ u, (G.degree u : ℤ) * (G.degree u - 1 : ℤ) := by
  rw [← handshake G.lineGraph]
  rw [edgeSum G _ (fun u _ => (G.degree u : ℤ)-1) (fun _ _ h => lineDeg G h)]
  simp only [sum_const,card_neighborFinset_eq_degree,nsmul_eq_mul]

private theorem moments :
    let x := fun v => (G.degree v : ℤ) - 1
    let A := fun u => ∑ v ∈ G.neighborFinset u, x v
    (∑ v, x v) = 2 * (lineSeq ⟨V,G⟩ 1 : ℤ) - lineSeq ⟨V,G⟩ 0 ∧
    (∑ v, x v ^ 2) = 2 * (lineSeq ⟨V,G⟩ 2 : ℤ) - (∑ v, x v) ∧
    (∑ v, (x v ^ 3 + x v * A v)) = 2 * (lineSeq ⟨V,G⟩ 3 : ℤ) + (∑ v, x v) := by
  intro x A
  refine ⟨?_,?_,?_⟩
  · change _ = 2 * (Nat.card G.edgeSet : ℤ) - Nat.card V
    simp only [x,sum_sub_distrib,handshake,sum_const,card_univ,nsmul_eq_mul,mul_one,
      Nat.card_eq_fintype_card]
  · change _ = 2 * (Nat.card G.lineGraph.edgeSet : ℤ) - _
    rw [two G,← sum_sub_distrib]
    apply sum_congr rfl
    intro u _
    unfold x
    ring
  · change _ = 2 * (Nat.card G.lineGraph.lineGraph.edgeSet : ℤ) + _
    have ht (u v) (a : G.Adj u v) :
        (G.lineGraph.degree ⟨s(u,v),a⟩ : ℤ) * (G.lineGraph.degree ⟨s(u,v),a⟩ - 1 : ℤ) =
          x u * (x u + x v - 1) + x v * (x v + x u - 1) := by
      rw [lineDeg G a]; unfold x; ring
    rw [two G.lineGraph,edgeSum G _ (fun u v => x u * (x u + x v - 1)) ht,← sum_add_distrib]
    apply sum_congr rfl
    intro u _
    rw [← mul_sum,sum_sub_distrib,sum_add_distrib]
    simp only [sum_const,card_neighborFinset_eq_degree,nsmul_eq_mul,A,x]
    ring
end

section
variable {V : Type} (G : SimpleGraph V)

private theorem propagate (hc : G.Connected) (P : V → Prop) (u : V) (hu : P u)
    (step : ∀ a b, P a → G.Adj a b → P b) (v) : P v := by
  have t := (reachable_iff_reflTransGen u v).mp (hc.preconnected u v)
  induction t with
  | refl => exact hu
  | tail _ h ih => exact step _ _ ih h

variable [Fintype V] [DecidableRel G.Adj]

private theorem positive [Nontrivial V] (hc : G.Connected) (v : V) : 0 < G.degree v := by
  obtain ⟨w,hw⟩ := exists_ne v
  apply (G.degree_pos_iff_exists_adj v).mpr
  by_contra hn
  exact hw (propagate G hc (· = v) v rfl (by rintro _ y rfl h; exact (hn ⟨y,h⟩).elim) w)

private theorem cover (hc : G.Connected) {u v} (h : G.Adj u v)
    (a : ∀ z, G.Adj u z → z ≠ v → G.degree z = 1)
    (b : ∀ z, G.Adj v z → z ≠ u → G.degree z = 1) :
    ∀ z, z ≠ u → z ≠ v → G.degree z = 1 := by
  let P := fun z => z = u ∨ z = v ∨ (G.degree z = 1 ∧ (G.Adj u z ∨ G.Adj v z))
  have step (x y) (hx : P x) (hxy : G.Adj x y) : P y := by
    rcases hx with rfl|rfl|⟨hx,hh⟩
    · by_cases eq : y = v
      · exact Or.inr (.inl eq)
      · exact Or.inr (.inr ⟨a y hxy eq,.inl hxy⟩)
    · by_cases eq : y = u
      · exact Or.inl eq
      · exact Or.inr (.inr ⟨b y hxy eq,.inr hxy⟩)
    · have un := degree_eq_one_iff_existsUnique_adj.mp hx
      rcases hh with hh|hh
      · exact Or.inl (un.unique hxy hh.symm)
      · exact Or.inr (.inl (un.unique hxy hh.symm))
  intro z hu hv
  exact (((propagate G hc P u (.inl rfl) step z).resolve_left hu).resolve_left hv).1

private theorem localGap [DecidableEq V] (x : V → ℤ) (hx : ∀ z, 0 ≤ x z)
    (u v : V) (uv : G.Adj u v) (hv : 1 ≤ x v) :
    let S := ∑ z, x z
    let Q := ∑ z, x z ^ 2
    let A := ∑ z ∈ G.neighborFinset u, x z
    2 * (A - x v) ≤ (S-x u)^2 + (x u)^2 - Q - 2*(S-x u) + 2*A := by
  intro S Q A
  let R := (univ.erase u).erase v
  let w := ∑ z ∈ R, x z
  have uv' : v ∈ univ.erase u := mem_erase.mpr ⟨uv.ne.symm,mem_univ _⟩
  have ex (f : V → ℤ) : (∑ z, f z) = (∑ z ∈ R, f z) + f v + f u := by
    unfold R
    rw [sum_erase_add _ _ uv',sum_erase_add _ _ (mem_univ _)]
  have hw : 0 ≤ w := sum_nonneg fun z _ => hx z
  have hq : (∑ z ∈ R, x z ^ 2) ≤ w^2 := by
    rw [sq w]
    calc
      _ ≤ ∑ z ∈ R, x z * w := by
        apply sum_le_sum
        intro z hz
        rw [sq]
        exact mul_le_mul_of_nonneg_left (single_le_sum (fun t _ => hx t) hz) (hx z)
      _ = _ := (sum_mul _ _ _).symm
  have hs : S = w + x v + x u := ex x
  have he : Q = (∑ z ∈ R, x z ^ 2) + x v ^ 2 + x u ^ 2 := ex _
  rw [hs,he]
  nlinarith only [hq,mul_le_mul_of_nonneg_right hv hw]

private theorem gapIdentity (x A : V → ℤ) :
    let S := ∑ z, x z
    let Q := ∑ z, x z ^ 2
    let R := ∑ z, (x z ^ 3 + x z * A z)
    (∑ u, x u * ((S-x u)^2 + (x u)^2 - Q - 2*(S-x u) + 2*A u)) =
      S^3 - 3*S*Q + 2*R - 2*S^2 + 2*Q := by
  intro S Q R
  calc
    _ = ∑ u, ((S^2-Q-2*S)*x u + (2-2*S)*x u^2 + 2*(x u^3 + x u * A u)) := by
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum]
      change (S^2-Q-2*S)*S + (2-2*S)*Q + 2*R = _
      ring

variable [DecidableEq V]

private theorem detect [Nontrivial V] (hc : G.Connected) :
    let x := fun v => (G.degree v : ℤ) - 1
    let A := fun u => ∑ v ∈ G.neighborFinset u, x v
    let S := ∑ z, x z
    let Q := ∑ z, x z ^ 2
    let R := ∑ z, (x z ^ 3 + x z * A z)
    (¬ ∃ u v, G.Adj u v ∧ ∀ z, z ≠ u → z ≠ v → G.degree z = 1) →
    0 < S^3 - 3*S*Q + 2*R - 2*S^2 + 2*Q := by
  intro x A S Q R no
  have hx (v) : 0 ≤ x v := by
    have := positive G hc v
    unfold x; omega
  have leaf (v) (hn : ¬ 1 ≤ x v) : G.degree v = 1 := by
    have := hx v
    unfold x at *; omega
  have nextI (u) : ∃ v, G.Adj u v ∧ 1 ≤ x v := by
    by_contra! h
    obtain ⟨v,hv⟩ := (G.degree_pos_iff_exists_adj u).mp (positive G hc u)
    have un := degree_eq_one_iff_existsUnique_adj.mp (leaf v (not_le.mpr (h v hv)))
    exact no ⟨u,v,hv,cover G hc hv (fun z hz _ => leaf z (not_le.mpr (h z hz)))
      (fun z hz hn => (hn (un.unique hz hv.symm)).elim)⟩
  let B := fun u => (S-x u)^2 + (x u)^2 - Q - 2*(S-x u) + 2*A u
  have gap (u v) (uv : G.Adj u v) (hv : 1 ≤ x v) : 2 * (A u - x v) ≤ B u :=
    localGap G x hx u v uv hv
  have hb (u) : 0 ≤ B u := by
    obtain ⟨v,hv,ht⟩ := nextI u
    have hu : x v ≤ A u := single_le_sum (fun t _ => hx t) ((G.mem_neighborFinset u v).mpr hv)
    exact le_trans (by omega) (gap u v hv ht)
  suffices 0 < ∑ u, x u * B u by
    exact this.trans_eq (gapIdentity x A)
  by_contra! he
  have nonneg (u) (_ : u ∈ (univ : Finset V)) := mul_nonneg (hx u) (hb u)
  have hz := (sum_eq_zero_iff_of_nonneg nonneg).mp (le_antisymm he (sum_nonneg nonneg))
  have around (u v) (uv : G.Adj u v) (hu : 1 ≤ x u) (hv : 1 ≤ x v) :
      ∀ z, G.Adj u z → z ≠ v → G.degree z = 1 := by
    intro z uz ne
    have bb : B u = 0 := (mul_eq_zero.mp (hz u (mem_univ _))).resolve_left (by omega)
    have ha : x z + x v ≤ A u := by
      have sub : ({z,v} : Finset V) ⊆ G.neighborFinset u := by
        exact insert_subset_iff.mpr ⟨(G.mem_neighborFinset u z).mpr uz,
          singleton_subset_iff.mpr ((G.mem_neighborFinset u v).mpr uv)⟩
      have h := sum_le_sum_of_subset_of_nonneg sub (f := x) (fun t _ _ => hx t)
      rwa [sum_pair ne] at h
    have := gap u v uv hv
    exact leaf z (by omega)
  obtain ⟨t⟩ := hc.nonempty
  obtain ⟨u,_,hu⟩ := nextI t
  obtain ⟨v,uv,hv⟩ := nextI u
  exact no ⟨u,v,uv,cover G hc uv (around u v uv hu hv) (around v u uv.symm hv hu)⟩

private theorem pairSum {u v : V} (ne : u ≠ v) (f : V → ℤ)
    (zero : ∀ t, t ≠ u → t ≠ v → f t = 0) : ∑ t, f t = f u + f v := by
  rw [← sum_pair ne]
  exact (sum_subset (subset_univ _) (fun t _ hn =>
    zero t (fun h => hn (by simp [h])) (fun h => hn (by simp [h])))).symm

private theorem pairData {u v} (h : G.Adj u v)
    (leaves : ∀ z, z ≠ u → z ≠ v → G.degree z = 1) :
    let x := fun v => (G.degree v : ℤ) - 1
    let A := fun u => ∑ v ∈ G.neighborFinset u, x v
    (∑ z, x z) = x u + x v ∧
    (∑ z, x z ^ 2) = x u ^ 2 + x v ^ 2 ∧
    (∑ z, (x z ^ 3 + x z * A z)) = x u ^ 3 + x v ^ 3 + 2*x u*x v := by
  intro x A
  have hz (t) (a : t ≠ u) (b : t ≠ v) : x t = 0 := by simp [x,leaves t a b]
  have hu : A u = x v := by
    exact sum_eq_single v (fun z hh ne => hz z ((G.mem_neighborFinset u z).mp hh).ne.symm ne)
      (fun hn => (hn ((G.mem_neighborFinset u v).mpr h)).elim)
  have hv : A v = x u := by
    exact sum_eq_single u (fun z hh ne => hz z ne ((G.mem_neighborFinset v z).mp hh).ne.symm)
      (fun hn => (hn ((G.mem_neighborFinset v u).mpr h.symm)).elim)
  refine ⟨pairSum h.ne x hz,pairSum h.ne _ (fun t a b => by simp [hz t a b]),?_⟩
  rw [pairSum h.ne _ (fun t a b => by simp [hz t a b]),hu,hv]
  ring
end
section
variable {V W : Type} [Fintype V] [Fintype W]

private theorem marked (u : V) (w : W) (h : Fintype.card V = Fintype.card W) :
    ∃ e : V ≃ W, e u = w := by
  let e := Fintype.equivOfCardEq h
  exact ⟨e.trans (Equiv.swap (e u) w),Equiv.swap_apply_left _ _⟩

private theorem matching (P : V → Prop) (Q : W → Prop) [DecidablePred P] [DecidablePred Q]
    {u v : V} {s t : W} (hu : ¬ P u) (hv : P v) (hs : ¬ Q s) (ht : Q t)
    (n : Fintype.card V = Fintype.card W)
    (k : Fintype.card {i // P i} = Fintype.card {i // Q i}) :
    ∃ f : V ≃ W, f u = s ∧ f v = t ∧ ∀ z, P z ↔ Q (f z) := by
  obtain ⟨g,hg⟩ := marked (⟨v,hv⟩ : {i // P i}) (⟨t,ht⟩ : {i // Q i}) k
  obtain ⟨h,hh⟩ := marked (⟨u,hu⟩ : {i // ¬ P i}) (⟨s,hs⟩ : {i // ¬ Q i})
    (by rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl,k,n])
  let f := (Equiv.sumCompl P).symm.trans ((Equiv.sumCongr g h).trans (Equiv.sumCompl Q))
  have a (x : {i // P i}) : f x.val = (g x).val := by
    change f (Equiv.sumCompl P (.inl x)) = _
    simp [f]
  have b (x : {i // ¬P i}) : f x.val = (h x).val := by
    change f (Equiv.sumCompl P (.inr x)) = _
    simp [f]
  refine ⟨f,(b ⟨u,hu⟩).trans (congrArg Subtype.val hh),
    (a ⟨v,hv⟩).trans (congrArg Subtype.val hg),?_⟩
  intro z
  by_cases hz : P z
  · rw [show f z = _ from a ⟨z,hz⟩]
    exact iff_of_true hz (g _).property
  · rw [show f z = _ from b ⟨z,hz⟩]
    exact iff_of_false hz (h _).property

variable (G : SimpleGraph V) [DecidableRel G.Adj]
private theorem shape (hc : G.Connected) {u v} (h : G.Adj u v)
    (l : ∀ z, z ≠ u → z ≠ v → G.degree z = 1) (a b) :
    G.Adj a b ↔ (a = u ∧ G.Adj u b) ∨ (b = u ∧ G.Adj u a) ∨
      (a = v ∧ ¬ G.Adj u b) ∨ (b = v ∧ ¬ G.Adj u a) := by
  have side (z) : G.Adj v z ↔ ¬ G.Adj u z := by
    have H (y) : G.Adj u y ∨ G.Adj v y := by
      apply propagate G hc (fun t => G.Adj u t ∨ G.Adj v t) u (.inr h.symm) _ y
      intro c d hh cd
      by_cases cu : c = u
      · exact .inl (cu ▸ cd)
      by_cases cv : c = v
      · exact .inr (cv ▸ cd)
      have uniq := degree_eq_one_iff_existsUnique_adj.mp (l c cu cv)
      rcases hh with hh|hh
      · rw [uniq.unique cd hh.symm]; exact .inr h.symm
      · rw [uniq.unique cd hh.symm]; exact .inl h
    refine ⟨fun vz uz => ?_,fun hn => (H z).resolve_left hn⟩
    exact h.ne ((degree_eq_one_iff_existsUnique_adj.mp (l z uz.ne.symm vz.ne.symm)).unique
      uz.symm vz.symm)
  simp only [← side]
  constructor
  · intro ab
    by_cases au : a = u
    · exact .inl ⟨au,au ▸ ab⟩
    by_cases av : a = v
    · exact .inr (.inr (.inl ⟨av,av ▸ ab⟩))
    have uniq := degree_eq_one_iff_existsUnique_adj.mp (l a au av)
    by_cases ua : G.Adj u a
    · exact .inr (.inl ⟨uniq.unique ab ua.symm,ua⟩)
    have va := (side a).mpr ua
    exact .inr (.inr (.inr ⟨uniq.unique ab va.symm,va⟩))
  · rintro (⟨rfl,hb⟩|⟨rfl,ha⟩|⟨rfl,hb⟩|⟨rfl,ha⟩)
    · exact hb
    · exact ha.symm
    · exact hb
    · exact ha.symm

variable (J : SimpleGraph W) [DecidableRel J.Adj]
private theorem glue (hc : G.Connected) (jc : J.Connected) {u v : V} {s t : W}
    (h : G.Adj u v) (l : ∀ z, z ≠ u → z ≠ v → G.degree z = 1)
    (j : J.Adj s t) (m : ∀ z, z ≠ s → z ≠ t → J.degree z = 1)
    (n : Fintype.card V = Fintype.card W) (eq : G.degree u = J.degree s) :
    Nonempty (G ≃g J) := by
  have k : Fintype.card {z // G.Adj u z} = Fintype.card {z // J.Adj s z} :=
    (G.card_neighborSet_eq_degree u).trans (eq.trans (J.card_neighborSet_eq_degree s).symm)
  obtain ⟨f,hu,hv,he⟩ := matching (G.Adj u) (J.Adj s) (G.loopless.irrefl u) h (J.loopless.irrefl s) j n k
  refine ⟨{ toEquiv := f, map_rel_iff' := ?_ }⟩
  intro a b
  rw [shape J jc j m,shape G hc h l]
  simp only [← he]
  simp only [← hu,← hv,f.injective.eq_iff]
end

section
variable {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Sharp gap inequality. A vanishing gap recognizes a double star
(including the case where a center is itself a leaf). -/
theorem sharp (hc : G.Connected) :
    let n := lineSeq ⟨V,G⟩
    let S := 2 * (n 1 : ℤ) - n 0
    let Q := 2 * (n 2 : ℤ) - S
    let R := 2 * (n 3 : ℤ) + S
    let gap := S^3 - 3*S*Q + 2*R - 2*S^2 + 2*Q
    0 ≤ gap ∧ (gap = 0 ↔ ∃ u v, G.Adj u v ∧ ∀ z, z ≠ u → z ≠ v → G.degree z = 1) := by
  intro n S Q R gap
  obtain ⟨hS,hQ,hR⟩ := moments G
  unfold gap R Q S n
  rw [← hS,← hQ,← hR]
  by_cases h : ∃ u v, G.Adj u v ∧ ∀ z, z ≠ u → z ≠ v → G.degree z = 1
  · obtain ⟨u,v,uv,l⟩ := h
    obtain ⟨s,q,r⟩ := pairData G uv l
    rw [s,q,r]
    constructor
    · exact le_of_eq (by ring)
    · exact iff_of_true (by ring) ⟨u,v,uv,l⟩
  · have t := detect G hc h
    exact ⟨t.le,iff_of_false t.ne' h⟩

omit [Nontrivial V] in
private theorem degrees {u v} (h : G.Adj u v)
    (l : ∀ z, z ≠ u → z ≠ v → G.degree z = 1) :
    let n := lineSeq ⟨V,G⟩
    let a := (G.degree u : ℤ)-1
    let b := (G.degree v : ℤ)-1
    a+b = 2 * (n 1 : ℤ) - n 0 ∧ a^2+b^2 = 2 * (n 2 : ℤ) - (a+b) := by
  obtain ⟨s,q,_⟩ := pairData G h l
  obtain ⟨hS,hQ,_⟩ := moments G
  rw [s] at hQ
  exact ⟨s.symm.trans hS,q.symm.trans hQ⟩

variable {W : Type} [Fintype W] [DecidableEq W] [Nontrivial W]
    (J : SimpleGraph W) [DecidableRel J.Adj]

private theorem roots (a b c d : ℤ) (s : a+b = c+d) (q : a^2+b^2 = c^2+d^2) :
    a = c ∨ a = d := by
  have t : (a-c)*(a-d) = 0 := by
    have sb : b = c+d-a := by linarith
    rw [sb] at q
    linarith only [q]
  simpa only [mul_eq_zero,sub_eq_zero] using t

/-- Only four terms are needed. The competing connected graph need not
be assumed to be a tree or to have any prescribed degree sequence. -/
theorem four (hc : G.Connected) (jc : J.Connected)
    (h : ∃ u v, G.Adj u v ∧ ∀ z, z ≠ u → z ≠ v → G.degree z = 1)
    (eq : ∀ k : ℕ, k ≤ 3 → lineSeq ⟨V,G⟩ k = lineSeq ⟨W,J⟩ k) :
    Nonempty (G ≃g J) := by
  have e0 := eq 0 (by decide)
  have e1 := eq 1 (by decide)
  have e2 := eq 2 (by decide)
  have e3 := eq 3 (by decide)
  have z := (sharp G hc).2.mpr h
  rw [e0,e1,e2,e3] at z
  obtain ⟨s,t,st,m⟩ := (sharp J jc).2.mp z
  obtain ⟨u,v,uv,l⟩ := h
  obtain ⟨p,q⟩ := degrees G uv l
  obtain ⟨p',q'⟩ := degrees J st m
  rw [e0,e1] at p
  rw [e2,p] at q
  rw [p'] at q'
  change Nat.card V = Nat.card W at e0
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at e0
  rcases roots _ _ _ _ (p.trans p'.symm) (q.trans q'.symm) with a|a
  · exact glue G J hc jc uv l st m e0 (by omega)
  · exact glue G J hc jc uv l st.symm (fun z hz hs => m z hs hz) e0 (by omega)
end

/-- Recover the degree multiset for the strictly positive gap regime. -/
def H1 : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] [Nontrivial V] [Nontrivial W]
    (G : SimpleGraph V) (J : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel J.Adj],
    G.IsTree → J.IsTree →
    (∀ k, lineSeq ⟨V,G⟩ k = lineSeq ⟨W,J⟩ k) →
    let n := lineSeq ⟨V,G⟩
    let S := 2 * (n 1 : ℤ) - n 0
    let Q := 2 * (n 2 : ℤ) - S
    let R := 2 * (n 3 : ℤ) + S
    0 < S^3 - 3*S*Q + 2*R - 2*S^2 + 2*Q →
    ∃ f : V ≃ W, ∀ u, G.degree u = J.degree (f u)

/-- Distinguish the arrangements of a fixed degree multiset in the
strictly positive gap regime. -/
def H2 : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] [Nontrivial V] [Nontrivial W]
    (G : SimpleGraph V) (J : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel J.Adj],
    G.IsTree → J.IsTree →
    (∀ k, lineSeq ⟨V,G⟩ k = lineSeq ⟨W,J⟩ k) →
    let n := lineSeq ⟨V,G⟩
    let S := 2 * (n 1 : ℤ) - n 0
    let Q := 2 * (n 2 : ℤ) - S
    let R := 2 * (n 3 : ℤ) + S
    0 < S^3 - 3*S*Q + 2*R - 2*S^2 + 2*Q →
    (∃ f : V ≃ W, ∀ u, G.degree u = J.degree (f u)) → Nonempty (G ≃g J)

theorem main : H1 → H2 → type_of% @OMA.S_opg_grahams_conjecture_on_tree_reconstruction.main := by
  intro h1 h2 V W _ _ G J hg hj eq
  let := Fintype.ofFinite V
  let := Fintype.ofFinite W
  have n : Nat.card V = Nat.card W := eq 0
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at n
  let f := Fintype.equivOfCardEq n
  rcases subsingleton_or_nontrivial V with hs|hn
  · have : Subsingleton W := f.surjective.subsingleton
    refine ⟨{ toEquiv := f, map_rel_iff' := ?_ }⟩
    intro x y
    rw [Subsingleton.elim x y]
    exact iff_of_false (J.loopless.irrefl _) (G.loopless.irrefl _)
  let : Nontrivial W := f.injective.nontrivial
  have t := sharp G hg.connected
  rcases t.1.eq_or_lt with hz|hp
  · exact four G J hg.connected hj.connected (t.2.mp hz.symm) (fun i _ => eq i)
  · exact h2 V W G J hg hj eq hp (h1 V W G J hg hj eq hp)

end OMA.R_opg_grahams_conjecture_on_tree_reconstruction_R2
