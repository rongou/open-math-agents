import FormalConjectures.ErdosProblems.«617»
import Mathlib.Combinatorics.Enumerative.DoubleCounting

namespace OMA.E617
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]

private abbrev Wit (c : Sym2 V → Fin 3) :=
  ∃ (S : Finset V) (k : Fin 3), S.card = 4 ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → c s(u, v) ≠ k

private def G (c : Sym2 V → Fin 3) (k : Fin 3) : SimpleGraph V where
  Adj x y := x ≠ y ∧ c s(x, y) = k
  symm := ⟨fun _ _ ⟨h, e⟩ => ⟨h.symm, Sym2.eq_swap ▸ e⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private abbrev Tri (H : SimpleGraph V) (T : Finset V) :=
  T.card = 3 ∧ ∀ a ∈ T, ∀ b ∈ T, a ≠ b → H.Adj a b

private abbrev ND (H : SimpleGraph V) :=
  ∀ a b x y, H.Adj a b → H.Adj a x → H.Adj b x → H.Adj a y → H.Adj b y → x = y

private noncomputable abbrev out (H : SimpleGraph V) (v : V) := univ.filter fun x => x ≠ v ∧ ¬ H.Adj v x
private noncomputable abbrev nbr (H : SimpleGraph V) (v : V) := univ.filter (H.Adj v)

omit [Fintype V] in
private lemma diamond {c : Sym2 V → Fin 3} (h : ¬ Wit c) (k : Fin 3) : ND (G c k) := by
  intro a b x y ab ax bx ay byy
  by_contra xy
  obtain ⟨j, jk, jxy⟩ := (by decide : ∀ k t : Fin 3, ∃ j, k ≠ j ∧ t ≠ j) k (c s(x, y))
  obtain ⟨ab1, ab2⟩ := ab; obtain ⟨ax1, ax2⟩ := ax; obtain ⟨bx1, bx2⟩ := bx
  obtain ⟨ay1, ay2⟩ := ay; obtain ⟨by1, by2⟩ := byy
  refine h ⟨{a, b, x, y}, j, by simp [ab1, ax1, bx1, ay1, by1, xy], fun u hu v hv ne => ?_⟩
  simp only [mem_insert, mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
    simp_all [Sym2.eq_swap]

private lemma triEdge {c : Sym2 V → Fin 3} (h : ¬ Wit c) (k : Fin 3) (v : V)
    {a b d : V} (ha : a ∈ out (G c k) v) (hb : b ∈ out (G c k) v) (hd : d ∈ out (G c k) v)
    (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d) :
    (G c k).Adj a b ∨ (G c k).Adj a d ∨ (G c k).Adj b d := by
  obtain ⟨av, va⟩ := (mem_filter.mp ha).2; obtain ⟨bv, vb⟩ := (mem_filter.mp hb).2
  obtain ⟨dv, vd⟩ := (mem_filter.mp hd).2
  by_contra! e; obtain ⟨e1, e2, e3⟩ := e
  change ¬ (_ ∧ _) at va vb vd e1 e2 e3
  refine h ⟨{v, a, b, d}, k, by simp [av.symm, bv.symm, dv.symm, ab, ad, bd], fun u hu w hw ne => ?_⟩
  simp only [mem_insert, mem_singleton] at hu hw
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl <;>
    simp_all [Sym2.eq_swap, Ne.symm]

omit [Fintype V] in
private lemma ramseySix (H : SimpleGraph V) (X : Finset V) (six : 6 ≤ X.card)
    (edges : ∀ a ∈ X, ∀ b ∈ X, ∀ d ∈ X, a ≠ b → a ≠ d → b ≠ d → H.Adj a b ∨ H.Adj a d ∨ H.Adj b d) :
    ∃ T ⊆ X, Tri H T := by
  have mk (a b d) (ha : a ∈ X) (hb : b ∈ X) (hd : d ∈ X)
      (ab : H.Adj a b) (ad : H.Adj a d) (bd : H.Adj b d) : ∃ T ⊆ X, Tri H T := by
    refine ⟨{a, b, d}, fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption,
      by simp [ab.ne, ad.ne, bd.ne], fun i hi j hj ne => ?_⟩
    simp only [mem_insert, mem_singleton] at hi hj
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
      first | assumption | exact (ne rfl).elim | exact SimpleGraph.Adj.symm ‹_›
  obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < X.card)
  let A := (X.erase x).filter (H.Adj x); let B := (X.erase x).filter fun a => ¬ H.Adj x a
  have sum : A.card + B.card = X.card - 1 := by
    simpa [A, B, card_erase_of_mem hx] using card_filter_add_card_filter_not (s := X.erase x) (p := H.Adj x)
  by_cases big : 2 < A.card
  · obtain ⟨a, b, d, ha, hb, hd, ab, ad, bd⟩ := two_lt_card_iff.mp big
    simp only [A, mem_filter, mem_erase] at ha hb hd
    rcases edges a ha.1.2 b hb.1.2 d hd.1.2 ab ad bd with e | e | e
    · exact mk x a b hx ha.1.2 hb.1.2 ha.2 hb.2 e
    · exact mk x a d hx ha.1.2 hd.1.2 ha.2 hd.2 e
    · exact mk x b d hx hb.1.2 hd.1.2 hb.2 hd.2 e
  · obtain ⟨a, b, d, ha, hb, hd, ab, ad, bd⟩ := two_lt_card_iff.mp (by omega : 2 < B.card)
    simp only [B, mem_filter, mem_erase] at ha hb hd
    have lk {y z} (hy : (y ≠ x ∧ y ∈ X) ∧ ¬ H.Adj x y) (hz : (z ≠ x ∧ z ∈ X) ∧ ¬ H.Adj x z) (ne : y ≠ z) :=
      ((edges x hx y hy.1.2 z hz.1.2 hy.1.1.symm hz.1.1.symm ne).resolve_left hy.2).resolve_left hz.2
    exact mk a b d ha.1.2 hb.1.2 hd.1.2 (lk ha hb ab) (lk ha hd ad) (lk hb hd bd)

omit [Fintype V] in
private lemma oneTouch {H : SimpleGraph V} (nd : ND H) {T : Finset V} (tri : Tri H T) {v : V} (hv : v ∉ T) :
    (T.filter (H.Adj v)).card ≤ 1 := card_le_one.mpr fun a ha b hb => by_contra fun ne => by
  obtain ⟨aT, va⟩ := mem_filter.mp ha; obtain ⟨bT, vb⟩ := mem_filter.mp hb
  obtain ⟨z, zT, hz⟩ := exists_mem_notMem_of_card_lt_card (show ({a, b} : Finset V).card < T.card by simp [ne, tri.1])
  obtain ⟨za, zb⟩ : z ≠ a ∧ z ≠ b := by simpa using hz
  exact hv (nd a b v z (tri.2 a aT b bT ne) va.symm vb.symm (tri.2 a aT z zT za.symm) (tri.2 b bT z zT zb.symm) ▸ zT)

private lemma splitOut {c : Sym2 V → Fin 3} (h : ¬ Wit c) (k : Fin 3) (v : V) (big : 6 ≤ (out (G c k) v).card) :
    ∃ A B : Finset V, Tri (G c k) A ∧ Tri (G c k) B ∧ A ⊆ out (G c k) v ∧ B ⊆ out (G c k) v ∧
      A ≠ B ∧ (out (G c k) v).card = 6 := by
  let H := G c k; let X := out H v; have nd := diamond h k
  obtain ⟨A, sub, tri⟩ := ramseySix H X big fun a ha b hb d hd => triEdge h k v ha hb hd
  let B := X \ A
  have bc (x) (hx : x ∈ B) (y) (hy : y ∈ B) (ne : x ≠ y) : H.Adj x y := by
    obtain ⟨xx, xa⟩ := mem_sdiff.mp hx; obtain ⟨yx, ya⟩ := mem_sdiff.mp hy
    have sm : ((A.filter (H.Adj x)) ∪ (A.filter (H.Adj y))).card < A.card := by
      have := (card_union_le (A.filter (H.Adj x)) (A.filter (H.Adj y))).trans
        (Nat.add_le_add (oneTouch nd tri xa) (oneTouch nd tri ya))
      omega
    obtain ⟨z, za, zout⟩ := exists_mem_notMem_of_card_lt_card sm
    rcases triEdge h k v xx yx (sub za) ne (fun e => xa (e ▸ za)) (fun e => ya (e ▸ za)) with xy | xz | yz
    · exact xy
    · exact (zout (mem_union_left _ (mem_filter.mpr ⟨za, xz⟩))).elim
    · exact (zout (mem_union_right _ (mem_filter.mpr ⟨za, yz⟩))).elim
  have bnd : B.card ≤ 3 := by_contra fun hb => by
    obtain ⟨a, b, x, y, ha, hb', hx, hy, ab, ax, ay, bx, byy, xy⟩ := three_lt_card_iff.mp (not_le.mp hb)
    exact xy (nd a b x y (bc a ha b hb' ab) (bc a ha x hx ax) (bc b hb' x hx bx) (bc a ha y hy ay) (bc b hb' y hy byy))
  have cb : B.card = X.card - A.card := card_sdiff_of_subset sub; have szA := tri.1; change 6 ≤ X.card at big
  obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < A.card)
  exact ⟨A, B, tri, ⟨by omega, bc⟩, sub, sdiff_subset, fun e => (mem_sdiff.mp (e ▸ ha)).2 ha, by change X.card = 6; omega⟩

private lemma cubic {c : Sym2 V → Fin 3} (h : ¬ Wit c) (sz : Fintype.card V = 10) (v : V) (k : Fin 3) :
    (nbr (G c k) v).card = 3 ∧ (out (G c k) v).card = 6 := by
  let S := (univ : Finset V).erase v
  have nine : S.card = 9 := by simp [S, sz]
  have eqN (j) : nbr (G c j) v = S.filter fun w => c s(v, w) = j := by
    ext w; simp [G, S, ne_comm]
  have tot (j) : (nbr (G c j) v).card + (out (G c j) v).card = 9 := by
    have eqO : out (G c j) v = S.filter fun w => ¬ c s(v, w) = j := by
      ext w; by_cases e : v = w <;> simp [G, S, Ne.symm, *]
    rw [eqN, eqO, card_filter_add_card_filter_not, nine]
  have lo (j) : 3 ≤ (nbr (G c j) v).card := by
    by_contra! sm; have := tot j; obtain ⟨_, _, _, _, _, _, _, six⟩ := splitOut h j v (by omega); omega
  have sum : ∑ j, (nbr (G c j) v).card = 9 := by
    simp_rw [eqN]; simpa [nine] using sum_card_fiberwise_eq_card_filter S univ fun w => c s(v, w)
  simp [Fin.sum_univ_succ] at sum
  have := lo 0; have := lo 1; have := lo 2; have := tot k
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> omega

private lemma sep {H : SimpleGraph V} (nd : ND H) (deg : ∀ v, (nbr H v).card = 3)
    {T U : Finset V} (t : Tri H T) (u : Tri H U) (ne : T ≠ U) : Disjoint T U :=
  disjoint_left.mpr fun x xt xu => by
    obtain ⟨y, yu, yt⟩ := not_subset.mp fun hu => ne ((eq_iff_card_le_of_subset hu).mp (by rw [t.1, u.1])).symm
    have sm := (card_le_card (show T ∩ U ⊆ T.filter (H.Adj y) from fun z hz =>
      let ⟨zt, zu⟩ := mem_inter.mp hz; mem_filter.mpr ⟨zt, u.2 y yu z zu fun e => yt (e ▸ zt)⟩)).trans (oneTouch nd t yt)
    have cap := (card_le_card (show T ∪ U ⊆ insert x (nbr H x) from fun z hz => by
      by_cases e : x = z
      · simp [e]
      · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, (mem_union.mp hz).elim (t.2 x xt z · e) (u.2 x xu z · e)⟩))).trans
      (card_insert_le x (nbr H x))
    rw [deg] at cap; have := card_union_add_card_inter T U; omega

end OMA.E617

open Finset OMA.E617 in
theorem OMA.solution : type_of% @Erdos617.erdos_617.variants.r_eq_3 := fun _ _ V _ _ sz c => by
  classical
  have sz : Fintype.card V = 10 := by simpa using sz
  by_contra h
  let H := G c 0; let Ts := (univ : Finset (Finset V)).filter (Tri H)
  have deg (v) := (cubic h sz v 0).1
  have pw : (Ts : Set (Finset V)).PairwiseDisjoint id := fun A ha B hb ne =>
    sep (diamond h 0) deg (mem_filter.mp ha).2 (mem_filter.mp hb).2 ne
  have lim : Ts.card * 3 ≤ 10 := calc
    _ = ∑ T ∈ Ts, T.card := (sum_const_nat fun T hT => (mem_filter.mp hT).2.1).symm
    _ = (Ts.biUnion id).card := (card_biUnion pw).symm
    _ ≤ Fintype.card V := card_le_univ _
    _ = 10 := sz
  have lo (v : V) (_ : v ∈ (univ : Finset V)) : 2 ≤ (Ts.filter fun T => T ⊆ out H v).card := by
    obtain ⟨A, B, ta, tb, as, bs, ne, _⟩ := splitOut h 0 v (cubic h sz v 0).2.ge
    exact one_lt_card.mpr ⟨A, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ta⟩, as⟩,
      B, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, tb⟩, bs⟩, ne⟩
  have hi (T) (ht : T ∈ Ts) : (univ.filter fun v => T ⊆ out H v).card ≤ 6 := by
    have t := (mem_filter.mp ht).2
    obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < T.card)
    obtain ⟨w, hw, wn⟩ := exists_mem_notMem_of_card_lt_card
      (show (T.erase a).card < (nbr H a).card by rw [card_erase_of_mem ha, t.1, deg]; decide)
    have ed := (mem_filter.mp hw).2
    have wt : w ∉ T := fun wT => wn (mem_erase.mpr ⟨ed.ne.symm, wT⟩)
    have sub : univ.filter (fun v => T ⊆ out H v) ⊆ univ \ insert w T := fun v hv =>
      mem_sdiff.mpr ⟨mem_univ _, fun bad => (mem_insert.mp bad).elim
        (fun e => (mem_filter.mp ((mem_filter.mp hv).2 ha)).2.2 (e ▸ ed.symm))
        fun vt => (mem_filter.mp ((mem_filter.mp hv).2 vt)).2.1 rfl⟩
    simpa [card_sdiff_of_subset (subset_univ _), sz, card_insert_of_notMem wt, t.1] using card_le_card sub
  have cnt := card_nsmul_le_card_nsmul (s := (univ : Finset V)) (t := Ts) (r := fun v T => T ⊆ out H v) (m := 2) (n := 6) lo hi
  simp [sz, nsmul_eq_mul] at cnt; omega
