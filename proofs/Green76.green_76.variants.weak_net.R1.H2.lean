import OMAReductions.R_Green76_green_76_variants_weak_net_R1

/-
Copyright (c) 2026 yizhizhangxiu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

-- Problem: Ben Green's Open Problem 76 — weak net
-- Upstream: FormalConjectures/GreensOpenProblems/76.lean
-- Credit: @yizhizhangxiu

/-
# Linear weak nets for closed axis-parallel rectangles in the plane

We prove the integer bound `#N * k ≤ 80 * #A` for all positive thresholds `k`.
The points of `N` may be arbitrary points of the plane. Coordinates may coincide.
The final step divides this bound by `k` in the reals.

To follow the proof backwards, start with `G76.portions_to_weak_net`.
Section 5 reduces the problem to the geometric estimate `G76.PortionEstimate`
using finite multicovers. Sections 6–9 prove this estimate without hypotheses
in `G76.portion_estimate`. The extraction of a packing from multiscale data
is in Section 4.

The multiscale geometric argument is adapted from Shira Zerbib,
*A linear bound for piercing axis-parallel rectangles*,
https://hexagonmath.org/2612.01301v1 (11 December 2026).
The finite certificates and sampling argument adapt ideas from Wei Rao,
Taehyun Eom and Minki Kim, *Piercing boxes and products of trees*,
https://arxiv.org/abs/2610.16703. We use finite sums, integer multiplicities
and a discrete time grid. All the geometric estimates are proved below.
-/

open Green76 (HitsRichRectangles)

/- ## 1. Closed bounding boxes and finite certificates -/

/- Finite closed rectangles and certificates by four distinct input points. -/
open scoped Finset
namespace G76

abbrev Pt := ℝ × ℝ
abbrev Rect := Pt × Pt

/-- Coordinatewise minima and maxima. The empty case will never be used. -/
noncomputable def bbox (S : Finset Pt) : Rect :=
  if h : S.Nonempty then (S.inf' h id, S.sup' h id) else (0, 0)

theorem mem_bbox {S : Finset Pt} {p : Pt} (hp : p ∈ S) :
    p ∈ Set.Icc (bbox S).1 (bbox S).2 := by
  have hn : S.Nonempty := ⟨p, hp⟩
  simp only [bbox, dif_pos hn]
  exact ⟨Finset.inf'_le id hp, Finset.le_sup' id hp⟩

theorem bbox_minimal {S : Finset Pt} {a b : Pt}
    (hn : S.Nonempty) (h : ∀ p ∈ S, p ∈ Set.Icc a b) :
    Set.Icc (bbox S).1 (bbox S).2 ⊆ Set.Icc a b := by
  simp only [bbox, dif_pos hn]
  apply Set.Icc_subset_Icc
  · exact Finset.le_inf' hn id (fun p hp => (h p hp).1)
  · exact Finset.sup'_le hn id (fun p hp => (h p hp).2)

noncomputable def boxes (k : ℕ) (A : Finset Pt) : Finset Rect :=
  (A.powersetCard k).image bbox

theorem boxes_rich {k : ℕ} {A : Finset Pt} {R : Rect} (hR : R ∈ boxes k A) :
    k ≤ #{p ∈ A | p ∈ Set.Icc R.1 R.2} := by
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hR
  obtain ⟨hSA, hSk⟩ := Finset.mem_powersetCard.mp hS
  calc
    k = #S := hSk.symm
    _ ≤ _ := Finset.card_le_card (by
      intro p hp
      exact Finset.mem_filter.mpr ⟨hSA hp, mem_bbox hp⟩)

theorem hits_iff_boxes {k : ℕ} (hk : 0 < k) (A N : Finset Pt) :
    HitsRichRectangles k A N ↔
      ∀ R ∈ boxes k A, ∃ p ∈ N, p ∈ Set.Icc R.1 R.2 := by
  constructor
  · exact fun h R hR => h R.1 R.2 (boxes_rich hR)
  · intro h a b hr
    obtain ⟨S, hs, hcard⟩ := Finset.exists_subset_card_eq hr
    have hsub (p : Pt) (hp : p ∈ S) := Finset.mem_filter.mp (hs hp)
    have hS : S ∈ A.powersetCard k :=
      Finset.mem_powersetCard.mpr ⟨fun ⦃p⦄ hp => (hsub p hp).1, hcard⟩
    have hn : S.Nonempty := Finset.card_pos.mp (hcard.symm ▸ hk)
    obtain ⟨p, hpN, hp⟩ := h (bbox S) (Finset.mem_image_of_mem bbox hS)
    exact ⟨p, hpN, bbox_minimal hn (fun x hx => (hsub x hx).2) hp⟩

/- ## Encoding partitions into groups whose closed bounding boxes are disjoint

The three-symbol scheme follows the grouping lemma in Rao, Eom and Kim,
*Piercing boxes and products of trees*, arXiv:2610.16703, Lemma 2.5.
Here each continuation code refers only to the first point of its group.
A minimal horizontal coordinate of disagreement suffices, even in case of ties.
-/

namespace Encoding

abbrev Blocks := Finset (Finset Pt)
abbrev region (S : Finset Pt) := Set.Icc (bbox S).1 (bbox S).2

structure Valid (U : Finset Pt) (P : Blocks) : Prop where
  cover : P.biUnion id = U
  size : ∀ S ∈ P, S.card = 4
  sep : ∀ S ∈ P, ∀ T ∈ P, S ≠ T → Disjoint (region S) (region T)

variable {U : Finset Pt} {P Q : Blocks} {S T : Finset Pt} {x y : Pt}

/-- The block at the given point. The empty value off the support is immaterial. -/
noncomputable def group (P : Blocks) (x : Pt) : Finset Pt :=
  if h : ∃ S ∈ P, x ∈ S then h.choose else ∅

theorem Valid.atPoint (h : Valid U P) (hx : x ∈ U) :
    group P x ∈ P ∧ x ∈ group P x := by
  have he : ∃ S ∈ P, x ∈ S := Finset.mem_biUnion.mp (h.cover.symm ▸ hx)
  rw [group, dif_pos he]
  exact he.choose_spec

theorem Valid.inU (h : Valid U P) (hS : S ∈ P) (hx : x ∈ S) : x ∈ U := by
  rw [← h.cover]
  exact Finset.mem_biUnion.mpr ⟨S, hS, hx⟩

theorem Valid.eqGroup (h : Valid U P) (hS : S ∈ P) (hx : x ∈ S) : group P x = S := by
  obtain ⟨h1,h2⟩ := h.atPoint (h.inU hS hx)
  by_contra hn
  exact Set.disjoint_left.mp (h.sep _ h1 _ hS hn) (mem_bbox h2) (mem_bbox hx)

/-- The chosen point of least first coordinate in a block. -/
noncomputable def leftmost (S : Finset Pt) : Pt :=
  if h : S.Nonempty then (S.exists_min_image Prod.fst h).choose else (0, 0)

noncomputable def start (P : Blocks) (x : Pt) : Pt := leftmost (group P x)

theorem Valid.startSpec (h : Valid U P) (hx : x ∈ U) :
    start P x ∈ group P x ∧ (start P x).1 ≤ x.1 := by
  have hm := (h.atPoint hx).2
  have hn : (group P x).Nonempty := ⟨x, hm⟩
  rw [start, leftmost, dif_pos hn]
  have ht := ((group P x).exists_min_image Prod.fst hn).choose_spec
  exact ⟨ht.1, ht.2 x hm⟩

theorem Valid.startU (h : Valid U P) (hx : x ∈ U) : start P x ∈ U :=
  h.inU (h.atPoint hx).1 (h.startSpec hx).1

theorem Valid.idem (h : Valid U P) (hx : x ∈ U) : start P (start P x) = start P x :=
  congrArg leftmost (h.eqGroup (h.atPoint hx).1 (h.startSpec hx).1)

theorem Valid.same (h : Valid U P) (hx : x ∈ U) (hy : y ∈ U) :
    start P x = start P y ↔ y ∈ group P x := by
  constructor
  · intro he
    have hxg := h.eqGroup (h.atPoint hx).1 (h.startSpec hx).1
    have hyg := h.eqGroup (h.atPoint hy).1 (h.startSpec hy).1
    rw [he, hyg] at hxg
    exact hxg ▸ (h.atPoint hy).2
  · intro hm
    exact congrArg leftmost (h.eqGroup (h.atPoint hx).1 hm).symm

theorem Valid.subset (h : Valid U P) (k : Valid U Q)
    (hs : ∀ p ∈ U, start P p = start Q p) : P ⊆ Q := by
  intro B hb
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < B.card by rw [h.size B hb]; decide)
  have hpu := h.inU hb hp
  have hsub : B ⊆ group Q p := by
    intro z hz
    have hzu := h.inU hb hz
    apply (k.same hpu hzu).mp
    rw [← hs p hpu, ← hs z hzu, h.same hpu hzu, h.eqGroup hb hp]
    exact hz
  have he := Finset.eq_of_subset_of_card_le hsub
    (show (group Q p).card ≤ B.card by rw [h.size B hb, k.size _ (k.atPoint hpu).1])
  exact he.symm ▸ (k.atPoint hpu).1

noncomputable def letter (P : Blocks) (x : Pt) : Fin 3 :=
  if start P x = x then 0 else if (start P x).2 ≤ x.2 then 1 else 2

theorem letter_zero : letter P x = 0 ↔ start P x = x := by
  unfold letter
  split_ifs <;> simp_all

theorem start_other (h : Valid U P) (hx : x ∈ U)
    (hc : ∀ z ∈ U, letter P z = letter Q z) : start Q (start P x) = start P x := by
  apply letter_zero.mp
  rw [← hc _ (h.startU hx)]
  exact letter_zero.mpr (h.idem hx)

def Between (a b c : ℝ) : Prop := a ≤ b ∧ b ≤ c ∨ c ≤ b ∧ b ≤ a

/-- The candidate starting heights are on the same side of x. -/
theorem on_same_side (hd : start P x ≠ start Q x) (hc : letter P x = letter Q x) :
    Between (start Q x).2 (start P x).2 x.2 ∨ Between (start P x).2 (start Q x).2 x.2 := by
  by_cases hp : start P x = x
  · exact (hd (hp.trans (letter_zero.mp (hc ▸ (letter_zero.mpr hp))).symm)).elim
  by_cases hq : start Q x = x
  · exact (hd ((letter_zero.mp (hc.symm ▸ (letter_zero.mpr hq))).trans hq.symm)).elim
  simp only [letter, if_neg hp, if_neg hq] at hc
  by_cases hy : (start P x).2 ≤ x.2
  · have hz : (start Q x).2 ≤ x.2 := by
      by_contra hn
      simp [hy, hn] at hc
    rcases le_total (start P x).2 (start Q x).2 with h|h
    · exact Or.inr (Or.inl ⟨h, hz⟩)
    · exact Or.inl (Or.inl ⟨h, hy⟩)
  · have hz : ¬ (start Q x).2 ≤ x.2 := by
      intro hn
      simp [hy, hn] at hc
    rcases le_total (start P x).2 (start Q x).2 with h|h
    · exact Or.inl (Or.inr ⟨(lt_of_not_ge hy).le, h⟩)
    · exact Or.inr (Or.inr ⟨(lt_of_not_ge hz).le, h⟩)

/-- The x- and y-projections of a closed box can be used independently. -/
theorem inRegion {a b c d : Pt} {u v : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hu : a.1 ≤ u) (hu' : u ≤ b.1) (hv : c.2 ≤ v) (hv' : v ≤ d.2) :
    (u,v) ∈ region S :=
  ⟨⟨(mem_bbox ha).1.1.trans hu, (mem_bbox hc).1.2.trans hv⟩,
   ⟨hu'.trans (mem_bbox hb).2.1, hv'.trans (mem_bbox hd).2.2⟩⟩

/-- At the earliest disagreement, the other partition must still have a block
running from the same start to at least this x-coordinate. -/
theorem impossible (h : Valid U P) (k : Valid U Q) (hx : x ∈ U)
    (hc : ∀ z ∈ U, letter P z = letter Q z)
    (hd : start P x ≠ start Q x)
    (hmin : ∀ z ∈ U, start P z ≠ start Q z → x.1 ≤ z.1)
    (hb : Between (start Q x).2 (start P x).2 x.2) : False := by
  let a := start P x
  have ha : a ∈ U := h.startU hx
  have hae : start Q a = a := start_other h hx hc
  have hne : group Q a ≠ group Q x := by
    intro he
    exact hd (hae.symm.trans (congrArg leftmost he))
  have hxa : x ∉ group Q a := by
    intro hxa
    exact hne (k.eqGroup (k.atPoint ha).1 hxa).symm
  have hdiff : ¬ group Q a ⊆ group P x := by
    intro hsub
    have he := Finset.eq_of_subset_of_card_le hsub
      (show (group P x).card ≤ (group Q a).card by
        rw [h.size _ (h.atPoint hx).1, k.size _ (k.atPoint ha).1])
    exact hxa (he.symm ▸ (h.atPoint hx).2)
  obtain ⟨q,hq,hq'⟩ := Finset.not_subset.mp hdiff
  have hqu := k.inU (k.atPoint ha).1 hq
  have hqx : x.1 ≤ q.1 := by
    apply hmin q hqu
    intro he
    exact hq' ((h.same hx hqu).mp
      ((hae.symm.trans ((k.same ha hqu).mpr hq)).trans he.symm))
  have hb1 : (x.1, a.2) ∈ region (group Q a) :=
    inRegion (k.atPoint ha).2 hq (k.atPoint ha).2 (k.atPoint ha).2
      (h.startSpec hx).2 hqx le_rfl le_rfl
  have hb2 : (x.1, a.2) ∈ region (group Q x) := by
    obtain ⟨hs,_⟩ := k.startSpec hx
    have hp := (k.atPoint hx).2
    rcases hb with ⟨l,r⟩ | ⟨l,r⟩
    · exact inRegion hp hp hs hp le_rfl le_rfl l r
    · exact inRegion hp hp hp hs le_rfl le_rfl l r
  exact Set.disjoint_left.mp (k.sep _ (k.atPoint ha).1 _ (k.atPoint hx).1 hne) hb1 hb2

theorem decode (h : Valid U P) (k : Valid U Q)
    (hc : ∀ z ∈ U, letter P z = letter Q z) : P = Q := by
  have hs : ∀ z ∈ U, start P z = start Q z := by
    by_contra! hn
    let diff := U.filter fun z => start P z ≠ start Q z
    have hd : diff.Nonempty := by
      obtain ⟨z,hz,hnz⟩ := hn
      exact ⟨z,Finset.mem_filter.mpr ⟨hz,hnz⟩⟩
    obtain ⟨p,hp,hmin⟩ := diff.exists_min_image Prod.fst hd
    obtain ⟨hpu,hne⟩ := Finset.mem_filter.mp hp
    rcases on_same_side hne (hc p hpu) with h1|h2
    · exact impossible h k hpu hc hne
        (fun z hz hz' => hmin z (Finset.mem_filter.mpr ⟨hz,hz'⟩)) h1
    · exact impossible k h hpu (fun z hz => (hc z hz).symm) hne.symm
        (fun z hz hz' => hmin z (Finset.mem_filter.mpr ⟨hz,hz'.symm⟩)) h2
  exact Finset.Subset.antisymm (h.subset k hs) (k.subset h fun z hz => (hs z hz).symm)

end Encoding

/-- At most three symbols per support point are needed for groups of four. -/
theorem card_partitions_le (U : Finset Pt) (M : Finset (Finset (Finset Pt)))
    (hU : ∀ P ∈ M, P.biUnion id = U)
    (h4 : ∀ P ∈ M, ∀ S ∈ P, S.card = 4)
    (hdis : ∀ P ∈ M, ∀ S ∈ P, ∀ T ∈ P, S ≠ T →
      Disjoint (Set.Icc (bbox S).1 (bbox S).2) (Set.Icc (bbox T).1 (bbox T).2)) :
    M.card ≤ 3^U.card := by
  classical
  let f : Encoding.Blocks → (↥U → Fin 3) := fun P x => Encoding.letter P x.val
  have hinj : Set.InjOn f (M : Set Encoding.Blocks) := by
    intro P hP Q hQ he
    exact Encoding.decode (U := U) ⟨hU P hP, h4 P hP, hdis P hP⟩
      ⟨hU Q hQ, h4 Q hQ, hdis Q hQ⟩ (fun z hz => congrFun he ⟨z,hz⟩)
  have hle := Finset.card_le_card_of_injOn (s := M)
    (t := Finset.univ) f (fun x _ => Finset.mem_univ _) hinj
  simpa [Fintype.card_fun] using hle

end G76

open scoped Finset
namespace G76

def Separated (G : Finset Rect) : Prop :=
  ∀ R ∈ G, ∀ T ∈ G, R ≠ T → Disjoint (Set.Icc R.1 R.2) (Set.Icc T.1 T.2)

/-- All ordered samples of length m. Repetitions are allowed. -/
noncomputable def draws (m : ℕ) (A : Finset Pt) : Finset (Fin m → Pt) :=
  Fintype.piFinset (fun _ : Fin m => A)

theorem card_draws (m : ℕ) (A : Finset Pt) : (draws m A).card = A.card^m :=
  Fintype.card_piFinset_const A m

end G76

/- Multiplicity of four-point witnesses for a rich rectangle. -/
namespace G76

/-- Split off t least elements with respect to any coordinate score. Ties
are allowed, because only weak comparisons with the remainder are needed. -/
private theorem cut_least (f : Pt → ℝ) (t : ℕ) (A : Finset Pt) (h : t ≤ A.card) :
    ∃ L B : Finset Pt, L ⊆ A ∧ B ⊆ A ∧ Disjoint L B ∧ L.card = t ∧ B.card+t = A.card ∧
      ∀ p ∈ L, ∀ q ∈ B, f p ≤ f q := by
  induction t generalizing A with
  | zero => exact ⟨∅, A, Finset.empty_subset _, Finset.Subset.refl _, by simp, rfl,
                    by simp, by simp⟩
  | succ t ih =>
    obtain ⟨p, hp, hmin⟩ := A.exists_min_image f (Finset.card_pos.mp (by omega))
    have hc := Finset.card_erase_add_one hp
    obtain ⟨L,B,hL,hB,hdis,hcard,hrem,hle⟩ := ih (A.erase p) (by omega)
    have hx : p ∉ L := fun hx => (Finset.mem_erase.mp (hL hx)).1 rfl
    have he := Finset.erase_subset p A
    refine ⟨insert p L,B,Finset.insert_subset hp (hL.trans he),hB.trans he,?_,
      by rw [Finset.card_insert_of_notMem hx,hcard],by omega,?_⟩
    · apply Finset.disjoint_left.mpr
      intro y hy hz
      rcases Finset.mem_insert.mp hy with rfl | hyl
      · exact (Finset.mem_erase.mp (hB hz)).1 rfl
      · exact Finset.disjoint_left.mp hdis hyl hz
    · intro y hy z hz
      rcases Finset.mem_insert.mp hy with rfl | hyl
      · exact hmin z (he (hB hz))
      · exact hle y hyl z hz

/-- The newly inserted element can be recovered by its membership in L. -/
private theorem split_insert {L B S T : Finset Pt} {p q : Pt} (hd : Disjoint L B)
    (hp : p ∈ L) (hq : q ∈ L) (hs : S ⊆ B) (ht : T ⊆ B)
    (he : insert p S = insert q T) : p = q ∧ S = T := by
  have hpq : p = q := by
    have h : p ∈ insert q T := he ▸ Finset.mem_insert_self p S
    exact (Finset.mem_insert.mp h).resolve_right
      (fun hpt => Finset.disjoint_left.mp hd hp (ht hpt))
  subst q
  have hep := congrArg (fun I : Finset Pt => I.erase p) he
  have hnS : p ∉ S := fun h => Finset.disjoint_left.mp hd hp (hs h)
  have hnT : p ∉ T := fun h => Finset.disjoint_left.mp hd hp (ht h)
  exact ⟨rfl, by simpa only [Finset.erase_insert hnS,Finset.erase_insert hnT] using hep⟩

/-- Choose one representative from each of four disjoint extreme groups.
The remaining core is in every chosen box, even for degenerate rectangles. -/
theorem many_four (A : Finset Pt) (R : Rect) (k t : ℕ) (ht : 0 < t) (hb : 4*t ≤ k)
    (hr : k ≤ (A.filter (fun p => p ∈ Set.Icc R.1 R.2)).card) :
    ∃ M : Finset (Finset Pt), t^4 ≤ M.card ∧ ∀ S ∈ M, S ⊆ A ∧ S.card = 4 ∧
      (∀ p ∈ S, p ∈ Set.Icc R.1 R.2) ∧
      k-4*t ≤ (A.filter (fun p => p ∈ Set.Icc (bbox S).1 (bbox S).2)).card := by
  let W := A.filter (fun p => p ∈ Set.Icc R.1 R.2)
  have hW : k ≤ W.card := hr
  obtain ⟨L,B,hL,hB,hLB,cL,cB,leL⟩ :=
    cut_least Prod.fst t W (by have := ht.ne'; omega)
  obtain ⟨H,C,hH,hC,hHC,cH,cC,leH⟩ :=
    cut_least (fun p => -p.1) t B (by omega)
  obtain ⟨D,E,hD,hE,hDE,cD,cE,leD⟩ :=
    cut_least Prod.snd t C (by omega)
  obtain ⟨U,F,hU,hF,_,cU,cF,leU⟩ :=
    cut_least (fun p => -p.2) t E (by omega)
  have subU {u : Pt} (hu : u ∈ U) : ({u} : Finset Pt) ⊆ E :=
    Finset.singleton_subset_iff.mpr (hU hu)
  have subD {d u : Pt} (hd : d ∈ D) (hu : u ∈ U) : ({d,u} : Finset Pt) ⊆ C :=
    Finset.insert_subset (hD hd) ((subU hu).trans hE)
  have subH {r d u : Pt} (hr : r ∈ H) (hd : d ∈ D) (hu : u ∈ U) :
      ({r,d,u} : Finset Pt) ⊆ B :=
    Finset.insert_subset (hH hr) ((subD hd hu).trans hC)
  let Q := L ×ˢ (H ×ˢ (D ×ˢ U))
  let g : Pt × Pt × Pt × Pt → Finset Pt := fun (l,r,d,u) => {l,r,d,u}
  have inj : Set.InjOn g (Q : Set (Pt × Pt × Pt × Pt)) := by
    rintro ⟨l,r,d,u⟩ hp ⟨l',r',d',u'⟩ hq he
    simp only [Finset.mem_coe, Q, Finset.mem_product] at hp hq
    obtain ⟨hl,hr,hd,hu⟩ := hp
    obtain ⟨hl',hr',hd',hu'⟩ := hq
    obtain ⟨rfl,he1⟩ := split_insert hLB hl hl' (subH hr hd hu) (subH hr' hd' hu') he
    obtain ⟨rfl,he2⟩ := split_insert hHC hr hr' (subD hd hu) (subD hd' hu') he1
    obtain ⟨rfl,he3⟩ := split_insert hDE hd hd' (subU hu) (subU hu') he2
    have : u = u' := Finset.singleton_inj.mp he3
    subst u'
    rfl
  refine ⟨Q.image g, ?_, ?_⟩
  · rw [Finset.card_image_iff.mpr inj]
    simp only [Q,Finset.card_product,cL,cH,cD,cU]
    simp [pow_succ, Nat.mul_assoc]
  intro S hs
  obtain ⟨⟨l,r,d,u⟩, hp, rfl⟩ := Finset.mem_image.mp hs
  simp only [Q, Finset.mem_product] at hp
  obtain ⟨hl,hr,hd,hu⟩ := hp
  change ({l,r,d,u} : Finset Pt) ⊆ A ∧ _
  have subW : ({l,r,d,u} : Finset Pt) ⊆ W :=
    Finset.insert_subset (hL hl) ((subH hr hd hu).trans hB)
  refine ⟨subW.trans (Finset.filter_subset _ _),?_,
    fun _ hz => (Finset.mem_filter.mp (subW hz)).2,?_⟩
  · have hnL : l ∉ ({r,d,u} : Finset Pt) :=
      fun h => Finset.disjoint_left.mp hLB hl (subH hr hd hu h)
    have hnH : r ∉ ({d,u} : Finset Pt) :=
      fun h => Finset.disjoint_left.mp hHC hr (subD hd hu h)
    have hnD : d ∉ ({u} : Finset Pt) :=
      fun h => Finset.disjoint_left.mp hDE hd (subU hu h)
    change ({l,r,d,u} : Finset Pt).card = 4
    rw [Finset.card_insert_of_notMem hnL,Finset.card_insert_of_notMem hnH,
        Finset.card_insert_of_notMem hnD,Finset.card_singleton]
  · have hcore : k - 4*t ≤ F.card := by omega
    refine hcore.trans (Finset.card_le_card ?_)
    intro p hp
    have pe := hF hp
    have pc := hE pe
    have pb := hC pc
    have hlp := leL l hl p pb
    have hpr : p.1 ≤ r.1 := neg_le_neg_iff.mp (leH r hr p pc)
    have hdp := leD d hd p pe
    have hpu : p.2 ≤ u.2 := neg_le_neg_iff.mp (leU u hu p hp)
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hB pb)).1,
      Encoding.inRegion (S := {l,r,d,u}) (a := l) (b := r) (c := d) (d := u)
        (by simp) (by simp) (by simp) (by simp) hlp hpr hdp hpu⟩

end G76

namespace G76

/-- Taking one of many four-point certificates per rectangle creates a product
of possibilities. Passing from the indexed choices to an unordered family
loses no multiplicity, since each nonempty block determines its rectangle. -/
theorem many_groups (A : Finset Pt) (G : Finset Rect) (b t : ℕ) (hd : Separated G)
    (hm : ∀ R ∈ G, ∃ M : Finset (Finset Pt), t^4 ≤ M.card ∧
      ∀ S ∈ M, S ⊆ A ∧ S.card = 4 ∧ (∀ p ∈ S, p ∈ Set.Icc R.1 R.2) ∧
        b ≤ (A.filter (fun p => p ∈ Set.Icc (bbox S).1 (bbox S).2)).card) :
    ∃ L : Finset (Finset (Finset Pt)), (t^4)^G.card ≤ L.card ∧
      ∀ P ∈ L, P.card = G.card ∧
        (∀ S ∈ P, S ⊆ A ∧ S.card = 4 ∧ (∃ R ∈ G, ∀ p ∈ S, p ∈ Set.Icc R.1 R.2) ∧
          b ≤ (A.filter (fun p => p ∈ Set.Icc (bbox S).1 (bbox S).2)).card) ∧
        ∀ S ∈ P, ∀ T ∈ P, S ≠ T →
          Disjoint (Set.Icc (bbox S).1 (bbox S).2) (Set.Icc (bbox T).1 (bbox T).2) := by
  classical
  have exactSize (R : ↥G) : ∃ M : Finset (Finset Pt), M.card = t^4 ∧
      ∀ S ∈ M, S ⊆ A ∧ S.card = 4 ∧ (∀ p ∈ S, p ∈ Set.Icc R.val.1 R.val.2) ∧
        b ≤ (A.filter (fun p => p ∈ Set.Icc (bbox S).1 (bbox S).2)).card := by
    obtain ⟨M, hc, hav⟩ := hm R.val R.property
    obtain ⟨M', hsub, hc'⟩ := Finset.exists_subset_card_eq hc
    exact ⟨M', hc', fun S hS => hav S (hsub hS)⟩
  choose M hsize hav using exactSize
  let F : Finset (↥G → Finset Pt) := Fintype.piFinset M
  let groups : (↥G → Finset Pt) → Finset (Finset Pt) := fun f => Finset.univ.image f
  have hF : F.card = (t^4)^G.card := by
    rw [show F = Fintype.piFinset M from rfl, Fintype.card_piFinset]
    simp [hsize]
  have hbelongs (f : ↥G → Finset Pt) (hf : f ∈ F) (R : ↥G) : f R ∈ M R :=
    Fintype.mem_piFinset.mp hf R
  have hne (f : ↥G → Finset Pt) (hf : f ∈ F) (R : ↥G) : (f R).Nonempty := by
    apply Finset.card_pos.mp
    rw [(hav _ _ (hbelongs f hf R)).2.1]
    decide
  have unique (f : ↥G → Finset Pt) (hf : f ∈ F) (g : ↥G → Finset Pt) (hg : g ∈ F)
      (R T : ↥G) (he : f R = g T) : R = T := by
    apply Subtype.ext
    by_contra hne'
    obtain ⟨p, hp⟩ := hne f hf R
    have hp' : p ∈ g T := he ▸ hp
    exact Set.disjoint_left.mp (hd R.val R.property T.val T.property hne')
      ((hav _ _ (hbelongs f hf R)).2.2.1 p hp)
      ((hav _ _ (hbelongs g hg T)).2.2.1 p hp')
  have hinj : Set.InjOn groups (F : Set (↥G → Finset Pt)) := by
    intro f hf g hg he
    funext R
    have hR : f R ∈ groups g := he ▸ Finset.mem_image_of_mem f (Finset.mem_univ R)
    obtain ⟨T, _, hT⟩ := Finset.mem_image.mp hR
    have hRT := unique f hf g hg R T hT.symm
    exact hT.symm.trans (congrArg g hRT.symm)
  refine ⟨F.image groups, ?_, ?_⟩
  · rw [Finset.card_image_iff.mpr hinj, hF]
  · intro P hp
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hp
    refine ⟨?_, ?_, ?_⟩
    · have hfi : Set.InjOn f (↑(Finset.univ : Finset ↥G) : Set ↥G) :=
        fun R _ T _ he => unique f hf f hf R T he
      unfold groups
      rw [Finset.card_image_iff.mpr hfi]
      simp
    · intro S hS
      obtain ⟨R, _, rfl⟩ := Finset.mem_image.mp hS
      obtain ⟨ha, hc, hr, hb⟩ := hav _ _ (hbelongs f hf R)
      exact ⟨ha, hc, ⟨R.val, R.property, hr⟩, hb⟩
    · intro S hS T hT hst
      obtain ⟨R, _, rfl⟩ := Finset.mem_image.mp hS
      obtain ⟨Q, _, rfl⟩ := Finset.mem_image.mp hT
      have hn : R.val ≠ Q.val := fun he => hst (congrArg f (Subtype.ext he))
      have hr := bbox_minimal (hne f hf R) (hav _ _ (hbelongs f hf R)).2.2.1
      have hq := bbox_minimal (hne f hf Q) (hav _ _ (hbelongs f hf Q)).2.2.1
      exact Disjoint.mono hr hq (hd R.val R.property Q.val Q.property hn)

end G76

open scoped Finset
namespace G76

/-- A certificate consists of s unordered four-element sets. The boxes,
not just the sets, must be disjoint and each box contains b inputs. -/
def Qualified (A : Finset Pt) (b s : ℕ) (P : Finset (Finset Pt)) : Prop :=
  P.card = s ∧
  (∀ S ∈ P, S ⊆ A ∧ S.card = 4 ∧ b ≤ (A.filter (fun p =>
    p ∈ Set.Icc (bbox S).1 (bbox S).2)).card) ∧
  ∀ S ∈ P, ∀ T ∈ P, S ≠ T →
    Disjoint (Set.Icc (bbox S).1 (bbox S).2) (Set.Icc (bbox T).1 (bbox T).2)

noncomputable def certificates (A : Finset Pt) (b s : ℕ) := by
  classical
  exact (A.powersetCard 4).powerset.filter (Qualified A b s)

theorem mem_cert {A : Finset Pt} {b s : ℕ} {P : Finset (Finset Pt)} :
    P ∈ certificates A b s ↔ Qualified A b s P := by
  classical
  refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨?_,h⟩⟩
  refine Finset.mem_powerset.mpr ?_
  intro S hS
  exact Finset.mem_powersetCard.mpr ⟨(h.2.1 S hS).1, (h.2.1 S hS).2.1⟩

theorem count_cert (A : Finset Pt) (b s : ℕ) :
    (certificates A b s).card ≤ A.card.choose (4*s) * 3^(4*s) := by
  classical
  let M := certificates A b s
  have support (P : Finset (Finset Pt)) (hP : P ∈ M) :
      P.biUnion id ∈ A.powersetCard (4*s) := by
    obtain ⟨hsize, four, sep⟩ := mem_cert.mp hP
    apply Finset.mem_powersetCard.mpr
    constructor
    · intro p hp
      obtain ⟨S, hS, h⟩ := Finset.mem_biUnion.mp hp
      exact (four S hS).1 h
    · have pd : (P : Set (Finset Pt)).PairwiseDisjoint id := by
        intro S hS T hT hne
        apply Finset.disjoint_left.mpr
        intro p hp hq
        exact Set.disjoint_left.mp (sep S hS T hT hne) (mem_bbox hp) (mem_bbox hq)
      rw [Finset.card_biUnion pd]
      calc
        _ = ∑ _S ∈ P, (4 : ℕ) := Finset.sum_congr rfl (fun S hS => (four S hS).2.1)
        _ = 4*s := by simp [hsize, Nat.mul_comm]
  have bound : M.card ≤ 3^(4*s) * (A.powersetCard (4*s)).card := by
    refine Finset.card_le_mul_card_image_of_maps_to
      (f := fun P : Finset (Finset Pt) => P.biUnion id) support _ ?_
    intro U hU
    rw [← (Finset.mem_powersetCard.mp hU).2]
    let L := M.filter (fun P => P.biUnion id = U)
    have hL (P : Finset (Finset Pt)) (hp : P ∈ L) : Qualified A b s P :=
      mem_cert.mp (Finset.mem_filter.mp hp).1
    exact card_partitions_le U L (fun _ hp => (Finset.mem_filter.mp hp).2)
      (fun P hp S hS => ((hL P hp).2.1 S hS).2.1) (fun P hp => (hL P hp).2.2)
  rw [Finset.card_powersetCard, Nat.mul_comm] at bound
  exact bound

def Escapes {m : ℕ} (u : Fin m → Pt) (P : Finset (Finset Pt)) : Prop :=
  ∀ S ∈ P, ∀ i, u i ∉ Set.Icc (bbox S).1 (bbox S).2

open scoped Classical in
theorem avoid_cert (m : ℕ) {A : Finset Pt} {P : Finset (Finset Pt)}
    {b s : ℕ} (h : Qualified A b s P) :
    ((draws m A).bipartiteBelow Escapes P).card ≤ (A.card-b*s)^m := by
  let Y := fun S : Finset Pt => A.filter (fun p => p ∈ Set.Icc (bbox S).1 (bbox S).2)
  have ha : P.biUnion Y ⊆ A := by
    intro p hp
    obtain ⟨S, _, hs⟩ := Finset.mem_biUnion.mp hp
    exact (Finset.mem_filter.mp hs).1
  have hd : (P : Set (Finset Pt)).PairwiseDisjoint Y := by
    intro S hS T hT hne
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact Set.disjoint_left.mp (h.2.2 S hS T hT hne)
      (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2
  have hb : b*s ≤ (P.biUnion Y).card := by
    rw [Finset.card_biUnion hd]
    calc
      _ = ∑ _S ∈ P, b := by simp [h.1, Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun S hS => (h.2.1 S hS).2.2)
  have hsub : (draws m A).bipartiteBelow Escapes P ⊆ draws m (A \ P.biUnion Y) := by
    intro u hu
    obtain ⟨hua, he⟩ := Finset.mem_filter.mp hu
    apply Fintype.mem_piFinset.mpr
    intro i
    refine Finset.mem_sdiff.mpr ⟨Fintype.mem_piFinset.mp hua i, ?_⟩
    intro hi
    obtain ⟨S, hS, h'⟩ := Finset.mem_biUnion.mp hi
    exact he S hS i (Finset.mem_filter.mp h').2
  apply (Finset.card_le_card hsub).trans
  rw [card_draws, Finset.card_sdiff_of_subset ha]
  exact Nat.pow_le_pow_left (Nat.sub_le_sub_left hb _) _

theorem few_certificates {k s t m : ℕ} (A : Finset Pt)
    (hlt : A.card.choose (4*s) * 3^(4*s) * (A.card - (k-4*t)*s)^m <
      A.card^m * (t^4)^s) :
    ∃ u ∈ draws m A, ∀ L : Finset (Finset (Finset Pt)), (t^4)^s ≤ L.card →
      (∀ P ∈ L, Qualified A (k-4*t) s P) → ¬ ∀ P ∈ L, Escapes u P := by
  classical
  let M := certificates A (k-4*t) s
  by_contra! hn
  have lower (u : Fin m → Pt) (hu : u ∈ draws m A) :
      (t^4)^s ≤ (M.bipartiteAbove Escapes u).card := by
    obtain ⟨L,hL,hp,he⟩ := hn u hu
    exact hL.trans (Finset.card_le_card (fun P hP =>
      Finset.mem_filter.mpr ⟨mem_cert.mpr (hp P hP), he P hP⟩))
  have upper (P : Finset (Finset Pt)) (hP : P ∈ M) :
      ((draws m A).bipartiteBelow Escapes P).card ≤ (A.card-(k-4*t)*s)^m :=
    avoid_cert m (mem_cert.mp hP)
  have double := Finset.card_mul_le_card_mul Escapes lower upper
  rw [card_draws] at double
  exact (not_lt_of_ge (double.trans (Nat.mul_le_mul_right _ (count_cert A _ _)))) hlt

end G76

namespace G76

/- Integer-weighted inputs can be represented by distinct unweighted points.
For a closed x-interval [l,u], the transformed endpoints are its strict lower
prefix mass and its weak upper prefix mass minus one. Equal x-coordinates may
reuse the same integer slots because their y-coordinates are distinct. -/

namespace Slots

variable (P : Finset Pt) (w : Pt → ℕ)

noncomputable def before (x : ℝ) := ∑ p ∈ P.filter (fun p => p.1 < x), w p
noncomputable def through (x : ℝ) := ∑ p ∈ P.filter (fun p => p.1 ≤ x), w p

theorem before_mono {x y : ℝ} (h : x ≤ y) : before P w x ≤ before P w y := by
  apply Finset.sum_le_sum_of_subset
  intro p hp
  obtain ⟨hP,hx⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hP,hx.trans_le h⟩

theorem through_mono {x y : ℝ} (h : x ≤ y) : through P w x ≤ through P w y := by
  apply Finset.sum_le_sum_of_subset
  intro p hp
  obtain ⟨hP,hx⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hP,hx.trans h⟩

theorem gap {x y : ℝ} (h : x < y) : through P w x ≤ before P w y := by
  apply Finset.sum_le_sum_of_subset
  intro p hp
  obtain ⟨hP,hx⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hP,hx.trans_lt h⟩

theorem space {p : Pt} (hp : p ∈ P) : before P w p.1 + w p ≤ through P w p.1 := by
  let T := P.filter (fun q => q.1 < p.1)
  have hn : p ∉ T := by simp [T]
  have sub : insert p T ⊆ P.filter (fun q => q.1 ≤ p.1) := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hm
    · exact Finset.mem_filter.mpr ⟨hp,le_rfl⟩
    · obtain ⟨hP,hx⟩ := Finset.mem_filter.mp hm
      exact Finset.mem_filter.mpr ⟨hP,hx.le⟩
  have h := Finset.sum_le_sum_of_subset (f := w) sub
  rw [Finset.sum_insert hn, Nat.add_comm] at h
  exact h

theorem ordered {l u x : ℝ} (hl : (before P w l : ℝ) ≤ x)
    (hu : x ≤ (through P w u : ℝ) - 1) : l ≤ u := by
  by_contra h
  have hgap : (through P w u : ℝ) ≤ (before P w l : ℝ) :=
    Nat.cast_le.mpr (gap P w (lt_of_not_ge h))
  exact (lt_irrefl x) ((hu.trans_lt (sub_lt_self _ zero_lt_one)).trans_le (hgap.trans hl))

noncomputable def block (p : Pt) : Finset Pt :=
  (Finset.range (w p)).image (fun i => (↑(before P w p.1 + i), p.2))

noncomputable def expand (R : Rect) : Rect :=
  ((↑(before P w R.1.1), R.1.2), ((through P w R.2.1 : ℝ) - 1, R.2.2))

theorem block_size (p : Pt) : (block P w p).card = w p := by
  unfold block
  have hi : Function.Injective (fun i : ℕ => ((↑(before P w p.1 + i) : ℝ), p.2)) := by
    intro i j h
    exact Nat.add_left_cancel (Nat.cast_injective (congrArg Prod.fst h))
  rw [Finset.card_image_of_injective _ hi, Finset.card_range]

theorem position {p a : Pt} (hp : p ∈ P) (ha : a ∈ block P w p) :
    (before P w p.1 : ℝ) ≤ a.1 ∧ a.1 ≤ (through P w p.1 : ℝ) - 1 ∧ a.2 = p.2 := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
  have hi' := Finset.mem_range.mp hi
  have hh : before P w p.1 + i + 1 ≤ through P w p.1 :=
    le_trans (by omega) (space P w hp)
  refine ⟨Nat.cast_le.mpr (Nat.le_add_right _ _), ?_, rfl⟩
  apply le_sub_iff_add_le.mpr
  change (↑(before P w p.1 + i) : ℝ) + 1 ≤ ↑(through P w p.1)
  exact_mod_cast hh

theorem block_disjoint {p q : Pt} (hp : p ∈ P) (hq : q ∈ P) (hn : p ≠ q) :
    Disjoint (block P w p) (block P w q) := by
  refine Finset.disjoint_left.mpr ?_
  intro a hap haq
  obtain ⟨lp,up,yp⟩ := position P w hp hap
  obtain ⟨lq,uq,yq⟩ := position P w hq haq
  exact hn (Prod.ext (le_antisymm (ordered P w lp uq) (ordered P w lq up)) (yp.symm.trans yq))

theorem union_card {T : Finset Pt} (ht : T ⊆ P) :
    (T.biUnion (block P w)).card = ∑ p ∈ T, w p := by
  have pd : (T : Set Pt).PairwiseDisjoint (block P w) :=
    fun _ hp _ hq hn => block_disjoint P w (ht hp) (ht hq) hn
  rw [Finset.card_biUnion pd]
  exact Finset.sum_congr rfl fun p _ => block_size P w p

theorem block_iff {p a : Pt} (hp : p ∈ P) (ha : a ∈ block P w p) (R : Rect) :
    a ∈ Set.Icc (expand P w R).1 (expand P w R).2 ↔ p ∈ Set.Icc R.1 R.2 := by
  obtain ⟨lp,up,yp⟩ := position P w hp ha
  constructor
  · intro h
    exact ⟨⟨ordered P w h.1.1 up,yp ▸ h.1.2⟩, ⟨ordered P w lp h.2.1,yp ▸ h.2.2⟩⟩
  · intro h
    have h1 : (before P w R.1.1 : ℝ) ≤ a.1 :=
      le_trans (Nat.cast_le.mpr (before_mono P w h.1.1)) lp
    have h2 : a.1 ≤ (through P w R.2.1 : ℝ) - 1 :=
      up.trans (sub_le_sub (Nat.cast_le.mpr (through_mono P w h.2.1)) le_rfl)
    exact ⟨⟨h1,yp.symm ▸ h.1.2⟩, ⟨h2,yp.symm ▸ h.2.2⟩⟩

theorem expand_disjoint {R T : Rect} (hd : Disjoint (Set.Icc R.1 R.2) (Set.Icc T.1 T.2)) :
    Disjoint (Set.Icc (expand P w R).1 (expand P w R).2)
      (Set.Icc (expand P w T).1 (expand P w T).2) := by
  refine Set.disjoint_left.mpr ?_
  intro a hr ht
  have hR : (max R.1.1 T.1.1,a.2) ∈ Set.Icc R.1 R.2 := by
    exact ⟨⟨le_max_left _ _,hr.1.2⟩,
      ⟨max_le (ordered P w hr.1.1 hr.2.1) (ordered P w ht.1.1 hr.2.1),hr.2.2⟩⟩
  apply Set.disjoint_left.mp hd hR
  exact ⟨⟨le_max_right _ _,ht.1.2⟩,
      ⟨max_le (ordered P w hr.1.1 ht.2.1) (ordered P w ht.1.1 ht.2.1),ht.2.2⟩⟩

end Slots

open Slots in
theorem lift_weights (P : Finset Pt) (w : Pt → ℕ) :
    ∃ (A : Finset Pt) (f : Rect → Rect) (g : Pt → Pt), A.card = ∑ p ∈ P, w p ∧
      (∀ R : Rect, (∑ p ∈ P.filter (fun p => p ∈ Set.Icc R.1 R.2), w p) ≤
        (A.filter (fun p => p ∈ Set.Icc (f R).1 (f R).2)).card) ∧
      (∀ R : Rect, ∀ a ∈ A, a ∈ Set.Icc (f R).1 (f R).2 → g a ∈ Set.Icc R.1 R.2) ∧
      (∀ R T : Rect, Disjoint (Set.Icc R.1 R.2) (Set.Icc T.1 T.2) →
        Disjoint (Set.Icc (f R).1 (f R).2) (Set.Icc (f T).1 (f T).2)) := by
  classical
  let A := P.biUnion (block P w)
  have hh : ∀ a ∈ A, ∃ p ∈ P, a ∈ block P w p := fun _ ha => Finset.mem_biUnion.mp ha
  choose! g hg ha using hh
  refine ⟨A,expand P w,g,union_card P w (Finset.Subset.refl _),?_,?_,?_⟩
  · intro R
    rw [← union_card P w (Finset.filter_subset _ _)]
    apply Finset.card_le_card
    intro a h
    obtain ⟨p,hp,hap⟩ := Finset.mem_biUnion.mp h
    obtain ⟨hpP,hpr⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨p,hpP,hap⟩,
      (block_iff P w hpP hap R).mpr hpr⟩
  · exact fun R a h => (block_iff P w (hg a h) (ha a h) R).mp
  · exact fun _ _ => expand_disjoint P w

end G76

/- ## 2. Integer weights and general position -/

namespace G76
/-- Expand an integer weight into separate labelled copies. -/
noncomputable def taggedBoxes (F : Finset Rect) (v : Rect → ℕ) : Finset (Rect × ℕ) :=
  F.biUnion fun R => (Finset.range (v R)).image fun j => (R,j)

private theorem tagged_mem {F : Finset Rect} {v : Rect → ℕ} {R : Rect} {j : ℕ} :
    (R,j) ∈ taggedBoxes F v ↔ R ∈ F ∧ j < v R := by
  simp [taggedBoxes]

private theorem tagged_card (F : Finset Rect) (v : Rect → ℕ) :
    (taggedBoxes F v).card = ∑ R ∈ F, v R := by
  have hpd : (↑F : Set Rect).PairwiseDisjoint
      (fun R => (Finset.range (v R)).image fun j => (R,j)) := by
    intro R _ T _ hne
    apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨b,_,he⟩ := Finset.mem_image.mp hj
    exact hne (congrArg Prod.fst he.symm)
  rw [taggedBoxes, Finset.card_biUnion hpd]
  apply Finset.sum_congr rfl
  intro R _
  rw [Finset.card_image_of_injective _ (show Function.Injective (fun j : ℕ => (R,j))
    from fun _ _ he => congrArg Prod.snd he), Finset.card_range]

private theorem tagged_depth (F : Finset Rect) (v : Rect → ℕ) (p : Pt) :
    ((taggedBoxes F v).filter (fun i => p ∈ Set.Icc i.1.1 i.1.2)).card =
      ∑ R ∈ F.filter (fun R => p ∈ Set.Icc R.1 R.2), v R := by
  rw [← tagged_card]
  congr 1
  ext ⟨R,j⟩
  simp only [Finset.mem_filter, tagged_mem]
  exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩, fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩

/-- Only finitely many membership patterns can be realized by points. -/
private theorem max_pattern (F : Finset Rect) (v : Rect → ℕ) :
    ∃ p : Pt, ∀ z : Pt,
      (∑ R ∈ F.filter (fun R => z ∈ Set.Icc R.1 R.2), v R) ≤
      (∑ R ∈ F.filter (fun R => p ∈ Set.Icc R.1 R.2), v R) := by
  classical
  let pattern (p : Pt) := F.filter (fun R => p ∈ Set.Icc R.1 R.2)
  let candidates := F.powerset.filter (fun T => ∃ p : Pt, T = pattern p)
  have ok (p : Pt) : pattern p ∈ candidates :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),p,rfl⟩
  obtain ⟨T,hT,hmax⟩ := candidates.exists_max_image (fun G => ∑ R ∈ G, v R)
    (show candidates.Nonempty from ⟨_,ok (0,0)⟩)
  obtain ⟨p,rfl⟩ := (Finset.mem_filter.mp hT).2
  exact ⟨p,fun z => hmax _ (ok z)⟩

theorem depth_weighted_local {K : ℕ} (F : Finset Rect)
    (hp : ∀ (E : Finset (Rect × ℕ)) (D : ℕ), (∀ i ∈ E, i.1 ∈ F) →
      (∀ i ∈ E, i.1.1 ≤ i.1.2) →
      (∀ p : Pt, (E.filter (fun i => p ∈ Set.Icc i.1.1 i.1.2)).card ≤ D) →
      ∃ I ⊆ E, (∀ i ∈ I, ∀ j ∈ I, i ≠ j →
        Disjoint (Set.Icc i.1.1 i.1.2) (Set.Icc j.1.1 j.1.2)) ∧ E.card ≤ K * I.card * D)
    (ho : ∀ R ∈ F, R.1 ≤ R.2) (d : ℕ)
    (hd : ∀ G ⊆ F, Separated G → G.card ≤ d) (v : Rect → ℕ) :
    ∃ p : Pt, (∑ R ∈ F, v R) ≤ (K*d) *
      (∑ R ∈ F.filter (fun R => p ∈ Set.Icc R.1 R.2), v R) := by
  obtain ⟨p,hpmax⟩ := max_pattern F v
  let E := taggedBoxes F v
  let D := ∑ R ∈ F.filter (fun R => p ∈ Set.Icc R.1 R.2), v R
  have hf (i : Rect × ℕ) (hi : i ∈ E) : i.1 ∈ F := (tagged_mem.mp hi).1
  have he (i : Rect × ℕ) (hi : i ∈ E) : i.1.1 ≤ i.1.2 := ho _ (hf i hi)
  have hD (z : Pt) : (E.filter (fun i => z ∈ Set.Icc i.1.1 i.1.2)).card ≤ D :=
    (tagged_depth F v z).trans_le (hpmax z)
  obtain ⟨I,hI,hsep,hcard⟩ := hp E D hf he hD
  have hinj : Set.InjOn Prod.fst (↑I : Set (Rect × ℕ)) := by
    intro i hi j hj hij
    by_contra hne
    have h1 : i.1.1 ∈ Set.Icc i.1.1 i.1.2 := ⟨le_rfl,he _ (hI hi)⟩
    have h2 : i.1.1 ∈ Set.Icc j.1.1 j.1.2 := by
      rw [show i.1 = j.1 from hij]
      exact ⟨le_rfl,he _ (hI hj)⟩
    exact Set.disjoint_left.mp (hsep _ hi _ hj hne) h1 h2
  have hsub : I.image Prod.fst ⊆ F := by
    intro R hR
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hR
    exact hf _ (hI hi)
  have hs : Separated (I.image Prod.fst) := by
    intro R hR T hT hne
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hR
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hT
    exact hsep _ hi _ hj (fun hij => hne (congrArg Prod.fst hij))
  have hId : I.card ≤ d := by
    rw [← Finset.card_image_iff.mpr hinj]
    exact hd _ hsub hs
  refine ⟨p, ?_⟩
  rw [← tagged_card]
  exact hcard.trans (Nat.mul_le_mul_right D (Nat.mul_le_mul_left K hId))

end G76

/- Convert a weighted depth inequality to a finite multicover.
All multiplicities and potentials are natural numbers. -/
namespace G76

def DepthAt (F : Finset Rect) (r : ℕ) : Prop :=
  ∀ v : Rect → ℕ, ∃ p : Pt, (∑ R ∈ F, v R) ≤
    r * (∑ R ∈ F.filter (fun R => p ∈ Set.Icc R.1 R.2), v R)

/-- Add one occurrence of p and count it against a predicate. -/
private theorem sum_increment (P : Finset Pt) (w : Pt → ℕ) (p : Pt)
    (B : Pt → Prop) [DecidablePred B] :
    (∑ x ∈ (insert p P).filter B,
      ((if x ∈ P then w x else 0) + (if p = x then 1 else 0))) =
    (∑ x ∈ P.filter B, w x) + if B p then 1 else 0 := by
  have hh : ((insert p P).filter B).filter (fun x => x ∈ P) = P.filter B := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · exact fun h => ⟨h.2,h.1.2⟩
    · exact fun h => ⟨⟨Or.inr h.1,h.2⟩,h.1⟩
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, hh, Finset.sum_ite_eq]
  simp

/-- If at least a 1/r share of the old potential is hit, then doubling the
unhit weights grows the potential by at most (2r-1)/r. -/
private theorem potential_next (m r n V H W : ℕ) (h : V ≤ r * H)
    (he : W + H = V + V)
    (hv : V * (2*r)^m ≤ n * (2*r-1)^m * 2^m) :
    W * (2*r)^(m+1) ≤ n * (2*r-1)^(m+1) * 2^(m+1) := by
  have aux := congrArg (fun z => r * z) he
  change r * (W + H) = r * (V + V) at aux
  rw [Nat.mul_add, Nat.mul_add] at aux
  have step : W * (2*r) ≤ V * (2*r-1) * 2 := by
    rw [Nat.mul_sub, Nat.mul_one, Nat.mul_left_comm W 2 r, Nat.mul_left_comm V 2 r,
        Nat.mul_comm W r, Nat.mul_comm V r]
    omega
  calc
    _ = W * (2*r) * (2*r)^m := by rw [pow_succ]; ac_rfl
    _ ≤ V * (2*r-1) * 2 * (2*r)^m := Nat.mul_le_mul_right _ step
    _ = V * (2*r)^m * (2*r-1) * 2 := by ac_rfl
    _ ≤ n * (2*r-1)^m * 2^m * (2*r-1) * 2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hv)
    _ = _ := by rw [pow_succ, pow_succ]; ac_rfl

/-- After m steps, the weight of R is 2 to the number of misses of R.
We state this invariant multiplicatively to avoid truncated subtraction. -/
private theorem weighted_steps (F : Finset Rect) (r : ℕ) (h : DepthAt F r) (m : ℕ) :
    ∃ (P : Finset Pt) (w : Pt → ℕ) (v : Rect → ℕ),
      (∑ p ∈ P, w p) = m ∧
      (∀ R ∈ F, v R * 2^(∑ p ∈ P.filter (fun p => p ∈ Set.Icc R.1 R.2), w p) = 2^m) ∧
      (∑ R ∈ F, v R) * (2*r)^m ≤ F.card * (2*r-1)^m * 2^m := by
  induction m with
  | zero =>
    refine ⟨∅, fun _ => 0, fun _ => 1, ?_, ?_, ?_⟩ <;> simp
  | succ m ih =>
    obtain ⟨P,w,v,hP,hi,hv⟩ := ih
    obtain ⟨p,hp⟩ := h v
    let w' := fun x : Pt => (if x ∈ P then w x else 0) + (if p = x then 1 else 0)
    let v' := fun R : Rect => if p ∈ Set.Icc R.1 R.2 then v R else 2 * v R
    refine ⟨insert p P,w',v',?_,?_,?_⟩
    · simpa [hP, w'] using sum_increment P w p (fun _ => True)
    · intro R hR
      dsimp only [w',v']
      rw [sum_increment]
      by_cases hin : p ∈ Set.Icc R.1 R.2
      · rw [if_pos hin, if_pos hin, pow_succ, ← Nat.mul_assoc, hi R hR, pow_succ]
      · rw [if_neg hin, if_neg hin, Nat.add_zero, Nat.mul_assoc, hi R hR, pow_succ, Nat.mul_comm]
    · refine potential_next _ _ _ _ _ _ hp ?_ hv
      rw [Finset.sum_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro R _
      dsimp only [v']
      split <;> simp [two_mul]

end G76

open scoped Finset
namespace G76

/-- Every member gets at least q copies of input points, repeated points allowed. -/
def Multicover (F : Finset Rect) (P : Finset Pt) (w : Pt → ℕ) (q : ℕ) : Prop :=
  ∀ R ∈ F, q ≤ ∑ p ∈ P.filter (fun p => p ∈ Set.Icc R.1 R.2), w p

def AtMost (F : Finset Rect) (d : ℕ) : Prop := ∀ G ⊆ F, Separated G → G.card ≤ d

def Hits (F : Finset Rect) (N : Finset Pt) : Prop :=
  ∀ R ∈ F, ∃ p ∈ N, p ∈ Set.Icc R.1 R.2

noncomputable def remains (F : Finset Rect) (N : Finset Pt) : Finset Rect :=
  F.filter (fun R => ∀ p ∈ N, p ∉ Set.Icc R.1 R.2)

theorem hits_union {F : Finset Rect} {S T : Finset Pt} (hh : Hits (remains F S) T) :
    Hits F (S ∪ T) := by
  intro R hR
  by_cases hm : ∀ p ∈ S, p ∉ Set.Icc R.1 R.2
  · obtain ⟨p,hp,hq⟩ := hh R (Finset.mem_filter.mpr ⟨hR,hm⟩)
    exact ⟨p,Finset.mem_union.mpr (.inr hp),hq⟩
  · push Not at hm
    obtain ⟨p,hp,hq⟩ := hm
    exact ⟨p,Finset.mem_union.mpr (.inl hp),hq⟩

/-- The geometric input to the iteration. -/
def DepthControl (K : ℕ) : Prop :=
  ∀ (F : Finset Rect), (∀ R ∈ F, R.1 ≤ R.2) →
    ∀ d : ℕ, AtMost F d → DepthAt F (K*d)

end G76

/- General-position reduction for finite indexed families of closed rectangles.
Replace each endpoint by its rank, putting starts before ends if coordinates
coincide. This preserves every weak comparison of a start with an end. -/
namespace G76

/-- Along a fixed axis every interval has positive length, no two starts
coincide, no two ends coincide, and no start coincides with an end. -/
def AxisRegular (F : Finset Rect) (x : Pt → ℝ) : Prop :=
  (∀ R ∈ F, x R.1 < x R.2) ∧
  (∀ R ∈ F, ∀ T ∈ F, x R.1 = x T.1 → R = T) ∧
  (∀ R ∈ F, ∀ T ∈ F, x R.2 = x T.2 → R = T) ∧
  (∀ R ∈ F, ∀ T ∈ F, x R.1 ≠ x T.2)

/-- Comparable input rectangles must be copies of one another. -/
def AntiOrig (E : Finset (Rect × ℕ)) : Prop :=
  ∀ i ∈ E, ∀ j ∈ E, i.1.1 ≤ j.1.1 → j.1.2 ≤ i.1.2 → i.1 = j.1

namespace EndRank
abbrev Idx := Rect × ℕ
abbrev Key := ℝ ×ₗ (ℕ ×ₗ ℕ)
variable {E : Finset Idx} {i j : Idx} {T : Finset Key} {a b : Key}

noncomputable def rank (T : Finset Key) (a : Key) : ℝ :=
  ((T.filter (fun b => b < a)).card : ℝ)

theorem rank_lt (ha : a ∈ T) (hab : a < b) : rank T a < rank T b := by
  apply Nat.cast_lt.mpr
  apply Finset.card_lt_card
  constructor
  · intro z hz
    obtain ⟨ht,hl⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨ht, hl.trans hab⟩
  · intro h
    exact (lt_irrefl a) (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨ha,hab⟩))).2

theorem rank_inj (ha : a ∈ T) (hb : b ∈ T) (h : rank T a = rank T b) : a = b := by
  rcases lt_trichotomy a b with hl|he|hg
  · exact ((rank_lt ha hl).ne h).elim
  · exact he
  · exact ((rank_lt hb hg).ne h.symm).elim

noncomputable def label (E : Finset Idx) (i : Idx) : ℕ :=
  if h : i ∈ E then (Fintype.equivFin ↥E ⟨i,h⟩).val else 0

theorem label_inj (hi : i ∈ E) (hj : j ∈ E) (h : label E i = label E j) : i = j := by
  simp only [label, dif_pos hi, dif_pos hj] at h
  exact congrArg Subtype.val ((Fintype.equivFin ↥E).injective (Fin.ext h))

noncomputable def lo (E : Finset Idx) (x : Pt → ℝ) (i : Idx) : Key :=
  toLex (x i.1.1, toLex (0, label E i))
noncomputable def hi (E : Finset Idx) (x : Pt → ℝ) (i : Idx) : Key :=
  toLex (x i.1.2, toLex (1, label E i))

noncomputable def keys (E : Finset Idx) (x : Pt → ℝ) :=
  E.image (lo E x) ∪ E.image (hi E x)

noncomputable def lower (E : Finset Idx) (x : Pt → ℝ) (i : Idx) : ℝ :=
  rank (keys E x) (lo E x i)
noncomputable def upper (E : Finset Idx) (x : Pt → ℝ) (i : Idx) : ℝ :=
  rank (keys E x) (hi E x i)

variable (x : Pt → ℝ)

theorem in_lo (h : i ∈ E) : lo E x i ∈ keys E x :=
  Finset.mem_union.mpr (.inl (Finset.mem_image_of_mem _ h))

theorem in_hi (h : i ∈ E) : hi E x i ∈ keys E x :=
  Finset.mem_union.mpr (.inr (Finset.mem_image_of_mem _ h))

theorem lower_inj (ha : i ∈ E) (hb : j ∈ E)
    (h : lower E x i = lower E x j) : i = j := by
  have he := rank_inj (in_lo x ha) (in_lo x hb) h
  exact label_inj ha hb (congrArg (fun z : Key => (ofLex (ofLex z).2).2) he)

theorem upper_inj (ha : i ∈ E) (hb : j ∈ E)
    (h : upper E x i = upper E x j) : i = j := by
  have he := rank_inj (in_hi x ha) (in_hi x hb) h
  exact label_inj ha hb (congrArg (fun z : Key => (ofLex (ofLex z).2).2) he)

theorem lower_ne_upper (ha : i ∈ E) (hb : j ∈ E) :
    lower E x i ≠ upper E x j := by
  intro h
  have he := rank_inj (in_lo x ha) (in_hi x hb) h
  exact Nat.zero_ne_one (congrArg (fun z : Key => (ofLex (ofLex z).2).1) he)

theorem preserve (ha : i ∈ E) (h : x i.1.1 ≤ x j.1.2) : lower E x i < upper E x j := by
  apply rank_lt (in_lo x ha)
  apply Prod.Lex.toLex_lt_toLex.mpr
  rcases lt_or_eq_of_le h with hl|he
  · exact Or.inl hl
  · exact Or.inr ⟨he, Prod.Lex.toLex_lt_toLex.mpr (.inl (Nat.zero_lt_one))⟩

theorem reflect (hb : j ∈ E) (h : lower E x i ≤ upper E x j) : x i.1.1 ≤ x j.1.2 := by
  by_contra! hn
  have he : hi E x j < lo E x i := Prod.Lex.toLex_lt_toLex.mpr (.inl hn)
  exact (not_lt_of_ge h) (rank_lt (in_hi x hb) he)

noncomputable def box (E : Finset Idx) (i : Idx) : Rect :=
  ((lower E Prod.fst i, lower E Prod.snd i), (upper E Prod.fst i, upper E Prod.snd i))

theorem box_inj : Set.InjOn (box E) (↑E : Set Idx) := by
  intro i ha j hb h
  exact lower_inj Prod.fst ha hb (congrArg (fun R : Rect => R.1.1) h)

theorem regular (h : ∀ i ∈ E, i.1.1 ≤ i.1.2)
    (le : ∀ a b : Pt, a ≤ b → x a ≤ x b)
    (l : ∀ i, x (box E i).1 = lower E x i)
    (u : ∀ i, x (box E i).2 = upper E x i) :
    AxisRegular (E.image (box E)) x := by
  refine ⟨?_,?_,?_,?_⟩
  · intro R hR
    obtain ⟨i,ha,rfl⟩ := Finset.mem_image.mp hR
    rw [l,u]
    exact preserve x ha (le _ _ (h i ha))
  · intro R hR T hT he
    obtain ⟨i,ha,rfl⟩ := Finset.mem_image.mp hR
    obtain ⟨j,hb,rfl⟩ := Finset.mem_image.mp hT
    rw [l,l] at he
    exact congrArg _ (lower_inj x ha hb he)
  · intro R hR T hT he
    obtain ⟨i,ha,rfl⟩ := Finset.mem_image.mp hR
    obtain ⟨j,hb,rfl⟩ := Finset.mem_image.mp hT
    rw [u,u] at he
    exact congrArg _ (upper_inj x ha hb he)
  · intro R hR T hT
    obtain ⟨i,ha,rfl⟩ := Finset.mem_image.mp hR
    obtain ⟨j,hb,rfl⟩ := Finset.mem_image.mp hT
    rw [l,u]
    exact lower_ne_upper x ha hb

theorem preserves_le (ha : i ∈ E) (h : i.1.1 ≤ j.1.2) : (box E i).1 ≤ (box E j).2 :=
  ⟨(preserve Prod.fst ha h.1).le, (preserve Prod.snd ha h.2).le⟩

theorem reflects_le (hb : j ∈ E) (h : (box E i).1 ≤ (box E j).2) : i.1.1 ≤ j.1.2 :=
  ⟨reflect Prod.fst hb h.1, reflect Prod.snd hb h.2⟩

/-- Rectangles covering a given transformed point had a common point before
refinement. Take the coordinatewise largest lower endpoints. -/
theorem pull_depth (D : ℕ)
    (hd : ∀ p : Pt, (E.filter (fun i => p ∈ Set.Icc i.1.1 i.1.2)).card ≤ D)
    (p : Pt) :
    ((E.image (box E)).filter (fun R => p ∈ Set.Icc R.1 R.2)).card ≤ D := by
  let U := E.filter (fun i => p ∈ Set.Icc (box E i).1 (box E i).2)
  have sub : (E.image (box E)).filter (fun R => p ∈ Set.Icc R.1 R.2) ⊆
      U.image (box E) := by
    intro R hr
    obtain ⟨hm,hp⟩ := Finset.mem_filter.mp hr
    obtain ⟨i,ha,rfl⟩ := Finset.mem_image.mp hm
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨ha,hp⟩)
  refine (Finset.card_le_card sub).trans (Finset.card_image_le.trans ?_)
  by_cases hu : U.Nonempty
  · obtain ⟨a,ha,hx⟩ := U.exists_max_image (fun i => i.1.1.1) hu
    obtain ⟨b,hb,hy⟩ := U.exists_max_image (fun i => i.1.1.2) hu
    have pair (i : Idx) (hi : i ∈ U) (j : Idx) (hj : j ∈ U) : i.1.1 ≤ j.1.2 :=
      reflects_le (Finset.mem_filter.mp hj).1
        ((Finset.mem_filter.mp hi).2.1.trans (Finset.mem_filter.mp hj).2.2)
    refine le_trans (Finset.card_le_card ?_) (hd (a.1.1.1,b.1.1.2))
    intro i h
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,
      ⟨hx i h,hy i h⟩, ⟨(pair a ha i h).1,(pair b hb i h).2⟩⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hu]
    exact Nat.zero_le _

/-- Any disjoint subfamily of refined boxes lifts to equally many labelled
originals. This uses the other direction of endpoint preservation. -/
theorem pull_packing {K D : ℕ}
    (ho : ∀ i ∈ E, i.1.1 ≤ i.1.2)
    (h : ∃ G ⊆ E.image (box E), Separated G ∧ (E.image (box E)).card ≤ K * G.card * D) :
    ∃ I ⊆ E, (∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (Set.Icc i.1.1 i.1.2) (Set.Icc j.1.1 j.1.2)) ∧ E.card ≤ K * I.card * D := by
  obtain ⟨G,hg,hsep,hc⟩ := h
  let I := E.filter fun i => box E i ∈ G
  have hI : I ⊆ E := Finset.filter_subset _ _
  have hback : G ⊆ I.image (box E) := by
    intro R hr
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (hg hr)
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hi,hr⟩)
  have gle := (Finset.card_le_card hback).trans Finset.card_image_le
  rw [Finset.card_image_iff.mpr box_inj] at hc
  refine ⟨I,hI,?_,hc.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ gle))⟩
  intro i hi j hj hne
  have hdiff : box E i ≠ box E j :=
    fun he => hne (box_inj (hI hi) (hI hj) he)
  have hdis := hsep _ (Finset.mem_filter.mp hi).2 _ (Finset.mem_filter.mp hj).2 hdiff
  apply Set.disjoint_left.mpr
  intro p hp hq
  refine Set.disjoint_left.mp hdis (show (box E i).1 ⊔ (box E j).1 ∈
    Set.Icc (box E i).1 (box E i).2 from ?_) ?_
  · exact ⟨le_sup_left, sup_le (preserves_le (hI hi) (ho _ (hI hi)))
      (preserves_le (hI hj) (hq.1.trans hp.2))⟩
  · exact ⟨le_sup_right, sup_le (preserves_le (hI hi) (hp.1.trans hq.2))
      (preserves_le (hI hj) (ho _ (hI hj)))⟩

theorem pos_depth {D : ℕ} (hE : E.Nonempty)
    (ho : ∀ i ∈ E, i.1.1 ≤ i.1.2)
    (hd : ∀ p : Pt, (E.filter (fun i => p ∈ Set.Icc i.1.1 i.1.2)).card ≤ D) :
    1 ≤ D := by
  obtain ⟨i,hi⟩ := hE
  exact le_trans (Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,le_rfl,ho i hi⟩⟩)
    (hd i.1.1)

theorem rank_le_reflect (hb : b ∈ T) (h : rank T a ≤ rank T b) : a ≤ b := by
  by_contra! hn
  exact (not_lt_of_ge h) (rank_lt hb hn)

theorem lower_order (hb : j ∈ E) (h : lower E x i ≤ lower E x j) :
    x i.1.1 ≤ x j.1.1 ∧ (x i.1.1 = x j.1.1 → label E i ≤ label E j) := by
  have he : lo E x i ≤ lo E x j := rank_le_reflect (in_lo x hb) h
  simp only [lo, Prod.Lex.toLex_le_toLex, lt_self_iff_false, true_and,
    false_or] at he
  rcases he with hl|⟨eq,hle⟩
  · exact ⟨hl.le, fun heq => (hl.ne heq).elim⟩
  · exact ⟨eq.le,fun _ => hle⟩

theorem upper_order (hb : j ∈ E) (h : upper E x i ≤ upper E x j) :
    x i.1.2 ≤ x j.1.2 ∧ (x i.1.2 = x j.1.2 → label E i ≤ label E j) := by
  have he : hi E x i ≤ hi E x j := rank_le_reflect (in_hi x hb) h
  simp only [hi, Prod.Lex.toLex_le_toLex, lt_self_iff_false, true_and,
    false_or] at he
  rcases he with hl|⟨eq,hle⟩
  · exact ⟨hl.le, fun heq => (hl.ne heq).elim⟩
  · exact ⟨eq.le,fun _ => hle⟩

/-- If the originals are equal, their starts and ends are both ordered by
the same copy label. Containment forces equality of those labels. -/
theorem anti_image (h : AntiOrig E) :
    ∀ R ∈ E.image (box E), ∀ T ∈ E.image (box E), R.1 ≤ T.1 → T.2 ≤ R.2 → R = T := by
  intro R hR T hT hl hu
  obtain ⟨i,ha,rfl⟩ := Finset.mem_image.mp hR
  obtain ⟨j,hb,rfl⟩ := Finset.mem_image.mp hT
  have lx := lower_order Prod.fst hb (i := i) hl.1
  have ly := lower_order Prod.snd hb (i := i) hl.2
  have ux := upper_order Prod.fst ha (i := j) hu.1
  have uy := upper_order Prod.snd ha (i := j) hu.2
  have eq := h i ha j hb ⟨lx.1,ly.1⟩ ⟨ux.1,uy.1⟩
  exact congrArg _ (label_inj ha hb (le_antisymm (lx.2 (by rw [eq])) (ux.2 (by rw [eq]))))

end EndRank

end G76

namespace G76

def AntiBoxes (F : Finset Rect) : Prop :=
  ∀ R ∈ F, ∀ T ∈ F, R.1 ≤ T.1 → T.2 ≤ R.2 → R = T

/-- Every member admits a minimal member inside it. This also covers empty
families, since the selection is required to work only on the family. -/
theorem minimal_selector (F : Finset Rect) :
    ∃ f : Rect → Rect, (∀ R ∈ F, f R ∈ F ∧ R.1 ≤ (f R).1 ∧ (f R).2 ≤ R.2) ∧
      AntiBoxes (F.image f) := by
  classical
  let inside (R : Rect) := F.filter fun T => R.1 ≤ T.1 ∧ T.2 ≤ R.2
  have refl (R : Rect) (hR : R ∈ F) : R ∈ inside R :=
    Finset.mem_filter.mpr ⟨hR,le_rfl,le_rfl⟩
  have sub {R T : Rect} (hl : R.1 ≤ T.1) (hu : T.2 ≤ R.2) : inside T ⊆ inside R := by
    intro S hs
    obtain ⟨hF,h1,h2⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨hF,hl.trans h1,h2.trans hu⟩
  have pick (R : Rect) (hR : R ∈ F) : ∃ T ∈ inside R, ∀ S ∈ inside R,
      (inside T).card ≤ (inside S).card :=
    (inside R).exists_min_image (fun T => (inside T).card) ⟨R,refl R hR⟩
  choose! f hf hmin using pick
  have prop (R : Rect) (hR : R ∈ F) : f R ∈ F ∧ R.1 ≤ (f R).1 ∧ (f R).2 ≤ R.2 :=
    Finset.mem_filter.mp (hf R hR)
  refine ⟨f,prop,?_⟩
  intro S hs T ht hl hu
  obtain ⟨R,hR,rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨U,hU,rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨hr,ha,hb⟩ := prop R hR
  have hUR : f U ∈ inside R :=
    sub (ha.trans hl) (hu.trans hb) (refl _ (prop U hU).1)
  have he : inside (f U) = inside (f R) :=
    Finset.eq_of_subset_of_card_le (sub hl hu) (hmin R hR _ hUR)
  have hrev : f R ∈ inside (f U) := he.symm ▸ refl _ hr
  obtain ⟨-,hl',hu'⟩ := Finset.mem_filter.mp hrev
  exact Prod.ext (le_antisymm hl hl') (le_antisymm hu' hu)

/-- Push the weights to chosen minimal members. The total weight stays
constant and the mass above any given point can only decrease. -/
theorem reduce_control {K : ℕ}
    (h : ∀ (F : Finset Rect), (∀ R ∈ F, R.1 ≤ R.2) → AntiBoxes F →
      ∀ d : ℕ, AtMost F d → DepthAt F (K*d)) : DepthControl K := by
  classical
  intro F ho d hd v
  obtain ⟨f,hf,ha⟩ := minimal_selector F
  have hsub : F.image f ⊆ F := by
    intro S hs
    obtain ⟨R,hR,rfl⟩ := Finset.mem_image.mp hs
    exact (hf R hR).1
  let w (T : Rect) := ∑ R ∈ F.filter (fun R => f R = T), v R
  have hmd : AtMost (F.image f) d :=
    fun G hg => hd G (hg.trans hsub)
  obtain ⟨p,hp⟩ := h (F.image f) (fun _ hR => ho _ (hsub hR)) ha d hmd w
  have total : (∑ T ∈ F.image f, w T) = ∑ R ∈ F, v R :=
    Finset.sum_fiberwise_of_maps_to (g := f) (fun _ hr => Finset.mem_image_of_mem f hr) v
  rw [total] at hp
  refine ⟨p,hp.trans (Nat.mul_le_mul_left _ ?_)⟩
  unfold w
  rw [Finset.sum_fiberwise_eq_sum_filter]
  apply Finset.sum_le_sum_of_subset
  intro R hR
  obtain ⟨hr,hfr⟩ := Finset.mem_filter.mp hR
  obtain ⟨-,hpl,hpu⟩ := Finset.mem_filter.mp hfr
  obtain ⟨-,hl,hu⟩ := hf R hr
  exact Finset.mem_filter.mpr ⟨hr,hl.trans hpl,hpu.trans hu⟩

end G76

namespace G76

/-- The geometric packing property in the form of Proposition 4 of Zerbib v1.
The family is finite, has positive side lengths and distinct endpoints on
both axes, and no rectangle contains any other. -/
def CorePacking (K : ℕ) : Prop :=
  ∀ (F : Finset Rect) (D : ℕ), 1 ≤ D →
    AxisRegular F Prod.fst → AxisRegular F Prod.snd → AntiBoxes F →
    (∀ p : Pt, (F.filter (fun R => p ∈ Set.Icc R.1 R.2)).card ≤ D) →
    ∃ G ⊆ F, Separated G ∧ F.card ≤ K * G.card * D

open EndRank in
theorem control_of_core {K : ℕ} (h : CorePacking K) : DepthControl K := by
  apply reduce_control
  intro F ho ha d hd v
  refine depth_weighted_local (K := K) F ?_ ho d hd v
  intro E D hf hE hD
  have hanti : AntiOrig E := fun i hi j hj => ha _ (hf i hi) _ (hf j hj)
  by_cases he : E.Nonempty
  · exact pull_packing hE (h _ D (pos_depth he hE hD)
      (regular Prod.fst hE (fun _ _ hh => hh.1) (fun _ => rfl) (fun _ => rfl))
      (regular Prod.snd hE (fun _ _ hh => hh.2) (fun _ => rfl) (fun _ => rfl))
      (anti_image hanti) (pull_depth D hD))
  · rw [Finset.not_nonempty_iff_eq_empty.mp he]
    exact ⟨∅,Finset.empty_subset _,by simp,Nat.zero_le _⟩

end G76

/- ## 3. A direct bound for small depth -/

namespace G76

/- A directed covering of all intersections with outdegree at most b yields
a coloring with 2b+1 colors. Taking a heaviest class works for arbitrary
nonnegative integer weights. Loops and opposite arcs are harmless. -/

theorem sparse_coloring (F : Finset Rect) (ar : Rect → Rect → Prop) [DecidableRel ar]
    (b : ℕ) (hdeg : ∀ R ∈ F, (F.filter (ar R)).card ≤ b)
    (hor : ∀ R ∈ F, ∀ T ∈ F, R ≠ T →
      ¬Disjoint (Set.Icc R.1 R.2) (Set.Icc T.1 T.2) → ar R T ∨ ar T R) :
    ∃ c : Rect → ℕ, (∀ R ∈ F, c R < 2*b+1) ∧
      ∀ R ∈ F, ∀ T ∈ F, R ≠ T → c R = c T →
        Disjoint (Set.Icc R.1 R.2) (Set.Icc T.1 T.2) := by
  classical
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases hn : F.Nonempty
    · have htot : (∑ R ∈ F, (F.filter (fun T => ar T R)).card) ≤ ∑ _R ∈ F, b := by
        calc
          _ = ∑ R ∈ F, (F.filter (ar R)).card :=
            (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
              (s := F) (t := F) ar).symm
          _ ≤ _ := Finset.sum_le_sum hdeg
      obtain ⟨R, hR, hin⟩ := Finset.exists_le_of_sum_le hn htot
      have hlt : F.erase R ⊂ F := Finset.erase_ssubset hR
      have hsub : F.erase R ⊆ F := Finset.erase_subset _ _
      have hdeg' : ∀ S ∈ F.erase R, ((F.erase R).filter (ar S)).card ≤ b := by
        intro S hS
        apply le_trans _ (hdeg S (hsub hS))
        exact Finset.card_le_card (Finset.filter_subset_filter _ hsub)
      obtain ⟨c,hc,hsep⟩ := ih (F.erase R) hlt hdeg'
        (fun S hS T hT => hor S (hsub hS) T (hsub hT))
      let N := F.filter (ar R) ∪ F.filter (fun T => ar T R)
      have hsize : (N.image c).card < (Finset.range (2*b+1)).card := by
        rw [Finset.card_range]
        refine lt_of_le_of_lt (Finset.card_image_le.trans (Finset.card_union_le _ _)) ?_
        have hh := Nat.add_le_add (hdeg R hR) hin
        omega
      obtain ⟨j, hj, hjfree⟩ := Finset.exists_mem_notMem_of_card_lt_card hsize
      let c' := fun S : Rect => if S = R then j else c S
      have hlocal (S : Rect) (hS : S ∈ F) (hne : S ≠ R) (he : c' S = c' R) :
          Disjoint (Set.Icc R.1 R.2) (Set.Icc S.1 S.2) := by
        by_contra hd
        have hs : S ∈ N := by
          rcases hor R hR S hS hne.symm hd with h|h
          · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨hS,h⟩))
          · exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨hS,h⟩))
        have hcs : c S = j := by simpa [c',hne] using he
        exact hjfree (Finset.mem_image.mpr ⟨S,hs,hcs⟩)
      refine ⟨c', ?_, ?_⟩
      · intro S hS
        by_cases he : S = R
        · simpa [c',he] using Finset.mem_range.mp hj
        · simpa [c',he] using hc S (Finset.mem_erase.mpr ⟨he,hS⟩)
      · intro S hS T hT hne he
        by_cases hs : S = R
        · subst S
          exact hlocal T hT hne.symm he.symm
        by_cases ht : T = R
        · subst T
          exact (hlocal S hS hne he).symm
        exact hsep S (Finset.mem_erase.mpr ⟨hs,hS⟩) T (Finset.mem_erase.mpr ⟨ht,hT⟩)
          hne (by simpa [c',hs,ht] using he)
    · exact ⟨fun _ => 0,fun R hR => (hn ⟨R,hR⟩).elim,fun R hR => (hn ⟨R,hR⟩).elim⟩

theorem sparse_packing_weighted (F : Finset Rect)
    (ar : Rect → Rect → Prop) [DecidableRel ar] (b : ℕ)
    (hdeg : ∀ R ∈ F, (F.filter (ar R)).card ≤ b)
    (hor : ∀ R ∈ F, ∀ T ∈ F, R ≠ T →
      ¬Disjoint (Set.Icc R.1 R.2) (Set.Icc T.1 T.2) → ar R T ∨ ar T R)
    (w : Rect → ℕ) :
    ∃ G ⊆ F, Separated G ∧ (∑ R ∈ F, w R) ≤ (2*b+1)*(∑ R ∈ G, w R) := by
  obtain ⟨c,hc,hsep⟩ := sparse_coloring F ar b hdeg hor
  let colors := Finset.range (2*b+1)
  let total := fun i => ∑ R ∈ F.filter (fun R => c R = i), w R
  obtain ⟨i, -, hmax⟩ := colors.exists_max_image total
    (show colors.Nonempty from ⟨0,Finset.mem_range.mpr (Nat.succ_pos _)⟩)
  refine ⟨F.filter (fun R => c R = i), Finset.filter_subset _ _, ?_, ?_⟩
  · intro R hR T hT hne
    obtain ⟨hr,hri⟩ := Finset.mem_filter.mp hR
    obtain ⟨ht,hti⟩ := Finset.mem_filter.mp hT
    exact hsep R hr T ht hne (hri.trans hti.symm)
  · have hmap (R : Rect) (hR : R ∈ F) : c R ∈ colors :=
      Finset.mem_range.mpr (hc R hR)
    calc
      _ = ∑ j ∈ colors, total j := (Finset.sum_fiberwise_of_maps_to hmap w).symm
      _ ≤ ∑ _j ∈ colors, total i := Finset.sum_le_sum hmax
      _ = (2*b+1)*total i := by simp [colors]

theorem sparse_packing (F : Finset Rect) (ar : Rect → Rect → Prop) [DecidableRel ar]
    (b : ℕ) (hdeg : ∀ R ∈ F, (F.filter (ar R)).card ≤ b)
    (hor : ∀ R ∈ F, ∀ T ∈ F, R ≠ T →
      ¬Disjoint (Set.Icc R.1 R.2) (Set.Icc T.1 T.2) → ar R T ∨ ar T R) :
    ∃ G ⊆ F, Separated G ∧ F.card ≤ (2*b+1)*G.card := by
  obtain ⟨G,hg,hs,hc⟩ := sparse_packing_weighted F ar b hdeg hor (fun _ => 1)
  exact ⟨G,hg,hs,by simpa using hc⟩

end G76

/- A depth-D family can be split into D classes with only corner incidences.
Within a class, an intersection contains a corner of at least one member. -/

namespace G76

noncomputable def corners (R : Rect) : Finset Pt :=
  {R.1, R.2, (R.1.1,R.2.2), (R.2.1,R.1.2)}

lemma corners_le (R : Rect) : (corners R).card ≤ 4 := by
  unfold corners
  refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  exact (Finset.card_singleton _).le

namespace Layers

/-- The rectangles strictly spanning R in the vertical direction at x. -/
noncomputable def above (F : Finset Rect) (R : Rect) (x : ℝ) : Finset Rect :=
  F.filter fun T => T.1.1 ≤ x ∧ x ≤ T.2.1 ∧ T.1.2 < R.1.2 ∧ R.2.2 < T.2.2

/-- Only finitely many subsets of F can be attained, despite the continuum
of x-values in the horizontal projection of R. -/
theorem maximum (F : Finset Rect) (R : Rect) (h : R.1.1 ≤ R.2.1) :
    ∃ x : ℝ, (R.1.1 ≤ x ∧ x ≤ R.2.1) ∧
      ∀ y : ℝ, R.1.1 ≤ y → y ≤ R.2.1 → (above F R y).card ≤ (above F R x).card := by
  classical
  let C := F.powerset.filter fun G =>
    ∃ x : ℝ, (R.1.1 ≤ x ∧ x ≤ R.2.1) ∧ G = above F R x
  have hc (x : ℝ) (a : R.1.1 ≤ x) (b : x ≤ R.2.1) : above F R x ∈ C :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),x,⟨a,b⟩,rfl⟩
  obtain ⟨G,hG,hmax⟩ := C.exists_max_image Finset.card
    (show C.Nonempty from ⟨_,hc R.1.1 le_rfl h⟩)
  obtain ⟨x,hx,rfl⟩ := (Finset.mem_filter.mp hG).2
  exact ⟨x,hx,fun y ha hb => hmax _ (hc y ha hb)⟩

/-- The count at x is strictly less than the depth because R itself is
missing from the counted family. -/
theorem below_depth {F : Finset Rect} {D : ℕ}
    (hD : ∀ p : Pt, (F.filter (fun S => p ∈ Set.Icc S.1 S.2)).card ≤ D)
    {R : Rect} (hR : R ∈ F) (hy : R.1.2 ≤ R.2.2) {x : ℝ}
    (hx : R.1.1 ≤ x ∧ x ≤ R.2.1) : (above F R x).card < D := by
  refine lt_of_lt_of_le (Finset.card_lt_card ?_) (hD (x,R.1.2))
  constructor
  · intro T ht
    obtain ⟨hT,hl,hu,hb,ha⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨hT,⟨hl,hb.le⟩,⟨hu,hy.trans ha.le⟩⟩
  · intro sub
    have hh : R ∈ above F R x :=
      sub (Finset.mem_filter.mpr ⟨hR,⟨hx.1,le_rfl⟩,⟨hx.2,hy⟩⟩)
    exact (lt_irrefl _) (Finset.mem_filter.mp hh).2.2.2.1

/-- If T starts to the left of R and they intersect without a corner
incidence, then R spans T vertically and is narrower. -/
theorem crossing {R T : Rect} {z : Pt}
    (hz : z ∈ Set.Icc R.1 R.2) (ht : z ∈ Set.Icc T.1 T.2)
    (hstart : T.1.1 ≤ R.1.1)
    (hr : ¬ ∃ p ∈ corners R, p ∈ Set.Icc T.1 T.2)
    (hq : ¬ ∃ p ∈ corners T, p ∈ Set.Icc R.1 R.2) :
    R.2.1 ≤ T.2.1 ∧ R.1.2 < T.1.2 ∧ T.2.2 < R.2.2 := by
  have hx := hz.1.1.trans ht.2.1
  have hb : R.1.2 < T.1.2 := by
    by_contra! h
    exact hr ⟨R.1, by simp [corners], ⟨hstart,h⟩, ⟨hx,hz.1.2.trans ht.2.2⟩⟩
  have hu : T.2.2 < R.2.2 := by
    by_contra! h
    exact hr ⟨(R.1.1,R.2.2), by simp [corners],
      ⟨hstart,ht.1.2.trans hz.2.2⟩, ⟨hx,h⟩⟩
  refine ⟨?_,hb,hu⟩
  by_contra! h
  exact hq ⟨T.2, by simp [corners], ⟨hx,hz.1.2.trans ht.2.2⟩, ⟨h.le,hu.le⟩⟩

/-- At a vertical crossing every rectangle counted for R is counted for T,
with at least the additional rectangle R. -/
theorem increase {F : Finset Rect} (x : Rect → ℝ)
    (hX : ∀ R ∈ F, R.1.1 ≤ x R ∧ x R ≤ R.2.1)
    (hM : ∀ R ∈ F, ∀ y : ℝ, R.1.1 ≤ y → y ≤ R.2.1 →
      (above F R y).card ≤ (above F R (x R)).card)
    {R T : Rect} (hR : R ∈ F) (hT : T ∈ F)
    (hl : T.1.1 ≤ R.1.1) (hu : R.2.1 ≤ T.2.1)
    (hb : R.1.2 < T.1.2) (ha : T.2.2 < R.2.2) :
    (above F R (x R)).card < (above F T (x T)).card := by
  obtain ⟨a,b⟩ := hX _ hR
  refine lt_of_lt_of_le (Finset.card_lt_card ?_)
    (hM _ hT (x R) (hl.trans a) (b.trans hu))
  constructor
  · intro S hs
    obtain ⟨hf,hs1,hs2,hs3,hs4⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨hf,hs1,hs2,hs3.trans hb,ha.trans hs4⟩
  · intro sub
    have hh : R ∈ above F R (x R) := sub (Finset.mem_filter.mpr ⟨hR,a,b,hb,ha⟩)
    exact (lt_irrefl _) (Finset.mem_filter.mp hh).2.2.2.1

end Layers

open Layers in
lemma layer_colors {F : Finset Rect} {D : ℕ} (hx : AxisRegular F Prod.fst)
    (hy : AxisRegular F Prod.snd)
    (hD : ∀ p : Pt, (F.filter (fun R => p ∈ Set.Icc R.1 R.2)).card ≤ D) :
    ∃ c : Rect → ℕ, (∀ R ∈ F, c R < D) ∧
      ∀ R ∈ F, ∀ T ∈ F, c R = c T →
        ¬Disjoint (Set.Icc R.1 R.2) (Set.Icc T.1 T.2) →
        (∃ p ∈ corners R, p ∈ Set.Icc T.1 T.2) ∨
        (∃ p ∈ corners T, p ∈ Set.Icc R.1 R.2) := by
  classical
  choose! x hX hM using fun R (hR : R ∈ F) => Layers.maximum F R (hx.1 R hR).le
  refine ⟨fun R => (above F R (x R)).card, ?_, ?_⟩
  · exact fun R hR => below_depth hD hR (hy.1 _ hR).le (hX _ hR)
  · intro R hR T hT he hn
    obtain ⟨z,hz,ht⟩ := Set.not_disjoint_iff.mp hn
    by_contra h
    obtain ⟨hr,hq⟩ := not_or.mp h
    rcases le_total T.1.1 R.1.1 with hl|hl
    · obtain ⟨hu,hb,ha⟩ := crossing hz ht hl hr hq
      exact (increase x hX hM hR hT hl hu hb ha).ne he
    · obtain ⟨hu,hb,ha⟩ := crossing ht hz hl hq hr
      exact (increase x hX hM hT hR hl hu hb ha).ne he.symm

end G76

namespace G76

/- A corner-free intersection is a crossing, so within a single layer all
intersections have a directed witness among the four corners of one member.
The depth bound controls the number of witnesses used by every rectangle. -/

def cornerArc (R T : Rect) : Prop := ∃ p ∈ corners R, p ∈ Set.Icc T.1 T.2

open scoped Classical in
theorem corner_degree {F : Finset Rect} {D : ℕ}
    (hD : ∀ p : Pt, (F.filter (fun T => p ∈ Set.Icc T.1 T.2)).card ≤ D)
    (R : Rect) : (F.filter (cornerArc R)).card ≤ 4 * D := by
  let atPt := fun p : Pt => F.filter (fun T => p ∈ Set.Icc T.1 T.2)
  have sub : F.filter (cornerArc R) ⊆ (corners R).biUnion atPt := by
    intro T hT
    obtain ⟨hF,p,hp,hmem⟩ := Finset.mem_filter.mp hT
    exact Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_filter.mpr ⟨hF,hmem⟩⟩
  exact (Finset.card_le_card sub).trans
    ((Finset.card_biUnion_le_card_mul _ _ D (fun p _ => hD p)).trans
      (Nat.mul_le_mul_right D (corners_le R)))

theorem quadratic_weighted {F : Finset Rect} {D : ℕ} (hx : AxisRegular F Prod.fst)
    (hy : AxisRegular F Prod.snd)
    (hD : ∀ p : Pt, (F.filter (fun R => p ∈ Set.Icc R.1 R.2)).card ≤ D)
    (w : Rect → ℕ) :
    ∃ G ⊆ F, Separated G ∧ (∑ R ∈ F, w R) ≤ (8*D+1) * (∑ R ∈ G, w R) * D := by
  classical
  obtain ⟨c,hc,hsep⟩ := layer_colors hx hy hD
  by_cases hn : F.Nonempty
  · obtain ⟨R,hR⟩ := hn
    let total := fun j : ℕ => ∑ T ∈ F.filter (fun T => c T = j), w T
    have hmap (T : Rect) (ht : T ∈ F) : c T ∈ Finset.range D :=
      Finset.mem_range.mpr (hc T ht)
    obtain ⟨i,_,hmax⟩ := (Finset.range D).exists_max_image total
      ⟨c R,hmap R hR⟩
    let B := F.filter (fun T => c T = i)
    have hb : B ⊆ F := Finset.filter_subset _ _
    have ht : (∑ T ∈ F, w T) ≤ total i * D := by
      calc
        _ = ∑ j ∈ Finset.range D, total j := (Finset.sum_fiberwise_of_maps_to hmap w).symm
        _ ≤ ∑ _j ∈ Finset.range D, total i := Finset.sum_le_sum hmax
        _ = _ := by simp [Nat.mul_comm]
    have hbd (p : Pt) : (B.filter (fun T => p ∈ Set.Icc T.1 T.2)).card ≤ D :=
      (Finset.card_le_card (Finset.filter_subset_filter _ hb)).trans (hD p)
    have hor : ∀ S ∈ B, ∀ T ∈ B, S ≠ T →
        ¬Disjoint (Set.Icc S.1 S.2) (Set.Icc T.1 T.2) → cornerArc S T ∨ cornerArc T S := by
      intro S hs T hq _
      exact hsep S (hb hs) T (hb hq)
        ((Finset.mem_filter.mp hs).2.trans (Finset.mem_filter.mp hq).2.symm)
    obtain ⟨G,hg,hs,hcost⟩ := sparse_packing_weighted B cornerArc (4*D)
      (fun T _ => corner_degree hbd T) hor w
    rw [← Nat.mul_assoc 2 4 D] at hcost
    exact ⟨G,hg.trans hb,hs,ht.trans (Nat.mul_le_mul_right _ hcost)⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
    exact ⟨∅,Finset.empty_subset _,by simp [Separated],by simp⟩

theorem quadratic_core {F : Finset Rect} {D : ℕ} (hx : AxisRegular F Prod.fst)
    (hy : AxisRegular F Prod.snd)
    (hD : ∀ p : Pt, (F.filter (fun R => p ∈ Set.Icc R.1 R.2)).card ≤ D) :
    ∃ G ⊆ F, Separated G ∧ F.card ≤ (8*D+1) * G.card * D := by
  obtain ⟨G,hg,hs,hc⟩ := quadratic_weighted hx hy hD (fun _ => 1)
  exact ⟨G,hg,hs,by simpa using hc⟩

end G76

/- ## 4. Extraction of a disjoint family by summing energies -/

/- A deterministic extraction of a packing from the ordered-pair energy.
Self-intersections are included, so every rectangle must be nonempty. -/
namespace G76
open scoped Classical

namespace GreedyEnergy

private def adj (R T : Rect) : Prop :=
  ¬ Disjoint (Set.Icc R.1 R.2) (Set.Icc T.1 T.2)

private noncomputable def deg (w : Rect → ℝ) (F : Finset Rect) (R : Rect) : ℝ :=
  ∑ T ∈ F.filter (adj R), w T

private noncomputable def E (w : Rect → ℝ) (F : Finset Rect) : ℝ :=
  ∑ R ∈ F, w R * deg w F R

/-- The Cauchy step with one additional block of mass m. -/
private theorem extend_square (m s e : ℝ) (k : ℕ) (he : 0 ≤ e)
    (hs : s^2 ≤ (k : ℝ)*e) :
    (m+s)^2 ≤ ((k : ℝ)+1)*(m^2+e) := by
  have hc : 2*m*s ≤ (k : ℝ)*m^2 + e := by
    rcases eq_or_lt_of_le (Nat.cast_nonneg (α := ℝ) k) with h | h
    · rw [← h, zero_mul] at hs ⊢
      have hz : s = 0 := by nlinarith [sq_nonneg s]
      simpa [hz] using he
    · apply le_of_mul_le_mul_left _ h
      nlinarith [sq_nonneg ((k : ℝ)*m-s)]
  linarith only [hc, hs]

private theorem energy_nonneg {w : Rect → ℝ} {F : Finset Rect}
    (hw : ∀ R ∈ F, 0 ≤ w R) : 0 ≤ E w F :=
  Finset.sum_nonneg (fun R hR => mul_nonneg (hw R hR)
    (Finset.sum_nonneg (fun T hT => hw T (Finset.mem_filter.mp hT).1)))

/-- Choose a rectangle of minimum closed neighborhood mass m. Removing its
neighborhood drops the ordered-pair energy by at least m squared, because
each removed row has neighborhood mass at least m. -/
private theorem greedy (w : Rect → ℝ) (F : Finset Rect)
    (ho : ∀ R ∈ F, R.1 ≤ R.2) (hw : ∀ R ∈ F, 0 ≤ w R) :
    ∃ G ⊆ F, Separated G ∧ (∑ R ∈ F, w R)^2 ≤ (G.card : ℝ) * E w F := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases hne : F.Nonempty
    case neg =>
      rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      exact ⟨∅, Finset.empty_subset _, by simp [Separated], by simp⟩
    obtain ⟨R,hR,hmin⟩ := F.exists_min_image (deg w F) hne
    let L := F.filter (adj R)
    let H := F.filter (fun T => ¬ adj R T)
    have hsub : H ⊆ F := Finset.filter_subset _ _
    have hsep (T : Rect) (ht : T ∈ H) :
        Disjoint (Set.Icc R.1 R.2) (Set.Icc T.1 T.2) :=
      not_not.mp (Finset.mem_filter.mp ht).2
    have hrh : R ∉ H := by
      intro hr
      have hp : R.1 ∈ Set.Icc R.1 R.2 := ⟨le_rfl,ho R hR⟩
      exact Set.disjoint_left.mp (hsep R hr) hp hp
    have hlt : H ⊂ F :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun he => hrh (he.symm ▸ hR)⟩
    have hwh : ∀ T ∈ H, 0 ≤ w T := fun T ht => hw T (hsub ht)
    obtain ⟨G, hg, hs, hb⟩ := ih H hlt (fun T ht => ho T (hsub ht)) hwh
    have hrg : R ∉ G := fun h => hrh (hg h)
    refine ⟨insert R G, Finset.insert_subset hR (hg.trans hsub), ?_, ?_⟩
    · intro S hS T hT hdiff
      rcases Finset.mem_insert.mp hS with rfl|hsg
      · rcases Finset.mem_insert.mp hT with rfl|htg
        · exact (hdiff rfl).elim
        · exact hsep T (hg htg)
      · rcases Finset.mem_insert.mp hT with rfl|htg
        · exact (hsep S (hg hsg)).symm
        · exact hs S hsg T htg hdiff
    · have drop : (deg w F R)^2 + E w H ≤ E w F := by
        have hL : (deg w F R)^2 ≤ ∑ T ∈ L, w T * deg w F T := by
          rw [pow_two]
          calc
            _ = ∑ T ∈ L, w T * deg w F R := Finset.sum_mul _ _ _
            _ ≤ _ := Finset.sum_le_sum fun T ht =>
              mul_le_mul_of_nonneg_left (hmin T (Finset.mem_filter.mp ht).1)
                (hw T (Finset.mem_filter.mp ht).1)
        have hH : E w H ≤ ∑ T ∈ H, w T * deg w F T := by
          apply Finset.sum_le_sum
          intro T ht
          apply mul_le_mul_of_nonneg_left _ (hwh T ht)
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hsub)
          exact fun U hu _ => hw U (Finset.mem_filter.mp hu).1
        exact (add_le_add hL hH).trans_eq
          (Finset.sum_filter_add_sum_filter_not F (adj R) (fun T => w T * deg w F T))
      rw [Finset.card_insert_of_notMem hrg, Nat.cast_add, Nat.cast_one,
        ← Finset.sum_filter_add_sum_filter_not F (adj R) w]
      exact (extend_square (deg w F R) _ _ G.card (energy_nonneg hwh) hb).trans
        (mul_le_mul_of_nonneg_left drop (by positivity))

private theorem expand_energy (F : Finset Rect) (w : Rect → ℝ) :
    E w F = ∑ R ∈ F, ∑ T ∈ F,
      (if ¬Disjoint (Set.Icc R.1 R.2) (Set.Icc T.1 T.2) then w R * w T else 0) := by
  apply Finset.sum_congr rfl
  intro R _
  unfold deg
  rw [Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro T _
  by_cases h : Disjoint (Set.Icc R.1 R.2) (Set.Icc T.1 T.2) <;> simp [adj, h]

end GreedyEnergy

/-- Weighted independence inequality for nonempty closed rectangles.
The energy sums over *ordered* pairs, including the diagonal. -/
theorem energy_square (F : Finset Rect) (w : Rect → ℝ)
    (ho : ∀ R ∈ F, R.1 ≤ R.2) (hw : ∀ R ∈ F, 0 ≤ w R) :
    ∃ G ⊆ F, Separated G ∧ (∑ R ∈ F, w R)^2 ≤ (G.card : ℝ) *
      (∑ R ∈ F, ∑ T ∈ F,
        (if ¬Disjoint (Set.Icc R.1 R.2) (Set.Icc T.1 T.2) then w R * w T else 0)) := by
  rw [← GreedyEnergy.expand_energy]
  exact GreedyEnergy.greedy w F ho hw

end G76

/- Replace the final probabilistic extraction by a finite sum over
the two signs, three residues and 10D integer times per sign. -/
namespace G76
open scoped Classical

noncomputable def orderedEnergy (F : Finset Rect) (w : Rect → ℝ) : ℝ :=
  ∑ R ∈ F, ∑ T ∈ F,
    (if ¬Disjoint (Set.Icc R.1 R.2) (Set.Icc T.1 T.2) then w R * w T else 0)

/-- Each rectangle has total mass 5 over the grid. Ordered pairs including
the diagonal have total energy at most (2 * 504 + 1) * 5 per rectangle
on average. Existence of these profiles is a geometric hypothesis. -/
def GridBound (F : Finset Rect) (D : ℕ) : Prop :=
  ∃ w : Fin (60*D) → Rect → ℝ,
    (∀ i, ∀ R ∈ F, 0 ≤ w i R) ∧
    (∀ R ∈ F, ∑ i, w i R = 5) ∧
    (∑ i, orderedEnergy F (w i)) ≤ 5045 * F.card

theorem grid_packing {F : Finset Rect} {D : ℕ} (ho : ∀ R ∈ F, R.1 ≤ R.2)
    (hp : GridBound F D) : ∃ G ⊆ F, Separated G ∧ F.card ≤ 12108 * G.card * D := by
  obtain ⟨w,hw,hm,hb⟩ := hp
  let Gs := F.powerset.filter Separated
  have hne : Gs.Nonempty :=
    ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp [Separated]⟩⟩
  obtain ⟨G,hG,hmax⟩ := Gs.exists_max_image Finset.card hne
  obtain ⟨hg,hd⟩ := Finset.mem_filter.mp hG
  refine ⟨G,Finset.mem_powerset.mp hg,hd,?_⟩
  by_cases he : F.card = 0
  · rw [he]; exact Nat.zero_le _
  let s (i : Fin (60*D)) := ∑ R ∈ F, w i R
  have total : ∑ i, s i = 5 * (F.card : ℝ) := by
    unfold s
    rw [Finset.sum_comm, Finset.sum_congr (s₂ := F) rfl hm]
    simp [mul_comm]
  have hi (i : Fin (60*D)) : (s i)^2 ≤ (G.card : ℝ) * orderedEnergy F (w i) := by
    obtain ⟨T,ht,hs,hh⟩ := energy_square F (w i) ho (hw i)
    have hc : (T.card : ℝ) ≤ G.card := Nat.cast_le.mpr
      (hmax T (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ht,hs⟩))
    have hnn : 0 ≤ orderedEnergy F (w i) := by
      apply Finset.sum_nonneg
      intro R hR
      apply Finset.sum_nonneg
      intro T hT
      split
      · exact mul_nonneg (hw i R hR) (hw i T hT)
      · exact le_rfl
    exact hh.trans (mul_le_mul_of_nonneg_right hc hnn)
  have hsq : (∑ i, (s i)^2) ≤ (G.card : ℝ) * (5045 * F.card) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg G.card))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => hi i)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1:ℝ)) s
  simp only [one_mul,one_pow,Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
    Fintype.card_fin, total] at hcs
  have h := hcs.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
  have hfp : (0:ℝ) < F.card := by exact_mod_cast (Nat.pos_of_ne_zero he)
  have result : (F.card:ℝ) ≤ 12108 * G.card * D := by
    apply le_of_mul_le_mul_right _ hfp
    push_cast at h
    linarith
  exact_mod_cast result

/-- A sufficient geometric estimate for the improved constant. -/
def GridEstimate : Prop :=
  ∀ (F : Finset Rect) (D : ℕ), 1514 ≤ D →
    AxisRegular F Prod.fst → AxisRegular F Prod.snd → AntiBoxes F →
    (∀ p : Pt, (F.filter (fun R => p ∈ Set.Icc R.1 R.2)).card ≤ D) → GridBound F D

end G76

/- Expanding the ordered energy into pairs of mass contributions.
This identity includes the diagonal and does not need sign assumptions. -/
namespace G76
open scoped Classical

noncomputable def fiberMass {ι : Type} (P : Finset ι) (r : ι → Rect)
    (x : ι → ℝ) (R : Rect) : ℝ :=
  ∑ i ∈ P.filter (fun i => r i = R), x i

theorem expand_ordered {ι : Type} (F : Finset Rect) (P : Finset ι) (r : ι → Rect)
    (x : ι → ℝ) (hr : ∀ i ∈ P, r i ∈ F) :
    orderedEnergy F (fiberMass P r x) =
      ∑ i ∈ P, ∑ j ∈ P,
        (if ¬Disjoint (Set.Icc (r i).1 (r i).2) (Set.Icc (r j).1 (r j).2)
          then x i * x j else 0) := by
  unfold orderedEnergy
  conv_rhs => rw [← Finset.sum_fiberwise_of_maps_to hr]
  apply Finset.sum_congr rfl
  intro R _
  let e (i j : ι) : ℝ :=
    if ¬Disjoint (Set.Icc (r i).1 (r i).2) (Set.Icc (r j).1 (r j).2)
    then x i * x j else 0
  have h (i : ι) : ∑ j ∈ P, e i j =
      ∑ T ∈ F, ∑ j ∈ P.filter (fun j => r j = T), e i j :=
    (Finset.sum_fiberwise_of_maps_to hr (e i)).symm
  change _ = ∑ i ∈ P.filter (fun i => r i = R), ∑ j ∈ P, e i j
  conv_rhs =>
    arg 2
    ext i
    rw [h i]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T _
  by_cases hi : ¬Disjoint (Set.Icc R.1 R.2) (Set.Icc T.1 T.2)
  · rw [if_pos hi, fiberMass, fiberMass, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hh
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hk
    unfold e
    rw [(Finset.mem_filter.mp hh).2, (Finset.mem_filter.mp hk).2, if_pos hi]
  · rw [if_neg hi]
    symm
    apply Finset.sum_eq_zero
    intro i hh
    apply Finset.sum_eq_zero
    intro j hk
    unfold e
    rw [(Finset.mem_filter.mp hh).2, (Finset.mem_filter.mp hk).2, if_neg hi]

end G76

/- Total mass and pairwise overlap of uniform loads on a finite time grid. -/
namespace G76
open scoped Classical

noncomputable def slotLoad {ι : Type} (_P : Finset ι) {D : ℕ}
    (W : ι → ℕ) (a : ι → ℝ) (slot : ι → Finset (Fin (60 * D)))
    (t : Fin (60 * D)) (i : ι) : ℝ :=
  if t ∈ slot i then a i / W i else 0

variable {ι : Type} (P : Finset ι) {D : ℕ} (W : ι → ℕ) (a : ι → ℝ)
  (slot : ι → Finset (Fin (60 * D)))

theorem slot_mass (hw : ∀ i ∈ P, 0 < W i)
    (hs : ∀ i ∈ P, (slot i).card = 5 * W i) :
    ∀ i ∈ P, (∑ t, slotLoad P W a slot t i) = 5 * a i := by
  intro i hi
  have hn : (W i : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hw i hi)
  have hset : (Finset.univ.filter (fun t => t ∈ slot i)) = slot i := by
    ext t
    simp
  unfold slotLoad
  rw [← Finset.sum_filter, hset, Finset.sum_const, nsmul_eq_mul, hs i hi]
  push_cast
  field_simp

theorem slot_pair (hw : ∀ i ∈ P, 0 < W i) (ha : ∀ i ∈ P, 0 ≤ a i)
    (hs : ∀ i ∈ P, (slot i).card = 5 * W i) :
    ∀ i ∈ P, ∀ j ∈ P, (∑ t, slotLoad P W a slot t i * slotLoad P W a slot t j) ≤
      if ¬Disjoint (slot i) (slot j) then 5 * (a i * a j / (max (W i) (W j) : ℕ)) else 0 := by
  intro i hi j hj
  have point (k : ι) (hk : k ∈ P) (t : Fin (60 * D)) :
      0 ≤ slotLoad P W a slot t k ∧ slotLoad P W a slot t k ≤ a k / W k := by
    have nn := div_nonneg (ha k hk) (Nat.cast_nonneg (W k) : (0 : ℝ) ≤ W k)
    unfold slotLoad
    split <;> simp [nn]
  have bound (k : ι) (hk : k ∈ P) (l : ι) (hl : l ∈ P) :
      (∑ t, slotLoad P W a slot t k * slotLoad P W a slot t l) ≤
        5 * (a k * a l / W k) := by
    calc
      _ ≤ ∑ t, (a k / W k) * slotLoad P W a slot t l :=
        Finset.sum_le_sum fun t _ =>
          mul_le_mul_of_nonneg_right (point k hk t).2 (point l hl t).1
      _ = (a k / W k) * (5 * a l) := by
        rw [← Finset.mul_sum, slot_mass P W a slot hw hs l hl]
      _ = _ := by ring
  by_cases hd : Disjoint (slot i) (slot j)
  · rw [if_neg (not_not.mpr hd)]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro t _
    by_cases hti : t ∈ slot i
    · have htj : t ∉ slot j := fun h => Finset.disjoint_left.mp hd hti h
      simp [slotLoad, htj]
    · simp [slotLoad, hti]
  · rw [if_pos hd]
    rcases le_total (W i) (W j) with h | h
    · rw [max_eq_right h]
      simpa only [mul_comm] using bound j hj i hi
    · rw [max_eq_left h]
      exact bound i hi j hj

end G76

namespace G76

namespace Window

/-- The two orientations have three blocks each. -/
def block (e : Bool) (j : ℕ) : ℕ := (if e then 0 else 3) + j

def offset (D : ℕ) (e : Bool) (j l W : ℕ) : ℕ :=
  block e j * (10*D) + (if e then 8*l else 8*(D-l)) + 2*W

lemma within {D : ℕ} (e : Bool) (j : ℕ) {l W : ℕ} (hl : l < D) (hw : 4*W ≤ D) :
    block e j * (10*D) ≤ offset D e j l W ∧
    offset D e j l W + 5*W ≤ (block e j + 1) * (10*D) := by
  unfold offset
  rw [Nat.add_mul, one_mul]
  split <;> omega

lemma fits {D : ℕ} (e : Bool) {j l W : ℕ} (hj : j < 3) (hl : l < D) (hw : 4*W ≤ D) :
    offset D e j l W + 5*W ≤ 60*D := by
  have h : block e j + 1 ≤ 6 := by unfold block; split <;> omega
  calc
    _ ≤ (block e j + 1) * (10*D) := (within e j hl hw).2
    _ ≤ 6 * (10*D) := Nat.mul_le_mul_right _ h
    _ = _ := by omega

end Window
open Window

/-- The half-open interval of five times the width, in a block of length 10D. -/
noncomputable def windows (D : ℕ) (e : Bool) (j l W : ℕ) : Finset (Fin (60*D)) :=
  Finset.univ.filter (fun i => offset D e j l W ≤ i.val ∧ i.val < offset D e j l W + 5*W)

theorem window_size {D : ℕ} (e : Bool) {j l W : ℕ} (hj : j < 3) (hl : l < D)
    (hw : 4*W ≤ D) : (windows D e j l W).card = 5*W := by
  let a := offset D e j l W
  have fit : a + 5*W ≤ 60*D := fits e hj hl hw
  let g (x : ℕ) (hx : x ∈ Finset.range (5*W)) : Fin (60*D) :=
    ⟨a+x, by have := Finset.mem_range.mp hx; omega⟩
  rw [← Finset.card_range (5*W)]
  symm
  refine Finset.card_bij g ?_ ?_ ?_
  · intro x hx
    have := Finset.mem_range.mp hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change a ≤ a+x ∧ a+x < a+5*W
    omega
  · intro x hx y hy he
    exact Nat.add_left_cancel (show a+x=a+y from congrArg Fin.val he)
  · intro i hi
    have ha : a ≤ i.val ∧ i.val < a+5*W := (Finset.mem_filter.mp hi).2
    refine ⟨i.val - a, Finset.mem_range.mpr (by omega), ?_⟩
    apply Fin.ext
    change a + (i.val - a) = i.val
    omega

theorem window_meet {D : ℕ} {e f : Bool} {j k l m W w : ℕ} (hj : j < 3) (hk : k < 3)
    (hl : l < D) (hm : m < D) (hW : 4*W ≤ D) (hw : 4*w ≤ D)
    (hi : ¬Disjoint (windows D e j l W) (windows D f k m w)) :
    e = f ∧ j = k ∧ ((W = w → l < m+W ∧ m < l+W) ∧
      (8*w ≤ W → if e then 64*l+9*W ≤ 64*m ∧ 8*m < 8*l+7*W
                       else 64*m+9*W ≤ 64*l ∧ 8*l < 8*m+7*W)) := by
  obtain ⟨i, h₁, h₂⟩ := Finset.not_disjoint_iff.mp hi
  obtain ⟨a,b⟩ := (Finset.mem_filter.mp h₁).2
  obtain ⟨c,d⟩ := (Finset.mem_filter.mp h₂).2
  have eq : block e j = block f k := by
    obtain ⟨u,v⟩ := within e j hl hW
    obtain ⟨y,z⟩ := within f k hm hw
    by_contra hn
    rcases lt_or_gt_of_ne hn with h|h
    · have := Nat.mul_le_mul_right (10*D) (show block e j + 1 ≤ block f k from h)
      omega
    · have := Nat.mul_le_mul_right (10*D) (show block f k + 1 ≤ block e j from h)
      omega
  have he : e=f ∧ j=k := by
    cases e <;> cases f <;> norm_num [block] at eq ⊢ <;> omega
  obtain ⟨rfl, rfl⟩ := he
  refine ⟨rfl, rfl, ?_⟩
  cases e <;> simp only [offset, Bool.false_eq_true, if_false, if_true] at a b c d ⊢ <;>
    constructor <;> intro h <;> constructor <;> omega

end G76

namespace G76
open scoped Classical

/-- The two signs use opposite orientations on the time axis. -/
def inBand (e : Bool) (l m W : ℕ) : Prop :=
  if e then 64*l+9*W ≤ 64*m ∧ 8*m < 8*l+7*W
  else 64*m+9*W ≤ 64*l ∧ 8*l < 8*m+7*W

/-- Conditions forced by overlapping time slots, sorted by the larger width.
The equal-scale case imposes the label window in both directions. -/
def compatible {ι : Type} (e : ι → Bool) (j l W : ι → ℕ) (i k : ι) : Prop :=
  e i = e k ∧ j i = j k ∧
    ((W i = W k ∧ l i < l k + W i ∧ l k < l i + W i) ∨
     (8 * W k ≤ W i ∧ inBand (e i) (l i) (l k) (W i)) ∨
     (8 * W i ≤ W k ∧ inBand (e k) (l k) (l i) (W k)))

noncomputable def pairCharge {ι : Type} (r : ι → Rect) (W : ι → ℕ)
    (a : ι → ℝ) (ok : ι → ι → Prop) (i k : ι) : ℝ :=
  if ¬Disjoint (Set.Icc (r i).1 (r i).2) (Set.Icc (r k).1 (r k).2) ∧ ok i k
  then a i * a k / (max (W i) (W k) : ℕ) else 0

/-- A combinatorial hypothesis without random events, integration or a
packing conclusion. Each rectangle distributes unit mass over portions.
For each pair the product is charged only when its geometry and labels permit it. -/
def PortionEstimate : Prop :=
  ∀ (F : Finset Rect) (D : ℕ), 1514 ≤ D →
    AxisRegular F Prod.fst → AxisRegular F Prod.snd → AntiBoxes F →
    (∀ p : Pt, (F.filter (fun R => p ∈ Set.Icc R.1 R.2)).card ≤ D) →
    ∃ (P : Finset ℕ) (r : ℕ → Rect) (W : ℕ → ℕ) (a : ℕ → ℝ)
      (e : ℕ → Bool) (j l : ℕ → ℕ),
      (∀ i ∈ P, r i ∈ F) ∧ (∀ i ∈ P, 0 < W i) ∧
      (∀ i ∈ P, 4 * W i ≤ D) ∧ (∀ i ∈ P, 0 ≤ a i) ∧
      (∀ i ∈ P, j i < 3) ∧ (∀ i ∈ P, l i < D) ∧
      (∀ R ∈ F, fiberMass P r a R = 1) ∧
      (∀ i ∈ P, ∀ k ∈ P, j i = j k → W i = W k ∨ 8*W k ≤ W i ∨ 8*W i ≤ W k) ∧
      (∑ i ∈ P, ∑ k ∈ P, pairCharge r W a (compatible e j l W) i k) ≤ 1009 * F.card

theorem profile_from_slots {ι : Type} (F : Finset Rect) (P : Finset ι) {D : ℕ}
    (r : ι → Rect) (W : ι → ℕ) (a : ι → ℝ) (ok : ι → ι → Prop)
    (slot : ι → Finset (Fin (60 * D)))
    (hr : ∀ i ∈ P, r i ∈ F) (hw : ∀ i ∈ P, 0 < W i) (ha : ∀ i ∈ P, 0 ≤ a i)
    (hm : ∀ R ∈ F, fiberMass P r a R = 1)
    (hs : ∀ i ∈ P, (slot i).card = 5 * W i)
    (hok : ∀ i ∈ P, ∀ k ∈ P, ¬Disjoint (slot i) (slot k) → ok i k)
    (hc : (∑ i ∈ P, ∑ k ∈ P, pairCharge r W a ok i k) ≤ 1009 * F.card) :
    GridBound F D := by
  let x := slotLoad P W a slot
  refine ⟨fun t => fiberMass P r (x t),?_,?_,?_⟩
  · intro t R _
    apply Finset.sum_nonneg
    intro i hi
    have hn := ha i (Finset.mem_filter.mp hi).1
    unfold x slotLoad
    split
    · exact div_nonneg hn (Nat.cast_nonneg _)
    · exact le_rfl
  · intro R hR
    unfold fiberMass
    rw [Finset.sum_comm]
    calc
      _ = ∑ i ∈ P.filter (fun i => r i = R), 5 * a i :=
        Finset.sum_congr rfl (fun i hi => slot_mass P W a slot hw hs i (Finset.mem_filter.mp hi).1)
      _ = 5 * fiberMass P r a R := (Finset.mul_sum ..).symm
      _ = 5 := by rw [hm R hR,mul_one]
  · have hu : 5 * (∑ i ∈ P, ∑ k ∈ P, pairCharge r W a ok i k) ≤
        5045 * (F.card:ℝ) := by linarith
    apply le_trans _ hu
    simp only [expand_ordered F P r _ hr]
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    by_cases h : ¬Disjoint (Set.Icc (r i).1 (r i).2) (Set.Icc (r k).1 (r k).2)
    · simp only [pairCharge, h, not_false_eq_true, true_and, ite_true]
      refine (slot_pair P W a slot hw ha hs i hi k hk).trans ?_
      by_cases ho : ok i k
      · rw [if_pos ho]
        split
        · exact le_rfl
        · have hi' := ha i hi
          have hk' := ha k hk
          positivity
      · rw [if_neg ho, if_neg (fun hz => ho (hok i hi k hk hz)), mul_zero]
    · simp [h,pairCharge]

end G76

/- ## 5. Sampling, integer multicovers and rounding -/

/- Deterministic counting estimate after retaining many four-point certificates. -/
namespace G76

namespace FineNum

private theorem exp1675_lower : (18225000 : ℝ) ≤ Real.exp (67/4) := by
  have he : (2718:ℝ)/1000 ≤ Real.exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
  have hh : (18225000 : ℝ)^4 < Real.exp (67/4)^4 := by
    calc
      _ < ((2718:ℝ)/1000)^67 := by norm_num
      _ ≤ (Real.exp 1)^67 := pow_le_pow_left₀ (by norm_num) he _
      _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  by_contra! hl
  exact hh.not_ge (pow_le_pow_left₀ (Real.exp_pos _).le hl.le _)

private theorem amplified_codes {n j t : ℕ}
    (h : 3 * (n:ℝ) ≤ j * (Real.exp (67/4) * t)) :
    (n.choose j : ℝ) * 3^j ≤ Real.exp ((j:ℝ) * (71/4)) * (t:ℝ)^j := by
  have hj : 0 ≤ (j:ℝ) := Nat.cast_nonneg j
  calc
    (n.choose j : ℝ) * 3^j ≤ ((n:ℝ)^j / j.factorial) * 3^j :=
      mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div j n) (by positivity)
    _ = (3 * (n:ℝ))^j / j.factorial := by rw [mul_pow]; ring
    _ ≤ ((j:ℝ) * (Real.exp (67/4) * t))^j / j.factorial := by gcongr
    _ = ((j:ℝ)^j / j.factorial) * ((Real.exp (67/4))^j * (t:ℝ)^j) := by
      rw [mul_pow, mul_pow]; ring
    _ ≤ Real.exp j * ((Real.exp (67/4))^j * (t:ℝ)^j) :=
      mul_le_mul_of_nonneg_right (Real.pow_div_factorial_le_exp _ hj _) (by positivity)
    _ = _ := by
      rw [← mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 2
      ring

private theorem amplified_miss {n b : ℕ} (m : ℕ) (hn : 0 < n) (hb : b ≤ n) :
    ((n-b:ℕ):ℝ)^m ≤ Real.exp ((m:ℝ) * -((b:ℝ)/n)) * (n:ℝ)^m := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  rw [Real.exp_nat_mul, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  calc
    ((n-b:ℕ):ℝ) = (1 - (b:ℝ) / n) * n := by
      rw [Nat.cast_sub hb, sub_mul, one_mul, div_mul_cancel₀ _ hp.ne']
    _ ≤ Real.exp (-((b:ℝ) / n)) * n :=
      mul_le_mul_of_nonneg_right (Real.one_sub_le_exp_neg _) hp.le

private theorem quotient_gap (a b q : ℕ) (hb : 0 < b) (hq : q = a/b) :
    a < b * (q+1) := by
  rw [hq, Nat.mul_add, Nat.mul_one]
  have := Nat.mod_add_div a b
  have := Nat.mod_lt a hb
  omega

theorem amplified_lt (n k s t m : ℕ) (hk : 10000 ≤ k) (hn : k ≤ n)
    (hs : s = n/(300000*k)+1) (ht : t = k/80) (hm : m = 75*n/k + 1)
    (hcap : (k-4*t)*s ≤ n) :
    n.choose (4*s) * 3^(4*s) * (n - (k-4*t)*s)^m < n^m * (t^4)^s := by
  have hk' : 0 < k := by omega
  have hn' : 0 < n := by omega
  have hpos : (0:ℝ) < n := by exact_mod_cast hn'
  have hsp : (0:ℝ) < s := by exact_mod_cast (show 0 < s by rw [hs]; exact Nat.succ_pos _)
  have htp : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hcode : 3 * (n:ℝ) ≤ ((4*s:ℕ):ℝ) * (Real.exp (67/4) * t) := by
    have hu : n < 300000*k*s := by
      rw [hs]
      exact quotient_gap _ _ _ (by positivity) rfl
    have hu' : (n:ℝ) < 300000*k*s := by exact_mod_cast hu
    have h81 : (k:ℝ) ≤ 81 * t := by exact_mod_cast (show k ≤ 81*t by omega)
    push_cast
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right exp1675_lower htp.le) (by positivity))
    linarith [mul_le_mul_of_nonneg_right h81 hsp.le]
  have hratio : 71 * (n:ℝ) < (m:ℝ) * ((k-4*t:ℕ):ℝ) := by
    have hq : 75 * n < k * m := by
      rw [hm]
      exact quotient_gap _ _ _ hk' rfl
    have ht' : 19*k ≤ 20*(k-4*t) := by omega
    have hmul := Nat.mul_le_mul_left m ht'
    rw [show m * (19*k) = 19*(k*m) by ring,
      show m * (20*(k-4*t)) = 20*(m*(k-4*t)) by ring] at hmul
    exact_mod_cast (show 71*n < m*(k-4*t) by omega)
  have hneg : ((4*s:ℕ):ℝ) * (71/4) + (m:ℝ) * -((((k-4*t)*s:ℕ):ℝ)/n) < 0 := by
    push_cast
    field_simp
    linarith [mul_lt_mul_of_pos_right hratio hsp]
  have hlt : (n.choose (4*s):ℝ) * 3^(4*s) * ((n - (k-4*t)*s:ℕ):ℝ)^m <
      (n:ℝ)^m * ((t:ℝ)^4)^s := by
    calc
      _ ≤ (Real.exp (((4*s:ℕ):ℝ) * (71/4)) * (t:ℝ)^(4*s)) *
          (Real.exp ((m:ℝ) * -((((k-4*t)*s:ℕ):ℝ)/n)) * (n:ℝ)^m) :=
        mul_le_mul (amplified_codes hcode) (amplified_miss m hn' hcap)
          (by positivity) (by positivity)
      _ = Real.exp (((4*s:ℕ):ℝ) * (71/4) + (m:ℝ) * -((((k-4*t)*s:ℕ):ℝ)/n)) *
          ((n:ℝ)^m * ((t:ℝ)^4)^s) := by rw [Real.exp_add, pow_mul]; ring
      _ < _ := mul_lt_of_lt_one_left (by positivity) (Real.exp_lt_one_iff.mpr hneg)
  exact_mod_cast hlt

end FineNum

theorem fine_amplified (n k s t m : ℕ) (hk : 10000 ≤ k) (hn : k ≤ n)
    (hs : s = n/(300000*k)+1) (ht : t = k/80) (hm : m = 75*n/k + 1) :
    n.choose (4*s) * 3^(4*s) * (n - (k-4*t)*s)^m < n^m * (t^4)^s := by
  by_cases hcap : (k-4*t)*s ≤ n
  · exact FineNum.amplified_lt n k s t m hk hn hs ht hm hcap
  have hp : 0 < n := by omega
  have ht' : 0 < t := by omega
  have hm' : 0 < m := by rw [hm]; exact Nat.succ_pos _
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge hcap), zero_pow hm'.ne', Nat.mul_zero]
  positivity

end G76

open scoped Finset
namespace G76

/-- Integer multicovers of sufficiently high multiplicity can be pierced
with the stated factor. This proposition is an explicit input below. -/
def FineCover : Prop :=
  ∀ {F : Finset Rect} {P : Finset Pt} {w : Pt → ℕ} {q : ℕ},
    10000 ≤ q → Multicover F P w q →
      ∃ N : Finset Pt, N.card * q ≤ 80 * (∑ p ∈ P, w p) ∧ Hits F N

/-- Replicating each point 10000 times works even for small positive k. -/
theorem fine_net (h : FineCover) (k : ℕ) (hk : 0 < k) (A : Finset Pt) :
    ∃ N : Finset Pt, N.card * k ≤ 80 * A.card ∧ HitsRichRectangles k A N := by
  have hq : 10000 ≤ 10000 * k := by omega
  have hc : Multicover (boxes k A) A (fun _ => 10000) (10000 * k) := by
    intro R hr
    rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm 10000 k]
    exact Nat.mul_le_mul_right _ (boxes_rich hr)
  obtain ⟨N,hN,hits⟩ := h hq hc
  refine ⟨N, ?_, (hits_iff_boxes hk A N).mpr hits⟩
  rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm 10000 k, ← Nat.mul_assoc,
    ← Nat.mul_assoc] at hN
  exact Nat.le_of_mul_le_mul_right hN (by decide)

end G76

open scoped Finset
namespace G76

/-- One finite sample controls all disjoint families simultaneously, without
an initial finite list of candidate rectangles or any general position assumption. -/
theorem fine_uniform_sample (A : Finset Pt) (k : ℕ) (hk : 10000 ≤ k) (hn : k ≤ A.card) :
    ∃ S ⊆ A, S.card ≤ 75 * A.card / k + 1 ∧
      ∀ G : Finset Rect, Separated G →
      (∀ R ∈ G, k ≤ (A.filter (fun p => p ∈ Set.Icc R.1 R.2)).card) →
      (∀ R ∈ G, ∀ p ∈ S, p ∉ Set.Icc R.1 R.2) → G.card ≤ A.card / (300000*k) := by
  classical
  let t := k / 80
  let s := A.card / (300000*k) + 1
  let m := 75 * A.card / k + 1
  obtain ⟨u, hu, good⟩ := few_certificates A
    (fine_amplified A.card k s t m hk hn rfl rfl rfl)
  let S := Finset.univ.image u
  have hsub : S ⊆ A := by
    intro p hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
    exact Fintype.mem_piFinset.mp hu i
  have hcount : S.card ≤ m := by
    simpa using (Finset.card_image_le (s := Finset.univ) (f := u))
  refine ⟨S, hsub, hcount, ?_⟩
  intro G hsep hr hmiss
  by_contra! hbig
  obtain ⟨H, hh, hs⟩ := Finset.exists_subset_card_eq (show s ≤ G.card from hbig)
  have hd : Separated H := fun R hR T hT => hsep R (hh hR) T (hh hT)
  have ht : 0 < t := by unfold t; omega
  have hb : 4*t ≤ k := by unfold t; omega
  obtain ⟨L, hl, hL⟩ := many_groups A H (k-4*t) t hd
    (fun R hR => many_four A R k t ht hb (hr R (hh hR)))
  rw [hs] at hl
  apply good L hl
  · intro P hp
    obtain ⟨he, hf, hg⟩ := hL P hp
    exact ⟨he.trans hs, fun B hB => by
      obtain ⟨hb1,hb2,_,hb4⟩ := hf B hB
      exact ⟨hb1,hb2,hb4⟩, hg⟩
  · intro P hp B hB i hi
    obtain ⟨-,hc,⟨R,hR,hcR⟩,-⟩ := (hL P hp).2.1 B hB
    have hne : B.Nonempty := Finset.card_pos.mp (by omega)
    exact hmiss R (hh hR) (u i) (Finset.mem_image_of_mem u (Finset.mem_univ i))
      (bbox_minimal hne hcR hi)

/-- Pull the sample back across a rectangle map that preserves disjointness
and decodes lifted input points. -/
theorem fine_decoded_sample (F : Finset Rect) (A : Finset Pt) (k : ℕ)
    (f : Rect → Rect) (g : Pt → Pt) (hk : 10000 ≤ k) (hn : k ≤ A.card)
    (hr : ∀ R ∈ F, k ≤ (A.filter (fun p => p ∈ Set.Icc (f R).1 (f R).2)).card)
    (hg : ∀ R : Rect, ∀ p ∈ A, p ∈ Set.Icc (f R).1 (f R).2 → p ∈ g ⁻¹' Set.Icc R.1 R.2)
    (hf : ∀ R T : Rect, Disjoint (Set.Icc R.1 R.2) (Set.Icc T.1 T.2) →
      Disjoint (Set.Icc (f R).1 (f R).2) (Set.Icc (f T).1 (f T).2)) :
    ∃ N : Finset Pt, N.card ≤ 75 * A.card / k + 1 ∧
    ∀ G ⊆ F, Separated G → (∀ R ∈ G, ∀ p ∈ N, p ∉ Set.Icc R.1 R.2) →
      G.card ≤ A.card / (300000*k) := by
  obtain ⟨S, hS, hc, hh⟩ := fine_uniform_sample A k hk hn
  refine ⟨S.image g, Finset.card_image_le.trans hc, ?_⟩
  intro G hsub hd hmiss
  have hi : Set.InjOn f (↑G : Set Rect) := by
    intro R hR T hT he
    by_contra hne
    have hdis := hf R T (hd R hR T hT hne)
    obtain ⟨p,hp⟩ := Finset.card_pos.mp ((show 0 < k by omega).trans_le (hr R (hsub hR)))
    have hmem := (Finset.mem_filter.mp hp).2
    rw [← he] at hdis
    exact Set.disjoint_left.mp hdis hmem hmem
  rw [← Finset.card_image_iff.mpr hi]
  apply hh (G.image f)
  · intro R hR T hT hne
    obtain ⟨R', hR', rfl⟩ := Finset.mem_image.mp hR
    obtain ⟨T', hT', rfl⟩ := Finset.mem_image.mp hT
    exact hf _ _ (hd R' hR' T' hT' fun h => hne (congrArg f h))
  · intro R hR
    obtain ⟨R', hR', rfl⟩ := Finset.mem_image.mp hR
    exact hr R' (hsub hR')
  · intro R hR p hp hpr
    obtain ⟨R',hR',rfl⟩ := Finset.mem_image.mp hR
    exact hmiss R' hR' (g p) (Finset.mem_image_of_mem g hp) (hg R' p (hS hp) hpr)

/-- The sampling result for arbitrary integer multiplicities. -/
theorem fine_thin_multicover {F : Finset Rect} {P : Finset Pt} {w : Pt → ℕ} {q : ℕ}
    (hn : F.Nonempty) (h : Multicover F P w q) (hq : 10000 ≤ q) :
    ∃ S : Finset Pt, S.card ≤ 75 * (∑ p ∈ P, w p) / q + 1 ∧
      AtMost (remains F S) ((∑ p ∈ P, w p) / (300000*q)) := by
  obtain ⟨A,f,g,ha,hr,hg,hf⟩ := lift_weights P w
  have hrich (R : Rect) (hR : R ∈ F) :
      q ≤ (A.filter (fun p => p ∈ Set.Icc (f R).1 (f R).2)).card :=
    (h R hR).trans (hr R)
  obtain ⟨R,hR⟩ := hn
  have hn' := (hrich R hR).trans (Finset.card_filter_le _ _)
  obtain ⟨S,hs,hsmall⟩ := fine_decoded_sample F A q f g hq hn' hrich hg hf
  rw [← ha]
  refine ⟨S,hs,?_⟩
  intro G hG hd
  exact hsmall G (hG.trans (Finset.filter_subset _ _)) hd
    (fun _ hh => (Finset.mem_filter.mp (hG hh)).2)

theorem fine_budget (n q : ℕ) (hn : q ≤ n) :
    (75*n/q + 1 + 1452960 * (n/(300000*q))) * q ≤ 80*n := by
  have hr := Nat.div_mul_le_self n (300000*q)
  rw [← Nat.mul_assoc, Nat.mul_comm _ 300000, Nat.mul_assoc] at hr
  have hc := Nat.div_mul_le_self (75*n) q
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_assoc 1452960]
  by_cases h : n/(300000*q) = 0
  · rw [h,Nat.zero_mul]; omega
  have := Nat.mul_le_mul_right q (Nat.pos_of_ne_zero h)
  rw [Nat.one_mul] at this
  omega

end G76

namespace G76
namespace FineMW

/-- Twenty-four r steps suppress the worst-case growth by a factor 2^17.
Working in complete blocks avoids the use of logarithms. -/
private theorem decay_block (r : ℕ) (hr : 0 < r) :
    2^17 * (2*r-1)^(24*r) ≤ (2*r)^(24*r) := by
  have hp : (0 : ℝ) < r := by exact_mod_cast hr
  have hex : (2 : ℝ)^17 ≤ Real.exp 12 := by
    have hl : (27:ℝ)/10 ≤ Real.exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
    calc
      _ ≤ ((27:ℝ)/10)^12 := by norm_num
      _ ≤ (Real.exp 1)^12 := pow_le_pow_left₀ (by norm_num) hl _
      _ = Real.exp 12 := by rw [← Real.exp_nat_mul]; norm_num
  have hold : ((2*r-1:ℕ) : ℝ) ≤ Real.exp (-(1/(2*(r:ℝ)))) * (2*r) := by
    calc
      _ = (1-1/(2*(r:ℝ))) * (2*r) := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2*r), sub_mul, one_mul,
          div_mul_cancel₀ _ (by positivity)]
        push_cast
        rfl
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.one_sub_le_exp_neg _) (by positivity)
  have hneg : Real.exp 12 * Real.exp (-(1/(2*(r:ℝ))))^(24*r) = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    have hz : (12 : ℝ) + ((24*r : ℕ) : ℝ) * -(1 / (2*(r:ℝ))) = 0 := by
      push_cast
      field_simp
      ring
    rw [hz, Real.exp_zero]
  have hle : (2:ℝ)^17 * (((2*r-1:ℕ):ℝ)^(24*r)) ≤ (2*(r:ℝ))^(24*r) := by
    calc
      _ ≤ Real.exp 12 * (Real.exp (-(1/(2*(r:ℝ)))) * (2*r))^(24*r) :=
        mul_le_mul hex (pow_le_pow_left₀ (by positivity) hold _) (by positivity)
          (Real.exp_pos _).le
      _ = _ := by rw [mul_pow, ← mul_assoc, hneg, one_mul]
  exact_mod_cast hle

private theorem fine_lower (r u m n h v V : ℕ) (hr : 0 < r) (hn : n ≤ u)
    (hm : m = 24*r*u) (hv : v ≤ V) (he : v * 2^h = 2^m)
    (hb : V * (2*r)^m ≤ n * (2*r-1)^m * 2^m) : 16*u ≤ h := by
  have hg := Nat.pow_le_pow_left (decay_block r hr) u
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← hm] at hg
  have hu : n ≤ 2^u := hn.trans (show u < 2^u from Nat.lt_two_pow_self).le
  have hpos : 0 < (2*r-1)^m := Nat.pow_pos (by omega)
  have hvp : 0 < v := by
    by_contra! h
    have hz : v = 0 := by omega
    rw [hz, Nat.zero_mul] at he
    exact (Nat.pow_pos (by decide : 0 < 2) (n := m)).ne' he.symm
  have hh : v * 2^(17*u) * (2*r-1)^m ≤ v * 2^(u+h) * (2*r-1)^m := by
    calc
      _ = v * (2^(17*u) * (2*r-1)^m) := Nat.mul_assoc _ _ _
      _ ≤ V * (2*r)^m := Nat.mul_le_mul hv hg
      _ ≤ n * (2*r-1)^m * 2^m := hb
      _ ≤ 2^u * (2*r-1)^m * 2^m :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hu)
      _ = _ := by rw [← he, pow_add]; ring
  have hpow := Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_right hh hpos) hvp
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
  omega

end FineMW

/-- A weighted depth bound yields a q-fold cover of cost at most 3rq/2
for some q ≥ 10000. There is no choice of an optimal fractional solution. -/
theorem fine_fractional (F : Finset Rect) (r : ℕ) (hr : 0 < r) (h : DepthAt F r) :
    ∃ (P : Finset Pt) (w : Pt → ℕ) (q : ℕ), 10000 ≤ q ∧
      2 * (∑ p ∈ P, w p) ≤ 3*r*q ∧
      ∀ R ∈ F, q ≤ ∑ p ∈ P.filter (fun p => p ∈ Set.Icc R.1 R.2), w p := by
  let u := F.card + 10000
  obtain ⟨P,w,v,hP,hi,hv⟩ := weighted_steps F r h (24*r*u)
  refine ⟨P,w,16*u,by unfold u; omega,?_,?_⟩
  · rw [hP]
    exact le_of_eq (by ring)
  intro R hR
  exact FineMW.fine_lower r u (24*r*u) F.card _ (v R) (∑ T ∈ F, v T) hr
    (by unfold u; omega) rfl (Finset.single_le_sum (f := v) (fun _ _ => Nat.zero_le _) hR)
    (hi R hR) hv

end G76

open scoped Finset
namespace G76

private theorem fine_atleast {F : Finset Rect} {P : Finset Pt}
    {w : Pt → ℕ} {q : ℕ} (hn : F.Nonempty) (h : Multicover F P w q) :
    q ≤ ∑ p ∈ P, w p := by
  obtain ⟨R,hR⟩ := hn
  exact (h R hR).trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))

private theorem fine_cost {n q : ℕ} {S T : Finset Pt} (hn : q ≤ n)
    (hs : S.card ≤ 75*n/q+1) (ht : T.card ≤ 1452960 * (n/(300000*q))) :
    (S ∪ T).card * q ≤ 80*n :=
  (Nat.mul_le_mul_right _ ((Finset.card_union_le S T).trans (Nat.add_le_add hs ht))).trans
    (fine_budget n q hn)

theorem fine_pierce (h : DepthControl 12108) (d : ℕ)
    (F : Finset Rect) (ho : ∀ R ∈ F, R.1 ≤ R.2) (hd : AtMost F d) :
    ∃ N : Finset Pt, N.card ≤ 1452960*d ∧ Hits F N := by
  induction d using Nat.strong_induction_on generalizing F with
  | h d ih =>
    by_cases hn : F.Nonempty
    · obtain ⟨R,hR⟩ := hn
      have hd' : 0 < d := by
        have he : Separated {R} := by simp [Separated]
        have hx := hd {R} (Finset.singleton_subset_iff.mpr hR) he
        rw [Finset.card_singleton] at hx
        exact hx
      have hr : 0 < 12108*d := Nat.mul_pos (by decide) hd'
      obtain ⟨P,w,q,hq,hb,hw⟩ := fine_fractional F _ hr (h F ho d hd)
      have hn' : F.Nonempty := ⟨R,hR⟩
      obtain ⟨S,hs,hsmall⟩ := fine_thin_multicover hn' hw hq
      let n := ∑ p ∈ P, w p
      have hq' : 0 < q := by omega
      have hlt : n/(300000*q) < d := by
        apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < 300000*q)).mpr
        have hpos := Nat.mul_pos hd' hq'
        change 2*n ≤ 3*(12108*d)*q at hb
        rw [Nat.mul_assoc 3, Nat.mul_assoc 12108] at hb
        rw [Nat.mul_left_comm]
        omega
      obtain ⟨T,ht,hh⟩ := ih _ hlt (remains F S)
        (fun R hr => ho R (Finset.mem_filter.mp hr).1) hsmall
      refine ⟨S ∪ T,?_,hits_union hh⟩
      apply Nat.le_of_mul_le_mul_right _ hq'
      have hc := fine_cost (fine_atleast hn' hw) hs ht
      rw [Nat.mul_assoc 3, Nat.mul_assoc 12108] at hb
      rw [Nat.mul_assoc]
      omega
    · exact ⟨∅,Nat.zero_le _,fun R hR => (hn ⟨R,hR⟩).elim⟩

theorem fine_cover_of_control (h : DepthControl 12108) : FineCover := by
  intro F P w q hq hw
  by_cases hn : F.Nonempty
  · have ho (R : Rect) (hR : R ∈ F) : R.1 ≤ R.2 := by
      by_contra hno
      have he : P.filter (fun p => p ∈ Set.Icc R.1 R.2) = ∅ := by
        ext p
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        exact fun he => hno (he.2.1.trans he.2.2)
      have hm := hw R hR
      rw [he, Finset.sum_empty] at hm
      omega
    obtain ⟨S,hs,hsmall⟩ := fine_thin_multicover hn hw hq
    obtain ⟨T,ht,hh⟩ := fine_pierce h _ (remains F S)
      (fun R hr => ho R (Finset.mem_filter.mp hr).1) hsmall
    exact ⟨S ∪ T,fine_cost (fine_atleast hn hw) hs ht,hits_union hh⟩
  · exact ⟨∅, by simp, fun R hr => (hn ⟨R,hr⟩).elim⟩

theorem grid_to_core (h : GridEstimate) : CorePacking 12108 := by
  intro F D _ hx hy ha hD
  by_cases hd : 1514 ≤ D
  · exact grid_packing (fun R hr => ⟨(hx.1 R hr).le,(hy.1 R hr).le⟩) (h F D hd hx hy ha hD)
  obtain ⟨G,hg,hs,hc⟩ := quadratic_core hx hy hD
  exact ⟨G,hg,hs,hc.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))⟩

theorem core_to_80 (h : CorePacking 12108) (k : ℕ) (hk : 0 < k)
    (A : Finset (ℝ × ℝ)) :
    ∃ N : Finset (ℝ × ℝ), #N * k ≤ 80 * #A ∧ HitsRichRectangles k A N :=
  fine_net (fine_cover_of_control (control_of_core h)) k hk A

end G76

open scoped Finset
namespace G76

theorem portions_to_grid (h : PortionEstimate) : GridEstimate := by
  intro F D hd hx hy hn hD
  obtain ⟨P,r,W,a,e,j,l,hr,hw,hfit,ha,hj,hl,hm,hgap,hc⟩ := h F D hd hx hy hn hD
  let s := fun i => windows D (e i) (j i) (l i) (W i)
  apply profile_from_slots F P r W a (compatible e j l W) s hr hw ha hm
    (fun i hi => window_size _ (hj i hi) (hl i hi) (hfit i hi)) _ hc
  intro i hi k hk hov
  obtain ⟨h₁,h₂,he,hs⟩ := window_meet (hj i hi) (hj k hk) (hl i hi) (hl k hk)
    (hfit i hi) (hfit k hk) hov
  refine ⟨h₁,h₂,?_⟩
  rcases hgap i hi k hk h₂ with h | h | h
  · exact .inl ⟨h,he h⟩
  · exact .inr (.inl ⟨h,hs h⟩)
  · have hrev : ¬Disjoint (s k) (s i) := fun hz => hov hz.symm
    have hb := window_meet (hj k hk) (hj i hi) (hl k hk) (hl i hi)
      (hfit k hk) (hfit i hi) hrev
    exact .inr (.inr ⟨h,hb.2.2.2 h⟩)

theorem portions_to_80 (h : PortionEstimate) (k : ℕ) (hk : 0 < k)
    (A : Finset (ℝ × ℝ)) :
    ∃ N : Finset (ℝ × ℝ), #N * k ≤ 80 * #A ∧ HitsRichRectangles k A N :=
  core_to_80 (grid_to_core (portions_to_grid h)) k hk A

theorem portions_to_weak_net (h : PortionEstimate) :
    ∃ C : ℝ, ∀ k : ℕ, 0 < k → ∀ A : Finset (ℝ × ℝ),
      ∃ A', (#A' : ℝ) ≤ C * #A / k ∧ HitsRichRectangles k A A' := by
  refine ⟨80, ?_⟩
  intro k hk A
  obtain ⟨N,hN,hh⟩ := portions_to_80 h k hk A
  refine ⟨N,(le_div_iff₀ (by exact_mod_cast hk : (0 : ℝ) < k)).mpr ?_,hh⟩
  exact_mod_cast hN

end G76

/- ## 6. Dyadic labels, witnessed crossings and geometric transfer -/

/- Vertical predecessors at a fixed abscissa, including noncrossings. -/
namespace G76
def XIn (R : Rect) (x : ℝ) : Prop := R.1.1 ≤ x ∧ x ≤ R.2.1
def Taller (H T : Rect) : Prop := H.1.2 < T.1.2 ∧ T.2.2 < H.2.2
def VCross (H T : Rect) : Prop := Taller H T ∧ T.1.1 < H.1.1 ∧ H.2.1 < T.2.1

open scoped Classical in
noncomputable def col (F : Finset Rect) (l : Rect → ℕ) (T : Rect) (x : ℝ) (m : ℕ) : ℕ :=
  (F.filter (fun H => Taller H T ∧ XIn H x ∧ l H < m)).card

def GoodLabels (search : ℕ → (ℕ → ℕ) → ℕ) (F : Finset Rect) (d D : ℕ)
    (l : Rect → ℕ) (z : Rect → ℝ) : Prop :=
  ∀ T ∈ F, l T < D ∧ XIn T (z T) ∧ search d (col F l T (z T)) = l T ∧
    ∀ x : ℝ, XIn T x → col F l T x (2^d) < 2^d ∧ search d (col F l T x) ≤ l T
end G76

namespace G76

namespace Dyadic

/-- Search inside the block [b * 2^d, (b+1) * 2^d). -/
def search : ℕ → ℕ → (ℕ → ℕ) → ℕ
  | 0, b, _ => b
  | d+1, b, f =>
    if (2*b+1)*2^d ≤ f ((2*b+1)*2^d) then search d (2*b+1) f
    else search d (2*b) f

lemma left (d b : ℕ) : 2*b * 2^d = b * 2^(d+1) := by
  rw [pow_succ]
  ring

lemma right (d b : ℕ) : (2*b+1+1) * 2^d = (b+1) * 2^(d+1) := by
  rw [pow_succ]
  ring

lemma location (d b : ℕ) (f : ℕ → ℕ) :
    b * 2^d ≤ search d b f ∧ search d b f < (b+1)*2^d := by
  induction d generalizing b with
  | zero => simp [search]
  | succ d ih =>
    rw [search, ← left d b, ← right d b]
    split
    · exact ⟨(Nat.mul_le_mul_right _ (Nat.le_succ (2*b))).trans (ih (2*b+1)).1,
        (ih (2*b+1)).2⟩
    · exact ⟨(ih (2*b)).1, (ih (2*b)).2.trans_le
        (Nat.mul_le_mul_right _ (Nat.le_succ (2*b+1)))⟩

lemma same {x d a b : ℕ} (h₁ : a * 2^d ≤ x) (h₂ : x < (a+1) * 2^d)
    (h₃ : b * 2^d ≤ x) (h₄ : x < (b+1) * 2^d) : a = b := by
  by_contra hn
  rcases lt_or_gt_of_ne hn with h|h
  · exact (Nat.not_le_of_lt h₂) ((Nat.mul_le_mul_right (2^d) h).trans h₃)
  · exact (Nat.not_le_of_lt h₄) ((Nat.mul_le_mul_right (2^d) h).trans h₁)

lemma bounds (d b : ℕ) (f : ℕ → ℕ)
    (hl : b*2^d ≤ f (b*2^d)) (hu : f ((b+1)*2^d) < (b+1)*2^d)
    (k a : ℕ) (hk : k ≤ d) (ha : a*2^k ≤ search d b f)
    (hb : search d b f < (a+1)*2^k) :
    a*2^k ≤ f (a*2^k) ∧ f ((a+1)*2^k) < (a+1)*2^k := by
  induction d generalizing b with
  | zero =>
    have : k = 0 := by omega
    subst k
    have := same ha hb (location 0 b f).1 (location 0 b f).2
    subst a
    exact ⟨hl, hu⟩
  | succ d ih =>
    rcases hk.eq_or_lt with h|h
    · subst k
      have := same ha hb (location (d+1) b f).1 (location (d+1) b f).2
      subst a
      exact ⟨hl, hu⟩
    · rw [search] at ha hb
      rw [← left d b] at hl
      rw [← right d b] at hu
      split at ha
      · next hm =>
          rw [if_pos hm] at hb
          exact ih (2*b+1) hm hu (by omega) ha hb
      · next hm =>
          rw [if_neg hm] at hb
          exact ih (2*b) hl (lt_of_not_ge hm) (by omega) ha hb

lemma mono (d b : ℕ) (f g : ℕ → ℕ) (h : ∀ m, f m ≤ g m) :
    search d b f ≤ search d b g := by
  induction d generalizing b with
  | zero => simp [search]
  | succ d ih =>
    rw [search, search]
    by_cases hf : (2*b+1)*2^d ≤ f ((2*b+1)*2^d)
    · rw [if_pos hf, if_pos (hf.trans (h _))]
      exact ih _
    · rw [if_neg hf]
      split
      · exact ((location d (2*b) f).2.trans_le (location d (2*b+1) g).1).le
      · exact ih _

end Dyadic

def binLabel (d : ℕ) (f : ℕ → ℕ) : ℕ := Dyadic.search d 0 f

theorem binLabel_bounds (d : ℕ) (f : ℕ → ℕ) (hb : f (2^d) < 2^d) :
    binLabel d f < 2^d ∧ ∀ (k a : ℕ), k ≤ d → a*2^k ≤ binLabel d f →
      binLabel d f < (a+1)*2^k → a*2^k ≤ f (a*2^k) ∧ f ((a+1)*2^k) < (a+1)*2^k := by
  constructor
  · simpa [binLabel] using (Dyadic.location d 0 f).2
  · exact Dyadic.bounds d 0 f (by simp) (by simpa using hb)

theorem binLabel_mono (d : ℕ) (f g : ℕ → ℕ) (h : ∀ m, f m ≤ g m) :
    binLabel d f ≤ binLabel d g := Dyadic.mono d 0 f g h

theorem binLabel_unit (d : ℕ) (f : ℕ → ℕ) (hb : f (2^d) < 2^d) :
    binLabel d f ≤ f (binLabel d f) ∧ f (binLabel d f + 1) < binLabel d f + 1 := by
  simpa using (binLabel_bounds d f hb).2 0 (binLabel d f) (Nat.zero_le _) (by simp) (by simp)

end G76

namespace G76

/-- The rectangle itself contributes to the depth but never to its column. -/
theorem col_lt_depth {F : Finset Rect} {D : ℕ} {R : Rect} {x : ℝ}
    (hD : ∀ p : Pt, (F.filter (fun T => p ∈ Set.Icc T.1 T.2)).card ≤ D)
    (hR : R ∈ F) (hy : R.1.2 ≤ R.2.2) (hx : XIn R x)
    (l : Rect → ℕ) (m : ℕ) : col F l R x m < D := by
  classical
  unfold col
  refine lt_of_lt_of_le (Finset.card_lt_card ?_) (hD (x,R.1.2))
  constructor
  · intro T hT
    obtain ⟨ht,⟨hb,ha⟩,⟨hl,hr⟩,_⟩ := Finset.mem_filter.mp hT
    exact Finset.mem_filter.mpr ⟨ht,⟨hl,hb.le⟩,⟨hr,hy.trans ha.le⟩⟩
  · intro hs
    have hh := hs (Finset.mem_filter.mpr ⟨hR,⟨hx.1,le_rfl⟩,⟨hx.2,hy⟩⟩)
    exact (lt_irrefl _) (Finset.mem_filter.mp hh).2.1.1

/-- Updating the label of R cannot affect a column whose rectangle has a
bottom ordinate at most that of R. -/
private theorem col_update (F : Finset Rect) (l : Rect → ℕ) (u : ℕ)
    {R T : Rect} (h : T.1.2 ≤ R.1.2) :
    col F (Function.update l R u) T = col F l T := by
  classical
  funext x m
  unfold col
  congr 1
  ext S
  by_cases hs : S = R
  · subst S
    have hn : ¬ Taller R T := fun hh => h.not_gt hh.1
    simp [hn]
  · simp [Function.update_of_ne hs]

/-- Solve columns in increasing order of the bottom ordinate. Restricting
which labels have to be valid keeps the ambient family F fixed throughout. -/
theorem labels_search (search : ℕ → (ℕ → ℕ) → ℕ)
    (F : Finset Rect) (d D : ℕ) (hd : D ≤ 2^d)
    (hs : ∀ f : ℕ → ℕ, f (2^d) < 2^d → search d f ≤ f (search d f))
    (hx : AxisRegular F Prod.fst) (hy : AxisRegular F Prod.snd)
    (hD : ∀ p : Pt, (F.filter (fun R => p ∈ Set.Icc R.1 R.2)).card ≤ D) :
    ∃ (l : Rect → ℕ) (z : Rect → ℝ), GoodLabels search F d D l z := by
  classical
  suffices h : ∀ K ⊆ F, ∃ (l : Rect → ℕ) (z : Rect → ℝ), ∀ T ∈ K,
      l T < D ∧ XIn T (z T) ∧ search d (col F l T (z T)) = l T ∧
      ∀ x : ℝ, XIn T x → col F l T x (2^d) < 2^d ∧ search d (col F l T x) ≤ l T from
    h F (Finset.Subset.refl _)
  intro K
  induction K using Finset.strongInductionOn with
  | _ K ih =>
    intro hK
    by_cases hne : K.Nonempty
    case neg =>
      exact ⟨fun _ => 0,fun _ => 0,fun T ht => (hne ⟨T,ht⟩).elim⟩
    obtain ⟨R,hr,hmax⟩ := K.exists_max_image (fun R => R.1.2) hne
    obtain ⟨l,z,ih'⟩ := ih (K.erase R) (Finset.erase_ssubset hr)
      ((Finset.erase_subset R K).trans hK)
    have hR := hK hr
    have hb (x : ℝ) (h : XIn R x) (m : ℕ) : col F l R x m < D :=
      col_lt_depth hD hR (hy.1 R hR).le h l m
    let A := (Finset.range D).filter fun u => ∃ x, XIn R x ∧ search d (col F l R x) = u
    have mem (x : ℝ) (h : XIn R x) : search d (col F l R x) ∈ A := by
      have hd' := lt_of_lt_of_le (hb x h (2^d)) hd
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (lt_of_le_of_lt (hs _ hd') (hb x h _)),x,h,rfl⟩
    have hA : A.Nonempty := ⟨_,mem R.1.1 ⟨le_rfl,(hx.1 R hR).le⟩⟩
    obtain ⟨u,hu,hm⟩ := A.exists_max_image id hA
    obtain ⟨hud,x,hxR,he⟩ := Finset.mem_filter.mp hu
    refine ⟨Function.update l R u, Function.update z R x, ?_⟩
    intro T ht
    rw [col_update F l u (R := R) (T := T) (hmax T ht)]
    by_cases heq : T = R
    · subst T
      simp only [Function.update_self]
      exact ⟨Finset.mem_range.mp hud,hxR,he,
        fun y h => ⟨lt_of_lt_of_le (hb y h _) hd,hm _ (mem y h)⟩⟩
    · simp only [Function.update_of_ne heq]
      exact ih' T (Finset.mem_erase.mpr ⟨heq,ht⟩)

theorem labels_exist (F : Finset Rect) (d D : ℕ) (hd : D ≤ 2^d)
    (hx : AxisRegular F Prod.fst) (hy : AxisRegular F Prod.snd)
    (hD : ∀ p : Pt, (F.filter (fun R => p ∈ Set.Icc R.1 R.2)).card ≤ D) :
    ∃ (l : Rect → ℕ) (z : Rect → ℝ), GoodLabels binLabel F d D l z :=
  labels_search binLabel F d D hd (fun f h => (binLabel_unit d f h).1) hx hy hD

end G76

/- Strict growth along vertical crossings and the column estimate (4). -/
namespace G76
open scoped Classical

variable {F : Finset Rect} {d D : ℕ} {l : Rect → ℕ} {z : Rect → ℝ}
  {H T : Rect} {x : ℝ}

lemma VCross.xin (hv : VCross H T) (hx : XIn H x) : XIn T x :=
  ⟨hv.2.1.le.trans hx.1,hx.2.trans hv.2.2.le⟩

namespace Column

lemma mono (h : Taller H T) (m : ℕ) : col F l H x m ≤ col F l T x m := by
  apply Finset.card_le_card
  intro U hu
  obtain ⟨hf,ht,hx,hm⟩ := Finset.mem_filter.mp hu
  exact Finset.mem_filter.mpr ⟨hf,⟨ht.1.trans h.1,h.2.trans ht.2⟩,hx,hm⟩

/-- The column of T counts the entire lower part of the column of H
and every rectangle in the new label interval. -/
lemma gap {a b c : ℕ} (h : Taller H T) (hab : a ≤ b) (hbc : b ≤ c)
    (ha : a ≤ col F l H x a) (hc : col F l T x c < c) :
    (F.filter (fun U => Taller U T ∧ XIn U x ∧ a ≤ l U ∧ l U < b)).card + a < c := by
  let B := F.filter (fun U => Taller U T ∧ XIn U x ∧ a ≤ l U ∧ l U < b)
  let A := F.filter (fun U => Taller U H ∧ XIn U x ∧ l U < a)
  let C := F.filter (fun U => Taller U T ∧ XIn U x ∧ l U < c)
  have hd : Disjoint B A := by
    apply Finset.disjoint_left.mpr
    intro U hb hu
    exact (not_lt_of_ge (Finset.mem_filter.mp hb).2.2.2.1) (Finset.mem_filter.mp hu).2.2.2
  have sub : B ∪ A ⊆ C := by
    intro U hu
    rcases Finset.mem_union.mp hu with hb|ha'
    · obtain ⟨hf,ht,hx,_,hm⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_filter.mpr ⟨hf,ht,hx,hm.trans_le hbc⟩
    · obtain ⟨hf,ht,hx,hm⟩ := Finset.mem_filter.mp ha'
      exact Finset.mem_filter.mpr
        ⟨hf,⟨ht.1.trans h.1,h.2.trans ht.2⟩,hx,hm.trans_le (hab.trans hbc)⟩
  have bound := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint hd] at bound
  exact lt_of_le_of_lt ((Nat.add_le_add_left ha B.card).trans bound) hc

end Column

namespace GoodLabels

/-- Counting H itself prevents equality in monotonicity at its witness. -/
theorem witness_lt (h : GoodLabels binLabel F d D l z)
    (hH : H ∈ F) (hT : T ∈ F) (hv : VCross H T) :
    l H < binLabel d (col F l T (z H)) := by
  obtain ⟨_,hx,he,hh⟩ := h H hH
  have ht := (h T hT).2.2.2 (z H) (hv.xin hx)
  have hle : l H ≤ binLabel d (col F l T (z H)) := by
    rw [← he]
    exact binLabel_mono d _ _ (Column.mono hv.1)
  refine lt_of_le_of_ne hle ?_
  intro eq
  have ha := (binLabel_unit d _ (hh (z H) hx).1).1
  have hc := (binLabel_unit d _ ht.1).2
  rw [he] at ha
  rw [← eq] at hc
  have hgap := Column.gap hv.1 (Nat.le_succ _) le_rfl ha hc
  have hmem : H ∈ F.filter
      (fun U => Taller U T ∧ XIn U (z H) ∧ l H ≤ l U ∧ l U < l H + 1) :=
    Finset.mem_filter.mpr ⟨hH,hv.1,hx,le_rfl,Nat.lt_succ_self _⟩
  have hp := Finset.card_pos.mpr ⟨H,hmem⟩
  exact (Nat.not_le_of_lt hgap) ((Nat.add_comm (l H) 1).le.trans (Nat.add_le_add_right hp _))

theorem cross_lt (h : GoodLabels binLabel F d D l z)
    (hH : H ∈ F) (hT : T ∈ F) (hv : VCross H T) : l H < l T :=
  (h.witness_lt hH hT hv).trans_le
    ((h T hT).2.2.2 (z H) (hv.xin (h H hH).2.1)).2

/-- At the witness of H, the cell of the local label of T is either
the cell of H or its successor. Both upper endpoints give (4). -/
theorem column (h : GoodLabels binLabel F d D l z)
    (hH : H ∈ F) (hT : T ∈ F) (hv : VCross H T)
    (k a : ℕ) (hk : k ≤ d) (ha : a*2^k ≤ l H) (hb : l H < (a+1)*2^k)
    (ht : l T < (a+2)*2^k) :
    (F.filter (fun U => Taller U T ∧ XIn U (z H) ∧
      a*2^k ≤ l U ∧ l U < (a+1)*2^k)).card < 2*2^k := by
  obtain ⟨_,hx,he,hh⟩ := h H hH
  obtain ⟨hdepth,hmax⟩ := (h T hT).2.2.2 (z H) (hv.xin hx)
  have lo := (binLabel_bounds d _ (hh (z H) hx).1).2 k a hk
  rw [he] at lo
  have hlo := (lo ha hb).1
  have hloc := ha.trans (h.witness_lt hH hT hv).le
  have bd := (binLabel_bounds d _ hdepth).2 k
  have next : (a+1)*2^k ≤ (a+2)*2^k := Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hu : ∃ c, (a+1)*2^k ≤ c ∧ c ≤ (a+2)*2^k ∧ col F l T (z H) c < c := by
    rcases lt_or_ge (binLabel d (col F l T (z H))) ((a+1)*2^k) with he'|he'
    · exact ⟨_,le_rfl,next,(bd a hk hloc he').2⟩
    · exact ⟨_,next,le_rfl,(bd (a+1) hk he' (hmax.trans_lt ht)).2⟩
  obtain ⟨c,hc1,hc2,hc3⟩ := hu
  have gap := Column.gap hv.1 (ha.trans hb.le) hc1 hlo hc3
  have hsum := gap.trans_le hc2
  rw [Nat.add_mul a 2] at hsum
  exact Nat.lt_of_add_lt_add_right (hsum.trans_eq (Nat.add_comm _ _))

end GoodLabels

end G76

namespace G76

/-- All elements with fewer than t weakly higher scores belong to a single
upper set of size at most t. Equal scores are allowed. -/
private theorem few_above (B : Finset Rect) (s : Rect → ℝ) (t : ℕ) :
    (B.filter (fun R => (B.filter (fun U => s R ≤ s U)).card < t)).card ≤ t := by
  let A := B.filter (fun R => (B.filter (fun U => s R ≤ s U)).card < t)
  change A.card ≤ t
  by_cases hn : A.Nonempty
  · obtain ⟨R,hr,hmin⟩ := A.exists_min_image s hn
    have hs : A ⊆ B.filter (fun U => s R ≤ s U) := by
      intro U hu
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, hmin U hu⟩
    exact (Finset.card_le_card hs).trans (Finset.mem_filter.mp hr).2.le
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.card_empty]
    exact Nat.zero_le _

/-- A rectangle outside both exceptional sets of extreme ordinates. -/
theorem survivor_rank (B : Finset Rect) (W : ℕ) (h : 16*W < B.card) :
    ∃ R ∈ B, 8*W ≤ (B.filter (fun U => R.2.2 ≤ U.2.2)).card ∧
             8*W ≤ (B.filter (fun U => U.1.2 ≤ R.1.2)).card := by
  let T := B.filter (fun R => (B.filter (fun U => R.2.2 ≤ U.2.2)).card < 8*W)
  let L := B.filter (fun R => (B.filter (fun U => U.1.2 ≤ R.1.2)).card < 8*W)
  have ht : T.card ≤ 8*W := few_above B (fun R => R.2.2) (8*W)
  have hl : L.card ≤ 8*W := by
    simpa only [L, neg_le_neg_iff] using few_above B (fun R => -R.1.2) (8*W)
  by_contra hn
  have hs : B ⊆ T ∪ L := by
    intro R hr
    apply Finset.mem_union.mpr
    by_cases hu : 8*W ≤ (B.filter (fun U => R.2.2 ≤ U.2.2)).card
    · exact Or.inr (Finset.mem_filter.mpr
        ⟨hr, lt_of_not_ge (fun hd => hn ⟨R,hr,hu,hd⟩)⟩)
    · exact Or.inl (Finset.mem_filter.mpr ⟨hr,lt_of_not_ge hu⟩)
  have := (Finset.card_le_card hs).trans (Finset.card_union_le T L)
  omega

/-- For a family through p, extreme tops and bottoms supply the two groups
through the corresponding side points, on the vertical line through p. -/
theorem survivor_exists (B : Finset Rect) (p : Pt) (W : ℕ)
    (hp : ∀ R ∈ B, p ∈ Set.Icc R.1 R.2) (h : 16*W < B.card) :
    ∃ R ∈ B, 8*W ≤ (B.filter (fun U => (p.1,R.2.2) ∈ Set.Icc U.1 U.2)).card ∧
             8*W ≤ (B.filter (fun U => (p.1,R.1.2) ∈ Set.Icc U.1 U.2)).card := by
  obtain ⟨R,hr,ht,hl⟩ := survivor_rank B W h
  obtain ⟨⟨_,hb⟩,⟨_,ha⟩⟩ := hp R hr
  refine ⟨R,hr,ht.trans (Finset.card_le_card ?_),hl.trans (Finset.card_le_card ?_)⟩
  · intro U hu
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp hu
    obtain ⟨⟨hx,hy⟩,⟨hz,_⟩⟩ := hp U hm
    exact Finset.mem_filter.mpr ⟨hm,⟨hx,hy.trans ha⟩,⟨hz,he⟩⟩
  · intro U hu
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp hu
    obtain ⟨⟨hx,_⟩,⟨hz,hy⟩⟩ := hp U hm
    exact Finset.mem_filter.mpr ⟨hm,⟨hx,he⟩,⟨hz,hb.trans hy⟩⟩

/-- Local survivor bound in one cell of width 2W. -/
theorem survivor_bound (B : Finset Rect) (p : Pt) (W : ℕ)
    (hp : ∀ R ∈ B, p ∈ Set.Icc R.1 R.2)
    (hn : ∀ R ∈ B, ¬ (8*W ≤ (B.filter (fun U => (p.1,R.2.2) ∈ Set.Icc U.1 U.2)).card ∧
                     8*W ≤ (B.filter (fun U => (p.1,R.1.2) ∈ Set.Icc U.1 U.2)).card)) :
    B.card ≤ 16*W := by
  by_contra! h
  obtain ⟨R,hr,hs⟩ := survivor_exists B p W hp h
  exact hn R hr hs

end G76

namespace G76
open scoped Classical

/-- At a point between two witnesses, every interval through the point
contains the nearest witness on the left or the nearest one on the right. -/
theorem edge_witness_inside {B : Finset Rect} {E : Finset ℝ} {b : ℕ}
    (hE : ∀ U ∈ B, ∃ x ∈ E, XIn U x)
    (hsmall : ∀ x ∈ E, (B.filter (fun U => XIn U x)).card < b)
    {z : ℝ} (hl : ∃ x ∈ E, x ≤ z) (hr : ∃ x ∈ E, z ≤ x) :
    (B.filter (fun U => XIn U z)).card < 2*b := by
  let L := E.filter fun x => x ≤ z
  let R := E.filter fun x => z ≤ x
  have hl' : L.Nonempty := by
    obtain ⟨x,hx,h⟩ := hl
    exact ⟨x, Finset.mem_filter.mpr ⟨hx,h⟩⟩
  have hr' : R.Nonempty := by
    obtain ⟨x,hx,h⟩ := hr
    exact ⟨x, Finset.mem_filter.mpr ⟨hx,h⟩⟩
  obtain ⟨u,hu,hum⟩ := L.exists_max_image id hl'
  obtain ⟨v,hv,hvm⟩ := R.exists_min_image id hr'
  obtain ⟨hue,huz⟩ := Finset.mem_filter.mp hu
  obtain ⟨hve,hzv⟩ := Finset.mem_filter.mp hv
  have sub : B.filter (fun U => XIn U z) ⊆
      B.filter (fun U => XIn U u) ∪ B.filter (fun U => XIn U v) := by
    intro U hU
    obtain ⟨ht,h1,h2⟩ := Finset.mem_filter.mp hU
    obtain ⟨x,hx,hx1,hx2⟩ := hE U ht
    rcases le_total x z with hxz|hzx
    · have hxu : x ≤ u := hum x (Finset.mem_filter.mpr ⟨hx,hxz⟩)
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht,hx1.trans hxu,huz.trans h2⟩)
    · have hvx : v ≤ x := hvm x (Finset.mem_filter.mpr ⟨hx,hzx⟩)
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht,h1.trans hzv,hvx.trans hx2⟩)
  rw [two_mul]
  exact lt_of_le_of_lt ((Finset.card_le_card sub).trans (Finset.card_union_le _ _))
    (Nat.add_lt_add (hsmall u hue) (hsmall v hve))

/-- Every candidate must cover at least one of the two extreme witnesses.
The two extreme columns together account for all candidates. -/
theorem edge_witness_between (B C : Finset Rect) (E : Finset ℝ) (b : ℕ)
    (hE : ∀ U ∈ B, ∃ x ∈ E, XIn U x)
    (hsmall : ∀ x ∈ E, (B.filter (fun U => XIn U x)).card < b)
    (hC : C ⊆ B)
    (hbig : ∀ H ∈ C, ∃ z : ℝ, XIn H z ∧
      ∀ u ∈ E, ∀ v ∈ E, u ≤ z → z ≤ v → 2*b ≤ (B.filter (fun U => XIn U z)).card) :
    C.card ≤ 2*b := by
  by_cases hc : C.Nonempty
  case neg =>
    rw [Finset.not_nonempty_iff_eq_empty.mp hc,Finset.card_empty]
    exact Nat.zero_le _
  obtain ⟨T,hT⟩ := hc
  obtain ⟨x,hx,_⟩ := hE T (hC hT)
  have he : E.Nonempty := ⟨x,hx⟩
  obtain ⟨u,hu,hum⟩ := E.exists_min_image id he
  obtain ⟨v,hv,hvm⟩ := E.exists_max_image id he
  have sub : C ⊆ B.filter (fun U => XIn U u) ∪ B.filter (fun U => XIn U v) := by
    intro H hH
    have hm := hC hH
    obtain ⟨y,hy,hy1,hy2⟩ := hE H hm
    obtain ⟨z,⟨hz1,hz2⟩,hz⟩ := hbig H hH
    by_cases hl : u ≤ z
    · have hr : v ≤ z := le_of_not_ge (fun h =>
        (hz u hu v hv hl h).not_gt (edge_witness_inside hE hsmall ⟨u,hu,hl⟩ ⟨v,hv,h⟩))
      exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hm,hy1.trans (hvm y hy),hr.trans hz2⟩)
    · exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hm,hz1.trans (le_of_not_ge hl),(hum y hy).trans hy2⟩)
  rw [two_mul]
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (hsmall u hu).le (hsmall v hv).le))

theorem edge_witness (B C : Finset Rect) (E : Finset ℝ) (b : ℕ)
    (hE : ∀ U ∈ B, ∃ x ∈ E, XIn U x)
    (hsmall : ∀ x ∈ E, (B.filter (fun U => XIn U x)).card < b)
    (hC : C ⊆ B)
    (hbig : ∀ H ∈ C, ∃ z : ℝ, XIn H z ∧
      2*b ≤ (B.filter (fun U => XIn U z)).card) :
    C.card ≤ 2*b := by
  apply edge_witness_between B C E b hE hsmall hC
  intro H hm
  obtain ⟨z,hz,hd⟩ := hbig H hm
  exact ⟨z,hz,fun _ _ _ _ _ _ => hd⟩

/-- Use the witnesses of vertical crossings in B. A noncrossing U through
an interior point must reach one of the two bracketing witnesses. -/
theorem edge_cross (B C : Finset Rect) (T : Rect) (z : Rect → ℝ) (b : ℕ)
    (hB : ∀ U ∈ B, Taller U T)
    (hZ : ∀ H ∈ B, VCross H T → XIn H (z H))
    (hsmall : ∀ H ∈ B, VCross H T → (B.filter (fun U => XIn U (z H))).card < b)
    (hC : C ⊆ B) (hcross : ∀ H ∈ C, VCross H T)
    (hbig : ∀ H ∈ C, ∃ w : ℝ, XIn H w ∧
      2*b ≤ (B.filter (fun U => XIn U w)).card) :
    C.card ≤ 2*b := by
  let E := (B.filter (fun H => VCross H T)).image z
  let A := B.filter (fun U => ∃ x ∈ E, XIn U x)
  have mem (H : Rect) (hH : H ∈ B) (hv : VCross H T) : z H ∈ E :=
    Finset.mem_image_of_mem z (Finset.mem_filter.mpr ⟨hH,hv⟩)
  have inside (x : ℝ) (hx : x ∈ E) : XIn T x := by
    obtain ⟨H,hm,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hb,hv⟩ := Finset.mem_filter.mp hm
    have hw := hZ H hb hv
    exact ⟨hv.2.1.le.trans hw.1,hw.2.trans hv.2.2.le⟩
  apply edge_witness_between A C E b (fun _ h => (Finset.mem_filter.mp h).2)
  · intro x hx
    obtain ⟨H,hm,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hb,hv⟩ := Finset.mem_filter.mp hm
    exact lt_of_le_of_lt
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _)))
      (hsmall H hb hv)
  · intro H hm
    exact Finset.mem_filter.mpr ⟨hC hm,z H,mem H (hC hm) (hcross H hm),
      hZ H (hC hm) (hcross H hm)⟩
  · intro H hm
    obtain ⟨w,hw,hc⟩ := hbig H hm
    refine ⟨w,hw,?_⟩
    intro u hu v hv huw hwv
    refine hc.trans (Finset.card_le_card ?_)
    intro U hU
    obtain ⟨hUb,hx⟩ := Finset.mem_filter.mp hU
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hUb,?_⟩,hx⟩
    rcases le_or_gt U.1.1 T.1.1 with hl|hl
    · exact ⟨u,hu,hl.trans (inside u hu).1,huw.trans hx.2⟩
    rcases le_or_gt T.2.1 U.2.1 with hr|hr
    · exact ⟨v,hv,hx.1.trans hwv,(inside v hv).2.trans hr⟩
    have hv' : VCross U T := ⟨hB U hUb,hl,hr⟩
    exact ⟨z U,mem U hUb hv',hZ U hUb hv'⟩

end G76

namespace G76
open scoped Classical

/-- The point p witnessing removal from the label cell [aW,(a+1)W)
has its ordinate outside T. Every member of either group contains p.
This makes reaching the corresponding side equivalent to the endpoint
comparison appearing in the filter. -/
def MissMark (F : Finset Rect) (l : Rect → ℕ) (H T : Rect) (a W : ℕ) : Prop :=
  ∃ p ∈ Set.Icc H.1 H.2, p.2 ∉ Set.Icc T.1.2 T.2.2 ∧
    4*W ≤ (F.filter (fun U => a*W ≤ l U ∧ l U < (a+1)*W ∧
      p ∈ Set.Icc U.1 U.2 ∧ H.2.2 ≤ U.2.2)).card ∧
    4*W ≤ (F.filter (fun U => a*W ≤ l U ∧ l U < (a+1)*W ∧
      p ∈ Set.Icc U.1 U.2 ∧ U.1.2 ≤ H.1.2)).card

variable {F : Finset Rect} {d D : ℕ} {l : Rect → ℕ} {z : Rect → ℝ}
  {H T : Rect}

/-- If p is below T, the rectangles reaching the top of H strictly span T.
For p above T the group reaching the bottom has the same property. -/
theorem MissMark.tall_column {a W : ℕ} (hm : MissMark F l H T a W)
    (hv : VCross H T) :
    ∃ w : ℝ, XIn H w ∧ 4*W ≤
      ((F.filter (fun U => Taller U T ∧ a*W ≤ l U ∧ l U < (a+1)*W)).filter
        (fun U => XIn U w)).card := by
  obtain ⟨p,hp,hout,htop,hbot⟩ := hm
  refine ⟨p.1,⟨hp.1.1,hp.2.1⟩,?_⟩
  rcases lt_or_ge p.2 T.1.2 with hb|hb
  · refine htop.trans (Finset.card_le_card ?_)
    intro U hu
    obtain ⟨hf,ha,hc,hp',ht⟩ := Finset.mem_filter.mp hu
    have tall : Taller U T := ⟨hp'.1.2.trans_lt hb,hv.1.2.trans_le ht⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨hf,tall,ha,hc⟩,hp'.1.1,hp'.2.1⟩
  · have hupp : T.2.2 < p.2 := lt_of_not_ge (fun h => hout ⟨hb,h⟩)
    refine hbot.trans (Finset.card_le_card ?_)
    intro U hu
    obtain ⟨hf,ha,hc,hp',ht⟩ := Finset.mem_filter.mp hu
    have tall : Taller U T := ⟨ht.trans_lt hv.1.1,hupp.trans_le hp'.2.2⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨hf,tall,ha,hc⟩,hp'.1.1,hp'.2.1⟩

/-- The single-cell estimate in (6). -/
theorem GoodLabels.mark_cell (h : GoodLabels binLabel F d D l z)
    (hT : T ∈ F) (k a : ℕ) (hk : k ≤ d) (ht : l T < (a+2)*2^k)
    (C : Finset Rect) (hC : C ⊆ F) (hv : ∀ H ∈ C, VCross H T)
    (hl : ∀ H ∈ C, a*2^k ≤ l H ∧ l H < (a+1)*2^k)
    (hm : ∀ H ∈ C, MissMark F l H T a (2^k)) :
    C.card ≤ 4*2^k := by
  let B := F.filter (fun U => Taller U T ∧ a*2^k ≤ l U ∧ l U < (a+1)*2^k)
  have small (H : Rect) (hH : H ∈ B) (hc : VCross H T) :
      (B.filter (fun U => XIn U (z H))).card < 2*2^k := by
    obtain ⟨hf,_,ha,hb⟩ := Finset.mem_filter.mp hH
    refine lt_of_le_of_lt (Finset.card_le_card ?_) (h.column hf hT hc k a hk ha hb ht)
    intro U hu
    obtain ⟨hm',hx⟩ := Finset.mem_filter.mp hu
    obtain ⟨hfu,htall,hcell⟩ := Finset.mem_filter.mp hm'
    exact Finset.mem_filter.mpr ⟨hfu,htall,hx,hcell⟩
  have he : 4*2^k = 2*(2*2^k) := by rw [← Nat.mul_assoc]
  rw [he]
  refine edge_cross B C T z (2*2^k) (fun _ hu => (Finset.mem_filter.mp hu).2.1)
    (fun H hH _ => (h H (Finset.mem_filter.mp hH).1).2.1) small ?_ hv ?_
  · exact fun H hH => Finset.mem_filter.mpr ⟨hC hH,(hv H hH).1,hl H hH⟩
  · intro H hH
    rw [← he]
    exact (hm H hH).tall_column (hv H hH)

/-- Estimate (6). All possible labels lie in two consecutive cells, the
first starting at the cell containing the truncated difference l T - W. -/
theorem GoodLabels.missed_crossings (h : GoodLabels binLabel F d D l z)
    (hT : T ∈ F) (k : ℕ) (hk : k ≤ d)
    (C : Finset Rect) (hC : C ⊆ F) (hv : ∀ H ∈ C, VCross H T)
    (hl : ∀ H ∈ C, l T < l H + 2^k)
    (hm : ∀ H ∈ C, MissMark F l H T (l H / 2^k) (2^k)) :
    C.card ≤ 8*2^k := by
  let W : ℕ := 2^k
  have hw : 0 < W := Nat.two_pow_pos _
  let a := (l T - W) / W
  let cell := fun j => C.filter (fun H => l H / W = j)
  have upper (x : ℕ) : x < (x / W + 1)*W :=
    (Nat.div_lt_iff_lt_mul hw).mp (Nat.lt_succ_self _)
  have ht : l T < (a+2)*W := by
    have hu : l T - W < (a+1)*W := upper _
    rw [Nat.succ_mul (a+1) W]
    omega
  have bound (j : ℕ) (hj : a ≤ j) : (cell j).card ≤ 4*W := by
    have ht' : l T < (j+2)*W :=
      ht.trans_le (Nat.mul_le_mul_right W (Nat.add_le_add_right hj _))
    refine h.mark_cell hT k j hk ht' (cell j) ((Finset.filter_subset _ _).trans hC)
      (fun H hh => hv H (Finset.mem_filter.mp hh).1) ?_ ?_
    · intro H hh
      obtain ⟨_,he⟩ := Finset.mem_filter.mp hh
      rw [← he]
      exact ⟨Nat.div_mul_le_self _ _,upper _⟩
    · intro H hh
      obtain ⟨hc,he⟩ := Finset.mem_filter.mp hh
      rw [← he]
      exact hm H hc
  have sub : C ⊆ cell a ∪ cell (a+1) := by
    intro H hh
    have lo : a ≤ l H / W := Nat.div_le_div_right
      (Nat.sub_le_iff_le_add.mpr (hl H hh).le)
    have hi : l H / W < a+2 := (Nat.div_lt_iff_lt_mul hw).mpr
      ((h.cross_lt (hC hh) hT (hv H hh)).trans ht)
    by_cases he : l H / W = a
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hh,he⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hh,by omega⟩)
  have total := ((Finset.card_le_card sub).trans (Finset.card_union_le _ _)).trans
    (Nat.add_le_add (bound a le_rfl) (bound (a+1) (Nat.le_succ _)))
  rwa [← Nat.add_mul] at total

end G76

/- Passing a contribution through a vertical crossing, as in (9). -/
namespace G76
open scoped Classical

/-- A vertical predecessor of R is still a predecessor of T. -/
theorem transfer_arrow {S R T : Rect} (hv : VCross R T)
    (hs : Taller S R ∧ S.1.1 ≤ R.2.1 ∧ R.1.1 ≤ S.2.1) :
    Taller S T ∧ S.1.1 ≤ T.2.1 ∧ T.1.1 ≤ S.2.1 :=
  ⟨⟨hs.1.1.trans hv.1.1,hv.1.2.trans hs.1.2⟩,
    hs.2.1.trans hv.2.2.le,hv.2.1.le.trans hs.2.2⟩

theorem transfer_mark {R T : Rect} (hv : VCross R T) {y : ℝ}
    (hy : y ∉ Set.Icc R.1.2 R.2.2) : y ∉ Set.Icc T.1.2 T.2.2 :=
  fun h => hy ⟨hv.1.1.le.trans h.1,h.2.trans hv.1.2.le⟩

/-- The two signs in (8) remain in the open window (7) when the target
label changes by strictly less than one eighth of the larger width. -/
theorem transfer_band {s r t w W : ℕ} (e : Bool) (hW : W = 8*w)
    (hr : r < t+w) (ht : t < r+w)
    (hb : if e then 64*s+9*W ≤ 64*r ∧ 8*r < 8*s+7*W
          else 64*r+9*W ≤ 64*s ∧ 8*s < 8*r+7*W) :
    if e then s < t ∧ t < s+W else t < s ∧ s < t+W := by
  cases e <;> simp only [Bool.false_eq_true, if_false, if_true] at hb ⊢ <;> omega

/-- If R is an intermediate rectangle, it contains one of the same two
points determined by S and T, independently of the choice of R. -/
theorem transfer_point {S R T : Rect} (hv : VCross R T) (ht : T.1 ≤ T.2)
    (ha : Taller S R ∧ S.1.1 ≤ R.2.1 ∧ R.1.1 ≤ S.2.1 ∧ ¬(S.1 ≤ R.1 ∧ R.2 ≤ S.2)) :
    (S.1.1,T.1.2) ∈ Set.Icc R.1 R.2 ∨ (S.2.1,T.1.2) ∈ Set.Icc R.1 R.2 := by
  obtain ⟨hs,hl,hr,hn⟩ := ha
  have hy := ht.2.trans hv.1.2.le
  rcases le_total R.1.1 S.1.1 with h|h
  · exact .inl ⟨⟨h,hv.1.1.le⟩,⟨hl,hy⟩⟩
  · have hi : S.2.1 ≤ R.2.1 :=
      le_of_not_gt fun he => hn ⟨⟨h,hs.1.le⟩,⟨he.le,hs.2.le⟩⟩
    exact .inr ⟨⟨hr,hv.1.1.le⟩,⟨hi,hy⟩⟩

theorem transfer_multiplicity (C : Finset Rect) (T S : Rect) {b : ℕ}
    (hv : ∀ R ∈ C, VCross R T) (ht : T.1 ≤ T.2) (_hs : S.1 ≤ S.2)
    (ha : ∀ R ∈ C, Taller S R ∧ S.1.1 ≤ R.2.1 ∧ R.1.1 ≤ S.2.1 ∧
      ¬(S.1 ≤ R.1 ∧ R.2 ≤ S.2))
    (hdepth : ∀ p : Pt, (C.filter (fun R => p ∈ Set.Icc R.1 R.2)).card ≤ b) :
    C.card ≤ 2*b := by
  let atPt := fun p : Pt => C.filter (fun R => p ∈ Set.Icc R.1 R.2)
  have sub : C ⊆ atPt (S.1.1,T.1.2) ∪ atPt (S.2.1,T.1.2) := by
    intro R hR
    apply Finset.mem_union.mpr
    exact (transfer_point (hv R hR) ht (ha R hR)).imp
      (fun h => Finset.mem_filter.mpr ⟨hR,h⟩) (fun h => Finset.mem_filter.mpr ⟨hR,h⟩)
  rw [two_mul]
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (hdepth _) (hdepth _)))

end G76

/- ## 7. Removal scales, local depth and the multiscale induction -/

/- Discrete scales for the geometric argument. A part at one scale consists of
a rectangle and either a base contribution or a signed transfer. -/
namespace G76.MS
open scoped Classical
noncomputable section

abbrev Kind := Option Bool
abbrev Part := Rect × Kind
abbrev Weight := Part → ℝ

def sign : Kind → Bool
  | none => true
  | some d => d

def scale (k : ℕ) : ℕ := 2^k
def width (k : ℕ) : ℝ := (scale k : ℝ)
theorem width_pos (k : ℕ) : 0 < width k := by unfold width scale; positivity
theorem scale_step (k : ℕ) : scale (k+3) = 8*scale k := by
  unfold scale
  rw [pow_add,Nat.mul_comm]; rfl
theorem width_step (k : ℕ) : width (k+3) = 8*width k := by
  unfold width
  rw [scale_step]
  push_cast
  rfl

def near (k x y : ℕ) : Prop := x < y + scale k ∧ y < x + scale k

def towards (e : Bool) (k x y : ℕ) : Prop :=
  if e then x < y ∧ y < x + scale k else y < x ∧ x < y + scale k

def arrow (d : Bool) (S T : Rect) : Prop :=
  if d then Taller S T ∧ S.1.1 ≤ T.2.1 ∧ T.1.1 ≤ S.2.1
  else (S.1.1 < T.1.1 ∧ T.2.1 < S.2.1) ∧ S.1.2 ≤ T.2.2 ∧ T.1.2 ≤ S.2.2

def cross (d : Bool) (S T : Rect) : Prop := if d then VCross S T else VCross T S

structure Scene where
  F : Finset Rect
  D : ℕ
  n : ℕ
  l : Rect → ℕ
  s : Rect → ℕ
  y : Rect → ℝ

namespace Scene
variable (g : Scene)

def pool : Finset Part := g.F ×ˢ (Finset.univ : Finset Kind)
def live (k : ℕ) (R : Rect) : Prop := R ∈ g.F ∧ g.s R ≤ k
def close (k : ℕ) (S T : Rect) : Prop := near k (g.l S) (g.l T)
def six (S : Rect) : Finset Pt :=
  insert (S.1.1,g.y S) (insert (S.2.1,g.y S) (corners S))
def marked (S T : Rect) : Prop := ∃ p ∈ g.six S, p ∈ Set.Icc T.1 T.2
def skipMark (d : Bool) (i : Part) (T : Rect) : Prop :=
  i.2 = none ∧ d = true ∧ g.y i.1 ∈ Set.Icc T.1.2 T.2.2
def rel (d : Bool) (i : Part) (T : Rect) : Prop := arrow d i.1 T ∧ ¬g.skipMark d i T
def wide (k : ℕ) (d : Bool) (i : Part) (T : Rect) : Prop :=
  g.rel d i T ∧ towards (sign i.2) k (g.l i.1) (g.l T)
def band (k : ℕ) (d : Bool) (i : Part) (T : Rect) : Prop :=
  g.rel d i T ∧ inBand (sign i.2) (g.l i.1) (g.l T) (scale k)
def links (k : ℕ) (d : Bool) (T : Rect) : Finset Rect :=
  g.F.filter (fun R => g.s R ≤ k ∧ cross d R T ∧ g.close k R T)
def L (k : ℕ) (a : Weight) (d : Bool) (T : Rect) : ℝ :=
  ∑ i ∈ g.pool, if g.wide k d i T then a i else 0
def B (k : ℕ) (a : Weight) (d : Bool) (T : Rect) : ℝ :=
  ∑ i ∈ g.pool, if g.band k d i T then a i else 0

structure Valid : Prop where
  cap : 4 * scale g.n ≤ g.D
  labels : ∀ R ∈ g.F, g.l R < g.D
  start : ∀ R ∈ g.F, g.s R ≤ g.n
  hx : AxisRegular g.F Prod.fst
  hy : AxisRegular g.F Prod.snd
  anti : AntiBoxes g.F
  order : ∀ H ∈ g.F, ∀ T ∈ g.F, VCross H T → g.l H < g.l T
  depth : ∀ k ≤ g.n, ∀ (c : ℕ) (p : Pt),
    (g.F.filter (fun R => g.s R ≤ k ∧ near k (g.l R) c ∧ p ∈ Set.Icc R.1 R.2)).card ≤ 32*scale k
  miss : ∀ k ≤ g.n, ∀ T ∈ g.F, (g.F.filter (fun H => g.s H = k ∧ VCross H T ∧
    g.close k H T ∧ g.y H ∉ Set.Icc T.1.2 T.2.2)).card ≤ 8*scale k

end Scene

def mass (a : Weight) (R : Rect) : ℝ := ∑ t : Kind, a (R,t)
def tail (a : ℕ → Weight) (k : ℕ) (R : Rect) : ℝ :=
  ∑ j ∈ Finset.range (k+1), mass (a j) R

namespace Scene
variable (g : Scene)

structure Basic (k : ℕ) (a : Weight) : Prop where
  nn : ∀ i ∈ g.pool, 0 ≤ a i
  one : ∀ R ∈ g.F, mass a R ≤ 1
  active : ∀ i ∈ g.pool, a i ≠ 0 → g.s i.1 ≤ k
  base : ∀ R ∈ g.F, a (R,none) ≠ 0 → g.s R = k

def Bound (k : ℕ) (a : Weight) : Prop :=
  ∀ d T, g.live k T → g.L k a d T ≤ 104 * width k

def Step : Prop :=
  ∀ (k : ℕ), k ≤ g.n → ∀ (a b : Weight), g.Basic k a →
    (k+3 ≤ g.n → g.Basic (k+3) b ∧ g.Bound (k+3) b) →
    (∀ R ∈ g.F, ∀ d : Bool, a (R,some d) ≤
      if k+3 ≤ g.n then g.B (k+3) b d R / (208 * width (k+3)) else 0) →
    g.Bound k a

structure Assigned (a : ℕ → Weight) : Prop where
  basic : ∀ k ≤ g.n, g.Basic k (a k)
  bound : ∀ k ≤ g.n, g.Bound k (a k)
  total : ∀ R ∈ g.F, tail a g.n R = 1
  pay : ∀ (k : ℕ), k+3 ≤ g.n → ∀ R ∈ g.F, ∀ d : Bool,
    tail a k R * g.B (k+3) (a (k+3)) d R / width (k+3) ≤ 208 * a k (R,some d)

end Scene
end
end G76.MS

namespace G76.MS
open scoped Classical
noncomputable section

theorem toward_close {d : Bool} {k x y : ℕ} (h : towards d k x y) :
    near k x y := by
  unfold towards at h
  unfold near
  split at h <;> omega

theorem band_towards {d : Bool} {k x y : ℕ} (h : inBand d x y (scale k)) :
    towards d k x y := by
  have hp : 0 < scale k := Nat.two_pow_pos _
  unfold towards
  unfold inBand at h
  cases d <;> simp only [Bool.false_eq_true,if_true,if_false] at * <;> omega

namespace Scene
variable (g : Scene)

theorem mem_pool {i : Part} : i ∈ g.pool ↔ i.1 ∈ g.F := by simp [pool]

theorem sum_pool (f : Part → ℝ) :
    (∑ i ∈ g.pool, f i) = ∑ R ∈ g.F, ∑ t : Kind, f (R,t) :=
  Finset.sum_product _ _ _

theorem B_nonneg {k : ℕ} {a : Weight} (h : g.Basic k a) (d : Bool) (T : Rect) :
    0 ≤ g.B k a d T := by
  apply Finset.sum_nonneg
  intro i hi
  split
  · exact h.nn i hi
  · exact le_rfl

theorem B_le_L {k : ℕ} {a : Weight} (h : g.Basic k a) (d : Bool) (T : Rect) :
    g.B k a d T ≤ g.L k a d T := by
  apply Finset.sum_le_sum
  intro i hi
  by_cases hb : g.band k d i T
  · have hw : g.wide k d i T := ⟨hb.1,band_towards hb.2⟩
    rw [if_pos hb,if_pos hw]
  · rw [if_neg hb]
    split
    · exact h.nn i hi
    · exact le_rfl

theorem cross_sign {g : Scene} (v : g.Valid) {S T : Rect} (hs : S ∈ g.F)
    (ht : T ∈ g.F) {d e : Bool} {k : ℕ} (hc : cross d S T)
    (h : towards e k (g.l S) (g.l T)) : e = d := by
  cases d <;> cases e <;> try rfl
  · exact ((v.order T ht S hs hc).not_gt h.1).elim
  · exact ((v.order S hs T ht hc).not_gt h.1).elim

end Scene
end
end G76.MS

namespace G76.MS
open scoped Classical

namespace Prune

/-- Test the two groups on the full family at each scale. Smaller active
families will only be used to provide sufficient witnesses. -/
def Witness (F : Finset Rect) (l : Rect → ℕ) (R : Rect) (k : ℕ) (p : Pt) : Prop :=
  let W := 2^k
  let a := l R / W
  p ∈ Set.Icc R.1 R.2 ∧
    4*W ≤ (F.filter (fun U => a*W ≤ l U ∧ l U < (a+1)*W ∧
      p ∈ Set.Icc U.1 U.2 ∧ R.2.2 ≤ U.2.2)).card ∧
    4*W ≤ (F.filter (fun U => a*W ≤ l U ∧ l U < (a+1)*W ∧
      p ∈ Set.Icc U.1 U.2 ∧ U.1.2 ≤ R.1.2)).card

variable {F : Finset Rect} {l s : Rect → ℕ} {y : Rect → ℝ}
  {R T : Rect} {D k : ℕ} {p : Pt}

theorem Witness.depth (hw : Witness F l R k p)
    (hD : ∀ q : Pt, (F.filter (fun U => q ∈ Set.Icc U.1 U.2)).card ≤ D) :
    4*2^k ≤ D := by
  refine hw.2.1.trans ((Finset.card_le_card ?_).trans (hD p))
  intro U hu
  obtain ⟨hm,_,_,hp,_⟩ := Finset.mem_filter.mp hu
  exact Finset.mem_filter.mpr ⟨hm,hp⟩

/-- The largest witnessing scale exists, with zero as a fallback. -/
def Chosen (F : Finset Rect) (l : Rect → ℕ) (R : Rect) (i : ℕ) (t : ℝ) : Prop :=
  (i = 0 ∨ ∃ p : Pt, Witness F l R i p ∧ p.2 = t) ∧
  ∀ k p, Witness F l R k p → k ≤ i

theorem select (l : Rect → ℕ)
    (hD : ∀ q : Pt, (F.filter (fun U => q ∈ Set.Icc U.1 U.2)).card ≤ D) (R : Rect) :
    ∃ i t, Chosen F l R i t := by
  let A := (Finset.range (D+1)).filter (fun i => i = 0 ∨ ∃ p, Witness F l R i p)
  have h0 : 0 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),Or.inl rfl⟩
  obtain ⟨i,hi,hmax⟩ := A.exists_max_image id ⟨0,h0⟩
  have hle (k : ℕ) (p : Pt) (hw : Witness F l R k p) : k ≤ i := by
    have hk : k < 2^k := Nat.lt_two_pow_self
    have := hw.depth hD
    exact hmax k (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega),Or.inr ⟨p,hw⟩⟩)
  rcases (Finset.mem_filter.mp hi).2 with h|⟨p,h⟩
  · exact ⟨i,R.1.2,Or.inl h,hle⟩
  · exact ⟨i,p.2,Or.inr ⟨p,h,rfl⟩,hle⟩

theorem Chosen.depth {i : ℕ} {t : ℝ} (h : Chosen F l R i t) (h4 : 4 ≤ D)
    (hD : ∀ q : Pt, (F.filter (fun U => q ∈ Set.Icc U.1 U.2)).card ≤ D) :
    4*2^i ≤ D := by
  rcases h.1 with rfl|⟨p,hw,_⟩
  · simpa using h4
  · exact hw.depth hD

/-- A parent cell cannot contain too many active rectangles through p:
otherwise the full family would already witness removal at that parent. -/
theorem parent_cell (hs : ∀ U ∈ F, Chosen F l U (s U) (y U))
    (k a : ℕ) (p : Pt) (B : Finset Rect) (hB : B ⊆ F)
    (ha : ∀ U ∈ B, s U ≤ k ∧ l U / 2^(k+1) = a ∧ p ∈ Set.Icc U.1 U.2) :
    B.card ≤ 16*2^k := by
  by_contra! hn
  obtain ⟨R,hr,ht,hb⟩ := survivor_rank B (2^k) hn
  obtain ⟨hi,hc,hp⟩ := ha R hr
  have sub (U : Rect) (hu : U ∈ B) :
      U ∈ F ∧ a*2^(k+1) ≤ l U ∧ l U < (a+1)*2^(k+1) ∧ p ∈ Set.Icc U.1 U.2 := by
    obtain ⟨_,he,hq⟩ := ha U hu
    rw [← he]
    exact ⟨hB hu,Nat.div_mul_le_self _ _,
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mp (Nat.lt_succ_self _),hq⟩
  have hw : Witness F l R (k+1) p := by
    have he : 4 * 2^(k+1) = 8 * 2^k := by rw [pow_succ]; omega
    unfold Witness
    dsimp only
    rw [hc,he]
    refine ⟨hp,ht.trans (Finset.card_le_card ?_),hb.trans (Finset.card_le_card ?_)⟩
    · intro U hu
      obtain ⟨hm,hu'⟩ := Finset.mem_filter.mp hu
      obtain ⟨hf,hl,hr',hq⟩ := sub U hm
      exact Finset.mem_filter.mpr ⟨hf,hl,hr',hq,hu'⟩
    · intro U hu
      obtain ⟨hm,hu'⟩ := Finset.mem_filter.mp hu
      obtain ⟨hf,hl,hr',hq⟩ := sub U hm
      exact Finset.mem_filter.mpr ⟨hf,hl,hr',hq,hu'⟩
  exact (Nat.not_succ_le_self k) (((hs R (hB hr)).2 _ _ hw).trans hi)

/-- A label window of radius 2^k meets at most two parent cells. -/
theorem local_depth (hs : ∀ U ∈ F, Chosen F l U (s U) (y U)) (k c : ℕ) (p : Pt) :
    (F.filter (fun R => s R ≤ k ∧ near k (l R) c ∧ p ∈ Set.Icc R.1 R.2)).card ≤
      32*scale k := by
  let A := F.filter (fun R => s R ≤ k ∧ near k (l R) c ∧ p ∈ Set.Icc R.1 R.2)
  let W := 2^(k+1)
  have hw : 0 < W := Nat.two_pow_pos _
  have he : W = scale k * 2 := pow_succ _ _
  let a := (c - scale k) / W
  let cell := fun j => A.filter (fun R => l R / W = j)
  have bound (j : ℕ) : (cell j).card ≤ 16*scale k := by
    refine parent_cell hs k j p (cell j)
      ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) ?_
    intro U hu
    obtain ⟨hm,hc⟩ := Finset.mem_filter.mp hu
    obtain ⟨_,hi,_,hp⟩ := Finset.mem_filter.mp hm
    exact ⟨hi,hc,hp⟩
  have upper : c - scale k < (a+1)*W :=
    (Nat.div_lt_iff_lt_mul hw).mp (Nat.lt_succ_self _)
  have sub : A ⊆ cell a ∪ cell (a+1) := by
    intro R hr
    obtain ⟨_,_,⟨hl,hu⟩,_⟩ := Finset.mem_filter.mp hr
    have lo : a ≤ l R / W := Nat.div_le_div_right (Nat.sub_le_iff_le_add.mpr hu.le)
    have hi : l R / W < a+2 := by
      apply (Nat.div_lt_iff_lt_mul hw).mpr
      rw [Nat.succ_mul (a+1) W]
      omega
    by_cases hh : l R / W = a
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr,hh⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr,by omega⟩)
  have := ((Finset.card_le_card sub).trans (Finset.card_union_le _ _)).trans
    (Nat.add_le_add (bound a) (bound (a+1)))
  rwa [← Nat.add_mul] at this

/-- At scale zero a crossing cannot have close labels. At positive
scales the chosen point and its two groups give a missed mark. -/
theorem missed {z : Rect → ℝ} {d : ℕ} (h : GoodLabels binLabel F d D l z)
    (hs : ∀ U ∈ F, Chosen F l U (s U) (y U)) (hk : k ≤ d) (ht : T ∈ F) :
    (F.filter (fun H => s H = k ∧ VCross H T ∧ near k (l H) (l T) ∧
      y H ∉ Set.Icc T.1.2 T.2.2)).card ≤ 8*scale k := by
  refine h.missed_crossings ht k hk _ (Finset.filter_subset _ _)
    (fun _ hu => (Finset.mem_filter.mp hu).2.2.1)
    (fun _ hu => (Finset.mem_filter.mp hu).2.2.2.1.2) ?_
  intro H hu
  obtain ⟨hf,hi,hv,hc,ho⟩ := Finset.mem_filter.mp hu
  have hc' : l T < l H + 2^k := hc.2
  rcases (hs H hf).1 with he|⟨p,hw,hp⟩
  · have := h.cross_lt hf ht hv
    rw [← hi,he,pow_zero] at hc'
    omega
  · rw [hi] at hw
    rw [← hp] at ho
    exact ⟨p,hw.1,ho,hw.2⟩

/-- Select the largest admissible dyadic exponent. -/
theorem last_scale (h4 : 4 ≤ D) :
    ∃ n : ℕ, 4*2^n ≤ D ∧ n ≤ D ∧ ∀ i : ℕ, 4*2^i ≤ D → i ≤ n := by
  let A := (Finset.range (D+1)).filter (fun i => 4*2^i ≤ D)
  have h0 : 0 ∈ A := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega),by simpa using h4⟩
  obtain ⟨n,hn,hmax⟩ := A.exists_max_image id ⟨0,h0⟩
  obtain ⟨hu,ht⟩ := Finset.mem_filter.mp hn
  refine ⟨n,ht,Nat.le_of_lt_succ (Finset.mem_range.mp hu),?_⟩
  intro i hi
  have : i < 2^i := Nat.lt_two_pow_self
  exact hmax i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hi⟩)

end Prune

theorem scene_exists (F : Finset Rect) (D : ℕ) (hd : 1514 ≤ D)
    (hx : AxisRegular F Prod.fst) (hy : AxisRegular F Prod.snd) (ha : AntiBoxes F)
    (hD : ∀ p : Pt, (F.filter (fun R => p ∈ Set.Icc R.1 R.2)).card ≤ D) :
    ∃ g : Scene, g.F = F ∧ g.D = D ∧ g.Valid := by
  have h4 : 4 ≤ D := by omega
  obtain ⟨n,hcap,hn,hmax⟩ := Prune.last_scale h4
  obtain ⟨l,z,h⟩ := labels_exist F D D (show D < 2^D from Nat.lt_two_pow_self).le hx hy hD
  choose s y hs using Prune.select l hD
  have hb : ∀ R ∈ F, Prune.Chosen F l R (s R) (y R) := fun R _ => hs R
  refine ⟨⟨F,D,n,l,s,y⟩,rfl,rfl,hcap,fun R hr => (h R hr).1,?_,hx,hy,ha,?_,?_,?_⟩
  · exact fun R _ => hmax (s R) ((hs R).depth h4 hD)
  · exact fun _ hH _ hT hv => h.cross_lt hH hT hv
  · exact fun k _ c p => Prune.local_depth hb k c p
  · exact fun _ hk _ ht => Prune.missed h hb (hk.trans hn) ht

end G76.MS

/- The two directions of the geometric incidence estimates. -/
namespace G76.MS.Scene.Valid
open scoped Classical

variable {g : Scene} (v : g.Valid)

/-- A family hit by n fixed witnesses, each at depth at most b. -/
private lemma points_count {B : Finset Rect} {n b : ℕ} (P : Finset Pt)
    (hp : P.card ≤ n) (hd : ∀ p : Pt, (B.filter (fun R => p ∈ Set.Icc R.1 R.2)).card ≤ b)
    (h : ∀ R ∈ B, ∃ p ∈ P, p ∈ Set.Icc R.1 R.2) : B.card ≤ n*b := by
  let atPt := fun p : Pt => B.filter (fun R => p ∈ Set.Icc R.1 R.2)
  have sub : B ⊆ P.biUnion atPt := by
    intro R hR
    obtain ⟨p,hp',hm⟩ := h R hR
    exact Finset.mem_biUnion.mpr ⟨p,hp',Finset.mem_filter.mpr ⟨hR,hm⟩⟩
  exact (Finset.card_le_card sub).trans
    ((Finset.card_biUnion_le_card_mul _ _ b (fun p _ => hd p)).trans
      (Nat.mul_le_mul_right b hp))

private lemma two_points {B : Finset Rect} {w : ℕ} (p q : Pt)
    (hd : ∀ z : Pt, (B.filter (fun R => z ∈ Set.Icc R.1 R.2)).card ≤ 32*w)
    (h : ∀ R ∈ B, p ∈ Set.Icc R.1 R.2 ∨ q ∈ Set.Icc R.1 R.2) :
    B.card ≤ 64*w := by
  rw [show 64 = 2 * 32 by rfl, Nat.mul_assoc]
  refine points_count {p,q} (by simpa using Finset.card_insert_le p ({q} : Finset Pt)) hd ?_
  intro R hR
  rcases h R hR with h|h
  · exact ⟨p,by simp,h⟩
  · exact ⟨q,by simp,h⟩

private lemma horizontal_point {S R T : Rect} (hv : VCross T R) (ht : T.1 ≤ T.2)
    (ha : S.1.1 < R.1.1 ∧ R.2.1 < S.2.1 ∧ S.1.2 ≤ R.2.2 ∧ R.1.2 ≤ S.2.2)
    (hn : ¬(S.1 ≤ R.1 ∧ R.2 ≤ S.2)) :
    (T.1.1,S.1.2) ∈ Set.Icc R.1 R.2 ∨ (T.1.1,S.2.2) ∈ Set.Icc R.1 R.2 := by
  obtain ⟨hl,hr,hb,ha'⟩ := ha
  have hx := ht.1.trans hv.2.2.le
  rcases le_total R.1.2 S.1.2 with h|h
  · exact .inl ⟨⟨hv.2.1.le,h⟩,⟨hx,hb⟩⟩
  · have hi : S.2.2 ≤ R.2.2 :=
      le_of_not_gt fun he => hn ⟨⟨hl.le,h⟩,⟨hr.le,he.le⟩⟩
    exact .inr ⟨⟨hv.2.1.le,ha'⟩,⟨hx,hi⟩⟩

include v in
private lemma local_depth {k : ℕ} (hk : k ≤ g.n) (T : Rect) {C : Finset Rect}
    (hc : ∀ R ∈ C, R ∈ g.F ∧ g.s R ≤ k ∧ g.close k R T) (p : Pt) :
    (C.filter (fun R => p ∈ Set.Icc R.1 R.2)).card ≤ 32 * scale k := by
  refine (Finset.card_le_card ?_).trans (v.depth k hk (g.l T) p)
  intro R hr
  obtain ⟨hR,hp⟩ := Finset.mem_filter.mp hr
  obtain ⟨hf,hs,hl⟩ := hc R hR
  exact Finset.mem_filter.mpr ⟨hf,hs,hl,hp⟩

include v in
theorem marked_count (k : ℕ) (hk : k ≤ g.n) (S : Rect) :
    (g.F.filter (fun T => g.s T ≤ k ∧ g.close k T S ∧ g.marked S T)).card ≤
    192 * scale k := by
  have h6 : (g.six S).card ≤ 6 := by
    unfold six
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (corners_le S))
  rw [show 192 = 6 * 32 by rfl, Nat.mul_assoc]
  refine points_count (g.six S) h6 (v.local_depth hk S ?_) ?_
  · intro R hr
    obtain ⟨hf,hs,hc,_⟩ := Finset.mem_filter.mp hr
    exact ⟨hf,hs,hc⟩
  · exact fun R hr => (Finset.mem_filter.mp hr).2.2.2

include v in
theorem noncross_count (k : ℕ) (hk : k ≤ g.n) (d : Bool) (T : Rect) (hT : T ∈ g.F) :
    (g.F.filter (fun S => g.s S ≤ k ∧ g.close k S T ∧ arrow d S T ∧ ¬cross d S T)).card ≤
    64 * scale k := by
  let C := g.F.filter (fun S => g.s S ≤ k ∧ g.close k S T ∧ arrow d S T ∧ ¬cross d S T)
  have hd : ∀ p : Pt, (C.filter (fun R => p ∈ Set.Icc R.1 R.2)).card ≤ 32 * scale k := by
    refine v.local_depth hk T ?_
    intro R hr
    obtain ⟨hf,hs,hc,_⟩ := Finset.mem_filter.mp hr
    exact ⟨hf,hs,hc⟩
  cases d
  · refine two_points T.1 (T.1.1,T.2.2) hd ?_
    intro S hs
    obtain ⟨_,_,_,ha,hn⟩ := Finset.mem_filter.mp hs
    change (S.1.1 < T.1.1 ∧ T.2.1 < S.2.1) ∧ S.1.2 ≤ T.2.2 ∧ T.1.2 ≤ S.2.2 at ha
    change ¬ VCross T S at hn
    have hx := (v.hx.1 T hT).le.trans ha.1.2.le
    rcases le_or_gt S.1.2 T.1.2 with h|h
    · exact .inl ⟨⟨ha.1.1.le,h⟩,⟨hx,ha.2.2⟩⟩
    · have hy : T.2.2 ≤ S.2.2 := le_of_not_gt (fun he => hn ⟨⟨h,he⟩,ha.1⟩)
      exact .inr ⟨⟨ha.1.1.le,ha.2.1⟩,⟨hx,hy⟩⟩
  · refine two_points T.1 (T.2.1,T.1.2) hd ?_
    intro S hs
    obtain ⟨_,_,_,ha,hn⟩ := Finset.mem_filter.mp hs
    change Taller S T ∧ S.1.1 ≤ T.2.1 ∧ T.1.1 ≤ S.2.1 at ha
    change ¬ VCross S T at hn
    have hy := (v.hy.1 T hT).le.trans ha.1.2.le
    rcases le_or_gt S.1.1 T.1.1 with h|h
    · exact .inl ⟨⟨h,ha.1.1.le⟩,⟨ha.2.2,hy⟩⟩
    · have hx : T.2.1 ≤ S.2.1 := le_of_not_gt (fun he => hn ⟨ha.1,h,he⟩)
      exact .inr ⟨⟨ha.2.1,ha.1.1.le⟩,⟨hx,hy⟩⟩

include v in
lemma arrow_anti {S R : Rect} {d : Bool} (hS : S ∈ g.F) (hR : R ∈ g.F)
    (ha : arrow d S R) : ¬(S.1 ≤ R.1 ∧ R.2 ≤ S.2) := by
  intro hn
  have eq := v.anti S hS R hR hn.1 hn.2
  subst S
  cases d <;> simp [arrow,Taller] at ha

include v in
theorem transfer_count (k : ℕ) (hk : k ≤ g.n) (d : Bool) (T : Rect) (hT : T ∈ g.F)
    (i : Part) (hi : i ∈ g.pool) :
    ((g.links k d T).filter (fun R => g.band (k+3) d i R)).card ≤ 64 * scale k := by
  let C := (g.links k d T).filter (fun R => g.band (k+3) d i R)
  have info (R : Rect) (hr : R ∈ C) : R ∈ g.F ∧ g.s R ≤ k ∧ g.close k R T ∧
      cross d R T ∧ arrow d i.1 R ∧ ¬ (i.1.1 ≤ R.1 ∧ R.2 ≤ i.1.2) := by
    obtain ⟨hl,hb⟩ := Finset.mem_filter.mp hr
    obtain ⟨hf,hs,hc,hcl⟩ := Finset.mem_filter.mp hl
    have ha := hb.1.1
    exact ⟨hf,hs,hcl,hc,ha,v.arrow_anti (Finset.mem_product.mp hi).1 hf ha⟩
  have hd : ∀ p : Pt, (C.filter (fun R => p ∈ Set.Icc R.1 R.2)).card ≤ 32 * scale k := by
    refine v.local_depth hk T ?_
    intro R hr
    obtain ⟨hf,hs,hc,_⟩ := info R hr
    exact ⟨hf,hs,hc⟩
  have ht : T.1 ≤ T.2 := ⟨(v.hx.1 T hT).le,(v.hy.1 T hT).le⟩
  cases d
  · refine two_points (T.1.1,i.1.1.2) (T.1.1,i.1.2.2) hd ?_
    intro R hr
    obtain ⟨_,_,_,hc,ha,hn⟩ := info R hr
    change (_ ∧ _) ∧ _ ∧ _ at ha
    exact horizontal_point (S := i.1) hc ht ⟨ha.1.1,ha.1.2,ha.2⟩ hn
  · refine two_points (i.1.1.1,T.1.2) (i.1.2.1,T.1.2) hd ?_
    intro R hr
    obtain ⟨_,_,_,hc,ha,hn⟩ := info R hr
    change Taller i.1 R ∧ _ ∧ _ at ha
    exact transfer_point (S := i.1) hc ht ⟨ha.1,ha.2.1,ha.2.2,hn⟩

theorem transfer_wide {k : ℕ} {d : Bool} {T R : Rect} {i : Part}
    (hR : R ∈ g.links k d T) (hb : g.band (k+3) d i R) : g.wide (k+3) d i T := by
  obtain ⟨_,_,hc,hcl⟩ := Finset.mem_filter.mp hR
  obtain ⟨⟨ha,hn⟩,hband⟩ := hb
  refine ⟨⟨?_,?_⟩,transfer_band (sign i.2) (scale_step k) hcl.1 hcl.2 hband⟩
  · cases d
    · change VCross T R at hc
      change (i.1.1.1 < R.1.1 ∧ R.2.1 < i.1.2.1) ∧ i.1.1.2 ≤ R.2.2 ∧ R.1.2 ≤ i.1.2.2 at ha
      exact ⟨⟨ha.1.1.trans hc.2.1,hc.2.2.trans ha.1.2⟩,
        ha.2.1.trans hc.1.2.le,hc.1.1.le.trans ha.2.2⟩
    · exact transfer_arrow hc ha
  · rintro ⟨hi,rfl,hy⟩
    exact transfer_mark hc (fun h => hn ⟨hi,rfl,h⟩) hy

end G76.MS.Scene.Valid

/- Classification of intersecting pairs at equal and unequal scales. -/
namespace G76.MS.Scene.Valid
open scoped Classical

variable {g : Scene} (v : g.Valid)

/-- For intersecting intervals, the absence of a strict enclosure gives
an endpoint of the first interval in the second. -/
private theorem endpoint {a b c d : ℝ} (hl : a ≤ d) (hr : c ≤ b)
    (hn : ¬ (a < c ∧ d < b)) :
    ∃ x, (x = a ∨ x = b) ∧ c ≤ x ∧ x ≤ d := by
  rcases le_or_gt c a with h|h
  · exact ⟨a,.inl rfl,h,hl⟩
  · exact ⟨b,.inr rfl,hr,le_of_not_gt (fun he => hn ⟨h,he⟩)⟩

private theorem unmarked_arrow {S T : Rect}
    (h : ¬Disjoint (Set.Icc S.1 S.2) (Set.Icc T.1 T.2)) (hn : ¬g.marked S T) :
    arrow true S T ∨ arrow false S T := by
  obtain ⟨p,hp,hq⟩ := Set.not_disjoint_iff.mp h
  have xl := hp.1.1.trans hq.2.1
  have xr := hq.1.1.trans hp.2.1
  have yl := hp.1.2.trans hq.2.2
  have yr := hq.1.2.trans hp.2.2
  by_cases hv : Taller S T
  · exact .inl ⟨hv,xl,xr⟩
  by_cases hw : S.1.1 < T.1.1 ∧ T.2.1 < S.2.1
  · exact .inr ⟨hw,yl,yr⟩
  obtain ⟨x,hx,hxl,hxr⟩ := endpoint xl xr hw
  obtain ⟨y,hy,hyl,hyr⟩ := endpoint yl yr hv
  apply False.elim
  apply hn
  refine ⟨(x,y),?_,⟨hxl,hyl⟩,⟨hxr,hyr⟩⟩
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> simp [six,corners]

include v in
private theorem unmarked_rel {i : Part} {T : Rect} {d : Bool} (hi : i ∈ g.pool)
    (ht : T ∈ g.F) (hn : ¬g.marked i.1 T) (ha : arrow d i.1 T) : g.rel d i T := by
  refine ⟨ha,?_⟩
  rintro ⟨_,rfl,hy⟩
  have hnc := v.arrow_anti (Finset.mem_product.mp hi).1 ht ha
  change Taller i.1 T ∧ i.1.1.1 ≤ T.2.1 ∧ T.1.1 ≤ i.1.2.1 at ha
  apply hn
  rcases le_or_gt T.1.1 i.1.1.1 with h|h
  · exact ⟨(i.1.1.1,g.y i.1),by simp [six],⟨h,hy.1⟩,⟨ha.2.1,hy.2⟩⟩
  · have he : i.1.2.1 ≤ T.2.1 :=
      le_of_not_gt fun hh => hnc ⟨⟨h.le,ha.1.1.le⟩,⟨hh.le,ha.1.2.le⟩⟩
    exact ⟨(i.1.2.1,g.y i.1),by simp [six],⟨ha.2.2,hy.1⟩,⟨he,hy.2⟩⟩

include v in
private theorem unmarked_incidence {i : Part} {T : Rect} (hi : i ∈ g.pool)
    (ht : T ∈ g.F) (h : ¬Disjoint (Set.Icc i.1.1 i.1.2) (Set.Icc T.1 T.2))
    (hn : ¬g.marked i.1 T) : g.rel true i T ∨ g.rel false i T :=
  (unmarked_arrow h hn).imp (v.unmarked_rel hi ht hn) (v.unmarked_rel hi ht hn)

include v in
private theorem orient {k : ℕ} {i j : Part} (hi : i ∈ g.pool) (hj : j ∈ g.pool)
    (hs : sign i.2 = sign j.2) (hc : g.close k i.1 j.1)
    (ha : g.rel true i j.1) (hb : g.rel false j i.1) :
    g.wide k (sign j.2) i j.1 ∨ g.wide k (sign i.2) j i.1 := by
  have hv : VCross i.1 j.1 := ⟨ha.1.1,hb.1.1⟩
  have hlt := v.order _ (Finset.mem_product.mp hi).1 _ (Finset.mem_product.mp hj).1 hv
  cases he : sign i.2
  · refine .inr ⟨hb,?_⟩
    rw [← hs,he]
    exact ⟨hlt,hc.2⟩
  · rw [← hs,he]
    refine .inl ⟨ha,?_⟩
    rw [he]
    exact ⟨hlt,hc.2⟩

include v in
theorem class_equal {k : ℕ} {i j : Part} (hi : i ∈ g.pool) (hj : j ∈ g.pool)
    (h : ¬Disjoint (Set.Icc i.1.1 i.1.2) (Set.Icc j.1.1 j.1.2))
    (hs : sign i.2 = sign j.2) (hc : g.close k i.1 j.1) :
    g.marked i.1 j.1 ∨ g.marked j.1 i.1 ∨
      g.wide k (sign j.2) i j.1 ∨ g.wide k (sign i.2) j i.1 := by
  by_cases hn : g.marked i.1 j.1
  · exact .inl hn
  by_cases hm : g.marked j.1 i.1
  · exact .inr (.inl hm)
  refine .inr (.inr ?_)
  have a := v.unmarked_incidence hi (Finset.mem_product.mp hj).1 h hn
  have b := v.unmarked_incidence hj (Finset.mem_product.mp hi).1 (fun hd => h hd.symm) hm
  rcases a with a|a <;> rcases b with b|b
  · exact (lt_asymm a.1.1.1 b.1.1.1).elim
  · exact v.orient hi hj hs hc a b
  · exact (v.orient hj hi hs.symm (k := k) ⟨hc.2,hc.1⟩ b a).symm
  · exact (lt_asymm a.1.1.1 b.1.1.1).elim

include v in
theorem class_diff {k : ℕ} {i : Part} {T : Rect} (hi : i ∈ g.pool) (ht : T ∈ g.F)
    (h : ¬Disjoint (Set.Icc i.1.1 i.1.2) (Set.Icc T.1 T.2))
    (hb : inBand (sign i.2) (g.l i.1) (g.l T) (scale k)) :
    g.marked i.1 T ∨ g.band k true i T ∨ g.band k false i T := by
  by_cases hn : g.marked i.1 T
  · exact .inl hn
  exact .inr ((v.unmarked_incidence hi ht h hn).imp (fun ha => ⟨ha,hb⟩) (fun ha => ⟨ha,hb⟩))

end G76.MS.Scene.Valid

/- Bounds for one step of the multiscale recursion. -/
namespace G76.MS.Scene
open scoped Classical
noncomputable section
namespace LocalSum

variable {g : Scene} {k : ℕ} {a : Weight}

def side (g : Scene) (k : ℕ) (d : Bool) (T R : Rect) : Prop :=
  g.s R ≤ k ∧ g.close k R T ∧ arrow d R T ∧ ¬cross d R T
def miss (g : Scene) (k : ℕ) (T R : Rect) : Prop :=
  g.s R = k ∧ VCross R T ∧ g.close k R T ∧ g.y R ∉ Set.Icc T.1.2 T.2.2

theorem one_kind (h : g.Basic k a) {R : Rect} (hR : R ∈ g.F) (t : Kind) :
    a (R,t) ≤ 1 := by
  apply le_trans _ (h.one R hR)
  exact Finset.single_le_sum (f := fun u : Kind => a (R,u))
    (fun u _ => h.nn (R,u) (g.mem_pool.mpr hR)) (Finset.mem_univ t)

theorem local_row (v : g.Valid) (h : g.Basic k a) (d : Bool) (T : Rect)
    (ht : T ∈ g.F) (R : Rect) (hr : R ∈ g.F) :
    (∑ t : Kind, if g.wide k d (R,t) T then a (R,t) else 0) ≤
      (if side g k d T R then (1:ℝ) else 0) + (if miss g k T R then 1 else 0) +
      (if R ∈ g.links k d T then a (R,some d) else 0) := by
  have hn (t : Kind) := h.nn (R,t) (g.mem_pool.mpr hr)
  have hn₁ : 0 ≤ (if miss g k T R then (1:ℝ) else 0) := by split <;> norm_num
  have hn₂ : 0 ≤ (if R ∈ g.links k d T then a (R,some d) else 0) := by
    split
    · exact hn _
    · exact le_rfl
  by_cases hs : side g k d T R
  · rw [if_pos hs]
    have hh : (∑ t : Kind, if g.wide k d (R,t) T then a (R,t) else 0) ≤ 1 := by
      refine le_trans ?_ (h.one R hr)
      apply Finset.sum_le_sum
      intro t _
      split
      · exact le_rfl
      · exact hn _
    exact hh.trans (le_add_of_le_of_nonneg (le_add_of_nonneg_right hn₁) hn₂)
  rw [if_neg hs,zero_add]
  let m := if miss g k T R then (1:ℝ) else 0
  let z := if R ∈ g.links k d T then a (R,some d) else 0
  have b (t : Kind) :
      (if g.wide k d (R,t) T then a (R,t) else 0) ≤
        (if t = none then m else 0) + (if t = some d then z else 0) := by
    have hnz : 0 ≤ (if t = none then m else 0) + (if t = some d then z else 0) :=
      add_nonneg (by split; exact hn₁; exact le_rfl) (by split; exact hn₂; exact le_rfl)
    by_cases hw : g.wide k d (R,t) T
    · rw [if_pos hw]
      by_cases hz : a (R,t) = 0
      · exact hz.le.trans hnz
      have hl : g.s R ≤ k := h.active (R,t) (g.mem_pool.mpr hr) hz
      have hc : g.close k R T := toward_close hw.2
      have hx : cross d R T := by
        by_contra hno
        exact hs ⟨hl,hc,hw.1.1,hno⟩
      have he : sign t = d := cross_sign v hr ht hx hw.2
      cases t with
      | none =>
        change true = d at he
        subst d
        have hmiss : miss g k T R :=
          ⟨h.base R hr hz,hx,hc,fun hy => hw.1.2 ⟨rfl,rfl,hy⟩⟩
        simpa [m,hmiss] using one_kind h hr none
      | some e =>
        change e = d at he
        subst e
        have hmem : R ∈ g.links k d T := Finset.mem_filter.mpr ⟨hr,hl,hx,hc⟩
        simp [z,hmem]
    · rw [if_neg hw]; exact hnz
  simpa only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,m,z]
    using (Finset.sum_le_sum (s := Finset.univ) (fun t _ => b t))

theorem local_L (v : g.Valid) (hk : k ≤ g.n) (h : g.Basic k a) (d : Bool)
    (T : Rect) (ht : T ∈ g.F) :
    g.L k a d T ≤ 72 * width k + ∑ R ∈ g.links k d T, a (R,some d) := by
  have hside : ((g.F.filter (side g k d T)).card : ℝ) ≤ 64 * width k := by
    have he : g.F.filter (side g k d T) =
        g.F.filter (fun S => g.s S ≤ k ∧ g.close k S T ∧ arrow d S T ∧ ¬cross d S T) := by
      ext; simp only [Finset.mem_filter,side]
    rw [he]
    unfold width
    exact_mod_cast v.noncross_count k hk d T ht
  have hmiss : ((g.F.filter (miss g k T)).card : ℝ) ≤ 8 * width k := by
    have he : g.F.filter (miss g k T) =
        g.F.filter (fun H => g.s H = k ∧ VCross H T ∧ g.close k H T ∧
          g.y H ∉ Set.Icc T.1.2 T.2.2) := by
      ext; simp only [Finset.mem_filter,miss]
    rw [he]
    unfold width
    exact_mod_cast v.miss k hk T ht
  have he : g.F.filter (fun R => R ∈ g.links k d T) = g.links k d T := by
    ext R
    exact Finset.mem_filter.trans (and_iff_right_of_imp (fun h => (Finset.mem_filter.mp h).1))
  unfold L
  rw [g.sum_pool]
  apply le_trans (Finset.sum_le_sum (fun R hr => local_row v h d T ht R hr))
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter,
    ← Finset.sum_filter,he,Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul,
    mul_one,mul_one]
  linarith

end LocalSum
end
end G76.MS.Scene

/- One larger scale pays for all crossing terms at the smaller scale. -/
namespace G76.MS.Scene
open scoped Classical
noncomputable section

theorem transfer_sum {g : Scene} (v : g.Valid) {k : ℕ} (hk : k ≤ g.n)
    (d : Bool) (T : Rect) (ht : T ∈ g.F) {b : Weight} (hb : g.Basic (k+3) b) :
    (∑ R ∈ g.links k d T, g.B (k+3) b d R) ≤
      (64 * width k) * g.L (k+3) b d T := by
  unfold B L
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  by_cases hw : g.wide (k+3) d i T
  · rw [if_pos hw, ← Finset.sum_filter, Finset.sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (hb.nn i hi)
    unfold width
    exact_mod_cast (v.transfer_count k hk d T ht i hi)
  · rw [if_neg hw, mul_zero]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro R hr
    exact if_neg (fun h => hw (Valid.transfer_wide hr h))

theorem link_sum {g : Scene} (v : g.Valid) {k : ℕ} (hk : k ≤ g.n)
    (d : Bool) (T : Rect) (ht : g.live k T) (a b : Weight)
    (hpar : k+3 ≤ g.n → g.Basic (k+3) b ∧ g.Bound (k+3) b)
    (hq : ∀ R ∈ g.F, ∀ e : Bool, a (R,some e) ≤
      if k+3 ≤ g.n then g.B (k+3) b e R / (208 * width (k+3)) else 0) :
    (∑ R ∈ g.links k d T, a (R,some d)) ≤ 32 * width k := by
  refine le_trans (Finset.sum_le_sum (fun R hr => hq R (Finset.mem_filter.mp hr).1 d)) ?_
  by_cases hp : k+3 ≤ g.n
  · obtain ⟨hb,hl⟩ := hpar hp
    have hL := hl d T ⟨ht.1,ht.2.trans (Nat.le_add_right _ _)⟩
    simp only [if_pos hp,div_eq_mul_inv,← Finset.sum_mul]
    rw [← div_eq_mul_inv]
    have hw := width_pos k
    have hw' := width_pos (k+3)
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 208 * width (k+3))).mpr
    calc
      _ ≤ (64 * width k) * g.L (k+3) b d T := transfer_sum v hk d T ht.1 hb
      _ ≤ (64 * width k) * (104 * width (k+3)) :=
        mul_le_mul_of_nonneg_left hL (by positivity)
      _ = _ := by ring
  · have hw := width_pos k
    simp only [if_neg hp,Finset.sum_const_zero]
    positivity

theorem step {g : Scene} (v : g.Valid) : g.Step := by
  intro k hk a b ha hp hq d T ht
  apply (LocalSum.local_L v hk ha d T ht.1).trans
  linarith [link_sum v hk d T ht a b hp hq]

end
end G76.MS.Scene

namespace G76.MS
open scoped Classical

namespace Assignment

/-- Extend the assignment downwards. Each step only looks at the state just
above its own level and the slice three levels above. Both are unchanged
when lower levels are filled in. -/
private theorem fill_slices {A B : Type} [Inhabited A] {n : ℕ}
    (ready : ℕ → B → Prop) (valid : ℕ → A → Prop)
    (step : ℕ → A → A → B → B → Prop) (start : B)
    (init : ready (n+1) start)
    (advance : ∀ k ≤ n, ∀ p : A, (k+3 ≤ n → valid (k+3) p) →
      ∀ r, ready (k+1) r → ∃ a s, ready k s ∧ valid k a ∧ step k a p r s) :
    ∃ (a : ℕ → A) (r : ℕ → B), r (n+1) = start ∧ ready 0 (r 0) ∧
      ∀ k ≤ n, valid k (a k) ∧ step k (a k) (a (k+3)) (r (k+1)) (r k) := by
  suffices h : ∀ m ≤ n+1, ∃ (a : ℕ → A) (r : ℕ → B),
      r (n+1) = start ∧ ready m (r m) ∧ ∀ k, m ≤ k → k ≤ n →
      valid k (a k) ∧ step k (a k) (a (k+3)) (r (k+1)) (r k) by
    obtain ⟨a,r,hs,hr,hk⟩ := h 0 (Nat.zero_le _)
    exact ⟨a,r,hs,hr,fun k => hk k (Nat.zero_le _)⟩
  intro m hm
  induction hm using Nat.decreasingInduction with
  | self =>
    exact ⟨fun _ => default,fun _ => start,rfl,init,fun k hk hu => False.elim (by omega)⟩
  | of_succ m hm ih =>
    obtain ⟨a,r,hs,hr,hk⟩ := ih
    obtain ⟨b,t,ht,hb,he⟩ := advance m (by omega) (a (m+3))
      (fun hu => (hk (m+3) (by omega) hu).1) (r (m+1)) hr
    refine ⟨Function.update a m b,Function.update r m t,?_,?_,?_⟩
    · rwa [Function.update_of_ne (show n+1 ≠ m by omega)]
    · rwa [Function.update_self]
    · intro k hmk hkn
      rw [Function.update_of_ne (show k+3 ≠ m by omega),
        Function.update_of_ne (show k+1 ≠ m by omega)]
      by_cases h : k = m
      · subst k
        simp only [Function.update_self]
        exact ⟨hb,he⟩
      · simp only [Function.update_of_ne h]
        exact hk k (by omega) hkn

/-- At the start of level k the state has index k+1. Inactive rectangles
have exhausted their budgets. -/
private def Ready (g : Scene) (k : ℕ) (r : Rect → ℝ) : Prop :=
  ∀ R ∈ g.F, 0 ≤ r R ∧ r R ≤ 1 ∧ (k ≤ g.s R → r R = 0)

private def Flow (g : Scene) (k : ℕ) (a b : Weight) (r t : Rect → ℝ) : Prop :=
  (∀ R ∈ g.F, t R + mass a R = r R) ∧
  (k+3 ≤ g.n → ∀ R ∈ g.F, ∀ d : Bool,
    r R * g.B (k+3) b d R / width (k+3) = 208 * a (R,some d))

private theorem advance (g : Scene) (hs : g.Step) (k : ℕ) (hk : k ≤ g.n)
    (b : Weight) (hb : k+3 ≤ g.n → g.Basic (k+3) b ∧ g.Bound (k+3) b)
    (r : Rect → ℝ) (hr : Ready g (k+1) r) :
    ∃ (a : Weight) (t : Rect → ℝ), Ready g k t ∧
      (g.Basic k a ∧ g.Bound k a) ∧ Flow g k a b r t := by
  let c := fun (R : Rect) (d : Bool) =>
    if k+3 ≤ g.n then g.B (k+3) b d R / (208 * width (k+3)) else 0
  let q := fun (R : Rect) (d : Bool) => r R * c R d
  let rest := fun R => r R - (q R true + q R false)
  let t := fun R => if g.s R = k then 0 else rest R
  let a : Weight := fun i => match i.2 with
    | some d => q i.1 d
    | none => if g.s i.1 = k then rest i.1 else 0
  have hw := width_pos (k+3)
  have cn (R : Rect) (d : Bool) : 0 ≤ c R d := by
    unfold c
    split
    · next hp => exact div_nonneg (g.B_nonneg (hb hp).1 d R) (by positivity)
    · exact le_rfl
  have qn (R : Rect) (hR : R ∈ g.F) (d : Bool) : 0 ≤ q R d :=
    mul_nonneg (hr R hR).1 (cn R d)
  have cheap (R : Rect) (hR : R ∈ g.F) (d : Bool) : q R d ≤ r R * (1 / 2) := by
    by_cases ha : g.s R ≤ k
    · apply mul_le_mul_of_nonneg_left _ (hr R hR).1
      unfold c
      split
      · next hp =>
        have hh := (g.B_le_L (hb hp).1 d R).trans
          ((hb hp).2 d R ⟨hR,by omega⟩)
        exact (div_le_iff₀ (by positivity : 0 < 208 * width (k+3))).mpr (by linarith)
      · norm_num
    · have hz := (hr R hR).2.2 (by omega)
      simp [q,hz]
  have rest_bounds (R : Rect) (hR : R ∈ g.F) : 0 ≤ rest R ∧ rest R ≤ r R := by
    unfold rest
    exact ⟨sub_nonneg.mpr (by linarith [cheap R hR true,cheap R hR false]),
      sub_le_self _ (add_nonneg (qn R hR true) (qn R hR false))⟩
  have ready : Ready g k t := by
    intro R hR
    unfold t
    split
    · exact ⟨le_rfl,zero_le_one,fun _ => rfl⟩
    · next hne =>
      obtain ⟨hl,hu⟩ := rest_bounds R hR
      refine ⟨hl,hu.trans (hr R hR).2.1,fun h => ?_⟩
      exact le_antisymm (hu.trans_eq ((hr R hR).2.2 (by omega))) hl
  have balance (R : Rect) : t R + mass a R = r R := by
    unfold mass
    rw [Fintype.sum_option,Fintype.sum_bool]
    change t R + ((if g.s R = k then rest R else 0) + (q R true + q R false)) = r R
    unfold t
    split <;> simp [rest]
  have basic : g.Basic k a := by
    constructor
    · rintro ⟨R,u⟩ hi
      have hR : R ∈ g.F := g.mem_pool.mp hi
      cases u with
      | none =>
        change 0 ≤ if g.s R = k then rest R else 0
        exact ite_nonneg (rest_bounds R hR).1 le_rfl
      | some d => exact qn R hR d
    · intro R hR
      exact (le_add_of_nonneg_left (ready R hR).1).trans
        ((balance R).le.trans (hr R hR).2.1)
    · rintro ⟨R,u⟩ hi hn
      change g.s R ≤ k
      by_contra h
      have hz := (hr R (g.mem_pool.mp hi)).2.2 (by omega)
      have ne : g.s R ≠ k := by omega
      apply hn
      cases u <;> simp [a,q,hz,ne]
    · intro R _ hn
      by_contra h
      exact hn (by simp [a,h])
  have bound : g.Bound k a := by
    apply hs k hk a b basic hb
    intro R hR d
    change r R * c R d ≤ c R d
    exact mul_le_of_le_one_left (cn R d) (hr R hR).2.1
  refine ⟨a,t,ready,⟨basic,bound⟩,fun R _ => balance R,?_⟩
  intro hp R _ d
  change _ = 208 * (r R * c R d)
  unfold c
  rw [if_pos hp]
  field_simp

end Assignment

open Assignment in
/-- Budget conservation identifies the remaining mass before layer k with
the final mass at all layers up to and including k. -/
theorem assign (g : Scene) (hg : g.Valid) (hs : g.Step) :
    ∃ a : ℕ → Weight, g.Assigned a := by
  have init : Ready g (g.n+1) (fun _ => 1) := by
    intro R hR
    exact ⟨zero_le_one,le_rfl,fun h => False.elim ((hg.start R hR).not_gt h)⟩
  obtain ⟨a,r,hs',hr,h⟩ := fill_slices (Ready g)
    (fun k b => g.Basic k b ∧ g.Bound k b) (Flow g) _ init (advance g hs)
  have eq (R : Rect) (hR : R ∈ g.F) (k : ℕ) (hk : k ≤ g.n+1) :
      (∑ j ∈ Finset.range k, mass (a j) R) = r k R := by
    induction k with
    | zero => simpa using ((hr R hR).2.2 (Nat.zero_le _)).symm
    | succ k ih =>
      rw [Finset.sum_range_succ,ih (by omega)]
      exact (h k (by omega)).2.1 R hR
  refine ⟨a,fun k hk => (h k hk).1.1,fun k hk => (h k hk).1.2,?_,?_⟩
  · intro R hR
    unfold tail
    rw [eq R hR _ le_rfl,hs']
  · intro k hp R hR d
    unfold tail
    rw [eq R hR _ (by omega)]
    exact ((h k (by omega)).2.2 hp R hR d).le

end G76.MS

/- ## 8. Counting ordered pairs and summing all scales -/

namespace G76.MS
open scoped Classical
noncomputable section

abbrev Chunk := ℕ × Part
abbrev Plan := ℕ → Weight

def boxOf (i : Chunk) : Rect := i.2.1
def sizeOfPart (i : Chunk) : ℕ := scale i.1
def dirOf (i : Chunk) : Bool := sign i.2.2
def resOf (i : Chunk) : ℕ := i.1 % 3
def wt (a : Plan) (i : Chunk) := a i.1 i.2

namespace Scene
variable (g : Scene)
def pieces : Finset Chunk := Finset.range (g.n+1) ×ˢ g.pool
def labOf (i : Chunk) := g.l (boxOf i)
def fits := compatible dirOf resOf g.labOf sizeOfPart
def charge (a : Plan) (i j : Chunk) :=
  pairCharge boxOf sizeOfPart (wt a) g.fits i j

def cornerFee (a : Plan) (i j : Chunk) : ℝ :=
  if j.1 ≤ i.1 ∧ g.close i.1 j.2.1 i.2.1 ∧ g.marked i.2.1 j.2.1
  then wt a i * wt a j / width i.1 else 0

def sameFee (a : Plan) (i j : Chunk) : ℝ :=
  if i.1 = j.1 ∧ g.wide j.1 (sign j.2.2) i.2 j.2.1
  then wt a i * wt a j / width j.1 else 0

def deepFee (a : Plan) (d : Bool) (i j : Chunk) : ℝ :=
  if j.1 + 3 ≤ i.1 ∧ g.band i.1 d i.2 j.2.1
  then wt a i * wt a j / width i.1 else 0

theorem mem_pieces {i : Chunk} :
    i ∈ g.pieces ↔ i.1 ≤ g.n ∧ i.2 ∈ g.pool := by
  simp [pieces]

theorem sum_pieces (f : Chunk → ℝ) :
    (∑ i ∈ g.pieces, f i) = ∑ k ∈ Finset.range (g.n+1), ∑ u ∈ g.pool, f (k,u) :=
  Finset.sum_product _ _ _

theorem wt_nn {g : Scene} {a : Plan} (h : g.Assigned a) {i : Chunk} (hi : i ∈ g.pieces) :
    0 ≤ wt a i := by
  obtain ⟨hk,hu⟩ := g.mem_pieces.mp hi
  exact (h.basic i.1 hk).nn i.2 hu

theorem wt_live {g : Scene} {a : Plan} (h : g.Assigned a) {i : Chunk} (hi : i ∈ g.pieces)
    (hn : wt a i ≠ 0) : g.live i.1 i.2.1 := by
  obtain ⟨hk,hu⟩ := g.mem_pieces.mp hi
  exact ⟨g.mem_pool.mp hu,(h.basic i.1 hk).active i.2 hu hn⟩
end Scene
end
end G76.MS

namespace G76.MS.Scene
open scoped Classical

namespace LevelSum

lemma div_out {ι : Type} (s : Finset ι) (f : ι → ℝ) (x : ℝ) :
    (∑ i ∈ s, f i) / x = ∑ i ∈ s, f i / x := by
  simp only [div_eq_mul_inv,Finset.sum_mul]

/-- Only the level of the receiving part contributes to the equal-scale fee. -/
lemma same_column {g : Scene} (a : Plan) (j : Chunk) (hj : j ∈ g.pieces) :
    (∑ i ∈ g.pieces, g.sameFee a i j) =
      g.L j.1 (a j.1) (sign j.2.2) j.2.1 * wt a j / width j.1 := by
  have hk : j.1 ∈ Finset.range (g.n+1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (g.mem_pieces.mp hj).1)
  rw [g.sum_pieces,Finset.sum_eq_single_of_mem j.1 hk]
  · unfold L
    rw [Finset.sum_mul,div_out]
    apply Finset.sum_congr rfl
    intro u _
    by_cases hu : g.wide j.1 (sign j.2.2) u j.2.1 <;> simp [sameFee,wt,hu]
  · intro k _ hn
    simp [sameFee,hn]

/-- Collecting all parts supported on B counts each rectangle exactly once. -/
lemma mass_on {g : Scene} {a : Plan} (h : g.Assigned a)
    (B : Finset Rect) (hb : B ⊆ g.F) :
    (∑ j ∈ g.pieces, if j.2.1 ∈ B then wt a j else 0) = B.card := by
  rw [g.sum_pieces]
  simp_rw [g.sum_pool]
  rw [Finset.sum_comm]
  have he : (∑ T ∈ g.F, if T ∈ B then (1:ℝ) else 0) = B.card := by
    have hh : g.F.filter (fun T => T ∈ B) = B := by
      exact Finset.ext (fun T => Finset.mem_filter.trans
        ⟨fun h' => h'.2,fun h' => ⟨hb h',h'⟩⟩)
    rw [← Finset.sum_filter,hh]
    simp
  refine Eq.trans ?_ he
  apply Finset.sum_congr rfl
  intro T ht
  by_cases hm : T ∈ B
  · simp only [hm,if_true]
    exact h.total T ht
  · simp [hm]

lemma corner_row {g : Scene} {a : Plan} (h : g.Assigned a)
    (i : Chunk) (hi : i ∈ g.pieces)
    (hc : (g.F.filter (fun T => g.s T ≤ i.1 ∧ g.close i.1 T i.2.1 ∧
      g.marked i.2.1 T)).card ≤ 192 * scale i.1) :
    (∑ j ∈ g.pieces, g.cornerFee a i j) ≤ 192 * wt a i := by
  let B := g.F.filter (fun T =>
    g.s T ≤ i.1 ∧ g.close i.1 T i.2.1 ∧ g.marked i.2.1 T)
  have hc' : (B.card : ℝ) ≤ 192 * width i.1 := by
    unfold width
    exact_mod_cast hc
  have hw := width_pos i.1
  have hn := wt_nn h hi
  calc
    _ ≤ wt a i * (∑ j ∈ g.pieces, if j.2.1 ∈ B then wt a j else 0) / width i.1 := by
      rw [Finset.mul_sum,div_out]
      apply Finset.sum_le_sum
      intro j hj
      by_cases hz : wt a j = 0
      · simp [cornerFee,hz]
      have hl := wt_live h hj hz
      unfold cornerFee
      split
      · next hfit =>
        have hb : j.2.1 ∈ B := Finset.mem_filter.mpr
          ⟨hl.1,hl.2.trans hfit.1,hfit.2⟩
        rw [if_pos hb]
      · exact div_nonneg (mul_nonneg hn (ite_nonneg (wt_nn h hj) le_rfl)) hw.le
    _ ≤ _ := by
      rw [mass_on h B (Finset.filter_subset _ _)]
      apply (div_le_iff₀ hw).mpr
      exact (mul_le_mul_of_nonneg_left hc' hn).trans_eq (by ring)

end LevelSum

theorem same_total {g : Scene} {a : Plan} (h : g.Assigned a) :
    (∑ i ∈ g.pieces, ∑ j ∈ g.pieces, g.sameFee a i j) ≤
      104 * ∑ i ∈ g.pieces, wt a i := by
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  rw [LevelSum.same_column a j hj]
  by_cases hz : wt a j = 0
  · simp [hz]
  have hb := h.bound j.1 (g.mem_pieces.mp hj).1 (sign j.2.2) j.2.1 (wt_live h hj hz)
  apply (div_le_iff₀ (width_pos _)).mpr
  exact (mul_le_mul_of_nonneg_right hb (wt_nn h hj)).trans_eq (by ring)

theorem corner_total {g : Scene} {a : Plan} (h : g.Assigned a)
    (hc : ∀ (k : ℕ), k ≤ g.n → ∀ S : Rect, (g.F.filter (fun T =>
      g.s T ≤ k ∧ g.close k T S ∧ g.marked S T)).card ≤ 192*scale k) :
    (∑ i ∈ g.pieces, ∑ j ∈ g.pieces, g.cornerFee a i j) ≤
      192 * ∑ i ∈ g.pieces, wt a i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i hi =>
    LevelSum.corner_row h i hi (hc _ (g.mem_pieces.mp hi).1 _))

end G76.MS.Scene

namespace G76.MS.Scene
open scoped Classical

namespace DeepSum

/-- Fix the larger exponent m and one receiving piece. -/
lemma collect (g : Scene) (a : Plan) (d : Bool) (m : ℕ) (j : Chunk) :
    (∑ u ∈ g.pool, g.deepFee a d (m,u) j) =
      if j.1 + 3 ≤ m then wt a j * g.B m (a m) d j.2.1 / width m else 0 := by
  by_cases h : j.1 + 3 ≤ m
  · rw [if_pos h]
    unfold B
    rw [Finset.mul_sum,div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro u _
    by_cases hb : g.band m d u j.2.1 <;> simp [deepFee,h,hb,wt,div_eq_mul_inv,mul_comm]
  · simp [deepFee,h]

/-- Collect all receiving pieces. Each receiving rectangle contributes its
entire mass up to exponent k, exactly the tail in the payment inequality. -/
lemma row (g : Scene) (a : Plan) (d : Bool) (k : ℕ) (hk : k+3 ≤ g.n) :
    (∑ u ∈ g.pool, ∑ j ∈ g.pieces, g.deepFee a d (k+3,u) j) =
    ∑ T ∈ g.F, tail a k T * g.B (k+3) (a (k+3)) d T / width (k+3) := by
  rw [Finset.sum_comm]
  simp_rw [collect]
  rw [g.sum_pieces]
  simp_rw [g.sum_pool]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T _
  let b := g.B (k+3) (a (k+3)) d T
  have hf : (Finset.range (g.n+1)).filter (fun j => j+3 ≤ k+3) = Finset.range (k+1) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  calc
    _ = ∑ j ∈ Finset.range (g.n+1), if j+3 ≤ k+3 then
          (∑ t : Kind, a j (T,t) * b / width (k+3)) else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j+3 ≤ k+3 <;> simp only [wt,b,hj,if_true,if_false,Finset.sum_const_zero]
    _ = _ := by
      rw [← Finset.sum_filter,hf]
      simp only [b,tail,mass,div_eq_mul_inv,Finset.sum_mul]

/-- Sum the two signs at a fixed larger exponent. -/
lemma row_bound {g : Scene} {a : Plan} (h : g.Assigned a) (k : ℕ) (hk : k+3 ≤ g.n) :
    (∑ u ∈ g.pool, ∑ j ∈ g.pieces,
      (g.deepFee a true (k+3,u) j + g.deepFee a false (k+3,u) j)) ≤
        208 * ∑ u ∈ g.pool, a k u := by
  simp_rw [Finset.sum_add_distrib]
  rw [row g a true k hk,row g a false k hk,← Finset.sum_add_distrib,
      g.sum_pool,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro T ht
  refine (add_le_add (h.pay k hk T ht true) (h.pay k hk T ht false)).trans ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have sub : ({some true,some false} : Finset Kind) ⊆ Finset.univ := Finset.subset_univ _
  have hle : (∑ t ∈ ({some true,some false} : Finset Kind), a k (T,t)) ≤
      ∑ t : Kind, a k (T,t) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg sub ?_
    exact fun t _ _ => (h.basic k (by omega)).nn (T,t) (g.mem_pool.mpr ht)
  simpa using hle

/-- An exponent below three has no smaller partner. Above that threshold
each exponent charges a different exponent three steps below it. -/
lemma shift (n : ℕ) (r c : ℕ → ℝ) (hz : ∀ m, m < 3 → r m = 0)
    (hc : ∀ k, k ≤ n → 0 ≤ c k) (hr : ∀ k, k+3 ≤ n → r (k+3) ≤ c k) :
    (∑ m ∈ Finset.range (n+1), r m) ≤ ∑ k ∈ Finset.range (n+1), c k := by
  by_cases h : n+1 ≤ 3
  · rw [Finset.sum_eq_zero (fun m hm => hz m ((Finset.mem_range.mp hm).trans_le h))]
    exact Finset.sum_nonneg (fun k hk => hc k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
  have he : n+1 = 3 + (n+1-3) := by omega
  conv_lhs => rw [he,Finset.sum_range_add]
  have hz' : (∑ m ∈ Finset.range 3, r m) = 0 :=
    Finset.sum_eq_zero (fun m hm => hz m (Finset.mem_range.mp hm))
  rw [hz',zero_add]
  have hs : Finset.range (n+1-3) ⊆ Finset.range (n+1) :=
    Finset.range_mono (Nat.sub_le _ _)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs
    (fun k hk _ => hc k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))))
  apply Finset.sum_le_sum
  intro k hk
  rw [Nat.add_comm 3 k]
  have := Finset.mem_range.mp hk
  exact hr k (by omega)

end DeepSum

theorem deep_total {g : Scene} {a : Plan} (h : g.Assigned a) :
    (∑ i ∈ g.pieces, ∑ j ∈ g.pieces,
      (g.deepFee a true i j + g.deepFee a false i j)) ≤ 208 * ∑ i ∈ g.pieces, wt a i := by
  rw [g.sum_pieces,g.sum_pieces (wt a),Finset.mul_sum]
  refine DeepSum.shift g.n _ _ ?_ ?_ (DeepSum.row_bound h)
  · intro m hm
    apply Finset.sum_eq_zero
    intro u _
    apply Finset.sum_eq_zero
    intro j _
    have hn : ¬ j.1 + 3 ≤ m := by omega
    simp [deepFee,hn]
  · intro k hk
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg (h.basic k hk).nn)

end G76.MS.Scene

/- Each intersecting compatible pair is paid for in at least one orientation. -/
namespace G76.MS.Scene
open scoped Classical

noncomputable def fee (g : Scene) (a : Plan) (i j : Chunk) : ℝ :=
  g.cornerFee a i j + g.sameFee a i j + (g.deepFee a true i j + g.deepFee a false i j)

private def covered (g : Scene) (i j : Chunk) : Prop :=
  (j.1 ≤ i.1 ∧ g.close i.1 j.2.1 i.2.1 ∧ g.marked i.2.1 j.2.1) ∨
  (i.1 = j.1 ∧ g.wide j.1 (sign j.2.2) i.2 j.2.1) ∨
  (j.1 + 3 ≤ i.1 ∧ g.band i.1 true i.2 j.2.1) ∨
  (j.1 + 3 ≤ i.1 ∧ g.band i.1 false i.2 j.2.1)

variable {g : Scene} {a : Plan} {i j : Chunk}

private theorem level_le {k l : ℕ} (h : scale k ≤ scale l) : k ≤ l :=
  (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

private theorem cover_diff (v : g.Valid) (hi : i ∈ g.pieces) (hj : j ∈ g.pieces)
    (h : ¬Disjoint (Set.Icc i.2.1.1 i.2.1.2) (Set.Icc j.2.1.1 j.2.1.2))
    (hw : 8 * sizeOfPart j ≤ sizeOfPart i)
    (hb : inBand (dirOf i) (g.labOf i) (g.labOf j) (sizeOfPart i)) : g.covered i j := by
  have hk : j.1 + 3 ≤ i.1 := level_le (by rw [scale_step]; exact hw)
  rcases v.class_diff (k := i.1) (g.mem_pieces.mp hi).2
      (g.mem_pool.mp (g.mem_pieces.mp hj).2) h hb with hm|hp|hm
  · have hn : g.close i.1 i.2.1 j.2.1 := toward_close (band_towards hb)
    exact .inl ⟨(Nat.le_add_right j.1 3).trans hk,⟨hn.2,hn.1⟩,hm⟩
  · exact .inr (.inr (.inl ⟨hk,hp⟩))
  · exact .inr (.inr (.inr ⟨hk,hm⟩))

private theorem cover_pair (v : g.Valid) (hi : i ∈ g.pieces) (hj : j ∈ g.pieces)
    (h : ¬Disjoint (Set.Icc i.2.1.1 i.2.1.2) (Set.Icc j.2.1.1 j.2.1.2))
    (hf : g.fits i j) : g.covered i j ∨ g.covered j i := by
  obtain ⟨hs,_,he|hl|hr⟩ := hf
  · obtain ⟨hw,hx,hy⟩ := he
    have eq : i.1 = j.1 := le_antisymm (level_le hw.le) (level_le hw.ge)
    have hc : g.close i.1 i.2.1 j.2.1 := ⟨hx,hy⟩
    rcases v.class_equal (g.mem_pieces.mp hi).2 (g.mem_pieces.mp hj).2 h hs hc with hm|hm|ha|ha
    · exact .inl (.inl ⟨eq.ge,⟨hc.2,hc.1⟩,hm⟩)
    · exact .inr (.inl ⟨eq.le,eq ▸ hc,hm⟩)
    · exact .inl (.inr (.inl ⟨eq,eq ▸ ha⟩))
    · exact .inr (.inr (.inl ⟨eq.symm,ha⟩))
  · exact .inl (cover_diff v hi hj h hl.1 hl.2)
  · exact .inr (cover_diff v hj hi (fun hd => h hd.symm) hr.1 hr.2)

private theorem fees_nn (h : g.Assigned a) (hi : i ∈ g.pieces) (hj : j ∈ g.pieces) :
    0 ≤ g.cornerFee a i j ∧ 0 ≤ g.sameFee a i j ∧ ∀ d, 0 ≤ g.deepFee a d i j := by
  have hn := mul_nonneg (wt_nn h hi) (wt_nn h hj)
  refine ⟨?_,?_,fun d => ?_⟩
  · unfold cornerFee
    split
    · exact div_nonneg hn (width_pos _).le
    · exact le_rfl
  · unfold sameFee
    split
    · exact div_nonneg hn (width_pos _).le
    · exact le_rfl
  · unfold deepFee
    split
    · exact div_nonneg hn (width_pos _).le
    · exact le_rfl

theorem fee_nn (h : g.Assigned a) (hi : i ∈ g.pieces) (hj : j ∈ g.pieces) :
    0 ≤ g.fee a i j := by
  obtain ⟨hc,hs,hd⟩ := fees_nn h hi hj
  exact add_nonneg (add_nonneg hc hs) (add_nonneg (hd true) (hd false))

private theorem pay_covered (h : g.Assigned a) (hi : i ∈ g.pieces) (hj : j ∈ g.pieces)
    (hc : g.covered i j) :
    wt a i * wt a j / (max (sizeOfPart i) (sizeOfPart j) : ℕ) ≤ g.fee a i j := by
  have hn := mul_nonneg (wt_nn h hi) (wt_nn h hj)
  have li : wt a i * wt a j / (max (sizeOfPart i) (sizeOfPart j) : ℕ) ≤
      wt a i * wt a j / width i.1 :=
    div_le_div_of_nonneg_left hn (width_pos _) (Nat.cast_le.mpr (le_max_left _ _))
  have lj : wt a i * wt a j / (max (sizeOfPart i) (sizeOfPart j) : ℕ) ≤
      wt a i * wt a j / width j.1 :=
    div_le_div_of_nonneg_left hn (width_pos _) (Nat.cast_le.mpr (le_max_right _ _))
  obtain ⟨hnc,hns,hnd⟩ := fees_nn h hi hj
  have left := add_nonneg hnc hns
  have right := add_nonneg (hnd true) (hnd false)
  unfold fee
  rcases hc with hm|hs|hd|hd
  · refine le_add_of_le_of_nonneg (le_add_of_le_of_nonneg ?_ hns) right
    rw [cornerFee,if_pos hm]
    exact li
  · refine le_add_of_le_of_nonneg (le_add_of_nonneg_of_le hnc ?_) right
    rw [sameFee,if_pos hs]
    exact lj
  · refine le_add_of_nonneg_of_le left (le_add_of_le_of_nonneg ?_ (hnd false))
    rw [deepFee,if_pos hd]
    exact li
  · refine le_add_of_nonneg_of_le left (le_add_of_nonneg_of_le (hnd true) ?_)
    rw [deepFee,if_pos hd]
    exact li

theorem charge_le {g : Scene} {a : Plan} (v : g.Valid) (h : g.Assigned a)
    {i j : Chunk} (hi : i ∈ g.pieces) (hj : j ∈ g.pieces) :
    g.charge a i j ≤ g.fee a i j + g.fee a j i := by
  unfold charge pairCharge
  split
  · next hp =>
    rcases cover_pair v hi hj hp.1 hp.2 with hf|hf
    · exact le_add_of_le_of_nonneg (pay_covered h hi hj hf) (fee_nn h hj hi)
    · rw [mul_comm (wt a i),max_comm]
      exact le_add_of_nonneg_of_le (fee_nn h hi hj) (pay_covered h hj hi hf)
  · exact add_nonneg (fee_nn h hi hj) (fee_nn h hj hi)

end G76.MS.Scene

namespace G76.MS.Scene
open scoped Classical
noncomputable section

variable {g : Scene} {a : Plan}

theorem rect_mem {i : Chunk} (hi : i ∈ g.pieces) : boxOf i ∈ g.F :=
  g.mem_pool.mp (g.mem_pieces.mp hi).2

theorem wt_fiber (h : g.Assigned a) (R : Rect) (hr : R ∈ g.F) :
    fiberMass g.pieces boxOf (wt a) R = 1 := by
  have he := LevelSum.mass_on h {R} (Finset.singleton_subset_iff.mpr hr)
  unfold fiberMass
  rw [Finset.sum_filter]
  rw [Finset.card_singleton,Nat.cast_one] at he
  refine Eq.trans ?_ he
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j.2.1 = R <;> simp [boxOf,h]

theorem wt_sum (h : g.Assigned a) : (∑ i ∈ g.pieces, wt a i) = (g.F.card : ℝ) := by
  refine Eq.trans ?_ (LevelSum.mass_on h g.F (Finset.Subset.refl _))
  exact Finset.sum_congr rfl (fun _ hi => (if_pos (rect_mem hi)).symm)

theorem fee_total (v : g.Valid) (h : g.Assigned a) :
    (∑ i ∈ g.pieces, ∑ j ∈ g.pieces, g.fee a i j) ≤ 504 * (g.F.card : ℝ) := by
  have h₁ := corner_total h v.marked_count
  have h₂ := same_total h
  have h₃ := deep_total h
  rw [wt_sum h] at h₁ h₂ h₃
  simp only [fee,Finset.sum_add_distrib] at h₃ ⊢
  exact (add_le_add (add_le_add h₁ h₂) h₃).trans_eq (by ring)

/-- Both orientations together cover the full ordered sum, including all
contributions from a rectangle to itself. -/
theorem charge_total (v : g.Valid) (h : g.Assigned a) :
    (∑ i ∈ g.pieces, ∑ j ∈ g.pieces, g.charge a i j) ≤ 1008 * (g.F.card : ℝ) := by
  calc
    _ ≤ ∑ i ∈ g.pieces, ∑ j ∈ g.pieces, (g.fee a i j + g.fee a j i) :=
      Finset.sum_le_sum (fun _ hi => Finset.sum_le_sum (fun _ hj => charge_le v h hi hj))
    _ = (∑ i ∈ g.pieces, ∑ j ∈ g.pieces, g.fee a i j) +
        (∑ i ∈ g.pieces, ∑ j ∈ g.pieces, g.fee a i j) := by
      simp only [Finset.sum_add_distrib]
      exact congrArg (fun r => (∑ i ∈ g.pieces, ∑ j ∈ g.pieces, g.fee a i j) + r)
        Finset.sum_comm
    _ ≤ _ := by linarith [fee_total v h]

theorem gap {i j : Chunk} (hr : resOf i = resOf j) :
    sizeOfPart i = sizeOfPart j ∨ 8*sizeOfPart j ≤ sizeOfPart i ∨
      8*sizeOfPart i ≤ sizeOfPart j := by
  unfold resOf at hr
  unfold sizeOfPart
  rw [← scale_step,← scale_step]
  have hm : Monotone scale := fun _ _ huv => Nat.pow_le_pow_right (by decide : 0 < 2) huv
  rcases (show i.1 = j.1 ∨ j.1+3 ≤ i.1 ∨ i.1+3 ≤ j.1 by omega) with he|hl|hr
  · exact .inl (congrArg scale he)
  · exact .inr (.inl (hm hl))
  · exact .inr (.inr (hm hr))

end
end G76.MS.Scene

namespace G76.MS
open scoped Classical

namespace Reindex

variable {ι : Type} (P : Finset ι)

/-- Only the elements of P need distinct codes. -/
noncomputable def code (i : ι) : ℕ :=
  if h : i ∈ P then (Fintype.equivFin ↥P ⟨i,h⟩).val else 0

theorem inject : Set.InjOn (code P) (P : Set ι) := by
  intro i hi j hj he
  have hi' : i ∈ P := hi
  have hj' : j ∈ P := hj
  simp only [code,dif_pos hi',dif_pos hj'] at he
  exact congrArg Subtype.val ((Fintype.equivFin ↥P).injective (Fin.ext he))

/-- Outside the range, use a default in the target type. This works even
for an empty index type. -/
noncomputable def copy {α : Type} [Inhabited α] (f : ι → α) (n : ℕ) : α :=
  if h : n < Fintype.card ↥P then f ((Fintype.equivFin ↥P).symm ⟨n,h⟩).val else default

theorem recover {α : Type} [Inhabited α] (f : ι → α) {i : ι} (hi : i ∈ P) :
    copy P f (code P i) = f i := by
  rw [code,dif_pos hi,copy,dif_pos ((Fintype.equivFin ↥P) ⟨i,hi⟩).isLt]
  simp

theorem transfer {α : Type} [Inhabited α] (f : ι → α) (p : α → Prop)
    (h : ∀ i ∈ P, p (f i)) : ∀ n ∈ P.image (code P), p (copy P f n) := by
  intro n hn
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hn
  rw [recover P f hi]
  exact h i hi

end Reindex

open Reindex in
theorem number_parts {ι : Type} (P : Finset ι) (r : ι → Rect) (W : ι → ℕ)
    (a : ι → ℝ) (e : ι → Bool) (j l : ι → ℕ) (F : Finset Rect) (D : ℕ)
    (hr : ∀ i ∈ P, r i ∈ F) (hw : ∀ i ∈ P, 0 < W i)
    (hfit : ∀ i ∈ P, 4 * W i ≤ D) (ha : ∀ i ∈ P, 0 ≤ a i)
    (hj : ∀ i ∈ P, j i < 3) (hl : ∀ i ∈ P, l i < D)
    (hm : ∀ R ∈ F, fiberMass P r a R = 1)
    (hgap : ∀ i ∈ P, ∀ k ∈ P, j i = j k → W i = W k ∨ 8*W k ≤ W i ∨ 8*W i ≤ W k)
    (hc : (∑ i ∈ P, ∑ k ∈ P, pairCharge r W a (compatible e j l W) i k) ≤ 1009 * F.card) :
    ∃ (P : Finset ℕ) (r : ℕ → Rect) (W : ℕ → ℕ) (a : ℕ → ℝ)
      (e : ℕ → Bool) (j l : ℕ → ℕ),
      (∀ i ∈ P, r i ∈ F) ∧ (∀ i ∈ P, 0 < W i) ∧
      (∀ i ∈ P, 4 * W i ≤ D) ∧ (∀ i ∈ P, 0 ≤ a i) ∧
      (∀ i ∈ P, j i < 3) ∧ (∀ i ∈ P, l i < D) ∧
      (∀ R ∈ F, fiberMass P r a R = 1) ∧
      (∀ i ∈ P, ∀ k ∈ P, j i = j k → W i = W k ∨ 8*W k ≤ W i ∨ 8*W i ≤ W k) ∧
      (∑ i ∈ P, ∑ k ∈ P, pairCharge r W a (compatible e j l W) i k) ≤ 1009 * F.card := by
  refine ⟨P.image (code P),copy P r,copy P W,copy P a,copy P e,copy P j,copy P l,
    transfer P r (· ∈ F) hr,transfer P W (0 < ·) hw,transfer P W (4 * · ≤ D) hfit,
    transfer P a (0 ≤ ·) ha,transfer P j (· < 3) hj,transfer P l (· < D) hl,?_,?_,?_⟩
  · intro R hR
    rw [← hm R hR,fiberMass,fiberMass,Finset.sum_filter,Finset.sum_filter,
      Finset.sum_image (inject P)]
    apply Finset.sum_congr rfl
    intro i hi
    rw [recover P r hi,recover P a hi]
  · intro n hn m hm'
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hm'
    rw [recover P j hi,recover P j hk,recover P W hi,recover P W hk]
    exact hgap i hi k hk
  · refine le_trans (le_of_eq ?_) hc
    rw [Finset.sum_image (inject P)]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_image (inject P)]
    apply Finset.sum_congr rfl
    intro k hk
    simp only [pairCharge,compatible,recover P _ hi,recover P _ hk]
    split
    · next h => exact (if_pos h).symm
    · next h => exact (if_neg h).symm

end G76.MS

/- ## 9. Finishing the weak net bound -/

/- The geometric premise, proved for all finite families, and its consequences. -/
namespace G76
open MS
open scoped Finset

theorem portion_estimate : PortionEstimate := by
  intro F D hd hx hy ha hD
  obtain ⟨g,hf,he,v⟩ := scene_exists F D hd hx hy ha hD
  subst F D
  obtain ⟨a,h⟩ := assign g v (Scene.step v)
  apply number_parts g.pieces boxOf sizeOfPart (wt a) dirOf resOf g.labOf g.F g.D
    (fun _ hi => Scene.rect_mem hi) (fun i _ => Nat.two_pow_pos i.1) _
    (fun _ hi => Scene.wt_nn h hi) (fun i _ => Nat.mod_lt i.1 (by decide : 0 < 3))
    (fun _ hi => v.labels _ (Scene.rect_mem hi)) (Scene.wt_fiber h)
    (fun _ _ _ _ hh => Scene.gap hh)
  · exact (Scene.charge_total v h).trans (mul_le_mul_of_nonneg_right (by norm_num)
      (Nat.cast_nonneg g.F.card))
  · intro i hi
    have hk := (g.mem_pieces.mp hi).1
    exact le_trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide : 0 < 2) hk)) v.cap

end G76

theorem OMA.oma_root_green76_weak_net : type_of% @Green76.green_76.variants.weak_net := by
  exact G76.portions_to_weak_net G76.portion_estimate

-- Extracted for the integer-core step of reduction
-- `Green76.green_76.variants.weak_net.R1`; the vendored proof above is the
-- merged proof of `Green76.green_76.variants.weak_net` by @yizhizhangxiu.
theorem OMA.solution : OMA.R_Green76_green_76_variants_weak_net_R1.H2 := by
  refine ⟨80, ?_⟩
  intro k hk A
  obtain ⟨N, hN, hh⟩ := G76.portions_to_80 G76.portion_estimate k hk A
  refine ⟨N, ?_, hh⟩
  rwa [Nat.mul_comm]
