import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H2_R1
import Mathlib

/-! Regime 2 of the order-ten split (step H2 of the parent reduction).

A triangle-free host on nineteen vertices of maximum degree at most 7, whose
first eight vertices are independent and which has no independent nine-set,
admits the order-ten embedding.  Two vertices outside the eight-set are placed
using their neighbourhoods in it; when no small union is available, the graph
outside the eight-set is a matching and the remaining labels are matched up.

The argument follows the structure of the public proof of the parent step
`...H3.R1.H2.R1.H1` (pull request #181078, author xor2k), whose lemma
`fits_of_indep_eight` applies verbatim here: `{0..7}` is an independent eight-set
and there is no independent nine-set. -/

namespace Erdos1182ParentH2

open SimpleGraph Finset
open scoped Classical

private def hole (i j : Fin 10) : Bool :=
  (618970019714747783169716278 : ℕ).testBit ((min i j).val * 10 + (max i j).val)

private theorem hole_comm (i j : Fin 10) : hole i j = hole j i := by
  simp only [hole, min_comm i j, max_comm i j]

private def Fits (C : SimpleGraph (Fin 19)) : Prop :=
  ∃ f : Fin 10 ↪ Fin 19, ∀ i j, i < j →
    (618970019714747783169716278 : ℕ).testBit (i.val * 10 + j.val) = false →
    ¬ C.Adj (f i) (f j)

private theorem fits_of_labels (C : SimpleGraph (Fin 19)) {S : Finset (Fin 19)}
    (label : S ≃ Fin 10) (hlabel : ∀ a b : S, C.Adj a b → hole (label a) (label b) = true) :
    Fits C := by
  refine ⟨label.symm.toEmbedding.trans (Function.Embedding.subtype _), ?_⟩
  intro i j hij hbit hadj
  have h := hlabel (label.symm i) (label.symm j) hadj
  simp only [Equiv.apply_symm_apply, hole, min_eq_left hij.le, max_eq_right hij.le, hbit] at h
  cases h

/-- Assign the specified classes to disjoint sets of labels, then label the leftover vertices. -/
private theorem label_classes {S : Finset (Fin 19)} (hS : S.card = 10)
    {k : ℕ} (classes : Fin k → Finset (Fin 19)) (slots : Fin k → Finset (Fin 10))
    (hc : Pairwise fun i j => Disjoint (classes i) (classes j))
    (hs : Pairwise fun i j => Disjoint (slots i) (slots j))
    (hcap : ∀ i, (classes i).card ≤ (slots i).card) :
    ∃ label : S ≃ Fin 10, ∀ (i : Fin k) (v : S), v.val ∈ classes i → label v ∈ slots i := by
  classical
  have hex (i : Fin k) : Nonempty (classes i ↪ slots i) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hcap i)
  let put (i : Fin k) : classes i ↪ slots i := Classical.choice (hex i)
  let touched : Set S := {v | ∃ i, v.val ∈ classes i}
  let assign (v : S) : Fin 10 :=
    if h : v ∈ touched then (put h.choose ⟨v.val, h.choose_spec⟩).val else 0
  have hpartial (i : Fin k) (v : S) (hv : v.val ∈ classes i) : assign v ∈ slots i := by
    have h : v ∈ touched := ⟨i, hv⟩
    have he : h.choose = i := by
      by_contra hn
      exact Finset.disjoint_left.mp (hc hn) h.choose_spec hv
    simp only [assign, dif_pos h]
    exact he ▸ (put h.choose ⟨v.val, h.choose_spec⟩).property
  have hput {i j : Fin k} {a : classes i} {b : classes j} (h : i = j)
      (hab : (put i a).val = (put j b).val) : a.val = b.val := by
    subst j
    exact congrArg Subtype.val ((put i).injective (Subtype.ext hab))
  have hinj : touched.InjOn assign := by
    intro a ha b hb hab
    have he : ha.choose = hb.choose := by
      by_contra hn
      exact Finset.disjoint_left.mp (hs hn)
        (hpartial ha.choose a ha.choose_spec) (hab ▸ hpartial hb.choose b hb.choose_spec)
    simp only [assign, dif_pos ha, dif_pos hb] at hab
    exact Subtype.ext (hput he hab)
  have hcard : Fintype.card S = (univ : Finset (Fin 10)).card := by simp [hS]
  obtain ⟨e, he⟩ := Set.MapsTo.exists_equiv_extend_of_card_eq (f := assign) hcard
    (fun _ _ => Finset.mem_univ _) hinj
  refine ⟨e.trans ⟨Subtype.val, fun i => ⟨i, Finset.mem_univ _⟩, fun _ => rfl, fun _ => rfl⟩, ?_⟩
  intro i v hv
  change (e v).val ∈ slots i
  rw [he v ⟨i, hv⟩]
  exact hpartial i v hv

private def pairSlots (p q : Fin 10) (L R B : Finset (Fin 10)) : Fin 5 → Finset (Fin 10) :=
  ![{p}, {q}, L, R, B]

private def validPairSlots (p q : Fin 10) (L R B : Finset (Fin 10)) : Prop :=
  (∀ i j, i ≠ j → Disjoint (pairSlots p q L R B i) (pairSlots p q L R B j)) ∧
  (∀ i ∈ L, hole p i = true) ∧ (∀ i ∈ R, hole q i = true) ∧
  (∀ i ∈ B, hole p i = true ∧ hole q i = true)

/-- Place two vertices and reserve disjoint labels for their private and common neighbors. -/
private theorem fits_pair (C : SimpleGraph (Fin 19)) {A : Finset (Fin 19)} (hA : A.card = 8)
    (hInd : C.IsIndepSet (A : Set (Fin 19))) {x y : Fin 19}
    (hx : x ∉ A) (hy : y ∉ A) (hxy : x ≠ y)
    (X Y : Finset (Fin 19)) (hX : X ⊆ A) (hY : Y ⊆ A)
    (hNX : ∀ z ∈ A, C.Adj x z → z ∈ X) (hNY : ∀ z ∈ A, C.Adj y z → z ∈ Y)
    (p q : Fin 10) (L R B : Finset (Fin 10)) (hslots : validPairSlots p q L R B)
    (hleft : (X \ Y).card ≤ L.card) (hright : (Y \ X).card ≤ R.card)
    (hboth : (X ∩ Y).card ≤ B.card) (hcenters : C.Adj x y → hole p q = true) : Fits C := by
  let S := insert x (insert y A)
  let classes : Fin 5 → Finset (Fin 19) := ![{x}, {y}, X \ Y, Y \ X, X ∩ Y]
  have hS : S.card = 10 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hy, hA]
    simp [hxy, hx]
  have hdis : Pairwise (fun i j => Disjoint (classes i) (classes j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [classes, Finset.disjoint_left] <;> grind
  have hcap (i : Fin 5) : (classes i).card ≤ (pairSlots p q L R B i).card := by
    fin_cases i <;> simp [classes, pairSlots, hleft, hright, hboth]
  obtain ⟨label, hl⟩ := label_classes hS classes (pairSlots p q L R B) hdis hslots.1 hcap
  have hlx (v : S) (hv : v.val = x) : label v = p := by
    simpa [classes, pairSlots] using hl 0 v (by simp [classes, hv])
  have hly (v : S) (hv : v.val = y) : label v = q := by
    simpa [classes, pairSlots] using hl 1 v (by simp [classes, hv])
  have hlX (v : S) (hv : v.val ∈ X) : hole p (label v) = true := by
    by_cases h : v.val ∈ Y
    · exact (hslots.2.2.2 _ (hl 4 v (by simp [classes, hv, h]))).1
    · exact hslots.2.1 _ (hl 2 v (by simp [classes, hv, h]))
  have hlY (v : S) (hv : v.val ∈ Y) : hole q (label v) = true := by
    by_cases h : v.val ∈ X
    · exact (hslots.2.2.2 _ (hl 4 v (by simp [classes, hv, h]))).2
    · exact hslots.2.2.1 _ (hl 3 v (by simp [classes, hv, h]))
  apply fits_of_labels C label
  intro a b hab
  have ha : a.val = x ∨ a.val = y ∨ a.val ∈ A := by simpa only [S, Finset.mem_insert] using a.property
  have hb : b.val = x ∨ b.val = y ∨ b.val ∈ A := by simpa only [S, Finset.mem_insert] using b.property
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb
  · rw [ha, hb] at hab
    exact (C.loopless.irrefl x hab).elim
  · rw [hlx a ha, hly b hb]
    exact hcenters (ha ▸ hb ▸ hab)
  · rw [hlx a ha]
    exact hlX b (hNX _ hb (ha ▸ hab))
  · rw [hly a ha, hlx b hb, hole_comm]
    exact hcenters (hb ▸ ha ▸ hab.symm)
  · rw [ha, hb] at hab
    exact (C.loopless.irrefl y hab).elim
  · rw [hly a ha]
    exact hlY b (hNY _ hb (ha ▸ hab))
  · rw [hlx b hb, hole_comm]
    exact hlX a (hNX _ ha (hb ▸ hab.symm))
  · rw [hly b hb, hole_comm]
    exact hlY a (hNY _ ha (hb ▸ hab.symm))
  · exact (hInd ha hb hab.ne hab).elim

private noncomputable def contacts (C : SimpleGraph (Fin 19)) (A : Finset (Fin 19))
    (x : Fin 19) : Finset (Fin 19) := A.filter (C.Adj x)

private theorem mem_contacts {C : SimpleGraph (Fin 19)} {A : Finset (Fin 19)} {x z : Fin 19} :
    z ∈ contacts C A x ↔ z ∈ A ∧ C.Adj x z := Finset.mem_filter

private theorem contacts_subset (C : SimpleGraph (Fin 19)) (A : Finset (Fin 19)) (x : Fin 19) :
    contacts C A x ⊆ A := Finset.filter_subset _ _

private theorem disjoint_contacts {C : SimpleGraph (Fin 19)} (ht : C.CliqueFree 3)
    (A : Finset (Fin 19)) {x y : Fin 19} (h : C.Adj x y) :
    Disjoint (contacts C A x) (contacts C A y) := by
  refine Finset.disjoint_left.mpr fun z hx hy => ?_
  exact C.isIndepSet_neighborSet_of_triangleFree ht z
    (mem_contacts.mp hx).2.symm (mem_contacts.mp hy).2.symm h.ne h

/-- The nonadjacent labels 0 and 3 have four common slots. -/
private theorem fits_of_small_union {C : SimpleGraph (Fin 19)} {A : Finset (Fin 19)}
    (hA : A.card = 8) (hInd : C.IsIndepSet (A : Set (Fin 19))) {x y : Fin 19}
    (hx : x ∉ A) (hy : y ∉ A) (hxy : x ≠ y) (hn : ¬ C.Adj x y)
    (hu : (contacts C A x ∪ contacts C A y).card ≤ 4) : Fits C := by
  let U := contacts C A x ∪ contacts C A y
  have hU : U ⊆ A := Finset.union_subset (contacts_subset C A x) (contacts_subset C A y)
  exact fits_pair C hA hInd hx hy hxy U U hU hU
    (fun z hz h => Finset.mem_union_left _ (mem_contacts.mpr ⟨hz, h⟩))
    (fun z hz h => Finset.mem_union_right _ (mem_contacts.mpr ⟨hz, h⟩))
    0 3 ∅ ∅ {1, 2, 4, 5} (by unfold validPairSlots; decide)
    (by simp) (by simp) (by simpa using hu) (fun h => (hn h).elim)

/-- Labels 5 and 3 accommodate disjoint neighborhoods of sizes two and three. -/
private theorem fits_of_disjoint_small {C : SimpleGraph (Fin 19)} {A : Finset (Fin 19)}
    (hA : A.card = 8) (hInd : C.IsIndepSet (A : Set (Fin 19))) {x y : Fin 19}
    (hx : x ∉ A) (hy : y ∉ A) (hxy : x ≠ y)
    (hdis : Disjoint (contacts C A x) (contacts C A y))
    (hleft : (contacts C A x).card ≤ 2) (hright : (contacts C A y).card ≤ 3) : Fits C := by
  refine fits_pair C hA hInd hx hy hxy _ _ (contacts_subset C A x) (contacts_subset C A y)
    (fun z hz h => mem_contacts.mpr ⟨hz, h⟩) (fun z hz h => mem_contacts.mpr ⟨hz, h⟩)
    5 3 {0, 6} {1, 2, 4} ∅ (by unfold validPairSlots; decide) ?_ ?_ ?_ (fun _ => by decide)
  · exact (Finset.card_le_card Finset.sdiff_subset).trans hleft
  · exact (Finset.card_le_card Finset.sdiff_subset).trans hright
  · simp [Finset.disjoint_iff_inter_eq_empty.mp hdis]

/-- Labels 5 and 2 accommodate intersecting neighborhoods with a union of size five. -/
private theorem fits_of_intersecting_small {C : SimpleGraph (Fin 19)} {A : Finset (Fin 19)}
    (ht : C.CliqueFree 3) (hA : A.card = 8) (hInd : C.IsIndepSet (A : Set (Fin 19)))
    {x y : Fin 19} (hx : x ∉ A) (hy : y ∉ A) (hxy : x ≠ y)
    (hleft : (contacts C A x).card ≤ 3) (hright : (contacts C A y).card ≤ 4)
    (hinter : 0 < (contacts C A x ∩ contacts C A y).card)
    (hunion : (contacts C A x ∪ contacts C A y).card ≤ 5) : Fits C := by
  let X := contacts C A x
  let Y := contacts C A y
  have hn : ¬ C.Adj x y := by
    intro h
    have he := Finset.disjoint_iff_inter_eq_empty.mp (disjoint_contacts ht A h)
    simp [he] at hinter
  by_cases hu : (X ∪ Y).card ≤ 4
  · exact fits_of_small_union hA hInd hx hy hxy hn hu
  have hsum := Finset.card_union_add_card_inter X Y
  have hxsum := Finset.card_sdiff_add_card_inter X Y
  have hysum := Finset.card_sdiff_add_card_inter Y X
  rw [Finset.inter_comm Y X] at hysum
  change X.card ≤ 3 at hleft
  change Y.card ≤ 4 at hright
  change 0 < (X ∩ Y).card at hinter
  change (X ∪ Y).card ≤ 5 at hunion
  have place := fits_pair C hA hInd hx hy hxy X Y (contacts_subset C A x) (contacts_subset C A y)
    (fun z hz h => mem_contacts.mpr ⟨hz, h⟩) (fun z hz h => mem_contacts.mpr ⟨hz, h⟩) 5 2
  by_cases hb : 2 ≤ (X ∩ Y).card
  · refine place {6} {1, 7} {0, 3} (by unfold validPairSlots; decide) ?_ ?_ ?_ (fun h => (hn h).elim)
    · change (X \ Y).card ≤ 1
      omega
    · change (Y \ X).card ≤ 2
      omega
    · change (X ∩ Y).card ≤ 2
      omega
  by_cases hx2 : X.card ≤ 2
  · refine place {6} {1, 3, 7} {0} (by unfold validPairSlots; decide) ?_ ?_ ?_ (fun h => (hn h).elim)
    · change (X \ Y).card ≤ 1
      omega
    · change (Y \ X).card ≤ 3
      omega
    · change (X ∩ Y).card ≤ 1
      omega
  · refine place {3, 6} {1, 7} {0} (by unfold validPairSlots; decide) ?_ ?_ ?_ (fun h => (hn h).elim)
    · change (X \ Y).card ≤ 2
      omega
    · change (Y \ X).card ≤ 2
      omega
    · change (X ∩ Y).card ≤ 1
      omega

/-- Partition an even vertex set of maximum degree at most one into pairs containing every edge. -/
private theorem pair_matching (C : SimpleGraph (Fin 19)) (n : ℕ) (U : Finset (Fin 19))
    (hU : U.card = 2 * n)
    (hdeg : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, C.Adj x y → C.Adj x z → y = z) :
    ∃ f : Fin n × Bool ↪ Fin 19, (∀ a, f a ∈ U) ∧
      ∀ a b, C.Adj (f a) (f b) → a.1 = b.1 := by
  induction n generalizing U with
  | zero =>
    exact ⟨⟨fun a => a.1.elim0, fun {a} => a.1.elim0⟩, fun a => a.1.elim0, fun a => a.1.elim0⟩
  | succ n ih =>
    obtain ⟨x, hx, y, hy, hxy, hisol⟩ : ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧
        ∀ z ∈ (U.erase x).erase y, ¬ C.Adj x z ∧ ¬ C.Adj y z := by
      by_cases h : ∃ x ∈ U, ∃ y ∈ U, C.Adj x y
      · obtain ⟨x, hx, y, hy, hxy⟩ := h
        refine ⟨x, hx, y, hy, hxy.ne, fun z hz => ?_⟩
        have hzU := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
        exact ⟨fun h => (Finset.ne_of_mem_erase hz) (hdeg x hx y hy z hzU hxy h).symm,
          fun h => (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hz))
            (hdeg y hy x hx z hzU hxy.symm h).symm⟩
      · push Not at h
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
        have hxcard := Finset.card_erase_add_one hx
        obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (U.erase x).card)
        refine ⟨x, hx, y, Finset.mem_of_mem_erase hy, (Finset.ne_of_mem_erase hy).symm, ?_⟩
        intro z hz
        have hzU := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
        exact ⟨h x hx z hzU, h y (Finset.mem_of_mem_erase hy) z hzU⟩
    let V := (U.erase x).erase y
    have hVU : V ⊆ U := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have hxV : x ∉ V := fun h => (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase h)) rfl
    have hyV : y ∉ V := Finset.notMem_erase _ _
    have hV : V.card = 2 * n := by
      have hxcard := Finset.card_erase_add_one hx
      have hycard := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hxy.symm, hy⟩)
      change ((U.erase x).erase y).card = 2 * n
      omega
    obtain ⟨f, hf, he⟩ := ih V hV fun a ha b hb c hc => hdeg a (hVU ha) b (hVU hb) c (hVU hc)
    let put (a : Fin (n + 1) × Bool) : Fin 19 :=
      Fin.cases (if a.2 then y else x) (fun i => f (i, a.2)) a.1
    have hinj : Function.Injective put := by
      rintro ⟨i, b⟩ ⟨j, c⟩ hij
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [put, Fin.cases_zero,
        Fin.cases_succ] at hij ⊢
      · cases b <;> cases c <;> simp_all
      · cases b <;> simp at hij
        · exact (hxV (hij.symm ▸ hf _)).elim
        · exact (hyV (hij.symm ▸ hf _)).elim
      · cases c <;> simp at hij
        · exact (hxV (hij ▸ hf _)).elim
        · exact (hyV (hij ▸ hf _)).elim
      · exact congrArg (fun a : Fin n × Bool => (a.1.succ, a.2)) (f.injective hij)
    refine ⟨⟨put, hinj⟩, ?_, ?_⟩
    · rintro ⟨i, b⟩
      change put (i, b) ∈ U
      cases i using Fin.cases <;> simp only [put, Fin.cases_zero, Fin.cases_succ]
      · cases b <;> assumption
      · exact hVU (hf _)
    · rintro ⟨i, b⟩ ⟨j, c⟩
      change C.Adj (put (i, b)) (put (j, c)) → i = j
      intro hij
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [put, Fin.cases_zero,
        Fin.cases_succ] at hij ⊢
      · cases b
        · exact ((hisol _ (hf _)).1 hij).elim
        · exact ((hisol _ (hf _)).2 hij).elim
      · cases c
        · exact ((hisol _ (hf _)).1 hij.symm).elim
        · exact ((hisol _ (hf _)).2 hij.symm).elim
      · exact congrArg Fin.succ (he _ _ hij)

private def matchingLabels : Fin 10 → Fin 5 × Bool :=
  ![(0, false), (1, false), (2, false), (1, true), (0, true),
    (3, false), (3, true), (2, true), (4, false), (4, true)]

private theorem fits_of_matching (C : SimpleGraph (Fin 19)) (U : Finset (Fin 19))
    (hU : 10 ≤ U.card)
    (hdeg : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, C.Adj x y → C.Adj x z → y = z) : Fits C := by
  obtain ⟨V, hVU, hV⟩ := Finset.exists_subset_card_eq hU
  obtain ⟨f, _, hf⟩ := pair_matching C 5 V hV
    (fun x hx y hy z hz => hdeg x (hVU hx) y (hVU hy) z (hVU hz))
  have hinj : ∀ i j, matchingLabels i = matchingLabels j → i = j := by decide
  have hbit : ∀ i j, i < j → (matchingLabels i).1 = (matchingLabels j).1 →
      hole i j = true := by decide
  refine ⟨(⟨matchingLabels, fun {_ _} h => hinj _ _ h⟩ : Fin 10 ↪ Fin 5 × Bool).trans f, ?_⟩
  intro i j hij hfalse hadj
  have h := hbit i j hij (hf _ _ hadj)
  simp only [hole, min_eq_left hij.le, max_eq_right hij.le, hfalse] at h
  cases h

private theorem fits_of_indep_eight (C : SimpleGraph (Fin 19)) (ht : C.CliqueFree 3)
    (A : Finset (Fin 19)) (hA : A.card = 8) (hind : C.IsIndepSet (A : Set (Fin 19)))
    (hnine : ∀ I : Finset (Fin 19), I.card = 9 → ¬ C.IsIndepSet (I : Set (Fin 19))) : Fits C := by
  let N := contacts C A
  let U := Aᶜ
  have hU : U.card = 11 := by rw [Finset.card_compl, Fintype.card_fin, hA]
  have sub (x : Fin 19) : N x ⊆ A := contacts_subset C A x
  have edge (S : Finset (Fin 19)) (hS : 9 ≤ S.card) : ∃ x ∈ S, ∃ y ∈ S, C.Adj x y := by
    obtain ⟨I, hIS, hI⟩ := Finset.exists_subset_card_eq hS
    by_contra! h
    exact hnine I hI fun x hx y hy _ => h x (hIS hx) y (hIS hy)
  have pos (x : Fin 19) (hx : x ∉ A) : 0 < (N x).card := by
    by_contra! h
    have hEmpty : N x = ∅ := Finset.card_eq_zero.mp (by omega)
    have hNot (y : Fin 19) (hy : y ∈ A) (hxy : C.Adj x y) : False := by
      have hm : y ∈ N x := mem_contacts.mpr ⟨hy, hxy⟩
      simp [hEmpty] at hm
    apply hnine (insert x A) (by rw [Finset.card_insert_of_notMem hx, hA])
    intro y hy z hz hne hadj
    change y ∈ insert x A at hy
    change z ∈ insert x A at hz
    rw [Finset.mem_insert] at hy hz
    rcases hy with rfl | hy <;> rcases hz with rfl | hz
    · exact hne rfl
    · exact hNot z hz hadj
    · exact hNot y hy hadj.symm
    · exact hind hy hz hne hadj
  by_contra hfail
  -- For these neighborhood sizes, a positive intersection requires a union of size at least six.
  have overlap {x y : Fin 19} (hx : x ∉ A) (hy : y ∉ A) (hxy : x ≠ y)
      (hx3 : (N x).card ≤ 3) (hy4 : (N y).card ≤ 4) :
      (N x ∩ N y).card ≤ (N x).card + (N y).card - 6 := by
    by_contra! h
    have hsum := Finset.card_union_add_card_inter (N x) (N y)
    apply hfail (fits_of_intersecting_small ht hA hind hx hy hxy hx3 hy4 ?_ ?_)
    · change 0 < (N x ∩ N y).card
      omega
    · change (N x ∪ N y).card ≤ 5
      omega
  have four_of_adj {y z : Fin 19} (hedge : C.Adj y z) (hy4 : 4 ≤ (N y).card)
      (hz4 : 4 ≤ (N z).card) : (N y).card = 4 ∧ (N z).card = 4 ∧ N y ∪ N z = A := by
    have hsub := Finset.union_subset (sub y) (sub z)
    have hle := Finset.card_le_card hsub
    have hsum := Finset.card_union_of_disjoint (disjoint_contacts ht A hedge)
    change (N y ∪ N z).card = (N y).card + (N z).card at hsum
    exact ⟨by omega, by omega, Finset.eq_of_subset_of_card_le hsub (by omega)⟩
  have split_contacts (x : Fin 19) {y z : Fin 19} (hedge : C.Adj y z) (hu : N y ∪ N z = A) :
      (N x ∩ N y).card + (N x ∩ N z).card = (N x).card := by
    have hdis : Disjoint (N x ∩ N y) (N x ∩ N z) :=
      (disjoint_contacts ht A hedge).mono Finset.inter_subset_right Finset.inter_subset_right
    rw [← Finset.card_union_of_disjoint hdis, ← Finset.inter_union_distrib_left, hu,
      Finset.inter_eq_left.mpr (sub x)]
  -- An outside vertex with at most two contacts would force every outside edge to meet it.
  have contacts_ge_three (x : Fin 19) (hx : x ∉ A) : 3 ≤ (N x).card := by
    by_contra! hsmall
    have large (y : Fin 19) (hy : y ∉ A) (hxy : x ≠ y) : 4 ≤ (N y).card := by
      by_contra! hy3
      by_cases hdis : Disjoint (N x) (N y)
      · apply hfail (fits_of_disjoint_small hA hind hx hy hxy hdis ?_ ?_)
        · change (N x).card ≤ 2
          omega
        · change (N y).card ≤ 3
          omega
      · have hI : 0 < (N x ∩ N y).card := by
          rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero] at hdis
          omega
        have hb := overlap hx hy hxy (by omega) (by omega)
        omega
    have hcard : 9 ≤ (U.erase x).card := by
      have hxU : x ∈ U := Finset.mem_compl.mpr hx
      rw [Finset.card_erase_of_mem hxU, hU]
      decide
    obtain ⟨y, hy, z, hz, hyz⟩ := edge (U.erase x) hcard
    have hxy := (Finset.ne_of_mem_erase hy).symm
    have hxz := (Finset.ne_of_mem_erase hz).symm
    have hyA := Finset.mem_compl.mp (Finset.mem_of_mem_erase hy)
    have hzA := Finset.mem_compl.mp (Finset.mem_of_mem_erase hz)
    obtain ⟨hy4, hz4, hu⟩ := four_of_adj hyz (large y hyA hxy) (large z hzA hxz)
    have hIy := overlap hx hyA hxy (by omega) hy4.le
    have hIz := overlap hx hzA hxz (by omega) hz4.le
    have hs := split_contacts x hyz hu
    have hp := pos x hx
    omega
  -- The three-contact neighborhoods are pairwise disjoint, so there are at most two.
  have contacts_ge_four (x : Fin 19) (hx : x ∉ A) : 4 ≤ (N x).card := by
    by_contra! hsmall
    have hx3 : (N x).card = 3 := by
      have := contacts_ge_three x hx
      omega
    let L := U.filter fun w => (N w).card = 3
    have lmem {w : Fin 19} (hw : w ∈ L) : w ∉ A ∧ (N w).card = 3 := by
      obtain ⟨hU, hc⟩ := Finset.mem_filter.mp hw
      exact ⟨Finset.mem_compl.mp hU, hc⟩
    have hL : L.card ≤ 2 := by
      have hdis : (L : Set (Fin 19)).PairwiseDisjoint N := by
        intro y hy z hz hyz
        obtain ⟨hyA, hy3⟩ := lmem hy
        obtain ⟨hzA, hz3⟩ := lmem hz
        have hI := overlap hyA hzA hyz hy3.le (by omega)
        change Disjoint (N y) (N z)
        rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
        omega
      have hsub : L.biUnion N ⊆ A := by
        intro y hy
        obtain ⟨z, _, hyz⟩ := Finset.mem_biUnion.mp hy
        exact sub z hyz
      have hc := Finset.card_le_card hsub
      rw [Finset.card_biUnion hdis, Finset.sum_congr rfl (fun w hw => (lmem hw).2)] at hc
      simp only [Finset.sum_const, nsmul_eq_mul] at hc
      change L.card * 3 ≤ A.card at hc
      omega
    have hcard : 9 ≤ (U \ L).card := by
      have hLU : L ⊆ U := Finset.filter_subset _ _
      rw [Finset.card_sdiff_of_subset hLU, hU]
      omega
    obtain ⟨y, hy, z, hz, hyz⟩ := edge (U \ L) hcard
    have outside {w : Fin 19} (hw : w ∈ U \ L) : w ∉ A ∧ 4 ≤ (N w).card := by
      obtain ⟨hwU, hwL⟩ := Finset.mem_sdiff.mp hw
      have hwA := Finset.mem_compl.mp hwU
      have hw3 := contacts_ge_three w hwA
      have hne : (N w).card ≠ 3 := fun h => hwL (Finset.mem_filter.mpr ⟨hwU, h⟩)
      exact ⟨hwA, by omega⟩
    obtain ⟨hyA, hy4⟩ := outside hy
    obtain ⟨hzA, hz4⟩ := outside hz
    obtain ⟨hye, hze, hu⟩ := four_of_adj hyz hy4 hz4
    have hxy : x ≠ y := by rintro rfl; omega
    have hxz : x ≠ z := by rintro rfl; omega
    have hIy := overlap hx hyA hxy hx3.le hye.le
    have hIz := overlap hx hzA hxz hx3.le hze.le
    have hs := split_contacts x hyz hu
    omega
  -- An outside edge now joins complementary four-sets, and each four-set can occur only once
  -- among any two vertices with a common neighbor.
  apply hfail (fits_of_matching C U (by omega) ?_)
  intro x hx y hy z hz hxy hxz
  have hx4 := contacts_ge_four x (Finset.mem_compl.mp hx)
  obtain ⟨he, hye, _⟩ := four_of_adj hxy hx4 (contacts_ge_four y (Finset.mem_compl.mp hy))
  obtain ⟨_, hze, _⟩ := four_of_adj hxz hx4 (contacts_ge_four z (Finset.mem_compl.mp hz))
  have compl {w : Fin 19} (h : C.Adj x w) (hc : (N w).card = 4) : N w = A \ N x := by
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      exact Finset.mem_sdiff.mpr ⟨sub w ha,
        fun hax => Finset.disjoint_left.mp (disjoint_contacts ht A h) hax ha⟩
    · rw [Finset.card_sdiff_of_subset (sub x), hA, he, hc]
  have heq : N y = N z := (compl hxy hye).trans (compl hxz hze).symm
  by_contra hyz
  have hn : ¬ C.Adj y z := C.isIndepSet_neighborSet_of_triangleFree ht x hxy hxz hyz
  exact hfail (fits_of_small_union hA hind (Finset.mem_compl.mp hy) (Finset.mem_compl.mp hz)
    hyz hn (by change (N y ∪ N z).card ≤ 4; rw [← heq, Finset.union_self, hye]))

end Erdos1182ParentH2

open Erdos1182ParentH2 in
theorem OMA.solution :
    OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro C ht _ hnine hprefix _
  let A : Finset (Fin 19) := Finset.univ.filter fun i => i.val < 8
  have hA : A.card = 8 := by decide
  apply fits_of_indep_eight C ht A hA _ hnine
  intro x hx y hy _
  exact hprefix x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
