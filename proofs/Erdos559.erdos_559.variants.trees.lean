import FormalConjectures.ErdosProblems.«559»

/-!
# Erdős 559, tree variant (Friedman–Pippenger)

Streamlined proof that for any tree `G` with `n` vertices and maximum degree at most `d`,
`sizeRamsey G G ≤ C(d) * n`.
-/

open Finset SimpleGraph
open scoped Classical

namespace Erdos559Trees

noncomputable section

variable {V β : Type*}

private def nbr (F : SimpleGraph V) (W X : Finset V) : Finset V :=
  W.filter fun y => ∃ x ∈ X, F.Adj x y

private lemma mem_nbr {F : SimpleGraph V} {W X : Finset V} {y : V} :
    y ∈ nbr F W X ↔ y ∈ W ∧ ∃ x ∈ X, F.Adj x y := by simp [nbr]

private lemma nbr_mono {F : SimpleGraph V} {W A B : Finset V} (h : A ⊆ B) :
    nbr F W A ⊆ nbr F W B := fun _ hy =>
  let ⟨hW, x, hx, hxy⟩ := mem_nbr.mp hy; mem_nbr.mpr ⟨hW, x, h hx, hxy⟩

private lemma nbr_union (F : SimpleGraph V) (W A B : Finset V) :
    nbr F W (A ∪ B) = nbr F W A ∪ nbr F W B := by
  ext y; simp only [mem_nbr, mem_union]; aesop

private lemma nbr_sdiff_submod (F : SimpleGraph V) (W Z A B : Finset V) :
    (nbr F W (A ∪ B) \ Z).card + (nbr F W (A ∩ B) \ Z).card ≤
      (nbr F W A \ Z).card + (nbr F W B \ Z).card := by
  have hsub : nbr F W (A ∩ B) \ Z ⊆ (nbr F W A \ Z) ∩ (nbr F W B \ Z) := fun y hy => by
    simp only [mem_sdiff, mem_nbr, mem_inter] at hy ⊢
    obtain ⟨⟨hW, x, ⟨hA, hB⟩, hxy⟩, hZ⟩ := hy
    exact ⟨⟨⟨hW, x, hA, hxy⟩, hZ⟩, ⟨hW, x, hB, hxy⟩, hZ⟩
  rw [nbr_union, union_sdiff_distrib]
  have := card_le_card hsub
  have := card_union_add_card_inter (nbr F W A \ Z) (nbr F W B \ Z)
  omega

private lemma nbr_card_le_insert (F : SimpleGraph V) (W X Z : Finset V) (y : V) :
    (nbr F W X \ Z).card ≤ (nbr F W X \ insert y Z).card + 1 := by
  rw [sdiff_insert]
  by_cases hy : y ∈ nbr F W X \ Z
  · rw [card_erase_add_one hy]
  · rw [erase_eq_of_notMem hy]; omega

private def Expander (F : SimpleGraph V) (W : Finset V) (d n : ℕ) : Prop :=
  ∀ X ⊆ W, X.card ≤ 2 * n → (d + 2) * X.card ≤ (nbr F W X \ X).card

private def Dsum (T : SimpleGraph β) (S : Finset β) (φ : β → V) (X : Finset V) : ℕ :=
  ∑ a ∈ S, if φ a ∈ X then (S.filter (T.Adj a)).card else 0

private def Inv (F : SimpleGraph V) (W : Finset V) (T : SimpleGraph β) (S : Finset β)
    (φ : β → V) (d n : ℕ) : Prop :=
  ∀ X ⊆ W, X.card ≤ 2 * n → (d + 1) * X.card ≤ (nbr F W X \ S.image φ).card + Dsum T S φ X

private def Tight (F : SimpleGraph V) (W : Finset V) (T : SimpleGraph β) (S : Finset β)
    (φ : β → V) (d : ℕ) (X : Finset V) : Prop :=
  (d + 1) * X.card = (nbr F W X \ S.image φ).card + Dsum T S φ X

private lemma Dsum_union_inter (T : SimpleGraph β) (S : Finset β) (φ : β → V) (A B : Finset V) :
    Dsum T S φ (A ∪ B) + Dsum T S φ (A ∩ B) = Dsum T S φ A + Dsum T S φ B := by
  simp only [Dsum, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  by_cases hA : φ a ∈ A <;> by_cases hB : φ a ∈ B <;> simp [hA, hB]

private lemma Dsum_collapse (T : SimpleGraph β) (S : Finset β) (φ : β → V) (X : Finset V)
    {u : β} (hu : u ∈ S) (hXu : φ u ∉ X) (hinj : Set.InjOn φ S) :
    Dsum T S φ (insert (φ u) X) = Dsum T S φ X + (S.filter (T.Adj u)).card := by
  unfold Dsum
  have h1 : ∀ a ∈ S, (if φ a ∈ insert (φ u) X then (S.filter (T.Adj a)).card else 0) =
      (if φ a ∈ X then (S.filter (T.Adj a)).card else 0) +
      (if φ a = φ u then (S.filter (T.Adj a)).card else 0) := fun a _ => by
    by_cases hX : φ a ∈ X
    · have hne : φ a ≠ φ u := fun h => hXu (h ▸ hX)
      simp [hX, hne]
    · by_cases he : φ a = φ u <;> simp [hX, he, hXu]
  rw [sum_congr rfl h1, sum_add_distrib, sum_eq_single u
    (fun b hb hbu => if_neg fun h => hbu (hinj hb hu h)) (fun h => absurd hu h), if_pos rfl]

private lemma tight_card_le {F : SimpleGraph V} {W : Finset V} {T : SimpleGraph β} {S : Finset β}
    {φ : β → V} {d n : ℕ} (hexp : Expander F W d n) {X : Finset V} (hXW : X ⊆ W)
    (hX : Tight F W T S φ d X) (hc : X.card ≤ 2 * n) : X.card ≤ S.card := by
  have h1 := hexp X hXW hc
  have h2 : (nbr F W X \ X).card ≤ (nbr F W X).card := card_le_card sdiff_subset
  have h3 : (nbr F W X).card ≤ (nbr F W X \ S.image φ).card + (S.image φ).card :=
    card_le_card_sdiff_add_card
  have h4 : (S.image φ).card ≤ S.card := card_image_le
  have h5 : (d + 2) * X.card = (d + 1) * X.card + X.card := by ring
  unfold Tight at hX; omega

private lemma tight_union {F : SimpleGraph V} {W : Finset V} {T : SimpleGraph β} {S : Finset β}
    {φ : β → V} {d n : ℕ} (hexp : Expander F W d n) (hS : S.card ≤ n) (hInv : Inv F W T S φ d n)
    {A B : Finset V} (hAW : A ⊆ W) (hBW : B ⊆ W) (hA : Tight F W T S φ d A)
    (hB : Tight F W T S φ d B) (hAn : A.card ≤ n) (hBn : B.card ≤ n) :
    Tight F W T S φ d (A ∪ B) ∧ (A ∪ B).card ≤ n := by
  have hca : (A ∪ B).card ≤ 2 * n := (card_union_le A B).trans (by omega)
  have hci : (A ∩ B).card ≤ 2 * n := (card_le_card inter_subset_left).trans (by omega)
  have hIA := hInv (A ∪ B) (union_subset hAW hBW) hca
  have hIB := hInv (A ∩ B) (inter_subset_left.trans hAW) hci
  have hsub := nbr_sdiff_submod F W (S.image φ) A B
  have hmod := Dsum_union_inter T S φ A B
  have hkey : (d + 1) * (A ∪ B).card + (d + 1) * (A ∩ B).card =
      (d + 1) * A.card + (d + 1) * B.card := by
    rw [← Nat.mul_add, ← Nat.mul_add, card_union_add_card_inter]
  unfold Tight at hA hB ⊢
  have htight : (d + 1) * (A ∪ B).card = (nbr F W (A ∪ B) \ S.image φ).card + Dsum T S φ (A ∪ B) := by
    omega
  exact ⟨htight, (tight_card_le hexp (union_subset hAW hBW) htight hca).trans hS⟩

private lemma Dsum_insert (T : SimpleGraph β) (S : Finset β) (φ : β → V) (v : β) (y : V)
    (X : Finset V) (hv : v ∉ S) :
    Dsum T (insert v S) (Function.update φ v y) X =
      Dsum T S φ X + (if y ∈ X then (S.filter (T.Adj v)).card else 0) +
        (S.filter fun a => T.Adj a v ∧ φ a ∈ X).card := by
  have hcard (a : β) : ((insert v S).filter (T.Adj a)).card =
      (S.filter (T.Adj a)).card + if T.Adj a v then 1 else 0 := by
    rw [filter_insert]; split_ifs with h
    · rw [card_insert_of_notMem (by simp [hv])]
    · rfl
  unfold Dsum
  rw [sum_insert hv, Function.update_self, hcard v, if_neg (T.irrefl), Nat.add_zero]
  have hstep : ∀ a ∈ S,
      (if Function.update φ v y a ∈ X then ((insert v S).filter (T.Adj a)).card else 0) =
      (if φ a ∈ X then (S.filter (T.Adj a)).card else 0) +
        (if T.Adj a v ∧ φ a ∈ X then 1 else 0) := fun a ha => by
    rw [Function.update_of_ne (by rintro rfl; exact hv ha), hcard a]
    by_cases hX : φ a ∈ X <;> by_cases hav : T.Adj a v <;> simp [hX, hav]
  have hsum2 : (∑ a ∈ S, if T.Adj a v ∧ φ a ∈ X then 1 else 0) = (S.filter fun a => T.Adj a v ∧ φ a ∈ X).card := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  rw [sum_congr rfl hstep, sum_add_distrib, hsum2]; omega

private lemma peel_leaf (T : SimpleGraph β) (S : Finset β) (hT : T.IsTree)
    (hconn : (T.induce (↑S : Set β)).Connected) (hS2 : 2 ≤ S.card) :
    ∃ v ∈ S, ∃ u ∈ S, u ≠ v ∧ T.Adj u v ∧ (∀ b ∈ S, T.Adj v b → b = u) ∧
      (T.induce (↑(S.erase v) : Set β)).Connected := by
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by omega : 1 < S.card)
  let _ : Nontrivial ↥(↑S : Set β) := ⟨⟨a, ha⟩, ⟨b, hb⟩, fun h => hab (congrArg Subtype.val h)⟩
  obtain ⟨v, hvdeg⟩ := (⟨hconn, hT.isAcyclic.induce _⟩ : (T.induce (↑S : Set β)).IsTree).exists_vert_degree_one_of_nontrivial
  obtain ⟨u, huadj, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hvdeg
  have hcomp := Connected.induce_compl_singleton_of_degree_eq_one hconn hvdeg
  let iso : ((T.induce (↑S : Set β)).induce ({v}ᶜ : Set ↥(↑S : Set β))) ≃g
      (T.induce (↑(S.erase (v : β)) : Set β)) :=
    { toFun := fun x => ⟨x.1.1, mem_erase.mpr ⟨fun h => x.2 (Subtype.ext h), x.1.2⟩⟩
      invFun := fun y => ⟨⟨y.1, (mem_erase.mp y.2).2⟩, fun h => (mem_erase.mp y.2).1 (congrArg Subtype.val h)⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl
      map_rel_iff' := Iff.rfl }
  exact ⟨v.1, v.2, u.1, u.2, fun h => huadj.ne (Subtype.ext h.symm), huadj.symm,
    fun b hb hba => congrArg Subtype.val (huniq ⟨b, hb⟩ hba), iso.connected_iff.mp hcomp⟩

private lemma extend_step [Fintype β] {F : SimpleGraph V} {W : Finset V} {T : SimpleGraph β} {d n : ℕ}
    (hexp : Expander F W d n) (hn : 1 ≤ n) (hdeg : ∀ v : β, (univ.filter (T.Adj v)).card ≤ d)
    {S : Finset β} {φ : β → V} {v u : β} (hWφ : S.image φ ⊆ W) (hinj : Set.InjOn φ S)
    (hhom : ∀ a ∈ S, ∀ b ∈ S, T.Adj a b → F.Adj (φ a) (φ b)) (hInv : Inv F W T S φ d n)
    (hS : S.card ≤ n) (hv : v ∉ S) (hu : u ∈ S) (hadj : T.Adj u v)
    (hleaf : ∀ b ∈ S, T.Adj v b → b = u) :
    ∃ φ' : β → V, (insert v S).image φ' ⊆ W ∧ Set.InjOn φ' (insert v S : Finset β) ∧
      (∀ a ∈ insert v S, ∀ b ∈ insert v S, T.Adj a b → F.Adj (φ' a) (φ' b)) ∧
      Inv F W T (insert v S) φ' d n := by
  have hup (y : V) : ∀ x ∈ S, Function.update φ v y x = φ x := fun x hx =>
    Function.update_of_ne (by rintro rfl; exact hv hx) y φ
  have himg_up (y : V) : (insert v S).image (Function.update φ v y) = insert y (S.image φ) := by
    rw [image_insert, Function.update_self]; congr 1; exact image_congr (hup y)
  by_contra hcon
  have hfail : ∀ y ∈ nbr F W {φ u} \ S.image φ, ¬ Inv F W T (insert v S) (Function.update φ v y) d n := by
    intro y hy hInv'
    obtain ⟨hyN, hyW⟩ := mem_sdiff.mp hy
    obtain ⟨hyInW, x, hx, hxy⟩ := mem_nbr.mp hyN
    rw [mem_singleton.mp hx] at hxy
    refine hcon ⟨Function.update φ v y, ?_, ?_, ?_, hInv'⟩
    · rw [himg_up]; exact insert_subset hyInW hWφ
    · intro a ha b hb hab
      rw [mem_coe, mem_insert] at ha hb
      rcases ha with rfl | haS <;> rcases hb with rfl | hbS
      · rfl
      · rw [Function.update_self, hup y b hbS] at hab; exact absurd (hab ▸ mem_image_of_mem φ hbS) hyW
      · rw [Function.update_self, hup y a haS] at hab; exact absurd (hab.symm ▸ mem_image_of_mem φ haS) hyW
      · rw [hup y a haS, hup y b hbS] at hab; exact hinj haS hbS hab
    · intro a ha b hb hab
      rcases mem_insert.mp ha with rfl | haS <;> rcases mem_insert.mp hb with rfl | hbS
      · exact absurd hab T.irrefl
      · rw [Function.update_self, hup y b hbS, hleaf b hbS hab]; exact hxy.symm
      · rw [Function.update_self, hup y a haS, hleaf a haS hab.symm]; exact hxy
      · rw [hup y a haS, hup y b hbS]; exact hhom a haS b hbS hab
  let fam : Finset (Finset V) := W.powerset.filter fun X =>
    X.card ≤ 2 * n ∧ Tight F W T S φ d X ∧ Disjoint X ((S.filter (T.Adj v)).image φ)
  have hmem (X : Finset V) (hX : X ∈ fam) : X ⊆ W ∧ X.card ≤ 2 * n ∧ Tight F W T S φ d X ∧
      Disjoint X ((S.filter (T.Adj v)).image φ) := by
    simp only [fam, mem_filter, mem_powerset] at hX; exact hX
  have hunion : ∀ t ⊆ fam, (t.sup id) ⊆ W ∧ Tight F W T S φ d (t.sup id) ∧ (t.sup id).card ≤ n := by
    intro t; induction t using Finset.induction_on with
    | empty =>
      intro _; refine ⟨empty_subset _, ?_, by simp⟩
      simp [Tight, Dsum, nbr]
    | insert a t hat ih =>
      intro ht
      obtain ⟨haW, hac, haT, _⟩ := hmem a (ht (mem_insert_self a t))
      obtain ⟨htW, htT, htn⟩ := ih (fun x hx => ht (mem_insert_of_mem hx))
      have han : a.card ≤ n := (tight_card_le hexp haW haT hac).trans hS
      rw [sup_insert]
      exact ⟨union_subset haW htW, tight_union hexp hS hInv haW htW haT htT han htn⟩
  obtain ⟨hXstarW, hXstarT, hXstarN⟩ := hunion fam Subset.rfl
  have hXu : φ u ∉ fam.sup id := fun hm => by
    obtain ⟨X, hXf, hXmem⟩ := mem_sup.mp hm
    exact disjoint_left.mp (hmem X hXf).2.2.2 hXmem (mem_image.mpr ⟨u, mem_filter.mpr ⟨hu, hadj.symm⟩, rfl⟩)
  have hcov : ∀ y ∈ nbr F W {φ u} \ S.image φ, y ∈ nbr F W (fam.sup id) := by
    intro y hy
    have hf := hfail y hy; simp only [Inv, not_forall, not_le] at hf
    obtain ⟨X, hXW, hXc, hlt⟩ := hf
    rw [Dsum_insert T S φ v y X hv, himg_up] at hlt
    have hI := hInv X hXW hXc; have hA := nbr_card_le_insert F W X (S.image φ) y
    have hyNbr : y ∈ nbr F W X := by
      by_contra hyn
      have : nbr F W X \ insert y (S.image φ) = nbr F W X \ S.image φ := by
        ext z; simp only [mem_sdiff, mem_insert]; exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun h => h2 (Or.inr h)⟩,
          fun ⟨h1, h2⟩ => ⟨h1, fun h => h.elim (fun he => hyn (he ▸ h1)) h2⟩⟩
      rw [this] at hlt; omega
    have hcard1 : (nbr F W X \ S.image φ).card = (nbr F W X \ insert y (S.image φ)).card + 1 := by
      rw [sdiff_insert]; exact (card_erase_add_one (mem_sdiff.mpr ⟨hyNbr, (mem_sdiff.mp hy).2⟩)).symm
    have hXT : Tight F W T S φ d X := by unfold Tight; omega
    have hXdisj : Disjoint X ((S.filter (T.Adj v)).image φ) := disjoint_left.mpr fun a haX haIm => by
      obtain ⟨b, hb, rfl⟩ := mem_image.mp haIm
      have hpos : 0 < (S.filter fun a => T.Adj a v ∧ φ a ∈ X).card :=
        card_pos.mpr ⟨b, mem_filter.mpr ⟨(mem_filter.mp hb).1, (mem_filter.mp hb).2.symm, haX⟩⟩
      omega
    exact nbr_mono (le_sup (f := id) (mem_filter.mpr ⟨mem_powerset.mpr hXW, hXc, hXT, hXdisj⟩)) hyNbr
  have hsub : nbr F W (insert (φ u) (fam.sup id)) \ S.image φ ⊆ nbr F W (fam.sup id) \ S.image φ := fun z hz => by
    obtain ⟨h1, h2⟩ := mem_sdiff.mp hz
    rw [← singleton_union, nbr_union] at h1
    exact mem_sdiff.mpr ⟨(mem_union.mp h1).elim (fun hz' => hcov z (mem_sdiff.mpr ⟨hz', h2⟩)) id, h2⟩
  have hdegS' : (S.filter (T.Adj u)).card + 1 ≤ d := by
    have : (S.filter (T.Adj u)).card + 1 = ((insert v S).filter (T.Adj u)).card := by
      rw [filter_insert, if_pos hadj, card_insert_of_notMem (by simp [hv])]
    rw [this]
    exact (card_le_card (filter_subset_filter _ (subset_univ _))).trans (hdeg u)
  have hI := hInv (insert (φ u) (fam.sup id)) (insert_subset (hWφ (mem_image_of_mem φ hu)) hXstarW)
    (by rw [card_insert_of_notMem hXu]; omega)
  rw [Dsum_collapse T S φ (fam.sup id) hu hXu hinj, card_insert_of_notMem hXu, Nat.mul_succ] at hI
  have := card_le_card hsub; unfold Tight at hXstarT; omega

private lemma isContained_of_expander [Fintype β] {F : SimpleGraph V} {W : Finset V} {T : SimpleGraph β}
    {d n : ℕ} (hexp : Expander F W d n) (hn : 1 ≤ n) (hW : W.Nonempty) (hT : T.IsTree)
    (hdeg : ∀ v : β, (univ.filter (T.Adj v)).card ≤ d) (hcard : Fintype.card β ≤ n) :
    T.IsContained F := by
  have key : ∀ i (S : Finset β), S.card = i → (T.induce (↑S : Set β)).Connected →
      ∃ φ : β → V, S.image φ ⊆ W ∧ Set.InjOn φ S ∧
        (∀ a ∈ S, ∀ b ∈ S, T.Adj a b → F.Adj (φ a) (φ b)) ∧ Inv F W T S φ d n := by
    intro i; induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro S hSc hconn
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · exact absurd hconn.nonempty (by simp [card_eq_zero.mp hSc])
      rcases lt_or_ge 1 i with h2 | h1
      · obtain ⟨v, hvS, u, huS, hne, hadj, huniq, hconn'⟩ := peel_leaf T S hT hconn (by omega)
        have hce : (S.erase v).card = i - 1 := by rw [card_erase_of_mem hvS, hSc]
        obtain ⟨φ, hWφ, hinj, hhom, hInv⟩ := ih (i - 1) (by omega) (S.erase v) hce hconn'
        have hle : (S.erase v).card ≤ n := by have := hSc ▸ card_le_univ S; omega
        obtain ⟨φ', hW', hinj', hhom', hInv'⟩ := extend_step hexp hn hdeg hWφ hinj hhom hInv hle
          (notMem_erase v S) (mem_erase.mpr ⟨hne, huS⟩) hadj (fun b hb => huniq b (mem_erase.mp hb).2)
        rw [insert_erase hvS] at hW' hinj' hhom' hInv'
        exact ⟨φ', hW', hinj', hhom', hInv'⟩
      · obtain ⟨r, rfl⟩ := card_eq_one.mp (by omega : S.card = 1)
        obtain ⟨w, hw⟩ := hW
        refine ⟨fun _ => w, by simpa, fun a ha b hb _ => by rw [mem_coe, mem_singleton] at ha hb; rw [ha, hb],
          fun a ha b hb hab => by rw [mem_singleton.mp ha, mem_singleton.mp hb] at hab; exact absurd hab T.irrefl,
          fun X hXW hXc => ?_⟩
        have hD : Dsum T {r} (fun _ => w) X = 0 := by simp [Dsum]
        rw [image_singleton, hD, Nat.add_zero]
        rcases Nat.eq_zero_or_pos X.card with h0 | hXp
        · simp [h0]
        · have := hexp X hXW hXc
          have : (nbr F W X \ X).card ≤ (nbr F W X).card := card_le_card sdiff_subset
          have : (nbr F W X).card ≤ (nbr F W X \ {w}).card + 1 := by
            simpa using nbr_card_le_insert F W X ∅ w
          have : (d + 2) * X.card = (d + 1) * X.card + X.card := by ring
          omega
  have hconnU : (T.induce (↑(univ : Finset β) : Set β)).Connected := by
    rw [coe_univ]; exact (induceUnivIso T).connected_iff.mpr hT.connected
  obtain ⟨φ, _, hinj, hhom, _⟩ := key (Fintype.card β) univ rfl hconnU
  exact ⟨Copy.mk ⟨φ, fun {a b} h => hhom a (mem_univ a) b (mem_univ b) h⟩
    fun a b h => hinj (mem_univ a) (mem_univ b) h⟩

/-- Unified expander/small-boundary dichotomy inside an ambient vertex set `W`. -/
private lemma dichotomy (G : SimpleGraph V) (W : Finset V) (d n L : ℕ)
    (hL : 2 * n ≤ L) (hn : 1 ≤ n) (hW : L - 2 * n < W.card) :
    (∃ W' ⊆ W, W'.Nonempty ∧ Expander G W' d n) ∨
      ∃ U ⊆ W, L - 2 * n ≤ U.card ∧ U.card < L ∧ (nbr G W U \ U).card ≤ (d + 2) * U.card := by
  let fam := W.powerset.filter fun U => U.card < L ∧ (nbr G W U \ U).card ≤ (d + 2) * U.card
  obtain ⟨U, hUf, hUmax⟩ := exists_max_image fam Finset.card
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp; omega, by simp [nbr]⟩⟩
  obtain ⟨hUW, hUc, hUnbr⟩ := by simpa only [fam, mem_filter, mem_powerset] using hUf
  rcases lt_or_ge U.card (L - 2 * n) with hlt | hge
  · refine Or.inl ⟨W \ U, sdiff_subset, ?_, fun S hSW hSc => ?_⟩
    · refine nonempty_iff_ne_empty.mpr fun he => ?_
      have := card_le_card (sdiff_eq_empty_iff_subset.mp he); omega
    · by_contra hcon
      have hlt2 : (nbr G (W \ U) S \ S).card < (d + 2) * S.card := not_le.mp hcon
      have hSpos : 0 < S.card := by rcases Nat.eq_zero_or_pos S.card with h0 | hp; (simp [h0] at hlt2); exact hp
      have hdisj : Disjoint U S := disjoint_left.mpr fun x hxU hxS => (mem_sdiff.mp (hSW hxS)).2 hxU
      have hsub : nbr G W (U ∪ S) \ (U ∪ S) ⊆ (nbr G W U \ U) ∪ (nbr G (W \ U) S \ S) := fun y hy => by
        simp only [mem_sdiff, mem_nbr, mem_union, not_or] at hy ⊢
        obtain ⟨⟨hyW, x, hxU | hxS, hxy⟩, hyU, hyS⟩ := hy
        · exact Or.inl ⟨⟨hyW, x, hxU, hxy⟩, hyU⟩
        · exact Or.inr ⟨⟨⟨hyW, hyU⟩, x, hxS, hxy⟩, hyS⟩
      have hmem : U ∪ S ∈ fam := by
        refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset hUW (hSW.trans sdiff_subset)),
          by rw [card_union_of_disjoint hdisj]; omega, ?_⟩
        rw [card_union_of_disjoint hdisj]
        have := (card_le_card hsub).trans (card_union_le _ _)
        have : (d + 2) * (U.card + S.card) = (d + 2) * U.card + (d + 2) * S.card := by ring
        omega
      have hbig := hUmax (U ∪ S) hmem
      rw [card_union_of_disjoint hdisj] at hbig; omega
  · exact Or.inr ⟨U, hUW, hge, hUc, hUnbr⟩

private def funGraph {N r : ℕ} (f : Fin r → Fin N → Fin N) : SimpleGraph (Fin N) where
  Adj u v := u ≠ v ∧ ∃ i : Fin r, f i u = v ∨ f i v = u
  symm := ⟨fun _ _ ⟨h, i, hi⟩ => ⟨h.symm, i, hi.symm⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

private def HoleFree (F : SimpleGraph V) (n : ℕ) : Prop :=
  ∀ A B : Finset V, A.card = n → B.card = n → Disjoint A B → ∃ a ∈ A, ∃ b ∈ B, F.Adj a b

private lemma exists_holeFree (c n : ℕ) (hc : 2 ≤ c) (hn : 1 ≤ n) :
    ∃ f : Fin ((c - 1) * (2 * c + 1)) → Fin (c * n) → Fin (c * n), HoleFree (funGraph f) n := by
  let N := c * n; let r := (c - 1) * (2 * c + 1)
  have harith : 4 ^ N * ((N - n) ^ n * N ^ (N - n)) ^ r < N ^ (r * N) := by
    have hsub : N - n = (c - 1) * n := by dsimp only [N]; rw [Nat.sub_mul, Nat.one_mul]
    rw [hsub, mul_pow, ← pow_mul, ← pow_mul]
    suffices hR : ((4 ^ N * (((c - 1) * n) ^ (n * r) * (c * n) ^ (((c - 1) * n) * r)) : ℕ) : ℝ) <
        (((c * n) ^ (r * (c * n)) : ℕ) : ℝ) by exact Nat.cast_lt.mp hR
    have hcR : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    have hc1 : (0 : ℝ) < (c : ℝ) - 1 := by linarith
    have hbern : (2 : ℝ) ≤ (1 + 1 / ((c : ℝ) - 1)) ^ (c - 1) := by
      have hp : (0 : ℝ) < 1 / ((c : ℝ) - 1) := by positivity
      have h1 := one_add_mul_le_pow (a := 1 / ((c : ℝ) - 1)) (by linarith) (c - 1)
      have h2 : (1 : ℝ) + ((c - 1 : ℕ) : ℝ) * (1 / ((c : ℝ) - 1)) = 2 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]; field_simp; ring
      linarith
    have h4c : (4 : ℝ) ^ c < (1 + 1 / ((c : ℝ) - 1)) ^ r := by
      calc (4 : ℝ) ^ c = (2 : ℝ) ^ (2 * c) := by rw [pow_mul]; norm_num
        _ < (2 : ℝ) ^ (2 * c + 1) := pow_lt_pow_right₀ (by norm_num) (by omega)
        _ ≤ ((1 + 1 / ((c : ℝ) - 1)) ^ (c - 1)) ^ (2 * c + 1) := pow_le_pow_left₀ (by norm_num) hbern _
        _ = (1 + 1 / ((c : ℝ) - 1)) ^ r := by rw [← pow_mul]
    have hbase : (4 : ℝ) ^ c * ((c : ℝ) - 1) ^ r < (c : ℝ) ^ r := by
      calc (4 : ℝ) ^ c * ((c : ℝ) - 1) ^ r
          < (1 + 1 / ((c : ℝ) - 1)) ^ r * ((c : ℝ) - 1) ^ r :=
            mul_lt_mul_of_pos_right h4c (pow_pos hc1 r)
        _ = ((1 + 1 / ((c : ℝ) - 1)) * ((c : ℝ) - 1)) ^ r := (mul_pow _ _ r).symm
        _ = (c : ℝ) ^ r := by congr 1; field_simp; ring
    have hpow : (4 : ℝ) ^ (c * n) * ((c : ℝ) - 1) ^ (r * n) < (c : ℝ) ^ (r * n) := by
      simpa [mul_pow, ← pow_mul] using pow_lt_pow_left₀ hbase (by positivity) (by omega : n ≠ 0)
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hidx : r * n + (c - 1) * n * r = r * (c * n) := by
      have : n + (c - 1) * n = c * n := by
        calc n + (c - 1) * n = (1 + (c - 1)) * n := by ring
          _ = c * n := by rw [show 1 + (c - 1) = c by omega]
      calc r * n + (c - 1) * n * r = r * (n + (c - 1) * n) := by ring
        _ = r * (c * n) := by rw [this]
    push_cast [N, Nat.cast_sub (by omega : 1 ≤ c)]
    rw [← mul_assoc, Nat.mul_comm n r, mul_pow, ← mul_assoc]
    calc (4 : ℝ) ^ (c * n) * ((c : ℝ) - 1) ^ (r * n) * (n : ℝ) ^ (r * n) * ((c : ℝ) * n) ^ ((c - 1) * n * r)
        < (c : ℝ) ^ (r * n) * (n : ℝ) ^ (r * n) * ((c : ℝ) * n) ^ ((c - 1) * n * r) := by
          have : (0 : ℝ) < (n : ℝ) ^ (r * n) * ((c : ℝ) * n) ^ ((c - 1) * n * r) := by positivity
          nlinarith
      _ = ((c : ℝ) * n) ^ (r * n + (c - 1) * n * r) := by rw [← mul_pow, ← pow_add]
      _ = ((c : ℝ) * n) ^ (r * (c * n)) := by rw [hidx]
  let pairs := ((univ : Finset (Finset (Fin N))) ×ˢ (univ : Finset (Finset (Fin N)))).filter
    fun p => p.1.card = n ∧ p.2.card = n ∧ Disjoint p.1 p.2
  let avoid (p : Finset (Fin N) × Finset (Fin N)) : Finset (Fin r → Fin N → Fin N) :=
    Fintype.piFinset fun _ => Fintype.piFinset fun a => if a ∈ p.1 then univ \ p.2 else univ
  have havoid : ∀ p ∈ pairs, (avoid p).card = ((N - n) ^ n * N ^ (N - n)) ^ r := fun p hp => by
    obtain ⟨h1, h2, _⟩ := (mem_filter.mp hp).2
    have hcomp : (univ \ p.2 : Finset (Fin N)).card = N - n := by
      rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, h2]
    have hnot : (univ.filter fun a : Fin N => a ∉ p.1).card = N - n := by
      rw [filter_not, card_sdiff, inter_univ, card_univ, Fintype.card_fin, filter_mem_eq_inter, univ_inter, h1]
    simp only [avoid, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, apply_ite Finset.card]
    congr 1
    rw [prod_ite, prod_const, prod_const, filter_mem_eq_inter, univ_inter, h1, hcomp, hnot]
  have hpairs : pairs.card ≤ 4 ^ N := by
    calc pairs.card ≤ ((univ : Finset (Finset (Fin N))) ×ˢ univ).card := card_le_card (filter_subset _ _)
      _ = 2 ^ N * 2 ^ N := by simp
      _ = 4 ^ N := by rw [← pow_add, show N + N = 2 * N by ring, pow_mul]; norm_num
  have hbad : (pairs.biUnion avoid).card < Fintype.card (Fin r → Fin N → Fin N) := by
    have hcard : Fintype.card (Fin r → Fin N → Fin N) = N ^ (r * N) := by
      simp [← pow_mul, Nat.mul_comm]
    rw [hcard]
    calc (pairs.biUnion avoid).card
        ≤ ∑ p ∈ pairs, (avoid p).card := card_biUnion_le
      _ = pairs.card * ((N - n) ^ n * N ^ (N - n)) ^ r := by
          rw [sum_congr rfl havoid, sum_const, smul_eq_mul]
      _ ≤ 4 ^ N * ((N - n) ^ n * N ^ (N - n)) ^ r := Nat.mul_le_mul_right _ hpairs
      _ < N ^ (r * N) := harith
  obtain ⟨f, hf⟩ : ∃ f : Fin r → Fin N → Fin N, f ∉ pairs.biUnion avoid := by
    by_contra! hall
    have hle : (univ : Finset (Fin r → Fin N → Fin N)).card ≤ (pairs.biUnion avoid).card :=
      card_le_card fun f _ => hall f
    rw [card_univ] at hle; omega
  refine ⟨f, fun A B hA hB hdisj => ?_⟩
  by_contra! hno
  refine hf (mem_biUnion.mpr ⟨(A, B), mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hA, hB, hdisj⟩,
    Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mpr fun a => ?_⟩)
  split_ifs with ha
  · refine mem_sdiff.mpr ⟨mem_univ _, fun hb => hno a ha (f i a) hb ⟨?_, i, Or.inl rfl⟩⟩
    exact fun h => disjoint_left.mp hdisj ha (h ▸ hb)
  · exact mem_univ _

private lemma colour_copy [Fintype β] {N n d : ℕ} (T : SimpleGraph β) (F R : SimpleGraph (Fin N))
    (hhole : HoleFree F n) (hn : 1 ≤ n) (hT : T.IsTree)
    (hdeg : ∀ v : β, (univ.filter (T.Adj v)).card ≤ d) (hcard : Fintype.card β ≤ n)
    (hN : N = ((d + 3) * (4 * d + 15) + (4 * d + 13) + 4 * (d + 3)) * n) :
    T.IsContained R ∨ T.IsContained (F \ R) := by
  let M := (4 * d + 13) * n
  have hMN : M < N := by
    have : 4 * d + 13 < (d + 3) * (4 * d + 15) + (4 * d + 13) + 4 * (d + 3) := by nlinarith
    rw [hN]; exact Nat.mul_lt_mul_of_pos_right this (by omega)
  rcases dichotomy R univ d n (M + 2 * n) (by omega) hn (by simpa [M] using hMN) with
      ⟨W, _, hWne, hWexp⟩ | ⟨U, _, hUc, hUlt, hUnbr⟩
  · exact Or.inl (isContained_of_expander hWexp hn hWne hT hdeg hcard)
  · refine Or.inr ?_
    let W₀ := univ \ (U ∪ nbr R univ U)
    have hUW : Disjoint U W₀ := disjoint_left.mpr fun x hxU hxW =>
      (mem_sdiff.mp hxW).2 (mem_union_left _ hxU)
    have hnoRed : ∀ a ∈ U, ∀ b ∈ W₀, ¬ R.Adj a b := fun a ha b hb hab =>
      (mem_sdiff.mp hb).2 (mem_union_right _ (mem_nbr.mpr ⟨mem_univ _, a, ha, hab⟩))
    have hUunion : (U ∪ nbr R univ U).card ≤ (d + 3) * (M + 2 * n) := by
      rw [← union_sdiff_self_eq_union, card_union_of_disjoint disjoint_sdiff_self_right]
      calc U.card + (nbr R univ U \ U).card ≤ U.card + (d + 2) * U.card := by convert Nat.add_le_add_left hUnbr U.card
        _ = (d + 3) * U.card := by ring
        _ ≤ (d + 3) * (M + 2 * n) := Nat.mul_le_mul_left _ (by omega)
    have hNdec : N = (d + 3) * (M + 2 * n) + M + 4 * (d + 3) * n := by dsimp only [M]; rw [hN]; ring
    have hW0card : M + 4 * (d + 3) * n ≤ W₀.card := by
      have : W₀.card = N - (U ∪ nbr R univ U).card := by
        dsimp only [W₀]; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
      omega
    have hVbig : 2 * n < (U ∪ W₀).card := by
      rw [card_union_of_disjoint hUW]
      have : 2 * n ≤ M := Nat.mul_le_mul_right n (by omega)
      omega
    rcases dichotomy (F \ R) (U ∪ W₀) d n (4 * n) (by omega) hn (by omega) with
        ⟨W', _, hW'ne, hW'exp⟩ | ⟨T₀, hTsub, hTge, hTlt, hTnbr⟩
    · exact isContained_of_expander hW'exp hn hW'ne hT hdeg hcard
    · exfalso
      let X := T₀ ∪ nbr (F \ R) (U ∪ W₀) T₀
      have hXcard : X.card < 4 * (d + 3) * n := by
        dsimp only [X]
        rw [← union_sdiff_self_eq_union, card_union_of_disjoint disjoint_sdiff_self_right]
        calc T₀.card + (nbr (F \ R) (U ∪ W₀) T₀ \ T₀).card
            ≤ T₀.card + (d + 2) * T₀.card := by convert Nat.add_le_add_left hTnbr T₀.card
          _ = (d + 3) * T₀.card := by ring
          _ < (d + 3) * (4 * n) := Nat.mul_lt_mul_of_pos_left hTlt (by omega)
          _ = 4 * (d + 3) * n := by ring
      have hcontra (A₀ B₀ : Finset (Fin N)) (hAB : Disjoint A₀ B₀)
          (hno : ∀ a ∈ A₀, ∀ b ∈ B₀, ¬ R.Adj a b) (hB₀ : B₀ ⊆ U ∪ W₀)
          (hTA : n ≤ (T₀ ∩ A₀).card) (hBcard : 4 * (d + 3) * n + n ≤ B₀.card) : False := by
        obtain ⟨A, hAsub, hAcard⟩ := exists_subset_card_eq hTA
        have hBn : n ≤ (B₀ \ X).card := by
          have : B₀.card ≤ (B₀ \ X).card + X.card := card_le_card_sdiff_add_card
          omega
        obtain ⟨B', hBsub, hBcard'⟩ := exists_subset_card_eq hBn
        have hdisjAB : Disjoint A B' := disjoint_left.mpr fun x hxA hxB =>
          disjoint_left.mp hAB (mem_inter.mp (hAsub hxA)).2 (mem_sdiff.mp (hBsub hxB)).1
        obtain ⟨a, haA, b, hbB, hab⟩ := hhole A B' hAcard hBcard' hdisjAB
        by_cases hR : R.Adj a b
        · exact hno a (mem_inter.mp (hAsub haA)).2 b (mem_sdiff.mp (hBsub hbB)).1 hR
        · exact (mem_sdiff.mp (hBsub hbB)).2 (mem_union_right _ (mem_nbr.mpr
            ⟨hB₀ (mem_sdiff.mp (hBsub hbB)).1, a, (mem_inter.mp (hAsub haA)).1,
              (sdiff_adj F R a b).mpr ⟨hab, hR⟩⟩))
      have hsplit : n ≤ (T₀ ∩ U).card ∨ n ≤ (T₀ ∩ W₀).card := by
        have hTeq : T₀ = (T₀ ∩ U) ∪ (T₀ ∩ W₀) := by
          ext x; simp only [mem_union, mem_inter]
          exact ⟨fun hx => (mem_union.mp (hTsub hx)).elim (fun h => Or.inl ⟨hx, h⟩) (fun h => Or.inr ⟨hx, h⟩),
            fun h => h.elim And.left And.left⟩
        have hTd : Disjoint (T₀ ∩ U) (T₀ ∩ W₀) :=
          disjoint_left.mpr fun x hx hy => disjoint_left.mp hUW (mem_inter.mp hx).2 (mem_inter.mp hy).2
        have hTc : T₀.card = (T₀ ∩ U).card + (T₀ ∩ W₀).card := by
          conv_lhs => rw [hTeq]; rw [card_union_of_disjoint hTd]
        omega
      have hMeq : M = 4 * (d + 3) * n + n := by dsimp only [M]; ring
      rcases hsplit with h | h
      · exact hcontra U W₀ hUW hnoRed subset_union_right h (by omega)
      · exact hcontra W₀ U hUW.symm (fun a ha b hb hR => hnoRed b hb a ha hR.symm) subset_union_left h (by omega)

end

end Erdos559Trees

theorem OMA.solution : type_of% @Erdos559.erdos_559.variants.trees := by
  intro d
  let c₁ := (d + 3) * (4 * d + 15) + (4 * d + 13) + 4 * (d + 3)
  let r := (c₁ - 1) * (2 * c₁ + 1)
  refine ⟨((r * c₁ : ℕ) : ℝ), fun V _ G hT hdeg => ?_⟩
  let _ := hT.connected.nonempty
  have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr inferInstance
  have hc : 2 ≤ c₁ := by dsimp only [c₁]; nlinarith
  obtain ⟨f, hhole⟩ := Erdos559Trees.exists_holeFree c₁ (Fintype.card V) hc hn1
  have hdeg' (v : V) : (Finset.univ.filter (G.Adj v)).card ≤ d := by
    have : G.degree v = (Finset.univ.filter (G.Adj v)).card := by
      rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
    exact this ▸ (G.degree_le_maxDegree v).trans hdeg
  have hsize : sizeRamsey G G ≤ (Erdos559Trees.funGraph f).edgeSet.ncard :=
    Nat.sInf_le ⟨c₁ * Fintype.card V, Erdos559Trees.funGraph f, rfl, fun R _ =>
      Erdos559Trees.colour_copy G (Erdos559Trees.funGraph f) R hhole hn1 hT hdeg' le_rfl rfl⟩
  have hedge : (Erdos559Trees.funGraph f).edgeSet.ncard ≤ r * (c₁ * Fintype.card V) := by
    rw [Set.ncard_eq_toFinset_card']
    have himg : (Erdos559Trees.funGraph f).edgeFinset ⊆
        (Finset.univ : Finset (Fin r × Fin (c₁ * Fintype.card V))).image fun p => s(p.2, f p.1 p.2) := by
      intro e he; rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeSet] at he
        obtain ⟨-, i, hi | hi⟩ := he
        · exact Finset.mem_image.mpr ⟨(i, a), Finset.mem_univ _, by rw [hi]⟩
        · exact Finset.mem_image.mpr ⟨(i, b), Finset.mem_univ _, by rw [hi, Sym2.eq_swap]⟩
    calc (Erdos559Trees.funGraph f).edgeFinset.card
        ≤ ((Finset.univ : Finset (Fin r × Fin (c₁ * Fintype.card V))).image _).card := Finset.card_le_card himg
      _ ≤ (Finset.univ : Finset (Fin r × Fin (c₁ * Fintype.card V))).card := Finset.card_image_le
      _ = r * (c₁ * Fintype.card V) := by simp [Fintype.card_prod]
  calc (sizeRamsey G G : ℝ) ≤ ((r * (c₁ * Fintype.card V) : ℕ) : ℝ) := by exact_mod_cast hsize.trans hedge
    _ = ((r * c₁ : ℕ) : ℝ) * (Fintype.card V : ℝ) := by push_cast; ring
