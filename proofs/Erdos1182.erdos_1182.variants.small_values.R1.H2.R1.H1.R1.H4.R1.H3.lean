import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H4_R1
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.List.Sort
import Mathlib.Combinatorics.SimpleGraph.Finite

/-
Original proof developed for this submission.
The finite embedding construction follows the merged source:
reductions/Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H4.R1.lean
Main commit b5a548983c673fa8e82d99360fcad272f249777d.
Released under the Apache-2.0 license.
The finite certificates are checked by Lean kernel reduction.
-/

namespace OMA.H3Pair

open Finset SimpleGraph
open scoped Classical

def found {N : ℕ} (C : SimpleGraph (Fin N)) : Prop :=
  ∃ f : Fin 12 ↪ Fin N, ∀ i j, i < j →
    (14855280693082744087392632874 : ℕ).testBit (i.val * 12 + j.val) = false →
      ¬ C.Adj (f i) (f j)

lemma allocate {U R K : Type*} [Fintype U] [Fintype R] [Fintype K]
    [DecidableEq R] [DecidableEq K] (color : U → K) (slots : K → Finset R)
    (disj : Pairwise fun k l => Disjoint (slots k) (slots l))
    (size : ∀ k, Fintype.card {u // color u = k} ≤ (slots k).card) :
    ∃ f : U ↪ R, ∀ u, f u ∈ slots (color u) := by
  classical
  let e (k : K) : {u // color u = k} ↪ slots k :=
    (Fintype.equivFin _).toEmbedding.trans
      ((Fin.castLEEmb (by simpa using size k)).trans (Fintype.equivFin _).symm.toEmbedding)
  let sub : (Σ k, slots k) ↪ R :=
    ⟨fun z => z.2.1, by
      rintro ⟨k, x⟩ ⟨l, y⟩ heq
      change x.1 = y.1 at heq
      have hkl : k = l := by
        by_contra hne
        exact Finset.disjoint_left.mp (disj hne) x.2 (heq.symm ▸ y.2)
      subst l
      congr
      exact Subtype.ext heq⟩
  let f := (Equiv.sigmaFiberEquiv color).symm.toEmbedding.trans
    ((Function.Embedding.sigmaMap (Function.Embedding.refl K) e).trans sub)
  exact ⟨f, fun u => (e (color u) ⟨u, rfl⟩).2⟩

lemma extend_partial {U R : Type*} [Fintype U] [Fintype R]
    (hcard : Fintype.card U = Fintype.card R)
    (P : U → Prop) (f : {u // P u} ↪ R) :
    ∃ e : U ≃ R, ∀ u (hu : P u), e u = f ⟨u, hu⟩ := by
  classical
  let e : U ≃ R := Fintype.equivOfCardEq hcard
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
    (fun u : {u // P u} => e u.1) f
    (e.injective.comp Subtype.val_injective) f.injective
  exact ⟨e.trans σ, fun u hu => hσ ⟨u, hu⟩⟩

def allowed (i j : Fin 12) : Bool :=
  (14855280693082744087392632874 : ℕ).testBit
    ((min i j).val * 12 + (max i j).val)

lemma allowed_symm (i j : Fin 12) : allowed i j = allowed j i := by
  simp only [allowed, min_comm, max_comm]

lemma assemble {N : ℕ} (C : SimpleGraph (Fin N)) (S : Finset (Fin N))
    (hind : C.IsIndepSet (S : Set (Fin N)))
    (x y : Fin N) (hx : x ∉ S) (hy : y ∉ S) (hxy : x ≠ y)
    (p q : Fin 12) (hpq : p ≠ q)
    (e : S ≃ {i : Fin 12 // i ≠ p ∧ i ≠ q})
    (hedge : C.Adj x y → allowed p q = true)
    (hex : ∀ u : S, C.Adj x u.1 → allowed p (e u).1 = true)
    (hey : ∀ u : S, C.Adj y u.1 → allowed q (e u).1 = true) : found C := by
  classical
  let put : Fin 12 → Fin N := fun i =>
    if hi : i = p then x else if hj : i = q then y else
      (e.symm ⟨i, hi, hj⟩).1
  have hinj : Function.Injective put := by
    intro i j hij
    by_cases hip : i = p <;> by_cases hjp : j = p
    · exact hip.trans hjp.symm
    · by_cases hjq : j = q
      · simp only [put, dif_pos hip, dif_neg hjp, dif_pos hjq] at hij
        exact (hxy hij).elim
      · simp only [put, dif_pos hip, dif_neg hjp, dif_neg hjq] at hij
        exact (hx (hij ▸ (e.symm _).2)).elim
    · by_cases hiq : i = q
      · simp only [put, dif_neg hip, dif_pos hiq, dif_pos hjp] at hij
        exact (hxy hij.symm).elim
      · simp only [put, dif_neg hip, dif_neg hiq, dif_pos hjp] at hij
        exact (hx (hij.symm ▸ (e.symm _).2)).elim
    · by_cases hiq : i = q <;> by_cases hjq : j = q
      · exact hiq.trans hjq.symm
      · simp only [put, dif_neg hip, dif_pos hiq, dif_neg hjp, dif_neg hjq] at hij
        exact (hy (hij ▸ (e.symm _).2)).elim
      · simp only [put, dif_neg hip, dif_neg hiq, dif_neg hjp, dif_pos hjq] at hij
        exact (hy (hij.symm ▸ (e.symm _).2)).elim
      · simp only [put, dif_neg hip, dif_neg hiq, dif_neg hjp, dif_neg hjq] at hij
        exact congrArg Subtype.val (e.symm.injective (Subtype.ext hij))
  have cover : ∀ i j, C.Adj (put i) (put j) → allowed i j = true := by
    intro i j hadj
    by_cases hip : i = p <;> by_cases hjp : j = p
    · subst i; subst j
      exact (C.loopless.irrefl (put p) hadj).elim
    · subst i
      by_cases hjq : j = q
      · subst j
        exact hedge (by simpa [put, hpq, hpq.symm] using hadj)
      · simp only [put, dif_pos rfl, dif_neg hjp, dif_neg hjq] at hadj
        simpa using hex (e.symm ⟨j, hjp, hjq⟩) hadj
    · subst j
      by_cases hiq : i = q
      · subst i
        rw [allowed_symm]
        exact hedge (by simpa [put, hpq, hpq.symm] using hadj.symm)
      · simp only [put, dif_pos rfl, dif_neg hip, dif_neg hiq] at hadj
        rw [allowed_symm]
        simpa using hex (e.symm ⟨i, hip, hiq⟩) hadj.symm
    · by_cases hiq : i = q <;> by_cases hjq : j = q
      · subst i; subst j
        exact (C.loopless.irrefl (put q) hadj).elim
      · subst i
        simp only [put, dif_neg hpq.symm, dif_neg hjp, dif_neg hjq] at hadj
        simpa using hey (e.symm ⟨j, hjp, hjq⟩) hadj
      · subst j
        simp only [put, dif_neg hip, dif_neg hiq, dif_neg hpq.symm] at hadj
        rw [allowed_symm]
        simpa using hey (e.symm ⟨i, hip, hiq⟩) hadj.symm
      · simp only [put, dif_neg hip, dif_neg hiq, dif_neg hjp, dif_neg hjq] at hadj
        exact (hind (e.symm _).2 (e.symm _).2 hadj.ne hadj).elim
  refine ⟨⟨put, hinj⟩, ?_⟩
  intro i j hij hbit hadj
  have h := cover i j hadj
  simp only [allowed, min_eq_left hij.le, max_eq_right hij.le, hbit] at h
  contradiction

lemma pair_by_slots {N : ℕ} (C : SimpleGraph (Fin N)) (S : Finset (Fin N))
    (hS : S.card = 10) (hind : C.IsIndepSet (S : Set (Fin N)))
    (x y : Fin N) (hx : x ∉ S) (hy : y ∉ S) (hxy : x ≠ y)
    (p q : Fin 12) (hpq : p ≠ q)
    (hrest : Fintype.card {i : Fin 12 // i ≠ p ∧ i ≠ q} = 10)
    (slots : Fin 3 → Finset {i : Fin 12 // i ≠ p ∧ i ≠ q})
    (hdis : Pairwise fun k l => Disjoint (slots k) (slots l))
    (h0 : ((S.filter (C.Adj x)) ∩ (S.filter (C.Adj y))).card ≤ (slots 0).card)
    (h1 : ((S.filter (C.Adj x)) \ (S.filter (C.Adj y))).card ≤ (slots 1).card)
    (h2 : ((S.filter (C.Adj y)) \ (S.filter (C.Adj x))).card ≤ (slots 2).card)
    (hslots : ∀ k i, i ∈ slots k →
      (k ≠ 2 → allowed p i.1 = true) ∧ (k ≠ 1 → allowed q i.1 = true))
    (hedge : C.Adj x y → allowed p q = true) : found C := by
  classical
  let R := {i : Fin 12 // i ≠ p ∧ i ≠ q}
  let U := {u : S // C.Adj x u.1 ∨ C.Adj y u.1}
  let color : U → Fin 3 := fun u =>
    if C.Adj x u.1.1 then if C.Adj y u.1.1 then 0 else 1 else 2
  let cells : Fin 3 → Finset (Fin N) :=
    ![(S.filter (C.Adj x)) ∩ (S.filter (C.Adj y)),
      (S.filter (C.Adj x)) \ (S.filter (C.Adj y)),
      (S.filter (C.Adj y)) \ (S.filter (C.Adj x))]
  have hc (k : Fin 3) (u : U) (hu : color u = k) : u.1.1 ∈ cells k := by
    have hs := u.1.2
    have hp := u.2
    fin_cases k <;> dsimp [cells]
    all_goals by_cases hux : C.Adj x u.1.1 <;> by_cases huy : C.Adj y u.1.1
    all_goals simp_all [color, Finset.mem_filter]
  have hsize (k : Fin 3) : Fintype.card {u : U // color u = k} ≤ (slots k).card := by
    let f : {u : U // color u = k} → cells k := fun u => ⟨u.1.1.1, hc k u.1 u.2⟩
    have hf : Function.Injective f := by
      intro u v huv
      have hv : u.1.1.1 = v.1.1.1 := congrArg (fun t : cells k => t.1) huv
      exact Subtype.ext (Subtype.ext (Subtype.ext hv))
    have hle := Fintype.card_le_of_injective f hf
    have hbound : (cells k).card ≤ (slots k).card := by
      fin_cases k
      · exact h0
      · exact h1
      · exact h2
    have hle' : Fintype.card {u : U // color u = k} ≤ (cells k).card := by simpa using hle
    exact hle'.trans hbound
  obtain ⟨f, hf⟩ := allocate color slots hdis hsize
  obtain ⟨e, he⟩ := extend_partial
    (show Fintype.card S = Fintype.card R by simp [hS, R, hrest])
    (fun u : S => C.Adj x u.1 ∨ C.Adj y u.1) f
  apply assemble C S hind x y hx hy hxy p q hpq e hedge
  · intro u hu
    have hfmem := hf ⟨u, Or.inl hu⟩
    have hcol : color ⟨u, Or.inl hu⟩ ≠ 2 := by
      by_cases hv : C.Adj y u.1 <;> simp [color, hu, hv]
    rw [he u (Or.inl hu)]
    exact (hslots _ _ hfmem).1 hcol
  · intro u hu
    have hfmem := hf ⟨u, Or.inr hu⟩
    have hcol : color ⟨u, Or.inr hu⟩ ≠ 1 := by
      by_cases hv : C.Adj x u.1 <;> simp [color, hu, hv]
    rw [he u (Or.inr hu)]
    exact (hslots _ _ hfmem).2 hcol

lemma pair_union {N : ℕ} (C : SimpleGraph (Fin N)) (S : Finset (Fin N))
    (hS : S.card = 10) (hind : C.IsIndepSet (S : Set (Fin N)))
    (x y : Fin N) (hx : x ∉ S) (hy : y ∉ S) (hxy : x ≠ y)
    (hnot : ¬ C.Adj x y)
    (hunion : ((S.filter (C.Adj x)) ∪ (S.filter (C.Adj y))).card ≤ 5) : found C := by
  classical
  let R := {i : Fin 12 // i ≠ (3 : Fin 12) ∧ i ≠ (5 : Fin 12)}
  let holes : Finset R := Finset.univ.filter fun i => allowed 3 i.1 && allowed 5 i.1
  have hholes : holes.card = 5 := by decide
  let U := {u : S // C.Adj x u.1 ∨ C.Adj y u.1}
  let T := (S.filter (C.Adj x)) ∪ (S.filter (C.Adj y))
  let toT : U → T := fun u => ⟨u.1.1, by
    rcases u.2 with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨u.1.2, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨u.1.2, h⟩)⟩
  have hinj : Function.Injective toT := by
    intro u v huv
    have hv : u.1.1 = v.1.1 := congrArg (fun t : T => t.1) huv
    exact Subtype.ext (Subtype.ext hv)
  have hcard : Fintype.card U ≤ Fintype.card holes := by
    have h := Fintype.card_le_of_injective toT hinj
    have h' : Fintype.card U ≤ T.card := by simpa using h
    simpa [hholes] using h'.trans hunion
  let f : U ↪ R :=
    (Fintype.equivFin U).toEmbedding.trans
      ((Fin.castLEEmb hcard).trans
        ((Fintype.equivFin holes).symm.toEmbedding.trans (Function.Embedding.subtype _)))
  have hf (u : U) : f u ∈ holes :=
    ((Fintype.equivFin holes).symm (Fin.castLEEmb hcard ((Fintype.equivFin U) u))).2
  obtain ⟨e, he⟩ := extend_partial
    (show Fintype.card S = Fintype.card R by
      rw [Fintype.card_coe, hS]
      decide)
    (fun u : S => C.Adj x u.1 ∨ C.Adj y u.1) f
  apply assemble C S hind x y hx hy hxy 3 5 (by decide) e
  · intro h
    exact (hnot h).elim
  · intro u hu
    rw [he u (Or.inl hu)]
    exact (Bool.and_eq_true_iff.mp (Finset.mem_filter.mp (hf ⟨u, Or.inl hu⟩)).2).1
  · intro u hu
    rw [he u (Or.inr hu)]
    exact (Bool.and_eq_true_iff.mp (Finset.mem_filter.mp (hf ⟨u, Or.inr hu⟩)).2).2

lemma nonadj_of_inter_pos {N : ℕ} (C : SimpleGraph (Fin N)) (ht : C.CliqueFree 3)
    (S : Finset (Fin N)) (x y : Fin N)
    (hpos : 0 < ((S.filter (C.Adj x)) ∩ (S.filter (C.Adj y))).card) :
    ¬ C.Adj x y := by
  classical
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
  obtain ⟨hx, hy⟩ := Finset.mem_inter.mp hz
  intro hxy
  exact C.isIndepSet_neighborSet_of_triangleFree ht z
    (Finset.mem_filter.mp hx).2.symm (Finset.mem_filter.mp hy).2.symm hxy.ne hxy

lemma pair_zero {N : ℕ} (C : SimpleGraph (Fin N)) (S : Finset (Fin N))
    (hS : S.card = 10) (hind : C.IsIndepSet (S : Set (Fin N)))
    (x y : Fin N) (hx : x ∉ S) (hy : y ∉ S) (hxy : x ≠ y)
    (hdx : (S.filter (C.Adj x)).card ≤ 3) (hdy : (S.filter (C.Adj y)).card ≤ 4)
    (hi : ((S.filter (C.Adj x)) ∩ (S.filter (C.Adj y))).card = 0) : found C := by
  classical
  let R := {i : Fin 12 // i ≠ (7 : Fin 12) ∧ i ≠ (3 : Fin 12)}
  let slots : Fin 3 → Finset R :=
    ![∅, {⟨5, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩},
      {⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩}]
  apply pair_by_slots C S hS hind x y hx hy hxy 7 3 (by decide) (by decide) slots
  · unfold Pairwise
    decide
  · simpa [slots] using hi.le
  · have h := (Finset.card_le_card (Finset.sdiff_subset :
        (S.filter (C.Adj x)) \ (S.filter (C.Adj y)) ⊆ S.filter (C.Adj x))).trans hdx
    simpa [slots] using h
  · have h := (Finset.card_le_card (Finset.sdiff_subset :
        (S.filter (C.Adj y)) \ (S.filter (C.Adj x)) ⊆ S.filter (C.Adj y))).trans hdy
    simpa [slots] using h
  · decide
  · intro _
    decide

lemma pair_one {N : ℕ} (C : SimpleGraph (Fin N)) (ht : C.CliqueFree 3)
    (S : Finset (Fin N)) (hS : S.card = 10) (hind : C.IsIndepSet (S : Set (Fin N)))
    (x y : Fin N) (hx : x ∉ S) (hy : y ∉ S) (hxy : x ≠ y)
    (hdx : (S.filter (C.Adj x)).card ≤ 3) (hdy : (S.filter (C.Adj y)).card ≤ 4)
    (hi : ((S.filter (C.Adj x)) ∩ (S.filter (C.Adj y))).card = 1) : found C := by
  classical
  let R := {i : Fin 12 // i ≠ (4 : Fin 12) ∧ i ≠ (7 : Fin 12)}
  let slots : Fin 3 → Finset R :=
    ![{⟨3, by decide⟩}, {⟨1, by decide⟩, ⟨10, by decide⟩},
      {⟨5, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩}]
  apply pair_by_slots C S hS hind x y hx hy hxy 4 7 (by decide) (by decide) slots
  · unfold Pairwise
    decide
  · simpa [slots] using hi.le
  · have h : ((S.filter (C.Adj x)) \ (S.filter (C.Adj y))).card ≤ 2 := by
      rw [Finset.card_sdiff, Finset.inter_comm, hi]
      omega
    simpa [slots] using h
  · have h : ((S.filter (C.Adj y)) \ (S.filter (C.Adj x))).card ≤ 3 := by
      rw [Finset.card_sdiff, hi]
      omega
    simpa [slots] using h
  · decide
  · intro h
    exact (nonadj_of_inter_pos C ht S x y (by omega) h).elim

lemma pair_two {N : ℕ} (C : SimpleGraph (Fin N)) (ht : C.CliqueFree 3)
    (S : Finset (Fin N)) (hS : S.card = 10) (hind : C.IsIndepSet (S : Set (Fin N)))
    (x y : Fin N) (hx : x ∉ S) (hy : y ∉ S) (hxy : x ≠ y)
    (hdx : (S.filter (C.Adj x)).card ≤ 4) (hdy : (S.filter (C.Adj y)).card ≤ 4)
    (hi : ((S.filter (C.Adj x)) ∩ (S.filter (C.Adj y))).card = 2) : found C := by
  classical
  let R := {i : Fin 12 // i ≠ (4 : Fin 12) ∧ i ≠ (7 : Fin 12)}
  let slots : Fin 3 → Finset R :=
    ![{⟨3, by decide⟩, ⟨5, by decide⟩}, {⟨1, by decide⟩, ⟨10, by decide⟩},
      {⟨8, by decide⟩, ⟨9, by decide⟩}]
  apply pair_by_slots C S hS hind x y hx hy hxy 4 7 (by decide) (by decide) slots
  · unfold Pairwise
    decide
  · simpa [slots] using hi.le
  · have h : ((S.filter (C.Adj x)) \ (S.filter (C.Adj y))).card ≤ 2 := by
      rw [Finset.card_sdiff, Finset.inter_comm, hi]
      omega
    simpa [slots] using h
  · have h : ((S.filter (C.Adj y)) \ (S.filter (C.Adj x))).card ≤ 2 := by
      rw [Finset.card_sdiff, hi]
      omega
    simpa [slots] using h
  · decide
  · intro h
    exact (nonadj_of_inter_pos C ht S x y (by omega) h).elim

lemma pair_small {N : ℕ} (C : SimpleGraph (Fin N)) (ht : C.CliqueFree 3)
    (S : Finset (Fin N)) (hS : S.card = 10) (hind : C.IsIndepSet (S : Set (Fin N)))
    (x y : Fin N) (hx : x ∉ S) (hy : y ∉ S) (hxy : x ≠ y)
    (hdx : (S.filter (C.Adj x)).card ≤ 3) (hdy : (S.filter (C.Adj y)).card ≤ 4) : found C := by
  classical
  by_cases h0 : ((S.filter (C.Adj x)) ∩ (S.filter (C.Adj y))).card = 0
  · exact pair_zero C S hS hind x y hx hy hxy hdx hdy h0
  by_cases h1 : ((S.filter (C.Adj x)) ∩ (S.filter (C.Adj y))).card = 1
  · exact pair_one C ht S hS hind x y hx hy hxy hdx hdy h1
  have hi : 2 ≤ ((S.filter (C.Adj x)) ∩ (S.filter (C.Adj y))).card := by omega
  apply pair_union C S hS hind x y hx hy hxy
    (nonadj_of_inter_pos C ht S x y (by omega))
  have hc := Finset.card_union_add_card_inter (S.filter (C.Adj x)) (S.filter (C.Adj y))
  omega

lemma pair_overlap {N : ℕ} (C : SimpleGraph (Fin N)) (ht : C.CliqueFree 3)
    (S : Finset (Fin N)) (hS : S.card = 10) (hind : C.IsIndepSet (S : Set (Fin N)))
    (x y : Fin N) (hx : x ∉ S) (hy : y ∉ S) (hxy : x ≠ y)
    (hdx : (S.filter (C.Adj x)).card ≤ 4) (hdy : (S.filter (C.Adj y)).card ≤ 4)
    (hi : 2 ≤ ((S.filter (C.Adj x)) ∩ (S.filter (C.Adj y))).card) : found C := by
  classical
  by_cases h2 : ((S.filter (C.Adj x)) ∩ (S.filter (C.Adj y))).card = 2
  · exact pair_two C ht S hS hind x y hx hy hxy hdx hdy h2
  apply pair_union C S hS hind x y hx hy hxy
    (nonadj_of_inter_pos C ht S x y (by omega))
  have hc := Finset.card_union_add_card_inter (S.filter (C.Adj x)) (S.filter (C.Adj y))
  omega

end OMA.H3Pair

namespace OMA.H3Structure

open Finset SimpleGraph
open scoped Classical

lemma structure_of_pair_rules {N : ℕ} (C : SimpleGraph (Fin N)) (ht : C.CliqueFree 3)
    (S : Finset (Fin N)) (hS : S.card = 10)
    (uSmall : ∀ x ∉ S, ∀ y ∉ S, x ≠ y → ¬ C.Adj x y →
      ((S.filter (C.Adj x)) ∪ (S.filter (C.Adj y))).card ≤ 5 → False)
    (dSmall : ∀ x ∉ S, ∀ y ∉ S, x ≠ y →
      (S.filter (C.Adj x)).card ≤ 3 → (S.filter (C.Adj y)).card ≤ 4 → False)
    (overlap : ∀ x ∉ S, ∀ y ∉ S, x ≠ y →
      (S.filter (C.Adj x)).card ≤ 4 → (S.filter (C.Adj y)).card ≤ 4 →
      2 ≤ ((S.filter (C.Adj x)) ∩ (S.filter (C.Adj y))).card → False) :
    ∀ v w x : {i : Fin N // i ∉ S},
      C.Adj v.1 w.1 → C.Adj v.1 x.1 →
      (∃ y : {i : Fin N // i ∉ S}, C.Adj w.1 y.1 ∧ y ≠ v) →
      (∃ z : {i : Fin N // i ∉ S}, C.Adj x.1 z.1 ∧ z ≠ v) → w = x := by
  classical
  let hood (v : Fin N) := S.filter (C.Adj v)
  have union_bound (v w x : Fin N) (hvw : C.Adj v w) (hvx : C.Adj v x) :
      ((hood w) ∪ (hood x)).card ≤ 10 - (hood v).card := by
    have hsub : hood w ∪ hood x ⊆ S \ hood v := by
      intro t htmem
      rcases Finset.mem_union.mp htmem with htw | htx
      · obtain ⟨htS, hwt⟩ := Finset.mem_filter.mp htw
        refine Finset.mem_sdiff.mpr ⟨htS, ?_⟩
        intro htv
        exact C.isIndepSet_neighborSet_of_triangleFree ht v hvw
          (Finset.mem_filter.mp htv).2 hwt.ne hwt
      · obtain ⟨htS, hxt⟩ := Finset.mem_filter.mp htx
        refine Finset.mem_sdiff.mpr ⟨htS, ?_⟩
        intro htv
        exact C.isIndepSet_neighborSet_of_triangleFree ht v hvx
          (Finset.mem_filter.mp htv).2 hxt.ne hxt
    have h := Finset.card_le_card hsub
    rwa [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hS] at h
  have deg_le_four (v w y : {i : Fin N // i ∉ S})
      (hwv : C.Adj w.1 v.1) (hwy : C.Adj w.1 y.1) (hyv : y ≠ v) :
      (hood w.1).card ≤ 4 := by
    by_contra h
    have hge : 5 ≤ (hood w.1).card := by omega
    have hsmall := union_bound w.1 v.1 y.1 hwv hwy
    have hne : v.1 ≠ y.1 := by
      intro heq
      exact hyv (Subtype.ext heq.symm)
    have hnot : ¬ C.Adj v.1 y.1 :=
      C.isIndepSet_neighborSet_of_triangleFree ht w.1 hwv hwy hne
    exact uSmall v.1 v.2 y.1 y.2 hne hnot (by change (hood v.1 ∪ hood y.1).card ≤ 5; omega)
  intro v w x hvw hvx hwy hxz
  obtain ⟨y, hwy, hyv⟩ := hwy
  obtain ⟨z, hxz, hzv⟩ := hxz
  by_contra hwx
  have hne : w.1 ≠ x.1 := fun h => hwx (Subtype.ext h)
  have hw4 := deg_le_four v w y hvw.symm hwy hyv
  have hx4 := deg_le_four v x z hvx.symm hxz hzv
  have hwge : 4 ≤ (hood w.1).card := by
    by_contra h
    exact dSmall w.1 w.2 x.1 x.2 hne (by change (hood w.1).card ≤ 3; omega) hx4
  have hxge : 4 ≤ (hood x.1).card := by
    by_contra h
    exact dSmall x.1 x.2 w.1 w.2 hne.symm (by change (hood x.1).card ≤ 3; omega) hw4
  have hvge : 4 ≤ (hood v.1).card := by
    by_contra h
    exact dSmall v.1 v.2 w.1 w.2 hvw.ne (by change (hood v.1).card ≤ 3; omega) hw4
  have hcard := Finset.card_union_add_card_inter (hood w.1) (hood x.1)
  have hbound := union_bound v.1 w.1 x.1 hvw hvx
  apply overlap w.1 w.2 x.1 x.2 hne hw4 hx4
  change 2 ≤ (hood w.1 ∩ hood x.1).card
  omega

end OMA.H3Structure
namespace OMA.H3Pair

open scoped Classical

lemma centers_of_no_found {N : ℕ} (C : SimpleGraph (Fin N)) (ht : C.CliqueFree 3)
    (S : Finset (Fin N)) (hS : S.card = 10)
    (hind : C.IsIndepSet (S : Set (Fin N))) (hno : ¬ found C) :
    ∀ v w x : {i : Fin N // i ∉ S},
      C.Adj v.1 w.1 → C.Adj v.1 x.1 →
      (∃ y : {i : Fin N // i ∉ S}, C.Adj w.1 y.1 ∧ y ≠ v) →
      (∃ z : {i : Fin N // i ∉ S}, C.Adj x.1 z.1 ∧ z ≠ v) → w = x := by
  apply OMA.H3Structure.structure_of_pair_rules C ht S hS
  · intro x hx y hy hxy hnot hu
    exact hno (pair_union C S hS hind x y hx hy hxy hnot hu)
  · intro x hx y hy hxy hd1 hd2
    exact hno (pair_small C ht S hS hind x y hx hy hxy hd1 hd2)
  · intro x hx y hy hxy hd1 hd2 hi
    exact hno (pair_overlap C ht S hS hind x y hx hy hxy hd1 hd2 hi)

end OMA.H3Pair

namespace LTSForest13

def typeSize (s : ℕ × ℕ) : ℕ :=
  if s.2 = 0 then s.1 + 1 else s.1 + s.2 + 2

def upperEdge (s : ℕ × ℕ) (i j : ℕ) : Prop :=
  i < j ∧ if s.2 = 0 then i = 0 else
    (i = 0 ∧ j ≤ s.1 + 1) ∨ (i = 1 ∧ s.1 + 2 ≤ j)

def shapeGraph (s : ℕ × ℕ) : SimpleGraph (Fin (typeSize s)) where
  Adj i j := upperEdge s i.val j.val ∨ upperEdge s j.val i.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by intro i h; rcases h with h | h <;> exact Nat.lt_irrefl _ h.1⟩

def forestSize : List (ℕ × ℕ) → ℕ
  | [] => 0
  | s :: ss => typeSize s + forestSize ss

abbrev forestV : List (ℕ × ℕ) → Type
  | [] => Empty
  | s :: ss => Fin (typeSize s) ⊕ forestV ss

def forestG : (ss : List (ℕ × ℕ)) → SimpleGraph (forestV ss)
  | [] => ⊥
  | s :: ss => SimpleGraph.sum (shapeGraph s) (forestG ss)

def flattenEquiv : (ss : List (ℕ × ℕ)) → forestV ss ≃ Fin (forestSize ss)
  | [] =>
    { toFun := Empty.elim
      invFun := Fin.elim0
      left_inv := by intro x; cases x
      right_inv := by intro x; exact Fin.elim0 x }
  | s :: ss => (Equiv.sumCongr (Equiv.refl _) (flattenEquiv ss)).trans finSumFinEquiv

def flatAdj : List (ℕ × ℕ) → ℕ → ℕ → Prop
  | [], _, _ => False
  | s :: ss, i, j =>
    if i < typeSize s ∧ j < typeSize s then
      upperEdge s i j ∨ upperEdge s j i
    else if typeSize s ≤ i ∧ typeSize s ≤ j then
      flatAdj ss (i - typeSize s) (j - typeSize s)
    else False

instance flatAdjDecidable : (ss : List (ℕ × ℕ)) → (i j : ℕ) → Decidable (flatAdj ss i j)
  | [], _, _ => inferInstanceAs (Decidable False)
  | s :: ss, i, j => by
    unfold flatAdj
    haveI : Decidable (flatAdj ss (i - typeSize s) (j - typeSize s)) :=
      flatAdjDecidable ss _ _
    unfold upperEdge
    infer_instance

def catalog : List (ℕ × ℕ) :=
  [(0,0), (1,0), (2,0), (1,1), (3,0), (2,1), (4,0), (2,2), (3,1), (5,0),
   (3,2), (4,1), (6,0), (3,3), (4,2), (5,1), (7,0), (4,3), (5,2), (6,1),
   (8,0), (4,4), (5,3), (6,2), (7,1), (9,0), (5,4), (6,3), (7,2), (8,1),
   (10,0), (5,5), (6,4), (7,3), (8,2), (9,1), (11,0), (10,1), (6,5),
   (7,4), (8,3), (9,2), (12,0)]

def decode (i : ℕ) : ℕ × ℕ := catalog.getD i (0,0)

def weight (i : ℕ) : ℕ := typeSize (decode i)

def enumForests : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, n, _ => if n = 0 then [[]] else []
  | fuel + 1, n, lo =>
    if n = 0 then [[]] else
      (List.range 43).flatMap fun i =>
        if lo ≤ i ∧ weight i ≤ n then
          (enumForests fuel (n - weight i) i).map (i :: ·)
        else []

end LTSForest13

namespace LTSForest13

theorem weight_pos (i : ℕ) : 0 < weight i := by
  unfold weight typeSize
  split <;> omega

theorem length_le_weight_sum (xs : List ℕ) : xs.length ≤ (xs.map weight).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have := weight_pos a
    omega

theorem enum_complete (fuel n lo : ℕ) (xs : List ℕ)
    (hlen : xs.length ≤ fuel)
    (hsort : xs.Pairwise (· ≤ ·))
    (hbound : ∀ a ∈ xs, a < 43)
    (hlow : ∀ a ∈ xs, lo ≤ a)
    (hsum : (xs.map weight).sum = n) : xs ∈ enumForests fuel n lo := by
  induction fuel generalizing n lo xs with
  | zero =>
    have hxs : xs = [] := List.length_eq_zero_iff.mp (by omega)
    subst xs
    have hn : n = 0 := by simpa using hsum.symm
    subst n
    simp [enumForests]
  | succ fuel ih =>
    cases xs with
    | nil =>
      have hn : n = 0 := by simpa using hsum.symm
      subst n
      simp [enumForests]
    | cons a xs =>
      have hsum' : weight a + (xs.map weight).sum = n := by simpa using hsum
      have hpos := weight_pos a
      have hn : n ≠ 0 := by omega
      have ha : a < 43 := hbound a (List.mem_cons_self ..)
      have hguard : lo ≤ a ∧ weight a ≤ n :=
        ⟨hlow a (List.mem_cons_self ..), by omega⟩
      have hlen' : xs.length ≤ fuel := by simpa using hlen
      have hp := List.pairwise_cons.mp hsort
      have htail : xs ∈ enumForests fuel (n - weight a) a :=
        ih (n - weight a) a xs hlen' hp.2
          (fun b hb => hbound b (List.mem_cons_of_mem a hb)) hp.1 (by omega)
      simp only [enumForests, if_neg hn]
      apply List.mem_flatMap.mpr
      refine ⟨a, List.mem_range.mpr ha, ?_⟩
      rw [if_pos hguard]
      exact List.mem_map.mpr ⟨xs, htail, rfl⟩

theorem enum_complete_thirteen (xs : List ℕ)
    (hsort : xs.Pairwise (· ≤ ·))
    (hbound : ∀ a ∈ xs, a < 43)
    (hsum : (xs.map weight).sum = 13) : xs ∈ enumForests 13 13 0 :=
  enum_complete 13 13 0 xs (by rw [← hsum]; exact length_le_weight_sum xs)
    hsort hbound (by intro a _; exact Nat.zero_le a) hsum

end LTSForest13

namespace LTSForest13

instance forestFintype (ss : List (ℕ × ℕ)) : Fintype (forestV ss) :=
  Fintype.ofEquiv (Fin (forestSize ss)) (flattenEquiv ss).symm

theorem card_forestV (ss : List (ℕ × ℕ)) : Fintype.card (forestV ss) = forestSize ss := by
  rw [Fintype.card_congr (flattenEquiv ss), Fintype.card_fin]

@[simp] theorem flatten_inl_val (s : ℕ × ℕ) (ss : List (ℕ × ℕ))
    (i : Fin (typeSize s)) :
    (flattenEquiv (s :: ss) (Sum.inl i)).val = i.val := rfl

@[simp] theorem flatten_inr_val (s : ℕ × ℕ) (ss : List (ℕ × ℕ))
    (i : forestV ss) :
    (flattenEquiv (s :: ss) (Sum.inr i)).val = typeSize s + (flattenEquiv ss i).val := rfl

theorem flatten_adj (ss : List (ℕ × ℕ)) (x y : forestV ss) :
    (forestG ss).Adj x y ↔ flatAdj ss (flattenEquiv ss x).val (flattenEquiv ss y).val := by
  induction ss with
  | nil => cases x
  | cons s ss ih =>
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        change (shapeGraph s).Adj x y ↔ flatAdj (s :: ss) x.val y.val
        rw [flatAdj, if_pos ⟨x.isLt, y.isLt⟩]
        rfl
      | inr y =>
        change (false = true) ↔ flatAdj (s :: ss) x.val (typeSize s + (flattenEquiv ss y).val)
        simp [flatAdj]
    | inr x =>
      cases y with
      | inl y =>
        change (false = true) ↔ flatAdj (s :: ss) (typeSize s + (flattenEquiv ss x).val) y.val
        simp [flatAdj]
      | inr y =>
        change (forestG ss).Adj x y ↔ flatAdj (s :: ss)
          (typeSize s + (flattenEquiv ss x).val) (typeSize s + (flattenEquiv ss y).val)
        have h1 : ¬ (typeSize s + (flattenEquiv ss x).val < typeSize s ∧
          typeSize s + (flattenEquiv ss y).val < typeSize s) := by omega
        have h2 : typeSize s ≤ typeSize s + (flattenEquiv ss x).val ∧
          typeSize s ≤ typeSize s + (flattenEquiv ss y).val := by constructor <;> omega
        rw [flatAdj, if_neg h1, if_pos h2]
        simpa using ih x y

theorem forestSize_map_decode (xs : List ℕ) :
    forestSize (xs.map decode) = (xs.map weight).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [forestSize, weight, ih]

end LTSForest13

namespace LTSForest13

def swapIso (a b : ℕ × ℕ) (ss : List (ℕ × ℕ)) :
    forestG (a :: b :: ss) ≃g forestG (b :: a :: ss) :=
  (SimpleGraph.Iso.sumAssoc (G := shapeGraph a) (H := shapeGraph b) (I := forestG ss)).symm.trans
    ((SimpleGraph.Iso.sumCongr
      (SimpleGraph.Iso.sumComm (G := shapeGraph a) (H := shapeGraph b))
      (SimpleGraph.Iso.refl (G := forestG ss))).trans
      (SimpleGraph.Iso.sumAssoc (G := shapeGraph b) (H := shapeGraph a) (I := forestG ss)))

theorem forest_perm_iso {ss ts : List (ℕ × ℕ)} (h : ss.Perm ts) :
    Nonempty (forestG ss ≃g forestG ts) := by
  induction h with
  | nil => exact ⟨SimpleGraph.Iso.refl⟩
  | cons a h ih =>
    obtain ⟨e⟩ := ih
    exact ⟨SimpleGraph.Iso.sumCongr (SimpleGraph.Iso.refl (G := shapeGraph a)) e⟩
  | swap a b ss => exact ⟨swapIso b a ss⟩
  | trans h1 h2 ih1 ih2 =>
    obtain ⟨e1⟩ := ih1
    obtain ⟨e2⟩ := ih2
    exact ⟨e1.trans e2⟩

end LTSForest13

namespace LTSForest13

def certMap (n : ℕ) (i : Fin 12) : Fin 13 :=
  ⟨(n / 13 ^ i.val) % 13, Nat.mod_lt _ (by decide)⟩

def GoodCertificate (c : List ℕ × (Fin 12 → Fin 13)) : Prop :=
  Function.Injective c.2 ∧ ∀ i j : Fin 12, i < j →
    (14855280693082744087392632874 : ℕ).testBit (i.val * 12 + j.val) = false →
    ¬ flatAdj (c.1.map decode) (c.2 i).val (c.2 j).val

instance goodCertificateDecidable (c : List ℕ × (Fin 12 → Fin 13)) :
    Decidable (GoodCertificate c) := by
  unfold GoodCertificate Function.Injective
  infer_instance

def data00 : List (List ℕ × (Fin 12 → Fin 13)) :=
  [([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], certMap 23136292864686),
   ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], certMap 22986946165183),
   ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2], certMap 23124804657032),
   ([0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], certMap 19103931978285),
   ([0, 0, 0, 0, 0, 0, 0, 0, 0, 3], certMap 20896092372321),
   ([0, 0, 0, 0, 0, 0, 0, 0, 0, 4], certMap 23135409156405),
   ([0, 0, 0, 0, 0, 0, 0, 0, 1, 2], certMap 23101828241864),
   ([0, 0, 0, 0, 0, 0, 0, 0, 5], certMap 21171809356018),
   ([0, 0, 0, 0, 0, 0, 0, 0, 6], certMap 23136224887126),
   ([0, 0, 0, 0, 0, 0, 0, 1, 1, 1], certMap 15220917821963)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem data00_valid : ∀ c ∈ data00, GoodCertificate c := by decide

def data01 : List (List ℕ × (Fin 12 → Fin 13)) :=
  [([0, 0, 0, 0, 0, 0, 0, 1, 3], certMap 20597399003877),
   ([0, 0, 0, 0, 0, 0, 0, 1, 4], certMap 23133641739969),
   ([0, 0, 0, 0, 0, 0, 0, 2, 2], certMap 17300283403127),
   ([0, 0, 0, 0, 0, 0, 0, 7], certMap 19230302289011),
   ([0, 0, 0, 0, 0, 0, 0, 8], certMap 21193018354763),
   ([0, 0, 0, 0, 0, 0, 0, 9], certMap 23136287635643),
   ([0, 0, 0, 0, 0, 0, 1, 1, 2], certMap 23078851850216),
   ([0, 0, 0, 0, 0, 0, 1, 5], certMap 21148832971090),
   ([0, 0, 0, 0, 0, 0, 1, 6], certMap 23136088932118),
   ([0, 0, 0, 0, 0, 0, 2, 3], certMap 15358776311784)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem data01_valid : ∀ c ∈ data01, GoodCertificate c := by decide

def data02 : List (List ℕ × (Fin 12 → Fin 13)) :=
  [([0, 0, 0, 0, 0, 0, 2, 4], certMap 23132758049433),
   ([0, 0, 0, 0, 0, 0, 10], certMap 19251511287756),
   ([0, 0, 0, 0, 0, 0, 11], certMap 21194649816204),
   ([0, 0, 0, 0, 0, 0, 12], certMap 23136292462452),
   ([0, 0, 0, 0, 0, 1, 1, 1, 1], certMap 11337908832985),
   ([0, 0, 0, 0, 0, 1, 1, 3], certMap 20298710769849),
   ([0, 0, 0, 0, 0, 1, 1, 4], certMap 23131874344701),
   ([0, 0, 0, 0, 0, 1, 2, 2], certMap 17277309249743),
   ([0, 0, 0, 0, 0, 1, 7], certMap 19207328135627),
   ([0, 0, 0, 0, 0, 1, 8], certMap 21191250968399)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem data02_valid : ∀ c ∈ data02, GoodCertificate c := by decide

def data03 : List (List ℕ × (Fin 12 → Fin 13)) :=
  [([0, 0, 0, 0, 0, 1, 9], certMap 23136277177655),
   ([0, 0, 0, 0, 0, 2, 5], certMap 21137349238894),
   ([0, 0, 0, 0, 0, 2, 6], certMap 23136020970106),
   ([0, 0, 0, 0, 0, 3, 3], certMap 13130067601777),
   ([0, 0, 0, 0, 0, 3, 4], certMap 23131874342673),
   ([0, 0, 0, 0, 0, 4, 4], certMap 15369384921913),
   ([0, 0, 0, 0, 0, 13], certMap 17310008307169),
   ([0, 0, 0, 0, 0, 14], certMap 19253142749197),
   ([0, 0, 0, 0, 0, 15], certMap 21194775313237),
   ([0, 0, 0, 0, 0, 16], certMap 23136292833745)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem data03_valid : ∀ c ∈ data03, GoodCertificate c := by decide

def data04 : List (List ℕ × (Fin 12 → Fin 13)) :=
  [([0, 0, 0, 0, 1, 1, 1, 2], certMap 23055879433448),
   ([0, 0, 0, 0, 1, 1, 5], certMap 21125861690002),
   ([0, 0, 0, 0, 1, 1, 6], certMap 23135952995926),
   ([0, 0, 0, 0, 1, 2, 3], certMap 15335802300360),
   ([0, 0, 0, 0, 1, 2, 4], certMap 23130992523333),
   ([0, 0, 0, 0, 1, 10], certMap 19249745761656),
   ([0, 0, 0, 0, 1, 11], certMap 21194513891100),
   ([0, 0, 0, 0, 1, 12], certMap 23136291658068),
   ([0, 0, 0, 0, 2, 2, 2], certMap 22388679798206),
   ([0, 0, 0, 0, 2, 7], certMap 22982531756123)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem data04_valid : ∀ c ∈ data04, GoodCertificate c := by decide

def data05 : List (List ℕ × (Fin 12 → Fin 13)) :=
  [([0, 0, 0, 0, 2, 8], certMap 21190371733379),
   ([0, 0, 0, 0, 2, 9], certMap 23136271961963),
   ([0, 0, 0, 0, 3, 5], certMap 21125861687974),
   ([0, 0, 0, 0, 3, 6], certMap 23135952993898),
   ([0, 0, 0, 0, 4, 5], certMap 13427877830570),
   ([0, 0, 0, 0, 4, 6], certMap 23135955249034),
   ([0, 0, 0, 0, 17], certMap 17311639768610),
   ([0, 0, 0, 0, 18], certMap 19253268246230),
   ([0, 0, 0, 0, 19], certMap 21194784966854),
   ([0, 0, 0, 0, 20], certMap 23136292862306)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem data05_valid : ∀ c ∈ data05, GoodCertificate c := by decide

def data06 : List (List ℕ × (Fin 12 → Fin 13)) :=
  [([0, 0, 0, 1, 1, 1, 1, 1], certMap 7465446050379),
   ([0, 0, 0, 1, 1, 1, 3], certMap 20010505255653),
   ([0, 0, 0, 1, 1, 1, 4], certMap 23130110526825),
   ([0, 0, 0, 1, 1, 2, 2], certMap 17043126357371),
   ([0, 0, 0, 1, 1, 7], certMap 18845891250779),
   ([0, 0, 0, 1, 1, 8], certMap 21189488655299),
   ([0, 0, 0, 1, 1, 9], certMap 23136266736131),
   ([0, 0, 0, 1, 2, 5], certMap 21475807198474),
   ([0, 0, 0, 1, 2, 6], certMap 23135886533986),
   ([0, 0, 0, 1, 3, 3], certMap 12838348175389)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem data06_valid : ∀ c ∈ data06, GoodCertificate c := by decide

def data07 : List (List ℕ × (Fin 12 → Fin 13)) :=
  [([0, 0, 0, 1, 3, 4], certMap 23130108930141),
   ([0, 0, 0, 1, 4, 4], certMap 8350770195049),
   ([0, 0, 0, 1, 13], certMap 8500048916989),
   ([0, 0, 0, 1, 14], certMap 19253008313077),
   ([0, 0, 0, 1, 15], certMap 21194764884985),
   ([0, 0, 0, 1, 16], certMap 23136292771933),
   ([0, 0, 0, 2, 2, 3], certMap 20447173075959),
   ([0, 0, 0, 2, 2, 4], certMap 16116524789745),
   ([0, 0, 0, 2, 10], certMap 22986610407348),
   ([0, 0, 0, 2, 11], certMap 21194450384604)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem data07_valid : ∀ c ∈ data07, GoodCertificate c := by decide

def data08 : List (List ℕ × (Fin 12 → Fin 13)) :=
  [([0, 0, 0, 2, 12], certMap 23136291266988),
   ([0, 0, 0, 3, 7], certMap 19673044871639),
   ([0, 0, 0, 3, 8], certMap 21189488653271),
   ([0, 0, 0, 3, 9], certMap 23136266734103),
   ([0, 0, 0, 4, 7], certMap 11486371108323),
   ([0, 0, 0, 4, 8], certMap 23135887272995),
   ([0, 0, 0, 4, 9], certMap 23136268618115),
   ([0, 0, 0, 5, 5], certMap 11772692736579),
   ([0, 0, 0, 5, 6], certMap 23135887272826),
   ([0, 0, 0, 6, 6], certMap 22538904605139)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem data08_valid : ∀ c ∈ data08, GoodCertificate c := by decide

def data09 : List (List ℕ × (Fin 12 → Fin 13)) :=
  [([0, 0, 0, 21], certMap 22688246074923),
   ([0, 0, 0, 22], certMap 17311765265643),
   ([0, 0, 0, 23], certMap 19253277899847),
   ([0, 0, 0, 24], certMap 21194785709439),
   ([0, 0, 0, 25], certMap 23136292864503),
   ([0, 0, 1, 1, 1, 1, 2], certMap 23040818984900),
   ([0, 0, 1, 1, 1, 5], certMap 21113310039694),
   ([0, 0, 1, 1, 1, 6], certMap 23135820239638),
   ([0, 0, 1, 1, 2, 3], certMap 15317227939620),
   ([0, 0, 1, 1, 2, 4], certMap 22320087982653)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem data09_valid : ∀ c ∈ data09, GoodCertificate c := by decide

def data10 : List (List ℕ × (Fin 12 → Fin 13)) :=
  [([0, 0, 1, 1, 10], certMap 18712926743232),
   ([0, 0, 1, 1, 11], certMap 21194383008684),
   ([0, 0, 1, 1, 12], certMap 23136290867796),
   ([0, 0, 1, 2, 2, 2], certMap 21987272765270),
   ([0, 0, 1, 2, 7], certMap 22032953678675),
   ([0, 0, 1, 2, 8], certMap 21481516911287),
   ([0, 0, 1, 2, 9], certMap 23136262651415),
   ([0, 0, 1, 3, 5], certMap 21113308443010),
   ([0, 0, 1, 3, 6], certMap 23135818642954),
   ([0, 0, 1, 4, 5], certMap 13026470797634)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem data10_valid : ∀ c ∈ data10, GoodCertificate c := by decide

def data11 : List (List ℕ × (Fin 12 → Fin 13)) :=
  [([0, 0, 1, 4, 6], certMap 7156162060714),
   ([0, 0, 1, 17], certMap 6708139516850),
   ([0, 0, 1, 18], certMap 19253258935682),
   ([0, 0, 1, 19], certMap 21194784192038),
   ([0, 0, 1, 20], certMap 23136292857602),
   ([0, 0, 2, 2, 5], certMap 14324296703758),
   ([0, 0, 2, 2, 6], certMap 14324803261654),
   ([0, 0, 2, 3, 3], certMap 8717776123828),
   ([0, 0, 2, 3, 4], certMap 14324296675197),
   ([0, 0, 2, 4, 4], certMap 15347316751165)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem data11_valid : ∀ c ∈ data11, GoodCertificate c := by decide

def data12 : List (List ℕ × (Fin 12 → Fin 13)) :=
  [([0, 0, 2, 13], certMap 17277340463857),
   ([0, 0, 2, 14], certMap 22986924147553),
   ([0, 0, 2, 15], certMap 21194764124809),
   ([0, 0, 2, 16], certMap 23136292749949),
   ([0, 0, 3, 10], certMap 19677939225024),
   ([0, 0, 3, 11], certMap 21194383006656),
   ([0, 0, 3, 12], certMap 23136290865768),
   ([0, 0, 4, 10], certMap 19299037145364),
   ([0, 0, 4, 11], certMap 23136263390424),
   ([0, 0, 4, 12], certMap 23136292378656)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem data12_valid : ∀ c ∈ data12, GoodCertificate c := by decide

def data13 : List (List ℕ × (Fin 12 → Fin 13)) :=
  [([0, 0, 5, 7], certMap 9527927144236),
   ([0, 0, 5, 8], certMap 21481517650127),
   ([0, 0, 5, 9], certMap 23136263390255),
   ([0, 0, 6, 7], certMap 11487186839044),
   ([0, 0, 6, 8], certMap 20597397511612),
   ([0, 0, 6, 9], certMap 12532676312039),
   ([0, 0, 26], certMap 22688255728372),
   ([0, 0, 27], certMap 17311774919260),
   ([0, 0, 28], certMap 19253278642432),
   ([0, 0, 29], certMap 21194785766560)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem data13_valid : ∀ c ∈ data13, GoodCertificate c := by decide

def data14 : List (List ℕ × (Fin 12 → Fin 13)) :=
  [([0, 0, 30], certMap 23136292864672),
   ([0, 1, 1, 1, 1, 1, 1], certMap 4697719548941),
   ([0, 1, 1, 1, 1, 3], certMap 20551372904973),
   ([0, 1, 1, 1, 1, 4], certMap 23135380597785),
   ([0, 1, 1, 1, 2, 2], certMap 16770922490579),
   ([0, 1, 1, 1, 7], certMap 18573687383987),
   ([0, 1, 1, 1, 8], certMap 21198082883927),
   ([0, 1, 1, 1, 9], certMap 23136259077023),
   ([0, 1, 1, 2, 5], certMap 20381597644738),
   ([0, 1, 1, 2, 6], certMap 22182731076706)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem data14_valid : ∀ c ∈ data14, GoodCertificate c := by decide

def data15 : List (List ℕ × (Fin 12 → Fin 13)) :=
  [([0, 1, 1, 3, 3], certMap 12827762554837),
   ([0, 1, 1, 3, 4], certMap 23131865088909),
   ([0, 1, 1, 4, 4], certMap 4226681922277),
   ([0, 1, 1, 13], certMap 4238164900885),
   ([0, 1, 1, 14], certMap 18575444342461),
   ([0, 1, 1, 15], certMap 21194759468845),
   ([0, 1, 1, 16], certMap 23136292721881),
   ([0, 1, 2, 2, 3], certMap 20447173075959),
   ([0, 1, 2, 2, 4], certMap 14749857291237),
   ([0, 1, 2, 10], certMap 21895534395504)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem data15_valid : ∀ c ∈ data15, GoodCertificate c := by decide

def data16 : List (List ℕ × (Fin 12 → Fin 13)) :=
  [([0, 1, 2, 11], certMap 21481955748672),
   ([0, 1, 2, 12], certMap 23136291238596),
   ([0, 1, 3, 7], certMap 19673044871639),
   ([0, 1, 3, 8], certMap 21198081287243),
   ([0, 1, 3, 9], certMap 23136257480339),
   ([0, 1, 4, 7], certMap 11486371108323),
   ([0, 1, 4, 8], certMap 5363996694683),
   ([0, 1, 4, 9], certMap 5364035080667),
   ([0, 1, 5, 5], certMap 11087667090807),
   ([0, 1, 5, 6], certMap 21907015517650)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem data16_valid : ∀ c ∈ data16, GoodCertificate c := by decide

def data17 : List (List ℕ × (Fin 12 → Fin 13)) :=
  [([0, 1, 6, 6], certMap 21861104778123),
   ([0, 1, 21], certMap 21872592582867),
   ([0, 1, 22], certMap 4915998429879),
   ([0, 1, 23], certMap 19253277871455),
   ([0, 1, 24], certMap 21194785677027),
   ([0, 1, 25], certMap 23136292864179),
   ([0, 2, 2, 2, 2], certMap 16679886175853),
   ([0, 2, 2, 7], certMap 12268321606295),
   ([0, 2, 2, 8], certMap 12532637895623),
   ([0, 2, 2, 9], certMap 12532676281607)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem data17_valid : ∀ c ∈ data17, GoodCertificate c := by decide

def data18 : List (List ℕ × (Fin 12 → Fin 13)) :=
  [([0, 2, 3, 5], certMap 12385806337282),
   ([0, 2, 3, 6], certMap 12532637867062),
   ([0, 2, 4, 5], certMap 13405809659822),
   ([0, 2, 4, 6], certMap 23055926984302),
   ([0, 2, 17], certMap 17265857628050),
   ([0, 2, 18], certMap 22986948279218),
   ([0, 2, 19], certMap 21194788256474),
   ([0, 2, 20], certMap 23136292861982),
   ([0, 3, 3, 3], certMap 6896374920869),
   ([0, 3, 3, 4], certMap 22595781964029)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem data18_valid : ∀ c ∈ data18, GoodCertificate c := by decide

def data19 : List (List ℕ × (Fin 12 → Fin 13)) :=
  [([0, 3, 4, 4], certMap 15366119322733),
   ([0, 3, 13], certMap 17306742707953),
   ([0, 3, 14], certMap 19678315685185),
   ([0, 3, 15], certMap 21194759466817),
   ([0, 3, 16], certMap 23136292719853),
   ([0, 4, 4, 4], certMap 7613783891681),
   ([0, 4, 13], certMap 17316712457449),
   ([0, 4, 14], certMap 19298974194709),
   ([0, 4, 15], certMap 23136291977605),
   ([0, 4, 16], certMap 23136292147957)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem data19_valid : ∀ c ∈ data19, GoodCertificate c := by decide

def data20 : List (List ℕ × (Fin 12 → Fin 13)) :=
  [([0, 5, 10], certMap 19299036744144),
   ([0, 5, 11], certMap 21481956487512),
   ([0, 5, 12], certMap 23136291977436),
   ([0, 6, 10], certMap 18655890789365),
   ([0, 6, 11], certMap 10740515715696),
   ([0, 6, 12], certMap 10740515715696),
   ([0, 7, 7], certMap 7650052275977),
   ([0, 7, 8], certMap 21198082168043),
   ([0, 7, 9], certMap 23136258361139),
   ([0, 8, 8], certMap 20597392741925)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem data20_valid : ∀ c ∈ data20, GoodCertificate c := by decide

def data21 : List (List ℕ × (Fin 12 → Fin 13)) :=
  [([0, 8, 9], certMap 10740515515775),
   ([0, 9, 9], certMap 11487927135329),
   ([0, 31], certMap 13429366611617),
   ([0, 32], certMap 22688255785325),
   ([0, 33], certMap 17311774976381),
   ([0, 34], certMap 19253278699553),
   ([0, 35], certMap 21194785770953),
   ([0, 36], certMap 23136292864685),
   ([1, 1, 1, 1, 1, 2], certMap 22319746382024),
   ([1, 1, 1, 1, 5], certMap 20519491429294)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem data21_valid : ∀ c ∈ data21, GoodCertificate c := by decide

def data22 : List (List ℕ × (Fin 12 → Fin 13)) :=
  [([1, 1, 1, 1, 6], certMap 23134545157594),
   ([1, 1, 1, 2, 3], certMap 14553718036776),
   ([1, 1, 1, 2, 4], certMap 22040528058945),
   ([1, 1, 1, 10], certMap 18434988627348),
   ([1, 1, 1, 11], certMap 21198058347648),
   ([1, 1, 1, 12], certMap 23136292462452),
   ([1, 1, 2, 2, 2], certMap 21710011145570),
   ([1, 1, 2, 7], certMap 21752448443327),
   ([1, 1, 2, 8], certMap 20243719443419),
   ([1, 1, 2, 9], certMap 22044910797095)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem data22_valid : ∀ c ∈ data22, GoodCertificate c := by decide

def data23 : List (List ℕ × (Fin 12 → Fin 13)) :=
  [([1, 1, 3, 5], certMap 19968036562738),
   ([1, 1, 3, 6], certMap 23131029648718),
   ([1, 1, 4, 5], certMap 12749209177934),
   ([1, 1, 4, 6], certMap 2342636495866),
   ([1, 1, 17], certMap 2308174947122),
   ([1, 1, 18], certMap 18437614411442),
   ([1, 1, 19], certMap 21194788398758),
   ([1, 1, 20], certMap 23136292862306),
   ([1, 2, 2, 5], certMap 12810034754038),
   ([1, 2, 2, 6], certMap 12819881444398)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem data23_valid : ∀ c ∈ data23, GoodCertificate c := by decide

def data24 : List (List ℕ × (Fin 12 → Fin 13)) :=
  [([1, 2, 3, 3], certMap 8717776123828),
   ([1, 2, 3, 4], certMap 14316940618281),
   ([1, 2, 4, 4], certMap 2940057454369),
   ([1, 2, 13], certMap 3077920801585),
   ([1, 2, 14], certMap 21757709660377),
   ([1, 2, 15], certMap 21481989134101),
   ([1, 2, 16], certMap 23136291036289),
   ([1, 3, 10], certMap 19672204975932),
   ([1, 3, 11], certMap 21198056750964),
   ([1, 3, 12], certMap 23136290865768)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem data24_valid : ∀ c ∈ data24, GoodCertificate c := by decide

def data25 : List (List ℕ × (Fin 12 → Fin 13)) :=
  [([1, 4, 10], certMap 3307457117616),
   ([1, 4, 11], certMap 3571874512884),
   ([1, 4, 12], certMap 3571874512884),
   ([1, 5, 7], certMap 9146222743600),
   ([1, 5, 8], certMap 19968003884363),
   ([1, 5, 9], certMap 21769195238039),
   ([1, 6, 7], certMap 11485507109512),
   ([1, 6, 8], certMap 19919597684596),
   ([1, 6, 9], certMap 11027720678567),
   ([1, 26], certMap 21734734062292)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem data25_valid : ∀ c ∈ data25, GoodCertificate c := by decide

def data26 : List (List ℕ × (Fin 12 → Fin 13)) :=
  [([1, 27], certMap 3123838149916),
   ([1, 28], certMap 19253277614236),
   ([1, 29], certMap 21194785791088),
   ([1, 30], certMap 23136292864672),
   ([2, 2, 2, 3], certMap 20080412814270),
   ([2, 2, 2, 4], certMap 10706081344101),
   ([2, 2, 10], certMap 10476098318556),
   ([2, 2, 11], certMap 10740515713824),
   ([2, 2, 12], certMap 10740515713824),
   ([2, 3, 7], certMap 10476161009951)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem data26_valid : ∀ c ∈ data26, GoodCertificate c := by decide

def data27 : List (List ℕ × (Fin 12 → Fin 13)) :=
  [([2, 3, 8], certMap 10593626233775),
   ([2, 3, 9], certMap 10740515685263),
   ([2, 4, 7], certMap 11464302937575),
   ([2, 4, 8], certMap 23044443633539),
   ([2, 4, 9], certMap 23044443633539),
   ([2, 5, 5], certMap 11740024893267),
   ([2, 5, 6], certMap 23044443633370),
   ([2, 6, 6], certMap 22492992112179),
   ([2, 21], certMap 22630855458723),
   ([2, 22], certMap 17254374650283)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem data27_valid : ∀ c ∈ data27, GoodCertificate c := by decide

def data28 : List (List ℕ × (Fin 12 → Fin 13)) :=
  [([2, 23], certMap 22986948419643),
   ([2, 24], certMap 21194788396899),
   ([2, 25], certMap 23136292860447),
   ([3, 3, 5], certMap 20657349547822),
   ([3, 3, 6], certMap 22458482979790),
   ([3, 4, 5], certMap 13427816142854),
   ([3, 4, 6], certMap 23135886347722),
   ([3, 17], certMap 17311569143450),
   ([3, 18], certMap 19678344615098),
   ([3, 19], certMap 21194788396730)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem data28_valid : ∀ c ∈ data28, GoodCertificate c := by decide

def data29 : List (List ℕ × (Fin 12 → Fin 13)) :=
  [([3, 20], certMap 23136292860278),
   ([4, 4, 5], certMap 5672339546658),
   ([4, 4, 6], certMap 23134420007674),
   ([4, 17], certMap 17316678641042),
   ([4, 18], certMap 19298911073702),
   ([4, 19], certMap 23136291775298),
   ([4, 20], certMap 23136291775298),
   ([5, 13], certMap 17368952598037),
   ([5, 14], certMap 19298973821881),
   ([5, 15], certMap 21481989872941)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem data29_valid : ∀ c ∈ data29, GoodCertificate c := by decide

def data30 : List (List ℕ × (Fin 12 → Fin 13)) :=
  [([5, 16], certMap 23136291775129),
   ([6, 13], certMap 16714446442158),
   ([6, 14], certMap 8683874804209),
   ([6, 15], certMap 8948354919433),
   ([6, 16], certMap 8948354947993),
   ([7, 10], certMap 19299036513276),
   ([7, 11], certMap 21198057631764),
   ([7, 12], certMap 23136291746568),
   ([8, 10], certMap 18509006164686),
   ([8, 11], certMap 8948354947992)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem data30_valid : ∀ c ∈ data30, GoodCertificate c := by decide

def data31 : List (List ℕ × (Fin 12 → Fin 13)) :=
  [([8, 12], certMap 8948354947992),
   ([9, 10], certMap 18655895616174),
   ([9, 11], certMap 9546420041958),
   ([9, 12], certMap 23136090815280),
   ([37], certMap 21194785771290),
   ([38], certMap 13429366609446),
   ([39], certMap 22688255785158),
   ([40], certMap 17311774976718),
   ([41], certMap 19253278699890),
   ([42], certMap 23136292864686)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem data31_valid : ∀ c ∈ data31, GoodCertificate c := by decide

def allData : List (List ℕ × (Fin 12 → Fin 13)) :=
  ([data00, data01, data02, data03, data04, data05, data06, data07, data08, data09, data10, data11, data12, data13, data14, data15, data16, data17, data18, data19, data20, data21, data22, data23, data24, data25, data26, data27, data28, data29, data30, data31]).flatten

theorem allData_valid : ∀ c ∈ allData, GoodCertificate c := by
  intro c hc
  obtain ⟨b, hb, hc⟩ := List.mem_flatten.mp hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact data00_valid c hc
  · exact data01_valid c hc
  · exact data02_valid c hc
  · exact data03_valid c hc
  · exact data04_valid c hc
  · exact data05_valid c hc
  · exact data06_valid c hc
  · exact data07_valid c hc
  · exact data08_valid c hc
  · exact data09_valid c hc
  · exact data10_valid c hc
  · exact data11_valid c hc
  · exact data12_valid c hc
  · exact data13_valid c hc
  · exact data14_valid c hc
  · exact data15_valid c hc
  · exact data16_valid c hc
  · exact data17_valid c hc
  · exact data18_valid c hc
  · exact data19_valid c hc
  · exact data20_valid c hc
  · exact data21_valid c hc
  · exact data22_valid c hc
  · exact data23_valid c hc
  · exact data24_valid c hc
  · exact data25_valid c hc
  · exact data26_valid c hc
  · exact data27_valid c hc
  · exact data28_valid c hc
  · exact data29_valid c hc
  · exact data30_valid c hc
  · exact data31_valid c hc

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem enum_eq_data : enumForests 13 13 0 = allData.map Prod.fst := by decide

theorem sorted_embedding (xs : List ℕ)
    (hsort : xs.Pairwise (· ≤ ·))
    (hbound : ∀ a ∈ xs, a < 43)
    (hsum : (xs.map weight).sum = 13) :
    ∃ f : Fin 12 ↪ Fin 13, ∀ i j : Fin 12, i < j →
      (14855280693082744087392632874 : ℕ).testBit (i.val * 12 + j.val) = false →
      ¬ flatAdj (xs.map decode) (f i).val (f j).val := by
  have hm := enum_complete_thirteen xs hsort hbound hsum
  rw [enum_eq_data] at hm
  obtain ⟨⟨ys, f⟩, hc, hys⟩ := List.mem_map.mp hm
  have hg := allData_valid (ys, f) hc
  dsimp only [Prod.fst] at hys
  subst ys
  exact ⟨⟨f, hg.1⟩, hg.2⟩

end LTSForest13

namespace LTSForest13

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem catalog_small_complete : ∀ a b : Fin 13,
    (b.val = 0 ∨ (0 < b.val ∧ b.val ≤ a.val)) →
    typeSize (a.val, b.val) ≤ 13 → (a.val, b.val) ∈ catalog := by decide

theorem catalog_complete (s : ℕ × ℕ)
    (hv : s.2 = 0 ∨ (0 < s.2 ∧ s.2 ≤ s.1))
    (hs : typeSize s ≤ 13) : s ∈ catalog := by
  have ha : s.1 < 13 := by
    unfold typeSize at hs
    split at hs <;> omega
  have hb : s.2 < 13 := by
    unfold typeSize at hs
    split at hs <;> omega
  exact catalog_small_complete ⟨s.1, ha⟩ ⟨s.2, hb⟩ hv hs

theorem typeSize_le_forestSize (ss : List (ℕ × ℕ)) :
    ∀ s ∈ ss, typeSize s ≤ forestSize ss := by
  induction ss with
  | nil => simp
  | cons a ss ih =>
    intro s hs
    rcases List.mem_cons.mp hs with h | h
    · subst s
      simp only [forestSize]
      omega
    · have hh := ih s h
      simp only [forestSize]
      omega

theorem decode_idxOf (s : ℕ × ℕ) (hs : s ∈ catalog) : decode (catalog.idxOf s) = s := by
  unfold decode
  rw [List.getD_eq_getElem?_getD, List.getElem?_idxOf hs]
  rfl

theorem decode_encode (ss : List (ℕ × ℕ)) (hm : ∀ s ∈ ss, s ∈ catalog) :
    (ss.map catalog.idxOf).map decode = ss := by
  calc
    (ss.map catalog.idxOf).map decode = ss.map id := by
      rw [List.map_map]
      apply List.map_congr_left
      intro s hs
      exact decode_idxOf s (hm s hs)
    _ = ss := List.map_id ss

theorem sorted_recursive_embedding (xs : List ℕ)
    (hsort : xs.Pairwise (· ≤ ·))
    (hbound : ∀ a ∈ xs, a < 43)
    (hsum : (xs.map weight).sum = 13) :
    ∃ f : Fin 12 ↪ forestV (xs.map decode), ∀ i j : Fin 12, i < j →
      (14855280693082744087392632874 : ℕ).testBit (i.val * 12 + j.val) = false →
      ¬ (forestG (xs.map decode)).Adj (f i) (f j) := by
  obtain ⟨f, hf⟩ := sorted_embedding xs hsort hbound hsum
  have hs : forestSize (xs.map decode) = 13 := (forestSize_map_decode xs).trans hsum
  let e : forestV (xs.map decode) ≃ Fin 13 := (flattenEquiv (xs.map decode)).trans (finCongr hs)
  have he (k : Fin 13) : (flattenEquiv (xs.map decode) (e.symm k)).val = k.val := by
    simp [e]
  refine ⟨f.trans e.symm.toEmbedding, ?_⟩
  intro i j hij hbit hadj
  change (forestG (xs.map decode)).Adj (e.symm (f i)) (e.symm (f j)) at hadj
  have ha := (flatten_adj (xs.map decode) (e.symm (f i)) (e.symm (f j))).mp hadj
  rw [he, he] at ha
  exact hf i j hij hbit ha

theorem forest_embedding (ss : List (ℕ × ℕ))
    (hvalid : ∀ s ∈ ss, s.2 = 0 ∨ (0 < s.2 ∧ s.2 ≤ s.1))
    (hsize : forestSize ss = 13) :
    ∃ f : Fin 12 ↪ forestV ss, ∀ i j : Fin 12, i < j →
      (14855280693082744087392632874 : ℕ).testBit (i.val * 12 + j.val) = false →
      ¬ (forestG ss).Adj (f i) (f j) := by
  have hm : ∀ s ∈ ss, s ∈ catalog := by
    intro s hs
    exact catalog_complete s (hvalid s hs) (by rw [← hsize]; exact typeSize_le_forestSize ss s hs)
  let xs := ss.map catalog.idxOf
  have hdecode : xs.map decode = ss := decode_encode ss hm
  have hbound : ∀ a ∈ xs, a < 43 := by
    intro a ha
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
    have hh := List.idxOf_lt_length_of_mem (hm s hs)
    simpa only [catalog, List.length_cons, List.length_nil] using hh
  have hsum : (xs.map weight).sum = 13 := by
    rw [← forestSize_map_decode, hdecode, hsize]
  let ys := xs.mergeSort (· ≤ ·)
  have hp : ys.Perm xs := List.mergeSort_perm ..
  have hsort : ys.Pairwise (· ≤ ·) := List.pairwise_mergeSort' (· ≤ ·) xs
  have hybound : ∀ a ∈ ys, a < 43 := fun a ha => hbound a (hp.mem_iff.mp ha)
  have hysum : (ys.map weight).sum = 13 := (hp.map weight).sum_eq.trans hsum
  obtain ⟨f, hf⟩ := sorted_recursive_embedding ys hsort hybound hysum
  have hpd : (ys.map decode).Perm ss := by
    rw [← hdecode]
    exact hp.map decode
  obtain ⟨e⟩ := forest_perm_iso hpd
  refine ⟨f.trans e.toEquiv.toEmbedding, ?_⟩
  intro i j hij hbit hadj
  apply hf i j hij hbit
  exact e.map_adj_iff.mp hadj

end LTSForest13

namespace LTSForest13

def Branching {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ v w x, G.Adj v w → G.Adj v x →
    (∃ y, G.Adj w y ∧ y ≠ v) →
    (∃ z, G.Adj x z ∧ z ≠ v) → w = x

theorem branching_induce {V : Type} {G : SimpleGraph V}
    (h : Branching G) (S : Set V) : Branching (G.induce S) := by
  intro v w x hvw hvx hw hx
  obtain ⟨y, hwy, hy⟩ := hw
  obtain ⟨z, hxz, hz⟩ := hx
  apply Subtype.ext
  exact h v w x hvw hvx ⟨y, hwy, fun he => hy (Subtype.ext he)⟩
    ⟨z, hxz, fun he => hz (Subtype.ext he)⟩

noncomputable def splitEquiv {A V : Type} (e : A ↪ V) :
    A ⊕ {v : V // v ∉ Set.range e} ≃ V := by
  classical
  apply Equiv.ofBijective (Sum.elim e Subtype.val)
  constructor
  · rintro (a | a) (b | b) hab
    · exact congrArg Sum.inl (e.injective hab)
    · exact (b.property ⟨a, hab⟩).elim
    · exact (a.property ⟨b, hab.symm⟩).elim
    · exact congrArg Sum.inr (Subtype.ext hab)
  · intro v
    by_cases hv : v ∈ Set.range e
    · obtain ⟨a, rfl⟩ := hv
      exact ⟨Sum.inl a, rfl⟩
    · exact ⟨Sum.inr ⟨v, hv⟩, rfl⟩

noncomputable def splitIso {A V : Type} (G : SimpleGraph V)
    (H : SimpleGraph A) (e : A ↪ V)
    (he : ∀ a b, G.Adj (e a) (e b) ↔ H.Adj a b)
    (hc : ∀ a v, G.Adj (e a) v → v ∈ Set.range e) :
    SimpleGraph.sum H (G.induce {v | v ∉ Set.range e}) ≃g G where
  toEquiv := splitEquiv e
  map_rel_iff' := by
    rintro (a | a) (b | b)
    · exact he a b
    · constructor
      · intro h
        exact (b.property (hc a b h)).elim
      · intro h
        cases h
    · constructor
      · intro h
        exact (a.property (hc b a h.symm)).elim
      · intro h
        cases h
    · rfl

theorem split_card {A V : Type} [Fintype A] [Fintype V] (e : A ↪ V)
    [Fintype {v : V // v ∉ Set.range e}] :
    Fintype.card A + Fintype.card {v : V // v ∉ Set.range e} = Fintype.card V := by
  simpa using Fintype.card_congr (splitEquiv e)

def ShapeValid (s : ℕ × ℕ) : Prop := s.2 = 0 ∨ (0 < s.2 ∧ s.2 ≤ s.1)

def PeelProperty : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Branching G → Nonempty V →
    ∃ (s : ℕ × ℕ) (e : Fin (typeSize s) ↪ V), ShapeValid s ∧
      (∀ a b, G.Adj (e a) (e b) ↔ (shapeGraph s).Adj a b) ∧
      (∀ a v, G.Adj (e a) v → v ∈ Set.range e)

theorem typeSize_pos (s : ℕ × ℕ) : 0 < typeSize s := by
  unfold typeSize
  split_ifs <;> omega

theorem decompose_of_peel (hp : PeelProperty) (n : ℕ) :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Fintype.card V = n → Branching G →
      ∃ ss : List (ℕ × ℕ),
        (∀ s ∈ ss, ShapeValid s) ∧ forestSize ss = n ∧ Nonempty (forestG ss ≃g G) := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ G hcard hbr
    by_cases hn : n = 0
    · haveI : IsEmpty V := Fintype.card_eq_zero_iff.mp (hcard.trans hn)
      refine ⟨[], by simp, ?_, ?_⟩
      · exact hn.symm
      · refine ⟨{ toEquiv := (Equiv.equivEmpty V).symm, map_rel_iff' := ?_ }⟩
        intro a
        exact a.elim
    · have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨s, e, hs, he, hc⟩ := hp V G hbr hne
      let R := {v : V // v ∉ Set.range e}
      let G' := G.induce {v | v ∉ Set.range e}
      have hsum : typeSize s + Fintype.card R = n := by
        simpa [R, hcard] using split_card e
      have hlt : Fintype.card R < n := by
        have := typeSize_pos s
        omega
      obtain ⟨ss, hvalid, hsize, ⟨iso⟩⟩ :=
        ih (Fintype.card R) hlt R G' rfl (branching_induce hbr _)
      refine ⟨s :: ss, ?_, ?_, ?_⟩
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact hs
        · exact hvalid t ht
      · change typeSize s + forestSize ss = n
        omega
      · exact ⟨(SimpleGraph.Iso.sumCongr SimpleGraph.Iso.refl iso).trans
          (splitIso G (shapeGraph s) e he hc)⟩

end LTSForest13

namespace LTSForest13

theorem star_component {V : Type} [Fintype V] (G : SimpleGraph V) (v : V)
    (hl : ∀ w, G.Adj v w → ∀ z, G.Adj w z → z = v) :
    ∃ (s : ℕ × ℕ) (e : Fin (typeSize s) ↪ V), ShapeValid s ∧
      (∀ a b, G.Adj (e a) (e b) ↔ (shapeGraph s).Adj a b) ∧
      (∀ a w, G.Adj (e a) w → w ∈ Set.range e) := by
  classical
  let k := Fintype.card (G.neighborSet v)
  let E : Fin k ≃ G.neighborSet v := (Fintype.equivFin _).symm
  let put : Fin (k + 1) → V := Fin.cases v (fun i => (E i).val)
  have hp0 : put 0 = v := rfl
  have hps (i : Fin k) : put i.succ = (E i).val := rfl
  have hinj : Function.Injective put := by
    intro i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j => exact ((E j).property.ne hij).elim
    | succ i =>
      cases j using Fin.cases with
      | zero => exact ((E i).property.ne hij.symm).elim
      | succ j => exact congrArg Fin.succ (E.injective (Subtype.ext hij))
  let e : Fin (typeSize (k, 0)) ↪ V := ⟨put, hinj⟩
  refine ⟨(k, 0), e, Or.inl rfl, ?_, ?_⟩
  · intro i j
    change G.Adj (put i) (put j) ↔ (shapeGraph (k, 0)).Adj i j
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simp [put, shapeGraph, upperEdge, typeSize]
      | succ j =>
        have hj : G.Adj v (E j).val := (E j).property
        simp [put, shapeGraph, upperEdge, typeSize, hj]
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        have hi : G.Adj (E i).val v := (E i).property.symm
        simp [put, shapeGraph, upperEdge, typeSize, hi]
      | succ j =>
        have hn : ¬ G.Adj (E i).val (E j).val := by
          intro h
          exact (E j).property.ne (hl (E i) (E i).property (E j) h).symm
        simp [put, shapeGraph, upperEdge, typeSize, hn]
  · intro i w hiw
    cases i using Fin.cases with
    | zero =>
      have hvw : G.Adj v w := hiw
      refine ⟨(E.symm ⟨w, hvw⟩).succ, ?_⟩
      change (E (E.symm ⟨w, hvw⟩)).val = w
      simp
    | succ i =>
      have hw : w = v := hl (E i) (E i).property w hiw
      exact ⟨(0 : Fin (k + 1)), hw.symm⟩

end LTSForest13

namespace LTSForest13

private def doublePut {V : Type} {a b : ℕ} (v w : V)
    (f : Fin a → V) (g : Fin b → V) : Fin (a + b + 2) → V :=
  Fin.cases v (Fin.cases w (Fin.addCases f g))

private theorem doubleIndexCases {a b : ℕ} (i : Fin (a + b + 2)) :
    i = 0 ∨ i = (0 : Fin (a + b + 1)).succ ∨
    (∃ j : Fin a, i = (Fin.castAdd b j).succ.succ) ∨
    (∃ j : Fin b, i = (Fin.natAdd a j).succ.succ) := by
  refine Fin.cases (Or.inl rfl) (fun i => ?_) i
  refine Fin.cases (Or.inr (Or.inl rfl)) (fun i => ?_) i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact Or.inr (Or.inr (Or.inl ⟨j, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨j, rfl⟩))

private theorem assemble_double {V : Type} (G : SimpleGraph V)
    {a b : ℕ} (hb : 0 < b) (hba : b ≤ a) (v w : V)
    (f : Fin a ↪ V) (g : Fin b ↪ V)
    (hvw : G.Adj v w)
    (hf : ∀ i, G.Adj v (f i)) (hg : ∀ j, G.Adj w (g j))
    (hfw : ∀ i, f i ≠ w) (hgv : ∀ j, g j ≠ v)
    (hlf : ∀ i z, G.Adj (f i) z → z = v)
    (hlg : ∀ j z, G.Adj (g j) z → z = w)
    (hcv : ∀ z, G.Adj v z → z = w ∨ ∃ i, f i = z)
    (hcw : ∀ z, G.Adj w z → z = v ∨ ∃ j, g j = z) :
    ∃ (s : ℕ × ℕ) (e : Fin (typeSize s) ↪ V), ShapeValid s ∧
      (∀ i j, G.Adj (e i) (e j) ↔ (shapeGraph s).Adj i j) ∧
      (∀ i z, G.Adj (e i) z → z ∈ Set.range e) := by
  classical
  have hfv : ∀ i, f i ≠ v := fun i => (hf i).ne'
  have hgw : ∀ j, g j ≠ w := fun j => (hg j).ne'
  have hfg : ∀ i j, f i ≠ g j := by
    intro i j hij
    have h := hlf i w (hij ▸ (hg j).symm)
    exact hvw.ne h.symm
  let put := doublePut v w f g
  have hinj : Function.Injective put := by
    intro i j hij
    rcases doubleIndexCases i with rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      rcases doubleIndexCases j with rfl | rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
      simp only [put, doublePut, Fin.cases_zero, Fin.cases_succ,
        Fin.addCases_left, Fin.addCases_right] at hij
    · rfl
    · exact (hvw.ne hij).elim
    · exact (hfv j hij.symm).elim
    · exact (hgv j hij.symm).elim
    · exact (hvw.ne hij.symm).elim
    · rfl
    · exact (hfw j hij.symm).elim
    · exact (hgw j hij.symm).elim
    · exact (hfv i hij).elim
    · exact (hfw i hij).elim
    · exact congrArg (fun k : Fin a => (Fin.castAdd b k).succ.succ) (f.injective hij)
    · exact (hfg i j hij).elim
    · exact (hgv i hij).elim
    · exact (hgw i hij).elim
    · exact (hfg j i hij.symm).elim
    · exact congrArg (fun k : Fin b => (Fin.natAdd a k).succ.succ) (g.injective hij)
  have hrel : ∀ i j : Fin (a + b + 2), G.Adj (put i) (put j) ↔
      upperEdge (a,b) i.val j.val ∨ upperEdge (a,b) j.val i.val := by
    intro i j
    have hff : ∀ i j, ¬ G.Adj (f i) (f j) := fun i j h => hfv j (hlf i _ h)
    have hgg : ∀ i j, ¬ G.Adj (g i) (g j) := fun i j h => hgw j (hlg i _ h)
    have hfgadj : ∀ i j, ¬ G.Adj (f i) (g j) := fun i j h => hgv j (hlf i _ h)
    have hgfadj : ∀ i j, ¬ G.Adj (g i) (f j) := fun i j h => hfw j (hlg i _ h)
    have hvg : ∀ j, ¬ G.Adj v (g j) := fun j h => hvw.ne (hlg j _ h.symm)
    have hwf : ∀ i, ¬ G.Adj w (f i) := fun i h => hvw.ne (hlf i _ h.symm).symm
    have hgvadj : ∀ j, ¬ G.Adj (g j) v := fun j h => hvg j h.symm
    have hfwadj : ∀ i, ¬ G.Adj (f i) w := fun i h => hwf i h.symm
    have hfvAdj : ∀ i, G.Adj (f i) v := fun i => (hf i).symm
    have hgwAdj : ∀ i, G.Adj (g i) w := fun i => (hg i).symm
    rcases doubleIndexCases i with rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      rcases doubleIndexCases j with rfl | rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
      simp only [put, doublePut, Fin.cases_zero, Fin.cases_succ,
        Fin.addCases_left, Fin.addCases_right, upperEdge,
        if_neg (Nat.ne_of_gt hb), Fin.val_zero, Fin.val_succ,
        Fin.val_castAdd, Fin.val_natAdd] <;>
      simp only [G.irrefl, hvw, hvw.symm, hf, hg, hfvAdj, hgwAdj,
        hff, hgg, hfgadj, hgfadj, hvg, hwf, hgvadj, hfwadj,
        true_iff, false_iff, true_and] <;>
      omega
  have hsize : typeSize (a,b) = a + b + 2 := by simp [typeSize, Nat.ne_of_gt hb]
  let e : Fin (typeSize (a,b)) ↪ V :=
    ⟨fun i => put (Fin.cast hsize i), by
      intro i j hij
      apply Fin.ext
      exact congrArg (fun k : Fin (a + b + 2) => k.val) (hinj hij)⟩
  have hrange : ∀ i, put i ∈ Set.range e := by
    intro i
    refine ⟨Fin.cast hsize.symm i, ?_⟩
    change put (Fin.cast hsize (Fin.cast hsize.symm i)) = put i
    rfl
  refine ⟨(a,b), e, Or.inr ⟨hb, hba⟩, ?_, ?_⟩
  · intro i j
    exact hrel (Fin.cast hsize i) (Fin.cast hsize j)
  · intro i z hiz
    change G.Adj (put (Fin.cast hsize i)) z at hiz
    rcases doubleIndexCases (Fin.cast hsize i) with hi | hi | ⟨j, hi⟩ | ⟨j, hi⟩ <;>
      rw [hi] at hiz <;>
      simp only [put, doublePut, Fin.cases_zero, Fin.cases_succ,
        Fin.addCases_left, Fin.addCases_right] at hiz
    · rcases hcv z hiz with rfl | ⟨j, rfl⟩
      · simpa only [put, doublePut, Fin.cases_zero, Fin.cases_succ,
          Fin.addCases_left, Fin.addCases_right] using hrange (0 : Fin (a + b + 1)).succ
      · simpa only [put, doublePut, Fin.cases_zero, Fin.cases_succ,
          Fin.addCases_left, Fin.addCases_right] using hrange (Fin.castAdd b j).succ.succ
    · rcases hcw z hiz with rfl | ⟨j, rfl⟩
      · simpa only [put, doublePut, Fin.cases_zero, Fin.cases_succ,
          Fin.addCases_left, Fin.addCases_right] using hrange (0 : Fin (a + b + 2))
      · simpa only [put, doublePut, Fin.cases_zero, Fin.cases_succ,
          Fin.addCases_left, Fin.addCases_right] using hrange (Fin.natAdd a j).succ.succ
    · rw [hlf j z hiz]
      simpa only [put, doublePut, Fin.cases_zero, Fin.cases_succ,
          Fin.addCases_left, Fin.addCases_right] using hrange (0 : Fin (a + b + 2))
    · rw [hlg j z hiz]
      simpa only [put, doublePut, Fin.cases_zero, Fin.cases_succ,
          Fin.addCases_left, Fin.addCases_right] using hrange (0 : Fin (a + b + 1)).succ


theorem double_component {V : Type} [Fintype V] (G : SimpleGraph V)
    (hbr : Branching G) (v w : V) (hvw : G.Adj v w)
    (hv : ∃ x, G.Adj v x ∧ x ≠ w)
    (hw : ∃ y, G.Adj w y ∧ y ≠ v) :
    ∃ (s : ℕ × ℕ) (e : Fin (typeSize s) ↪ V), ShapeValid s ∧
      (∀ i j, G.Adj (e i) (e j) ↔ (shapeGraph s).Adj i j) ∧
      (∀ i z, G.Adj (e i) z → z ∈ Set.range e) := by
  classical
  let A := {x : V // G.Adj v x ∧ x ≠ w}
  let B := {x : V // G.Adj w x ∧ x ≠ v}
  let a := Fintype.card A
  let b := Fintype.card B
  let E : Fin a ≃ A := (Fintype.equivFin A).symm
  let F : Fin b ≃ B := (Fintype.equivFin B).symm
  let f : Fin a ↪ V := E.toEmbedding.trans (Function.Embedding.subtype _)
  let g : Fin b ↪ V := F.toEmbedding.trans (Function.Embedding.subtype _)
  have hf : ∀ i, G.Adj v (f i) ∧ f i ≠ w := fun i => (E i).property
  have hg : ∀ j, G.Adj w (g j) ∧ g j ≠ v := fun j => (F j).property
  have ha : 0 < a := by
    obtain ⟨x, hx, hxw⟩ := hv
    let : Nonempty A := ⟨⟨x, hx, hxw⟩⟩
    exact Fintype.card_pos
  have hb : 0 < b := by
    obtain ⟨y, hy, hyv⟩ := hw
    let : Nonempty B := ⟨⟨y, hy, hyv⟩⟩
    exact Fintype.card_pos
  have hlf : ∀ i z, G.Adj (f i) z → z = v := by
    intro i z h
    by_contra hz
    exact (hf i).2 (hbr v w (f i) hvw (hf i).1 hw ⟨z, h, hz⟩).symm
  have hlg : ∀ j z, G.Adj (g j) z → z = w := by
    intro j z h
    by_contra hz
    exact (hg j).2 (hbr w v (g j) hvw.symm (hg j).1 hv ⟨z, h, hz⟩).symm
  have hcv : ∀ z, G.Adj v z → z = w ∨ ∃ i, f i = z := by
    intro z hz
    by_cases hzw : z = w
    · exact Or.inl hzw
    · obtain ⟨i, hi⟩ := E.surjective ⟨z, hz, hzw⟩
      exact Or.inr ⟨i, congrArg Subtype.val hi⟩
  have hcw : ∀ z, G.Adj w z → z = v ∨ ∃ j, g j = z := by
    intro z hz
    by_cases hzv : z = v
    · exact Or.inl hzv
    · obtain ⟨j, hj⟩ := F.surjective ⟨z, hz, hzv⟩
      exact Or.inr ⟨j, congrArg Subtype.val hj⟩
  by_cases hba : b ≤ a
  · exact assemble_double G hb hba v w f g hvw (fun i => (hf i).1)
      (fun j => (hg j).1) (fun i => (hf i).2) (fun j => (hg j).2)
      hlf hlg hcv hcw
  · exact assemble_double G ha (Nat.le_of_lt (Nat.lt_of_not_ge hba)) w v g f
      hvw.symm (fun j => (hg j).1) (fun i => (hf i).1)
      (fun j => (hg j).2) (fun i => (hf i).2) hlg hlf hcw hcv

end LTSForest13

namespace LTSForest13

theorem peel : PeelProperty := by
  classical
  intro V _ G hbr hne
  by_cases hed : ∃ v w, G.Adj v w ∧
      (∃ x, G.Adj v x ∧ x ≠ w) ∧ (∃ y, G.Adj w y ∧ y ≠ v)
  · obtain ⟨v, w, hvw, hv, hw⟩ := hed
    exact double_component G hbr v w hvw hv hw
  · by_cases hn : ∃ v x y, G.Adj v x ∧ G.Adj v y ∧ x ≠ y
    · obtain ⟨v, x, y, hvx, hvy, hxy⟩ := hn
      apply star_component G v
      intro w hvw z hwz
      by_contra hz
      have hvOff : ∃ t, G.Adj v t ∧ t ≠ w := by
        by_cases hx : x = w
        · subst w
          exact ⟨y, hvy, hxy.symm⟩
        · exact ⟨x, hvx, hx⟩
      exact hed ⟨v, w, hvw, hvOff, ⟨z, hwz, hz⟩⟩
    · let v := Classical.choice hne
      apply star_component G v
      intro w hvw z hwz
      by_contra hz
      exact hn ⟨w, v, z, hvw.symm, hwz, fun hvz => hz hvz.symm⟩

end LTSForest13

namespace LTSForest13

open scoped Classical

theorem pattern_of_independent_ten (hp : PeelProperty) (C : SimpleGraph (Fin 23)) (ht : C.CliqueFree 3)
    (S : Finset (Fin 23)) (hS : S.card = 10)
    (hind : C.IsIndepSet (S : Set (Fin 23))) : OMA.H3Pair.found C := by
  classical
  by_contra hno
  let V := {i : Fin 23 // i ∉ S}
  let G : SimpleGraph V := C.induce {i | i ∉ S}
  have hG : Branching G := OMA.H3Pair.centers_of_no_found C ht S hS hind hno
  have hc : Fintype.card V = 13 := by
    change Fintype.card {i : Fin 23 // i ∉ S} = 13
    rw [Fintype.card_subtype_compl]
    simp [hS]
  obtain ⟨ss, hvalid, hsize, ⟨iso⟩⟩ := decompose_of_peel hp 13 V G hc hG
  obtain ⟨f, hf⟩ := forest_embedding ss hvalid hsize
  let F : Fin 12 ↪ Fin 23 :=
    f.trans (iso.toEquiv.toEmbedding.trans (Function.Embedding.subtype _))
  apply hno
  refine ⟨F, ?_⟩
  intro i j hij hbit hadj
  have hg : G.Adj (iso (f i)) (iso (f j)) := hadj
  exact hf i j hij hbit (iso.map_rel_iff.mp hg)

theorem graph_h3_target (hp : PeelProperty) :
    ∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →
      (∀ v, C.degree v ≤ 10) →
      (∀ I : Finset (Fin 23), I.card = 11 → ¬ C.IsIndepSet (I : Set (Fin 23))) →
      (∀ i j : Fin 23, i.val < 10 → j.val < 10 → ¬ C.Adj i j) →
      (∀ i j : Fin 23, 10 ≤ i.val → i.val < 14 → 10 ≤ j.val →
        j.val < 14 → ¬ C.Adj i j) →
      ∃ f : Fin 12 ↪ Fin 23, ∀ i j, i < j →
        (14855280693082744087392632874 : ℕ).testBit (i.val * 12 + j.val) = false →
        ¬ C.Adj (f i) (f j) := by
  classical
  intro C ht _ _ hfirst _
  let S : Finset (Fin 23) := Finset.univ.filter fun i => i.val < 10
  have hc : S.card = 10 := by decide
  have hi : C.IsIndepSet (S : Set (Fin 23)) := by
    intro i hi j hj _
    exact hfirst i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  exact pattern_of_independent_ten hp C ht S hc hi

end LTSForest13

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H4_R1.H3 := by
  exact LTSForest13.graph_h3_target LTSForest13.peel
