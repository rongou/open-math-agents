import OMAStatements.S_oeis_a070830

open OMA.S_oeis_a070830
open Finset
open scoped Classical

namespace WideTableau

/-- Select row indices with the prescribed multiset of lengths, retaining
multiplicity when several rows have the same size. -/
theorem select_rows {I : Type*} [DecidableEq I] (l : I → ℕ) (s : Finset I)
    {μ : Multiset ℕ} (h : μ ≤ s.val.map l) :
    ∃ t ⊆ s, t.val.map l = μ := by
  induction s using Finset.induction_on generalizing μ with
  | empty =>
    have he : μ = 0 := by simpa using h
    exact ⟨∅,by simp,by simp [he]⟩
  | @insert x s hx ih =>
    have h' : μ ≤ l x ::ₘ s.val.map l := by simpa [Finset.insert_val_of_notMem hx] using h
    by_cases hm : l x ∈ μ
    · obtain ⟨μ',rfl⟩ := Multiset.exists_cons_of_mem hm
      obtain ⟨t,ht,he⟩ := ih ((Multiset.cons_le_cons_iff _).1 h')
      have hxt : x ∉ t := fun hmem => hx (ht hmem)
      exact ⟨insert x t,Finset.insert_subset_insert _ ht,by simp [Finset.insert_val_of_notMem hxt,he]⟩
    · obtain ⟨t,ht,he⟩ := ih ((Multiset.le_cons_of_notMem hm).1 h')
      exact ⟨t,ht.trans (Finset.subset_insert _ _),he⟩

theorem latin_subpartition {lam μ : Multiset ℕ} (h : μ ≤ lam) (hl : IsLatin lam) : IsLatin μ := by
  obtain ⟨r,l,T,ha,hlens,hrow,hcol⟩ := hl
  obtain ⟨s,_,hs⟩ := select_rows l univ (hlens.symm ▸ h)
  let e := s.orderEmbOfFin rfl
  refine ⟨s.card,l ∘ e,fun i => T (e i),ha.comp_monotone e.monotone,?_,fun i => hrow (e i),?_⟩
  · calc
      _ = (univ.map e.toEmbedding).val.map l := by rw [Finset.map_val,Multiset.map_map]; rfl
      _ = s.val.map l := congrArg (fun z : Finset (Fin r) => z.val.map l) (s.map_orderEmbOfFin_univ rfl)
      _ = μ := hs
  · intro i i' j hi hj hj'
    exact hcol (e i) (e i') j (e.injective.ne hi) hj hj'

theorem top_card (r k : ℕ) : (univ.filter (fun i : Fin r => i.val < k)).card = min r k := by
  let e : ↥(univ.filter (fun i : Fin r => i.val < k)) ≃ Fin (min r k) := {
    toFun := fun i => ⟨i.val.val,lt_min i.val.isLt (mem_filter.1 i.property).2⟩
    invFun := fun j => ⟨⟨j.val,j.isLt.trans_le (min_le_left _ _)⟩,
      mem_filter.2 ⟨mem_univ _,j.isLt.trans_le (min_le_right _ _)⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_congr e

end WideTableau

open OMA.S_oeis_a070830
open Finset
open scoped Classical

namespace WideTableau

theorem row_small_card {l : ℕ} (f : ℕ → ℕ)
    (h : (range l).image f = Icc 1 l) (k : ℕ) :
    ((range l).filter (fun j => f j ≤ k)).card = min l k := by
  let s := (range l).filter (fun j => f j ≤ k)
  have hi : Set.InjOn f (range l) := injOn_of_card_image_eq (by rw [h]; simp)
  have himg : s.image f = Icc 1 (min l k) := by
    ext x
    constructor
    · rintro hx
      obtain ⟨j,hj,rfl⟩ := mem_image.1 hx
      obtain ⟨hj,hk⟩ := mem_filter.1 hj
      have hh := mem_Icc.1 (h ▸ mem_image_of_mem f hj)
      exact mem_Icc.2 ⟨hh.1,le_min hh.2 hk⟩
    · intro hx
      obtain ⟨hp,hk⟩ := mem_Icc.1 hx
      have hh : x ∈ (range l).image f := h.symm ▸ mem_Icc.2 ⟨hp,hk.trans (min_le_left _ _)⟩
      obtain ⟨j,hj,rfl⟩ := mem_image.1 hh
      exact mem_image.2 ⟨j,mem_filter.2 ⟨hj,hk.trans (min_le_right _ _)⟩,rfl⟩
  have hc : (s.image f).card = s.card := card_image_of_injOn (hi.mono (filter_subset _ _))
  change s.card = _
  rw [← hc,himg]
  simp

/-- Count the entries at most k in a fixed column. They fit in the active
part of the first k rows even when the shape has fewer than k rows. -/
theorem column_capacity {r : ℕ} (l : Fin r → ℕ) (T : Fin r → ℕ → ℕ) (ha : Antitone l)
    (hrow : ∀ i, (range (l i)).image (T i) = Icc 1 (l i))
    (hcol : ∀ i i' j, i ≠ i' → j < l i → j < l i' → T i j ≠ T i' j) (j k : ℕ) :
    (univ.filter (fun i => j < l i ∧ T i j ≤ k)).card ≤
    ((univ.filter (fun i : Fin r => i.val < k)).filter (fun i => j < l i)).card := by
  let top := univ.filter (fun i : Fin r => i.val < k)
  let marked := univ.filter (fun i => j < l i ∧ T i j ≤ k)
  change marked.card ≤ (top.filter _).card
  by_cases hall : ∀ i : Fin r, j < l i → i.val < k
  · apply card_le_card
    intro i hi
    have hj := (mem_filter.1 hi).2.1
    exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _,hall i hj⟩,hj⟩
  push Not at hall
  obtain ⟨i,hi,hk⟩ := hall
  have he : top.filter (fun a => j < l a) = top := by
    apply filter_true_of_mem
    intro a ha'
    have hlt : a.val < k := (mem_filter.1 ha').2
    exact hi.trans_le (ha (show a ≤ i from hlt.le.trans hk))
  have hmk : marked.card ≤ k := by
    have hm : Set.MapsTo (fun a => T a j) marked (Icc 1 k) := by
      intro a hb
      obtain ⟨hj,ht⟩ := (mem_filter.1 hb).2
      have hv : T a j ∈ (range (l a)).image (T a) := mem_image_of_mem _ (mem_range.2 hj)
      rw [hrow a] at hv
      exact mem_Icc.2 ⟨(mem_Icc.1 hv).1,ht⟩
    have inj : Set.InjOn (fun a => T a j) marked := by
      intro a ha' b hb' heq
      by_contra hn
      exact hcol a b j hn (mem_filter.1 ha').2.1 (mem_filter.1 hb').2.1 heq
    simpa using card_le_card_of_injOn _ hm inj
  rw [he,show top.card = min r k from top_card r k,min_eq_right (hk.trans i.isLt.le)]
  exact hmk

theorem dominates_of_latin {lam : Multiset ℕ} (hl : IsLatin lam) : DominatesConj lam := by
  obtain ⟨r,l,T,ha,hls,hrow,hcol⟩ := hl
  subst lam
  intro k
  let top := univ.filter (fun i : Fin r => i.val < k)
  let N := univ.sup l
  have hN (i : Fin r) : l i ≤ N := le_sup (f := l) (mem_univ i)
  let hit (i : Fin r) (j : ℕ) := j < l i ∧ T i j ≤ k
  have hrowSum (i : Fin r) : ∑ j ∈ range N, (if hit i j then 1 else 0 : ℕ) = min (l i) k := by
    rw [sum_boole]
    have he : (range N).filter (hit i) = (range (l i)).filter (fun j => T i j ≤ k) := by
      ext j
      simp only [mem_filter,mem_range,hit]
      have := hN i
      omega
    change ((range N).filter (hit i)).card = _
    rw [he]
    exact row_small_card _ (hrow i) k
  refine ⟨top.val.map l,Multiset.map_le_map (val_le_iff.2 (subset_univ _)),?_,?_⟩
  · rw [Multiset.card_map]
    exact (top_card r k).trans_le (min_le_right r k)
  change (Multiset.map (fun p => min p k) (univ.val.map l)).sum ≤ (top.val.map l).sum
  rw [Multiset.map_map]
  change ∑ i, min (l i) k ≤ ∑ i ∈ top, l i
  calc
    _ = ∑ i, ∑ j ∈ range N, (if hit i j then 1 else 0 : ℕ) :=
      sum_congr rfl fun i _ => (hrowSum i).symm
    _ = ∑ j ∈ range N, ∑ i, (if hit i j then 1 else 0 : ℕ) := sum_comm
    _ ≤ ∑ j ∈ range N, ∑ i ∈ top, (if j < l i then 1 else 0 : ℕ) := by
      apply sum_le_sum
      intro j _
      rw [sum_boole (fun i => hit i j) univ, sum_boole (fun i => j < l i) top]
      exact column_capacity l T ha hrow hcol j k
    _ = ∑ i ∈ top, ∑ j ∈ range N, (if j < l i then 1 else 0 : ℕ) := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro i _
      rw [sum_boole]
      have he : (range N).filter (fun j => j < l i) = range (l i) := by
        ext j
        simp only [mem_filter,mem_range]
        have := hN i
        omega
      simp [he]

theorem latin_implies_wide {lam : Multiset ℕ} (h : IsLatin lam) : IsWide lam :=
  fun _ hμ => dominates_of_latin (latin_subpartition hμ h)

end WideTableau

/-!
A reduction of the Wide Partition Conjecture to indecomposable wide partitions
and closure of Latin partitions under componentwise addition. Chow, Fan,
Goemans and Vondrák prove the closure theorem in Proposition 8 and give this
induction in Corollary 2. The reverse implication is Reiner's counting argument.

Source: https://math.mit.edu/~goemans/PAPERS/wide.pdf
Credit: @romius
-/

namespace OMA.R_oeis_a070830_R1

open OMA.S_oeis_a070830

/-- Only indecomposable wide partitions occur here. The decreasing list of
row lengths is extended by zeros after its last term. -/
def H1 : Prop :=
  let part (s : Multiset ℕ) (i : ℕ) := ((s.sort (· ≥ ·))[i]?).getD 0
  ∀ (n : ℕ) (p : Nat.Partition n), IsWide p.parts →
    (¬ ∃ (k l : ℕ) (a : Nat.Partition k) (b : Nat.Partition l),
      0 < k ∧ 0 < l ∧ k + l = n ∧ IsWide a.parts ∧ IsWide b.parts ∧
        ∀ i, part p.parts i = part a.parts i + part b.parts i) → IsLatin p.parts

/-- Componentwise sums of Latin partitions are Latin, Proposition 8 of
Chow, Fan, Goemans and Vondrák. -/
def H2 : Prop :=
  let part (s : Multiset ℕ) (i : ℕ) := ((s.sort (· ≥ ·))[i]?).getD 0
  ∀ (k l n : ℕ) (a : Nat.Partition k) (b : Nat.Partition l) (p : Nat.Partition n),
    (∀ i, part p.parts i = part a.parts i + part b.parts i) →
    IsLatin a.parts → IsLatin b.parts → IsLatin p.parts

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a070830.main := by
  intro hi hs n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p
    refine ⟨?_,WideTableau.latin_implies_wide⟩
    intro hp
    by_contra hn
    obtain ⟨k,l,a,b,hk,hl,he,ha,hb,hp'⟩ := Classical.not_not.mp (mt (hi n p hp) hn)
    exact hn (hs k l n a b p hp' ((ih k (by omega) a).1 ha) ((ih l (by omega) b).1 hb))

end OMA.R_oeis_a070830_R1
