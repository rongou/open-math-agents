import OMAStatements.S_mo_227709

open OMA.S_mo_227709
open Filter Cardinal Set

namespace OMA.P_mo_227709

universe u
variable {α β : Type u} [LinearOrder α] [LinearOrder β]

lemma refineFamily (U : NormalMeasure α) {ι : Type u} (h : #ι ≤ #α)
    (s : ι → Set α) (hs : ∀ i, s i ∈ U.ultrafilter) :
    ∃ y : Set α, y ∈ U.ultrafilter ∧ ∀ i, ∃ a : α, y ∩ Ioi a ⊆ s i := by
  classical
  obtain ⟨e⟩ := (Cardinal.le_def ι α).mp h
  let f := Function.extend e s (fun _ => Set.univ)
  have hf : ∀ a, f a ∈ U.ultrafilter := by
    intro a
    by_cases he : ∃ i, e i = a
    · obtain ⟨i, rfl⟩ := he
      simpa only [f, e.injective.extend_apply] using hs i
    · rw [show f a = Set.univ from Function.extend_apply' _ _ _ he]
      exact univ_mem
  refine ⟨{b | ∀ a < b, b ∈ f a}, U.diagonal f hf, fun i => ⟨e i, ?_⟩⟩
  intro b hb
  have hmem := hb.1 (e i) hb.2
  simpa only [f, e.injective.extend_apply] using hmem

lemma memOfAlmost (U : NormalMeasure α) {y s : Set α}
    (hy : y ∈ U.ultrafilter) (h : ∃ a : α, y ∩ Ioi a ⊆ s) :
    s ∈ U.ultrafilter := by
  obtain ⟨a, ha⟩ := h
  exact mem_of_superset (inter_mem hy (U.tails a)) ha

lemma separate {U V : NormalMeasure α} (h : U ≠ V) :
    ∃ s : Set α, s ∈ U.ultrafilter ∧ s ∉ V.ultrafilter := by
  classical
  by_contra! hn
  have he : V.ultrafilter = U.ultrafilter := Ultrafilter.eq_of_le (fun s hs => hn s hs)
  apply h
  cases U
  cases V
  cases he
  rfl

lemma thin (e : β ↪ NormalMeasure α) (x : β → Set α)
    (hc : ∀ i : β, #(Iio i) ≤ #α)
    (hx : ∀ i, x i ∈ (e i).ultrafilter)
    (hn : ∀ j i, j < i → x j ∉ (e i).ultrafilter) :
    ∃ y : β → Set α, Discretizes e y ∧ BoundedIntersections y := by
  classical
  have hr (i : β) := refineFamily (e i) (hc i)
    (fun j : Iio i => (x j.1)ᶜ)
    (fun j => Ultrafilter.compl_mem_iff_notMem.mpr (hn j.1 i j.2))
  choose z hz hza using hr
  let y (i : β) := x i ∩ z i
  have hy (i : β) : y i ∈ (e i).ultrafilter := inter_mem (hx i) (hz i)
  have hlt (j i : β) (hji : j < i) : ∃ a : α, y i ∩ y j ⊆ Iic a := by
    obtain ⟨a, ha⟩ := hza i ⟨j, hji⟩
    refine ⟨a, fun b hb => ?_⟩
    change b ≤ a
    by_contra! hab
    exact (ha ⟨hb.1.2, hab⟩) hb.2.1
  have hbound : BoundedIntersections y := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · simpa only [inter_comm] using hlt i j h
    · exact hlt j i h
  refine ⟨y, ?_, hbound⟩
  intro i
  refine ⟨hy i, fun j hji hmem => ?_⟩
  obtain ⟨a, ha⟩ := hbound i j hji.symm
  have hm : y i ∩ y j ∈ (e j).ultrafilter := inter_mem hmem (hy j)
  have ht : Iic a ∈ (e j).ultrafilter := mem_of_superset hm ha
  exact (Ultrafilter.compl_mem_iff_notMem.mp (by simpa using (e j).tails a)) ht

lemma existsThin [WellFoundedLT β] (e : β ↪ NormalMeasure α)
    (hc : ∀ i : β, #(Iio i) ≤ #α) :
    ∃ (e' : β ↪ NormalMeasure α) (x : β → Set α),
      Discretizes e' x ∧ BoundedIntersections x := by
  classical
  by_cases h : ∀ i : β, ∃ s : Set α, s ∈ (e i).ultrafilter ∧
      ∀ j, j ≠ i → s ∉ (e j).ultrafilter
  · choose x hx using h
    obtain ⟨y, hy⟩ := thin e x hc (fun i => (hx i).1)
      (fun j i hij => (hx j).2 i (ne_of_gt hij))
    exact ⟨e, y, hy⟩
  push_neg at h
  obtain ⟨i₀, hi₀⟩ := h
  let U := e i₀
  let P := β × {s : Set α // s ∈ U.ultrafilter}
  have step (i : β) (g : ∀ j : β, j < i → P) :
      ∃ p : P, p.2.1 ∉ (e p.1).ultrafilter ∧
        ∀ j (hj : j < i), (g j hj).2.1 ∈ (e p.1).ultrafilter := by
    obtain ⟨z, hz, hza⟩ := refineFamily U (hc i)
      (fun j : Iio i => (g j.1 j.2).2.1)
      (fun j => (g j.1 j.2).2.2)
    obtain ⟨v, hv, hvz⟩ := hi₀ z hz
    obtain ⟨s, hs, hsv⟩ := separate (show U ≠ e v from fun h => hv (e.injective h.symm))
    exact ⟨⟨v, ⟨s, hs⟩⟩, hsv, fun j hj => memOfAlmost (e v) hvz (hza ⟨j, hj⟩)⟩
  let p : β → P := wellFounded_lt.fix (fun i g => Classical.choose (step i g))
  have hp (i : β) : (p i).2.1 ∉ (e (p i).1).ultrafilter ∧
      ∀ j, j < i → (p j).2.1 ∈ (e (p i).1).ultrafilter := by
    have eqn : p i = Classical.choose (step i (fun j _ => p j)) := by
      dsimp only [p]
      rw [WellFounded.fix_eq]
    rw [eqn]
    exact Classical.choose_spec (step i (fun j _ => p j))
  have hinj : Function.Injective (fun i => (p i).1) := by
    intro i j hij
    change (p i).1 = (p j).1 at hij
    rcases lt_trichotomy i j with h | h | h
    · have hm := (hp j).2 i h
      rw [← hij] at hm
      exact False.elim ((hp i).1 hm)
    · exact h
    · have hm := (hp i).2 j h
      rw [hij] at hm
      exact False.elim ((hp j).1 hm)
  let e' : β ↪ NormalMeasure α := ⟨fun i => e (p i).1, e.injective.comp hinj⟩
  let x (i : β) := ((p i).2.1)ᶜ
  obtain ⟨y, hy⟩ := thin e' x hc
    (fun i => Ultrafilter.compl_mem_iff_notMem.mpr (hp i).1)
    (fun j i hj => Ultrafilter.compl_notMem_iff.mpr ((hp i).2 j hj))
  exact ⟨e', y, hy⟩

end OMA.P_mo_227709

open OMA.P_mo_227709

theorem OMA.solution : type_of% @OMA.S_mo_227709.main := by
  intro κ hκ
  dsimp only
  have hc (i : (Order.succ κ).ord.ToType) : #(Iio i) ≤ #κ.ord.ToType := by
    rw [Cardinal.mk_toType, Cardinal.card_ord]
    exact Order.lt_succ_iff.mp (Cardinal.mk_Iio_toType_ord_lt i)
  constructor
  · intro e x hx
    exact thin e x hc (fun i => (hx i).1) (fun j i h => (hx j).2 i (ne_of_gt h))
  · intro h
    obtain ⟨e⟩ := (Cardinal.le_def _ _).mp
      (show #(Order.succ κ).ord.ToType ≤ #(NormalMeasure κ.ord.ToType) by simpa using h)
    exact existsThin e hc
