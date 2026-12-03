import OMAStatements.S_mo_366014
import Mathlib

open OMA.S_mo_366014
universe u
private abbrev V := ZFSet.{u}
private def tag (a : V) := ZFSet.pair ∅ a
private def edge (a b : V) := ∃ s, b = tag s ∧ a ∈ s
private theorem tagged (s : V) : IsSet edge (tag ∅) (tag s) := by
  classical
  by_cases h : ∃ a, a ∈ s
  · obtain ⟨a,ha⟩ := h
    exact Or.inr ⟨a,s,rfl,ha⟩
  · exact Or.inl (congrArg tag (ZFSet.ext fun a => by simp [show a ∉ s from fun ha => h ⟨a,ha⟩]))
private theorem untag {x : V} (h : IsSet edge (tag ∅) x) : ∃ s, x = tag s := by
  rcases h with h | ⟨_,s,h,_⟩
  · exact ⟨_,h⟩
  · exact ⟨_,h⟩
private theorem ed (a s : V) : edge a (tag s) ↔ a ∈ s := by
  constructor
  · rintro ⟨t,h,ht⟩
    simpa [(ZFSet.pair_inj.mp h).2] using ht
  · exact fun h => ⟨_,rfl,h⟩

theorem OMA.solution : type_of% @OMA.S_mo_366014.main := by
  classical
  refine ⟨V,edge,tag ∅,ZFSet.pair {∅},?_,?_,?_,?_,?_,?_,?_⟩
  · apply Subrelation.wf _ ZFSet.mem_wf.transGen
    rintro a b ⟨s,rfl,ha⟩
    apply Relation.TransGen.tail (c := tag s) (b := ({∅,s} : V))
    · exact Relation.TransGen.tail (.single ha) (ZFSet.mem_pair.mpr (Or.inr rfl))
    · exact ZFSet.mem_pair.mpr (Or.inr rfl)
  · exact fun a h => ZFSet.notMem_empty a ((ed _ _).mp h)
  · intro x y hx hy h
    obtain ⟨s,rfl⟩ := untag hx
    obtain ⟨t,rfl⟩ := untag hy
    exact congrArg tag (ZFSet.ext fun a => (ed a s).symm.trans ((h a).trans (ed a t)))
  · intro x
    by_cases h : IsSet edge (tag ∅) x
    · obtain ⟨s,rfl⟩ := untag h
      apply small_of_injective (f := fun z : {a // edge a (tag s)} => (⟨z.val,(ed _ _).mp z.property⟩ : s))
      exact fun a b h => Subtype.ext (congrArg (fun q : s => (q : V)) h)
    · haveI : IsEmpty {a // edge a x} := ⟨fun a => h (Or.inr ⟨_,a.property⟩)⟩
      infer_instance
  · intro I f
    exact ⟨_,tagged (ZFSet.range f),fun z => (ed _ _).trans ZFSet.mem_range⟩
  · intro x _ h
    obtain ⟨s,hs⟩ := untag h
    have hh := (ZFSet.pair_inj.mp hs).1
    have hm : (∅ : V) ∈ ({∅} : V) := ZFSet.mem_singleton.mpr rfl
    rw [hh] at hm
    exact ZFSet.notMem_empty _ hm
  · exact fun _ _ _ _ h => (ZFSet.pair_inj.mp h).2
