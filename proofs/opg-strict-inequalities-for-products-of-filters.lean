import OMAStatements.S_opg_strict_inequalities_for_products_of_filters

import Mathlib.Order.Filter.Curry

open Filter Set
open scoped Topology
open OMA.S_opg_strict_inequalities_for_products_of_filters

namespace StrictFilterWitness

 abbrev positiveGerm := nhdsWithin (0 : ℝ) (Ioi 0)
 abbrev IsPositive {α : Type*} (F : Filter α) (s : Set α) := Meshes F s
 abbrev CoversProduct {α β : Type*} (F : Filter α) (G : Filter β) (r : Set (α × β)) :=
  MeetsRectangles F G r
 abbrev secondProduct {α β : Type*} (F : Filter α) (G : Filter β) :=
  Filter.generate {r | MeetsRectangles F G r}
 abbrev leftOblique {α β : Type*} (F : Filter α) (G : Filter β) :=
  Filter.generate {r | ∃ t ∈ G, MeetsRectangles F (Filter.principal t) r}
 abbrev StrictChain {α β : Type*} (F : Filter α) (G : Filter β) :=
  secondProduct F G < leftOblique F G ∧ leftOblique F G < F ×ˢ G

 lemma principalInf {α : Type*} (q : Set α → Prop) :
    (⨅ r : {r : Set α // q r}, Filter.principal r.val) = Filter.generate {r | q r} := by
  rw [Filter.generate_eq_biInf, iInf_subtype]
  rfl


 abbrev P := positiveGerm

 lemma smallPoint {S : Set ℝ} (h : IsPositive P S) {t : ℝ} (ht : 0 < t) :
    ∃ x ∈ S, 0 < x ∧ x < t :=
  h (Ioo 0 t) (Ioo_mem_nhdsGT ht)

 lemma ofMember {S : Set ℝ} (h : S ∈ P) : IsPositive P S := by
  intro T ht
  have hp : (P : Filter ℝ).NeBot := inferInstance
  exact Filter.nonempty_of_mem (inter_mem h ht)

 def lower : Set (ℝ × ℝ) := {p | p.1 < p.2}
 def upper : Set (ℝ × ℝ) := {p | p.2 < p.1}

 lemma second_eq_bot : secondProduct P P = ⊥ := by
  have hlow : lower ∈ secondProduct P P := by
    apply Filter.mem_generate_of_mem
    intro X Y hx hy
    obtain ⟨y, hyY, hypos, _⟩ := smallPoint hy zero_lt_one
    obtain ⟨x, hxX, _, hxy⟩ := smallPoint hx hypos
    exact ⟨(x,y), ⟨hxX,hyY⟩, hxy⟩
  have hupp : upper ∈ secondProduct P P := by
    apply Filter.mem_generate_of_mem
    intro X Y hx hy
    obtain ⟨x, hxX, hxpos, _⟩ := smallPoint hx zero_lt_one
    obtain ⟨y, hyY, _, hyx⟩ := smallPoint hy hxpos
    exact ⟨(x,y), ⟨hxX,hyY⟩, hyx⟩
  apply empty_mem_iff_bot.mp
  apply mem_of_superset (inter_mem hlow hupp)
  intro p h
  exact ((lt_asymm (show p.1 < p.2 from h.1)) (show p.2 < p.1 from h.2)).elim

 lemma largeColumn {S : Set ℝ} {R : Set (ℝ × ℝ)}
    (hR : CoversProduct P (Filter.principal S) R) {y : ℝ} (hy : y ∈ S) :
    {x | (x,y) ∈ R} ∈ P := by
  by_contra hn
  let X : Set ℝ := {x | (x,y) ∉ R}
  have hx : IsPositive P X := by
    intro T ht
    by_contra h
    apply hn
    apply mem_of_superset ht
    intro x hxt
    by_contra hxy
    exact h ⟨x, hxy, hxt⟩
  have hy' : IsPositive (Filter.principal S) {y} := by
    intro T ht
    exact ⟨y, rfl, ht hy⟩
  obtain ⟨⟨a,b⟩, ⟨ha,hb⟩, hab⟩ := hR X {y} hx hy'
  have heq : b = y := hb
  subst b
  exact ha hab

 lemma left_ne_bot : leftOblique P P ≠ ⊥ := by
  let iter : Filter (ℝ × ℝ) := Filter.map Prod.swap (P.curry P)
  have le : iter ≤ leftOblique P P := by
    apply le_generate_iff.mpr
    rintro R ⟨S, hS, hR⟩
    change {y | {x | (x,y) ∈ R} ∈ P} ∈ P
    exact mem_of_superset hS (fun y hy => largeColumn hR hy)
  intro eq
  have hem : (∅ : Set (ℝ × ℝ)) ∈ iter := le (eq ▸ Filter.empty_mem_iff_bot.mpr rfl)
  change {y : ℝ | {x : ℝ | (x,y) ∈ (∅ : Set (ℝ × ℝ))} ∈ P} ∈ P at hem
  have hp : (P : Filter ℝ).NeBot := inferInstance
  obtain ⟨y, h⟩ := Filter.nonempty_of_mem hem
  change {x : ℝ | (x,y) ∈ (∅ : Set (ℝ × ℝ))} ∈ P at h
  obtain ⟨_, h'⟩ := Filter.nonempty_of_mem h
  exact h'

 lemma left_le_prod : leftOblique P P ≤ P ×ˢ P := by
  intro R hR
  obtain ⟨A, hA, B, hB, sub⟩ := mem_prod_iff.mp hR
  apply mem_of_superset _ sub
  apply Filter.mem_generate_of_mem
  refine ⟨B, hB, ?_⟩
  intro X Y hx hy
  obtain ⟨x, hxX, hxa⟩ := hx A hA
  obtain ⟨y, hyY, hyb⟩ := hy B (by exact Subset.rfl)
  exact ⟨(x,y), ⟨hxX,hyY⟩, hxa, hyb⟩

 lemma lower_in_left : lower ∈ leftOblique P P := by
  apply Filter.mem_generate_of_mem
  refine ⟨Ioi (0 : ℝ), self_mem_nhdsWithin, ?_⟩
  intro X Y hx hy
  obtain ⟨y, hyY, hypos⟩ := hy _ (by exact Subset.rfl)
  obtain ⟨x, hxX, _, hxy⟩ := smallPoint hx hypos
  exact ⟨(x,y), ⟨hxX,hyY⟩, hxy⟩

 lemma lower_not_prod : lower ∉ P ×ˢ P := by
  intro h
  obtain ⟨A, hA, B, hB, hrect⟩ := mem_prod_iff.mp h
  obtain ⟨x, hxA, hxpos, _⟩ := smallPoint (ofMember hA) zero_lt_one
  obtain ⟨y, hyB, _, hyx⟩ := smallPoint (ofMember hB) hxpos
  exact (not_lt_of_ge hyx.le) (hrect (show (x,y) ∈ A ×ˢ B from ⟨hxA,hyB⟩))

 lemma chain : StrictChain P P := by
  constructor
  · rw [second_eq_bot]
    exact bot_lt_iff_ne_bot.mpr left_ne_bot
  · exact lt_of_le_not_ge left_le_prod (fun h => lower_not_prod (h lower_in_left))

 theorem statedChain : BothStrict P P := by
  simpa only [BothStrict, second, oblique, principalInf] using chain

end StrictFilterWitness

open StrictFilterWitness in
theorem OMA.solution : type_of% @OMA.S_opg_strict_inequalities_for_products_of_filters.main :=
  ⟨⟨ℝ, ℝ, P, P, statedChain⟩, statedChain⟩
