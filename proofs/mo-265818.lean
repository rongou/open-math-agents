import OMAStatements.S_mo_265818

open OMA.S_mo_265818

namespace OMA.P_mo_265818

theorem conj_mem_iff {E : Type*} [Group E] {G : Subgroup E} (hG : G.index = 2) {x y : E}
    (h : IsConj x y) : x ∈ G ↔ y ∈ G := by
  have hn := Subgroup.normal_of_index_eq_two hG
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  constructor
  · intro hx
    rw [← hc]
    exact hn.conj_mem x hx c
  · intro hy
    have : c⁻¹ * y * c⁻¹⁻¹ = x := by rw [← hc]; group
    rw [← this]
    exact hn.conj_mem y hy c⁻¹

theorem mem_range_iff {E : Type*} [Group E] {G : Subgroup E} (hG : G.index = 2) (x : E) :
    ConjClasses.mk x ∈ Set.range (ConjClasses.map G.subtype) ↔ x ∈ G := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective c
    have h1 : ConjClasses.mk (g : E) = ConjClasses.mk x := hc
    rw [ConjClasses.mk_eq_mk_iff_isConj] at h1
    exact (conj_mem_iff hG h1).1 g.2
  · intro hx
    exact ⟨ConjClasses.mk ⟨x, hx⟩, rfl⟩

theorem mem_outer_iff {E : Type*} [Group E] {G : Subgroup E} (hG : G.index = 2) (x : E) :
    ConjClasses.mk x ∈ outerColumns G ↔ x ∉ G := by
  unfold outerColumns
  constructor
  · rintro ⟨y, hy, h1⟩
    rw [ConjClasses.mk_eq_mk_iff_isConj] at h1
    intro hx
    exact hy ((conj_mem_iff hG h1).2 hx)
  · intro hx
    exact ⟨x, hx, rfl⟩

theorem odd_mem {E : Type*} [Group E] {G : Subgroup E} (hG : G.index = 2) (x : E)
    (hx : Odd (orderOf x)) : x ∈ G := by
  obtain ⟨k, hk⟩ := hx
  have h1 : x ^ (orderOf x + 1) = x := by rw [pow_succ, pow_orderOf_eq_one, one_mul]
  have h2 : x ^ (orderOf x + 1) = (x ^ 2) ^ (k + 1) := by
    rw [← pow_mul, hk]; congr 1
  rw [← h1, h2]
  exact G.pow_mem (Subgroup.sq_mem_of_index_two hG x) _

end OMA.P_mo_265818

open OMA.P_mo_265818 in
theorem OMA.solution : type_of% @OMA.S_mo_265818.main := by
  intro E _ _ G hG
  refine ⟨?_, ?_⟩
  · ext c
    obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective c
    rw [Set.mem_compl_iff, mem_outer_iff hG, mem_range_iff hG]
  · intro x hx
    have hxG := odd_mem hG x hx
    exact ⟨(mem_range_iff hG x).2 hxG, fun h => (mem_outer_iff hG x).1 h hxG⟩
