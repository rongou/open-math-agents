import OMAStatements.S_mo_317181
import Mathlib

-- Problem: mo-317181
-- Upstream: https://mathoverflow.net/questions/317181
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

noncomputable section


theorem OMA.solution : type_of% @OMA.S_mo_317181.main := by
  intro p hp G _ _ M _ _ _ _ _ _ _ X _ _ _ _ _ _ I S q r hs h
  have hr : OMA.S_mo_317181.Away I S r := by
    intro l _ g hg
    exact h.away l (by simp) g hg
  let a : M →+ X := q.liftOfSurjective hs.onto ⟨r, hs.universal r h.cont hr⟩
  have ha (g : G) : a (q g) = r g := by
    exact q.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hs.onto) _ g
  have hac : Continuous a := by
    apply (Topology.IsQuotientMap.of_surjective_continuous hs.onto hs.cont).continuous_iff.mpr
    have he : (a : M → X) ∘ q = r := funext ha
    rw [he]
    exact h.cont
  let f : M →ₗ[ℤ_[p]] X :=
    { a with
      map_smul' := by
        intro c x
        change a (c • x) = c • a x
        refine PadicInt.denseRange_natCast.induction_on c ?_ ?_
        · exact isClosed_eq (hac.comp (continuous_id.smul continuous_const))
            (continuous_id.smul continuous_const)
        · intro n
          simpa only [Nat.cast_smul_eq_nsmul] using a.map_nsmul n x }
  have hf (g : G) : f (q g) = r g := ha g
  have hfc : Continuous f := hac
  have hfs : Function.Surjective f := by
    intro x
    obtain ⟨g, rfl⟩ := h.onto x
    exact ⟨q g, hf g⟩
  let K := OMA.S_mo_317181.inertiaSpan (p := p) I S q
  let hKclosed : IsClosed (K : Set M) := Submodule.isClosed_topologicalClosure _
  have mem_K (l : ℕ) (hl : l ∈ S) (g : G) (hg : g ∈ I l) : q g ∈ K :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨l, hl, g, hg, rfl⟩)
  have hKker : K ≤ LinearMap.ker f := by
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro x ⟨l, _, g, hg, rfl⟩
      exact LinearMap.mem_ker.mpr ((hf g).trans (h.away l (by simp) g hg))
    · exact isClosed_eq hfc continuous_const
  let s : G →+ (M ⧸ K) := K.mkQ.toAddMonoidHom.comp q
  have hsAway : OMA.S_mo_317181.Away I ∅ s := by
    intro l _ g hg
    change K.mkQ (q g) = 0
    by_cases hl : l ∈ S
    · exact (Submodule.Quotient.mk_eq_zero (p := K)).mpr (mem_K l hl g hg)
    · rw [hs.away l hl g hg, map_zero]
  have hrker : r.ker ≤ s.ker :=
    h.universal s (K.continuous_mkQ.comp hs.cont) hsAway
  have hker : LinearMap.ker f = K := by
    refine le_antisymm ?_ hKker
    intro x hx
    obtain ⟨g, rfl⟩ := hs.onto x
    have hrg : g ∈ r.ker := AddMonoidHom.mem_ker.mpr ((hf g).symm.trans hx)
    exact (Submodule.Quotient.mk_eq_zero (p := K)).mp (AddMonoidHom.mem_ker.mp (hrker hrg))
  refine ⟨⟨f, hfc, hfs, hf, hker⟩, f.rank_le_of_surjective hfs, ?_⟩
  change Module.rank ℤ_[p] M = Module.rank ℤ_[p] X + Module.rank ℤ_[p] K
  rw [← hker]
  exact LinearMap.rank_eq_of_surjective hfs
