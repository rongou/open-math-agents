import Mathlib

/-!
# ℤ₂-grading by Hodge star operator (for signature theorem)
Source: https://mathoverflow.net/questions/354580

The question is reconciled by the general linear-algebra fact that an involution
on a complex vector space gives a unique decomposition of every vector into its
+1 and -1 eigenspace components.  Thus the grading is a direct-sum grading;
individual arbitrary vectors need not be homogeneous.
-/

namespace OMA.S_mo_354580

theorem main :
    ∀ (V : Type*) [AddCommGroup V] [Module ℂ V]
      (σ : V →ₗ[ℂ] V), σ.comp σ = LinearMap.id →
      ∀ v : V, ∃! p : V × V,
        σ p.1 = p.1 ∧ σ p.2 = -p.2 ∧ v = p.1 + p.2 := by
  sorry

end OMA.S_mo_354580
