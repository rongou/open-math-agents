import OMAStatements.S_mo_232628
import Mathlib

/-!
For every x, f x + ((1-θ)s+θt) h x = (1-θ)(f x + s h x) + θ(f x + t h x), which is at
least (1-θ) dual s + θ dual t since each infimum is a lower bound and the weights are
nonnegative. Taking the infimum over the nonempty range gives the claim.
-/

theorem OMA.solution : type_of% @OMA.S_mo_232628.main := by
  intro X _ f h hb s t θ h0 h1
  unfold OMA.S_mo_232628.dual
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨x, rfl⟩
  nlinarith [mul_le_mul_of_nonneg_left (csInf_le (hb s) ⟨x, rfl⟩) (sub_nonneg.2 h1), mul_le_mul_of_nonneg_left (csInf_le (hb t) ⟨x, rfl⟩) h0]
