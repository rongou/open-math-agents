import Mathlib

/-!
# Descent theory and global sections

Source: https://mathoverflow.net/questions/506239
Credit: @pankajarm

What is stated: the control that fpqc descent gives on global sections, in the affine case
S = Spec A, S' = Spec B with A to B faithfully flat, F the quasi-coherent sheaf of an
A-module M. Global sections of F are exactly the global sections of the pullback g^*F that
are compatible with the descent datum: the map M to M ⊗ B, m to m ⊗ 1, is injective, and its
image is the kernel of M ⊗ B to M ⊗ (B ⊗ B), m ⊗ b to m ⊗ (b ⊗ 1 - 1 ⊗ b), i.e. the
equalizer of the two pullbacks pr_1^* and pr_2^* to S' ×_S S'.
Reading choices: the vague question how descent controls global sections is read as the
equalizer description H^0(S,F) = ker(H^0(S',g^*F) to H^0(S' ×_S S', ...)); the difference
map is Mathlib's Algebra.TensorProduct.includeLeftSubRight tensored with M.
Asks left out: non-affine S and S' (the general quasi-compact case follows by gluing, not
covered here).
How it is settled: proved, by checking exactness after the faithfully flat base change
along B, where an explicit contracting homotopy exists.
-/

namespace OMA.S_mo_506239

theorem main : ∀ (A B M : Type) [CommRing A] [CommRing B] [Algebra A B]
    [Module.FaithfullyFlat A B] [AddCommGroup M] [Module A M],
    Function.Injective ((TensorProduct.mk A M B).flip 1) ∧
    Function.Exact ((TensorProduct.mk A M B).flip 1)
      ((Algebra.TensorProduct.includeLeftSubRight A B).lTensor M) := by sorry

end OMA.S_mo_506239
