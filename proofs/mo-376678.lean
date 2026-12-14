import OMAStatements.S_mo_376678
import Mathlib

/-!
By induction `S (X n) = D^[n] (S (X 0))` since `X (n+1) = δ (X n)`. A ring hom out of
`MvPolynomial` is determined by its values on `C a` and `X n` (`MvPolynomial.ringHom_ext`),
which gives the evaluation formula and uniqueness. Finally `S (δ^[k] P) = D^[k] (S P)`, and
`D^[k] 0 = 0` when `D 0 = 0`.
-/

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_376678.main := by
  intro A _ D δ hδ
  have key : ∀ S : MvPolynomial ℕ A →+* A, (∀ p, S (δ p) = D (S p)) →
      ∀ n, S (X n) = D^[n] (S (X 0)) := by
    intro S hS n
    induction n with
    | zero => rfl
    | succ n ih => rw [← hδ n, hS, ih, Function.iterate_succ_apply']
  have key2 : ∀ S : MvPolynomial ℕ A →+* A, (∀ a, S (C a) = a) → (∀ p, S (δ p) = D (S p)) →
      ∀ p, S p = eval₂ (RingHom.id A) (fun n => D^[n] (S (X 0))) p := by
    intro S hC hS p
    have hSe : S = eval₂Hom (RingHom.id A) (fun n => D^[n] (S (X 0))) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp [hC]
      · intro n
        simp [key S hS n]
    exact RingHom.congr_fun hSe p
  refine ⟨fun S hC hS => ⟨key S hS, key2 S hC hS⟩, ?_, ?_⟩
  · intro S₁ S₂ hC₁ hS₁ hC₂ hS₂ h0
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [hC₁, hC₂]
    · intro n
      rw [key S₁ hS₁ n, key S₂ hS₂ n, h0]
  · intro hD S P hS hP k
    have hit : ∀ j : ℕ, S (δ^[j] P) = D^[j] (S P) := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply', hS, ih, Function.iterate_succ_apply']
    rw [hit, hP]
    exact Function.iterate_fixed hD k
