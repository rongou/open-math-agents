import OMAStatements.S_mo_195431
import Mathlib
open CategoryTheory OMA.S_mo_195431
theorem OMA.solution : type_of% @OMA.S_mo_195431.main := by
  intro K _
  have P {a b : SimplexCategory} (f : a ⟶ b) {g} (h : Scalar K b g) : Scalar K a (g ∘ push K f) := by
    induction h <;> first | exact .coord (_ ∘ f.toOrderHom) | constructor <;> assumption
  have E {a : SimplexCategory} {n} (x : Delta K a → Fin n → K) (hx : ∀ i, Scalar K a (x · i)) (p : MvPolynomial (Fin n) K) : Scalar K a (fun t => MvPolynomial.eval (x t) p) := by
    induction p using MvPolynomial.induction_on with
    | C c => simpa using Scalar.const (a := a) c
    | add p q hp hq => simpa [Pi.add_def] using hp.add hq
    | mul_X p i hp => simpa [Pi.mul_def] using hp.mul (hx i)
  have B {X Y : Type} {P : ∀ a, (Delta K a → X) → Prop} {Q : ∀ a, (Delta K a → Y) → Prop} (hp : Stable P) (hq : Stable Q) (φ : X → Y) (hφ : ∀ a s, P a s → Q a (φ ∘ s)) : ChainTheory P Q φ :=
    ⟨hp, hq, { app a := TypeCat.ofHom fun s => ⟨φ ∘ s.val, hφ _ _ s.2⟩ }, fun _ _ => rfl, _, rfl⟩
  have A {m r} (F : Fin r → MvPolynomial (Fin m) K) : Stable (APlot K F) := fun f _ h i => P f (h i)
  have S {m r} (F : Fin r → MvPolynomial (Fin (m+1)) K) : Stable (PPlot K F) := fun f _ ⟨v, hv, hw⟩ => ⟨v ∘ push K f, fun _ => hv _, fun i => P f (hw i)⟩
  refine ⟨fun F G φ p hp => B (A F) (A G) _ fun a s hs i => ?_, fun F G _ _ φ p _ hp => B (S F) (S G) _ fun a s ⟨v, hv, hw⟩ => ?_⟩
  · simpa only [Function.comp_apply, hp] using E (fun t => (s t).val) hs (p i)
  choose y hy he using hp
  exact ⟨y ∘ v, fun t => by simpa only [Function.comp_apply, hv] using hy (v t), fun i => by simpa only [Function.comp_apply, he] using E (fun t => (v t).val) hw (p i)⟩
