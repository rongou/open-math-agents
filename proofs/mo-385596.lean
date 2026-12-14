import OMAStatements.S_mo_385596

/-!
# Proof of MathOverflow 385596: Monads, modules, and the bicompletion under Kleisli and Eilenberg-Moore objects

Purely constructive proof (zero `Classical.choice`) of all five parts of `OMA.S_mo_385596.main`.
Key architectural insight: we first establish the free right-module and free left-module embeddings
`EM(C)(S, T) -> Mod(C)(S, T)` and `KL(C)(S, T) -> Mod(C)(S, T)` (Part 3), proving they are
bijections on 2-cells. All vertical category laws of `EM(C)` and `KL(C)` (Parts 1 and 2) then
follow immediately by transport of structure from `BimodCell`!
-/

namespace OMA.P_mo_385596

open OMA.S_mo_385596 OMA.S_mo_385596.TwoCat

/-! ## General `cast₂` and Whiskering Calculus in a Strict 2-Category -/

private theorem cast₂_trans (C : TwoCat) {A B : C.Obj} {f₁ f₂ f₃ g₁ g₂ g₃ : C.Hom₁ A B}
    (hf₁ : f₁ = f₂) (hf₂ : f₂ = f₃) (hg₁ : g₁ = g₂) (hg₂ : g₂ = g₃) (α : C.Hom₂ f₁ g₁) :
    C.cast₂ hf₂ hg₂ (C.cast₂ hf₁ hg₁ α) = C.cast₂ (hf₁.trans hf₂) (hg₁.trans hg₂) α := by
  cases hf₁; cases hf₂; cases hg₁; cases hg₂; rfl

private theorem cast₂_eq_of_heq (C : TwoCat) {A B : C.Obj} {f₁ f₂ g₁ g₂ : C.Hom₁ A B}
    (hf : f₁ = f₂) (hg : g₁ = g₂) {α : C.Hom₂ f₁ g₁} {β : C.Hom₂ f₂ g₂}
    (h : HEq α β) : C.cast₂ hf hg α = β := by
  cases hf; cases hg; exact eq_of_heq h

private theorem cast₂_heq (C : TwoCat) {A B : C.Obj} {f₁ f₂ g₁ g₂ : C.Hom₁ A B}
    (hf : f₁ = f₂) (hg : g₁ = g₂) (α : C.Hom₂ f₁ g₁) :
    HEq (C.cast₂ hf hg α) α := by
  cases hf; cases hg; exact HEq.rfl

private theorem vcomp_cast₂_left (C : TwoCat) {A B : C.Obj} {f g h₁ h₂ : C.Hom₁ A B}
    (hh : h₁ = h₂) (β : C.Hom₂ g h₁) (α : C.Hom₂ f g) :
    C.vcomp (C.cast₂ rfl hh β) α = C.cast₂ rfl hh (C.vcomp β α) := by
  cases hh; rfl

private theorem vcomp_cast₂_right (C : TwoCat) {A B : C.Obj} {f₁ f₂ g h : C.Hom₁ A B}
    (hf : f₁ = f₂) (β : C.Hom₂ g h) (α : C.Hom₂ f₁ g) :
    C.vcomp β (C.cast₂ hf rfl α) = C.cast₂ hf rfl (C.vcomp β α) := by
  cases hf; rfl

private theorem vcomp_cast₂_mid (C : TwoCat) {A B : C.Obj} {f g₁ g₂ h : C.Hom₁ A B}
    (hg : g₁ = g₂) (β : C.Hom₂ g₁ h) (α : C.Hom₂ f g₁) :
    C.vcomp (C.cast₂ hg rfl β) (C.cast₂ rfl hg α) = C.vcomp β α := by
  cases hg; rfl

private theorem cast₂_vcomp_cast₂ (C : TwoCat) {A B : C.Obj} {f₁ f₂ g₁ g₂ h₁ h₂ : C.Hom₁ A B}
    (hf : f₁ = f₂) (hg : g₁ = g₂) (hh : h₁ = h₂) (β : C.Hom₂ g₁ h₁) (α : C.Hom₂ f₁ g₁) :
    C.vcomp (C.cast₂ hg hh β) (C.cast₂ hf hg α) = C.cast₂ hf hh (C.vcomp β α) := by
  cases hf; cases hg; cases hh; rfl

private theorem vcomp_cast₂_mid_right (C : TwoCat) {A B : C.Obj} {f₁ f₂ g₁ g₂ h : C.Hom₁ A B}
    (hf : f₁ = f₂) (hg : g₁ = g₂) (β : C.Hom₂ g₁ h) (α : C.Hom₂ f₁ g₁) :
    C.vcomp (C.cast₂ hg rfl β) (C.cast₂ hf hg α) = C.vcomp β (C.cast₂ hf rfl α) := by
  cases hf; cases hg; rfl

private theorem vcomp_cast₂_mid_right_symm (C : TwoCat) {A B : C.Obj} {f₁ f₂ g₁ g₂ h : C.Hom₁ A B}
    (hf : f₁ = f₂) (hg : g₁ = g₂) (β : C.Hom₂ g₁ h) (α : C.Hom₂ f₁ g₂) :
    C.vcomp (C.cast₂ hg rfl β) (C.cast₂ hf rfl α) = C.vcomp β (C.cast₂ hf hg.symm α) := by
  cases hf; cases hg; rfl

private theorem vcomp_cast₂_mid_shift3 (C : TwoCat) {A B : C.Obj} {f₁ f₂ g₁ g₂ g₃ h : C.Hom₁ A B}
    (hf : f₁ = f₂) (hg1 : g₁ = g₂) (hg2 : g₂ = g₃) (β : C.Hom₂ g₁ h) (α : C.Hom₂ f₁ g₂) :
    C.vcomp (C.cast₂ (hg1.trans hg2) rfl β) (C.cast₂ hf hg2 α) =
    C.cast₂ hf rfl (C.vcomp (C.cast₂ hg1 rfl β) α) := by
  cases hf; cases hg1; cases hg2; rfl

private theorem whiskL_cast₂ (C : TwoCat) {A B D : C.Obj} (k : C.Hom₁ B D)
    {f₁ f₂ g₁ g₂ : C.Hom₁ A B} (hf : f₁ = f₂) (hg : g₁ = g₂) (α : C.Hom₂ f₁ g₁) :
    C.whiskL k (C.cast₂ hf hg α) =
    C.cast₂ (congrArg (C.comp₁ k) hf) (congrArg (C.comp₁ k) hg) (C.whiskL k α) := by
  cases hf; cases hg; rfl

private theorem whiskR_cast₂ (C : TwoCat) {A B D : C.Obj}
    {f₁ f₂ g₁ g₂ : C.Hom₁ B D} (hf : f₁ = f₂) (hg : g₁ = g₂) (α : C.Hom₂ f₁ g₁)
    (k : C.Hom₁ A B) :
    C.whiskR (C.cast₂ hf hg α) k =
    C.cast₂ (congrArg (fun x => C.comp₁ x k) hf) (congrArg (fun x => C.comp₁ x k) hg)
      (C.whiskR α k) := by
  cases hf; cases hg; rfl

private theorem whiskL_id₁_eq (C : TwoCat) {A B : C.Obj} {f₁ f₂ : C.Hom₁ A B}
    (α : C.Hom₂ f₁ f₂) :
    C.cast₂ (C.id₁_comp₁ f₁) (C.id₁_comp₁ f₂) (C.whiskL (C.id₁ B) α) = α :=
  cast₂_eq_of_heq C _ _ (C.whiskL_id₁ α)

private theorem whiskR_id₁_eq (C : TwoCat) {A B : C.Obj} {g₁ g₂ : C.Hom₁ A B}
    (α : C.Hom₂ g₁ g₂) :
    C.cast₂ (C.comp₁_id₁ g₁) (C.comp₁_id₁ g₂) (C.whiskR α (C.id₁ A)) = α :=
  cast₂_eq_of_heq C _ _ (C.whiskR_id₁ α)

private theorem whiskL_comp₁_eq (C : TwoCat) {A B D E : C.Obj}
    (h : C.Hom₁ D E) (g : C.Hom₁ B D) {f₁ f₂ : C.Hom₁ A B} (α : C.Hom₂ f₁ f₂) :
    C.cast₂ (C.comp₁_assoc h g f₁) (C.comp₁_assoc h g f₂) (C.whiskL (C.comp₁ h g) α) =
    C.whiskL h (C.whiskL g α) :=
  cast₂_eq_of_heq C _ _ (C.whiskL_comp₁ h g α)

private theorem whiskR_comp₁_eq (C : TwoCat) {A B D E : C.Obj}
    {h₁ h₂ : C.Hom₁ D E} (α : C.Hom₂ h₁ h₂) (g : C.Hom₁ B D) (f : C.Hom₁ A B) :
    C.cast₂ (C.comp₁_assoc h₁ g f).symm (C.comp₁_assoc h₂ g f).symm
      (C.whiskR α (C.comp₁ g f)) =
    C.whiskR (C.whiskR α g) f :=
  cast₂_eq_of_heq C _ _ (C.whiskR_comp₁ α g f)

private theorem whiskL_whiskR_eq (C : TwoCat) {A B D E : C.Obj}
    (h : C.Hom₁ D E) {g₁ g₂ : C.Hom₁ B D} (α : C.Hom₂ g₁ g₂) (f : C.Hom₁ A B) :
    C.cast₂ (C.comp₁_assoc h g₁ f).symm (C.comp₁_assoc h g₂ f).symm
      (C.whiskL h (C.whiskR α f)) =
    C.whiskR (C.whiskL h α) f :=
  cast₂_eq_of_heq C _ _ (C.whiskL_whiskR h α f)

private theorem interchange_whiskL_unit (C : TwoCat) {A B : C.Obj} {f g : C.Hom₁ A B}
    {s : C.Hom₁ A A} (α : C.Hom₂ f g) (u : C.Hom₂ (C.id₁ A) s) :
    C.vcomp (C.whiskR α s) (C.cast₂ (C.comp₁_id₁ f) rfl (C.whiskL f u)) =
    C.vcomp (C.cast₂ (C.comp₁_id₁ g) rfl (C.whiskL g u)) α := by
  rw [vcomp_cast₂_right, C.interchange α u]
  rw [← vcomp_cast₂_mid C (C.comp₁_id₁ g) (C.whiskL g u) (C.whiskR α (C.id₁ A))]
  rw [← vcomp_cast₂_right, cast₂_trans, whiskR_id₁_eq C α]

private theorem interchange_whiskR_unit (C : TwoCat) {A B : C.Obj} {f g : C.Hom₁ A B}
    {t : C.Hom₁ B B} (α : C.Hom₂ f g) (u : C.Hom₂ (C.id₁ B) t) :
    C.vcomp (C.whiskL t α) (C.cast₂ (C.id₁_comp₁ f) rfl (C.whiskR u f)) =
    C.vcomp (C.cast₂ (C.id₁_comp₁ g) rfl (C.whiskR u g)) α := by
  rw [vcomp_cast₂_right, ← C.interchange u α]
  rw [← vcomp_cast₂_mid C (C.id₁_comp₁ g) (C.whiskR u g) (C.whiskL (C.id₁ B) α)]
  rw [← vcomp_cast₂_right, cast₂_trans, whiskL_id₁_eq C α]

private theorem interchange_whiskL_mult (C : TwoCat) {A B : C.Obj} {f g : C.Hom₁ A B}
    {s : C.Hom₁ A A} (α : C.Hom₂ f g) (m : C.Hom₂ (C.comp₁ s s) s) :
    C.vcomp (C.whiskR α s) (C.cast₂ (C.comp₁_assoc f s s).symm rfl (C.whiskL f m)) =
    C.vcomp (C.cast₂ (C.comp₁_assoc g s s).symm rfl (C.whiskL g m))
      (C.whiskR (C.whiskR α s) s) := by
  rw [vcomp_cast₂_right, C.interchange α m]
  rw [← vcomp_cast₂_mid C (C.comp₁_assoc g s s).symm (C.whiskL g m) (C.whiskR α (C.comp₁ s s))]
  rw [← vcomp_cast₂_right, cast₂_trans, whiskR_comp₁_eq C α s s]

private theorem interchange_whiskR_mult (C : TwoCat) {A B : C.Obj} {f g : C.Hom₁ A B}
    {t : C.Hom₁ B B} (α : C.Hom₂ f g) (m : C.Hom₂ (C.comp₁ t t) t) :
    C.vcomp (C.whiskL t α) (C.cast₂ (C.comp₁_assoc t t f) rfl (C.whiskR m f)) =
    C.vcomp (C.cast₂ (C.comp₁_assoc t t g) rfl (C.whiskR m g))
      (C.whiskL t (C.whiskL t α)) := by
  rw [vcomp_cast₂_right, ← C.interchange m α]
  rw [← vcomp_cast₂_mid C (C.comp₁_assoc t t g) (C.whiskR m g) (C.whiskL (C.comp₁ t t) α)]
  rw [← vcomp_cast₂_right, cast₂_trans, whiskL_comp₁_eq C t t α]

/-- Interchange between `whiskL k` on the left and `whiskR` on the right with associator cast. -/
private theorem interchange_whiskL_whiskR (C : TwoCat) {A B D E : C.Obj}
    (k : C.Hom₁ D E) {g₁ g₂ : C.Hom₁ B D} (β : C.Hom₂ g₁ g₂)
    {f₁ f₂ : C.Hom₁ A B} (α : C.Hom₂ f₁ f₂) :
    C.vcomp (C.cast₂ (C.comp₁_assoc k g₁ f₂) (C.comp₁_assoc k g₂ f₂)
              (C.whiskR (C.whiskL k β) f₂))
      (C.whiskL k (C.whiskL g₁ α)) =
    C.vcomp (C.whiskL k (C.whiskL g₂ α))
      (C.cast₂ (C.comp₁_assoc k g₁ f₁) (C.comp₁_assoc k g₂ f₁)
        (C.whiskR (C.whiskL k β) f₁)) := by
  have h1 : C.cast₂ (C.comp₁_assoc k g₁ f₂) (C.comp₁_assoc k g₂ f₂)
      (C.whiskR (C.whiskL k β) f₂) = C.whiskL k (C.whiskR β f₂) := by
    rw [← whiskL_whiskR_eq C k β f₂, cast₂_trans]; rfl
  have h2 : C.cast₂ (C.comp₁_assoc k g₁ f₁) (C.comp₁_assoc k g₂ f₁)
      (C.whiskR (C.whiskL k β) f₁) = C.whiskL k (C.whiskR β f₁) := by
    rw [← whiskL_whiskR_eq C k β f₁, cast₂_trans]; rfl
  rw [h1, h2, ← C.whiskL_vcomp, ← C.whiskL_vcomp, C.interchange β α]

private theorem whiskL_monad_left_unit (C : TwoCat) {B : C.Obj} (S : Monad C)
    (f : C.Hom₁ S.obj B) :
    C.vcomp (C.cast₂ (C.comp₁_assoc f S.endo S.endo).symm rfl (C.whiskL f S.mult))
      (C.whiskR (C.cast₂ (C.comp₁_id₁ f) rfl (C.whiskL f S.unit)) S.endo) =
    C.id₂ (C.comp₁ f S.endo) := by
  rw [whiskR_cast₂, ← whiskL_whiskR_eq C f S.unit S.endo, cast₂_trans]
  have h3 : C.vcomp (C.cast₂ (C.comp₁_assoc f S.endo S.endo).symm rfl (C.whiskL f S.mult))
      (C.cast₂ ((C.comp₁_assoc f (C.id₁ S.obj) S.endo).symm.trans
                 (congrArg (fun x => C.comp₁ x S.endo) (C.comp₁_id₁ f)))
               (C.comp₁_assoc f S.endo S.endo).symm
        (C.whiskL f (C.whiskR S.unit S.endo))) =
      C.vcomp (C.whiskL f S.mult)
        (C.cast₂ (congrArg (C.comp₁ f) (C.id₁_comp₁ S.endo)) rfl
          (C.whiskL f (C.whiskR S.unit S.endo))) := by
    rw [vcomp_cast₂_right, ← vcomp_cast₂_mid C (C.comp₁_assoc f S.endo S.endo).symm]
    rw [← vcomp_cast₂_right]; rfl
  rw [h3, ← whiskL_cast₂ C f (C.id₁_comp₁ S.endo) rfl (C.whiskR S.unit S.endo)]
  rw [← C.whiskL_vcomp, S.right_unit, C.whiskL_id₂]

private theorem whiskL_monad_right_unit (C : TwoCat) {B : C.Obj} (S : Monad C)
    (f : C.Hom₁ S.obj B) :
    C.vcomp (C.cast₂ (C.comp₁_assoc f S.endo S.endo).symm rfl (C.whiskL f S.mult))
      (C.cast₂ (C.comp₁_id₁ (C.comp₁ f S.endo)) rfl (C.whiskL (C.comp₁ f S.endo) S.unit)) =
    C.id₂ (C.comp₁ f S.endo) := by
  have h1 : C.cast₂ (C.comp₁_id₁ (C.comp₁ f S.endo)) rfl (C.whiskL (C.comp₁ f S.endo) S.unit) =
      C.cast₂ (congrArg (C.comp₁ f) (C.comp₁_id₁ S.endo)) (C.comp₁_assoc f S.endo S.endo).symm
        (C.whiskL f (C.whiskL S.endo S.unit)) := by
    rw [← whiskL_comp₁_eq C f S.endo S.unit, cast₂_trans]
  rw [h1, vcomp_cast₂_mid_right]
  rw [← whiskL_cast₂ C f (C.comp₁_id₁ S.endo) rfl (C.whiskL S.endo S.unit)]
  rw [← C.whiskL_vcomp, S.left_unit, C.whiskL_id₂]

private theorem whiskL_monad_assoc (C : TwoCat) {B : C.Obj} (S : Monad C)
    (f : C.Hom₁ S.obj B) :
    C.vcomp (C.cast₂ (C.comp₁_assoc f S.endo S.endo).symm rfl (C.whiskL f S.mult))
      (C.whiskR (C.cast₂ (C.comp₁_assoc f S.endo S.endo).symm rfl (C.whiskL f S.mult)) S.endo) =
    C.vcomp (C.cast₂ (C.comp₁_assoc f S.endo S.endo).symm rfl (C.whiskL f S.mult))
      (C.cast₂ (C.comp₁_assoc (C.comp₁ f S.endo) S.endo S.endo).symm rfl
        (C.whiskL (C.comp₁ f S.endo) S.mult)) := by
  have hL :
      C.whiskR (C.cast₂ (C.comp₁_assoc f S.endo S.endo).symm rfl (C.whiskL f S.mult)) S.endo =
      C.cast₂ (by rw [C.comp₁_assoc, C.comp₁_assoc]) (C.comp₁_assoc f S.endo S.endo).symm
        (C.whiskL f (C.cast₂ (C.comp₁_assoc S.endo S.endo S.endo) rfl (C.whiskR S.mult S.endo))) := by
    rw [whiskR_cast₂, ← whiskL_whiskR_eq C f S.mult S.endo, cast₂_trans, whiskL_cast₂, cast₂_trans]
  have hR :
      C.cast₂ (C.comp₁_assoc (C.comp₁ f S.endo) S.endo S.endo).symm rfl
        (C.whiskL (C.comp₁ f S.endo) S.mult) =
      C.cast₂ (by rw [C.comp₁_assoc, C.comp₁_assoc]) (C.comp₁_assoc f S.endo S.endo).symm
        (C.whiskL f (C.whiskL S.endo S.mult)) := by
    rw [← whiskL_comp₁_eq C f S.endo S.mult, cast₂_trans]
  rw [hL, hR, cast₂_vcomp_cast₂, cast₂_vcomp_cast₂, ← C.whiskL_vcomp, ← C.whiskL_vcomp, S.assoc]

private theorem whiskR_monad_left_unit (C : TwoCat) {A : C.Obj} (T : Monad C)
    (f : C.Hom₁ A T.obj) :
    C.vcomp (C.cast₂ (C.comp₁_assoc T.endo T.endo f) rfl (C.whiskR T.mult f))
      (C.whiskL T.endo (C.cast₂ (C.id₁_comp₁ f) rfl (C.whiskR T.unit f))) =
    C.id₂ (C.comp₁ T.endo f) := by
  rw [whiskL_cast₂]
  have h2 : C.whiskL T.endo (C.whiskR T.unit f) =
      C.cast₂ (C.comp₁_assoc T.endo (C.id₁ T.obj) f) (C.comp₁_assoc T.endo T.endo f)
        (C.whiskR (C.whiskL T.endo T.unit) f) := by
    rw [← whiskL_whiskR_eq C T.endo T.unit f, cast₂_trans]; rfl
  rw [h2, cast₂_trans]
  have h3 : C.vcomp (C.cast₂ (C.comp₁_assoc T.endo T.endo f) rfl (C.whiskR T.mult f))
      (C.cast₂ ((C.comp₁_assoc T.endo (C.id₁ T.obj) f).trans
                 (congrArg (C.comp₁ T.endo) (C.id₁_comp₁ f)))
               (C.comp₁_assoc T.endo T.endo f)
        (C.whiskR (C.whiskL T.endo T.unit) f)) =
      C.vcomp (C.whiskR T.mult f)
        (C.cast₂ (congrArg (fun x => C.comp₁ x f) (C.comp₁_id₁ T.endo)) rfl
          (C.whiskR (C.whiskL T.endo T.unit) f)) := by
    rw [vcomp_cast₂_right, ← vcomp_cast₂_mid C (C.comp₁_assoc T.endo T.endo f)]
    rw [← vcomp_cast₂_right]; rfl
  rw [h3, ← whiskR_cast₂ C (C.comp₁_id₁ T.endo) rfl (C.whiskL T.endo T.unit) f]
  rw [← C.whiskR_vcomp, T.left_unit, C.whiskR_id₂]

private theorem whiskR_monad_right_unit (C : TwoCat) {A : C.Obj} (T : Monad C)
    (f : C.Hom₁ A T.obj) :
    C.vcomp (C.cast₂ (C.comp₁_assoc T.endo T.endo f) rfl (C.whiskR T.mult f))
      (C.cast₂ (C.id₁_comp₁ (C.comp₁ T.endo f)) rfl (C.whiskR T.unit (C.comp₁ T.endo f))) =
    C.id₂ (C.comp₁ T.endo f) := by
  have h1 : C.cast₂ (C.id₁_comp₁ (C.comp₁ T.endo f)) rfl (C.whiskR T.unit (C.comp₁ T.endo f)) =
      C.cast₂ (congrArg (fun x => C.comp₁ x f) (C.id₁_comp₁ T.endo))
              (C.comp₁_assoc T.endo T.endo f)
        (C.whiskR (C.whiskR T.unit T.endo) f) := by
    rw [← whiskR_comp₁_eq C T.unit T.endo f, cast₂_trans]
  rw [h1, vcomp_cast₂_mid_right]
  rw [← whiskR_cast₂ C (C.id₁_comp₁ T.endo) rfl (C.whiskR T.unit T.endo) f]
  rw [← C.whiskR_vcomp, T.right_unit, C.whiskR_id₂]

private theorem whiskR_monad_assoc (C : TwoCat) {A : C.Obj} (T : Monad C)
    (f : C.Hom₁ A T.obj) :
    C.vcomp (C.cast₂ (C.comp₁_assoc T.endo T.endo f) rfl (C.whiskR T.mult f))
      (C.whiskL T.endo (C.cast₂ (C.comp₁_assoc T.endo T.endo f) rfl (C.whiskR T.mult f))) =
    C.vcomp (C.cast₂ (C.comp₁_assoc T.endo T.endo f) rfl (C.whiskR T.mult f))
      (C.cast₂ (C.comp₁_assoc T.endo T.endo (C.comp₁ T.endo f)) rfl
        (C.whiskR T.mult (C.comp₁ T.endo f))) := by
  have hL :
      C.whiskL T.endo (C.cast₂ (C.comp₁_assoc T.endo T.endo f) rfl (C.whiskR T.mult f)) =
      C.cast₂ (by rw [C.comp₁_assoc, C.comp₁_assoc]) (C.comp₁_assoc T.endo T.endo f)
        (C.whiskR (C.whiskL T.endo T.mult) f) := by
    rw [whiskL_cast₂]
    have h2 : C.whiskL T.endo (C.whiskR T.mult f) =
        C.cast₂ (C.comp₁_assoc T.endo (C.comp₁ T.endo T.endo) f)
                (C.comp₁_assoc T.endo T.endo f)
          (C.whiskR (C.whiskL T.endo T.mult) f) := by
      rw [← whiskL_whiskR_eq C T.endo T.mult f, cast₂_trans]; rfl
    rw [h2, cast₂_trans]
  have hR :
      C.cast₂ (C.comp₁_assoc T.endo T.endo (C.comp₁ T.endo f)) rfl
        (C.whiskR T.mult (C.comp₁ T.endo f)) =
      C.cast₂ (by rw [C.comp₁_assoc, C.comp₁_assoc]) (C.comp₁_assoc T.endo T.endo f)
        (C.whiskR (C.cast₂ (C.comp₁_assoc T.endo T.endo T.endo) rfl (C.whiskR T.mult T.endo)) f) := by
    rw [whiskR_cast₂, ← whiskR_comp₁_eq C T.mult T.endo f, cast₂_trans, cast₂_trans]
  rw [hL, hR, cast₂_vcomp_cast₂, cast₂_vcomp_cast₂, ← C.whiskR_vcomp, ← C.whiskR_vcomp, T.assoc]

/-! ## Extensionality Lemmas -/

private theorem emCell_ext {C : TwoCat} {S T : Monad C} {F G : MndHom S T}
    {α β : EMCell F G} (h : α.cell = β.cell) : α = β := by
  cases α; cases β; cases h; rfl

private theorem klCell_ext {C : TwoCat} {S T : Monad C} {F G : MndOpHom S T}
    {α β : KLCell F G} (h : α.cell = β.cell) : α = β := by
  cases α; cases β; cases h; rfl

private theorem mndCell_ext {C : TwoCat} {S T : Monad C} {F G : MndHom S T}
    {α β : MndCell F G} (h : α.cell = β.cell) : α = β := by
  cases α; cases β; cases h; rfl

private theorem mndOpCell_ext {C : TwoCat} {S T : Monad C} {F G : MndOpHom S T}
    {α β : MndOpCell F G} (h : α.cell = β.cell) : α = β := by
  cases α; cases β; cases h; rfl

private theorem bimodCell_ext {C : TwoCat} {S T : Monad C} {M N : Bimod S T}
    {α β : BimodCell M N} (h : α.cell = β.cell) : α = β := by
  cases α; cases β; cases h; rfl

/-! ## Part 3 First: Free-Module Embeddings `EM(C) -> Mod(C)` and `KL(C) -> Mod(C)` -/

private theorem interchange_whiskL_mult_em (C : TwoCat) {S T : Monad C} (F : MndHom S T) :
    C.vcomp (C.cast₂ (C.comp₁_assoc T.endo F.map S.endo) rfl (C.whiskR F.law S.endo))
      (C.whiskL T.endo (C.cast₂ (C.comp₁_assoc F.map S.endo S.endo).symm rfl (C.whiskL F.map S.mult))) =
    C.vcomp (C.cast₂ (C.comp₁_assoc (C.comp₁ F.map S.endo) S.endo S.endo).symm rfl
              (C.whiskL (C.comp₁ F.map S.endo) S.mult))
      (C.cast₂ (by simp only [C.comp₁_assoc]) rfl
        (C.whiskR (C.whiskR F.law S.endo) S.endo)) := by
  have hp : C.comp₁ (C.comp₁ (C.comp₁ T.endo F.map) S.endo) S.endo =
      C.comp₁ T.endo (C.comp₁ (C.comp₁ F.map S.endo) S.endo) := by
    simp only [C.comp₁_assoc]
  have h := congrArg (C.cast₂ hp rfl) (interchange_whiskL_mult C F.law S.mult)
  rw [← vcomp_cast₂_right, ← vcomp_cast₂_right, cast₂_trans] at h
  rw [whiskL_cast₂, ← whiskL_comp₁_eq C T.endo F.map S.mult, cast₂_trans, vcomp_cast₂_mid_right]
  exact h

/-- Free right `S`-module associated to a monad morphism `F : S -> T`. -/
private def embEMObj {C : TwoCat} {S T : Monad C} (F : MndHom S T) : Bimod S T where
  map := C.comp₁ F.map S.endo
  lact :=
    C.vcomp (C.cast₂ (C.comp₁_assoc F.map S.endo S.endo).symm rfl (C.whiskL F.map S.mult))
      (C.cast₂ (C.comp₁_assoc T.endo F.map S.endo) rfl (C.whiskR F.law S.endo))
  ract := C.cast₂ (C.comp₁_assoc F.map S.endo S.endo).symm rfl (C.whiskL F.map S.mult)
  lact_unit := by
    rw [C.vcomp_assoc]
    have h1 :
        C.vcomp (C.cast₂ (C.comp₁_assoc T.endo F.map S.endo) rfl (C.whiskR F.law S.endo))
          (C.cast₂ (C.id₁_comp₁ (C.comp₁ F.map S.endo)) rfl
            (C.whiskR T.unit (C.comp₁ F.map S.endo))) =
        C.whiskR (C.vcomp F.law (C.cast₂ (C.id₁_comp₁ F.map) rfl (C.whiskR T.unit F.map))) S.endo := by
      rw [C.whiskR_vcomp, whiskR_cast₂, ← whiskR_comp₁_eq C T.unit F.map S.endo, cast₂_trans]
      exact vcomp_cast₂_mid_right_symm C _ _ _ _
    rw [h1, F.law_unit, whiskL_monad_left_unit]
  lact_mult := by
    -- LHS: (F.mu) o (F.law.s) o (T . ((F.mu) o (F.law.s)))
    rw [C.whiskL_vcomp, C.vcomp_assoc, ← C.vcomp_assoc (C.cast₂ _ _ (C.whiskR F.law S.endo))]
    -- Move (F.law . s) across (T . (F . mu)) via interchange
    have hi1 := interchange_whiskL_mult_em C F
    rw [hi1, ← C.vcomp_assoc (C.cast₂ _ _ (C.whiskL F.map S.mult)),
        ← C.vcomp_assoc (C.cast₂ _ _ (C.whiskL F.map S.mult)), ← whiskL_monad_assoc, C.vcomp_assoc]
    -- Now combine (F.mu . s) o (F.law . s . s) o (T . (F.law . s)) = (F.law_mult) . s
    have h2 :
        C.vcomp (C.whiskR (C.cast₂ (C.comp₁_assoc F.map S.endo S.endo).symm rfl
                            (C.whiskL F.map S.mult)) S.endo)
          (C.vcomp (C.cast₂ (by simp only [C.comp₁_assoc]) rfl
                     (C.whiskR (C.whiskR F.law S.endo) S.endo))
            (C.whiskL T.endo (C.cast₂ (C.comp₁_assoc T.endo F.map S.endo) rfl
              (C.whiskR F.law S.endo)))) =
        C.cast₂ (by simp only [C.comp₁_assoc]) rfl
          (C.whiskR (C.vcomp (C.cast₂ (C.comp₁_assoc F.map S.endo S.endo).symm rfl
                               (C.whiskL F.map S.mult))
                      (C.vcomp (C.cast₂ (C.comp₁_assoc T.endo F.map S.endo) rfl
                                 (C.whiskR F.law S.endo))
                        (C.whiskL T.endo F.law))) S.endo) := by
      rw [C.whiskR_vcomp, C.whiskR_vcomp, whiskR_cast₂, whiskR_cast₂, whiskL_cast₂]
      rw [← whiskL_whiskR_eq C T.endo F.law S.endo]
      have hg1 : C.comp₁ (C.comp₁ (C.comp₁ T.endo F.map) S.endo) S.endo =
          C.comp₁ T.endo (C.comp₁ (C.comp₁ F.map S.endo) S.endo) := by simp only [C.comp₁_assoc]
      rw [vcomp_cast₂_mid_shift3 C _ hg1, vcomp_cast₂_mid_shift3 C _ hg1, vcomp_cast₂_right, vcomp_cast₂_right, cast₂_trans]
    rw [C.vcomp_assoc, h2, ← F.law_mult, C.whiskR_vcomp, whiskR_cast₂, ← whiskR_comp₁_eq C T.mult F.map S.endo]
    rw [cast₂_trans, C.vcomp_assoc]
    congr 1
    rw [← vcomp_cast₂_right, cast₂_trans]
    exact (vcomp_cast₂_mid_right_symm C _ _ _ _).symm
  ract_unit := whiskL_monad_right_unit C S F.map
  ract_mult := whiskL_monad_assoc C S F.map
  bimod_assoc := by
    rw [C.vcomp_assoc]
    have hi1 := interchange_whiskL_mult_em C F
    rw [hi1, ← C.vcomp_assoc, ← whiskL_monad_assoc, C.vcomp_assoc]
    congr 1
    rw [C.whiskR_vcomp, whiskR_cast₂, whiskR_cast₂, vcomp_cast₂_right, vcomp_cast₂_right, cast₂_trans]

private def embEMCellTo {C : TwoCat} {S T : Monad C} {F G : MndHom S T}
    (ρ : EMCell F G) : BimodCell (embEMObj F) (embEMObj G) where
  cell :=
    C.vcomp (C.cast₂ (C.comp₁_assoc G.map S.endo S.endo).symm rfl (C.whiskL G.map S.mult))
      (C.whiskR ρ.cell S.endo)
  compatL := by
    change
      C.vcomp (C.vcomp (C.cast₂ (C.comp₁_assoc G.map S.endo S.endo).symm rfl (C.whiskL G.map S.mult))
        (C.whiskR ρ.cell S.endo))
        (C.vcomp (C.cast₂ (C.comp₁_assoc F.map S.endo S.endo).symm rfl (C.whiskL F.map S.mult))
          (C.cast₂ (C.comp₁_assoc T.endo F.map S.endo) rfl (C.whiskR F.law S.endo))) =
      C.vcomp (C.vcomp (C.cast₂ (C.comp₁_assoc G.map S.endo S.endo).symm rfl (C.whiskL G.map S.mult))
        (C.cast₂ (C.comp₁_assoc T.endo G.map S.endo) rfl (C.whiskR G.law S.endo)))
        (C.whiskL T.endo (C.vcomp (C.cast₂ (C.comp₁_assoc G.map S.endo S.endo).symm rfl (C.whiskL G.map S.mult))
          (C.whiskR ρ.cell S.endo)))
    -- LHS: pull (G . mu) o (rho . s) o (F . mu) = (G . mu) o (G . mu . s) o (rho . s . s)
    rw [C.vcomp_assoc, ← C.vcomp_assoc (C.whiskR ρ.cell S.endo), interchange_whiskL_mult]
    rw [← C.vcomp_assoc (C.cast₂ _ _ (C.whiskL G.map S.mult)),
        ← C.vcomp_assoc (C.cast₂ _ _ (C.whiskL G.map S.mult)), ← whiskL_monad_assoc, C.vcomp_assoc, C.vcomp_assoc]
    have hL :
        C.vcomp (C.whiskR (C.cast₂ (C.comp₁_assoc G.map S.endo S.endo).symm rfl
                            (C.whiskL G.map S.mult)) S.endo)
          (C.vcomp (C.whiskR (C.whiskR ρ.cell S.endo) S.endo)
            (C.cast₂ (C.comp₁_assoc T.endo F.map S.endo) rfl (C.whiskR F.law S.endo))) =
        C.cast₂ (C.comp₁_assoc T.endo F.map S.endo) rfl
          (C.whiskR (C.vcomp (C.cast₂ (C.comp₁_assoc G.map S.endo S.endo).symm rfl
                               (C.whiskL G.map S.mult))
                      (C.vcomp (C.whiskR ρ.cell S.endo) F.law)) S.endo) := by
      rw [C.whiskR_vcomp, C.whiskR_vcomp, vcomp_cast₂_right, vcomp_cast₂_right]
    rw [hL, ρ.compat]
    -- Expand RHS similarly
    rw [C.whiskL_vcomp, C.vcomp_assoc, ← C.vcomp_assoc (C.cast₂ _ _ (C.whiskR G.law S.endo))]
    have hi1 := interchange_whiskL_mult_em C G
    rw [hi1, ← C.vcomp_assoc (C.cast₂ _ _ (C.whiskL G.map S.mult)),
        ← C.vcomp_assoc (C.cast₂ _ _ (C.whiskL G.map S.mult)),
        ← C.vcomp_assoc (C.cast₂ _ _ (C.whiskL G.map S.mult)), ← whiskL_monad_assoc, C.vcomp_assoc]
    rw [C.vcomp_assoc (C.cast₂ _ _ (C.whiskL G.map S.mult)), C.vcomp_assoc (C.cast₂ _ _ (C.whiskL G.map S.mult))]
    congr 1
    rw [C.whiskR_vcomp, C.whiskR_vcomp, C.vcomp_assoc]
    rw [← whiskL_whiskR_eq C T.endo ρ.cell S.endo, whiskR_cast₂, whiskR_cast₂]
    have hg1 : C.comp₁ (C.comp₁ (C.comp₁ T.endo G.map) S.endo) S.endo =
        C.comp₁ T.endo (C.comp₁ (C.comp₁ G.map S.endo) S.endo) := by simp only [C.comp₁_assoc]
    rw [vcomp_cast₂_mid_shift3 C _ hg1, vcomp_cast₂_right, cast₂_trans]; rfl
  compatR := by
    change
      C.vcomp (C.vcomp (C.cast₂ (C.comp₁_assoc G.map S.endo S.endo).symm rfl (C.whiskL G.map S.mult))
        (C.whiskR ρ.cell S.endo))
        (C.cast₂ (C.comp₁_assoc F.map S.endo S.endo).symm rfl (C.whiskL F.map S.mult)) =
      C.vcomp (C.cast₂ (C.comp₁_assoc G.map S.endo S.endo).symm rfl (C.whiskL G.map S.mult))
        (C.whiskR (C.vcomp (C.cast₂ (C.comp₁_assoc G.map S.endo S.endo).symm rfl (C.whiskL G.map S.mult))
          (C.whiskR ρ.cell S.endo)) S.endo)
    rw [C.vcomp_assoc, interchange_whiskL_mult, ← C.vcomp_assoc, ← whiskL_monad_assoc]
    rw [C.whiskR_vcomp, C.vcomp_assoc]

private def embEMCellFrom {C : TwoCat} {S T : Monad C} {F G : MndHom S T}
    (α : BimodCell (embEMObj F) (embEMObj G)) : EMCell F G where
  cell := C.vcomp α.cell (C.cast₂ (C.comp₁_id₁ F.map) rfl (C.whiskL F.map S.unit))
  compat := by
    have hL :
        C.vcomp (embEMObj G).ract
          (C.vcomp (C.whiskR (C.vcomp α.cell (C.cast₂ (C.comp₁_id₁ F.map) rfl (C.whiskL F.map S.unit))) S.endo) F.law) =
        C.vcomp α.cell F.law := by
      rw [C.whiskR_vcomp, C.vcomp_assoc, ← C.vcomp_assoc (embEMObj G).ract, ← α.compatR, C.vcomp_assoc]
      have hu : C.vcomp (embEMObj F).ract
          (C.whiskR (C.cast₂ (C.comp₁_id₁ F.map) rfl (C.whiskL F.map S.unit)) S.endo) =
          C.id₂ (embEMObj F).map := whiskL_monad_left_unit C S F.map
      rw [← C.vcomp_assoc (embEMObj F).ract]
      exact (congrArg (C.vcomp α.cell) (congrArg (fun x => C.vcomp x F.law) hu)).trans (congrArg (C.vcomp α.cell) (C.id₂_vcomp F.law))
    have hR :
        C.vcomp (embEMObj G).lact
          (C.whiskL T.endo (C.vcomp α.cell (C.cast₂ (C.comp₁_id₁ F.map) rfl (C.whiskL F.map S.unit)))) =
        C.vcomp α.cell F.law := by
      rw [C.whiskL_vcomp, ← C.vcomp_assoc, ← α.compatL, C.vcomp_assoc]
      have h1 :
          C.vcomp (C.cast₂ (C.comp₁_assoc T.endo F.map S.endo) rfl (C.whiskR F.law S.endo))
            (C.whiskL T.endo (C.cast₂ (C.comp₁_id₁ F.map) rfl (C.whiskL F.map S.unit))) =
          C.vcomp (C.cast₂ (C.comp₁_id₁ (C.comp₁ F.map S.endo)) rfl
                    (C.whiskL (C.comp₁ F.map S.endo) S.unit)) F.law := by
        have hi := interchange_whiskL_unit C F.law S.unit
        rw [← hi, whiskL_cast₂, ← whiskL_comp₁_eq C T.endo F.map S.unit, cast₂_trans]
        exact vcomp_cast₂_mid_right C _ _ _ _
      have hl : C.vcomp (embEMObj F).lact
          (C.whiskL T.endo (C.cast₂ (C.comp₁_id₁ F.map) rfl (C.whiskL F.map S.unit))) = F.law := by
        change C.vcomp (C.vcomp (C.cast₂ (C.comp₁_assoc F.map S.endo S.endo).symm rfl (C.whiskL F.map S.mult))
          (C.cast₂ (C.comp₁_assoc T.endo F.map S.endo) rfl (C.whiskR F.law S.endo)))
          (C.whiskL T.endo (C.cast₂ (C.comp₁_id₁ F.map) rfl (C.whiskL F.map S.unit))) = F.law
        rw [C.vcomp_assoc, h1, ← C.vcomp_assoc, whiskL_monad_right_unit, C.id₂_vcomp]
      exact congrArg (C.vcomp α.cell) hl
    rw [← C.vcomp_assoc (C.cast₂ _ _ (C.whiskL G.map S.mult)) (C.cast₂ _ _ (C.whiskR G.law S.endo))]
    exact hL.trans hR.symm

private def embEMEquiv {C : TwoCat} {S T : Monad C} (F G : MndHom S T) :
    EMCell F G ≃ BimodCell (embEMObj F) (embEMObj G) where
  toFun := embEMCellTo
  invFun := embEMCellFrom
  left_inv := fun ρ => by
    apply emCell_ext
    change C.vcomp (C.vcomp (C.cast₂ (C.comp₁_assoc G.map S.endo S.endo).symm rfl (C.whiskL G.map S.mult))
      (C.whiskR ρ.cell S.endo)) (C.cast₂ (C.comp₁_id₁ F.map) rfl (C.whiskL F.map S.unit)) = ρ.cell
    rw [C.vcomp_assoc, interchange_whiskL_unit, ← C.vcomp_assoc, whiskL_monad_right_unit, C.id₂_vcomp]
  right_inv := fun α => by
    apply bimodCell_ext
    have h : C.vcomp (embEMObj G).ract
        (C.whiskR (C.vcomp α.cell (C.cast₂ (C.comp₁_id₁ F.map) rfl (C.whiskL F.map S.unit))) S.endo) = α.cell := by
      rw [C.whiskR_vcomp, ← C.vcomp_assoc, ← α.compatR, C.vcomp_assoc]
      have hu : C.vcomp (embEMObj F).ract
          (C.whiskR (C.cast₂ (C.comp₁_id₁ F.map) rfl (C.whiskL F.map S.unit)) S.endo) =
          C.id₂ (embEMObj F).map := whiskL_monad_left_unit C S F.map
      exact (congrArg (C.vcomp α.cell) hu).trans (C.vcomp_id₂ α.cell)
    exact h

private theorem interchange_whiskR_mult_kl (C : TwoCat) {S T : Monad C} (F : MndOpHom S T) :
    C.vcomp (C.cast₂ (C.comp₁_assoc T.endo F.map S.endo).symm rfl (C.whiskL T.endo F.law))
      (C.whiskR (C.cast₂ (C.comp₁_assoc T.endo T.endo F.map) rfl (C.whiskR T.mult F.map)) S.endo) =
    C.vcomp (C.cast₂ (C.comp₁_assoc T.endo T.endo (C.comp₁ T.endo F.map)) rfl
              (C.whiskR T.mult (C.comp₁ T.endo F.map)))
      (C.cast₂ (by rw [C.comp₁_assoc, C.comp₁_assoc]) rfl
        (C.whiskL T.endo (C.whiskL T.endo F.law))) := by
  have hp : C.comp₁ T.endo (C.comp₁ T.endo (C.comp₁ F.map S.endo)) =
      C.comp₁ (C.comp₁ T.endo (C.comp₁ T.endo F.map)) S.endo := by
    rw [C.comp₁_assoc, C.comp₁_assoc]
  have h := congrArg (C.cast₂ hp rfl) (interchange_whiskR_mult C F.law T.mult)
  rw [← vcomp_cast₂_right, ← vcomp_cast₂_right, cast₂_trans] at h
  rw [whiskR_cast₂, ← whiskR_comp₁_eq C T.mult F.map S.endo, cast₂_trans, vcomp_cast₂_mid_right]
  exact h

/-- Free left `T`-module associated to a monad opmorphism `F : S -> T`. -/
private def embKLObj {C : TwoCat} {S T : Monad C} (F : MndOpHom S T) : Bimod S T where
  map := C.comp₁ T.endo F.map
  lact := C.cast₂ (C.comp₁_assoc T.endo T.endo F.map) rfl (C.whiskR T.mult F.map)
  ract :=
    C.vcomp (C.cast₂ (C.comp₁_assoc T.endo T.endo F.map) rfl (C.whiskR T.mult F.map))
      (C.cast₂ (C.comp₁_assoc T.endo F.map S.endo).symm rfl (C.whiskL T.endo F.law))
  lact_unit := whiskR_monad_right_unit C T F.map
  lact_mult := whiskR_monad_assoc C T F.map
  ract_unit := by
    rw [C.vcomp_assoc]
    have h1 :
        C.vcomp (C.cast₂ (C.comp₁_assoc T.endo F.map S.endo).symm rfl (C.whiskL T.endo F.law))
          (C.cast₂ (C.comp₁_id₁ (C.comp₁ T.endo F.map)) rfl
            (C.whiskL (C.comp₁ T.endo F.map) S.unit)) =
        C.whiskL T.endo (C.vcomp F.law (C.cast₂ (C.comp₁_id₁ F.map) rfl (C.whiskL F.map S.unit))) := by
      rw [C.whiskL_vcomp, whiskL_cast₂, ← whiskL_comp₁_eq C T.endo F.map S.unit, cast₂_trans]
      exact vcomp_cast₂_mid_right_symm C _ _ _ _
    rw [h1, F.law_unit, whiskR_monad_left_unit]
  ract_mult := by
    rw [C.whiskR_vcomp, C.vcomp_assoc, ← C.vcomp_assoc (C.cast₂ _ _ (C.whiskL T.endo F.law))]
    have hi1 := interchange_whiskR_mult_kl C F
    rw [hi1, ← C.vcomp_assoc (C.cast₂ _ _ (C.whiskR T.mult F.map)),
        ← C.vcomp_assoc (C.cast₂ _ _ (C.whiskR T.mult F.map)), ← whiskR_monad_assoc, C.vcomp_assoc]
    have h2 :
        C.vcomp (C.whiskL T.endo (C.cast₂ (C.comp₁_assoc T.endo T.endo F.map) rfl
                                   (C.whiskR T.mult F.map)))
          (C.vcomp (C.cast₂ (by rw [C.comp₁_assoc, C.comp₁_assoc]) rfl
                     (C.whiskL T.endo (C.whiskL T.endo F.law)))
            (C.whiskR (C.cast₂ (C.comp₁_assoc T.endo F.map S.endo).symm rfl
                        (C.whiskL T.endo F.law)) S.endo)) =
        C.cast₂ (by rw [← C.comp₁_assoc, ← C.comp₁_assoc]) rfl
          (C.whiskL T.endo (C.vcomp (C.cast₂ (C.comp₁_assoc T.endo T.endo F.map) rfl
                                      (C.whiskR T.mult F.map))
                             (C.vcomp (C.cast₂ (C.comp₁_assoc T.endo F.map S.endo).symm rfl
                                        (C.whiskL T.endo F.law))
                               (C.whiskR F.law S.endo)))) := by
      rw [C.whiskL_vcomp, C.whiskL_vcomp, whiskL_cast₂, whiskL_cast₂, whiskR_cast₂]
      have hw : C.whiskR (C.whiskL T.endo F.law) S.endo =
          C.cast₂ (C.comp₁_assoc T.endo (C.comp₁ F.map S.endo) S.endo).symm
                  (C.comp₁_assoc T.endo (C.comp₁ T.endo F.map) S.endo).symm
            (C.whiskL T.endo (C.whiskR F.law S.endo)) :=
        (whiskL_whiskR_eq C T.endo F.law S.endo).symm
      rw [hw, cast₂_trans]
      rw [vcomp_cast₂_mid_shift3, vcomp_cast₂_right]
    rw [C.vcomp_assoc, h2, ← F.law_mult, C.whiskL_vcomp, whiskL_cast₂, ← whiskL_comp₁_eq C T.endo F.map S.mult]
    rw [cast₂_trans, C.vcomp_assoc]
    congr 1
    rw [← vcomp_cast₂_right, cast₂_trans]
    exact (vcomp_cast₂_mid_right_symm C _ _ _ _).symm
  bimod_assoc := by
    rw [C.whiskL_vcomp, ← C.vcomp_assoc, whiskR_monad_assoc, C.vcomp_assoc]
    have hi1 :
        C.vcomp (C.cast₂ (C.comp₁_assoc T.endo F.map S.endo).symm rfl (C.whiskL T.endo F.law))
          (C.cast₂ (C.comp₁_assoc T.endo (C.comp₁ T.endo F.map) S.endo) rfl
            (C.whiskR (C.cast₂ (C.comp₁_assoc T.endo T.endo F.map) rfl (C.whiskR T.mult F.map)) S.endo)) =
        C.vcomp (C.cast₂ (C.comp₁_assoc T.endo T.endo (C.comp₁ T.endo F.map)) rfl
                  (C.whiskR T.mult (C.comp₁ T.endo F.map)))
          (C.whiskL T.endo (C.cast₂ (C.comp₁_assoc T.endo F.map S.endo).symm rfl
            (C.whiskL T.endo F.law))) := by
      have hp2 : C.comp₁ (C.comp₁ T.endo (C.comp₁ T.endo F.map)) S.endo =
          C.comp₁ T.endo (C.comp₁ (C.comp₁ T.endo F.map) S.endo) := C.comp₁_assoc _ _ _
      have h := congrArg (C.cast₂ hp2 rfl) (interchange_whiskR_mult_kl C F)
      rw [← vcomp_cast₂_right, ← vcomp_cast₂_right, cast₂_trans] at h
      rw [whiskL_cast₂]
      exact h
    rw [← hi1, ← C.vcomp_assoc]

private def embKLCellTo {C : TwoCat} {S T : Monad C} {F G : MndOpHom S T}
    (ρ : KLCell F G) : BimodCell (embKLObj F) (embKLObj G) where
  cell :=
    C.vcomp (C.cast₂ (C.comp₁_assoc T.endo T.endo G.map) rfl (C.whiskR T.mult G.map))
      (C.whiskL T.endo ρ.cell)
  compatL := by
    change
      C.vcomp (C.vcomp (C.cast₂ (C.comp₁_assoc T.endo T.endo G.map) rfl (C.whiskR T.mult G.map))
        (C.whiskL T.endo ρ.cell))
        (C.cast₂ (C.comp₁_assoc T.endo T.endo F.map) rfl (C.whiskR T.mult F.map)) =
      C.vcomp (C.cast₂ (C.comp₁_assoc T.endo T.endo G.map) rfl (C.whiskR T.mult G.map))
        (C.whiskL T.endo (C.vcomp (C.cast₂ (C.comp₁_assoc T.endo T.endo G.map) rfl (C.whiskR T.mult G.map))
          (C.whiskL T.endo ρ.cell)))
    rw [C.vcomp_assoc, interchange_whiskR_mult, ← C.vcomp_assoc, ← whiskR_monad_assoc]
    rw [C.whiskL_vcomp, C.vcomp_assoc]
  compatR := by
    change
      C.vcomp (C.vcomp (C.cast₂ (C.comp₁_assoc T.endo T.endo G.map) rfl (C.whiskR T.mult G.map))
        (C.whiskL T.endo ρ.cell))
        (C.vcomp (C.cast₂ (C.comp₁_assoc T.endo T.endo F.map) rfl (C.whiskR T.mult F.map))
          (C.cast₂ (C.comp₁_assoc T.endo F.map S.endo).symm rfl (C.whiskL T.endo F.law))) =
      C.vcomp (C.vcomp (C.cast₂ (C.comp₁_assoc T.endo T.endo G.map) rfl (C.whiskR T.mult G.map))
        (C.cast₂ (C.comp₁_assoc T.endo G.map S.endo).symm rfl (C.whiskL T.endo G.law)))
        (C.whiskR (C.vcomp (C.cast₂ (C.comp₁_assoc T.endo T.endo G.map) rfl (C.whiskR T.mult G.map))
          (C.whiskL T.endo ρ.cell)) S.endo)
    rw [C.vcomp_assoc, ← C.vcomp_assoc (C.whiskL T.endo ρ.cell), interchange_whiskR_mult]
    rw [← C.vcomp_assoc (C.cast₂ _ _ (C.whiskR T.mult G.map)),
        ← C.vcomp_assoc (C.cast₂ _ _ (C.whiskR T.mult G.map)), ← whiskR_monad_assoc, C.vcomp_assoc, C.vcomp_assoc]
    have hL :
        C.vcomp (C.whiskL T.endo (C.cast₂ (C.comp₁_assoc T.endo T.endo G.map) rfl
                                   (C.whiskR T.mult G.map)))
          (C.vcomp (C.whiskL T.endo (C.whiskL T.endo ρ.cell))
            (C.cast₂ (C.comp₁_assoc T.endo F.map S.endo).symm rfl (C.whiskL T.endo F.law))) =
        C.cast₂ (C.comp₁_assoc T.endo F.map S.endo).symm rfl
          (C.whiskL T.endo (C.vcomp (C.cast₂ (C.comp₁_assoc T.endo T.endo G.map) rfl
                                      (C.whiskR T.mult G.map))
                             (C.vcomp (C.whiskL T.endo ρ.cell) F.law))) := by
      rw [C.whiskL_vcomp, C.whiskL_vcomp, vcomp_cast₂_right, vcomp_cast₂_right]
    rw [hL, ρ.compat]
    rw [C.whiskR_vcomp, C.vcomp_assoc, ← C.vcomp_assoc (C.cast₂ _ _ (C.whiskL T.endo G.law))]
    have hi1 := interchange_whiskR_mult_kl C G
    rw [hi1, ← C.vcomp_assoc (C.cast₂ _ _ (C.whiskR T.mult G.map)),
        ← C.vcomp_assoc (C.cast₂ _ _ (C.whiskR T.mult G.map)),
        ← C.vcomp_assoc (C.cast₂ _ _ (C.whiskR T.mult G.map)), ← whiskR_monad_assoc, C.vcomp_assoc]
    rw [C.vcomp_assoc (C.cast₂ _ _ (C.whiskR T.mult G.map)), C.vcomp_assoc (C.cast₂ _ _ (C.whiskR T.mult G.map))]
    congr 1
    rw [C.whiskL_vcomp, C.whiskL_vcomp, C.vcomp_assoc]
    have hw : C.whiskR (C.whiskL T.endo ρ.cell) S.endo =
        C.cast₂ (C.comp₁_assoc T.endo F.map S.endo).symm
                (C.comp₁_assoc T.endo (C.comp₁ T.endo G.map) S.endo).symm
          (C.whiskL T.endo (C.whiskR ρ.cell S.endo)) :=
      (whiskL_whiskR_eq C T.endo ρ.cell S.endo).symm
    rw [hw, whiskL_cast₂, whiskL_cast₂, vcomp_cast₂_mid_shift3, vcomp_cast₂_right]

private def embKLCellFrom {C : TwoCat} {S T : Monad C} {F G : MndOpHom S T}
    (α : BimodCell (embKLObj F) (embKLObj G)) : KLCell F G where
  cell := C.vcomp α.cell (C.cast₂ (C.id₁_comp₁ F.map) rfl (C.whiskR T.unit F.map))
  compat := by
    have hL :
        C.vcomp (embKLObj G).lact
          (C.vcomp (C.whiskL T.endo (C.vcomp α.cell (C.cast₂ (C.id₁_comp₁ F.map) rfl (C.whiskR T.unit F.map)))) F.law) =
        C.vcomp α.cell F.law := by
      rw [C.whiskL_vcomp, C.vcomp_assoc, ← C.vcomp_assoc (embKLObj G).lact, ← α.compatL, C.vcomp_assoc]
      have hu : C.vcomp (embKLObj F).lact
          (C.whiskL T.endo (C.cast₂ (C.id₁_comp₁ F.map) rfl (C.whiskR T.unit F.map))) =
          C.id₂ (embKLObj F).map := whiskR_monad_left_unit C T F.map
      rw [← C.vcomp_assoc (embKLObj F).lact, hu]
      exact congrArg (C.vcomp α.cell) (C.id₂_vcomp F.law)
    have hR :
        C.vcomp (embKLObj G).ract
          (C.whiskR (C.vcomp α.cell (C.cast₂ (C.id₁_comp₁ F.map) rfl (C.whiskR T.unit F.map))) S.endo) =
        C.vcomp α.cell F.law := by
      rw [C.whiskR_vcomp, ← C.vcomp_assoc, ← α.compatR, C.vcomp_assoc]
      have h1 :
          C.vcomp (C.cast₂ (C.comp₁_assoc T.endo F.map S.endo).symm rfl (C.whiskL T.endo F.law))
            (C.whiskR (C.cast₂ (C.id₁_comp₁ F.map) rfl (C.whiskR T.unit F.map)) S.endo) =
          C.vcomp (C.cast₂ (C.id₁_comp₁ (C.comp₁ T.endo F.map)) rfl
                    (C.whiskR T.unit (C.comp₁ T.endo F.map))) F.law := by
        have hi := interchange_whiskR_unit C F.law T.unit
        rw [← hi, whiskR_cast₂, ← whiskR_comp₁_eq C T.unit F.map S.endo, cast₂_trans]
        exact vcomp_cast₂_mid_right C _ _ _ _
      have hr : C.vcomp (embKLObj F).ract
          (C.whiskR (C.cast₂ (C.id₁_comp₁ F.map) rfl (C.whiskR T.unit F.map)) S.endo) = F.law := by
        change C.vcomp (C.vcomp (C.cast₂ (C.comp₁_assoc T.endo T.endo F.map) rfl (C.whiskR T.mult F.map))
          (C.cast₂ (C.comp₁_assoc T.endo F.map S.endo).symm rfl (C.whiskL T.endo F.law)))
          (C.whiskR (C.cast₂ (C.id₁_comp₁ F.map) rfl (C.whiskR T.unit F.map)) S.endo) = F.law
        rw [C.vcomp_assoc, h1, ← C.vcomp_assoc, whiskR_monad_right_unit, C.id₂_vcomp]
      exact congrArg (C.vcomp α.cell) hr
    rw [← C.vcomp_assoc (C.cast₂ _ _ (C.whiskR T.mult G.map)) (C.cast₂ _ _ (C.whiskL T.endo G.law))]
    exact hL.trans hR.symm

private def embKLEquiv {C : TwoCat} {S T : Monad C} (F G : MndOpHom S T) :
    KLCell F G ≃ BimodCell (embKLObj F) (embKLObj G) where
  toFun := embKLCellTo
  invFun := embKLCellFrom
  left_inv := fun ρ => by
    apply klCell_ext
    change C.vcomp (C.vcomp (C.cast₂ (C.comp₁_assoc T.endo T.endo G.map) rfl (C.whiskR T.mult G.map))
      (C.whiskL T.endo ρ.cell)) (C.cast₂ (C.id₁_comp₁ F.map) rfl (C.whiskR T.unit F.map)) = ρ.cell
    rw [C.vcomp_assoc, interchange_whiskR_unit, ← C.vcomp_assoc, whiskR_monad_right_unit, C.id₂_vcomp]
  right_inv := fun α => by
    apply bimodCell_ext
    have h : C.vcomp (embKLObj G).lact
        (C.whiskL T.endo (C.vcomp α.cell (C.cast₂ (C.id₁_comp₁ F.map) rfl (C.whiskR T.unit F.map)))) = α.cell := by
      rw [C.whiskL_vcomp, ← C.vcomp_assoc, ← α.compatL, C.vcomp_assoc]
      have hu : C.vcomp (embKLObj F).lact
          (C.whiskL T.endo (C.cast₂ (C.id₁_comp₁ F.map) rfl (C.whiskR T.unit F.map))) =
          C.id₂ (embKLObj F).map := whiskR_monad_left_unit C T F.map
      rw [hu]
      exact C.vcomp_id₂ α.cell
    exact h

private theorem prove_em_kl_into_mod : EMKLIntoModTheorem := by
  intro C S T
  exact ⟨⟨embEMObj, fun {F G} => embEMEquiv F G,
          fun _ => rfl, fun _ => HEq.rfl, fun _ _ _ => rfl⟩,
         ⟨embKLObj, fun {F G} => embKLEquiv F G,
          fun _ => rfl, fun _ => HEq.rfl, fun _ _ _ => rfl⟩⟩

/-! ## Part 1: Canonical 2-Functor `J_EM : Mnd(C) -> EM(C)` (via Transport from `Mod(C)`) -/

private theorem prove_mnd_to_em : MndToEMTheorem := by
  intro C S T
  let emId : ∀ (F : MndHom S T), EMCell F F :=
    fun F => (embEMEquiv F F).symm (BimodCell.id (embEMObj F))
  let emComp : ∀ {F G H : MndHom S T}, EMCell G H → EMCell F G → EMCell F H :=
    fun {F G H} β α => (embEMEquiv F H).symm (BimodCell.vcomp (embEMEquiv G H β) (embEMEquiv F G α))
  let jEM : ∀ {F G : MndHom S T}, MndCell F G → EMCell F G := fun {F G} σ =>
    { cell := C.vcomp (C.cast₂ (C.comp₁_id₁ G.map) rfl (C.whiskL G.map S.unit)) σ.cell
      compat := by
        rw [C.whiskR_vcomp, ← C.vcomp_assoc (C.cast₂ _ _ (C.whiskL G.map S.mult)),
            ← C.vcomp_assoc (C.cast₂ _ _ (C.whiskL G.map S.mult)), whiskL_monad_left_unit, C.id₂_vcomp]
        rw [σ.compat, C.whiskL_vcomp]
        have h1 :
            C.vcomp (C.cast₂ (C.comp₁_assoc T.endo G.map S.endo) rfl (C.whiskR G.law S.endo))
              (C.whiskL T.endo (C.cast₂ (C.comp₁_id₁ G.map) rfl (C.whiskL G.map S.unit))) =
            C.vcomp (C.cast₂ (C.comp₁_id₁ (C.comp₁ G.map S.endo)) rfl
                      (C.whiskL (C.comp₁ G.map S.endo) S.unit)) G.law := by
          have hi := interchange_whiskL_unit C G.law S.unit
          rw [← hi, whiskL_cast₂, ← whiskL_comp₁_eq C T.endo G.map S.unit, cast₂_trans]
          exact vcomp_cast₂_mid_right C _ _ _ _
        rw [← C.vcomp_assoc (C.cast₂ _ _ (C.whiskR G.law S.endo)), h1]
        rw [← C.vcomp_assoc, ← C.vcomp_assoc, whiskL_monad_right_unit, C.id₂_vcomp] }
  refine ⟨emId, emComp, jEM, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Formula for emId
    intro F
    exact C.id₂_vcomp _
  · -- Formula for emComp
    intro F G H β α
    change C.vcomp (C.vcomp (embEMCellTo β).cell (embEMCellTo α).cell)
      (C.cast₂ (C.comp₁_id₁ F.map) rfl (C.whiskL F.map S.unit)) = _
    rw [C.vcomp_assoc]
    have hα : C.vcomp (embEMCellTo α).cell (C.cast₂ (C.comp₁_id₁ F.map) rfl (C.whiskL F.map S.unit)) =
        α.cell := congrArg EMCell.cell ((embEMEquiv F G).left_inv α)
    rw [hα]
    exact C.vcomp_assoc _ _ _
  · -- Formula for jEM
    intro F G σ; rfl
  · -- Left unit in EM(C)
    intro F G α
    dsimp only [emComp, emId]
    rw [(embEMEquiv G G).apply_symm_apply]
    have hid : BimodCell.vcomp (BimodCell.id (embEMObj G)) (embEMEquiv F G α) = embEMEquiv F G α :=
      bimodCell_ext (C.id₂_vcomp _)
    rw [hid, (embEMEquiv F G).symm_apply_apply]
  · -- Right unit in EM(C)
    intro F G α
    dsimp only [emComp, emId]
    rw [(embEMEquiv F F).apply_symm_apply]
    have hid : BimodCell.vcomp (embEMEquiv F G α) (BimodCell.id (embEMObj F)) = embEMEquiv F G α :=
      bimodCell_ext (C.vcomp_id₂ _)
    rw [hid, (embEMEquiv F G).symm_apply_apply]
  · -- Associativity in EM(C)
    intro F G H K γ β α
    dsimp only [emComp]
    rw [(embEMEquiv G K).apply_symm_apply, (embEMEquiv F H).apply_symm_apply]
    congr 1
    exact bimodCell_ext (C.vcomp_assoc _ _ _)
  · -- jEM preserves id
    intro F
    apply emCell_ext
    change C.vcomp (C.cast₂ (C.comp₁_id₁ F.map) rfl (C.whiskL F.map S.unit)) (C.id₂ F.map) =
      C.vcomp (C.id₂ (C.comp₁ F.map S.endo)) (C.cast₂ (C.comp₁_id₁ F.map) rfl (C.whiskL F.map S.unit))
    rw [C.vcomp_id₂, C.id₂_vcomp]
  · -- jEM preserves vcomp
    intro F G H β α
    apply emCell_ext
    have hcomp : (emComp (jEM β) (jEM α)).cell =
        C.vcomp (C.cast₂ (C.comp₁_assoc H.map S.endo S.endo).symm rfl (C.whiskL H.map S.mult))
          (C.vcomp (C.whiskR (jEM β).cell S.endo) (jEM α).cell) := by
      change C.vcomp (C.vcomp (embEMCellTo (jEM β)).cell (embEMCellTo (jEM α)).cell)
        (C.cast₂ (C.comp₁_id₁ F.map) rfl (C.whiskL F.map S.unit)) = _
      rw [C.vcomp_assoc]
      have hα : C.vcomp (embEMCellTo (jEM α)).cell (C.cast₂ (C.comp₁_id₁ F.map) rfl (C.whiskL F.map S.unit)) =
          (jEM α).cell := congrArg EMCell.cell ((embEMEquiv F G).left_inv (jEM α))
      rw [hα]
      exact C.vcomp_assoc _ _ _
    rw [hcomp]
    dsimp only [jEM, MndCell.vcomp]
    rw [C.whiskR_vcomp, ← C.vcomp_assoc (C.cast₂ _ _ (C.whiskL H.map S.mult)),
        ← C.vcomp_assoc (C.cast₂ _ _ (C.whiskL H.map S.mult)), whiskL_monad_left_unit, C.id₂_vcomp]
    rw [← C.vcomp_assoc (C.whiskR β.cell S.endo), interchange_whiskL_unit, C.vcomp_assoc]

/-! ## Part 2: Dual Canonical 2-Functor `J_KL : MndOp(C) -> KL(C)` (via Transport from `Mod(C)`) -/

private theorem prove_mnd_op_to_kl : MndOpToKLTheorem := by
  intro C S T
  let klId : ∀ (F : MndOpHom S T), KLCell F F :=
    fun F => (embKLEquiv F F).symm (BimodCell.id (embKLObj F))
  let klComp : ∀ {F G H : MndOpHom S T}, KLCell G H → KLCell F G → KLCell F H :=
    fun {F G H} β α => (embKLEquiv F H).symm (BimodCell.vcomp (embKLEquiv G H β) (embKLEquiv F G α))
  let jKL : ∀ {F G : MndOpHom S T}, MndOpCell F G → KLCell F G := fun {F G} σ =>
    { cell := C.vcomp (C.cast₂ (C.id₁_comp₁ G.map) rfl (C.whiskR T.unit G.map)) σ.cell
      compat := by
        rw [C.whiskL_vcomp, ← C.vcomp_assoc (C.cast₂ _ _ (C.whiskR T.mult G.map)),
            ← C.vcomp_assoc (C.cast₂ _ _ (C.whiskR T.mult G.map)), whiskR_monad_left_unit, C.id₂_vcomp]
        rw [σ.compat, C.whiskR_vcomp]
        have h1 :
            C.vcomp (C.cast₂ (C.comp₁_assoc T.endo G.map S.endo).symm rfl (C.whiskL T.endo G.law))
              (C.whiskR (C.cast₂ (C.id₁_comp₁ G.map) rfl (C.whiskR T.unit G.map)) S.endo) =
            C.vcomp (C.cast₂ (C.id₁_comp₁ (C.comp₁ T.endo G.map)) rfl
                      (C.whiskR T.unit (C.comp₁ T.endo G.map))) G.law := by
          have hi := interchange_whiskR_unit C G.law T.unit
          rw [← hi, whiskR_cast₂, ← whiskR_comp₁_eq C T.unit G.map S.endo, cast₂_trans]
          exact vcomp_cast₂_mid_right C _ _ _ _
        rw [← C.vcomp_assoc (C.cast₂ _ _ (C.whiskL T.endo G.law)), h1]
        rw [← C.vcomp_assoc (C.cast₂ _ _ (C.whiskR T.mult G.map)),
            ← C.vcomp_assoc (C.cast₂ _ _ (C.whiskR T.mult G.map)), whiskR_monad_right_unit, C.id₂_vcomp] }
  refine ⟨klId, klComp, jKL, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F; exact C.id₂_vcomp _
  · intro F G H β α
    change C.vcomp (C.vcomp (embKLCellTo β).cell (embKLCellTo α).cell)
      (C.cast₂ (C.id₁_comp₁ F.map) rfl (C.whiskR T.unit F.map)) = _
    rw [C.vcomp_assoc]
    have hα : C.vcomp (embKLCellTo α).cell (C.cast₂ (C.id₁_comp₁ F.map) rfl (C.whiskR T.unit F.map)) =
        α.cell := congrArg KLCell.cell ((embKLEquiv F G).left_inv α)
    rw [hα]
    exact C.vcomp_assoc _ _ _
  · intro F G σ; rfl
  · intro F G α
    dsimp only [klComp, klId]
    rw [(embKLEquiv G G).apply_symm_apply]
    have hid : BimodCell.vcomp (BimodCell.id (embKLObj G)) (embKLEquiv F G α) = embKLEquiv F G α :=
      bimodCell_ext (C.id₂_vcomp _)
    rw [hid, (embKLEquiv F G).symm_apply_apply]
  · intro F G α
    dsimp only [klComp, klId]
    rw [(embKLEquiv F F).apply_symm_apply]
    have hid : BimodCell.vcomp (embKLEquiv F G α) (BimodCell.id (embKLObj F)) = embKLEquiv F G α :=
      bimodCell_ext (C.vcomp_id₂ _)
    rw [hid, (embKLEquiv F G).symm_apply_apply]
  · intro F G H K γ β α
    dsimp only [klComp]
    rw [(embKLEquiv G K).apply_symm_apply, (embKLEquiv F H).apply_symm_apply]
    congr 1
    exact bimodCell_ext (C.vcomp_assoc _ _ _)
  · intro F
    apply klCell_ext
    change C.vcomp (C.cast₂ (C.id₁_comp₁ F.map) rfl (C.whiskR T.unit F.map)) (C.id₂ F.map) =
      C.vcomp (C.id₂ (C.comp₁ T.endo F.map)) (C.cast₂ (C.id₁_comp₁ F.map) rfl (C.whiskR T.unit F.map))
    rw [C.vcomp_id₂, C.id₂_vcomp]
  · intro F G H β α
    apply klCell_ext
    have hcomp : (klComp (jKL β) (jKL α)).cell =
        C.vcomp (C.cast₂ (C.comp₁_assoc T.endo T.endo H.map) rfl (C.whiskR T.mult H.map))
          (C.vcomp (C.whiskL T.endo (jKL β).cell) (jKL α).cell) := by
      change C.vcomp (C.vcomp (embKLCellTo (jKL β)).cell (embKLCellTo (jKL α)).cell)
        (C.cast₂ (C.id₁_comp₁ F.map) rfl (C.whiskR T.unit F.map)) = _
      rw [C.vcomp_assoc]
      have hα : C.vcomp (embKLCellTo (jKL α)).cell (C.cast₂ (C.id₁_comp₁ F.map) rfl (C.whiskR T.unit F.map)) =
          (jKL α).cell := congrArg KLCell.cell ((embKLEquiv F G).left_inv (jKL α))
      rw [hα]
      exact C.vcomp_assoc _ _ _
    rw [hcomp]
    dsimp only [jKL, MndOpCell.vcomp]
    rw [C.whiskL_vcomp, ← C.vcomp_assoc (C.cast₂ _ _ (C.whiskR T.mult H.map)),
        ← C.vcomp_assoc (C.cast₂ _ _ (C.whiskR T.mult H.map)), whiskR_monad_left_unit, C.id₂_vcomp]
    rw [← C.vcomp_assoc (C.whiskL T.endo β.cell), interchange_whiskR_unit, C.vcomp_assoc]

/-! ## Part 4: Exact Hom-Category Isomorphisms Out of / Into Identity Monads -/

private theorem idMonad_whiskL_mult (C : TwoCat) {A B : C.Obj} (f : C.Hom₁ A B) :
    C.cast₂ (C.comp₁_assoc f (C.id₁ A) (C.id₁ A)).symm rfl
      (C.whiskL f (idMonad C A).mult) =
    C.cast₂ (congrArg (fun x => C.comp₁ x (C.id₁ A)) (C.comp₁_id₁ f).symm) rfl
      (C.id₂ (C.comp₁ f (C.id₁ A))) := by
  change C.cast₂ (C.comp₁_assoc f (C.id₁ A) (C.id₁ A)).symm rfl
      (C.whiskL f (C.cast₂ (C.id₁_comp₁ (C.id₁ A)).symm rfl (C.id₂ (C.id₁ A)))) = _
  rw [whiskL_cast₂, C.whiskL_id₂, cast₂_trans]

private theorem idMonad_whiskR_mult (C : TwoCat) {A B : C.Obj} (f : C.Hom₁ A B) :
    C.cast₂ (C.comp₁_assoc (C.id₁ B) (C.id₁ B) f) rfl
      (C.whiskR (idMonad C B).mult f) =
    C.cast₂ (congrArg (C.comp₁ (C.id₁ B)) (C.id₁_comp₁ f).symm) rfl
      (C.id₂ (C.comp₁ (C.id₁ B) f)) := by
  change C.cast₂ (C.comp₁_assoc (C.id₁ B) (C.id₁ B) f) rfl
      (C.whiskR (C.cast₂ (C.id₁_comp₁ (C.id₁ B)).symm rfl (C.id₂ (C.id₁ B))) f) = _
  rw [whiskR_cast₂, C.whiskR_id₂, cast₂_trans]

private theorem vcomp_cast₂_id₂ (C : TwoCat) {A B : C.Obj} {f g h : C.Hom₁ A B}
    (hg : g = h) (α : C.Hom₂ f g) :
    C.vcomp (C.cast₂ hg.symm rfl (C.id₂ h)) α = C.cast₂ rfl hg α := by
  cases hg; exact C.id₂_vcomp α

private theorem idOut_ract_eq_aux {C : TwoCat} {X : C.Obj} {T : Monad C}
    (m : C.Hom₁ X T.obj) (ract : C.Hom₂ (C.comp₁ m (C.id₁ X)) m)
    (hu : C.vcomp ract (C.cast₂ (C.comp₁_id₁ m) rfl (C.whiskL m (C.id₂ (C.id₁ X)))) = C.id₂ m) :
    ract = C.cast₂ (C.comp₁_id₁ m).symm rfl (C.id₂ m) := by
  rw [C.whiskL_id₂, vcomp_cast₂_right, C.vcomp_id₂] at hu
  have hinv := congrArg (C.cast₂ (C.comp₁_id₁ m).symm rfl) hu
  rw [cast₂_trans] at hinv
  exact hinv

private theorem bimod_idMonad_ract_eq {C : TwoCat} {X : C.Obj} {T : Monad C}
    (M : Bimod (idMonad C X) T) :
    M.ract = C.cast₂ (C.comp₁_id₁ M.map).symm rfl (C.id₂ M.map) :=
  idOut_ract_eq_aux M.map M.ract M.ract_unit

private theorem idIn_lact_eq_aux {C : TwoCat} {S : Monad C} {X : C.Obj}
    (m : C.Hom₁ S.obj X) (lact : C.Hom₂ (C.comp₁ (C.id₁ X) m) m)
    (hu : C.vcomp lact (C.cast₂ (C.id₁_comp₁ m) rfl (C.whiskR (C.id₂ (C.id₁ X)) m)) = C.id₂ m) :
    lact = C.cast₂ (C.id₁_comp₁ m).symm rfl (C.id₂ m) := by
  rw [C.whiskR_id₂, vcomp_cast₂_right, C.vcomp_id₂] at hu
  have hinv := congrArg (C.cast₂ (C.id₁_comp₁ m).symm rfl) hu
  rw [cast₂_trans] at hinv
  exact hinv

private theorem bimod_idMonad_lact_eq {C : TwoCat} {S : Monad C} {X : C.Obj}
    (M : Bimod S (idMonad C X)) :
    M.lact = C.cast₂ (C.id₁_comp₁ M.map).symm rfl (C.id₂ M.map) :=
  idIn_lact_eq_aux M.map M.lact M.lact_unit

private theorem mndHom_ext {C : TwoCat} {S T : Monad C} {F G : MndHom S T}
    (hmap : F.map = G.map) (hlaw : HEq F.law G.law) : F = G := by
  cases F; cases G; cases hmap; cases hlaw; rfl

private theorem mndOpHom_ext {C : TwoCat} {S T : Monad C} {F G : MndOpHom S T}
    (hmap : F.map = G.map) (hlaw : HEq F.law G.law) : F = G := by
  cases F; cases G; cases hmap; cases hlaw; rfl

private theorem bimod_ext {C : TwoCat} {S T : Monad C} {M N : Bimod S T}
    (hmap : M.map = N.map) (hlact : HEq M.lact N.lact) (hract : HEq M.ract N.ract) : M = N := by
  cases M; cases N; cases hmap; cases hlact; cases hract; rfl

/-! ### Clean `idMonad`-free helper lemmas for Part 4 -/

private theorem vcomp_cast₂_mid_shift (C : TwoCat) {A B : C.Obj} {f g₁ g₂ h₁ h₂ : C.Hom₁ A B}
    (hg : g₁ = g₂) (hh : h₁ = h₂) (β : C.Hom₂ g₁ h₁) (α : C.Hom₂ f g₂) :
    C.vcomp (C.cast₂ hg hh β) α = C.cast₂ rfl hh (C.vcomp β (C.cast₂ rfl hg.symm α)) := by
  cases hg; cases hh; rfl

private theorem cast₂_whiskL_id₁ (C : TwoCat) {A B : C.Obj} {f₁ f₂ g₁ g₂ : C.Hom₁ A B}
    (hf : C.comp₁ (C.id₁ B) f₁ = f₂) (hg : C.comp₁ (C.id₁ B) g₁ = g₂) (α : C.Hom₂ f₁ g₁) :
    C.cast₂ hf hg (C.whiskL (C.id₁ B) α) =
    C.cast₂ ((C.id₁_comp₁ f₁).symm.trans hf) ((C.id₁_comp₁ g₁).symm.trans hg) α := by
  have h := congrArg (C.cast₂ ((C.id₁_comp₁ f₁).symm.trans hf) ((C.id₁_comp₁ g₁).symm.trans hg))
    (whiskL_id₁_eq C α)
  rw [cast₂_trans] at h
  exact h

private theorem cast₂_whiskR_id₁ (C : TwoCat) {A B : C.Obj} {f₁ f₂ g₁ g₂ : C.Hom₁ A B}
    (hf : C.comp₁ f₁ (C.id₁ A) = f₂) (hg : C.comp₁ g₁ (C.id₁ A) = g₂) (α : C.Hom₂ f₁ g₁) :
    C.cast₂ hf hg (C.whiskR α (C.id₁ A)) =
    C.cast₂ ((C.comp₁_id₁ f₁).symm.trans hf) ((C.comp₁_id₁ g₁).symm.trans hg) α := by
  have h := congrArg (C.cast₂ ((C.comp₁_id₁ f₁).symm.trans hf) ((C.comp₁_id₁ g₁).symm.trans hg))
    (whiskR_id₁_eq C α)
  rw [cast₂_trans] at h
  exact h

private theorem idOut_mnd_to_em_compat (C : TwoCat) (X : C.Obj) (T : Monad C)
    {f g : C.Hom₁ X T.obj}
    (flaw : C.Hom₂ (C.comp₁ T.endo f) (C.comp₁ f (C.id₁ X)))
    (glaw : C.Hom₂ (C.comp₁ T.endo g) (C.comp₁ g (C.id₁ X)))
    (σ : C.Hom₂ f g)
    (hσ : C.vcomp (C.whiskR σ (C.id₁ X)) flaw = C.vcomp glaw (C.whiskL T.endo σ)) :
    C.vcomp (C.cast₂ (C.comp₁_assoc g (C.id₁ X) (C.id₁ X)).symm rfl
              (C.whiskL g (C.cast₂ (C.id₁_comp₁ (C.id₁ X)).symm rfl (C.id₂ (C.id₁ X)))))
      (C.vcomp (C.whiskR (C.cast₂ rfl (C.comp₁_id₁ g).symm σ) (C.id₁ X)) flaw) =
    C.vcomp (C.cast₂ (C.comp₁_assoc g (C.id₁ X) (C.id₁ X)).symm rfl
              (C.whiskL g (C.cast₂ (C.id₁_comp₁ (C.id₁ X)).symm rfl (C.id₂ (C.id₁ X)))))
      (C.vcomp (C.cast₂ (C.comp₁_assoc T.endo g (C.id₁ X)) rfl (C.whiskR glaw (C.id₁ X)))
               (C.whiskL T.endo (C.cast₂ rfl (C.comp₁_id₁ g).symm σ))) := by
  rw [whiskL_cast₂, C.whiskL_id₂, cast₂_trans]
  rw [vcomp_cast₂_id₂ C (congrArg (fun x => C.comp₁ x (C.id₁ X)) (C.comp₁_id₁ g))]
  rw [vcomp_cast₂_id₂ C (congrArg (fun x => C.comp₁ x (C.id₁ X)) (C.comp₁_id₁ g))]
  rw [whiskR_cast₂, whiskL_cast₂, vcomp_cast₂_left, hσ, cast₂_trans]
  rw [cast₂_whiskR_id₁, cast₂_vcomp_cast₂, cast₂_trans]

private theorem idOut_em_to_mnd_compat (C : TwoCat) (X : C.Obj) (T : Monad C)
    {f g : C.Hom₁ X T.obj}
    (flaw : C.Hom₂ (C.comp₁ T.endo f) (C.comp₁ f (C.id₁ X)))
    (glaw : C.Hom₂ (C.comp₁ T.endo g) (C.comp₁ g (C.id₁ X)))
    (ρ : C.Hom₂ f (C.comp₁ g (C.id₁ X)))
    (hρ : C.vcomp (C.cast₂ (C.comp₁_assoc g (C.id₁ X) (C.id₁ X)).symm rfl
                    (C.whiskL g (C.cast₂ (C.id₁_comp₁ (C.id₁ X)).symm rfl (C.id₂ (C.id₁ X)))))
            (C.vcomp (C.whiskR ρ (C.id₁ X)) flaw) =
          C.vcomp (C.cast₂ (C.comp₁_assoc g (C.id₁ X) (C.id₁ X)).symm rfl
                    (C.whiskL g (C.cast₂ (C.id₁_comp₁ (C.id₁ X)).symm rfl (C.id₂ (C.id₁ X)))))
            (C.vcomp (C.cast₂ (C.comp₁_assoc T.endo g (C.id₁ X)) rfl (C.whiskR glaw (C.id₁ X)))
                     (C.whiskL T.endo ρ))) :
    C.vcomp (C.whiskR (C.cast₂ rfl (C.comp₁_id₁ g) ρ) (C.id₁ X)) flaw =
    C.vcomp glaw (C.whiskL T.endo (C.cast₂ rfl (C.comp₁_id₁ g) ρ)) := by
  rw [whiskL_cast₂, C.whiskL_id₂, cast₂_trans] at hρ
  rw [vcomp_cast₂_id₂ C (congrArg (fun x => C.comp₁ x (C.id₁ X)) (C.comp₁_id₁ g))] at hρ
  rw [vcomp_cast₂_id₂ C (congrArg (fun x => C.comp₁ x (C.id₁ X)) (C.comp₁_id₁ g))] at hρ
  rw [whiskR_cast₂, vcomp_cast₂_left, hρ]
  rw [← vcomp_cast₂_left, cast₂_trans, cast₂_whiskR_id₁, whiskL_cast₂, vcomp_cast₂_mid_shift]; rfl

private theorem idOut_toBimod_lact_unit (C : TwoCat) (X : C.Obj) (T : Monad C)
    (f : C.Hom₁ X T.obj) (flaw : C.Hom₂ (C.comp₁ T.endo f) (C.comp₁ f (C.id₁ X)))
    (hunit : C.vcomp flaw (C.cast₂ (C.id₁_comp₁ f) rfl (C.whiskR T.unit f)) =
             C.cast₂ (C.comp₁_id₁ f) rfl (C.whiskL f (C.id₂ (C.id₁ X)))) :
    C.vcomp (C.cast₂ rfl (C.comp₁_id₁ f) flaw) (C.cast₂ (C.id₁_comp₁ f) rfl (C.whiskR T.unit f)) =
    C.id₂ f := by
  rw [vcomp_cast₂_left, hunit, C.whiskL_id₂, cast₂_trans]
  have h : ∀ {a b : C.Hom₁ X T.obj} (hab : a = b), C.cast₂ hab hab (C.id₂ a) = C.id₂ b := by
    intro a b hab; cases hab; rfl
  exact h (C.comp₁_id₁ f)

private theorem idOut_toBimod_lact_mult (C : TwoCat) (X : C.Obj) (T : Monad C)
    (f : C.Hom₁ X T.obj) (flaw : C.Hom₂ (C.comp₁ T.endo f) (C.comp₁ f (C.id₁ X)))
    (hmult : C.vcomp flaw (C.cast₂ (C.comp₁_assoc T.endo T.endo f) rfl (C.whiskR T.mult f)) =
             C.vcomp (C.cast₂ (C.comp₁_assoc f (C.id₁ X) (C.id₁ X)).symm rfl
                       (C.whiskL f (C.cast₂ (C.id₁_comp₁ (C.id₁ X)).symm rfl (C.id₂ (C.id₁ X)))))
               (C.vcomp (C.cast₂ (C.comp₁_assoc T.endo f (C.id₁ X)) rfl (C.whiskR flaw (C.id₁ X)))
                        (C.whiskL T.endo flaw))) :
    C.vcomp (C.cast₂ rfl (C.comp₁_id₁ f) flaw)
      (C.whiskL T.endo (C.cast₂ rfl (C.comp₁_id₁ f) flaw)) =
    C.vcomp (C.cast₂ rfl (C.comp₁_id₁ f) flaw)
      (C.cast₂ (C.comp₁_assoc T.endo T.endo f) rfl (C.whiskR T.mult f)) := by
  rw [vcomp_cast₂_left, vcomp_cast₂_left, hmult]
  rw [whiskL_cast₂, whiskL_cast₂, C.whiskL_id₂, cast₂_trans]
  rw [vcomp_cast₂_id₂ C (congrArg (fun x => C.comp₁ x (C.id₁ X)) (C.comp₁_id₁ f)), cast₂_trans]
  rw [cast₂_whiskR_id₁, vcomp_cast₂_mid_shift, cast₂_trans]

private theorem idOut_toBimod_ract_unit (C : TwoCat) (X : C.Obj) (T : Monad C)
    (f : C.Hom₁ X T.obj) :
    C.vcomp (C.cast₂ (C.comp₁_id₁ f).symm rfl (C.id₂ f))
      (C.cast₂ (C.comp₁_id₁ f) rfl (C.whiskL f (C.id₂ (C.id₁ X)))) = C.id₂ f := by
  rw [C.whiskL_id₂, vcomp_cast₂_right, vcomp_cast₂_id₂ C (C.comp₁_id₁ f), cast₂_trans]
  have h : ∀ {a b : C.Hom₁ X T.obj} (hab : a = b), C.cast₂ hab hab (C.id₂ a) = C.id₂ b := by
    intro a b hab; cases hab; rfl
  exact h (C.comp₁_id₁ f)

private theorem idOut_toBimod_ract_mult (C : TwoCat) (X : C.Obj) (T : Monad C)
    (f : C.Hom₁ X T.obj) :
    C.vcomp (C.cast₂ (C.comp₁_id₁ f).symm rfl (C.id₂ f))
      (C.whiskR (C.cast₂ (C.comp₁_id₁ f).symm rfl (C.id₂ f)) (C.id₁ X)) =
    C.vcomp (C.cast₂ (C.comp₁_id₁ f).symm rfl (C.id₂ f))
      (C.cast₂ (C.comp₁_assoc f (C.id₁ X) (C.id₁ X)).symm rfl
        (C.whiskL f (C.cast₂ (C.id₁_comp₁ (C.id₁ X)).symm rfl (C.id₂ (C.id₁ X))))) := by
  rw [whiskL_cast₂, C.whiskL_id₂, cast₂_trans]
  rw [vcomp_cast₂_id₂ C (C.comp₁_id₁ f), whiskR_cast₂, C.whiskR_id₂]
  rw [vcomp_cast₂_right, vcomp_cast₂_id₂ C (C.comp₁_id₁ f), cast₂_trans]; rfl

private theorem idOut_toBimod_bimod_assoc (C : TwoCat) (X : C.Obj) (T : Monad C)
    (f : C.Hom₁ X T.obj) (flaw : C.Hom₂ (C.comp₁ T.endo f) (C.comp₁ f (C.id₁ X))) :
    C.vcomp (C.cast₂ rfl (C.comp₁_id₁ f) flaw)
      (C.whiskL T.endo (C.cast₂ (C.comp₁_id₁ f).symm rfl (C.id₂ f))) =
    C.vcomp (C.cast₂ (C.comp₁_id₁ f).symm rfl (C.id₂ f))
      (C.cast₂ (C.comp₁_assoc T.endo f (C.id₁ X)) rfl
        (C.whiskR (C.cast₂ rfl (C.comp₁_id₁ f) flaw) (C.id₁ X))) := by
  rw [whiskL_cast₂, C.whiskL_id₂, whiskR_cast₂]
  rw [vcomp_cast₂_id₂ C (C.comp₁_id₁ f), cast₂_trans]
  rw [vcomp_cast₂_right, C.vcomp_id₂, cast₂_trans, cast₂_whiskR_id₁, cast₂_trans]

private theorem idOut_fromBimod_law_unit (C : TwoCat) (X : C.Obj) (T : Monad C)
    (m : C.Hom₁ X T.obj) (lact : C.Hom₂ (C.comp₁ T.endo m) m)
    (hlu : C.vcomp lact (C.cast₂ (C.id₁_comp₁ m) rfl (C.whiskR T.unit m)) = C.id₂ m) :
    C.vcomp (C.cast₂ rfl (C.comp₁_id₁ m).symm lact) (C.cast₂ (C.id₁_comp₁ m) rfl (C.whiskR T.unit m)) =
    C.cast₂ (C.comp₁_id₁ m) rfl (C.whiskL m (C.id₂ (C.id₁ X))) := by
  rw [vcomp_cast₂_left, hlu, C.whiskL_id₂]
  have h : ∀ {a b : C.Hom₁ X T.obj} (hab : a = b),
      C.cast₂ rfl hab.symm (C.id₂ b) = C.cast₂ hab rfl (C.id₂ a) := by
    intro a b hab; cases hab; rfl
  exact h (C.comp₁_id₁ m)

private theorem idOut_fromBimod_law_mult (C : TwoCat) (X : C.Obj) (T : Monad C)
    (m : C.Hom₁ X T.obj) (lact : C.Hom₂ (C.comp₁ T.endo m) m)
    (hlm : C.vcomp lact (C.whiskL T.endo lact) =
           C.vcomp lact (C.cast₂ (C.comp₁_assoc T.endo T.endo m) rfl (C.whiskR T.mult m))) :
    C.vcomp (C.cast₂ rfl (C.comp₁_id₁ m).symm lact)
      (C.cast₂ (C.comp₁_assoc T.endo T.endo m) rfl (C.whiskR T.mult m)) =
    C.vcomp (C.cast₂ (C.comp₁_assoc m (C.id₁ X) (C.id₁ X)).symm rfl
              (C.whiskL m (C.cast₂ (C.id₁_comp₁ (C.id₁ X)).symm rfl (C.id₂ (C.id₁ X)))))
      (C.vcomp (C.cast₂ (C.comp₁_assoc T.endo m (C.id₁ X)) rfl
                 (C.whiskR (C.cast₂ rfl (C.comp₁_id₁ m).symm lact) (C.id₁ X)))
               (C.whiskL T.endo (C.cast₂ rfl (C.comp₁_id₁ m).symm lact))) := by
  rw [vcomp_cast₂_left, ← hlm, whiskL_cast₂, C.whiskL_id₂, cast₂_trans]
  rw [vcomp_cast₂_id₂ C (congrArg (fun x => C.comp₁ x (C.id₁ X)) (C.comp₁_id₁ m))]
  rw [whiskR_cast₂, whiskL_cast₂, cast₂_trans, cast₂_whiskR_id₁, cast₂_vcomp_cast₂, cast₂_trans]

private theorem idOut_cell_compatL (C : TwoCat) (X : C.Obj) (T : Monad C)
    {f g : C.Hom₁ X T.obj}
    (flaw : C.Hom₂ (C.comp₁ T.endo f) (C.comp₁ f (C.id₁ X)))
    (glaw : C.Hom₂ (C.comp₁ T.endo g) (C.comp₁ g (C.id₁ X)))
    (σ : C.Hom₂ f g)
    (hσ : C.vcomp (C.whiskR σ (C.id₁ X)) flaw = C.vcomp glaw (C.whiskL T.endo σ)) :
    C.vcomp σ (C.cast₂ rfl (C.comp₁_id₁ f) flaw) =
    C.vcomp (C.cast₂ rfl (C.comp₁_id₁ g) glaw) (C.whiskL T.endo σ) := by
  calc C.vcomp σ (C.cast₂ rfl (C.comp₁_id₁ f) flaw)
      = C.vcomp (C.cast₂ (C.comp₁_id₁ f) (C.comp₁_id₁ g) (C.whiskR σ (C.id₁ X)))
          (C.cast₂ rfl (C.comp₁_id₁ f) flaw) := by rw [whiskR_id₁_eq]
    _ = C.cast₂ rfl (C.comp₁_id₁ g) (C.vcomp (C.whiskR σ (C.id₁ X)) flaw) :=
        cast₂_vcomp_cast₂ C rfl (C.comp₁_id₁ f) (C.comp₁_id₁ g) _ _
    _ = C.cast₂ rfl (C.comp₁_id₁ g) (C.vcomp glaw (C.whiskL T.endo σ)) := by rw [hσ]
    _ = C.vcomp (C.cast₂ rfl (C.comp₁_id₁ g) glaw) (C.whiskL T.endo σ) :=
        (vcomp_cast₂_left C (C.comp₁_id₁ g) glaw _).symm

private theorem idOut_cell_compatR (C : TwoCat) (X : C.Obj) (T : Monad C)
    {f g : C.Hom₁ X T.obj} (σ : C.Hom₂ f g) :
    C.vcomp σ (C.cast₂ (C.comp₁_id₁ f).symm rfl (C.id₂ f)) =
    C.vcomp (C.cast₂ (C.comp₁_id₁ g).symm rfl (C.id₂ g)) (C.whiskR σ (C.id₁ X)) := by
  rw [vcomp_cast₂_right, C.vcomp_id₂, vcomp_cast₂_id₂ C (C.comp₁_id₁ g), cast₂_whiskR_id₁]

private theorem idOut_cell_inv (C : TwoCat) (X : C.Obj) (T : Monad C)
    {f g : C.Hom₁ X T.obj}
    (flaw : C.Hom₂ (C.comp₁ T.endo f) (C.comp₁ f (C.id₁ X)))
    (glaw : C.Hom₂ (C.comp₁ T.endo g) (C.comp₁ g (C.id₁ X)))
    (α : C.Hom₂ f g)
    (hαL : C.vcomp α (C.cast₂ rfl (C.comp₁_id₁ f) flaw) =
           C.vcomp (C.cast₂ rfl (C.comp₁_id₁ g) glaw) (C.whiskL T.endo α)) :
    C.vcomp (C.whiskR α (C.id₁ X)) flaw = C.vcomp glaw (C.whiskL T.endo α) := by
  have h1 : C.vcomp α (C.cast₂ rfl (C.comp₁_id₁ f) flaw) =
      C.cast₂ rfl (C.comp₁_id₁ g) (C.vcomp (C.whiskR α (C.id₁ X)) flaw) := by
    calc C.vcomp α (C.cast₂ rfl (C.comp₁_id₁ f) flaw)
        = C.vcomp (C.cast₂ (C.comp₁_id₁ f) (C.comp₁_id₁ g) (C.whiskR α (C.id₁ X)))
            (C.cast₂ rfl (C.comp₁_id₁ f) flaw) := by rw [whiskR_id₁_eq]
      _ = C.cast₂ rfl (C.comp₁_id₁ g) (C.vcomp (C.whiskR α (C.id₁ X)) flaw) :=
          cast₂_vcomp_cast₂ C rfl (C.comp₁_id₁ f) (C.comp₁_id₁ g) _ _
  rw [h1, vcomp_cast₂_left] at hαL
  have hinv := congrArg (C.cast₂ rfl (C.comp₁_id₁ g).symm) hαL
  rw [cast₂_trans, cast₂_trans] at hinv
  exact hinv

/-! ### Dual `idMonad`-free helpers for Part 4(c)-(d) -/

private theorem idIn_mndop_to_kl_compat (C : TwoCat) (S : Monad C) (X : C.Obj)
    {f g : C.Hom₁ S.obj X}
    (flaw : C.Hom₂ (C.comp₁ f S.endo) (C.comp₁ (C.id₁ X) f))
    (glaw : C.Hom₂ (C.comp₁ g S.endo) (C.comp₁ (C.id₁ X) g))
    (σ : C.Hom₂ f g)
    (hσ : C.vcomp (C.whiskL (C.id₁ X) σ) flaw = C.vcomp glaw (C.whiskR σ S.endo)) :
    C.vcomp (C.cast₂ (C.comp₁_assoc (C.id₁ X) (C.id₁ X) g) rfl
              (C.whiskR (C.cast₂ (C.id₁_comp₁ (C.id₁ X)).symm rfl (C.id₂ (C.id₁ X))) g))
      (C.vcomp (C.whiskL (C.id₁ X) (C.cast₂ rfl (C.id₁_comp₁ g).symm σ)) flaw) =
    C.vcomp (C.cast₂ (C.comp₁_assoc (C.id₁ X) (C.id₁ X) g) rfl
              (C.whiskR (C.cast₂ (C.id₁_comp₁ (C.id₁ X)).symm rfl (C.id₂ (C.id₁ X))) g))
      (C.vcomp (C.cast₂ (C.comp₁_assoc (C.id₁ X) g S.endo).symm rfl (C.whiskL (C.id₁ X) glaw))
               (C.whiskR (C.cast₂ rfl (C.id₁_comp₁ g).symm σ) S.endo)) := by
  rw [whiskR_cast₂, C.whiskR_id₂, cast₂_trans]
  rw [vcomp_cast₂_id₂ C (congrArg (C.comp₁ (C.id₁ X)) (C.id₁_comp₁ g))]
  rw [vcomp_cast₂_id₂ C (congrArg (C.comp₁ (C.id₁ X)) (C.id₁_comp₁ g))]
  rw [whiskL_cast₂, whiskR_cast₂, vcomp_cast₂_left, hσ, cast₂_trans]
  rw [cast₂_whiskL_id₁, cast₂_vcomp_cast₂, cast₂_trans]

private theorem idIn_kl_to_mndop_compat (C : TwoCat) (S : Monad C) (X : C.Obj)
    {f g : C.Hom₁ S.obj X}
    (flaw : C.Hom₂ (C.comp₁ f S.endo) (C.comp₁ (C.id₁ X) f))
    (glaw : C.Hom₂ (C.comp₁ g S.endo) (C.comp₁ (C.id₁ X) g))
    (ρ : C.Hom₂ f (C.comp₁ (C.id₁ X) g))
    (hρ : C.vcomp (C.cast₂ (C.comp₁_assoc (C.id₁ X) (C.id₁ X) g) rfl
                    (C.whiskR (C.cast₂ (C.id₁_comp₁ (C.id₁ X)).symm rfl (C.id₂ (C.id₁ X))) g))
            (C.vcomp (C.whiskL (C.id₁ X) ρ) flaw) =
          C.vcomp (C.cast₂ (C.comp₁_assoc (C.id₁ X) (C.id₁ X) g) rfl
                    (C.whiskR (C.cast₂ (C.id₁_comp₁ (C.id₁ X)).symm rfl (C.id₂ (C.id₁ X))) g))
            (C.vcomp (C.cast₂ (C.comp₁_assoc (C.id₁ X) g S.endo).symm rfl (C.whiskL (C.id₁ X) glaw))
                     (C.whiskR ρ S.endo))) :
    C.vcomp (C.whiskL (C.id₁ X) (C.cast₂ rfl (C.id₁_comp₁ g) ρ)) flaw =
    C.vcomp glaw (C.whiskR (C.cast₂ rfl (C.id₁_comp₁ g) ρ) S.endo) := by
  rw [whiskR_cast₂, C.whiskR_id₂, cast₂_trans] at hρ
  rw [vcomp_cast₂_id₂ C (congrArg (C.comp₁ (C.id₁ X)) (C.id₁_comp₁ g))] at hρ
  rw [vcomp_cast₂_id₂ C (congrArg (C.comp₁ (C.id₁ X)) (C.id₁_comp₁ g))] at hρ
  rw [whiskL_cast₂, vcomp_cast₂_left, hρ]
  rw [← vcomp_cast₂_left, cast₂_trans, cast₂_whiskL_id₁, whiskR_cast₂, vcomp_cast₂_mid_shift]; rfl

private theorem idIn_toBimod_lact_unit (C : TwoCat) (S : Monad C) (X : C.Obj)
    (f : C.Hom₁ S.obj X) :
    C.vcomp (C.cast₂ (C.id₁_comp₁ f).symm rfl (C.id₂ f))
      (C.cast₂ (C.id₁_comp₁ f) rfl (C.whiskR (C.id₂ (C.id₁ X)) f)) = C.id₂ f := by
  rw [C.whiskR_id₂, vcomp_cast₂_right, vcomp_cast₂_id₂ C (C.id₁_comp₁ f), cast₂_trans]
  have h : ∀ {a b : C.Hom₁ S.obj X} (hab : a = b), C.cast₂ hab hab (C.id₂ a) = C.id₂ b := by
    intro a b hab; cases hab; rfl
  exact h (C.id₁_comp₁ f)

private theorem idIn_toBimod_lact_mult (C : TwoCat) (S : Monad C) (X : C.Obj)
    (f : C.Hom₁ S.obj X) :
    C.vcomp (C.cast₂ (C.id₁_comp₁ f).symm rfl (C.id₂ f))
      (C.whiskL (C.id₁ X) (C.cast₂ (C.id₁_comp₁ f).symm rfl (C.id₂ f))) =
    C.vcomp (C.cast₂ (C.id₁_comp₁ f).symm rfl (C.id₂ f))
      (C.cast₂ (C.comp₁_assoc (C.id₁ X) (C.id₁ X) f) rfl
        (C.whiskR (C.cast₂ (C.id₁_comp₁ (C.id₁ X)).symm rfl (C.id₂ (C.id₁ X))) f)) := by
  rw [whiskR_cast₂, C.whiskR_id₂, cast₂_trans]
  rw [vcomp_cast₂_id₂ C (C.id₁_comp₁ f), whiskL_cast₂, C.whiskL_id₂]
  rw [vcomp_cast₂_right, vcomp_cast₂_id₂ C (C.id₁_comp₁ f), cast₂_trans]; rfl

private theorem idIn_toBimod_ract_unit (C : TwoCat) (S : Monad C) (X : C.Obj)
    (f : C.Hom₁ S.obj X) (flaw : C.Hom₂ (C.comp₁ f S.endo) (C.comp₁ (C.id₁ X) f))
    (hunit : C.vcomp flaw (C.cast₂ (C.comp₁_id₁ f) rfl (C.whiskL f S.unit)) =
             C.cast₂ (C.id₁_comp₁ f) rfl (C.whiskR (C.id₂ (C.id₁ X)) f)) :
    C.vcomp (C.cast₂ rfl (C.id₁_comp₁ f) flaw) (C.cast₂ (C.comp₁_id₁ f) rfl (C.whiskL f S.unit)) =
    C.id₂ f := by
  rw [vcomp_cast₂_left, hunit, C.whiskR_id₂, cast₂_trans]
  have h : ∀ {a b : C.Hom₁ S.obj X} (hab : a = b), C.cast₂ hab hab (C.id₂ a) = C.id₂ b := by
    intro a b hab; cases hab; rfl
  exact h (C.id₁_comp₁ f)

private theorem idIn_toBimod_ract_mult (C : TwoCat) (S : Monad C) (X : C.Obj)
    (f : C.Hom₁ S.obj X) (flaw : C.Hom₂ (C.comp₁ f S.endo) (C.comp₁ (C.id₁ X) f))
    (hmult : C.vcomp flaw (C.cast₂ (C.comp₁_assoc f S.endo S.endo).symm rfl (C.whiskL f S.mult)) =
             C.vcomp (C.cast₂ (C.comp₁_assoc (C.id₁ X) (C.id₁ X) f) rfl
                       (C.whiskR (C.cast₂ (C.id₁_comp₁ (C.id₁ X)).symm rfl (C.id₂ (C.id₁ X))) f))
               (C.vcomp (C.cast₂ (C.comp₁_assoc (C.id₁ X) f S.endo).symm rfl (C.whiskL (C.id₁ X) flaw))
                        (C.whiskR flaw S.endo))) :
    C.vcomp (C.cast₂ rfl (C.id₁_comp₁ f) flaw)
      (C.whiskR (C.cast₂ rfl (C.id₁_comp₁ f) flaw) S.endo) =
    C.vcomp (C.cast₂ rfl (C.id₁_comp₁ f) flaw)
      (C.cast₂ (C.comp₁_assoc f S.endo S.endo).symm rfl (C.whiskL f S.mult)) := by
  rw [vcomp_cast₂_left, vcomp_cast₂_left, hmult]
  rw [whiskR_cast₂, whiskR_cast₂, C.whiskR_id₂, cast₂_trans]
  rw [vcomp_cast₂_id₂ C (congrArg (C.comp₁ (C.id₁ X)) (C.id₁_comp₁ f)), cast₂_trans]
  rw [cast₂_whiskL_id₁, vcomp_cast₂_mid_shift, cast₂_trans]

private theorem idIn_toBimod_bimod_assoc (C : TwoCat) (S : Monad C) (X : C.Obj)
    (f : C.Hom₁ S.obj X) (flaw : C.Hom₂ (C.comp₁ f S.endo) (C.comp₁ (C.id₁ X) f)) :
    C.vcomp (C.cast₂ (C.id₁_comp₁ f).symm rfl (C.id₂ f))
      (C.whiskL (C.id₁ X) (C.cast₂ rfl (C.id₁_comp₁ f) flaw)) =
    C.vcomp (C.cast₂ rfl (C.id₁_comp₁ f) flaw)
      (C.cast₂ (C.comp₁_assoc (C.id₁ X) f S.endo) rfl
        (C.whiskR (C.cast₂ (C.id₁_comp₁ f).symm rfl (C.id₂ f)) S.endo)) := by
  rw [whiskL_cast₂, whiskR_cast₂, C.whiskR_id₂]
  rw [vcomp_cast₂_id₂ C (C.id₁_comp₁ f), cast₂_trans]
  rw [cast₂_trans, vcomp_cast₂_right, C.vcomp_id₂]
  rw [cast₂_whiskL_id₁, cast₂_trans]

private theorem idIn_fromBimod_law_unit (C : TwoCat) (S : Monad C) (X : C.Obj)
    (m : C.Hom₁ S.obj X) (ract : C.Hom₂ (C.comp₁ m S.endo) m)
    (hru : C.vcomp ract (C.cast₂ (C.comp₁_id₁ m) rfl (C.whiskL m S.unit)) = C.id₂ m) :
    C.vcomp (C.cast₂ rfl (C.id₁_comp₁ m).symm ract) (C.cast₂ (C.comp₁_id₁ m) rfl (C.whiskL m S.unit)) =
    C.cast₂ (C.id₁_comp₁ m) rfl (C.whiskR (C.id₂ (C.id₁ X)) m) := by
  rw [vcomp_cast₂_left, hru, C.whiskR_id₂]
  have h : ∀ {a b : C.Hom₁ S.obj X} (hab : a = b),
      C.cast₂ rfl hab.symm (C.id₂ b) = C.cast₂ hab rfl (C.id₂ a) := by
    intro a b hab; cases hab; rfl
  exact h (C.id₁_comp₁ m)

private theorem idIn_fromBimod_law_mult (C : TwoCat) (S : Monad C) (X : C.Obj)
    (m : C.Hom₁ S.obj X) (ract : C.Hom₂ (C.comp₁ m S.endo) m)
    (hrm : C.vcomp ract (C.whiskR ract S.endo) =
           C.vcomp ract (C.cast₂ (C.comp₁_assoc m S.endo S.endo).symm rfl (C.whiskL m S.mult))) :
    C.vcomp (C.cast₂ rfl (C.id₁_comp₁ m).symm ract)
      (C.cast₂ (C.comp₁_assoc m S.endo S.endo).symm rfl (C.whiskL m S.mult)) =
    C.vcomp (C.cast₂ (C.comp₁_assoc (C.id₁ X) (C.id₁ X) m) rfl
              (C.whiskR (C.cast₂ (C.id₁_comp₁ (C.id₁ X)).symm rfl (C.id₂ (C.id₁ X))) m))
      (C.vcomp (C.cast₂ (C.comp₁_assoc (C.id₁ X) m S.endo).symm rfl
                 (C.whiskL (C.id₁ X) (C.cast₂ rfl (C.id₁_comp₁ m).symm ract)))
               (C.whiskR (C.cast₂ rfl (C.id₁_comp₁ m).symm ract) S.endo)) := by
  rw [vcomp_cast₂_left, ← hrm, whiskR_cast₂, C.whiskR_id₂, cast₂_trans]
  rw [vcomp_cast₂_id₂ C (congrArg (C.comp₁ (C.id₁ X)) (C.id₁_comp₁ m))]
  rw [whiskL_cast₂, whiskR_cast₂, cast₂_trans]
  rw [cast₂_whiskL_id₁, cast₂_vcomp_cast₂, cast₂_trans]

private theorem idIn_cell_compatL (C : TwoCat) (S : Monad C) (X : C.Obj)
    {f g : C.Hom₁ S.obj X} (σ : C.Hom₂ f g) :
    C.vcomp σ (C.cast₂ (C.id₁_comp₁ f).symm rfl (C.id₂ f)) =
    C.vcomp (C.cast₂ (C.id₁_comp₁ g).symm rfl (C.id₂ g)) (C.whiskL (C.id₁ X) σ) := by
  rw [vcomp_cast₂_right, C.vcomp_id₂, vcomp_cast₂_id₂ C (C.id₁_comp₁ g)]
  rw [cast₂_whiskL_id₁]

private theorem idIn_cell_compatR (C : TwoCat) (S : Monad C) (X : C.Obj)
    {f g : C.Hom₁ S.obj X}
    (flaw : C.Hom₂ (C.comp₁ f S.endo) (C.comp₁ (C.id₁ X) f))
    (glaw : C.Hom₂ (C.comp₁ g S.endo) (C.comp₁ (C.id₁ X) g))
    (σ : C.Hom₂ f g)
    (hσ : C.vcomp (C.whiskL (C.id₁ X) σ) flaw = C.vcomp glaw (C.whiskR σ S.endo)) :
    C.vcomp σ (C.cast₂ rfl (C.id₁_comp₁ f) flaw) =
    C.vcomp (C.cast₂ rfl (C.id₁_comp₁ g) glaw) (C.whiskR σ S.endo) := by
  calc C.vcomp σ (C.cast₂ rfl (C.id₁_comp₁ f) flaw)
      = C.vcomp (C.cast₂ (C.id₁_comp₁ f) (C.id₁_comp₁ g) (C.whiskL (C.id₁ X) σ))
          (C.cast₂ rfl (C.id₁_comp₁ f) flaw) := by rw [whiskL_id₁_eq]
    _ = C.cast₂ rfl (C.id₁_comp₁ g) (C.vcomp (C.whiskL (C.id₁ X) σ) flaw) :=
        cast₂_vcomp_cast₂ C rfl (C.id₁_comp₁ f) (C.id₁_comp₁ g) _ _
    _ = C.cast₂ rfl (C.id₁_comp₁ g) (C.vcomp glaw (C.whiskR σ S.endo)) := by rw [hσ]
    _ = C.vcomp (C.cast₂ rfl (C.id₁_comp₁ g) glaw) (C.whiskR σ S.endo) :=
        (vcomp_cast₂_left C _ _ _).symm

private theorem idIn_cell_inv (C : TwoCat) (S : Monad C) (X : C.Obj)
    {f g : C.Hom₁ S.obj X}
    (flaw : C.Hom₂ (C.comp₁ f S.endo) (C.comp₁ (C.id₁ X) f))
    (glaw : C.Hom₂ (C.comp₁ g S.endo) (C.comp₁ (C.id₁ X) g))
    (α : C.Hom₂ f g)
    (hαR : C.vcomp α (C.cast₂ rfl (C.id₁_comp₁ f) flaw) =
           C.vcomp (C.cast₂ rfl (C.id₁_comp₁ g) glaw) (C.whiskR α S.endo)) :
    C.vcomp (C.whiskL (C.id₁ X) α) flaw = C.vcomp glaw (C.whiskR α S.endo) := by
  have h1 : C.cast₂ rfl (C.id₁_comp₁ g) (C.vcomp (C.whiskL (C.id₁ X) α) flaw) =
      C.cast₂ rfl (C.id₁_comp₁ g) (C.vcomp glaw (C.whiskR α S.endo)) := by
    calc C.cast₂ rfl (C.id₁_comp₁ g) (C.vcomp (C.whiskL (C.id₁ X) α) flaw)
        = C.vcomp (C.cast₂ (C.id₁_comp₁ f) (C.id₁_comp₁ g) (C.whiskL (C.id₁ X) α))
            (C.cast₂ rfl (C.id₁_comp₁ f) flaw) :=
          (cast₂_vcomp_cast₂ C rfl (C.id₁_comp₁ f) (C.id₁_comp₁ g) _ _).symm
      _ = C.vcomp α (C.cast₂ rfl (C.id₁_comp₁ f) flaw) := by rw [whiskL_id₁_eq]
      _ = C.vcomp (C.cast₂ rfl (C.id₁_comp₁ g) glaw) (C.whiskR α S.endo) := hαR
      _ = C.cast₂ rfl (C.id₁_comp₁ g) (C.vcomp glaw (C.whiskR α S.endo)) :=
          vcomp_cast₂_left C _ _ _
  have hinv := congrArg (C.cast₂ rfl (C.id₁_comp₁ g).symm) h1
  rw [cast₂_trans, cast₂_trans] at hinv
  exact hinv

private theorem prove_adjoint_equivalence : AdjointEquivalenceTheorem := by
  constructor
  · intro C X T
    constructor
    · intro F G
      refine ⟨{
        toFun := fun σ =>
          { cell := C.cast₂ rfl (C.comp₁_id₁ G.map).symm σ.cell
            compat := idOut_mnd_to_em_compat C X T F.law G.law σ.cell σ.compat }
        invFun := fun ρ =>
          { cell := C.cast₂ rfl (C.comp₁_id₁ G.map) ρ.cell
            compat := idOut_em_to_mnd_compat C X T F.law G.law ρ.cell ρ.compat }
        left_inv := fun σ => mndCell_ext (cast₂_trans C rfl rfl (C.comp₁_id₁ G.map).symm (C.comp₁_id₁ G.map) σ.cell)
        right_inv := fun ρ => emCell_ext (cast₂_trans C rfl rfl (C.comp₁_id₁ G.map) (C.comp₁_id₁ G.map).symm ρ.cell)
      }, fun _ => rfl⟩
    · let toBimod : MndHom (idMonad C X) T → Bimod (idMonad C X) T := fun F =>
        { map := F.map
          lact := C.cast₂ rfl (C.comp₁_id₁ F.map) F.law
          ract := C.cast₂ (C.comp₁_id₁ F.map).symm rfl (C.id₂ F.map)
          lact_unit := idOut_toBimod_lact_unit C X T F.map F.law F.law_unit
          lact_mult := idOut_toBimod_lact_mult C X T F.map F.law F.law_mult
          ract_unit := idOut_toBimod_ract_unit C X T F.map
          ract_mult := idOut_toBimod_ract_mult C X T F.map
          bimod_assoc := idOut_toBimod_bimod_assoc C X T F.map F.law }
      let fromBimod : Bimod (idMonad C X) T → MndHom (idMonad C X) T := fun M =>
        { map := M.map
          law := C.cast₂ rfl (C.comp₁_id₁ M.map).symm M.lact
          law_unit := idOut_fromBimod_law_unit C X T M.map M.lact M.lact_unit
          law_mult := idOut_fromBimod_law_mult C X T M.map M.lact M.lact_mult }
      let e₁ : MndHom (idMonad C X) T ≃ Bimod (idMonad C X) T :=
        { toFun := toBimod
          invFun := fromBimod
          left_inv := fun F => mndHom_ext rfl
            (heq_of_eq (cast₂_trans C rfl rfl (C.comp₁_id₁ F.map) (C.comp₁_id₁ F.map).symm F.law))
          right_inv := fun M => bimod_ext rfl
            (heq_of_eq (cast₂_trans C rfl rfl (C.comp₁_id₁ M.map).symm (C.comp₁_id₁ M.map) M.lact))
            (heq_of_eq (bimod_idMonad_ract_eq M).symm) }
      let e₂ : ∀ (F G : MndHom (idMonad C X) T), MndCell F G ≃ BimodCell (e₁ F) (e₁ G) :=
        fun F G =>
        { toFun := fun σ =>
            { cell := σ.cell
              compatL := idOut_cell_compatL C X T F.law G.law σ.cell σ.compat
              compatR := idOut_cell_compatR C X T σ.cell }
          invFun := fun α =>
            { cell := α.cell
              compat := idOut_cell_inv C X T F.law G.law α.cell α.compatL }
          left_inv := fun _ => mndCell_ext rfl
          right_inv := fun _ => bimodCell_ext rfl }
      exact ⟨e₁, e₂, fun _ => rfl, fun _ _ _ => HEq.rfl⟩
  · intro C S X
    constructor
    · intro F G
      refine ⟨{
        toFun := fun σ =>
          { cell := C.cast₂ rfl (C.id₁_comp₁ G.map).symm σ.cell
            compat := idIn_mndop_to_kl_compat C S X F.law G.law σ.cell σ.compat }
        invFun := fun ρ =>
          { cell := C.cast₂ rfl (C.id₁_comp₁ G.map) ρ.cell
            compat := idIn_kl_to_mndop_compat C S X F.law G.law ρ.cell ρ.compat }
        left_inv := fun σ => mndOpCell_ext (cast₂_trans C rfl rfl (C.id₁_comp₁ G.map).symm (C.id₁_comp₁ G.map) σ.cell)
        right_inv := fun ρ => klCell_ext (cast₂_trans C rfl rfl (C.id₁_comp₁ G.map) (C.id₁_comp₁ G.map).symm ρ.cell)
      }, fun _ => rfl⟩
    · let toBimod : MndOpHom S (idMonad C X) → Bimod S (idMonad C X) := fun F =>
        { map := F.map
          lact := C.cast₂ (C.id₁_comp₁ F.map).symm rfl (C.id₂ F.map)
          ract := C.cast₂ rfl (C.id₁_comp₁ F.map) F.law
          lact_unit := idIn_toBimod_lact_unit C S X F.map
          lact_mult := idIn_toBimod_lact_mult C S X F.map
          ract_unit := idIn_toBimod_ract_unit C S X F.map F.law F.law_unit
          ract_mult := idIn_toBimod_ract_mult C S X F.map F.law F.law_mult
          bimod_assoc := idIn_toBimod_bimod_assoc C S X F.map F.law }
      let fromBimod : Bimod S (idMonad C X) → MndOpHom S (idMonad C X) := fun M =>
        { map := M.map
          law := C.cast₂ rfl (C.id₁_comp₁ M.map).symm M.ract
          law_unit := idIn_fromBimod_law_unit C S X M.map M.ract M.ract_unit
          law_mult := idIn_fromBimod_law_mult C S X M.map M.ract M.ract_mult }
      let e₁ : MndOpHom S (idMonad C X) ≃ Bimod S (idMonad C X) :=
        { toFun := toBimod
          invFun := fromBimod
          left_inv := fun F => mndOpHom_ext rfl
            (heq_of_eq (cast₂_trans C rfl rfl (C.id₁_comp₁ F.map) (C.id₁_comp₁ F.map).symm F.law))
          right_inv := fun M => bimod_ext rfl
            (heq_of_eq (bimod_idMonad_lact_eq M).symm)
            (heq_of_eq (cast₂_trans C rfl rfl (C.id₁_comp₁ M.map).symm (C.id₁_comp₁ M.map) M.ract)) }
      let e₂ : ∀ (F G : MndOpHom S (idMonad C X)), MndOpCell F G ≃ BimodCell (e₁ F) (e₁ G) :=
        fun F G =>
        { toFun := fun σ =>
            { cell := σ.cell
              compatL := idIn_cell_compatL C S X σ.cell
              compatR := idIn_cell_compatR C S X F.law G.law σ.cell σ.compat }
          invFun := fun α =>
            { cell := α.cell
              compat := idIn_cell_inv C S X F.law G.law α.cell α.compatR }
          left_inv := fun _ => mndOpCell_ext rfl
          right_inv := fun _ => bimodCell_ext rfl }
      exact ⟨e₁, e₂, fun _ => rfl, fun _ _ _ => HEq.rfl⟩

/-! ## Part 5: Concrete Non-Degenerate Separation Witness (`TriTwoCat`) -/

private inductive Tri where
  | z0
  | z1
  | z2
  deriving DecidableEq

private def Tri.toNat : Tri → Nat
  | .z0 => 0
  | .z1 => 1
  | .z2 => 2

private def Tri.max : Tri → Tri → Tri
  | .z0, b => b
  | a, .z0 => a
  | .z1, .z1 => .z1
  | .z1, .z2 => .z2
  | .z2, .z1 => .z2
  | .z2, .z2 => .z2

private theorem Tri.max_zero_left (a : Tri) : Tri.max .z0 a = a := by
  cases a <;> rfl

private theorem Tri.max_zero_right (a : Tri) : Tri.max a .z0 = a := by
  cases a <;> rfl

private theorem Tri.max_assoc (a b c : Tri) :
    Tri.max (Tri.max a b) c = Tri.max a (Tri.max b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem Tri.max_mono_left (g a b : Tri) (h : a.toNat ≤ b.toNat) :
    (Tri.max g a).toNat ≤ (Tri.max g b).toNat := by
  cases g <;> cases a <;> cases b <;>
    (simp only [Tri.max, Tri.toNat] at h ⊢; omega)

private theorem Tri.max_mono_right (a b f : Tri) (h : a.toNat ≤ b.toNat) :
    (Tri.max a f).toNat ≤ (Tri.max b f).toNat := by
  cases a <;> cases b <;> cases f <;>
    (simp only [Tri.max, Tri.toNat] at h ⊢; omega)

private def triTwoCat : TwoCat where
  Obj := Unit
  Hom₁ := fun _ _ => Tri
  id₁ := fun _ => Tri.z0
  comp₁ := Tri.max
  id₁_comp₁ := Tri.max_zero_left
  comp₁_id₁ := Tri.max_zero_right
  comp₁_assoc := Tri.max_assoc
  Hom₂ := fun a b => PLift (a.toNat ≤ b.toNat)
  id₂ := fun _ => ⟨Nat.le_refl _⟩
  vcomp := fun β α => ⟨Nat.le_trans α.down β.down⟩
  id₂_vcomp := by intros; rfl
  vcomp_id₂ := by intros; rfl
  vcomp_assoc := by intros; rfl
  whiskL := fun g _ _ α => ⟨Tri.max_mono_left g _ _ α.down⟩
  whiskR := fun α f => ⟨Tri.max_mono_right _ _ f α.down⟩
  whiskL_id₂ := by intros; rfl
  whiskL_vcomp := by intros; rfl
  whiskR_id₂ := by intros; rfl
  whiskR_vcomp := by intros; rfl
  whiskL_id₁ := by
    intro _ _ f₁ f₂ α; cases α; cases f₁ <;> cases f₂ <;> exact HEq.rfl
  whiskR_id₁ := by
    intro _ _ g₁ g₂ α; cases α; cases g₁ <;> cases g₂ <;> exact HEq.rfl
  whiskL_comp₁ := by
    intro _ _ _ _ h g f₁ f₂ α; cases α; cases h <;> cases g <;> cases f₁ <;> cases f₂ <;> exact HEq.rfl
  whiskR_comp₁ := by
    intro _ _ _ _ h₁ h₂ α g f; cases α; cases h₁ <;> cases h₂ <;> cases g <;> cases f <;> exact HEq.rfl
  whiskL_whiskR := by
    intro _ _ _ _ h g₁ g₂ α f; cases α; cases h <;> cases g₁ <;> cases g₂ <;> cases f <;> exact HEq.rfl
  interchange := by intros; rfl

private def triMonad (n : Tri) : Monad triTwoCat where
  obj := ()
  endo := n
  unit := ⟨Nat.zero_le _⟩
  mult := ⟨by cases n <;> decide⟩
  left_unit := rfl
  right_unit := rfl
  assoc := rfl

private theorem prove_concrete_separation : ConcreteSeparationWitness := by
  let S := triMonad .z1
  let T := triMonad .z0
  let V := triMonad .z2
  let F₁ : MndHom S T :=
    { map := .z1, law := ⟨by decide⟩, law_unit := rfl, law_mult := rfl }
  let G₁ : MndHom S T :=
    { map := .z0, law := ⟨by decide⟩, law_unit := rfl, law_mult := rfl }
  let F₂ : MndOpHom T S :=
    { map := .z1, law := ⟨by decide⟩, law_unit := rfl, law_mult := rfl }
  let G₂ : MndOpHom T S :=
    { map := .z0, law := ⟨by decide⟩, law_unit := rfl, law_mult := rfl }
  let K : MndOpHom S V :=
    { map := .z0, law := ⟨by decide⟩, law_unit := rfl, law_mult := rfl }
  refine ⟨triTwoCat, S, T, F₁, G₁, F₂, G₂, S, V, K, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- S.endo ≠ id₁
    intro h
    exact Tri.noConfusion h
  · -- Nonempty (EMCell F₁ G₁)
    exact ⟨{ cell := ⟨by decide⟩, compat := rfl }⟩
  · -- MndCell F₁ G₁ → False
    intro σ
    exact (by decide : ¬ (1 ≤ 0)) σ.cell.down
  · -- Nonempty (KLCell F₂ G₂)
    exact ⟨{ cell := ⟨by decide⟩, compat := rfl }⟩
  · -- MndOpCell F₂ G₂ → False
    intro σ
    exact (by decide : ¬ (1 ≤ 0)) σ.cell.down
  · -- ∀ M : MndHom S V, M.map ≠ K.map
    intro M hEq
    have hlaw := M.law.down
    rw [hEq] at hlaw
    exact (by decide : ¬ (2 ≤ 1)) hlaw

end OMA.P_mo_385596

theorem OMA.solution : type_of% @OMA.S_mo_385596.main :=
  ⟨OMA.P_mo_385596.prove_mnd_to_em,
   OMA.P_mo_385596.prove_mnd_op_to_kl,
   OMA.P_mo_385596.prove_em_kl_into_mod,
   OMA.P_mo_385596.prove_adjoint_equivalence,
   OMA.P_mo_385596.prove_concrete_separation⟩
