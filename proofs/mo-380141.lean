import OMAStatements.S_mo_380141

/-!
# Proof of MathOverflow 380141: A formal theory of strength

Purely constructive proof (`[propext, Quot.sound]`, zero `Classical.choice`) of
`OMA.S_mo_380141.main`:
1. 2-cell coherence calculus for `eqToHom₂`, `hcomp`, `pair₂`, and `prod₂` in any
   `TwoCatWithProd`.
2. Monoidal closure of strong endocells (`idStrength`, `compStrength`) and strong 2-cells
   (identity and vertical composition).
3. Canonical equivalence `StrongMonad A ≃ MonoidInStr A`.
4. Non-degenerate positive and contrast witnesses on the non-thin strict symmetric
   pseudomonoid `orbBoolMon` in `SmallCat2`.
-/

namespace OMA.P_mo_380141

open OMA.S_mo_380141

/-! ### Section 1: 2-Cell Coherence Calculus in `TwoCatWithProd` -/

section TwoCatCalc

variable (K : TwoCatWithProd)

private theorem pair_comp {V W X Y : K.Obj}
    (f : K.Hom₁ W X) (g : K.Hom₁ W Y) (u : K.Hom₁ V W) :
    K.comp₁ (K.pair f g) u = K.pair (K.comp₁ f u) (K.comp₁ g u) := by
  rw [← K.pair_eta (K.comp₁ (K.pair f g) u), ← K.comp₁_assoc, K.fst_pair,
      ← K.comp₁_assoc, K.snd_pair]

private abbrev eq₂ {K : TwoCatWithProd} {X Y : K.Obj} {f g : K.Hom₁ X Y}
    (h : f = g := by
      try dsimp only
      repeat first
        | rfl
        | rw [TwoCatWithProd.prod₁]
        | rw [TwoCatWithProd.assocProd]
        | rw [PseudoMonoid.leftUnitIns]
        | rw [pair_comp]
        | rw [K.comp₁_assoc]
        | rw [K.fst_pair]
        | rw [K.snd_pair]
        | rw [K.id_comp₁]
        | rw [K.comp₁_id]
        | rw [K.pair_eta]) : K.Hom₂ f g :=
  K.eqToHom₂ h

private theorem eqToHom₂_rfl {X Y : K.Obj} (f : K.Hom₁ X Y) :
    K.eqToHom₂ (rfl : f = f) = K.id₂ f := rfl

private theorem eqToHom₂_trans {X Y : K.Obj} {f g h : K.Hom₁ X Y}
    (h₁ : f = g) (h₂ : g = h) :
    K.vcomp (K.eqToHom₂ h₂) (K.eqToHom₂ h₁) = K.eqToHom₂ (h₁.trans h₂) := by
  subst h₁; subst h₂; exact K.vcomp_id _

private theorem eqToHom₂_trans_vcomp {X Y : K.Obj} {f g h k : K.Hom₁ X Y}
    (h₂ : h = k) (h₁ : g = h) (α : K.Hom₂ f g) :
    K.vcomp (K.eqToHom₂ h₂) (K.vcomp (K.eqToHom₂ h₁) α) =
      K.vcomp (K.eqToHom₂ (h₁.trans h₂)) α := by
  rw [← K.vcomp_assoc, eqToHom₂_trans]

private theorem vcomp_eqToHom₂_left_iff {X Y : K.Obj} {f g g' : K.Hom₁ X Y}
    (h : g = g') (α : K.Hom₂ f g) (β : K.Hom₂ f g') :
    K.vcomp (K.eqToHom₂ h) α = β ↔ α = K.vcomp (K.eqToHom₂ h.symm) β := by
  subst h
  simp only [eqToHom₂_rfl, K.id_vcomp]

private theorem vcomp_eqToHom₂_right_iff {X Y : K.Obj} {f f' g : K.Hom₁ X Y}
    (h : f' = f) (α : K.Hom₂ f g) (β : K.Hom₂ f' g) :
    K.vcomp α (K.eqToHom₂ h) = β ↔ α = K.vcomp β (K.eqToHom₂ h.symm) := by
  subst h
  simp only [eqToHom₂_rfl, K.vcomp_id]

private theorem hcomp_eqToHom₂ {X Y Z : K.Obj}
    {g₁ g₂ : K.Hom₁ Y Z} {f₁ f₂ : K.Hom₁ X Y}
    (hg : g₁ = g₂) (hf : f₁ = f₂) :
    K.hcomp (K.eqToHom₂ hg) (K.eqToHom₂ hf) = K.eqToHom₂ (by rw [hg, hf]) := by
  subst hg; subst hf; exact K.hcomp_id _ _

private theorem hcomp_eqToHom₂_left {X Y Z : K.Obj}
    {g₁ g₂ : K.Hom₁ Y Z} (hg : g₁ = g₂) (f : K.Hom₁ X Y) :
    K.hcomp (K.eqToHom₂ hg) (K.id₂ f) = K.eqToHom₂ (by rw [hg]) := by
  subst hg; exact K.hcomp_id _ _

private theorem hcomp_eqToHom₂_right {X Y Z : K.Obj}
    (g : K.Hom₁ Y Z) {f₁ f₂ : K.Hom₁ X Y} (hf : f₁ = f₂) :
    K.hcomp (K.id₂ g) (K.eqToHom₂ hf) = K.eqToHom₂ (by rw [hf]) := by
  subst hf; exact K.hcomp_id _ _

private theorem hcomp_id_vcomp {X Y Z : K.Obj} (g : K.Hom₁ Y Z)
    {f₁ f₂ f₃ : K.Hom₁ X Y} (β : K.Hom₂ f₂ f₃) (α : K.Hom₂ f₁ f₂) :
    K.hcomp (K.id₂ g) (K.vcomp β α) =
      K.vcomp (K.hcomp (K.id₂ g) β) (K.hcomp (K.id₂ g) α) := by
  rw [K.interchange, K.vcomp_id]

private theorem hcomp_vcomp_id {X Y Z : K.Obj}
    {g₁ g₂ g₃ : K.Hom₁ Y Z} (β : K.Hom₂ g₂ g₃) (α : K.Hom₂ g₁ g₂) (f : K.Hom₁ X Y) :
    K.hcomp (K.vcomp β α) (K.id₂ f) =
      K.vcomp (K.hcomp β (K.id₂ f)) (K.hcomp α (K.id₂ f)) := by
  rw [K.interchange, K.vcomp_id]

private theorem hcomp_congr_right {X Y Z : K.Obj}
    {g₁ g₂ : K.Hom₁ Y Z} {f₁ f₂ : K.Hom₁ X Y}
    (α : K.Hom₂ g₁ g₂) (hf : f₁ = f₂) :
    K.vcomp (K.eqToHom₂ (by rw [hf])) (K.hcomp α (K.id₂ f₁)) =
      K.vcomp (K.hcomp α (K.id₂ f₂)) (K.eqToHom₂ (by rw [hf])) := by
  subst hf
  simp only [eqToHom₂_rfl, K.id_vcomp, K.vcomp_id]

private theorem hcomp_congr_left {X Y Z : K.Obj}
    {g₁ g₂ : K.Hom₁ Y Z} {f₁ f₂ : K.Hom₁ X Y}
    (hg : g₁ = g₂) (α : K.Hom₂ f₁ f₂) :
    K.vcomp (K.eqToHom₂ (by rw [hg])) (K.hcomp (K.id₂ g₁) α) =
      K.vcomp (K.hcomp (K.id₂ g₂) α) (K.eqToHom₂ (by rw [hg])) := by
  subst hg
  simp only [eqToHom₂_rfl, K.id_vcomp, K.vcomp_id]

private theorem pair₂_eqToHom₂ {W X Y : K.Obj}
    {f₁ f₂ : K.Hom₁ W X} {g₁ g₂ : K.Hom₁ W Y}
    (hf : f₁ = f₂) (hg : g₁ = g₂) :
    K.pair₂ (K.eqToHom₂ hf) (K.eqToHom₂ hg) = K.eqToHom₂ (by rw [hf, hg]) := by
  subst hf; subst hg; exact K.pair₂_id _ _

private theorem prod₂_id {X₁ X₂ Y₁ Y₂ : K.Obj}
    (f : K.Hom₁ X₁ Y₁) (g : K.Hom₁ X₂ Y₂) :
    K.prod₂ (K.id₂ f) (K.id₂ g) = K.id₂ (K.prod₁ f g) := by
  unfold TwoCatWithProd.prod₂ TwoCatWithProd.prod₁
  rw [K.hcomp_id, K.hcomp_id, K.pair₂_id]

private theorem prod₂_vcomp {X₁ X₂ Y₁ Y₂ : K.Obj}
    {f₁ f₂ f₃ : K.Hom₁ X₁ Y₁} {g₁ g₂ g₃ : K.Hom₁ X₂ Y₂}
    (α₂ : K.Hom₂ f₂ f₃) (α₁ : K.Hom₂ f₁ f₂)
    (β₂ : K.Hom₂ g₂ g₃) (β₁ : K.Hom₂ g₁ g₂) :
    K.vcomp (K.prod₂ α₂ β₂) (K.prod₂ α₁ β₁) =
      K.prod₂ (K.vcomp α₂ α₁) (K.vcomp β₂ β₁) := by
  unfold TwoCatWithProd.prod₂ TwoCatWithProd.prod₁
  rw [K.pair₂_vcomp, K.interchange, K.interchange, K.vcomp_id, K.vcomp_id]

private theorem prod₂_eqToHom₂ {X₁ X₂ Y₁ Y₂ : K.Obj}
    {f₁ f₂ : K.Hom₁ X₁ Y₁} {g₁ g₂ : K.Hom₁ X₂ Y₂}
    (hf : f₁ = f₂) (hg : g₁ = g₂) :
    K.prod₂ (K.eqToHom₂ hf) (K.eqToHom₂ hg) = K.eqToHom₂ (by rw [hf, hg]) := by
  subst hf; subst hg; exact prod₂_id K _ _

private theorem prod₁_id_id (X Y : K.Obj) :
    K.prod₁ (K.id₁ X) (K.id₁ Y) = K.id₁ (K.prod X Y) := by
  unfold TwoCatWithProd.prod₁
  rw [K.id_comp₁, K.id_comp₁, ← K.comp₁_id K.fst, ← K.comp₁_id K.snd, K.pair_eta]

private theorem prod₁_comp {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : K.Obj}
    (f₁ : K.Hom₁ Y₁ Z₁) (f₂ : K.Hom₁ X₁ Y₁)
    (g₁ : K.Hom₁ Y₂ Z₂) (g₂ : K.Hom₁ X₂ Y₂) :
    K.comp₁ (K.prod₁ f₁ g₁) (K.prod₁ f₂ g₂) =
      K.prod₁ (K.comp₁ f₁ f₂) (K.comp₁ g₁ g₂) := by
  unfold TwoCatWithProd.prod₁
  rw [pair_comp, K.comp₁_assoc, K.fst_pair, K.comp₁_assoc, K.snd_pair,
      ← K.comp₁_assoc, ← K.comp₁_assoc]

private theorem hcomp_assoc_eq' {W X Y Z : K.Obj}
    {h₁ h₂ : K.Hom₁ Y Z} {g₁ g₂ : K.Hom₁ X Y} {f₁ f₂ : K.Hom₁ W X}
    (γ : K.Hom₂ h₁ h₂) (β : K.Hom₂ g₁ g₂) (α : K.Hom₂ f₁ f₂) :
    K.vcomp (K.eqToHom₂ (K.comp₁_assoc h₂ g₂ f₂)) (K.hcomp (K.hcomp γ β) α) =
      K.vcomp (K.hcomp γ (K.hcomp β α)) (K.eqToHom₂ (K.comp₁_assoc h₁ g₁ f₁)) :=
  K.hcomp_assoc_eq γ β α

private theorem hcomp_assoc_eq_symm {W X Y Z : K.Obj}
    {h₁ h₂ : K.Hom₁ Y Z} {g₁ g₂ : K.Hom₁ X Y} {f₁ f₂ : K.Hom₁ W X}
    (γ : K.Hom₂ h₁ h₂) (β : K.Hom₂ g₁ g₂) (α : K.Hom₂ f₁ f₂) :
    K.vcomp (K.eqToHom₂ (K.comp₁_assoc h₂ g₂ f₂).symm) (K.hcomp γ (K.hcomp β α)) =
      K.vcomp (K.hcomp (K.hcomp γ β) α) (K.eqToHom₂ (K.comp₁_assoc h₁ g₁ f₁).symm) := by
  rw [vcomp_eqToHom₂_left_iff]
  symm
  rw [← K.vcomp_assoc, vcomp_eqToHom₂_right_iff]
  exact hcomp_assoc_eq' K γ β α

private theorem hcomp_id_left_eq' {X Y : K.Obj} {f₁ f₂ : K.Hom₁ X Y} (α : K.Hom₂ f₁ f₂) :
    K.vcomp (K.eqToHom₂ (K.id_comp₁ f₂)) (K.hcomp (K.id₂ (K.id₁ Y)) α) =
      K.vcomp α (K.eqToHom₂ (K.id_comp₁ f₁)) :=
  K.hcomp_id_left_eq α

private theorem hcomp_id_right_eq' {X Y : K.Obj} {f₁ f₂ : K.Hom₁ X Y} (α : K.Hom₂ f₁ f₂) :
    K.vcomp (K.eqToHom₂ (K.comp₁_id f₂)) (K.hcomp α (K.id₂ (K.id₁ X))) =
      K.vcomp α (K.eqToHom₂ (K.comp₁_id f₁)) :=
  K.hcomp_id_right_eq α

private theorem prod₂_hcomp_eq {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : K.Obj}
    {f₁ f₂ : K.Hom₁ Y₁ Z₁} {g₁ g₂ : K.Hom₁ X₁ Y₁}
    {u₁ u₂ : K.Hom₁ Y₂ Z₂} {v₁ v₂ : K.Hom₁ X₂ Y₂}
    (α₁ : K.Hom₂ f₁ f₂) (α₂ : K.Hom₂ g₁ g₂)
    (β₁ : K.Hom₂ u₁ u₂) (β₂ : K.Hom₂ v₁ v₂) :
    K.vcomp (K.eqToHom₂ (prod₁_comp K f₂ g₂ u₂ v₂)) (K.hcomp (K.prod₂ α₁ β₁) (K.prod₂ α₂ β₂)) =
      K.vcomp (K.prod₂ (K.hcomp α₁ α₂) (K.hcomp β₁ β₂)) (K.eqToHom₂ (prod₁_comp K f₁ g₁ u₁ v₁)) := by
  have h1 : ∀ {a₁ a₂ : K.Hom₁ Y₁ Z₁} {b₁ b₂ : K.Hom₁ X₁ Y₁}
      {c₁ c₂ : K.Hom₁ Y₂ Z₂} {d₁ d₂ : K.Hom₁ X₂ Y₂}
      (p : K.Hom₂ a₁ a₂) (q : K.Hom₂ b₁ b₂) (r : K.Hom₂ c₁ c₂) (s : K.Hom₂ d₁ d₂),
      K.vcomp (K.eqToHom₂ (by
          show K.comp₁ (K.comp₁ a₂ K.fst) (K.prod₁ b₂ d₂) = K.comp₁ (K.comp₁ a₂ b₂) K.fst
          rw [K.comp₁_assoc, TwoCatWithProd.prod₁, K.fst_pair, ← K.comp₁_assoc]))
        (K.hcomp (K.hcomp p (K.id₂ K.fst)) (K.prod₂ q s)) =
      K.vcomp (K.hcomp (K.hcomp p q) (K.id₂ K.fst))
        (K.eqToHom₂ (by
          show K.comp₁ (K.comp₁ a₁ K.fst) (K.prod₁ b₁ d₁) = K.comp₁ (K.comp₁ a₁ b₁) K.fst
          rw [K.comp₁_assoc, TwoCatWithProd.prod₁, K.fst_pair, ← K.comp₁_assoc])) := by
    intro a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ p q r s
    have hFst₂ : K.comp₁ K.fst (K.prod₁ b₂ d₂) = K.comp₁ b₂ K.fst := K.fst_pair _ _
    have hFst₁ : K.comp₁ K.fst (K.prod₁ b₁ d₁) = K.comp₁ b₁ K.fst := K.fst_pair _ _
    have hA' := (vcomp_eqToHom₂_left_iff K _ _ _).mp (hcomp_assoc_eq' K p (K.id₂ K.fst) (K.prod₂ q s))
    have hF' : K.vcomp (K.eqToHom₂ hFst₂) (K.hcomp (K.id₂ K.fst) (K.prod₂ q s)) =
        K.vcomp (K.hcomp q (K.id₂ K.fst)) (K.eqToHom₂ hFst₁) :=
      K.fst_pair₂_eq (K.hcomp q (K.id₂ K.fst)) (K.hcomp s (K.id₂ K.snd))
    have hF'' := (vcomp_eqToHom₂_left_iff K _ _ _).mp hF'
    have hB' := (vcomp_eqToHom₂_left_iff K _ _ _).mp
      (hcomp_assoc_eq_symm K p q (K.id₂ (@TwoCatWithProd.fst K X₁ X₂)))
    have hPF : K.hcomp p (K.hcomp (K.id₂ K.fst) (K.prod₂ q s)) =
        K.vcomp (K.eqToHom₂ (congrArg (K.comp₁ a₂) hFst₂.symm))
          (K.vcomp (K.hcomp p (K.hcomp q (K.id₂ K.fst)))
            (K.eqToHom₂ (congrArg (K.comp₁ a₁) hFst₁))) := by
      rw [hF'']
      calc
        K.hcomp p (K.vcomp (K.eqToHom₂ hFst₂.symm)
            (K.vcomp (K.hcomp q (K.id₂ K.fst)) (K.eqToHom₂ hFst₁)))
            = K.vcomp (K.hcomp (K.id₂ a₂) (K.eqToHom₂ hFst₂.symm))
                (K.hcomp p (K.vcomp (K.hcomp q (K.id₂ K.fst)) (K.eqToHom₂ hFst₁))) := by
                  rw [K.interchange, K.id_vcomp]
        _ = K.vcomp (K.eqToHom₂ (congrArg (K.comp₁ a₂) hFst₂.symm))
              (K.vcomp (K.hcomp p (K.hcomp q (K.id₂ K.fst)))
                (K.hcomp (K.id₂ a₁) (K.eqToHom₂ hFst₁))) := by
                  rw [hcomp_eqToHom₂_right, K.interchange, K.vcomp_id]
        _ = K.vcomp (K.eqToHom₂ (congrArg (K.comp₁ a₂) hFst₂.symm))
              (K.vcomp (K.hcomp p (K.hcomp q (K.id₂ K.fst)))
                (K.eqToHom₂ (congrArg (K.comp₁ a₁) hFst₁))) := by
                  rw [hcomp_eqToHom₂_right]
    rw [hA', hPF, hB']
    simp only [K.vcomp_assoc, eqToHom₂_trans_vcomp, eqToHom₂_trans]
    rw [eqToHom₂_rfl, K.id_vcomp]
  have h2 : ∀ {a₁ a₂ : K.Hom₁ Y₁ Z₁} {b₁ b₂ : K.Hom₁ X₁ Y₁}
      {c₁ c₂ : K.Hom₁ Y₂ Z₂} {d₁ d₂ : K.Hom₁ X₂ Y₂}
      (p : K.Hom₂ a₁ a₂) (q : K.Hom₂ b₁ b₂) (r : K.Hom₂ c₁ c₂) (s : K.Hom₂ d₁ d₂),
      K.vcomp (K.eqToHom₂ (by
          show K.comp₁ (K.comp₁ c₂ K.snd) (K.prod₁ b₂ d₂) = K.comp₁ (K.comp₁ c₂ d₂) K.snd
          rw [K.comp₁_assoc, TwoCatWithProd.prod₁, K.snd_pair, ← K.comp₁_assoc]))
        (K.hcomp (K.hcomp r (K.id₂ K.snd)) (K.prod₂ q s)) =
      K.vcomp (K.hcomp (K.hcomp r s) (K.id₂ K.snd))
        (K.eqToHom₂ (by
          show K.comp₁ (K.comp₁ c₁ K.snd) (K.prod₁ b₁ d₁) = K.comp₁ (K.comp₁ c₁ d₁) K.snd
          rw [K.comp₁_assoc, TwoCatWithProd.prod₁, K.snd_pair, ← K.comp₁_assoc])) := by
    intro a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ p q r s
    have hSnd₂ : K.comp₁ K.snd (K.prod₁ b₂ d₂) = K.comp₁ d₂ K.snd := K.snd_pair _ _
    have hSnd₁ : K.comp₁ K.snd (K.prod₁ b₁ d₁) = K.comp₁ d₁ K.snd := K.snd_pair _ _
    have hA' := (vcomp_eqToHom₂_left_iff K _ _ _).mp (hcomp_assoc_eq' K r (K.id₂ K.snd) (K.prod₂ q s))
    have hS' : K.vcomp (K.eqToHom₂ hSnd₂) (K.hcomp (K.id₂ K.snd) (K.prod₂ q s)) =
        K.vcomp (K.hcomp s (K.id₂ K.snd)) (K.eqToHom₂ hSnd₁) :=
      K.snd_pair₂_eq (K.hcomp q (K.id₂ K.fst)) (K.hcomp s (K.id₂ K.snd))
    have hS'' := (vcomp_eqToHom₂_left_iff K _ _ _).mp hS'
    have hB' := (vcomp_eqToHom₂_left_iff K _ _ _).mp
      (hcomp_assoc_eq_symm K r s (K.id₂ (@TwoCatWithProd.snd K X₁ X₂)))
    have hRS : K.hcomp r (K.hcomp (K.id₂ K.snd) (K.prod₂ q s)) =
        K.vcomp (K.eqToHom₂ (congrArg (K.comp₁ c₂) hSnd₂.symm))
          (K.vcomp (K.hcomp r (K.hcomp s (K.id₂ K.snd)))
            (K.eqToHom₂ (congrArg (K.comp₁ c₁) hSnd₁))) := by
      rw [hS'']
      calc
        K.hcomp r (K.vcomp (K.eqToHom₂ hSnd₂.symm)
            (K.vcomp (K.hcomp s (K.id₂ K.snd)) (K.eqToHom₂ hSnd₁)))
            = K.vcomp (K.hcomp (K.id₂ c₂) (K.eqToHom₂ hSnd₂.symm))
                (K.hcomp r (K.vcomp (K.hcomp s (K.id₂ K.snd)) (K.eqToHom₂ hSnd₁))) := by
                  rw [K.interchange, K.id_vcomp]
        _ = K.vcomp (K.eqToHom₂ (congrArg (K.comp₁ c₂) hSnd₂.symm))
              (K.vcomp (K.hcomp r (K.hcomp s (K.id₂ K.snd)))
                (K.hcomp (K.id₂ c₁) (K.eqToHom₂ hSnd₁))) := by
                  rw [hcomp_eqToHom₂_right, K.interchange, K.vcomp_id]
        _ = K.vcomp (K.eqToHom₂ (congrArg (K.comp₁ c₂) hSnd₂.symm))
              (K.vcomp (K.hcomp r (K.hcomp s (K.id₂ K.snd)))
                (K.eqToHom₂ (congrArg (K.comp₁ c₁) hSnd₁))) := by
                  rw [hcomp_eqToHom₂_right]
    rw [hA', hRS, hB']
    simp only [K.vcomp_assoc, eqToHom₂_trans_vcomp, eqToHom₂_trans]
    rw [eqToHom₂_rfl, K.id_vcomp]
  have hPC2 : K.comp₁ (K.prod₁ f₂ u₂) (K.prod₁ g₂ v₂) =
      K.pair (K.comp₁ (K.comp₁ f₂ K.fst) (K.prod₁ g₂ v₂))
             (K.comp₁ (K.comp₁ u₂ K.snd) (K.prod₁ g₂ v₂)) :=
    pair_comp K (K.comp₁ f₂ K.fst) (K.comp₁ u₂ K.snd) (K.prod₁ g₂ v₂)
  have hPC1 : K.comp₁ (K.prod₁ f₁ u₁) (K.prod₁ g₁ v₁) =
      K.pair (K.comp₁ (K.comp₁ f₁ K.fst) (K.prod₁ g₁ v₁))
             (K.comp₁ (K.comp₁ u₁ K.snd) (K.prod₁ g₁ v₁)) :=
    pair_comp K (K.comp₁ f₁ K.fst) (K.comp₁ u₁ K.snd) (K.prod₁ g₁ v₁)
  have hp' : K.vcomp (K.eqToHom₂ hPC2)
      (K.hcomp (K.prod₂ α₁ β₁) (K.prod₂ α₂ β₂)) =
    K.vcomp (K.pair₂ (K.hcomp (K.hcomp α₁ (K.id₂ K.fst)) (K.prod₂ α₂ β₂))
                     (K.hcomp (K.hcomp β₁ (K.id₂ K.snd)) (K.prod₂ α₂ β₂)))
      (K.eqToHom₂ hPC1) :=
    K.pair₂_hcomp_right_eq (K.hcomp α₁ (K.id₂ K.fst)) (K.hcomp β₁ (K.id₂ K.snd)) (K.prod₂ α₂ β₂) hPC1 hPC2
  have hp'' := (vcomp_eqToHom₂_left_iff K _ _ _).mp hp'
  have hfst := h1 α₁ α₂ β₁ β₂
  have hsnd := h2 α₁ α₂ β₁ β₂
  have hF2 : K.comp₁ (K.comp₁ f₂ K.fst) (K.prod₁ g₂ v₂) = K.comp₁ (K.comp₁ f₂ g₂) K.fst := by
    rw [K.comp₁_assoc, TwoCatWithProd.prod₁, K.fst_pair, ← K.comp₁_assoc]
  have hS2 : K.comp₁ (K.comp₁ u₂ K.snd) (K.prod₁ g₂ v₂) = K.comp₁ (K.comp₁ u₂ v₂) K.snd := by
    rw [K.comp₁_assoc, TwoCatWithProd.prod₁, K.snd_pair, ← K.comp₁_assoc]
  have hF1 : K.comp₁ (K.comp₁ f₁ K.fst) (K.prod₁ g₁ v₁) = K.comp₁ (K.comp₁ f₁ g₁) K.fst := by
    rw [K.comp₁_assoc, TwoCatWithProd.prod₁, K.fst_pair, ← K.comp₁_assoc]
  have hS1 : K.comp₁ (K.comp₁ u₁ K.snd) (K.prod₁ g₁ v₁) = K.comp₁ (K.comp₁ u₁ v₁) K.snd := by
    rw [K.comp₁_assoc, TwoCatWithProd.prod₁, K.snd_pair, ← K.comp₁_assoc]
  have hPair2 : K.pair₂ (K.eqToHom₂ hF2) (K.eqToHom₂ hS2) =
      K.eqToHom₂ (by show K.pair _ _ = K.prod₁ _ _; rw [hF2, hS2]; rfl) :=
    pair₂_eqToHom₂ K hF2 hS2
  have hPair1 : K.pair₂ (K.eqToHom₂ hF1) (K.eqToHom₂ hS1) =
      K.eqToHom₂ (by show K.pair _ _ = K.prod₁ _ _; rw [hF1, hS1]; rfl) :=
    pair₂_eqToHom₂ K hF1 hS1
  rw [hp'', ← K.vcomp_assoc, eqToHom₂_trans]
  erw [← hPair2, ← K.vcomp_assoc, K.pair₂_vcomp]
  rw [hfst, hsnd, ← K.pair₂_vcomp]
  erw [K.vcomp_assoc, hPair1, eqToHom₂_trans]
  rfl

end TwoCatCalc

/-! ### Section 2: General Formal Theory of Strength (1a, 1b, 1c, 2) -/

/-- (1a) `idStrength A` satisfies both the unit and associativity strength axioms. -/
private theorem idStrength_isStrength (K : TwoCatWithProd) (A : PseudoMonoid K) :
    IsStrength A (K.id₁ A.carrier) (idStrength A) := by
  refine ⟨?_, ?_⟩
  · -- unit_law for idStrength
    unfold idStrength
    have hL' := (vcomp_eqToHom₂_left_iff K _ _ _).mp (hcomp_id_left_eq' K A.lunit)
    have hR' := (vcomp_eqToHom₂_left_iff K _ _ _).mp (hcomp_id_right_eq' K A.lunit)
    rw [hL', hR']
    simp only [hcomp_eqToHom₂_left, K.vcomp_assoc, eqToHom₂_trans_vcomp, eqToHom₂_trans]
    erw [eqToHom₂_trans, eqToHom₂_trans]
  · -- assoc_law for idStrength
    unfold idStrength
    have hIdProd : K.prod₁ (K.prod₁ (K.id₁ A.carrier) (K.id₁ A.carrier)) (K.id₁ A.carrier) =
        K.id₁ (K.prod (K.prod A.carrier A.carrier) A.carrier) := by
      rw [prod₁_id_id, prod₁_id_id]
    have hL' := (vcomp_eqToHom₂_left_iff K _ _ _).mp (hcomp_id_left_eq' K A.assoc)
    have hR' := (vcomp_eqToHom₂_left_iff K _ _ _).mp (hcomp_id_right_eq' K A.assoc)
    have hC' := (vcomp_eqToHom₂_left_iff K _ _ _).mp (hcomp_congr_right K A.assoc hIdProd)
    rw [hL', hC', hR']
    simp only [hcomp_eqToHom₂_left, K.vcomp_assoc, eqToHom₂_trans_vcomp, eqToHom₂_trans]
    erw [prod₂_eqToHom₂ K (rfl : K.id₁ A.carrier = K.id₁ A.carrier) _]
    simp only [hcomp_eqToHom₂_left, hcomp_eqToHom₂_right, eqToHom₂_trans_vcomp]

/-- (1b) Composition of two strong endocells is a strong endocell. -/
private theorem compStrength_isStrength (K : TwoCatWithProd) (A : PseudoMonoid K)
    (S T : StrongEndo A) :
    IsStrength A (K.comp₁ S.t T.t) (compStrength A S.τ T.τ) := by
  have hS_unit := S.isStrength.unit_law
  have hT_unit := T.isStrength.unit_law
  have hS_assoc := S.isStrength.assoc_law
  have hT_assoc := T.isStrength.assoc_law
  refine ⟨?_, ?_⟩
  · -- unit_law for compStrength A S.τ T.τ
    unfold compStrength
    -- Expand (compStrength * id₂ leftUnitIns) using hcomp_vcomp_id
    simp only [hcomp_vcomp_id, hcomp_eqToHom₂_left, K.vcomp_assoc, eqToHom₂_trans]
    -- Reassociate ((S.t ∘ T.t) * A.lunit) to S.t * (T.t * A.lunit)
    have h1 := hcomp_assoc_eq' K (K.id₂ S.t) (K.id₂ T.t) A.lunit
    rw [K.hcomp_id] at h1
    -- Reassociate ((S.t * T.τ) * leftUnitIns) to S.t * (T.τ * leftUnitIns)
    have h2 := hcomp_assoc_eq' K (K.id₂ S.t) T.τ (K.id₂ A.leftUnitIns)
    -- Reassociate ((S.τ * (1 × T.t)) * leftUnitIns) to S.τ * ((1 × T.t) ∘ leftUnitIns)
    have h3 := hcomp_assoc_eq' K S.τ (K.id₂ (K.prod₁ (K.id₁ A.carrier) T.t)) (K.id₂ A.leftUnitIns)
    rw [K.hcomp_id] at h3
    have hProdLeft : K.comp₁ (K.prod₁ (K.id₁ A.carrier) T.t) A.leftUnitIns =
        K.comp₁ A.leftUnitIns T.t := by
      simp only [TwoCatWithProd.prod₁, PseudoMonoid.leftUnitIns, pair_comp,
        K.comp₁_assoc, K.fst_pair, K.snd_pair, K.id_comp₁, K.comp₁_id,
        K.toTerm_uniq (K.comp₁ (K.toTerm A.carrier) T.t)]
    have h3c := hcomp_congr_right K S.τ hProdLeft
    have h4 := hcomp_assoc_eq_symm K S.τ (K.id₂ A.leftUnitIns) (K.id₂ T.t)
    rw [K.hcomp_id] at h4
    -- Rewrite (S.t * (A.lunit * T.t)) to ((S.t * A.lunit) * T.t)
    have h5 := hcomp_assoc_eq_symm K (K.id₂ S.t) A.lunit (K.id₂ T.t)
    -- Rewrite ((A.lunit * S.t) * T.t) to (A.lunit * (S.t ∘ T.t))
    have h6 := hcomp_assoc_eq' K A.lunit (K.id₂ S.t) (K.id₂ T.t)
    rw [K.hcomp_id] at h6
    -- Clean pasting via vcomp_eqToHom₂_left_iff + hT_unit + hS_unit
    have h1' := (vcomp_eqToHom₂_left_iff K _ _ _).mp h1
    have h2' := (vcomp_eqToHom₂_left_iff K _ _ _).mp h2
    have h3' := (vcomp_eqToHom₂_left_iff K _ _ _).mp h3
    have h3c' := (vcomp_eqToHom₂_left_iff K _ _ _).mp h3c
    have h4' := (vcomp_eqToHom₂_left_iff K _ _ _).mp h4
    have h5' := (vcomp_eqToHom₂_left_iff K _ _ _).mp h5
    have h6' := (vcomp_eqToHom₂_left_iff K _ _ _).mp h6
    have hEndT : K.comp₁ (K.comp₁ S.t (K.comp₁ A.mul (K.prod₁ (K.id₁ A.carrier) T.t))) A.leftUnitIns =
        K.comp₁ S.t (K.comp₁ (K.comp₁ A.mul A.leftUnitIns) T.t) := by
      simp only [PseudoMonoid.leftUnitIns, TwoCatWithProd.prod₁, pair_comp,
        K.comp₁_assoc, K.fst_pair, K.snd_pair, K.id_comp₁, K.comp₁_id,
        K.toTerm_uniq (K.comp₁ (K.toTerm A.carrier) T.t)]
    have hT_wire := congrArg (fun x => K.vcomp (K.hcomp (K.id₂ S.t) x)
      (K.eqToHom₂ (by
        show K.comp₁ (K.comp₁ S.t (K.comp₁ A.mul (K.prod₁ (K.id₁ A.carrier) T.t))) A.leftUnitIns =
          K.comp₁ S.t (K.comp₁ A.mul (K.pair (K.comp₁ A.unit (K.toTerm A.carrier)) T.t))
        simp only [PseudoMonoid.leftUnitIns, TwoCatWithProd.prod₁, pair_comp,
          K.comp₁_assoc, K.fst_pair, K.snd_pair, K.id_comp₁, K.comp₁_id]))) hT_unit
    simp only [hcomp_id_vcomp, hcomp_eqToHom₂_right, K.vcomp_assoc, eqToHom₂_trans] at hT_wire
    erw [hcomp_eqToHom₂_right] at hT_wire
    have hS_wire := congrArg (fun x => K.vcomp (K.hcomp x (K.id₂ T.t))
      (K.eqToHom₂ (by
        show K.comp₁ A.mul (K.pair (K.comp₁ A.unit (K.toTerm A.carrier)) (K.comp₁ S.t T.t)) =
          K.comp₁ (K.comp₁ A.mul (K.pair (K.comp₁ A.unit (K.toTerm A.carrier)) S.t)) T.t
        simp only [pair_comp, K.comp₁_assoc, K.toTerm_uniq (K.comp₁ (K.toTerm A.carrier) T.t)]))) hS_unit
    simp only [hcomp_vcomp_id, hcomp_eqToHom₂_left, K.vcomp_assoc, eqToHom₂_trans] at hS_wire
    erw [hcomp_eqToHom₂_left] at hS_wire
    -- Assemble step by step
    have hStepA :
        K.vcomp (K.eqToHom₂ (K.comp₁_id (K.comp₁ S.t T.t)))
          (K.vcomp (K.hcomp (K.id₂ (K.comp₁ S.t T.t)) A.lunit)
            (K.vcomp (K.eqToHom₂ (by simp only [PseudoMonoid.leftUnitIns, K.comp₁_assoc]))
              (K.hcomp (K.hcomp (K.id₂ S.t) T.τ) (K.id₂ A.leftUnitIns)))) =
        K.vcomp (K.eqToHom₂ (by rw [K.id_comp₁]))
          (K.vcomp (K.hcomp (K.id₂ S.t) (K.hcomp A.lunit (K.id₂ T.t)))
            (K.eqToHom₂ hEndT)) := by
      rw [h1', h2']
      simp only [K.vcomp_assoc, eqToHom₂_trans_vcomp]
      erw [hT_wire]
    have hStepB :
        K.vcomp (K.eqToHom₂ hEndT)
          (K.vcomp (K.eqToHom₂ (by simp only [K.comp₁_assoc]))
            (K.hcomp (K.hcomp S.τ (K.id₂ (K.prod₁ (K.id₁ A.carrier) T.t))) (K.id₂ A.leftUnitIns))) =
        K.vcomp (K.eqToHom₂ (by simp only [K.comp₁_assoc]))
          (K.vcomp (K.hcomp (K.hcomp S.τ (K.id₂ A.leftUnitIns)) (K.id₂ T.t))
            (K.eqToHom₂ (by
              show K.comp₁ (K.comp₁ (K.comp₁ A.mul (K.prod₁ (K.id₁ A.carrier) S.t)) (K.prod₁ (K.id₁ A.carrier) T.t)) A.leftUnitIns =
                K.comp₁ (K.comp₁ (K.comp₁ A.mul (K.prod₁ (K.id₁ A.carrier) S.t)) A.leftUnitIns) T.t
              rw [K.comp₁_assoc, hProdLeft, ← K.comp₁_assoc]))) := by
      rw [h3', h3c', h4']
      simp only [K.vcomp_assoc, eqToHom₂_trans_vcomp, eqToHom₂_trans]
    erw [eqToHom₂_trans_vcomp]
    have hTail : K.comp₁ A.mul (K.pair (K.comp₁ A.unit (K.toTerm A.carrier)) (K.comp₁ S.t T.t)) =
        K.comp₁ (K.comp₁ (K.comp₁ A.mul (K.prod₁ (K.id₁ A.carrier) S.t)) (K.prod₁ (K.id₁ A.carrier) T.t)) A.leftUnitIns := by
      simp only [PseudoMonoid.leftUnitIns, TwoCatWithProd.prod₁, pair_comp,
        K.comp₁_assoc, K.fst_pair, K.snd_pair, K.id_comp₁, K.comp₁_id]
    calc
      K.vcomp (K.eqToHom₂ (K.comp₁_id (K.comp₁ S.t T.t)))
          (K.vcomp (K.hcomp (K.id₂ (K.comp₁ S.t T.t)) A.lunit)
            (K.vcomp (K.eqToHom₂ (by simp only [PseudoMonoid.leftUnitIns, K.comp₁_assoc]))
              (K.vcomp (K.hcomp (K.hcomp (K.id₂ S.t) T.τ) (K.id₂ A.leftUnitIns))
                (K.vcomp (K.eqToHom₂ (by simp only [K.comp₁_assoc]))
                  (K.vcomp (K.hcomp (K.hcomp S.τ (K.id₂ (K.prod₁ (K.id₁ A.carrier) T.t))) (K.id₂ A.leftUnitIns))
                    (K.eqToHom₂ hTail))))))
          = K.vcomp
              (K.vcomp (K.eqToHom₂ (K.comp₁_id (K.comp₁ S.t T.t)))
                (K.vcomp (K.hcomp (K.id₂ (K.comp₁ S.t T.t)) A.lunit)
                  (K.vcomp (K.eqToHom₂ (by simp only [PseudoMonoid.leftUnitIns, K.comp₁_assoc]))
                    (K.hcomp (K.hcomp (K.id₂ S.t) T.τ) (K.id₂ A.leftUnitIns)))))
              (K.vcomp (K.eqToHom₂ (by simp only [K.comp₁_assoc]))
                (K.vcomp (K.hcomp (K.hcomp S.τ (K.id₂ (K.prod₁ (K.id₁ A.carrier) T.t))) (K.id₂ A.leftUnitIns))
                  (K.eqToHom₂ hTail))) := by simp only [K.vcomp_assoc]
      _ = K.vcomp (K.eqToHom₂ (by rw [K.id_comp₁]))
            (K.vcomp (K.hcomp (K.id₂ S.t) (K.hcomp A.lunit (K.id₂ T.t)))
              (K.vcomp
                (K.vcomp (K.eqToHom₂ hEndT)
                  (K.vcomp (K.eqToHom₂ (by simp only [K.comp₁_assoc]))
                    (K.hcomp (K.hcomp S.τ (K.id₂ (K.prod₁ (K.id₁ A.carrier) T.t))) (K.id₂ A.leftUnitIns))))
                (K.eqToHom₂ hTail))) := by
                  rw [hStepA]; simp only [K.vcomp_assoc]
      _ = K.vcomp (K.eqToHom₂ (by rw [K.id_comp₁]))
            (K.vcomp (K.hcomp (K.id₂ S.t) (K.hcomp A.lunit (K.id₂ T.t)))
              (K.vcomp (K.eqToHom₂ (by simp only [PseudoMonoid.leftUnitIns, K.comp₁_assoc]))
                (K.vcomp (K.hcomp (K.hcomp S.τ (K.id₂ A.leftUnitIns)) (K.id₂ T.t))
                  (K.eqToHom₂ (by
                    show K.comp₁ A.mul (K.pair (K.comp₁ A.unit (K.toTerm A.carrier)) (K.comp₁ S.t T.t)) =
                      K.comp₁ (K.comp₁ (K.comp₁ A.mul (K.prod₁ (K.id₁ A.carrier) S.t)) A.leftUnitIns) T.t
                    simp only [PseudoMonoid.leftUnitIns, TwoCatWithProd.prod₁, pair_comp,
                      K.comp₁_assoc, K.fst_pair, K.snd_pair, K.id_comp₁, K.comp₁_id,
                      K.toTerm_uniq (K.comp₁ (K.toTerm A.carrier) T.t)]))))) := by
                    erw [hStepB, K.vcomp_assoc, K.vcomp_assoc, eqToHom₂_trans]; rfl
      _ = K.vcomp (K.eqToHom₂ (K.id_comp₁ (K.comp₁ S.t T.t)))
            (K.vcomp (K.hcomp A.lunit (K.id₂ (K.comp₁ S.t T.t)))
              (K.eqToHom₂ (by
                show K.comp₁ A.mul (K.pair (K.comp₁ A.unit (K.toTerm A.carrier)) (K.comp₁ S.t T.t)) =
                  K.comp₁ (K.comp₁ A.mul (K.pair (K.comp₁ A.unit (K.toTerm A.carrier)) (K.id₁ A.carrier))) (K.comp₁ S.t T.t)
                simp only [pair_comp, K.comp₁_assoc, K.id_comp₁,
                  K.toTerm_uniq (K.comp₁ (K.toTerm A.carrier) (K.comp₁ S.t T.t))]))) := by
              rw [h5']
              simp only [K.vcomp_assoc, eqToHom₂_trans_vcomp]
              rw [hS_wire, h6']
              simp only [K.vcomp_assoc, eqToHom₂_trans_vcomp, eqToHom₂_trans]
  · -- assoc_law for compStrength A S.τ T.τ
    unfold compStrength
    -- Shorthands for the 1-cells appearing in the associativity pasting diagram
    let mul := A.mul
    let idA := K.id₁ A.carrier
    let assocP := K.assocProd A.carrier A.carrier A.carrier
    let idMulAssoc := K.comp₁ (K.prod₁ idA mul) assocP
    let mulId := K.prod₁ mul idA
    let idIdT := K.prod₁ (K.prod₁ idA idA) T.t
    let idIdS := K.prod₁ (K.prod₁ idA idA) S.t
    let idIdST := K.prod₁ (K.prod₁ idA idA) (K.comp₁ S.t T.t)
    -- Key 1-cell equalities
    have hMulId_idT : K.comp₁ (K.prod₁ idA T.t) mulId = K.comp₁ mulId idIdT := by
      simp only [mulId, idIdT, idA, TwoCatWithProd.prod₁, pair_comp,
        K.comp₁_assoc, K.fst_pair, K.snd_pair, K.id_comp₁, K.pair_eta]
    have hIdIdST : idIdST = K.comp₁ idIdS idIdT := by
      simp only [idIdST, idIdS, idIdT, idA, prod₁_comp, K.id_comp₁]
    have hAssocIdT : K.comp₁ idMulAssoc idIdT =
        K.comp₁ (K.prod₁ idA (K.comp₁ mul (K.prod₁ idA T.t))) assocP := by
      simp only [idMulAssoc, idIdT, assocP, idA, TwoCatWithProd.prod₁, TwoCatWithProd.assocProd,
        pair_comp, K.comp₁_assoc, K.fst_pair, K.snd_pair, K.id_comp₁]
    have hProdST : K.comp₁ (K.prod₁ idA T.t) idMulAssoc =
        K.comp₁ (K.prod₁ idA (K.comp₁ T.t mul)) assocP := by
      simp only [idMulAssoc, assocP, idA, TwoCatWithProd.prod₁, TwoCatWithProd.assocProd,
        pair_comp, K.comp₁_assoc, K.fst_pair, K.snd_pair, K.id_comp₁]
    -- Step A: apply T.assoc_law inside `S.t * (...)` on the LHS
    have hAssoc1 := hcomp_assoc_eq' K (K.id₂ S.t) (K.id₂ T.t) A.assoc
    rw [K.hcomp_id] at hAssoc1
    have hAssoc2 := hcomp_assoc_eq' K (K.id₂ S.t) T.τ (K.id₂ mulId)
    have hStepA :
        K.vcomp (K.hcomp (K.id₂ (K.comp₁ S.t T.t)) A.assoc)
          (K.vcomp (K.eqToHom₂ (by simp only [K.comp₁_assoc]; rfl))
            (K.hcomp (K.hcomp (K.id₂ S.t) T.τ) (K.id₂ mulId))) =
        K.vcomp (K.eqToHom₂ (by rw [K.comp₁_assoc, K.comp₁_assoc]))
          (K.vcomp (K.hcomp (K.id₂ S.t) (K.hcomp T.τ (K.id₂ idMulAssoc)))
            (K.vcomp (K.eqToHom₂ (by simp only [mul, idA, idMulAssoc, assocP, TwoCatWithProd.prod₁, pair_comp, K.comp₁_assoc, K.fst_pair, K.snd_pair, K.id_comp₁]))
              (K.vcomp (K.hcomp (K.id₂ S.t)
                (K.hcomp (K.id₂ mul) (K.hcomp (K.prod₂ (K.id₂ idA) T.τ) (K.id₂ assocP))))
                (K.vcomp (K.eqToHom₂ (by simp only [mul, idA, idIdT, assocP, TwoCatWithProd.prod₁, TwoCatWithProd.assocProd, pair_comp, K.comp₁_assoc, K.fst_pair, K.snd_pair, K.id_comp₁]))
                  (K.vcomp (K.hcomp (K.id₂ S.t) (K.hcomp A.assoc (K.id₂ idIdT)))
                    (K.eqToHom₂ (by simp only [mul, mulId, idA, idIdT, TwoCatWithProd.prod₁, pair_comp, K.comp₁_assoc, K.fst_pair, K.snd_pair, K.id_comp₁, K.pair_eta]))))))) := by
      have hA1' := (vcomp_eqToHom₂_left_iff K _ _ _).mp hAssoc1
      have hA2' := (vcomp_eqToHom₂_left_iff K _ _ _).mp hAssoc2
      have hT_wire := congrArg (fun x => K.vcomp (K.hcomp (K.id₂ S.t) x)
        (K.eqToHom₂ (by
          show K.comp₁ (K.comp₁ S.t (K.comp₁ A.mul (K.prod₁ idA T.t))) mulId =
            K.comp₁ S.t (K.comp₁ A.mul (K.prod₁ A.mul T.t))
          simp only [mul, mulId, idA, TwoCatWithProd.prod₁, pair_comp, K.comp₁_assoc, K.fst_pair, K.snd_pair, K.id_comp₁]))) hT_assoc
      simp only [hcomp_id_vcomp, hcomp_eqToHom₂_right, K.vcomp_assoc] at hT_wire
      rw [hA1', hA2']
      simp only [K.vcomp_assoc, eqToHom₂_trans_vcomp]
      erw [eqToHom₂_trans] at hT_wire
      erw [hT_wire]
      simp only [eqToHom₂_trans_vcomp]
      erw [eqToHom₂_trans]
    -- Step B: combine `(S.t * (A.assoc * idIdT))` with `((S.τ * (1 × T.t)) * mulId)` and apply `S.assoc_law`
    have hB1 := hcomp_assoc_eq_symm K (K.id₂ S.t) A.assoc (K.id₂ idIdT)
    have hB2 := hcomp_assoc_eq' K S.τ (K.id₂ (K.prod₁ idA T.t)) (K.id₂ mulId)
    rw [K.hcomp_id] at hB2
    have hB2c := hcomp_congr_right K S.τ hMulId_idT
    have hB3 := hcomp_assoc_eq_symm K S.τ (K.id₂ mulId) (K.id₂ idIdT)
    rw [K.hcomp_id] at hB3
    have hStepB :
        K.vcomp (K.hcomp (K.id₂ S.t) (K.hcomp A.assoc (K.id₂ idIdT)))
          (K.vcomp (K.eqToHom₂ (by simp only [mul, mulId, idA, idIdT, TwoCatWithProd.prod₁, pair_comp, K.comp₁_assoc, K.fst_pair, K.snd_pair, K.id_comp₁, K.pair_eta]))
            (K.hcomp (K.hcomp S.τ (K.id₂ (K.prod₁ idA T.t))) (K.id₂ mulId))) =
        K.vcomp (K.eqToHom₂ (by simp only [mul, idA, idMulAssoc, idIdT, assocP, TwoCatWithProd.prod₁, TwoCatWithProd.assocProd, pair_comp, K.comp₁_assoc, K.fst_pair, K.snd_pair, K.id_comp₁]))
          (K.vcomp (K.hcomp (K.hcomp S.τ (K.id₂ idMulAssoc)) (K.id₂ idIdT))
            (K.vcomp (K.eqToHom₂ (by simp only [mul, idA, idMulAssoc, idIdT, assocP, TwoCatWithProd.prod₁, TwoCatWithProd.assocProd, pair_comp, K.comp₁_assoc, K.fst_pair, K.snd_pair, K.id_comp₁]))
              (K.vcomp (K.hcomp (K.hcomp (K.id₂ mul) (K.hcomp (K.prod₂ (K.id₂ idA) S.τ) (K.id₂ assocP))) (K.id₂ idIdT))
                (K.vcomp (K.eqToHom₂ (by simp only [mul, idA, idIdS, idIdT, assocP, TwoCatWithProd.prod₁, TwoCatWithProd.assocProd, pair_comp, K.comp₁_assoc, K.fst_pair, K.snd_pair, K.id_comp₁]))
                  (K.vcomp (K.hcomp (K.hcomp A.assoc (K.id₂ idIdS)) (K.id₂ idIdT))
                    (K.eqToHom₂ (by simp only [mul, mulId, idA, idIdS, idIdT, TwoCatWithProd.prod₁, pair_comp, K.comp₁_assoc, K.fst_pair, K.snd_pair, K.id_comp₁, K.pair_eta]))))))) := by
      have hB1' := (vcomp_eqToHom₂_left_iff K _ _ _).mp hB1
      have hB2' := (vcomp_eqToHom₂_left_iff K _ _ _).mp hB2
      have hB2c' := (vcomp_eqToHom₂_left_iff K _ _ _).mp hB2c
      have hB3' := (vcomp_eqToHom₂_left_iff K _ _ _).mp hB3
      have hS_wire := congrArg (fun x => K.vcomp (K.hcomp x (K.id₂ idIdT))
        (K.eqToHom₂ (by
          show K.comp₁ (K.comp₁ (K.comp₁ A.mul (K.prod₁ idA S.t)) (K.prod₁ idA T.t)) mulId =
            K.comp₁ (K.comp₁ A.mul (K.prod₁ A.mul S.t)) idIdT
          simp only [mul, mulId, idA, idIdT, TwoCatWithProd.prod₁, pair_comp, K.comp₁_assoc, K.fst_pair, K.snd_pair, K.id_comp₁, K.pair_eta]))) hS_assoc
      simp only [hcomp_vcomp_id, hcomp_eqToHom₂_left, K.vcomp_assoc, eqToHom₂_trans] at hS_wire
      rw [hB1', hB2', hB2c', hB3']
      simp only [K.vcomp_assoc, eqToHom₂_trans_vcomp, eqToHom₂_trans]
      rw [hS_wire]
      simp only [eqToHom₂_trans_vcomp]
      rfl
    -- Step C (Interchange!): slide `(S.t * (mul * ((1 × T.τ) * assocP)))` past `((S.τ * idMulAssoc) * idIdT)`
    have hC_interchange :
        K.vcomp (K.hcomp (K.id₂ S.t) (K.hcomp (K.id₂ mul) (K.hcomp (K.prod₂ (K.id₂ idA) T.τ) (K.id₂ assocP))))
          (K.vcomp (K.eqToHom₂ (by
              simp only [mul, idA, idMulAssoc, idIdT, assocP, TwoCatWithProd.prod₁,
                TwoCatWithProd.assocProd, pair_comp, K.comp₁_assoc, K.fst_pair, K.snd_pair, K.id_comp₁]))
            (K.hcomp (K.hcomp S.τ (K.id₂ idMulAssoc)) (K.id₂ idIdT))) =
        K.vcomp (K.eqToHom₂ (by
            simp only [mul, idA, idMulAssoc, assocP, TwoCatWithProd.prod₁,
              pair_comp, K.comp₁_assoc, K.fst_pair, K.snd_pair, K.id_comp₁]))
          (K.vcomp (K.hcomp (K.hcomp S.τ (K.id₂ (K.prod₁ idA T.t))) (K.id₂ idMulAssoc))
            (K.vcomp (K.eqToHom₂ (by
                simp only [mul, idA, idMulAssoc, TwoCatWithProd.prod₁, pair_comp,
                  K.comp₁_assoc, K.fst_pair, K.snd_pair, K.id_comp₁]))
              (K.vcomp (K.hcomp (K.id₂ mul) (K.hcomp (K.prod₂ (K.id₂ idA) (K.hcomp (K.id₂ S.t) T.τ)) (K.id₂ assocP)))
                (K.eqToHom₂ (by
                  simp only [mul, idA, idMulAssoc, idIdT, assocP, TwoCatWithProd.prod₁,
                    TwoCatWithProd.assocProd, pair_comp, K.comp₁_assoc, K.fst_pair, K.snd_pair, K.id_comp₁]))))) := by
      let θ := K.hcomp (K.prod₂ (K.id₂ idA) T.τ) (K.id₂ assocP)
      -- Left term: S.t * (mul * θ) = (S.t ∘ mul) * θ
      have hL1 := hcomp_assoc_eq_symm K (K.id₂ S.t) (K.id₂ mul) θ
      rw [K.hcomp_id] at hL1
      -- Right term: (S.τ * idMulAssoc) * idIdT = S.τ * (idMulAssoc ∘ idIdT) = S.τ * (dom θ)
      have hR1 := hcomp_assoc_eq' K S.τ (K.id₂ idMulAssoc) (K.id₂ idIdT)
      rw [K.hcomp_id] at hR1
      have hR1c := hcomp_congr_right K S.τ hAssocIdT
      -- Interchange: ((S.t ∘ mul) * θ) ∘ (S.τ * (dom θ)) = (S.τ * (cod θ)) ∘ ((mul ∘ (1 × S.t)) * θ)
      have hSwap :
          K.vcomp (K.hcomp (K.id₂ (K.comp₁ S.t mul)) θ)
            (K.hcomp S.τ (K.id₂ (K.comp₁ (K.prod₁ idA (K.comp₁ mul (K.prod₁ idA T.t))) assocP))) =
          K.vcomp (K.hcomp S.τ (K.id₂ (K.comp₁ (K.prod₁ idA (K.comp₁ T.t mul)) assocP)))
            (K.hcomp (K.id₂ (K.comp₁ mul (K.prod₁ idA S.t))) θ) := by
        rw [K.interchange, K.interchange, K.id_vcomp, K.vcomp_id, K.vcomp_id, K.id_vcomp]
      -- Re-expand `S.τ * (cod θ)` to `(S.τ * (1 × T.t)) * idMulAssoc`
      have hTop1 := hcomp_congr_right K S.τ hProdST.symm
      have hTop2 := hcomp_assoc_eq_symm K S.τ (K.id₂ (K.prod₁ idA T.t)) (K.id₂ idMulAssoc)
      rw [K.hcomp_id] at hTop2
      -- Re-expand `(mul ∘ (1 × S.t)) * θ` to `mul * ((1 × (S.t * T.τ)) * assocP)`
      have hBot1 := hcomp_assoc_eq' K (K.id₂ mul) (K.id₂ (K.prod₁ idA S.t)) θ
      rw [K.hcomp_id] at hBot1
      have hBot2 := hcomp_assoc_eq_symm K (K.id₂ (K.prod₁ idA S.t)) (K.prod₂ (K.id₂ idA) T.τ) (K.id₂ assocP)
      have hBot3 := prod₂_hcomp_eq K (K.id₂ idA) (K.id₂ idA) (K.id₂ S.t) T.τ
      rw [prod₂_id] at hBot3
      have hBot3' :
          K.vcomp (K.eqToHom₂ (by
              show K.comp₁ (K.prod₁ idA S.t) (K.prod₁ idA (K.comp₁ T.t mul)) =
                K.prod₁ idA (K.comp₁ S.t (K.comp₁ T.t mul))
              rw [prod₁_comp, K.id_comp₁]))
            (K.hcomp (K.id₂ (K.prod₁ idA S.t)) (K.prod₂ (K.id₂ idA) T.τ)) =
          K.vcomp (K.prod₂ (K.id₂ idA) (K.hcomp (K.id₂ S.t) T.τ))
            (K.eqToHom₂ (by
              show K.comp₁ (K.prod₁ idA S.t) (K.prod₁ idA (K.comp₁ mul (K.prod₁ idA T.t))) =
                K.prod₁ idA (K.comp₁ S.t (K.comp₁ mul (K.prod₁ idA T.t)))
              rw [prod₁_comp, K.id_comp₁])) := by
        -- Use hBot3 and rewrite idA ∘ idA = idA via eqToHom₂
        have hid : K.comp₁ idA idA = idA := K.id_comp₁ idA
        have hIdH : K.hcomp (K.id₂ idA) (K.id₂ idA) = K.id₂ (K.comp₁ idA idA) := K.hcomp_id _ _
        rw [hIdH] at hBot3
        have hP : K.vcomp (K.eqToHom₂ (by rw [hid]))
            (K.prod₂ (K.id₂ (K.comp₁ idA idA)) (K.hcomp (K.id₂ S.t) T.τ)) =
          K.vcomp (K.prod₂ (K.id₂ idA) (K.hcomp (K.id₂ S.t) T.τ))
            (K.eqToHom₂ (by rw [hid])) := by
          generalize hgen : K.comp₁ idA idA = idA' at hid ⊢
          subst hid
          simp only [eqToHom₂_rfl, K.id_vcomp, K.vcomp_id]
        calc
          K.vcomp eq₂ (K.hcomp (K.id₂ (K.prod₁ idA S.t)) (K.prod₂ (K.id₂ idA) T.τ))
              = K.vcomp (K.eqToHom₂ (by rw [hid]))
                  (K.vcomp (K.eqToHom₂ (prod₁_comp K idA idA S.t (K.comp₁ T.t mul)))
                    (K.hcomp (K.id₂ (K.prod₁ idA S.t)) (K.prod₂ (K.id₂ idA) T.τ))) := by
                      rw [← K.vcomp_assoc, eqToHom₂_trans]
          _ = K.vcomp (K.eqToHom₂ (by rw [hid]))
                (K.vcomp (K.prod₂ (K.id₂ (K.comp₁ idA idA)) (K.hcomp (K.id₂ S.t) T.τ))
                  (K.eqToHom₂ (prod₁_comp K idA idA S.t (K.comp₁ mul (K.prod₁ idA T.t))))) := by rw [hBot3]
          _ = K.vcomp (K.prod₂ (K.id₂ idA) (K.hcomp (K.id₂ S.t) T.τ))
                (K.vcomp (K.eqToHom₂ (by rw [hid]))
                  (K.eqToHom₂ (prod₁_comp K idA idA S.t (K.comp₁ mul (K.prod₁ idA T.t))))) := by
                    rw [← K.vcomp_assoc, hP, K.vcomp_assoc]
          _ = K.vcomp (K.prod₂ (K.id₂ idA) (K.hcomp (K.id₂ S.t) T.τ)) eq₂ := by
                rw [eqToHom₂_trans]
      -- Put hBot1, hBot2, hBot3' together
      have hBot :
          K.vcomp (K.eqToHom₂ (K.comp₁_assoc mul (K.prod₁ idA S.t) _))
            (K.hcomp (K.id₂ (K.comp₁ mul (K.prod₁ idA S.t))) θ) =
          K.vcomp (K.eqToHom₂ (by simp only [idA, TwoCatWithProd.prod₁, pair_comp, K.comp₁_assoc, K.fst_pair, K.snd_pair, K.id_comp₁]))
            (K.vcomp (K.hcomp (K.id₂ mul)
              (K.hcomp (K.prod₂ (K.id₂ idA) (K.hcomp (K.id₂ S.t) T.τ)) (K.id₂ assocP)))
              (K.eqToHom₂ (by simp only [idA, TwoCatWithProd.prod₁, pair_comp, K.comp₁_assoc, K.fst_pair, K.snd_pair, K.id_comp₁]))) := by
        have hBot2' := (vcomp_eqToHom₂_left_iff K _ _ _).mp hBot2
        have hBot3'' := (vcomp_eqToHom₂_left_iff K _ _ _).mp hBot3'
        rw [hBot1, hBot2', hBot3'']
        simp only [hcomp_id_vcomp, hcomp_vcomp_id, hcomp_eqToHom₂_left, hcomp_eqToHom₂_right,
          K.vcomp_assoc, eqToHom₂_trans_vcomp, eqToHom₂_trans]
      -- Now assemble hC_interchange from hL1, hR1, hR1c, hSwap, hTop1, hTop2, hBot
      have hL1' := (vcomp_eqToHom₂_left_iff K _ _ _).mp hL1
      have hR1' := (vcomp_eqToHom₂_left_iff K _ _ _).mp hR1
      have hR1c' := (vcomp_eqToHom₂_left_iff K _ _ _).mp hR1c
      have hTop1' := (vcomp_eqToHom₂_left_iff K _ _ _).mp hTop1
      have hTop2' := (vcomp_eqToHom₂_left_iff K _ _ _).mp hTop2
      have hBot' := (vcomp_eqToHom₂_left_iff K _ _ _).mp hBot
      change K.vcomp (K.hcomp (K.id₂ S.t) (K.hcomp (K.id₂ mul) θ)) _ = _
      rw [hL1', hR1', hR1c']
      simp only [K.vcomp_assoc, eqToHom₂_trans_vcomp, eqToHom₂_rfl, K.id_vcomp]
      rw [← K.vcomp_assoc (K.hcomp (K.id₂ (K.comp₁ S.t mul)) θ), hSwap, hTop1', hTop2', hBot']
      simp only [K.vcomp_assoc, eqToHom₂_trans_vcomp, eqToHom₂_trans]
    -- Step D: convert `((mul * ((1 × S.τ) * assocP)) * idIdT)` into `mul * ((1 × (S.τ * (1 × T.t))) * assocP)`
    have hAssocNat : K.comp₁ assocP idIdT =
        K.comp₁ (K.prod₁ idA (K.prod₁ idA T.t)) assocP := by
      simp only [assocP, idIdT, idA, TwoCatWithProd.prod₁, TwoCatWithProd.assocProd,
        pair_comp, K.comp₁_assoc, K.fst_pair, K.snd_pair, K.id_comp₁]
    have hStepD :
        K.hcomp (K.hcomp (K.id₂ mul) (K.hcomp (K.prod₂ (K.id₂ idA) S.τ) (K.id₂ assocP))) (K.id₂ idIdT) =
        K.vcomp (K.eqToHom₂ (by simp only [K.comp₁_assoc, hAssocNat, idA, TwoCatWithProd.prod₁, pair_comp, K.fst_pair, K.snd_pair, K.id_comp₁]))
          (K.vcomp (K.hcomp (K.id₂ mul)
            (K.hcomp (K.prod₂ (K.id₂ idA) (K.hcomp S.τ (K.id₂ (K.prod₁ idA T.t)))) (K.id₂ assocP)))
            (K.eqToHom₂ (by simp only [K.comp₁_assoc, hAssocNat, idA, TwoCatWithProd.prod₁, pair_comp, K.fst_pair, K.snd_pair, K.id_comp₁]))) := by
      have hD1 := hcomp_assoc_eq' K (K.id₂ mul) (K.hcomp (K.prod₂ (K.id₂ idA) S.τ) (K.id₂ assocP)) (K.id₂ idIdT)
      have hD2 := hcomp_assoc_eq' K (K.prod₂ (K.id₂ idA) S.τ) (K.id₂ assocP) (K.id₂ idIdT)
      rw [K.hcomp_id] at hD2
      have hD2c := hcomp_congr_right K (K.prod₂ (K.id₂ idA) S.τ) hAssocNat
      have hD3 := hcomp_assoc_eq_symm K (K.prod₂ (K.id₂ idA) S.τ) (K.id₂ (K.prod₁ idA (K.prod₁ idA T.t))) (K.id₂ assocP)
      have hD4 := prod₂_hcomp_eq K (K.id₂ idA) (K.id₂ idA) S.τ (K.id₂ (K.prod₁ idA T.t))
      rw [prod₂_id] at hD4
      have hD4' :
          K.vcomp (K.eqToHom₂ (by
              show K.comp₁ (K.prod₁ idA (K.comp₁ S.t mul)) (K.prod₁ idA (K.prod₁ idA T.t)) =
                K.prod₁ idA (K.comp₁ (K.comp₁ S.t mul) (K.prod₁ idA T.t))
              rw [prod₁_comp, K.id_comp₁]))
            (K.hcomp (K.prod₂ (K.id₂ idA) S.τ) (K.id₂ (K.prod₁ idA (K.prod₁ idA T.t)))) =
          K.vcomp (K.prod₂ (K.id₂ idA) (K.hcomp S.τ (K.id₂ (K.prod₁ idA T.t))))
            (K.eqToHom₂ (by
              show K.comp₁ (K.prod₁ idA (K.comp₁ mul (K.prod₁ idA S.t))) (K.prod₁ idA (K.prod₁ idA T.t)) =
                K.prod₁ idA (K.comp₁ (K.comp₁ mul (K.prod₁ idA S.t)) (K.prod₁ idA T.t))
              rw [prod₁_comp, K.id_comp₁])) := by
        have hid : K.comp₁ idA idA = idA := K.id_comp₁ idA
        have hIdH : K.hcomp (K.id₂ idA) (K.id₂ idA) = K.id₂ (K.comp₁ idA idA) := K.hcomp_id _ _
        rw [hIdH] at hD4
        have hP : K.vcomp (K.eqToHom₂ (by rw [hid]))
            (K.prod₂ (K.id₂ (K.comp₁ idA idA)) (K.hcomp S.τ (K.id₂ (K.prod₁ idA T.t)))) =
          K.vcomp (K.prod₂ (K.id₂ idA) (K.hcomp S.τ (K.id₂ (K.prod₁ idA T.t))))
            (K.eqToHom₂ (by rw [hid])) := by
          generalize hgen : K.comp₁ idA idA = idA' at hid ⊢
          subst hid
          simp only [eqToHom₂_rfl, K.id_vcomp, K.vcomp_id]
        calc
          K.vcomp eq₂ (K.hcomp (K.prod₂ (K.id₂ idA) S.τ) (K.id₂ (K.prod₁ idA (K.prod₁ idA T.t))))
              = K.vcomp (K.eqToHom₂ (by rw [hid]))
                  (K.vcomp (K.eqToHom₂ (prod₁_comp K idA idA (K.comp₁ S.t mul) (K.prod₁ idA T.t)))
                    (K.hcomp (K.prod₂ (K.id₂ idA) S.τ) (K.id₂ (K.prod₁ idA (K.prod₁ idA T.t))))) := by
                      rw [← K.vcomp_assoc, eqToHom₂_trans]
          _ = K.vcomp (K.eqToHom₂ (by rw [hid]))
                (K.vcomp (K.prod₂ (K.id₂ (K.comp₁ idA idA)) (K.hcomp S.τ (K.id₂ (K.prod₁ idA T.t))))
                  (K.eqToHom₂ (prod₁_comp K idA idA (K.comp₁ mul (K.prod₁ idA S.t)) (K.prod₁ idA T.t)))) := by rw [hD4]
          _ = K.vcomp (K.prod₂ (K.id₂ idA) (K.hcomp S.τ (K.id₂ (K.prod₁ idA T.t))))
                (K.vcomp (K.eqToHom₂ (by rw [hid]))
                  (K.eqToHom₂ (prod₁_comp K idA idA (K.comp₁ mul (K.prod₁ idA S.t)) (K.prod₁ idA T.t)))) := by
                    rw [← K.vcomp_assoc, hP, K.vcomp_assoc]
          _ = K.vcomp (K.prod₂ (K.id₂ idA) (K.hcomp S.τ (K.id₂ (K.prod₁ idA T.t)))) eq₂ := by
                rw [eqToHom₂_trans]
      -- Inner chain: ((1 × S.τ) * assocP) * idIdT = eqToHom₂ ∘ ((1 × (S.τ * (1 × T.t))) * assocP) ∘ eqToHom₂
      have hInner :
          K.hcomp (K.hcomp (K.prod₂ (K.id₂ idA) S.τ) (K.id₂ assocP)) (K.id₂ idIdT) =
          K.vcomp (K.eqToHom₂ (by simp only [K.comp₁_assoc, hAssocNat, idA, TwoCatWithProd.prod₁, pair_comp, K.fst_pair, K.snd_pair, K.id_comp₁]))
            (K.vcomp (K.hcomp (K.prod₂ (K.id₂ idA) (K.hcomp S.τ (K.id₂ (K.prod₁ idA T.t)))) (K.id₂ assocP))
              (K.eqToHom₂ (by simp only [K.comp₁_assoc, hAssocNat, idA, TwoCatWithProd.prod₁, pair_comp, K.fst_pair, K.snd_pair, K.id_comp₁]))) := by
        have hD2' := (vcomp_eqToHom₂_left_iff K _ _ _).mp hD2
        have hD2c' := (vcomp_eqToHom₂_left_iff K _ _ _).mp hD2c
        have hD3' := (vcomp_eqToHom₂_left_iff K _ _ _).mp hD3
        have hD4'' := (vcomp_eqToHom₂_left_iff K _ _ _).mp hD4'
        rw [hD2', hD2c', ← K.hcomp_id (K.prod₁ idA (K.prod₁ idA T.t)) assocP, hD3', hD4'']
        simp only [hcomp_vcomp_id, hcomp_eqToHom₂_left, K.vcomp_assoc, eqToHom₂_trans_vcomp, eqToHom₂_trans]
      have hD1' := (vcomp_eqToHom₂_left_iff K _ _ _).mp hD1
      rw [hD1', hInner]
      simp only [hcomp_id_vcomp, hcomp_eqToHom₂_right, K.vcomp_assoc, eqToHom₂_trans_vcomp, eqToHom₂_trans]
    -- Step E: convert `((A.assoc * idIdS) * idIdT)` into `A.assoc * idIdST`
    have hStepE :
        K.hcomp (K.hcomp A.assoc (K.id₂ idIdS)) (K.id₂ idIdT) =
        K.vcomp (K.eqToHom₂ (by simp only [hIdIdST, K.comp₁_assoc]))
          (K.vcomp (K.hcomp A.assoc (K.id₂ idIdST))
            (K.eqToHom₂ (by simp only [hIdIdST, K.comp₁_assoc]))) := by
      have hE1 := hcomp_assoc_eq' K A.assoc (K.id₂ idIdS) (K.id₂ idIdT)
      rw [K.hcomp_id] at hE1
      have hE2 := hcomp_congr_right K A.assoc hIdIdST.symm
      have hE3 := congrArg (K.vcomp (K.eqToHom₂ (K.comp₁_assoc _ idIdS idIdT).symm)) hE1
      rw [← K.vcomp_assoc, eqToHom₂_trans, eqToHom₂_rfl, K.id_vcomp] at hE3
      rw [hE3]
      calc
        K.vcomp (K.eqToHom₂ (K.comp₁_assoc _ idIdS idIdT).symm)
            (K.vcomp (K.hcomp A.assoc (K.id₂ (K.comp₁ idIdS idIdT))) (K.eqToHom₂ (K.comp₁_assoc _ idIdS idIdT)))
            = K.vcomp (K.eqToHom₂ (K.comp₁_assoc _ idIdS idIdT).symm)
                (K.vcomp (K.eqToHom₂ (by rw [hIdIdST]))
                  (K.vcomp (K.eqToHom₂ (by rw [← hIdIdST]))
                    (K.vcomp (K.hcomp A.assoc (K.id₂ (K.comp₁ idIdS idIdT)))
                      (K.eqToHom₂ (K.comp₁_assoc _ idIdS idIdT))))) :=
                    congrArg (K.vcomp _) (by rw [← K.vcomp_assoc, eqToHom₂_trans, eqToHom₂_rfl, K.id_vcomp])
        _ = K.vcomp (K.eqToHom₂ (K.comp₁_assoc _ idIdS idIdT).symm)
              (K.vcomp (K.eqToHom₂ (by rw [hIdIdST]))
                (K.vcomp (K.hcomp A.assoc (K.id₂ idIdST))
                  (K.vcomp (K.eqToHom₂ (by rw [← hIdIdST]))
                    (K.eqToHom₂ (K.comp₁_assoc _ idIdS idIdT))))) :=
                  congrArg (K.vcomp _) (congrArg (K.vcomp _) (by rw [← K.vcomp_assoc, hE2, K.vcomp_assoc]))
        _ = _ := by
                  simp only [eqToHom₂_trans_vcomp, eqToHom₂_trans]
    -- Step F: reassociate `S.t * (T.τ * idMulAssoc)` to `(S.t * T.τ) * idMulAssoc`
    have hStepF := hcomp_assoc_eq_symm K (K.id₂ S.t) T.τ (K.id₂ idMulAssoc)
    -- Expand both LHS and RHS into normal form
    have hPsplit : ∀ {f₁ f₂ f₃ : K.Hom₁ (K.prod A.carrier A.carrier) A.carrier}
        (β : K.Hom₂ f₂ f₃) (α : K.Hom₂ f₁ f₂),
        K.prod₂ (K.id₂ (K.id₁ A.carrier)) (K.vcomp β α) =
          K.vcomp (K.prod₂ (K.id₂ (K.id₁ A.carrier)) β) (K.prod₂ (K.id₂ (K.id₁ A.carrier)) α) := fun β α => by
      rw [prod₂_vcomp, K.vcomp_id]
    have hPeq : ∀ {f₁ f₂ : K.Hom₁ (K.prod A.carrier A.carrier) A.carrier} (h : f₁ = f₂),
        K.prod₂ (K.id₂ (K.id₁ A.carrier)) (K.eqToHom₂ h) = K.eqToHom₂ (by rw [h]) := fun h => by
      subst h; exact prod₂_id K _ _
    simp only [hPsplit, hPeq, hcomp_vcomp_id, hcomp_id_vcomp,
      hcomp_eqToHom₂_left, hcomp_eqToHom₂_right, K.vcomp_assoc, eqToHom₂_trans_vcomp,
      eqToHom₂_trans]
    -- Rewrite LHS
    calc
      K.vcomp (K.hcomp (K.id₂ (K.comp₁ S.t T.t)) A.assoc)
          (K.vcomp (K.eqToHom₂ (by simp only [K.comp₁_assoc]; rfl))
            (K.vcomp (K.hcomp (K.hcomp (K.id₂ S.t) T.τ) (K.id₂ mulId))
              (K.vcomp (K.eqToHom₂ (by simp only [K.comp₁_assoc]; rfl))
                (K.vcomp (K.hcomp (K.hcomp S.τ (K.id₂ (K.prod₁ idA T.t))) (K.id₂ mulId))
                  (K.eqToHom₂ (by simp only [mul, mulId, idA, TwoCatWithProd.prod₁, pair_comp, K.comp₁_assoc, K.fst_pair, K.snd_pair, K.id_comp₁]))))))
          = K.vcomp
              (K.vcomp (K.hcomp (K.id₂ (K.comp₁ S.t T.t)) A.assoc)
                (K.vcomp (K.eqToHom₂ (by simp only [K.comp₁_assoc]; rfl)) (K.hcomp (K.hcomp (K.id₂ S.t) T.τ) (K.id₂ mulId))))
              (K.vcomp (K.eqToHom₂ (by simp only [K.comp₁_assoc]; rfl))
                (K.vcomp (K.hcomp (K.hcomp S.τ (K.id₂ (K.prod₁ idA T.t))) (K.id₂ mulId))
                  (K.eqToHom₂ (by simp only [mul, mulId, idA, TwoCatWithProd.prod₁, pair_comp, K.comp₁_assoc, K.fst_pair, K.snd_pair, K.id_comp₁])))) := by simp only [K.vcomp_assoc]
      _ = K.vcomp (K.eqToHom₂ (by rw [K.comp₁_assoc, K.comp₁_assoc]))
            (K.vcomp (K.hcomp (K.id₂ S.t) (K.hcomp T.τ (K.id₂ idMulAssoc)))
              (K.vcomp (K.eqToHom₂ (by simp only [mul, idA, idMulAssoc, assocP, TwoCatWithProd.prod₁, pair_comp, K.comp₁_assoc, K.fst_pair, K.snd_pair, K.id_comp₁]))
                (K.vcomp (K.hcomp (K.id₂ S.t)
                  (K.hcomp (K.id₂ mul) (K.hcomp (K.prod₂ (K.id₂ idA) T.τ) (K.id₂ assocP))))
                  (K.vcomp (K.eqToHom₂ (by simp only [mul, idA, idIdT, assocP, TwoCatWithProd.prod₁, TwoCatWithProd.assocProd, pair_comp, K.comp₁_assoc, K.fst_pair, K.snd_pair, K.id_comp₁]))
                    (K.vcomp (K.vcomp (K.hcomp (K.id₂ S.t) (K.hcomp A.assoc (K.id₂ idIdT)))
                      (K.vcomp (K.eqToHom₂ (by simp only [mul, mulId, idA, idIdT, TwoCatWithProd.prod₁, pair_comp, K.comp₁_assoc, K.fst_pair, K.snd_pair, K.id_comp₁, K.pair_eta]))
                        (K.hcomp (K.hcomp S.τ (K.id₂ (K.prod₁ idA T.t))) (K.id₂ mulId))))
                      (K.eqToHom₂ (by simp only [mul, mulId, idA, TwoCatWithProd.prod₁, pair_comp, K.comp₁_assoc, K.fst_pair, K.snd_pair, K.id_comp₁]))))))) := by
                        rw [hStepA]; simp only [K.vcomp_assoc, eqToHom₂_trans_vcomp]
      _ = K.vcomp (K.eqToHom₂ (by simp only [mul, idA, idMulAssoc, assocP, TwoCatWithProd.prod₁, TwoCatWithProd.assocProd, pair_comp, K.comp₁_assoc, K.fst_pair, K.snd_pair, K.id_comp₁]))
            (K.vcomp (K.vcomp (K.eqToHom₂ (K.comp₁_assoc S.t (K.comp₁ T.t mul) idMulAssoc).symm)
                (K.hcomp (K.id₂ S.t) (K.hcomp T.τ (K.id₂ idMulAssoc))))
              (K.vcomp (K.eqToHom₂ (by simp only [mul, idA, idMulAssoc, assocP, TwoCatWithProd.prod₁, pair_comp, K.comp₁_assoc, K.fst_pair, K.snd_pair, K.id_comp₁]))
                (K.vcomp (K.vcomp (K.hcomp (K.id₂ S.t)
                    (K.hcomp (K.id₂ mul) (K.hcomp (K.prod₂ (K.id₂ idA) T.τ) (K.id₂ assocP))))
                  (K.vcomp (K.eqToHom₂ (by simp only [mul, idA, idMulAssoc, idIdT, assocP, TwoCatWithProd.prod₁, TwoCatWithProd.assocProd, pair_comp, K.comp₁_assoc, K.fst_pair, K.snd_pair, K.id_comp₁]))
                    (K.hcomp (K.hcomp S.τ (K.id₂ idMulAssoc)) (K.id₂ idIdT))))
                  (K.vcomp (K.eqToHom₂ (by simp only [mul, idA, idMulAssoc, idIdT, assocP, TwoCatWithProd.prod₁, TwoCatWithProd.assocProd, pair_comp, K.comp₁_assoc, K.fst_pair, K.snd_pair, K.id_comp₁]))
                    (K.vcomp (K.hcomp (K.hcomp (K.id₂ mul) (K.hcomp (K.prod₂ (K.id₂ idA) S.τ) (K.id₂ assocP))) (K.id₂ idIdT))
                      (K.vcomp (K.eqToHom₂ (by simp only [mul, idA, idIdS, idIdT, assocP, TwoCatWithProd.prod₁, TwoCatWithProd.assocProd, pair_comp, K.comp₁_assoc, K.fst_pair, K.snd_pair, K.id_comp₁]))
                        (K.vcomp (K.hcomp (K.hcomp A.assoc (K.id₂ idIdS)) (K.id₂ idIdT))
                          (K.eqToHom₂ (by simp only [idA, idIdS, idIdT, TwoCatWithProd.prod₁, pair_comp, K.comp₁_assoc, K.fst_pair, K.snd_pair, K.id_comp₁, K.pair_eta]))))))))) := by
                            rw [hStepB]
                            simp only [K.vcomp_assoc, eqToHom₂_trans_vcomp, eqToHom₂_trans]
      _ = _ := by
            rw [hStepF, hC_interchange, hStepD, hStepE]
            simp only [K.vcomp_assoc, eqToHom₂_trans_vcomp, eqToHom₂_trans]
            rfl

/-- (1c) Strong 2-cells are closed under identity and vertical composition. -/
private theorem strongCell₂_closure (K : TwoCatWithProd) (A : PseudoMonoid K)
    (S T U : StrongEndo A) :
    (∃ idS : StrongCell₂ S S, idS.cell = K.id₂ S.t) ∧
    (∀ (β : StrongCell₂ T U) (α : StrongCell₂ S T),
      ∃ γ : StrongCell₂ S U, γ.cell = K.vcomp β.cell α.cell) := by
  refine ⟨?_, ?_⟩
  · refine ⟨⟨K.id₂ S.t, ?_⟩, rfl⟩
    rw [K.hcomp_id, K.id_vcomp, prod₂_id, K.hcomp_id, K.vcomp_id]
  · intro β α
    refine ⟨⟨K.vcomp β.cell α.cell, ?_⟩, rfl⟩
    rw [hcomp_vcomp_id, K.vcomp_assoc, α.compat, ← K.vcomp_assoc, β.compat,
        K.vcomp_assoc, ← hcomp_id_vcomp, prod₂_vcomp, K.vcomp_id]

/-- (2) Formal characterization: strong monads are equivalent to monoids in strong endocells. -/
private def strongMonadEquivMonoidInStr (K : TwoCatWithProd) (A : PseudoMonoid K) :
    StrongMonad A ≃ MonoidInStr A where
  toFun M :=
    { S := ⟨M.t, M.τ, M.isStrength⟩
      eta := M.eta
      eta_strong := M.eta_compat
      mu := M.mu
      mu_strong := M.mu_compat
      left_unit := M.left_unit
      right_unit := M.right_unit
      assoc := M.assoc }
  invFun N :=
    { t := N.S.t
      eta := N.eta
      mu := N.mu
      left_unit := N.left_unit
      right_unit := N.right_unit
      assoc := N.assoc
      τ := N.S.τ
      isStrength := N.S.isStrength
      eta_compat := N.eta_strong
      mu_compat := N.mu_strong }
  left_inv M := by
    cases M with
    | mk m τ isS ec mc =>
      cases m
      rfl
  right_inv N := by
    cases N with
    | mk S eta es mu ms lu ru as =>
      cases S
      rfl

/-! ### Section 3: Concrete Non-Degenerate Positive & Contrast Witnesses in `SmallCat2` -/

private theorem smallNatTrans_ext {C D : SmallCat} {F G : SmallFunctor C D}
    {α β : SmallNatTrans F G} (h : ∀ X, α.app X = β.app X) : α = β := by
  cases α; cases β
  congr 1
  funext X
  exact h X

private theorem orbTauParam_isStrength (b : Bool) :
    IsStrength orbBoolMon (SmallCat2.id₁ orbBoolCat) (orbTauParam b) := by
  refine ⟨?_, ?_⟩
  · apply smallNatTrans_ext
    intro x
    cases x <;> cases b <;> rfl
  · apply smallNatTrans_ext
    intro X
    rcases X with ⟨⟨x₁, x₂⟩, x₃⟩
    cases x₁ <;> cases x₂ <;> cases x₃ <;> cases b <;> rfl

/-- (3a) Positive witness: identity monad with `orbTauParam false` is a `StrongMonad`. -/
private def orbIdStrongMonad : StrongMonad orbBoolMon where
  t := SmallCat2.id₁ orbBoolCat
  eta := SmallCat2.id₂ (SmallCat2.id₁ orbBoolCat)
  mu := SmallCat2.id₂ (SmallCat2.id₁ orbBoolCat)
  left_unit := by
    apply smallNatTrans_ext; intro x; cases x <;> rfl
  right_unit := by
    apply smallNatTrans_ext; intro x; cases x <;> rfl
  assoc := by
    apply smallNatTrans_ext; intro x; cases x <;> rfl
  τ := orbTauParam false
  isStrength := orbTauParam_isStrength false
  eta_compat := by
    apply smallNatTrans_ext; intro p; rcases p with ⟨a, b⟩; cases a <;> cases b <;> rfl
  mu_compat := by
    apply smallNatTrans_ext; intro p; rcases p with ⟨a, b⟩; cases a <;> cases b <;> rfl

/-- (3b) Non-uniqueness & separation for `orbTauParam true`. -/
private theorem orbTauTrue_distinct : orbTauParam true ≠ orbTauParam false := by
  intro h
  have hApp : (orbTauParam true).app (true, false) = (orbTauParam false).app (true, false) :=
    congrArg (fun α => α.app (true, false)) h
  exact Bool.noConfusion hApp

private theorem orbTauTrue_eta_fails :
    SmallCat2.vcomp (SmallCat2.hcomp (SmallCat2.id₂ (SmallCat2.id₁ orbBoolCat)) (SmallCat2.id₂ orbBoolMon.mul)) (idStrength orbBoolMon) ≠
      SmallCat2.vcomp (orbTauParam true) (SmallCat2.hcomp (SmallCat2.id₂ orbBoolMon.mul)
        (SmallCat2.prod₂ (SmallCat2.id₂ (SmallCat2.id₁ orbBoolCat)) (SmallCat2.id₂ (SmallCat2.id₁ orbBoolCat)))) := by
  intro h
  have hApp := congrArg (fun α => α.app (true, false)) h
  exact Bool.noConfusion hApp

/-- (3c) Non-triviality of strength axioms: `orbTauBad` violates `unit_law`. -/
private theorem orbTauBad_not_strength :
    ¬ IsStrength orbBoolMon (SmallCat2.id₁ orbBoolCat) orbTauBad := by
  intro h
  have hApp := congrArg (fun α => α.app true) h.unit_law
  exact Bool.noConfusion hApp

/-- (3d) Non-existence of strength: `orbConstFalse` admits no strength 2-cell at all. -/
private theorem orbConstFalse_no_strength
    (τ : SmallCat2.Hom₂
      (SmallCat2.comp₁ orbBoolMon.mul (SmallCat2.prod₁ (SmallCat2.id₁ orbBoolCat) orbConstFalse))
      (SmallCat2.comp₁ orbConstFalse orbBoolMon.mul)) :
    ¬ IsStrength orbBoolMon orbConstFalse τ := by
  intro _
  exact PEmpty.elim (τ.app (true, false))

end OMA.P_mo_380141

theorem OMA.solution : type_of% @OMA.S_mo_380141.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.P_mo_380141.idStrength_isStrength
  · exact OMA.P_mo_380141.compStrength_isStrength
  · exact OMA.P_mo_380141.strongCell₂_closure
  · exact fun K A => ⟨OMA.P_mo_380141.strongMonadEquivMonoidInStr K A⟩
  · exact ⟨OMA.P_mo_380141.orbIdStrongMonad, rfl⟩
  · exact ⟨OMA.P_mo_380141.orbTauParam_isStrength true,
      OMA.P_mo_380141.orbTauTrue_distinct,
      OMA.P_mo_380141.orbTauTrue_eta_fails⟩
  · exact OMA.P_mo_380141.orbTauBad_not_strength
  · exact OMA.P_mo_380141.orbConstFalse_no_strength
