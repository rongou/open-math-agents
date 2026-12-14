import OMAStatements.S_mo_269059

namespace OMA.Mo269059Proof

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open OMA.S_mo_269059

universe u v w

section TensorPowLemmas

variable {V : Type u} [Category.{v} V] [MonoidalCategory.{v} V]

lemma q0 (X : V) : ∀ n : ℕ, tensorPowMap (𝟙 X) n = 𝟙 (tensorPow X n)
  | 0 => rfl
  | n + 1 => by
    change tensorPowMap (𝟙 X) n ⊗ₘ 𝟙 X = 𝟙 (tensorPow X n ⊗ X)
    rw [q0 X n, MonoidalCategory.id_tensorHom_id]

lemma q1 {X Y Z : V} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ∀ n : ℕ, tensorPowMap (f ≫ g) n = tensorPowMap f n ≫ tensorPowMap g n
  | 0 => by
    change 𝟙 (𝟙_ V) = 𝟙 (𝟙_ V) ≫ 𝟙 (𝟙_ V)
    rw [Category.id_comp]
  | n + 1 => by
    change tensorPowMap (f ≫ g) n ⊗ₘ (f ≫ g) =
      (tensorPowMap f n ⊗ₘ f) ≫ (tensorPowMap g n ⊗ₘ g)
    rw [q1 f g n, MonoidalCategory.tensorHom_comp_tensorHom]

lemma q2 {X Y : V} (f : X ⟶ Y) :
    tensorPowMap f 1 ≫ (tensorPowOneIso Y).hom = (tensorPowOneIso X).hom ≫ f := by
  change (𝟙 (𝟙_ V) ⊗ₘ f) ≫ (λ_ Y).hom = (λ_ X).hom ≫ f
  rw [MonoidalCategory.id_tensorHom, MonoidalCategory.leftUnitor_naturality]

lemma q3 {X Y : V} (f : X ⟶ Y) :
    f ≫ (tensorPowOneIso Y).inv = (tensorPowOneIso X).inv ≫ tensorPowMap f 1 := by
  rw [Iso.comp_inv_eq, Category.assoc, q2, Iso.inv_hom_id_assoc]

lemma q4 {X Y : V} (f : X ⟶ Y) (p : ℕ) :
    ∀ q : ℕ, (tensorPowMap f p ⊗ₘ tensorPowMap f q) ≫ (tensorPowAddIso Y p q).hom =
      (tensorPowAddIso X p q).hom ≫ tensorPowMap f (p + q)
  | 0 => by
    change (tensorPowMap f p ⊗ₘ 𝟙 (𝟙_ V)) ≫ (ρ_ (tensorPow Y p)).hom =
      (ρ_ (tensorPow X p)).hom ≫ tensorPowMap f p
    rw [MonoidalCategory.tensorHom_id, MonoidalCategory.rightUnitor_naturality]
  | q + 1 => by
    change (tensorPowMap f p ⊗ₘ (tensorPowMap f q ⊗ₘ f)) ≫
        (α_ (tensorPow Y p) (tensorPow Y q) Y).inv ≫
        ((tensorPowAddIso Y p q).hom ▷ Y) =
      ((α_ (tensorPow X p) (tensorPow X q) X).inv ≫
        ((tensorPowAddIso X p q).hom ▷ X)) ≫
        (tensorPowMap f (p + q) ⊗ₘ f)
    calc (tensorPowMap f p ⊗ₘ (tensorPowMap f q ⊗ₘ f)) ≫
          (α_ (tensorPow Y p) (tensorPow Y q) Y).inv ≫
          ((tensorPowAddIso Y p q).hom ▷ Y)
        = (α_ (tensorPow X p) (tensorPow X q) X).inv ≫
            (((tensorPowMap f p ⊗ₘ tensorPowMap f q) ⊗ₘ f) ≫
              ((tensorPowAddIso Y p q).hom ▷ Y)) := by
          rw [MonoidalCategory.associator_inv_naturality_assoc]
      _ = (α_ (tensorPow X p) (tensorPow X q) X).inv ≫
            (((tensorPowMap f p ⊗ₘ tensorPowMap f q) ≫ (tensorPowAddIso Y p q).hom) ⊗ₘ f) := by
          rw [← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom,
            Category.comp_id]
      _ = (α_ (tensorPow X p) (tensorPow X q) X).inv ≫
            (((tensorPowAddIso X p q).hom ≫ tensorPowMap f (p + q)) ⊗ₘ f) := by
          rw [q4 f p q]
      _ = (α_ (tensorPow X p) (tensorPow X q) X).inv ≫
            (((tensorPowAddIso X p q).hom ▷ X) ≫ (tensorPowMap f (p + q) ⊗ₘ f)) := by
          rw [← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom,
            Category.id_comp]
      _ = ((α_ (tensorPow X p) (tensorPow X q) X).inv ≫
            ((tensorPowAddIso X p q).hom ▷ X)) ≫
            (tensorPowMap f (p + q) ⊗ₘ f) := by
          rw [Category.assoc]

lemma q5 {X Y : V} (f : X ⟶ Y) (p q : ℕ) :
    tensorPowMap f (p + q) ≫ (tensorPowAddIso Y p q).inv =
      (tensorPowAddIso X p q).inv ≫ (tensorPowMap f p ⊗ₘ tensorPowMap f q) := by
  rw [Iso.comp_inv_eq, Category.assoc, q4, Iso.inv_hom_id_assoc]

lemma q6 {X Y : V} (q : X ⟶ Y) (a b n : ℕ)
    (gX : tensorPow X n ⟶ X) (gY : tensorPow Y n ⟶ Y)
    (hg : tensorPowMap q n ≫ gY = gX ≫ q) :
    tensorPowMap q (a + n + b) ≫ tensorPowInsert Y a b n gY =
      tensorPowInsert X a b n gX ≫ tensorPowMap q (a + 1 + b) := by
  have hmid :
      tensorPowMap q (a + n) ≫
        ((tensorPowAddIso Y a n).inv ≫
          (𝟙 (tensorPow Y a) ⊗ₘ (gY ≫ (tensorPowOneIso Y).inv)) ≫
          (tensorPowAddIso Y a 1).hom) =
      ((tensorPowAddIso X a n).inv ≫
        (𝟙 (tensorPow X a) ⊗ₘ (gX ≫ (tensorPowOneIso X).inv)) ≫
        (tensorPowAddIso X a 1).hom) ≫
        tensorPowMap q (a + 1) := by
    calc tensorPowMap q (a + n) ≫
          (tensorPowAddIso Y a n).inv ≫
          (𝟙 (tensorPow Y a) ⊗ₘ (gY ≫ (tensorPowOneIso Y).inv)) ≫
          (tensorPowAddIso Y a 1).hom
        = (tensorPowAddIso X a n).inv ≫
            ((tensorPowMap q a ⊗ₘ tensorPowMap q n) ≫
              (𝟙 (tensorPow Y a) ⊗ₘ (gY ≫ (tensorPowOneIso Y).inv))) ≫
            (tensorPowAddIso Y a 1).hom := by
          rw [← Category.assoc, q5]
          simp only [Category.assoc]
      _ = (tensorPowAddIso X a n).inv ≫
            (tensorPowMap q a ⊗ₘ (tensorPowMap q n ≫ gY ≫ (tensorPowOneIso Y).inv)) ≫
            (tensorPowAddIso Y a 1).hom := by
          rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]
      _ = (tensorPowAddIso X a n).inv ≫
            (tensorPowMap q a ⊗ₘ ((gX ≫ (tensorPowOneIso X).inv) ≫ tensorPowMap q 1)) ≫
            (tensorPowAddIso Y a 1).hom := by
          have hstep : tensorPowMap q n ≫ gY ≫ (tensorPowOneIso Y).inv =
              (gX ≫ (tensorPowOneIso X).inv) ≫ tensorPowMap q 1 := by
            rw [← Category.assoc, hg, Category.assoc, q3, Category.assoc]
          rw [hstep]
      _ = (tensorPowAddIso X a n).inv ≫
            (𝟙 (tensorPow X a) ⊗ₘ (gX ≫ (tensorPowOneIso X).inv)) ≫
            (tensorPowMap q a ⊗ₘ tensorPowMap q 1) ≫
            (tensorPowAddIso Y a 1).hom := by
          have hstep : tensorPowMap q a ⊗ₘ ((gX ≫ (tensorPowOneIso X).inv) ≫ tensorPowMap q 1) =
              (𝟙 (tensorPow X a) ⊗ₘ (gX ≫ (tensorPowOneIso X).inv)) ≫
                (tensorPowMap q a ⊗ₘ tensorPowMap q 1) := by
            rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp]
          rw [hstep, Category.assoc]
      _ = ((tensorPowAddIso X a n).inv ≫
            (𝟙 (tensorPow X a) ⊗ₘ (gX ≫ (tensorPowOneIso X).inv)) ≫
            (tensorPowAddIso X a 1).hom) ≫
            tensorPowMap q (a + 1) := by
          rw [q4]
          simp only [Category.assoc]
  unfold tensorPowInsert
  calc tensorPowMap q (a + n + b) ≫
        (tensorPowAddIso Y (a + n) b).inv ≫
        (((tensorPowAddIso Y a n).inv ≫
          (𝟙 (tensorPow Y a) ⊗ₘ (gY ≫ (tensorPowOneIso Y).inv)) ≫
          (tensorPowAddIso Y a 1).hom) ▷ tensorPow Y b) ≫
        (tensorPowAddIso Y (a + 1) b).hom
      = (tensorPowAddIso X (a + n) b).inv ≫
          ((tensorPowMap q (a + n) ⊗ₘ tensorPowMap q b) ≫
            (((tensorPowAddIso Y a n).inv ≫
              (𝟙 (tensorPow Y a) ⊗ₘ (gY ≫ (tensorPowOneIso Y).inv)) ≫
              (tensorPowAddIso Y a 1).hom) ⊗ₘ 𝟙 (tensorPow Y b))) ≫
          (tensorPowAddIso Y (a + 1) b).hom := by
        rw [← Category.assoc, q5, MonoidalCategory.tensorHom_id]
        simp only [Category.assoc]
    _ = (tensorPowAddIso X (a + n) b).inv ≫
          ((tensorPowMap q (a + n) ≫
            ((tensorPowAddIso Y a n).inv ≫
              (𝟙 (tensorPow Y a) ⊗ₘ (gY ≫ (tensorPowOneIso Y).inv)) ≫
              (tensorPowAddIso Y a 1).hom)) ⊗ₘ tensorPowMap q b) ≫
          (tensorPowAddIso Y (a + 1) b).hom := by
        rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]
    _ = (tensorPowAddIso X (a + n) b).inv ≫
          ((((tensorPowAddIso X a n).inv ≫
            (𝟙 (tensorPow X a) ⊗ₘ (gX ≫ (tensorPowOneIso X).inv)) ≫
            (tensorPowAddIso X a 1).hom) ≫ tensorPowMap q (a + 1)) ⊗ₘ
            (𝟙 (tensorPow X b) ≫ tensorPowMap q b)) ≫
          (tensorPowAddIso Y (a + 1) b).hom := by
        rw [hmid, Category.id_comp]
    _ = (tensorPowAddIso X (a + n) b).inv ≫
          (((tensorPowAddIso X a n).inv ≫
            (𝟙 (tensorPow X a) ⊗ₘ (gX ≫ (tensorPowOneIso X).inv)) ≫
            (tensorPowAddIso X a 1).hom) ▷ tensorPow X b) ≫
          (tensorPowMap q (a + 1) ⊗ₘ tensorPowMap q b) ≫
          (tensorPowAddIso Y (a + 1) b).hom := by
        rw [← MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_id,
          Category.assoc]
    _ = ((tensorPowAddIso X (a + n) b).inv ≫
          (((tensorPowAddIso X a n).inv ≫
            (𝟙 (tensorPow X a) ⊗ₘ (gX ≫ (tensorPowOneIso X).inv)) ≫
            (tensorPowAddIso X a 1).hom) ▷ tensorPow X b) ≫
          (tensorPowAddIso X (a + 1) b).hom) ≫
          tensorPowMap q (a + 1 + b) := by
        rw [q4]
        simp only [Category.assoc]

end TensorPowLemmas

section OperadAlgebraLemmas

lemma q7 {O : NonSymOperad.{w}} {V : Type u}
    [Category.{v} V] [MonoidalCategory.{v} V]
    {A B : OperadAlgebra O V} {g h : A ⟶ B} (w : g.f = h.f) : g = h := by
  rcases g with ⟨fg, hcg⟩
  rcases h with ⟨fh, hch⟩
  dsimp at w
  subst w
  rfl

instance operadAlgebraForget_reflectsIsomorphisms (O : NonSymOperad.{w}) (V : Type u)
    [Category.{v} V] [MonoidalCategory.{v} V] :
    (OperadAlgebra.forget O V).ReflectsIsomorphisms where
  reflects {A B} g hg := by
    have : IsIso g.f := hg
    let gInv : B ⟶ A :=
      { f := inv g.f
        comm := fun n θ => by
          calc tensorPowMap (inv g.f) n ≫ A.action n θ
              = tensorPowMap (inv g.f) n ≫ (A.action n θ ≫ g.f) ≫ inv g.f := by
                simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
            _ = tensorPowMap (inv g.f) n ≫ (tensorPowMap g.f n ≫ B.action n θ) ≫ inv g.f := by
                rw [← g.comm n θ]
            _ = (tensorPowMap (inv g.f) n ≫ tensorPowMap g.f n) ≫ B.action n θ ≫ inv g.f := by
                simp only [Category.assoc]
            _ = B.action n θ ≫ inv g.f := by
                rw [← q1, IsIso.inv_hom_id, q0, Category.id_comp] }
    exact ⟨⟨gInv, q7 (IsIso.hom_inv_id g.f),
      q7 (IsIso.inv_hom_id g.f)⟩⟩

end OperadAlgebraLemmas

section CoforkHelpers

noncomputable def q8 {C : Type u} [Category.{v} C] {A B Q Z : C}
    {f g : A ⟶ B} {q : B ⟶ Q} {w : f ≫ q = g ≫ q}
    (hq : IsColimit (Cofork.ofπ q w)) (k : B ⟶ Z) (hk : f ≫ k = g ≫ k) : Q ⟶ Z :=
  hq.desc (Cofork.ofπ k hk)

lemma q9 {C : Type u} [Category.{v} C] {A B Q Z : C}
    {f g : A ⟶ B} {q : B ⟶ Q} {w : f ≫ q = g ≫ q}
    (hq : IsColimit (Cofork.ofπ q w)) (k : B ⟶ Z) (hk : f ≫ k = g ≫ k) :
    q ≫ q8 hq k hk = k :=
  hq.fac (Cofork.ofπ k hk) WalkingParallelPair.one

end CoforkHelpers

section ReflexiveCoequalizerTensor

variable {V : Type u} [Category.{v} V] [MonoidalCategory.{v} V]

noncomputable def q10
    [∀ X : V, (MonoidalCategory.tensorLeft X).IsLeftAdjoint]
    [∀ X : V, (MonoidalCategory.tensorRight X).IsLeftAdjoint]
    {A₁ B₁ Q₁ A₂ B₂ Q₂ : V}
    {f₁ g₁ : A₁ ⟶ B₁} {q₁ : B₁ ⟶ Q₁} {w₁ : f₁ ≫ q₁ = g₁ ≫ q₁}
    {f₂ g₂ : A₂ ⟶ B₂} {q₂ : B₂ ⟶ Q₂} {w₂ : f₂ ≫ q₂ = g₂ ≫ q₂}
    (s₁ : B₁ ⟶ A₁) (hs₁f : s₁ ≫ f₁ = 𝟙 B₁) (hs₁g : s₁ ≫ g₁ = 𝟙 B₁)
    (s₂ : B₂ ⟶ A₂) (hs₂f : s₂ ≫ f₂ = 𝟙 B₂) (hs₂g : s₂ ≫ g₂ = 𝟙 B₂)
    (hq₁ : IsColimit (Cofork.ofπ q₁ w₁))
    (hq₂ : IsColimit (Cofork.ofπ q₂ w₂)) :
    IsColimit (Cofork.ofπ (q₁ ⊗ₘ q₂) (by
      rw [MonoidalCategory.tensorHom_comp_tensorHom, w₁, w₂,
        ← MonoidalCategory.tensorHom_comp_tensorHom] :
      (f₁ ⊗ₘ f₂) ≫ (q₁ ⊗ₘ q₂) = (g₁ ⊗ₘ g₂) ≫ (q₁ ⊗ₘ q₂))) := by
  have hL_B1 : IsColimit (Cofork.ofπ (B₁ ◁ q₂) (by
      change (tensorLeft B₁).map f₂ ≫ (tensorLeft B₁).map q₂ =
        (tensorLeft B₁).map g₂ ≫ (tensorLeft B₁).map q₂
      rw [← Functor.map_comp, w₂, Functor.map_comp])) :=
    isColimitCoforkMapOfIsColimit (tensorLeft B₁) _ hq₂
  have hL_A1 : IsColimit (Cofork.ofπ (A₁ ◁ q₂) (by
      change (tensorLeft A₁).map f₂ ≫ (tensorLeft A₁).map q₂ =
        (tensorLeft A₁).map g₂ ≫ (tensorLeft A₁).map q₂
      rw [← Functor.map_comp, w₂, Functor.map_comp])) :=
    isColimitCoforkMapOfIsColimit (tensorLeft A₁) _ hq₂
  have hR_Q2 : IsColimit (Cofork.ofπ (q₁ ▷ Q₂) (by
      change (tensorRight Q₂).map f₁ ≫ (tensorRight Q₂).map q₁ =
        (tensorRight Q₂).map g₁ ≫ (tensorRight Q₂).map q₁
      rw [← Functor.map_comp, w₁, Functor.map_comp])) :=
    isColimitCoforkMapOfIsColimit (tensorRight Q₂) _ hq₁
  have h1 : ∀ (t : Cofork (f₁ ⊗ₘ f₂) (g₁ ⊗ₘ g₂)), (B₁ ◁ f₂) ≫ t.π = (B₁ ◁ g₂) ≫ t.π := fun t => by
    have ht : (f₁ ⊗ₘ f₂) ≫ t.π = (g₁ ⊗ₘ g₂) ≫ t.π := t.condition
    calc (B₁ ◁ f₂) ≫ t.π
        = (𝟙 B₁ ⊗ₘ f₂) ≫ t.π := by rw [MonoidalCategory.id_tensorHom]
      _ = ((s₁ ≫ f₁) ⊗ₘ (𝟙 A₂ ≫ f₂)) ≫ t.π := by rw [hs₁f, Category.id_comp]
      _ = (s₁ ⊗ₘ 𝟙 A₂) ≫ (f₁ ⊗ₘ f₂) ≫ t.π := by
          rw [← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc]
      _ = (s₁ ⊗ₘ 𝟙 A₂) ≫ (g₁ ⊗ₘ g₂) ≫ t.π := by rw [ht]
      _ = ((s₁ ≫ g₁) ⊗ₘ (𝟙 A₂ ≫ g₂)) ≫ t.π := by
          rw [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom]
      _ = (𝟙 B₁ ⊗ₘ g₂) ≫ t.π := by rw [hs₁g, Category.id_comp]
      _ = (B₁ ◁ g₂) ≫ t.π := by rw [MonoidalCategory.id_tensorHom]
  let hbar : ∀ (t : Cofork (f₁ ⊗ₘ f₂) (g₁ ⊗ₘ g₂)), B₁ ⊗ Q₂ ⟶ t.pt :=
    fun t => q8 hL_B1 t.π (h1 t)
  have hbar_spec : ∀ (t : Cofork (f₁ ⊗ₘ f₂) (g₁ ⊗ₘ g₂)), (B₁ ◁ q₂) ≫ hbar t = t.π :=
    fun t => q9 hL_B1 t.π (h1 t)
  have h2 : ∀ (t : Cofork (f₁ ⊗ₘ f₂) (g₁ ⊗ₘ g₂)), (f₁ ▷ B₂) ≫ t.π = (g₁ ▷ B₂) ≫ t.π := fun t => by
    have ht : (f₁ ⊗ₘ f₂) ≫ t.π = (g₁ ⊗ₘ g₂) ≫ t.π := t.condition
    calc (f₁ ▷ B₂) ≫ t.π
        = (f₁ ⊗ₘ 𝟙 B₂) ≫ t.π := by rw [MonoidalCategory.tensorHom_id]
      _ = ((𝟙 A₁ ≫ f₁) ⊗ₘ (s₂ ≫ f₂)) ≫ t.π := by rw [hs₂f, Category.id_comp]
      _ = (𝟙 A₁ ⊗ₘ s₂) ≫ (f₁ ⊗ₘ f₂) ≫ t.π := by
          rw [← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc]
      _ = (𝟙 A₁ ⊗ₘ s₂) ≫ (g₁ ⊗ₘ g₂) ≫ t.π := by rw [ht]
      _ = ((𝟙 A₁ ≫ g₁) ⊗ₘ (s₂ ≫ g₂)) ≫ t.π := by
          rw [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom]
      _ = (g₁ ⊗ₘ 𝟙 B₂) ≫ t.π := by rw [hs₂g, Category.id_comp]
      _ = (g₁ ▷ B₂) ≫ t.π := by rw [MonoidalCategory.tensorHom_id]
  have h3 : ∀ (t : Cofork (f₁ ⊗ₘ f₂) (g₁ ⊗ₘ g₂)),
      (f₁ ▷ Q₂) ≫ hbar t = (g₁ ▷ Q₂) ≫ hbar t := fun t => by
    apply Cofork.IsColimit.hom_ext hL_A1
    change (A₁ ◁ q₂) ≫ (f₁ ▷ Q₂) ≫ hbar t = (A₁ ◁ q₂) ≫ (g₁ ▷ Q₂) ≫ hbar t
    rw [← Category.assoc, ← Category.assoc]
    rw [MonoidalCategory.whisker_exchange, MonoidalCategory.whisker_exchange]
    rw [Category.assoc, Category.assoc, hbar_spec t, h2 t]
  let desc : ∀ (t : Cofork (f₁ ⊗ₘ f₂) (g₁ ⊗ₘ g₂)), Q₁ ⊗ Q₂ ⟶ t.pt :=
    fun t => q8 hR_Q2 (hbar t) (h3 t)
  have desc_spec : ∀ (t : Cofork (f₁ ⊗ₘ f₂) (g₁ ⊗ₘ g₂)), (q₁ ▷ Q₂) ≫ desc t = hbar t :=
    fun t => q9 hR_Q2 (hbar t) (h3 t)
  refine Cofork.IsColimit.mk _ desc ?_ ?_
  · intro t
    change (q₁ ⊗ₘ q₂) ≫ desc t = t.π
    calc (q₁ ⊗ₘ q₂) ≫ desc t
        = ((B₁ ◁ q₂) ≫ (q₁ ▷ Q₂)) ≫ desc t :=
          congrArg (· ≫ desc t) (MonoidalCategory.tensorHom_def' q₁ q₂)
      _ = (B₁ ◁ q₂) ≫ (q₁ ▷ Q₂) ≫ desc t := Category.assoc _ _ _
      _ = (B₁ ◁ q₂) ≫ hbar t := by rw [desc_spec t]
      _ = t.π := hbar_spec t
  · intro t m hm
    apply Cofork.IsColimit.hom_ext hR_Q2
    apply Cofork.IsColimit.hom_ext hL_B1
    change (B₁ ◁ q₂) ≫ (q₁ ▷ Q₂) ≫ m = (B₁ ◁ q₂) ≫ (q₁ ▷ Q₂) ≫ desc t
    calc (B₁ ◁ q₂) ≫ (q₁ ▷ Q₂) ≫ m
        = ((B₁ ◁ q₂) ≫ (q₁ ▷ Q₂)) ≫ m := (Category.assoc _ _ _).symm
      _ = (q₁ ⊗ₘ q₂) ≫ m := congrArg (· ≫ m) (MonoidalCategory.tensorHom_def' q₁ q₂).symm
      _ = t.π := hm
      _ = (B₁ ◁ q₂) ≫ hbar t := (hbar_spec t).symm
      _ = (B₁ ◁ q₂) ≫ (q₁ ▷ Q₂) ≫ desc t := by rw [desc_spec t]

noncomputable def q11
    [∀ X : V, (MonoidalCategory.tensorLeft X).IsLeftAdjoint]
    [∀ X : V, (MonoidalCategory.tensorRight X).IsLeftAdjoint]
    {A B Q : V} {f g : A ⟶ B} {q : B ⟶ Q} {w : f ≫ q = g ≫ q}
    (s : B ⟶ A) (hsf : s ≫ f = 𝟙 B) (hsg : s ≫ g = 𝟙 B)
    (hq : IsColimit (Cofork.ofπ q w)) :
    ∀ n : ℕ, IsColimit (Cofork.ofπ (tensorPowMap q n) (by
      rw [← q1, w, q1] :
      tensorPowMap f n ≫ tensorPowMap q n = tensorPowMap g n ≫ tensorPowMap q n))
  | 0 =>
    Cofork.IsColimit.mk _ (fun t => t.π)
      (fun t => by
        change 𝟙 (𝟙_ V) ≫ t.π = t.π
        exact Category.id_comp t.π)
      (fun t m hm => (Category.id_comp (X := 𝟙_ V) (Y := t.pt) m).symm.trans hm)
  | n + 1 =>
    q10
      (tensorPowMap s n)
      (by rw [← q1, hsf, q0])
      (by rw [← q1, hsg, q0])
      s hsf hsg
      (q11 s hsf hsg hq n)
      hq

end ReflexiveCoequalizerTensor

section OperadCoequalizers

lemma q12
    {C : Type u} [Category.{v} C]
    (T : CategoryTheory.Monad C)
    [MonoidalCategory.{v} T.Algebra]
    [∀ X : T.Algebra, (MonoidalCategory.tensorLeft X).IsLeftAdjoint]
    [∀ X : T.Algebra, (MonoidalCategory.tensorRight X).IsLeftAdjoint]
    (O : NonSymOperad.{w})
    {A B : OperadAlgebra O T.Algebra}
    (f g : A ⟶ B)
    [IsReflexivePair f g]
    [(OperadAlgebra.forget O T.Algebra ⋙ T.forget).IsSplitPair f g] :
    HasCoequalizer f g ∧
      PreservesColimit (parallelPair f g) (OperadAlgebra.forget O T.Algebra ⋙ T.forget) := by
  have : T.forget.IsSplitPair f.f g.f :=
    inferInstanceAs ((OperadAlgebra.forget O T.Algebra ⋙ T.forget).IsSplitPair f g)
  have : CreatesColimit (parallelPair f.f g.f) T.forget :=
    CategoryTheory.Monad.createsGSplitCoequalizersOfMonadic T.forget f.f g.f
  have : HasColimit (parallelPair f.f g.f ⋙ T.forget) := by
    rw [hasColimit_iff_of_iso (diagramIsoParallelPair.{v} _)]
    exact inferInstanceAs (HasCoequalizer (T.forget.map f.f) (T.forget.map g.f))
  have : HasCoequalizer f.f g.f := hasColimit_of_created (parallelPair f.f g.f) T.forget
  have : PreservesColimit (parallelPair f.f g.f) T.forget := inferInstance
  let Q₀ : T.Algebra := coequalizer f.f g.f
  let q₀ : B.X ⟶ Q₀ := coequalizer.π f.f g.f
  let w₀ : f.f ≫ q₀ = g.f ≫ q₀ := coequalizer.condition f.f g.f
  let hq₀ : IsColimit (Cofork.ofπ q₀ w₀) := coequalizerIsCoequalizer f.f g.f
  let s : B ⟶ A := commonSection f g
  have hsf : s.f ≫ f.f = 𝟙 B.X := congrArg OperadAlgebraHom.f (section_comp_left f g)
  have hsg : s.f ≫ g.f = 𝟙 B.X := congrArg OperadAlgebraHom.f (section_comp_right f g)
  let hqn := q11 s.f hsf hsg hq₀
  let actQ : ∀ n : ℕ, O.ops n → (tensorPow Q₀ n ⟶ Q₀) := fun n θ =>
    q8 (hqn n) (B.action n θ ≫ q₀) (by
      rw [← Category.assoc, f.comm n θ, Category.assoc, w₀,
        ← Category.assoc, ← g.comm n θ, Category.assoc])
  have actQ_spec : ∀ (n : ℕ) (θ : O.ops n),
      tensorPowMap q₀ n ≫ actQ n θ = B.action n θ ≫ q₀ := fun n θ =>
    q9 (hqn n) _ _
  let Q : OperadAlgebra O T.Algebra :=
    { X := Q₀
      action := actQ
      map_unit := by
        apply Cofork.IsColimit.hom_ext (hqn 1)
        change tensorPowMap q₀ 1 ≫ actQ 1 O.unit =
          tensorPowMap q₀ 1 ≫ (tensorPowOneIso Q₀).hom
        rw [actQ_spec 1 O.unit, B.map_unit, q2]
      map_comp := fun a b n θ ψ => by
        apply Cofork.IsColimit.hom_ext (hqn (a + n + b))
        change tensorPowMap q₀ (a + n + b) ≫ actQ (a + n + b) (O.comp a b n θ ψ) =
          tensorPowMap q₀ (a + n + b) ≫
            tensorPowInsert Q₀ a b n (actQ n ψ) ≫ actQ (a + 1 + b) θ
        calc tensorPowMap q₀ (a + n + b) ≫ actQ (a + n + b) (O.comp a b n θ ψ)
            = B.action (a + n + b) (O.comp a b n θ ψ) ≫ q₀ := actQ_spec _ _
          _ = tensorPowInsert B.X a b n (B.action n ψ) ≫ B.action (a + 1 + b) θ ≫ q₀ := by
              rw [B.map_comp, Category.assoc]
          _ = tensorPowInsert B.X a b n (B.action n ψ) ≫
                tensorPowMap q₀ (a + 1 + b) ≫ actQ (a + 1 + b) θ := by
              rw [← actQ_spec]
          _ = (tensorPowInsert B.X a b n (B.action n ψ) ≫ tensorPowMap q₀ (a + 1 + b)) ≫
                actQ (a + 1 + b) θ := by
              rw [Category.assoc]
          _ = (tensorPowMap q₀ (a + n + b) ≫ tensorPowInsert Q₀ a b n (actQ n ψ)) ≫
                actQ (a + 1 + b) θ := by
              rw [q6 q₀ a b n (B.action n ψ) (actQ n ψ) (actQ_spec n ψ)]
          _ = tensorPowMap q₀ (a + n + b) ≫
                tensorPowInsert Q₀ a b n (actQ n ψ) ≫ actQ (a + 1 + b) θ := by
              rw [Category.assoc] }
  let q : B ⟶ Q :=
    { f := q₀
      comm := actQ_spec }
  have w : f ≫ q = g ≫ q := q7 w₀
  let c : Cofork f g := Cofork.ofπ q w
  let hc : IsColimit c :=
    Cofork.IsColimit.mk _
      (fun t =>
        let desc₀ : Q₀ ⟶ t.pt.X :=
          q8 hq₀ t.π.f (congrArg OperadAlgebraHom.f t.condition)
        have hdesc₀ : q₀ ≫ desc₀ = t.π.f := q9 hq₀ _ _
        { f := desc₀
          comm := fun n θ => by
            apply Cofork.IsColimit.hom_ext (hqn n)
            change tensorPowMap q₀ n ≫ tensorPowMap desc₀ n ≫ t.pt.action n θ =
              tensorPowMap q₀ n ≫ actQ n θ ≫ desc₀
            rw [← Category.assoc, ← q1, hdesc₀, t.π.comm n θ]
            rw [← Category.assoc, actQ_spec n θ, Category.assoc, hdesc₀] })
      (fun t => q7 (q9 hq₀ _ _))
      (fun t m hm => by
        apply q7
        apply Cofork.IsColimit.hom_ext hq₀
        change q₀ ≫ m.f = q₀ ≫ q8 hq₀ t.π.f _
        rw [q9 hq₀]
        exact congrArg OperadAlgebraHom.f hm)
  have hHas : HasCoequalizer f g := HasColimit.mk ⟨c, hc⟩
  have hPresComp : PreservesColimit (parallelPair f g)
      (OperadAlgebra.forget O T.Algebra ⋙ T.forget) := by
    refine preservesColimit_of_preserves_colimit_cocone hc ?_
    let e : parallelPair f g ⋙ (OperadAlgebra.forget O T.Algebra ⋙ T.forget) ≅
        parallelPair f.f g.f ⋙ T.forget :=
      NatIso.ofComponents
        (fun j => match j with
          | WalkingParallelPair.zero => Iso.refl _
          | WalkingParallelPair.one => Iso.refl _)
        (fun {j k} (u : WalkingParallelPairHom j k) => by
          cases u with
          | left =>
            change T.forget.map f.f ≫ 𝟙 (T.forget.obj B.X) = 𝟙 (T.forget.obj A.X) ≫ T.forget.map f.f
            rw [Category.comp_id, Category.id_comp]
          | right =>
            change T.forget.map g.f ≫ 𝟙 (T.forget.obj B.X) = 𝟙 (T.forget.obj A.X) ≫ T.forget.map g.f
            rw [Category.comp_id, Category.id_comp]
          | id =>
            cases j <;>
              (change 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _; rfl))
    let hTq₀ : IsColimit (T.forget.mapCocone (Cofork.ofπ q₀ w₀)) :=
      isColimitOfPreserves T.forget hq₀
    refine (IsColimit.precomposeInvEquiv e _).toFun ?_
    refine IsColimit.ofIsoColimit hTq₀ ?_
    refine Cocone.ext (Iso.refl (T.forget.obj Q₀)) (fun j => ?_)
    cases j with
    | zero =>
      change (T.forget.map f.f ≫ T.forget.map q₀) ≫ 𝟙 (T.forget.obj Q₀) =
        𝟙 (T.forget.obj A.X) ≫ T.forget.map (f ≫ q).f
      rw [Category.comp_id, Category.id_comp, ← T.forget.map_comp]
      rfl
    | one =>
      change T.forget.map q₀ ≫ 𝟙 (T.forget.obj Q₀) = 𝟙 (T.forget.obj B.X) ≫ T.forget.map q₀
      rw [Category.comp_id, Category.id_comp]
  exact ⟨hHas, hPresComp⟩

end OperadCoequalizers

section ReflexiveSplitBeckMonadicity

theorem q13
    {C : Type u} {D : Type w} [Category.{v} C] [Category.{v} D]
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    [G.ReflectsIsomorphisms]
    (hcoeq : ∀ {A B : D} (f g : A ⟶ B) [IsReflexivePair f g] [G.IsSplitPair f g],
      HasCoequalizer f g ∧ PreservesColimit (parallelPair f g) G) :
    (CategoryTheory.Monad.comparison adj).IsEquivalence := by
  have : ∀ A : adj.toMonad.Algebra,
      HasCoequalizer (F.map A.a) (adj.counit.app (F.obj A.A)) := fun A =>
    (hcoeq (F.map A.a) (adj.counit.app (F.obj A.A))).1
  have : ∀ A : adj.toMonad.Algebra,
      PreservesColimit (parallelPair (F.map A.a) (adj.counit.app (F.obj A.A))) G := fun A =>
    (hcoeq (F.map A.a) (adj.counit.app (F.obj A.A))).2
  have hunit : ∀ X : adj.toMonad.Algebra,
      IsIso ((CategoryTheory.Monad.MonadicityInternal.comparisonAdjunction adj).unit.app X) := by
    intro X
    apply @isIso_of_reflects_iso _ _ _ _ _ _ _ (CategoryTheory.Monad.forget adj.toMonad) ?_ _
    · change IsIso
        ((CategoryTheory.Monad.MonadicityInternal.comparisonAdjunction adj).unit.app X).f
      rw [CategoryTheory.Monad.MonadicityInternal.comparisonAdjunction_unit_f]
      exact (IsColimit.coconePointUniqueUpToIso
        (CategoryTheory.Monad.beckCoequalizer X)
        (CategoryTheory.Monad.MonadicityInternal.unitColimitOfPreservesCoequalizer X)).isIso_hom
  have hcounit : ∀ Y : D,
      IsIso ((CategoryTheory.Monad.MonadicityInternal.comparisonAdjunction adj).counit.app Y) := by
    intro Y
    rw [CategoryTheory.Monad.MonadicityInternal.comparisonAdjunction_counit_app]
    have : ReflectsColimit
        (parallelPair (F.map (G.map (adj.counit.app Y)))
          (adj.counit.app (F.obj (G.obj Y)))) G := by
      have : HasColimit (parallelPair (F.map (G.map (adj.counit.app Y)))
          (adj.counit.app (F.obj (G.obj Y)))) :=
        inferInstanceAs (HasCoequalizer (F.map ((CategoryTheory.Monad.comparison adj).obj Y).a)
          (adj.counit.app (F.obj ((CategoryTheory.Monad.comparison adj).obj Y).A)))
      have : PreservesColimit (parallelPair (F.map (G.map (adj.counit.app Y)))
          (adj.counit.app (F.obj (G.obj Y)))) G :=
        inferInstanceAs (PreservesColimit
          (parallelPair (F.map ((CategoryTheory.Monad.comparison adj).obj Y).a)
            (adj.counit.app (F.obj ((CategoryTheory.Monad.comparison adj).obj Y).A))) G)
      exact reflectsColimit_of_reflectsIsomorphisms _ _
    let hc := CategoryTheory.Monad.MonadicityInternal.counitCoequalizerOfReflectsCoequalizer adj Y
    exact (IsColimit.coconePointUniqueUpToIso (colimit.isColimit _) hc).isIso_hom
  have : IsIso (CategoryTheory.Monad.MonadicityInternal.comparisonAdjunction adj).unit :=
    NatIso.isIso_of_isIso_app _
  have : IsIso (CategoryTheory.Monad.MonadicityInternal.comparisonAdjunction adj).counit :=
    NatIso.isIso_of_isIso_app _
  exact (CategoryTheory.Monad.MonadicityInternal.comparisonAdjunction adj).toEquivalence.isEquivalence_inverse

end ReflexiveSplitBeckMonadicity

end OMA.Mo269059Proof

theorem OMA.solution : type_of% @OMA.S_mo_269059.main := by
  intro C _ T _ _ _ O F adj
  exact OMA.Mo269059Proof.q13 adj
    (fun f g => OMA.Mo269059Proof.q12 T O f g)
