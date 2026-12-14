import OMAStatements.S_mo_471017
import Mathlib

namespace OMA.MO471017

open OMA.S_mo_471017

open OMA.S_mo_471017

theorem comp_center {M N : Type*} [Monoid M] [Monoid N] (f g h : M →* N) (b c : N)
    (hb : relCenter f g b) (hc : relCenter g h c) : relCenter f h (c * b) := by
  intro a
  rw [mul_assoc, hb a, ← mul_assoc, hc a, mul_assoc]

theorem center_inv {G H : Type*} [Group G] [Group H] (f g : G →* H) (b : H) :
    relCenter f g b ↔ relCenter g f b⁻¹ := by
  constructor
  · intro hb a
    have e : g a = b * f a * b⁻¹ := by rw [hb a, mul_inv_cancel_right]
    rw [e]
    group
  · intro hb a
    have e : f a = b⁻¹ * g a * b := by rw [hb a, inv_mul_cancel_right]
    rw [e]
    group

theorem center_one {G H : Type*} [Group G] [Group H] (f g : G →* H) :
    relCenter f g 1 ↔ f = g := by
  constructor
  · intro h
    apply MonoidHom.ext
    intro a
    have t := h a
    rw [one_mul, mul_one] at t
    exact t
  · intro h a
    rw [h, one_mul, mul_one]

theorem conj_equiv {G H : Type*} [Group G] [Group H] (f g : G →* H) :
    Equivalence (relConj f g) := by
  refine ⟨?_, ?_, ?_⟩
  · intro b
    refine ⟨1, ?_⟩
    rw [map_one, map_one, inv_one, one_mul, mul_one]
  · rintro x y ⟨a, h⟩
    refine ⟨a⁻¹, ?_⟩
    subst h
    rw [map_inv, map_inv]
    group
  · rintro x y z ⟨a, h1⟩ ⟨a', h2⟩
    refine ⟨a * a', ?_⟩
    subst h1
    subst h2
    rw [map_mul, map_mul]
    group

theorem stab {G H : Type*} [Group G] [Group H] (f g : G →* H) (b : H) :
    ((f 1)⁻¹ * b * g 1 = b) ∧
    (∀ a₁ a₂ : G, (f a₁)⁻¹ * b * g a₁ = b → (f a₂)⁻¹ * b * g a₂ = b →
      (f (a₁ * a₂))⁻¹ * b * g (a₁ * a₂) = b) ∧
    (∀ a : G, (f a)⁻¹ * b * g a = b → (f a⁻¹)⁻¹ * b * g a⁻¹ = b) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [map_one, map_one, inv_one, one_mul, mul_one]
  · intro a₁ a₂ h1 h2
    rw [map_mul, map_mul]
    calc (f a₁ * f a₂)⁻¹ * b * (g a₁ * g a₂)
        = (f a₂)⁻¹ * ((f a₁)⁻¹ * b * g a₁) * g a₂ := by group
      _ = b := by rw [h1, h2]
  · intro a h
    rw [map_inv, map_inv, inv_inv]
    calc f a * b * (g a)⁻¹ = f a * ((f a)⁻¹ * b * g a) * (g a)⁻¹ := by rw [h]
      _ = b := by group

theorem center_fix {G H : Type*} [Group G] [Group H] (f g : G →* H) (b : H) :
    relCenter g f b ↔ ∀ b' : H, relConj f g b b' → b' = b := by
  constructor
  · rintro hc b' ⟨a, h⟩
    subst h
    rw [mul_assoc, hc a, inv_mul_cancel_left]
  · intro h a
    have t := h _ ⟨a, rfl⟩
    calc b * g a = f a * ((f a)⁻¹ * b * g a) := by group
      _ = f a * b := by rw [t]

theorem p4a {G H : Type*} [Group G] [Group H] (f g : G →* H) (b₀ : H) (hc : relCenter f g b₀) :
    ∃ (Φ : RelCl f g → RelCl f f) (Ψ : RelCl f f → RelCl f g),
      (∀ x : H, Φ (Quot.mk _ x) = Quot.mk _ (x * b₀)) ∧
      (∀ q : RelCl f g, Ψ (Φ q) = q) ∧
      (∀ q : RelCl f f, Φ (Ψ q) = q) := by
  have hg : ∀ a, g a = b₀ * f a * b₀⁻¹ := by
    intro a
    rw [hc a, mul_inv_cancel_right]
  refine ⟨Quot.lift (fun x => Quot.mk (relConj f f) (x * b₀)) ?_,
    Quot.lift (fun x => Quot.mk (relConj f g) (x * b₀⁻¹)) ?_, fun x => rfl, ?_, ?_⟩
  · rintro x y ⟨a, h⟩
    show Quot.mk (relConj f f) (x * b₀) = Quot.mk (relConj f f) (y * b₀)
    apply Quot.sound
    refine ⟨a, ?_⟩
    subst h
    rw [hg a]
    group
  · rintro x y ⟨a, h⟩
    show Quot.mk (relConj f g) (x * b₀⁻¹) = Quot.mk (relConj f g) (y * b₀⁻¹)
    apply Quot.sound
    refine ⟨a, ?_⟩
    subst h
    rw [hg a]
    group
  · apply Quot.ind
    intro x
    show Quot.mk (relConj f g) (x * b₀ * b₀⁻¹) = Quot.mk (relConj f g) x
    rw [mul_inv_cancel_right]
  · apply Quot.ind
    intro x
    show Quot.mk (relConj f f) (x * b₀⁻¹ * b₀) = Quot.mk (relConj f f) x
    rw [inv_mul_cancel_right]

theorem p4b {G H : Type*} [Group G] [Group H] (f g : G →* H) (b₀ : H) (hc : relCenter f g b₀) :
    ∃ (Φ : RelCl f g → RelCl g g) (Ψ : RelCl g g → RelCl f g),
      (∀ x : H, Φ (Quot.mk _ x) = Quot.mk _ (b₀ * x)) ∧
      (∀ q : RelCl f g, Ψ (Φ q) = q) ∧
      (∀ q : RelCl g g, Φ (Ψ q) = q) := by
  have hg : ∀ a, g a = b₀ * f a * b₀⁻¹ := by
    intro a
    rw [hc a, mul_inv_cancel_right]
  refine ⟨Quot.lift (fun x => Quot.mk (relConj g g) (b₀ * x)) ?_,
    Quot.lift (fun x => Quot.mk (relConj f g) (b₀⁻¹ * x)) ?_, fun x => rfl, ?_, ?_⟩
  · rintro x y ⟨a, h⟩
    show Quot.mk (relConj g g) (b₀ * x) = Quot.mk (relConj g g) (b₀ * y)
    apply Quot.sound
    refine ⟨a, ?_⟩
    subst h
    rw [hg a]
    group
  · rintro x y ⟨a, h⟩
    show Quot.mk (relConj f g) (b₀⁻¹ * x) = Quot.mk (relConj f g) (b₀⁻¹ * y)
    apply Quot.sound
    refine ⟨a, ?_⟩
    subst h
    rw [hg a]
    group
  · apply Quot.ind
    intro x
    show Quot.mk (relConj f g) (b₀⁻¹ * (b₀ * x)) = Quot.mk (relConj f g) x
    rw [inv_mul_cancel_left]
  · apply Quot.ind
    intro x
    show Quot.mk (relConj g g) (b₀ * (b₀⁻¹ * x)) = Quot.mk (relConj g g) x
    rw [mul_inv_cancel_left]

theorem lift_iff {G H X : Type*} [Group G] [Group H] (f g : G →* H) (χ : H → X) :
    (∃ χ' : RelCl f g → X, ∀ b : H, χ' (Quot.mk _ b) = χ b) ↔
      (∀ (a : G) (b : H), χ (b * g a) = χ (f a * b)) := by
  constructor
  · rintro ⟨χ', hχ'⟩ a b
    have e : Quot.mk (relConj f g) (f a * b) = Quot.mk (relConj f g) (b * g a) := by
      apply Quot.sound
      refine ⟨a, ?_⟩
      group
    rw [← hχ', ← hχ', e]
  · intro hχ
    refine ⟨Quot.lift χ ?_, fun b => rfl⟩
    rintro x y ⟨a, h⟩
    subst h
    have t := hχ a ((f a)⁻¹ * x)
    rw [mul_inv_cancel_left] at t
    exact t.symm

theorem map_cl {G H K : Type*} [Group G] [Group H] [Group K] (f g : G →* H) (ψ : H →* K) :
    ∃ map : RelCl f g → RelCl (ψ.comp f) (ψ.comp g),
      ∀ b : H, map (Quot.mk _ b) = Quot.mk _ (ψ b) := by
  refine ⟨Quot.lift (fun b => Quot.mk (relConj (ψ.comp f) (ψ.comp g)) (ψ b)) ?_, fun b => rfl⟩
  rintro x y ⟨a, h⟩
  show Quot.mk (relConj (ψ.comp f) (ψ.comp g)) (ψ x) =
    Quot.mk (relConj (ψ.comp f) (ψ.comp g)) (ψ y)
  apply Quot.sound
  refine ⟨a, ?_⟩
  subst h
  show ψ ((f a)⁻¹ * x * g a) = (ψ (f a))⁻¹ * ψ x * ψ (g a)
  rw [map_mul, map_mul, map_inv]

theorem proj_cl {G H G' : Type*} [Group G] [Group H] [Group G'] (f g : G →* H) (α : G' →* G) :
    ∃ proj : RelCl (f.comp α) (g.comp α) → RelCl f g,
      (∀ b : H, proj (Quot.mk _ b) = Quot.mk _ b) ∧ Function.Surjective proj := by
  refine ⟨Quot.lift (fun b => Quot.mk (relConj f g) b) ?_, fun b => rfl, ?_⟩
  · rintro x y ⟨a, h⟩
    show Quot.mk (relConj f g) x = Quot.mk (relConj f g) y
    apply Quot.sound
    exact ⟨α a, h⟩
  · intro q
    revert q
    apply Quot.ind
    intro b
    exact ⟨Quot.mk _ b, rfl⟩

theorem mon_lift_iff {M N X : Type*} [Monoid M] [Monoid N] (f g : M →* N) (χ : N → X) :
    (∃ χ' : MonoidRelCl f g → X, ∀ b : N, χ' (Quot.mk _ b) = χ b) ↔
      (∀ (a : M) (b : N), χ (f a * b) = χ (b * g a)) := by
  constructor
  · rintro ⟨χ', hχ'⟩ a b
    have e : Quot.mk (monoidRelConj f g) (f a * b) = Quot.mk (monoidRelConj f g) (b * g a) := by
      apply Quot.sound
      exact monoidRelConj.step ⟨a, b, rfl, rfl⟩
    rw [← hχ', ← hχ', e]
  · intro hχ
    refine ⟨Quot.lift χ ?_, fun b => rfl⟩
    intro x y hxy
    induction hxy with
    | step h =>
      obtain ⟨a, b, hx, hy⟩ := h
      subst hx
      subst hy
      exact hχ a b
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem mon_iff {G H : Type*} [Group G] [Group H] (f g : G →* H) (x y : H) :
    monoidRelConj f g x y ↔ relConj f g x y := by
  constructor
  · intro h
    induction h with
    | step h =>
      obtain ⟨a, b, hx, hy⟩ := h
      subst hx
      subst hy
      refine ⟨a, ?_⟩
      group
    | refl _ => exact (conj_equiv f g).refl _
    | symm _ ih => exact (conj_equiv f g).symm ih
    | trans _ _ ih1 ih2 => exact (conj_equiv f g).trans ih1 ih2
  · rintro ⟨a, h⟩
    exact monoidRelConj.step ⟨a, (f a)⁻¹ * x, (mul_inv_cancel_left _ _).symm, h⟩

theorem main' : 
    (∀ (G : Type*) [Group G] (b b₁ b₂ : G),
      (relCenter (MonoidHom.id G) (MonoidHom.id G) b ↔ ∀ a : G, a * b = b * a) ∧
      (relConj (MonoidHom.id G) (MonoidHom.id G) b₁ b₂ ↔ ∃ a : G, b₂ = a⁻¹ * b₁ * a) ∧
      (∀ φ : G →* G, relConj (MonoidHom.id G) φ b₁ b₂ ↔ ∃ a : G, b₂ = a⁻¹ * b₁ * φ a)) ∧
    (∀ (G H : Type*) [Group G] [Group H] (f g h : G →* H),
      (∀ b c : H, relCenter f g b → relCenter g h c → relCenter f h (c * b)) ∧
      (∀ b : H, relCenter f g b ↔ relCenter g f b⁻¹) ∧
      (∀ b₁ b₂ : H, relCenter f g b₁ → relCenter f g b₂ →
        relCenter f f (b₁⁻¹ * b₂) ∧ relCenter g g (b₁ * b₂⁻¹)) ∧
      (relCenter f g 1 ↔ f = g)) ∧
    (∀ (G H : Type*) [Group G] [Group H] (f g : G →* H),
      Equivalence (relConj f g) ∧
      (∀ b : H,
        ((f 1)⁻¹ * b * g 1 = b) ∧
        (∀ a₁ a₂ : G, (f a₁)⁻¹ * b * g a₁ = b → (f a₂)⁻¹ * b * g a₂ = b →
          (f (a₁ * a₂))⁻¹ * b * g (a₁ * a₂) = b) ∧
        (∀ a : G, (f a)⁻¹ * b * g a = b → (f a⁻¹)⁻¹ * b * g a⁻¹ = b)) ∧
      (∀ b : H, relCenter g f b ↔ ∀ b' : H, relConj f g b b' → b' = b)) ∧
    (∀ (G H : Type*) [Group G] [Group H] (f g : G →* H) (b₀ : H),
      relCenter f g b₀ →
      (∃ (Φ : RelCl f g → RelCl f f) (Ψ : RelCl f f → RelCl f g),
        (∀ x : H, Φ (Quot.mk _ x) = Quot.mk _ (x * b₀)) ∧
        (∀ q : RelCl f g, Ψ (Φ q) = q) ∧
        (∀ q : RelCl f f, Φ (Ψ q) = q)) ∧
      (∃ (Φ : RelCl f g → RelCl g g) (Ψ : RelCl g g → RelCl f g),
        (∀ x : H, Φ (Quot.mk _ x) = Quot.mk _ (b₀ * x)) ∧
        (∀ q : RelCl f g, Ψ (Φ q) = q) ∧
        (∀ q : RelCl g g, Φ (Ψ q) = q))) ∧
    (∀ (G H K G' X : Type*) [Group G] [Group H] [Group K] [Group G']
        (f g : G →* H) (ψ : H →* K) (α : G' →* G),
      (∀ χ : H → X,
        (∃ χ' : RelCl f g → X, ∀ b : H, χ' (Quot.mk _ b) = χ b) ↔
        (∀ (a : G) (b : H), χ (b * g a) = χ (f a * b))) ∧
      (∀ b : H, relCenter f g b → relCenter (ψ.comp f) (ψ.comp g) (ψ b)) ∧
      (∃ map : RelCl f g → RelCl (ψ.comp f) (ψ.comp g),
        ∀ b : H, map (Quot.mk _ b) = Quot.mk _ (ψ b)) ∧
      (∀ b : H, relCenter f g b → relCenter (f.comp α) (g.comp α) b) ∧
      (∃ proj : RelCl (f.comp α) (g.comp α) → RelCl f g,
        (∀ b : H, proj (Quot.mk _ b) = Quot.mk _ b) ∧ Function.Surjective proj)) ∧
    ((∀ (M N X : Type*) [Monoid M] [Monoid N] (f g h : M →* N),
        (∀ b c : N, relCenter f g b → relCenter g h c → relCenter f h (c * b)) ∧
        (∀ χ : N → X,
          (∃ χ' : MonoidRelCl f g → X, ∀ b : N, χ' (Quot.mk _ b) = χ b) ↔
          (∀ (a : M) (b : N), χ (f a * b) = χ (b * g a)))) ∧
     (∀ (G H : Type*) [Group G] [Group H] (f g : G →* H) (x y : H),
        monoidRelConj f g x y ↔ relConj f g x y))
    := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro G _ b b₁ b₂
    exact ⟨⟨fun h a => (h a).symm, fun h a => (h a).symm⟩, Iff.rfl, fun φ => Iff.rfl⟩
  · intro G H _ _ f g h
    refine ⟨fun b c hb hc => comp_center f g h b c hb hc, fun b => center_inv f g b, ?_,
      center_one f g⟩
    intro b₁ b₂ h1 h2
    exact ⟨comp_center f g f b₂ b₁⁻¹ h2 ((center_inv f g b₁).mp h1),
      comp_center g f g b₂⁻¹ b₁ ((center_inv f g b₂).mp h2) h1⟩
  · intro G H _ _ f g
    exact ⟨conj_equiv f g, fun b => stab f g b, fun b => center_fix f g b⟩
  · intro G H _ _ f g b₀ hc
    exact ⟨p4a f g b₀ hc, p4b f g b₀ hc⟩
  · intro G H K G' X _ _ _ _ f g ψ α
    refine ⟨fun χ => lift_iff f g χ, ?_, map_cl f g ψ, fun b hb a => hb (α a), proj_cl f g α⟩
    intro b hb a
    show ψ b * ψ (f a) = ψ (g a) * ψ b
    rw [← map_mul, ← map_mul, hb a]
  · intro M N X _ _ f g h
    exact ⟨fun b c hb hc => comp_center f g h b c hb hc, fun χ => mon_lift_iff f g χ⟩
  · intro G H _ _ f g x y
    exact mon_iff f g x y

end OMA.MO471017

theorem OMA.solution : type_of% @OMA.S_mo_471017.main := by
  exact OMA.MO471017.main'
