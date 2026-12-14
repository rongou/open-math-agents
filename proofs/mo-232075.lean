import OMAStatements.S_mo_232075
import Mathlib

-- Problem: mo-232075
-- Upstream: https://mathoverflow.net/questions/232075
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.P232075
open OMA.S_mo_232075

theorem hom_one {A B : Type*} [Group A] [Group B] (φ : GrpHom A B) : φ.toFun 1 = 1 := by
  have h := φ.map_mul 1 1
  rw [one_mul] at h
  simpa using h

theorem hom_inv {A B : Type*} [Group A] [Group B] (φ : GrpHom A B) (x : A) :
    φ.toFun x⁻¹ = (φ.toFun x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← φ.map_mul, inv_mul_cancel, hom_one]

theorem iso_inv_mul {A B : Type*} [Group A] [Group B] (θ : GrpIso A B) (x y : B) :
    θ.invFun (x * y) = θ.invFun x * θ.invFun y := by
  have h : θ.toFun (θ.invFun (x * y)) = θ.toFun (θ.invFun x * θ.invFun y) := by
    rw [θ.right_inv, θ.map_mul, θ.right_inv, θ.right_inv]
  have h' := congrArg θ.invFun h
  rw [θ.left_inv, θ.left_inv] at h'
  exact h'

def isoSymm {A B : Type*} [Group A] [Group B] (θ : GrpIso A B) : GrpIso B A :=
  ⟨θ.invFun, θ.toFun, θ.right_inv, θ.left_inv, iso_inv_mul θ⟩

def pgHom {P A : Type*} [Group P] [Group A] (α : PiGroup P A) (g : P) : GrpHom A A :=
  ⟨α.act g, α.act_hom g⟩

theorem pg_cancel {P A : Type*} [Group P] [Group A] (α : PiGroup P A) (g : P) (x : A) :
    α.act g⁻¹ (α.act g x) = x := by
  rw [← α.act_mul, inv_mul_cancel, α.act_one]

theorem part1 (K E P : Type) [Group K] [Group E] [Group P]
    (S : DoublySplitExact K E P) (α₁ α₂ : PiGroup P K)
    (h₁ : InducedBySplitting S.ι S.σ₁ α₁) (h₂ : InducedBySplitting S.ι S.σ₂ α₂) (g : P) :
    ∃ c : K, ∀ k : K, α₂.act g k = c * α₁.act g k * c⁻¹ := by
  have hq : S.q.toFun (S.σ₂.toFun g * (S.σ₁.toFun g)⁻¹) = 1 := by
    rw [S.q.map_mul, hom_inv, S.sec₁, S.sec₂, mul_inv_cancel]
  obtain ⟨c, hc⟩ := (S.exact _).mp hq
  refine ⟨c, fun k => S.ι_inj _ _ ?_⟩
  rw [S.ι.map_mul, S.ι.map_mul, hom_inv, h₁, h₂, hc]
  group

theorem push_act {P A B G : Type*} [Group P] [Group A] [Group B] [Group G]
    (α : PiGroup P A) (β : PiGroup P B) (γ : PiGroup P G)
    (θ : GrpIso A B) (hθ : InnerEquiv α β θ) (g : P) (φ : GrpHom A G) :
    InnerRel B G (pushHom θ (homPiAct α γ g φ)) (homPiAct β γ g (pushHom θ φ)) := by
  obtain ⟨c, hc⟩ := hθ g⁻¹
  refine ⟨β.act g c, fun x => ?_⟩
  show γ.act g (φ.toFun (θ.invFun (β.act g⁻¹ x))) =
    γ.act g (φ.toFun (α.act g⁻¹ (θ.invFun ((β.act g c)⁻¹ * x * β.act g c))))
  congr 2
  have key := hc (θ.invFun ((β.act g c)⁻¹ * x * β.act g c))
  rw [θ.right_inv] at key
  have key' := congrArg θ.invFun key
  rw [θ.left_inv] at key'
  rw [key']
  congr 1
  have e1 := hom_inv (pgHom β g⁻¹) (β.act g c)
  have e2 := (pgHom β g⁻¹).map_mul
  simp only [pgHom] at e1 e2
  rw [e2, e2, e1, pg_cancel]
  group

theorem part2 (P A B G : Type) [Group P] [Group A] [Group B] [Group G]
    (α : PiGroup P A) (β : PiGroup P B) (γ : PiGroup P G)
    (θ : GrpIso A B) (hθ : InnerEquiv α β θ) :
    (∃ F : PiSetIso (homQuotAct α γ) (homQuotAct β γ), F.toFun = pushHomQuot θ) ∧
    (∃ F : PiSetIso (surjHomQuotAct α γ) (surjHomQuotAct β γ), F.toFun = pushSurjHomQuot θ) ∧
    (∀ (θ' : GrpIso A B),
      (∃ b₀ : B, ∀ a : A, θ'.toFun a = b₀ * θ.toFun a * b₀⁻¹) →
      pushHomQuot θ' = pushHomQuot (G := G) θ ∧
      pushSurjHomQuot θ' = pushSurjHomQuot (G := G) θ) := by
  refine ⟨⟨⟨pushHomQuot θ, pushHomQuot (isoSymm θ), ?_, ?_, ?_⟩, rfl⟩,
    ⟨⟨pushSurjHomQuot θ, pushSurjHomQuot (isoSymm θ), ?_, ?_, ?_⟩, rfl⟩, ?_⟩
  · intro x
    induction x using Quot.ind with
    | mk φ =>
      apply Quot.sound
      refine ⟨1, fun y => ?_⟩
      show φ.toFun y = φ.toFun (θ.invFun (θ.toFun (1⁻¹ * y * 1)))
      rw [θ.left_inv]; simp
  · intro x
    induction x using Quot.ind with
    | mk φ =>
      apply Quot.sound
      refine ⟨1, fun y => ?_⟩
      show φ.toFun y = φ.toFun (θ.toFun (θ.invFun (1⁻¹ * y * 1)))
      rw [θ.right_inv]; simp
  · intro g x
    induction x using Quot.ind with
    | mk φ => exact Quot.sound (push_act α β γ θ hθ g φ)
  · intro x
    induction x using Quot.ind with
    | mk φ =>
      apply Quot.sound
      refine ⟨1, fun y => ?_⟩
      show φ.toFun y = φ.toFun (θ.invFun (θ.toFun (1⁻¹ * y * 1)))
      rw [θ.left_inv]; simp
  · intro x
    induction x using Quot.ind with
    | mk φ =>
      apply Quot.sound
      refine ⟨1, fun y => ?_⟩
      show φ.toFun y = φ.toFun (θ.toFun (θ.invFun (1⁻¹ * y * 1)))
      rw [θ.right_inv]; simp
  · intro g x
    induction x using Quot.ind with
    | mk φ => exact Quot.sound (push_act α β γ θ hθ g φ.toGrpHom)
  · rintro θ' ⟨b₀, hb⟩
    have hinv : ∀ z : B, θ'.invFun z = θ.invFun (b₀⁻¹ * z * b₀) := by
      intro z
      have h : θ'.toFun (θ.invFun (b₀⁻¹ * z * b₀)) = θ'.toFun (θ'.invFun z) := by
        rw [hb, θ.right_inv, θ'.right_inv]; group
      have h' := congrArg θ'.invFun h
      rw [θ'.left_inv, θ'.left_inv] at h'
      exact h'.symm
    constructor
    · funext x
      induction x using Quot.ind with
      | mk φ =>
        apply Quot.sound
        refine ⟨b₀⁻¹, fun y => ?_⟩
        show φ.toFun (θ.invFun y) = φ.toFun (θ'.invFun (b₀⁻¹⁻¹ * y * b₀⁻¹))
        rw [hinv]; congr 2; group
    · funext x
      induction x using Quot.ind with
      | mk φ =>
        apply Quot.sound
        refine ⟨b₀⁻¹, fun y => ?_⟩
        show φ.toFun (θ.invFun y) = φ.toFun (θ'.invFun (b₀⁻¹⁻¹ * y * b₀⁻¹))
        rw [hinv]; congr 2; group

def idIso (A : Type*) [Group A] : GrpIso A A :=
  ⟨id, id, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

abbrev S3 := Equiv.Perm (Fin 3)

def trivPG (P A : Type*) [Group P] [Group A] : PiGroup P A :=
  ⟨fun _ a => a, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

def conjPG : PiGroup S3 S3 :=
  ⟨fun g a => g * a * g⁻¹, fun a => by group, fun g h a => by group, fun g a b => by group⟩

theorem part3 : ∃ (P K : Type) (_ : Group P) (_ : Group K)
        (α β : PiGroup P K),
        (¬ Nonempty (PiGroupIso α β)) ∧
        (∀ g : P, ∃ c : K, ∀ k : K, β.act g k = c * α.act g k * c⁻¹) ∧
        (∀ (G : Type) [Group G] (γ : PiGroup P G),
          Nonempty (PiSetIso (surjHomQuotAct α γ) (surjHomQuotAct β γ))) := by
  refine ⟨S3, S3, inferInstance, inferInstance, trivPG S3 S3, conjPG, ?_, ?_, ?_⟩
  · rintro ⟨F⟩
    have h := F.map_act (Equiv.swap 1 2) (F.invFun (Equiv.swap 0 1))
    have h2 : F.toFun ((trivPG S3 S3).act (Equiv.swap 1 2) (F.invFun (Equiv.swap 0 1))) =
        Equiv.swap 0 1 := F.right_inv _
    rw [h2, F.right_inv] at h
    revert h
    decide
  · intro g
    exact ⟨g, fun k => rfl⟩
  · intro G _ γ
    have hθ : InnerEquiv (trivPG S3 S3) conjPG (idIso S3) := by
      intro g
      refine ⟨g⁻¹, fun a => ?_⟩
      show a = g⁻¹ * (g * a * g⁻¹) * g⁻¹⁻¹
      group
    obtain ⟨F, -⟩ := (part2 S3 S3 S3 G (trivPG S3 S3) conjPG γ (idIso S3) hθ).2.1
    exact ⟨F⟩

abbrev Z3 := Multiplicative (ZMod 3)
abbrev Z2 := Multiplicative (ZMod 2)

def negPG : PiGroup Z2 Z3 :=
  ⟨fun g a => if g = 1 then a else a⁻¹, by decide, by decide, by decide⟩

theorem part4 : ∃ (P K : Type) (_ : Group P) (_ : Group K)
        (α β γ : PiGroup P K),
        (∀ x y : K, x * y = y * x) ∧
        (¬ Nonempty (PiSetIso (surjHomQuotAct α γ) (surjHomQuotAct β γ))) := by
  refine ⟨Z2, Z3, inferInstance, inferInstance, trivPG Z2 Z3, negPG, trivPG Z2 Z3,
    by decide, ?_⟩
  rintro ⟨F⟩
  have abel : ∀ x y : Z3, x * y = y * x := by decide
  have key : ∀ x : Z3, x = 1 ∨ x = Multiplicative.ofAdd 1 ∨ x = Multiplicative.ofAdd 2 := by
    decide
  let ev : SurjHomQuot Z3 Z3 → Z3 := Quot.lift (fun ψ => ψ.toFun (Multiplicative.ofAdd 1)) (by
    rintro φ ψ ⟨a, ha⟩
    show φ.toFun _ = ψ.toFun _
    rw [ha, abel a⁻¹, inv_mul_cancel_right])
  let g : Z2 := Multiplicative.ofAdd 1
  have hne : g⁻¹ ≠ 1 := by decide
  have hflip : ∀ y, ev (surjHomQuotAct negPG (trivPG Z2 Z3) g y) = (ev y)⁻¹ := by
    intro y
    induction y using Quot.ind with
    | mk ψ =>
      show ψ.toFun (if g⁻¹ = 1 then Multiplicative.ofAdd (1 : ZMod 3)
        else (Multiplicative.ofAdd (1 : ZMod 3))⁻¹) = (ψ.toFun (Multiplicative.ofAdd 1))⁻¹
      rw [if_neg hne]
      exact hom_inv ψ.toGrpHom _
  have hnot : ∀ y, ev y ≠ (ev y)⁻¹ := by
    intro y
    induction y using Quot.ind with
    | mk ψ =>
      show ψ.toFun (Multiplicative.ofAdd 1) ≠ (ψ.toFun (Multiplicative.ofAdd 1))⁻¹
      intro h
      have h1 : ψ.toFun (Multiplicative.ofAdd 1) = 1 := by
        revert h; generalize ψ.toFun (Multiplicative.ofAdd 1) = v; revert v; decide
      have h0 := hom_one ψ.toGrpHom
      have h2 := ψ.map_mul (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
      rw [h1, one_mul] at h2
      have h2' : ψ.toFun (Multiplicative.ofAdd 2) = 1 := h2
      obtain ⟨x, hx⟩ := ψ.surj (Multiplicative.ofAdd 1)
      rcases key x with rfl | rfl | rfl
      · rw [show ψ.toFun 1 = 1 from h0] at hx; exact absurd hx (by decide)
      · rw [h1] at hx; exact absurd hx (by decide)
      · rw [h2'] at hx; exact absurd hx (by decide)
  have hfix : ∀ x, surjHomQuotAct (trivPG Z2 Z3) (trivPG Z2 Z3) g x = x := by
    intro x
    induction x using Quot.ind with
    | mk ψ => rfl
  obtain ⟨x⟩ : Nonempty (SurjHomQuot Z3 Z3) :=
    ⟨Quot.mk _ ⟨⟨id, fun _ _ => rfl⟩, fun y => ⟨y, rfl⟩⟩⟩
  have h := F.map_act g x
  rw [hfix] at h
  apply hnot (F.toFun x)
  rw [← hflip, ← h]

end OMA.P232075

theorem OMA.solution : type_of% @OMA.S_mo_232075.main := by
  refine ⟨?_, ?_, OMA.P232075.part3, OMA.P232075.part4⟩
  · intro K E P _ _ _ S α₁ α₂ h₁ h₂ g
    exact OMA.P232075.part1 K E P S α₁ α₂ h₁ h₂ g
  · intro P A B G _ _ _ _ α β γ θ hθ
    exact OMA.P232075.part2 P A B G α β γ θ hθ
