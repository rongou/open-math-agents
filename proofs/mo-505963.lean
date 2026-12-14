import OMAStatements.S_mo_505963
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_505963.Pf

theorem tor_eq {G X : Type} [AddCommGroup G] (T : AddGroupTorsor G X) (x : X) (g h : G)
    (e : T.act g x = T.act h x) : g = h := by
  obtain ⟨k, _, hk⟩ := T.act_free_trans x (T.act g x)
  exact (hk g rfl).trans (hk h e.symm).symm

theorem tor_fix {G X : Type} [AddCommGroup G] (T : AddGroupTorsor G X) (x : X) (g : G) :
    T.act g x = x ↔ g = 0 := by
  constructor
  · intro e; exact tor_eq T x g 0 (by rw [e, T.act_zero])
  · rintro rfl; exact T.act_zero x

theorem tor_bij {G X : Type} [AddCommGroup G] (T : AddGroupTorsor G X) (x : X) :
    Function.Bijective (fun g : G => T.act g x) := by
  refine ⟨fun g h e => tor_eq T x g h e, fun y => ?_⟩
  obtain ⟨k, hk, _⟩ := T.act_free_trans x y
  exact ⟨k, hk⟩

theorem tor_card {G X : Type} [AddCommGroup G] (T : AddGroupTorsor G X) :
    Nat.card X = Nat.card G := by
  obtain ⟨x⟩ := T.nonempty
  exact (Nat.card_congr (Equiv.ofBijective _ (tor_bij T x))).symm

theorem card_ker_range {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) :
    Nat.card A = Nat.card f.ker * Nat.card f.range := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv, mul_comm]

section
variable {H1Z H1_2 H2Z H2_2 H3Z : Type}
    [AddCommGroup H1Z] [AddCommGroup H1_2] [AddCommGroup H2Z]
    [AddCommGroup H2_2] [AddCommGroup H3Z]

theorem p1a (B : BocksteinData H1Z H1_2 H2Z H2_2 H3Z) (w₂ : H2_2) :
    Nonempty (CharLifts B w₂) ↔ B.β₂ w₂ = 0 := by
  constructor
  · rintro ⟨c, hc⟩
    have : B.ρ₂ c ∈ B.β₂.ker := by rw [B.exact_H2_2]; exact ⟨c, rfl⟩
    rw [← hc]; exact this
  · intro h
    have : w₂ ∈ B.β₂.ker := h
    rw [B.exact_H2_2] at this
    obtain ⟨c, hc⟩ := this
    exact ⟨⟨c, hc⟩⟩

theorem p1b (B : BocksteinData H1Z H1_2 H2Z H2_2 H3Z) (w₂ : H2_2) (c₀ : CharLifts B w₂) :
    Function.Bijective (translateCharLift c₀) := by
  constructor
  · intro x y e
    have : c₀.1 + x.1 = c₀.1 + y.1 := congrArg Subtype.val e
    exact Subtype.ext (add_left_cancel this)
  · intro c
    have hm : c.1 - c₀.1 ∈ B.ρ₂.ker := by
      show B.ρ₂ (c.1 - c₀.1) = 0
      rw [map_sub, c.2, c₀.2, sub_self]
    rw [B.exact_H2Z_right] at hm
    refine ⟨⟨_, hm⟩, Subtype.ext ?_⟩
    show c₀.1 + (c.1 - c₀.1) = c.1
    abel

variable {B : BocksteinData H1Z H1_2 H2Z H2_2 H3Z} {w₂ : H2_2}

theorem p2a (S : SpinCSystem B w₂) (c : CharLifts B w₂) (s : S.SpinC)
    (hs : S.detClass s = c) : ∃ ℓ : S.RigidLift c, S.forget c ℓ = s := by
  obtain ⟨ℓ₀⟩ := (S.liftTorsor c).nonempty
  obtain ⟨α, hα, _⟩ := S.spinCTorsor.act_free_trans (S.forget c ℓ₀) s
  have h1 := S.detClass_equivariant α (S.forget c ℓ₀)
  rw [hα, hs, S.forget_detClass] at h1
  have h2 : mul2 H2Z α = 0 := by
    have := congrArg (· - c.1) h1
    simpa using this.symm
  have h3 : α ∈ (mul2 H2Z).ker := h2
  rw [B.exact_H2Z_left] at h3
  obtain ⟨η, hη⟩ := h3
  refine ⟨(S.liftTorsor c).act η ℓ₀, ?_⟩
  rw [S.forget_equivariant, hη, hα]

theorem p2c (S : SpinCSystem B w₂) (c : CharLifts B w₂) (ℓ : S.RigidLift c) (η : H1_2) :
    S.forget c ((S.liftTorsor c).act η ℓ) = S.forget c ℓ ↔ η ∈ B.β₁.ker := by
  rw [S.forget_equivariant, tor_fix]
  rfl

theorem p2b (S : SpinCSystem B w₂) (c : CharLifts B w₂) (ℓ₁ ℓ₂ : S.RigidLift c) :
    S.forget c ℓ₁ = S.forget c ℓ₂ ↔ ∃ α : H1Z, (S.liftTorsor c).act (B.ρ₁ α) ℓ₁ = ℓ₂ := by
  obtain ⟨η, hη, hu⟩ := (S.liftTorsor c).act_free_trans ℓ₁ ℓ₂
  subst hη
  rw [eq_comm, p2c, B.exact_H1_2]
  constructor
  · rintro ⟨α, rfl⟩; exact ⟨α, rfl⟩
  · rintro ⟨α, hα⟩
    exact ⟨α, tor_eq _ ℓ₁ _ _ hα⟩

theorem p3a (S : SpinCSystem B w₂) : Function.Bijective (totalForgetQuot S) := by
  constructor
  · rintro ⟨c₁, q₁⟩ ⟨c₂, q₂⟩ e
    induction q₁ using Quotient.inductionOn with | h ℓ₁ => ?_
    induction q₂ using Quotient.inductionOn with | h ℓ₂ => ?_
    have e' : S.forget c₁ ℓ₁ = S.forget c₂ ℓ₂ := e
    have hc : c₁ = c₂ := by
      rw [← S.forget_detClass c₁ ℓ₁, ← S.forget_detClass c₂ ℓ₂, e']
    subst hc
    have := (p2b S c₁ ℓ₁ ℓ₂).1 e'
    have hq : (⟦ℓ₁⟧ : GaugeQuotient S c₁) = ⟦ℓ₂⟧ := Quotient.sound this
    rw [hq]
  · intro s
    obtain ⟨ℓ, hℓ⟩ := p2a S (S.detClass s) s rfl
    exact ⟨⟨S.detClass s, ⟦ℓ⟧⟩, hℓ⟩

theorem p3b (S : SpinCSystem B w₂) (s : S.SpinC) (ℓ₀ : S.RigidLift (S.detClass s))
    (hℓ₀ : S.forget (S.detClass s) ℓ₀ = s) : Function.Bijective (fiberParam S s ℓ₀ hℓ₀) := by
  constructor
  · intro η₁ η₂ e
    have e1 := congrArg Subtype.val e
    simp only [fiberParam, Sigma.mk.injEq, heq_eq_eq, true_and] at e1
    exact Subtype.ext (tor_eq _ ℓ₀ _ _ e1)
  · rintro ⟨⟨c, ℓ⟩, h⟩
    have h' : S.forget c ℓ = s := h
    have hc : S.detClass s = c := by rw [← h', S.forget_detClass]
    subst hc
    obtain ⟨η, hη, _⟩ := (S.liftTorsor (S.detClass s)).act_free_trans ℓ₀ ℓ
    subst hη
    have hk : η ∈ B.β₁.ker := by
      rw [← p2c S _ ℓ₀ η, h', hℓ₀]
    exact ⟨⟨η, hk⟩, rfl⟩

theorem p4a [Finite H1_2] [Finite H2Z] (B : BocksteinData H1Z H1_2 H2Z H2_2 H3Z) :
    Nat.card H1_2 * Nat.card (mul2 H2Z).range = Nat.card H2Z * Nat.card B.β₁.ker := by
  rw [card_ker_range B.β₁, card_ker_range (mul2 H2Z), ← B.exact_H2Z_left]
  ring

theorem p4b [Finite H1_2] [Finite H2Z] (B : BocksteinData H1Z H1_2 H2Z H2_2 H3Z) :
    Nat.card (H1_2 ⧸ B.ρ₁.range) * Nat.card (mul2 H2Z).range = Nat.card H2Z := by
  rw [← B.exact_H1_2, Nat.card_congr (QuotientAddGroup.quotientKerEquivRange B.β₁).toEquiv,
    ← B.exact_H2Z_left, card_ker_range (mul2 H2Z) (B := H2Z)]

theorem p4c [Finite H1_2] [Finite H2Z] (S : SpinCSystem B w₂) :
    Nat.card (Σ c : CharLifts B w₂, S.RigidLift c) = Nat.card S.SpinC * Nat.card B.β₁.ker := by
  obtain ⟨s⟩ := S.spinCTorsor.nonempty
  have e1 : (Σ c : CharLifts B w₂, S.RigidLift c) ≃ (Σ _ : CharLifts B w₂, H1_2) :=
    Equiv.sigmaCongrRight fun c =>
      (Equiv.ofBijective _ (tor_bij (S.liftTorsor c) (S.liftTorsor c).nonempty.some)).symm
  rw [Nat.card_congr (e1.trans (Equiv.sigmaEquivProd _ _)), Nat.card_prod,
    ← Nat.card_congr (Equiv.ofBijective _ (p1b B w₂ (S.detClass s))), tor_card S.spinCTorsor,
    mul_comm, p4a B]

theorem p4d (S : SpinCSystem B w₂) :
    Nat.card (Σ c : CharLifts B w₂, GaugeQuotient S c) = Nat.card S.SpinC :=
  Nat.card_congr (Equiv.ofBijective _ (p3a S))

end

abbrev G := ZMod 2 × ZMod 4

def fm : G →+ G where
  toFun x := (x.1, 2 * x.2)
  map_zero' := by decide
  map_add' x y := by ext <;> simp [mul_add]

theorem ker_fm : fm.ker = (mul2 G).range := by
  ext x
  show fm x = 0 ↔ ∃ y, y + y = x
  revert x
  decide

theorem ker_m2 : (mul2 G).ker = fm.range := by
  ext x
  show x + x = 0 ↔ ∃ y, fm y = x
  revert x
  decide

def BD : BocksteinData G G G G G where
  ρ₁ := mul2 G
  β₁ := fm
  ρ₂ := fm
  β₂ := mul2 G
  exact_H1_2 := ker_fm
  exact_H2Z_left := ker_m2
  exact_H2Z_right := ker_fm
  exact_H2_2 := ker_m2

theorem fm_m2 (x : G) : fm (x + x) = 0 := by
  have : x + x ∈ fm.ker := by rw [ker_fm]; exact ⟨x, rfl⟩
  exact this

theorem m2_fm (x : G) : fm x + fm x = 0 := by
  have : fm x ∈ (mul2 G).ker := by rw [ker_m2]; exact ⟨x, rfl⟩
  exact this

def addTor : AddGroupTorsor G G where
  act g x := g + x
  nonempty := ⟨0⟩
  act_zero x := zero_add x
  act_add a b x := add_assoc a b x
  act_free_trans x y := ⟨y - x, sub_add_cancel y x, fun g h => by rw [← h]; abel⟩

theorem half (c : CharLifts BD 0) : ∃ s : G, s + s = c.1 := by
  have : c.1 ∈ fm.ker := c.2
  rw [ker_fm] at this
  exact this

noncomputable def SS : SpinCSystem BD 0 where
  SpinC := G
  spinCTorsor := addTor
  detClass s := ⟨s + s, fm_m2 s⟩
  detClass_equivariant a s := by
    show (a + s) + (a + s) = (a + a) + (s + s)
    abel
  RigidLift _ := G
  liftTorsor _ := addTor
  forget c ℓ := fm ℓ + (half c).choose
  forget_detClass c ℓ := by
    apply Subtype.ext
    show (fm ℓ + (half c).choose) + (fm ℓ + (half c).choose) = c.1
    have h := (half c).choose_spec
    rw [add_add_add_comm, m2_fm, zero_add, h]
  forget_equivariant c η ℓ := by
    show fm (η + ℓ) + (half c).choose = fm η + (fm ℓ + (half c).choose)
    rw [map_add, add_assoc]

theorem cardG : Nat.card G = 8 := by
  rw [Nat.card_eq_fintype_card]; rfl

theorem card_ker_fm : Nat.card fm.ker = 2 := by
  have : Nat.card fm.ker = Nat.card {x : G // fm x = 0} := rfl
  rw [this, Nat.card_eq_fintype_card]
  decide

theorem card_range_fm : Nat.card fm.range = 4 := by
  have := card_ker_range fm
  rw [cardG, card_ker_fm] at this
  omega

theorem p5 : ∃ (H1Z H1_2 H2Z H2_2 H3Z : Type)
      (_ : AddCommGroup H1Z) (_ : AddCommGroup H1_2) (_ : AddCommGroup H2Z)
      (_ : AddCommGroup H2_2) (_ : AddCommGroup H3Z)
      (_ : Fintype H1_2) (_ : Fintype H2Z)
      (B : BocksteinData H1Z H1_2 H2Z H2_2 H3Z) (w₂ : H2_2)
      (S : SpinCSystem B w₂),
      Nat.card S.SpinC = 8 ∧
      Nat.card (mul2 H2Z).range = 2 ∧
      Nat.card B.β₁.ker = 2 ∧
      Nat.card B.β₁.range = 4 ∧
      Nat.card (Σ c : CharLifts B w₂, S.RigidLift c) = 16 ∧
      Nat.card (Σ c : CharLifts B w₂, GaugeQuotient S c) = 8 := by
  refine ⟨G, G, G, G, G, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, BD, 0, SS, cardG, ?_, card_ker_fm,
    card_range_fm, ?_, ?_⟩
  · rw [← ker_fm]; exact card_ker_fm
  · rw [p4c SS]; show Nat.card G * Nat.card fm.ker = 16
    rw [cardG, card_ker_fm]
  · rw [p4d SS]; exact cardG

end OMA.S_mo_505963.Pf

open OMA.S_mo_505963.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_505963.main := by
  refine ⟨fun _ _ _ _ _ _ _ _ _ _ B w₂ => ⟨p1a B w₂, p1b B w₂⟩,
    fun _ _ _ _ _ _ _ _ _ _ B w₂ S c => ⟨p2a S c, p2b S c, p2c S c⟩,
    fun _ _ _ _ _ _ _ _ _ _ B w₂ S => ⟨p3a S, p3b S⟩,
    fun _ _ _ _ _ _ _ _ _ _ _ _ B w₂ S => ⟨p4a B, p4b B, p4c S, p4d S, tor_card S.spinCTorsor⟩,
    p5⟩
