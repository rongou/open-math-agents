import OMAStatements.S_mo_65360
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_65360

namespace X65

abbrev grp {α : Type} (G : GroupData α) : Group α :=
  @Group.ofLeftAxioms α ⟨G.mul⟩ ⟨G.inv⟩ ⟨G.one⟩ G.mul_assoc G.one_mul G.mul_left_inv

section
variable {α : Type} (G : GroupData α)

theorem mul_inv' (x : α) : G.mul x (G.inv x) = G.one := @mul_inv_cancel α (grp G) x
theorem inv_one' : G.inv G.one = G.one := by letI := grp G; exact inv_one
theorem inv_inv' (x : α) : G.inv (G.inv x) = x := @inv_inv α (grp G).toDivisionMonoid.toInvolutiveInv x
theorem mul_inv_rev' (x y : α) : G.inv (G.mul x y) = G.mul (G.inv y) (G.inv x) :=
  @mul_inv_rev α (grp G).toDivisionMonoid x y
theorem inv_mul_cancel_left' (x y : α) : G.mul (G.inv x) (G.mul x y) = y :=
  @inv_mul_cancel_left α (grp G) x y
theorem mul_inv_cancel_left' (x y : α) : G.mul x (G.mul (G.inv x) y) = y :=
  @mul_inv_cancel_left α (grp G) x y
theorem eq_one_of_mul_self' (a : α) (h : G.mul a a = a) : a = G.one := by
  have := congrArg (G.mul (G.inv a)) h
  rwa [inv_mul_cancel_left', G.mul_left_inv] at this
theorem eq_inv_of_mul_eq_one' (a b : α) (h : G.mul a b = G.one) : a = G.inv b := by
  have := congrArg (fun z => G.mul z (G.inv b)) h
  simp only [G.mul_assoc, mul_inv', G.mul_one, G.one_mul] at this
  exact this

theorem part3 (H : α → Prop) (hH : IsSubgroup G H) (hp : ∃ x, ¬ H x) :
    IsMaximalSubgroup G H ↔ IsPrimitiveCosetAction G H := by
  constructor
  · rintro ⟨-, -, hmax⟩ R ⟨hr, hs, ht, hl, hc⟩ ⟨x, y, hxy, hn⟩
    have hK : IsSubgroup G (fun g => R G.one g) := by
      refine ⟨hr _, fun a b ha hb => ?_, fun a ha => ?_⟩
      · have := hl a _ _ hb; rw [G.mul_one] at this; exact ht _ _ _ ha this
      · have := hl (G.inv a) _ _ ha; rw [G.mul_one, G.mul_left_inv] at this; exact hs _ _ this
    have hall := hmax _ hK (fun h hh => by have := hc G.one h hh; rwa [G.one_mul] at this)
      ⟨G.mul (G.inv x) y, by have := hl (G.inv x) _ _ hxy; rwa [G.mul_left_inv] at this, hn⟩
    intro a b
    have := hl a _ _ (hall (G.mul (G.inv a) b))
    rwa [G.mul_one, mul_inv_cancel_left'] at this
  · intro hP
    refine ⟨hH, hp, fun K hK hHK ⟨k, hk, hnk⟩ => ?_⟩
    have hRc : IsCosetCongruence G H (fun x y => K (G.mul (G.inv x) y)) := by
      refine ⟨fun x => ?_, fun x y h => ?_, fun x y z h1 h2 => ?_, fun g x y h => ?_, fun x h hh => ?_⟩
      · show K (G.mul (G.inv x) x); rw [G.mul_left_inv]; exact hK.1
      · have := hK.2.2 _ h; rwa [mul_inv_rev', inv_inv'] at this
      · have := hK.2.1 _ _ h1 h2; rwa [G.mul_assoc, mul_inv_cancel_left'] at this
      · show K (G.mul (G.inv (G.mul g x)) (G.mul g y))
        rwa [mul_inv_rev', G.mul_assoc, inv_mul_cancel_left']
      · show K (G.mul (G.inv x) (G.mul x h)); rw [inv_mul_cancel_left']; exact hHK _ hh
    have hall := hP _ hRc ⟨G.one, k, by show K _; rwa [inv_one', G.one_mul],
      by rwa [inv_one', G.one_mul]⟩
    intro x
    have := hall G.one x
    simp only [inv_one', G.one_mul] at this
    exact this

theorem part4 {X : Type} (A : GroupAction G X) (h2 : IsTwoTransitive G X A) (x0 x1 : X)
    (h01 : x0 ≠ x1) : IsMaximalSubgroup G (fun g => A.act g x0 = x0) := by
  have actinv : ∀ g x, A.act (G.inv g) (A.act g x) = x := by
    intro g x; rw [← A.act_mul, G.mul_left_inv, A.act_one]
  refine ⟨⟨A.act_one _, fun a b ha hb => by simp only [A.act_mul, hb, ha], fun a ha => by
      have := actinv a x0; rwa [ha] at this⟩, ?_, ?_⟩
  · obtain ⟨g, hg1, -⟩ := h2 x0 x1 x1 x0 h01 (Ne.symm h01)
    exact ⟨g, fun e => h01 (by rw [← hg1, e])⟩
  · rintro K hK hHK ⟨k, hk, hnk⟩ g
    by_cases hg : A.act g x0 = x0
    · exact hHK _ hg
    obtain ⟨h, hh1, hh2⟩ := h2 x0 (A.act k x0) x0 (A.act g x0) (fun e => hnk e.symm)
      (fun e => hg e.symm)
    have hs : K (G.mul (G.inv g) (G.mul h k)) := hHK _ (by
      show A.act _ x0 = x0
      rw [A.act_mul, A.act_mul, hh2, actinv])
    have hhk : K (G.mul h k) := hK.2.1 _ _ (hHK _ hh1) hk
    have := hK.2.1 _ _ hhk (hK.2.2 _ hs)
    rwa [mul_inv_rev', inv_inv', mul_inv_cancel_left'] at this

theorem part2 {β : Type} (Q : GroupData β) (π : SurjHom G Q) (H : α → Prop)
    (hH : IsSubgroup G H) (hker : ∀ x, π.toFun x = Q.one → H x) :
    IsMaximalSubgroup G H ↔ IsMaximalSubgroup Q (fun q => ∃ x, H x ∧ π.toFun x = q) := by
  have p1 : π.toFun G.one = Q.one := eq_one_of_mul_self' Q _ (by rw [← π.map_mul, G.one_mul])
  have pinv : ∀ x, π.toFun (G.inv x) = Q.inv (π.toFun x) := fun x =>
    eq_inv_of_mul_eq_one' Q _ _ (by rw [← π.map_mul, G.mul_left_inv, p1])
  have key : ∀ x, (∃ h, H h ∧ π.toFun h = π.toFun x) → H x := by
    rintro x ⟨h, hh, e⟩
    have : H (G.mul (G.inv h) x) := hker _ (by rw [π.map_mul, pinv, e, Q.mul_left_inv])
    have := hH.2.1 _ _ hh this
    rwa [mul_inv_cancel_left'] at this
  constructor
  · rintro ⟨-, ⟨x, hx⟩, hmax⟩
    refine ⟨⟨⟨G.one, hH.1, p1⟩, ?_, ?_⟩, ⟨π.toFun x, fun h => hx (key x h)⟩, ?_⟩
    · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨_, hH.2.1 _ _ ha hb, π.map_mul _ _⟩
    · rintro _ ⟨a, ha, rfl⟩; exact ⟨_, hH.2.2 _ ha, pinv _⟩
    · rintro K' hK' hHK ⟨q, hq, hnq⟩
      have hK : IsSubgroup G (fun x => K' (π.toFun x)) :=
        ⟨by simp only [p1]; exact hK'.1, fun a b ha hb => by simp only [π.map_mul]; exact hK'.2.1 _ _ ha hb,
          fun a ha => by simp only [pinv]; exact hK'.2.2 _ ha⟩
      obtain ⟨x, rfl⟩ := π.surj q
      have := hmax _ hK (fun h hh => hHK _ ⟨h, hh, rfl⟩) ⟨x, hq, fun hx => hnq ⟨x, hx, rfl⟩⟩
      intro q; obtain ⟨y, rfl⟩ := π.surj q; exact this y
  · rintro ⟨-, ⟨q, hq⟩, hmax⟩
    obtain ⟨x, rfl⟩ := π.surj q
    refine ⟨hH, ⟨x, fun hx => hq ⟨x, hx, rfl⟩⟩, ?_⟩
    rintro K hK hHK ⟨k, hk, hnk⟩
    have hK' : IsSubgroup Q (fun q => ∃ x, K x ∧ π.toFun x = q) :=
      ⟨⟨G.one, hK.1, p1⟩, by rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨_, hK.2.1 _ _ ha hb, π.map_mul _ _⟩,
        by rintro _ ⟨a, ha, rfl⟩; exact ⟨_, hK.2.2 _ ha, pinv _⟩⟩
    have hall := hmax _ hK' (by rintro _ ⟨a, ha, rfl⟩; exact ⟨a, hHK _ ha, rfl⟩)
      ⟨π.toFun k, ⟨k, hk, rfl⟩, fun h => hnk (key k h)⟩
    intro y
    obtain ⟨k', hk', e⟩ := hall (π.toFun y)
    have : H (G.mul (G.inv k') y) := hker _ (by rw [π.map_mul, pinv, e, Q.mul_left_inv])
    have := hK.2.1 _ _ hk' (hHK _ this)
    rwa [mul_inv_cancel_left'] at this

end

section
variable {α : Type} (G : TopGroupData α)

theorem closure_mono {A B : α → Prop} (h : ∀ x, A x → B x) (x : α) (hx : Closure G A x) :
    Closure G B x := fun U hU hUx => by
  obtain ⟨y, hy, hA⟩ := hx U hU hUx; exact ⟨y, hy, h y hA⟩

theorem subset_closure {A : α → Prop} (x : α) (hx : A x) : Closure G A x :=
  fun _ _ hUx => ⟨x, hUx, hx⟩

theorem closure_closed (A : α → Prop) : IsClosed G (Closure G A) := fun x hx U hU hUx => by
  obtain ⟨y, hy, hA⟩ := hx U hU hUx; exact hA U hU hy

theorem closure_subgroup (K : α → Prop) (hK : IsSubgroup G.toGroupData K) :
    IsSubgroup G.toGroupData (Closure G K) := by
  refine ⟨subset_closure G _ hK.1, fun x y hx hy U hU hUxy => ?_, fun x hx U hU hUx => ?_⟩
  · obtain ⟨Vx, Vy, hVx, hVy, hx', hy', hV⟩ := G.continuous_mul U hU x y hUxy
    obtain ⟨a, ha, hKa⟩ := hx Vx hVx hx'
    obtain ⟨b, hb, hKb⟩ := hy Vy hVy hy'
    exact ⟨_, hV a b ha hb, hK.2.1 _ _ hKa hKb⟩
  · obtain ⟨a, ha, hKa⟩ := hx _ (G.continuous_inv U hU) hUx
    exact ⟨_, ha, hK.2.2 _ hKa⟩

theorem closed_of_open (H K : α → Prop) (hH : IsSubgroup G.toGroupData H) (hHo : G.IsOpen H)
    (hK : IsSubgroup G.toGroupData K) (hHK : ∀ x, H x → K x) : IsClosed G K := by
  intro x hx
  obtain ⟨Vx, Vy, -, hVyo, hVx, hVy, hV⟩ := G.continuous_mul H hHo (G.inv x) x
    (by rw [G.mul_left_inv]; exact hH.1)
  obtain ⟨y, hyV, hyK⟩ := hx Vy hVyo hVy
  have h1 : K (G.mul (G.inv x) y) := hHK _ (hV _ _ hVx hyV)
  have := hK.2.1 _ _ hyK (hK.2.2 _ h1)
  rwa [mul_inv_rev' G.toGroupData, inv_inv' G.toGroupData, mul_inv_cancel_left' G.toGroupData] at this

theorem part1 (H : α → Prop) (hM : IsMaximalClosedSubgroup G H) :
    (IsMaximalSubgroup G.toGroupData H ↔
      ∀ D, IsSubgroup G.toGroupData D → (∀ x, H x → D x) → IsDense G D → ∀ x, D x) ∧
    (G.IsOpen H → IsMaximalSubgroup G.toGroupData H) := by
  obtain ⟨hH, hHc, ⟨z, hz⟩, hmax⟩ := hM
  refine ⟨⟨fun hMS D hD hHD hDd => ?_, fun hyp => ⟨hH, ⟨z, hz⟩, fun K hK hHK hw => ?_⟩⟩,
    fun hHo => ⟨hH, ⟨z, hz⟩, fun K hK hHK hw => hmax K hK (closed_of_open G H K hH hHo hK hHK) hHK hw⟩⟩
  · by_cases hw : ∃ x, D x ∧ ¬ H x
    · exact hMS.2.2 D hD hHD hw
    · push Not at hw
      exact absurd (hHc z (closure_mono G hw z (hDd z))) hz
  · have hcl := hmax (Closure G K) (closure_subgroup G K hK) (closure_closed G K)
      (fun x hx => subset_closure G x (hHK x hx))
      (by obtain ⟨k, hk, hnk⟩ := hw; exact ⟨k, subset_closure G k hk, hnk⟩)
    exact hyp K hK hHK hcl

end
end X65

open OMA.S_mo_65360

namespace X65

theorem fd_mul_zero (F : FieldData) (x : F.Carrier) : F.mul x F.zero = F.zero := by
  have h := F.left_distrib x F.zero F.zero
  rw [F.zero_add] at h
  have h2 := congrArg (F.add (F.neg (F.mul x F.zero))) h
  rw [← F.add_assoc, F.add_left_neg, F.zero_add] at h2
  exact h2.symm

instance fdZero (F : FieldData) : Zero F.Carrier := ⟨F.zero⟩
instance fdOne (F : FieldData) : One F.Carrier := ⟨F.one⟩
instance fdAdd (F : FieldData) : Add F.Carrier := ⟨F.add⟩
instance fdNeg (F : FieldData) : Neg F.Carrier := ⟨F.neg⟩
instance fdMul (F : FieldData) : Mul F.Carrier := ⟨F.mul⟩

abbrev fcr (F : FieldData) : CommRing F.Carrier where
  add_assoc := F.add_assoc
  zero_add := F.zero_add
  add_zero x := by show F.add x F.zero = x; rw [F.add_comm]; exact F.zero_add x
  add_comm := F.add_comm
  neg_add_cancel := F.add_left_neg
  mul_assoc := F.mul_assoc
  one_mul := F.one_mul
  mul_one x := by show F.mul x F.one = x; rw [F.mul_comm]; exact F.one_mul x
  left_distrib := F.left_distrib
  right_distrib a b c := by
    show F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c)
    rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]
  zero_mul x := by show F.mul F.zero x = F.zero; rw [F.mul_comm]; exact fd_mul_zero F x
  mul_zero x := fd_mul_zero F x
  mul_comm := F.mul_comm
  nsmul := nsmulRec
  zsmul := zsmulRec

instance instFCR (F : FieldData) : CommRing F.Carrier := fcr F

section
variable (F : FieldData)

theorem fadd (x y : F.Carrier) : F.add x y = x + y := rfl
theorem fmul (x y : F.Carrier) : F.mul x y = x * y := rfl
theorem fneg (x : F.Carrier) : F.neg x = -x := rfl
theorem fone : F.one = 1 := rfl
theorem fzero : F.zero = 0 := rfl

theorem sl2_ext {M N : SL2 F} (ha : M.a = N.a) (hb : M.b = N.b) (hc : M.c = N.c)
    (hd : M.d = N.d) : M = N := by
  cases M; cases N; cases ha; cases hb; cases hc; cases hd; rfl

theorem detM (M : SL2 F) : M.a * M.d + -(M.b * M.c) = 1 := M.det_one

def slmul (M N : SL2 F) : SL2 F where
  a := F.add (F.mul M.a N.a) (F.mul M.b N.c)
  b := F.add (F.mul M.a N.b) (F.mul M.b N.d)
  c := F.add (F.mul M.c N.a) (F.mul M.d N.c)
  d := F.add (F.mul M.c N.b) (F.mul M.d N.d)
  det_one := by
    have hM := detM F M; have hN := detM F N
    simp only [fadd, fmul, fneg, fone]
    linear_combination (N.a * N.d - N.b * N.c) * hM + hN

def slinv (M : SL2 F) : SL2 F where
  a := M.d
  b := F.neg M.b
  c := F.neg M.c
  d := M.a
  det_one := by
    have hM := detM F M
    simp only [fadd, fmul, fneg, fone]
    linear_combination hM

def slone : SL2 F where
  a := F.one
  b := F.zero
  c := F.zero
  d := F.one
  det_one := by simp only [fadd, fmul, fneg, fone, fzero]; ring

def slG : GroupData (SL2 F) where
  one := slone F
  mul := slmul F
  inv := slinv F
  mul_assoc x y z := by
    apply sl2_ext <;> simp only [slmul, fadd, fmul] <;> ring
  one_mul x := by
    apply sl2_ext <;> simp only [slmul, slone, fadd, fmul, fone, fzero] <;> ring
  mul_one x := by
    apply sl2_ext <;> simp only [slmul, slone, fadd, fmul, fone, fzero] <;> ring
  mul_left_inv x := by
    have hM := detM F x
    apply sl2_ext <;> simp only [slmul, slinv, slone, fadd, fmul, fneg, fone, fzero]
    · linear_combination hM
    · ring
    · ring
    · linear_combination hM

def up (p q r : F.Carrier) (h : p * r = 1) : SL2 F where
  a := p
  b := q
  c := F.zero
  d := r
  det_one := by simp only [fadd, fmul, fneg, fone, fzero]; linear_combination h

theorem part5 : ∃ (G : GroupData (SL2 F)),
        (G.one.a = F.one ∧ G.one.b = F.zero ∧ G.one.c = F.zero ∧ G.one.d = F.one) ∧
        (∀ M N : SL2 F,
          (G.mul M N).a = F.add (F.mul M.a N.a) (F.mul M.b N.c) ∧
          (G.mul M N).b = F.add (F.mul M.a N.b) (F.mul M.b N.d) ∧
          (G.mul M N).c = F.add (F.mul M.c N.a) (F.mul M.d N.c) ∧
          (G.mul M N).d = F.add (F.mul M.c N.b) (F.mul M.d N.d)) ∧
        IsMaximalSubgroup G (sl2Borel F) := by
  refine ⟨slG F, ⟨rfl, rfl, rfl, rfl⟩, fun M N => ⟨rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_⟩
  · refine ⟨rfl, fun x y hx hy => ?_, fun x hx => ?_⟩
    · show F.add (F.mul x.c y.a) (F.mul x.d y.c) = F.zero
      have hx' : x.c = 0 := hx
      have hy' : y.c = 0 := hy
      simp only [fadd, fmul, fzero, hx', hy']; ring
    · show F.neg x.c = F.zero
      have hx' : x.c = 0 := hx
      simp only [fneg, fzero, hx']; ring
  · let w : SL2 F := ⟨F.zero, F.neg F.one, F.one, F.zero, by
      simp only [fadd, fmul, fneg, fone, fzero]; ring⟩
    exact ⟨w, fun h => F.zero_ne_one h.symm⟩
  · rintro K hK hBK ⟨M, hM, hMc⟩
    have hc : M.c ≠ 0 := hMc
    have hci : M.c * F.inv M.c = 1 := F.mul_inv_cancel _ hc
    have hdM := detM F M
    let w : SL2 F := ⟨F.zero, F.neg F.one, F.one, F.zero, by
      simp only [fadd, fmul, fneg, fone, fzero]; ring⟩
    have hU : ∀ x : F.Carrier, K (up F 1 x 1 (by ring)) := fun x => hBK _ rfl
    have hw : K w := by
      have h1 := hK.2.1 _ _ (hK.2.1 _ _ (hU (-(M.a * F.inv M.c))) hM)
        (hBK (up F (F.inv M.c) (-M.d) M.c (by rw [mul_comm]; exact hci)) rfl)
      convert h1 using 1
      apply sl2_ext <;> simp only [w, slG, slmul, up, fadd, fmul, fneg, fone, fzero]
      · linear_combination (M.a * F.inv M.c) * hci
      · linear_combination hdM
      · linear_combination -hci
      · ring
    intro N
    by_cases hNc : N.c = 0
    · exact hBK _ hNc
    have hni : N.c * F.inv N.c = 1 := F.mul_inv_cancel _ hNc
    have hdN := detM F N
    have h1 := hK.2.1 _ _ (hK.2.1 _ _ (hU (N.a * F.inv N.c)) hw)
        (hBK (up F N.c N.d (F.inv N.c) hni) rfl)
    convert h1 using 1
    apply sl2_ext <;> simp only [w, slG, slmul, up, fadd, fmul, fneg, fone, fzero]
    · linear_combination -(N.a) * hni
    · linear_combination -(F.inv N.c) * hdN - N.b * hni
    · ring
    · ring

end
end X65

open OMA.S_mo_65360

namespace X65

def val (x : RawQ) : ℚ := (x.1 : ℚ) / ((x.2 + 1 : ℕ) : ℚ)

theorem den_pos (x : RawQ) : (0 : ℚ) < ((x.2 + 1 : ℕ) : ℚ) := by positivity

theorem val_eq_iff (x y : RawQ) : rawQEq x y ↔ val x = val y := by
  unfold rawQEq val
  have hx := den_pos x
  have hy := den_pos y
  rw [div_eq_div_iff hx.ne' hy.ne']
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

def qf : RatQ → ℚ := Quot.lift val (fun x y h => (val_eq_iff x y).1 h)

theorem qf_inj : Function.Injective qf := by
  intro a b h
  induction a using Quot.ind
  induction b using Quot.ind
  exact Quot.sound ((val_eq_iff _ _).2 h)

theorem qf_surj : Function.Surjective qf := by
  intro q
  refine ⟨Quot.mk _ (q.num, q.den - 1), ?_⟩
  show (q.num : ℚ) / ((q.den - 1 + 1 : ℕ) : ℚ) = q
  rw [Nat.sub_add_cancel q.den_pos]
  exact Rat.num_div_den q

noncomputable def qe : RatQ ≃ ℚ := Equiv.ofBijective qf ⟨qf_inj, qf_surj⟩

theorem qe_mk (x : RawQ) : qe (Quot.mk rawQEq x) = val x := rfl

theorem mk_eq (x : RawQ) : (Quot.mk rawQEq x : RatQ) = qe.symm (val x) := by
  apply qe.injective; rw [Equiv.apply_symm_apply]; rfl

theorem val_add (x y : RawQ) : val (rawQAdd x y) = val x + val y := by
  unfold val rawQAdd
  have h1 : (x.2 + 1) * (y.2 + 1) - 1 + 1 = (x.2 + 1) * (y.2 + 1) :=
    Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (by positivity))
  simp only [h1]
  have hx := den_pos x
  have hy := den_pos y
  push_cast at hx hy ⊢
  field_simp

theorem val_neg (x : RawQ) : val (rawQNeg x) = - val x := by
  unfold val rawQNeg; push_cast; ring

theorem val_scale (m : ℤ) (x : RawQ) : val (rawQScale2 m x) = (2 : ℚ) ^ m * val x := by
  cases m with
  | ofNat k =>
    simp only [rawQScale2, val, Int.ofNat_eq_natCast, zpow_natCast]
    push_cast; ring
  | negSucc k =>
    simp only [rawQScale2, val, zpow_negSucc]
    have h1 : (x.2 + 1) * 2 ^ (k + 1) - 1 + 1 = (x.2 + 1) * 2 ^ (k + 1) :=
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (by positivity))
    simp only [h1]
    have hx := den_pos x
    push_cast at hx ⊢
    field_simp

theorem absLt_iff (x : RawQ) (n : ℕ) : rawQAbsLt x n ↔ |val x| < 1 / ((n : ℚ) + 1) := by
  unfold rawQAbsLt val
  have hx := den_pos x
  rw [abs_div, abs_of_pos hx, div_lt_div_iff₀ hx (by positivity), one_mul]
  have : ((Int.natAbs x.1 : ℕ) : ℚ) = |(x.1 : ℚ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [← this]
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

def rawOpen (U : (RatQ × Int) → Prop) : Prop :=
  ∀ x : RawQ, ∀ m : Int, U (Quot.mk rawQEq x, m) →
    ∃ n : Nat, ∀ y : RawQ, rawQAbsLt (rawQAdd y (rawQNeg x)) n → U (Quot.mk rawQEq y, m)

theorem rawOpen_iff (U : (RatQ × Int) → Prop) : rawOpen U ↔
    ∀ p, U p → ∃ ε > (0 : ℚ), ∀ p' : RatQ × Int, p'.2 = p.2 → |qe p'.1 - qe p.1| < ε → U p' := by
  constructor
  · intro h p hp
    obtain ⟨⟨x⟩, m⟩ := p
    obtain ⟨n, hn⟩ := h x m hp
    refine ⟨1 / ((n : ℚ) + 1), by positivity, ?_⟩
    rintro ⟨⟨y⟩, m'⟩ hm hlt
    simp only at hm; subst hm
    apply hn
    rw [absLt_iff, val_add, val_neg, ← sub_eq_add_neg]
    exact hlt
  · intro h x m hx
    obtain ⟨ε, hε, hU⟩ := h _ hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    refine ⟨n, fun y hy => hU (Quot.mk rawQEq y, m) rfl ?_⟩
    rw [absLt_iff, val_add, val_neg, ← sub_eq_add_neg] at hy
    exact lt_trans hy hn

theorem rawOpen_ball (c : ℚ) (m : ℤ) (ε : ℚ) :
    rawOpen (fun p => p.2 = m ∧ |qe p.1 - c| < ε) := by
  rw [rawOpen_iff]
  rintro p ⟨hm, hp⟩
  refine ⟨ε - |qe p.1 - c|, by linarith, fun p' hp' hlt => ⟨hp'.trans hm, ?_⟩⟩
  have := abs_sub_le (qe p'.1) (qe p.1) c
  linarith

noncomputable def tmul (p q : RatQ × Int) : RatQ × Int :=
  (qe.symm (qe p.1 + (2 : ℚ) ^ p.2 * qe q.1), p.2 + q.2)

noncomputable def tinv (p : RatQ × Int) : RatQ × Int :=
  (qe.symm (-((2 : ℚ) ^ (-p.2) * qe p.1)), -p.2)

theorem qe_zero : qe (mkQ 0 0) = 0 := by
  show val (0, 0) = 0; simp [val]

theorem two_zpow_pos (m : ℤ) : (0 : ℚ) < 2 ^ m := zpow_pos (by norm_num) m

noncomputable def TG : TopGroupData (RatQ × Int) where
  one := (mkQ 0 0, 0)
  mul := tmul
  inv := tinv
  mul_assoc x y z := by
    simp only [tmul, Equiv.apply_symm_apply, Prod.mk.injEq]
    refine ⟨?_, add_assoc _ _ _⟩
    congr 1
    rw [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]; ring
  one_mul x := by
    simp only [tmul, qe_zero, zero_add, zpow_zero, one_mul, Equiv.symm_apply_apply]
  mul_one x := by
    simp only [tmul, qe_zero, mul_zero, add_zero, Equiv.symm_apply_apply]
  mul_left_inv x := by
    simp only [tmul, tinv, Equiv.apply_symm_apply, Prod.mk.injEq, neg_add_cancel, and_true]
    rw [Equiv.symm_apply_eq, qe_zero]
  IsOpen := rawOpen
  isOpen_univ := by
    rw [rawOpen_iff]; intro p _; exact ⟨1, one_pos, fun _ _ _ => trivial⟩
  isOpen_inter U V hU hV := by
    rw [rawOpen_iff] at *
    rintro p ⟨hpU, hpV⟩
    obtain ⟨ε1, h1, hU'⟩ := hU p hpU
    obtain ⟨ε2, h2, hV'⟩ := hV p hpV
    refine ⟨min ε1 ε2, lt_min h1 h2, fun p' hp' hlt => ⟨hU' p' hp' ?_, hV' p' hp' ?_⟩⟩
    · exact lt_of_lt_of_le hlt (min_le_left _ _)
    · exact lt_of_lt_of_le hlt (min_le_right _ _)
  isOpen_sUnion S hS := by
    rw [rawOpen_iff]
    rintro p ⟨U, hSU, hUp⟩
    obtain ⟨ε, hε, hU'⟩ := (rawOpen_iff U).1 (hS U hSU) p hUp
    exact ⟨ε, hε, fun p' hp' hlt => ⟨U, hSU, hU' p' hp' hlt⟩⟩
  continuous_mul U hU x y hxy := by
    obtain ⟨ε, hε, hU'⟩ := (rawOpen_iff U).1 hU _ hxy
    have h2 := two_zpow_pos x.2
    refine ⟨fun p => p.2 = x.2 ∧ |qe p.1 - qe x.1| < ε / 2,
      fun p => p.2 = y.2 ∧ |qe p.1 - qe y.1| < ε / (2 * 2 ^ x.2),
      rawOpen_ball _ _ _, rawOpen_ball _ _ _, ⟨rfl, by simp; positivity⟩,
      ⟨rfl, by simp; positivity⟩, ?_⟩
    rintro x' y' ⟨hx2, hx1⟩ ⟨hy2, hy1⟩
    apply hU'
    · simp only [tmul, hx2, hy2]
    · simp only [tmul, Equiv.apply_symm_apply, hx2]
      have e1 : qe x'.1 + 2 ^ x.2 * qe y'.1 - (qe x.1 + 2 ^ x.2 * qe y.1) =
          (qe x'.1 - qe x.1) + 2 ^ x.2 * (qe y'.1 - qe y.1) := by ring
      rw [e1]
      have := abs_add_le (qe x'.1 - qe x.1) (2 ^ x.2 * (qe y'.1 - qe y.1))
      rw [abs_mul, abs_of_pos h2] at this
      have h3 : 2 ^ x.2 * |qe y'.1 - qe y.1| < ε / 2 := by
        calc 2 ^ x.2 * |qe y'.1 - qe y.1| < 2 ^ x.2 * (ε / (2 * 2 ^ x.2)) :=
              mul_lt_mul_of_pos_left hy1 h2
          _ = ε / 2 := by field_simp
      linarith
  continuous_inv U hU := by
    rw [rawOpen_iff] at *
    intro p hp
    obtain ⟨ε, hε, hU'⟩ := hU _ hp
    have h2 := two_zpow_pos p.2
    refine ⟨ε * 2 ^ p.2, by positivity, fun p' hp' hlt => hU' _ ?_ ?_⟩
    · simp only [tinv, hp']
    · simp only [tinv, Equiv.apply_symm_apply, hp']
      have e1 : -(2 ^ (-p.2) * qe p'.1) - -(2 ^ (-p.2) * qe p.1) =
          - (2 ^ p.2)⁻¹ * (qe p'.1 - qe p.1) := by rw [zpow_neg]; ring
      rw [e1, abs_mul, abs_neg, abs_of_pos (inv_pos.2 h2), inv_mul_lt_iff₀ h2, mul_comm]
      exact hlt

end X65

namespace X65

def Dy (q : ℚ) : Prop := ∃ a : ℤ, ∃ k : ℕ, q = a / 2 ^ k

theorem isDyadic_iff (r : RatQ) : IsDyadic r ↔ Dy (qe r) := by
  unfold IsDyadic Dy
  have key : ∀ (a : ℤ) (k : ℕ), qe (mkQ a (2 ^ k - 1)) = a / 2 ^ k := by
    intro a k
    show val (a, 2 ^ k - 1) = _
    unfold val
    simp only [Nat.sub_add_cancel Nat.one_le_two_pow]
    push_cast; rfl
  constructor
  · rintro ⟨a, k, rfl⟩; exact ⟨a, k, key a k⟩
  · rintro ⟨a, k, h⟩; exact ⟨a, k, qe.injective (by rw [h, key])⟩

theorem dy_zero : Dy 0 := ⟨0, 0, by simp⟩
theorem dy_one : Dy 1 := ⟨1, 0, by simp⟩

theorem dy_add {p q : ℚ} (hp : Dy p) (hq : Dy q) : Dy (p + q) := by
  obtain ⟨a, k, rfl⟩ := hp
  obtain ⟨b, l, rfl⟩ := hq
  refine ⟨a * 2 ^ l + b * 2 ^ k, k + l, ?_⟩
  push_cast; rw [pow_add]; field_simp

theorem dy_neg {p : ℚ} (hp : Dy p) : Dy (-p) := by
  obtain ⟨a, k, rfl⟩ := hp
  exact ⟨-a, k, by push_cast; ring⟩

theorem dy_zpow (m : ℤ) {p : ℚ} (hp : Dy p) : Dy (2 ^ m * p) := by
  obtain ⟨a, k, rfl⟩ := hp
  cases m with
  | ofNat j =>
    refine ⟨a * 2 ^ j, k, ?_⟩
    simp only [Int.ofNat_eq_natCast, zpow_natCast]; push_cast; ring
  | negSucc j =>
    refine ⟨a, k + (j + 1), ?_⟩
    rw [zpow_negSucc, pow_add]; field_simp; ring

theorem not_dy_third : ¬ Dy (1 / 3) := by
  rintro ⟨a, k, h⟩
  have h' : ((2 : ℤ) ^ k : ℚ) = ((3 * a : ℤ) : ℚ) := by
    push_cast
    field_simp at h
    linarith
  have h3 : (3 : ℤ) ∣ ((2 ^ k : ℕ) : ℤ) := ⟨a, by push_cast; exact_mod_cast h'⟩
  have h4 : (3 : ℕ) ∣ 2 ^ k := by exact_mod_cast h3
  have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h4
  omega

theorem dy_dense (r ε : ℚ) (hε : 0 < ε) : ∃ d, Dy d ∧ |d - r| < ε := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℚ) < 1)
  have h2 : (0 : ℚ) < 2 ^ k := by positivity
  refine ⟨(⌊r * 2 ^ k⌋ : ℚ) / 2 ^ k, ⟨_, k, rfl⟩, ?_⟩
  have f1 : ((⌊r * 2 ^ k⌋ : ℤ) : ℚ) ≤ r * 2 ^ k := Int.floor_le _
  have f2 : r * 2 ^ k < ((⌊r * 2 ^ k⌋ : ℤ) : ℚ) + 1 := Int.lt_floor_add_one _
  rw [abs_sub_lt_iff]
  constructor
  · have : (⌊r * 2 ^ k⌋ : ℚ) / 2 ^ k ≤ r := by rw [div_le_iff₀ h2]; exact f1
    have : (0 : ℚ) < (1 / 2) ^ k := by positivity
    linarith
  · have : r - (⌊r * 2 ^ k⌋ : ℚ) / 2 ^ k < (1 / 2) ^ k := by
      rw [div_pow, one_pow, sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ h2]
      linarith
    linarith

noncomputable def pt (q : ℚ) (m : ℤ) : RatQ × Int := (qe.symm q, m)

theorem hpt (p : RatQ × Int) : p = pt (qe p.1) p.2 := by simp [pt]
theorem mulpt (a b : ℚ) (m n : ℤ) : TG.mul (pt a m) (pt b n) = pt (a + 2 ^ m * b) (m + n) := by
  simp [TG, tmul, pt]
theorem invpt (a : ℚ) (m : ℤ) : TG.inv (pt a m) = pt (-(2 ^ (-m) * a)) (-m) := by
  simp [TG, tinv, pt]
theorem qe_pt (a : ℚ) (m : ℤ) : qe (pt a m).1 = a := by simp [pt]

theorem H0iff (p : RatQ × Int) : p.1 = mkQ 0 0 ↔ qe p.1 = 0 := by
  rw [← qe_zero]; exact qe.apply_eq_iff_eq.symm

theorem part6 : ∃ (G : TopGroupData (RatQ × Int)),
      G.one = (mkQ 0 0, 0) ∧
      (∀ x y : RawQ, ∀ m n : Int,
        G.mul (Quot.mk rawQEq x, m) (Quot.mk rawQEq y, n) =
          (Quot.mk rawQEq (rawQAdd x (rawQScale2 m y)), m + n)) ∧
      (∀ x : RawQ, ∀ m : Int,
        G.inv (Quot.mk rawQEq x, m) =
          (Quot.mk rawQEq (rawQNeg (rawQScale2 (-m) x)), -m)) ∧
      (∀ U : (RatQ × Int) → Prop,
        G.IsOpen U ↔
          ∀ x : RawQ, ∀ m : Int, U (Quot.mk rawQEq x, m) →
            ∃ n : Nat, ∀ y : RawQ,
              rawQAbsLt (rawQAdd y (rawQNeg x)) n → U (Quot.mk rawQEq y, m)) ∧
      IsMaximalClosedSubgroup G (fun p => p.1 = mkQ 0 0) ∧
      ¬ IsMaximalSubgroup G.toGroupData (fun p => p.1 = mkQ 0 0) ∧
      IsSubgroup G.toGroupData (fun p => IsDyadic p.1) ∧
      IsDense G (fun p => IsDyadic p.1) ∧
      (∀ p : RatQ × Int, p.1 = mkQ 0 0 → IsDyadic p.1) ∧
      (∃ p : RatQ × Int, IsDyadic p.1 ∧ p.1 ≠ mkQ 0 0) ∧
      (∃ p : RatQ × Int, ¬ IsDyadic p.1) := by
  have hDsub : IsSubgroup TG.toGroupData (fun p => IsDyadic p.1) := by
    refine ⟨?_, fun x y hx hy => ?_, fun x hx => ?_⟩
    · show IsDyadic (mkQ 0 0); rw [isDyadic_iff, qe_zero]; exact dy_zero
    · dsimp only at hx hy ⊢
      rw [isDyadic_iff] at *
      show Dy (qe (tmul x y).1)
      simp only [tmul, Equiv.apply_symm_apply]
      exact dy_add hx (dy_zpow _ hy)
    · dsimp only at hx ⊢
      rw [isDyadic_iff] at *
      show Dy (qe (tinv x).1)
      simp only [tinv, Equiv.apply_symm_apply]
      exact dy_neg (dy_zpow _ hx)
  have hH0D : ∀ p : RatQ × Int, p.1 = mkQ 0 0 → IsDyadic p.1 := by
    intro p hp; rw [H0iff] at hp; rw [isDyadic_iff, hp]; exact dy_zero
  have hH0 : IsSubgroup TG.toGroupData (fun p => p.1 = mkQ 0 0) := by
    refine ⟨rfl, fun x y hx hy => ?_, fun x hx => ?_⟩
    · dsimp only at *; rw [H0iff] at *; show qe (tmul x y).1 = 0; simp [tmul, hx, hy]
    · dsimp only at *; rw [H0iff] at *; show qe (tinv x).1 = 0; simp [tinv, hx]
  have hK0 : ∀ m, (pt 0 m).1 = mkQ 0 0 := fun m => by rw [H0iff, qe_pt]
  refine ⟨TG, rfl, ?_, ?_, fun U => Iff.rfl, ?_, ?_, hDsub, ?_, hH0D, ?_, ?_⟩
  · intro x y m n
    show tmul _ _ = _
    simp only [tmul, qe_mk]
    rw [mk_eq, val_add, val_scale]; rfl
  · intro x m
    show tinv _ = _
    simp only [tinv, qe_mk]
    rw [mk_eq, val_neg, val_scale]; rfl
  · refine ⟨hH0, ?_, ⟨pt 1 0, by dsimp only; rw [H0iff, qe_pt]; norm_num⟩, ?_⟩
    · intro p hp
      by_contra hne
      rw [H0iff] at hne
      obtain ⟨y, ⟨-, hy⟩, hy0⟩ := hp (fun p' => p'.2 = p.2 ∧ |qe p'.1 - qe p.1| < |qe p.1|) (rawOpen_ball (qe p.1) p.2 |qe p.1|)
        ⟨rfl, by simpa using abs_pos.2 hne⟩
      rw [H0iff] at hy0
      rw [hy0, zero_sub, abs_neg] at hy
      exact lt_irrefl _ hy
    · rintro K hK hKc hHK ⟨k, hk, hnk⟩
      obtain ⟨q, j, rfl⟩ : ∃ q j, k = pt q j := ⟨qe k.1, k.2, hpt k⟩
      dsimp only at hnk; rw [H0iff, qe_pt] at hnk
      have hq : K (pt q 0) := by
        have := hK.2.1 _ _ hk (hHK _ (hK0 (-j))); rw [mulpt] at this; simpa using this
      have hscale : ∀ t, K (pt t 0) → ∀ i : ℤ, K (pt (2 ^ i * t) 0) := by
        intro t ht i
        have := hK.2.1 _ _ (hK.2.1 _ _ (hHK _ (hK0 i)) ht) (hHK _ (hK0 (-i)))
        rw [mulpt, mulpt] at this; simpa using this
      have hadd : ∀ a b, K (pt a 0) → K (pt b 0) → K (pt (a + b) 0) := by
        intro a b ha hb
        have := hK.2.1 _ _ ha hb; rw [mulpt] at this; simpa using this
      have hneg : ∀ a, K (pt a 0) → K (pt (-a) 0) := by
        intro a ha
        have := hK.2.2 _ ha; rw [invpt] at this; simpa using this
      have hint : ∀ t, K (pt t 0) → ∀ n : ℤ, K (pt (n * t) 0) := by
        intro t ht n
        induction n using Int.induction_on with
        | zero => simpa using hHK _ (hK0 0)
        | succ n ih =>
          have := hadd _ _ ih ht; rw [show ((n + 1 : ℤ) : ℚ) * t = n * t + t by push_cast; ring]
          exact this
        | pred n ih =>
          have := hadd _ _ ih (hneg _ ht)
          rw [show ((-(n : ℤ) - 1 : ℤ) : ℚ) * t = ((-(n : ℤ) : ℤ) : ℚ) * t + -t by push_cast; ring]
          exact this
      have hdy : ∀ d, Dy d → K (pt (d * q) 0) := by
        rintro d ⟨a, k, rfl⟩
        have := hint _ (hscale q hq (-(k : ℤ))) a
        rw [show (a : ℚ) / 2 ^ k * q = a * (2 ^ (-(k : ℤ)) * q) by
          rw [zpow_neg, zpow_natCast]; ring]
        exact this
      have hall0 : ∀ r, K (pt r 0) := by
        intro r
        apply hKc
        intro U hU hUr
        obtain ⟨ε, hε, hU'⟩ := (rawOpen_iff U).1 hU _ hUr
        have hqa : 0 < |q| := abs_pos.2 hnk
        obtain ⟨d, hd, hdl⟩ := dy_dense (r / q) (ε / |q|) (by positivity)
        refine ⟨pt (d * q) 0, hU' _ rfl ?_, hdy d hd⟩
        rw [qe_pt, qe_pt, show d * q - r = (d - r / q) * q by field_simp, abs_mul]
        exact (lt_div_iff₀ hqa).1 hdl
      intro p
      rw [hpt p]
      have := hK.2.1 _ _ (hall0 (qe p.1)) (hHK _ (hK0 p.2))
      rw [mulpt] at this; simpa using this
  · intro hM
    have := hM.2.2 _ hDsub hH0D ⟨pt 1 0, by rw [isDyadic_iff, qe_pt]; exact dy_one,
      by dsimp only; rw [H0iff, qe_pt]; norm_num⟩ (pt (1 / 3) 0)
    rw [isDyadic_iff, qe_pt] at this
    exact not_dy_third this
  · intro p U hU hUp
    obtain ⟨ε, hε, hU'⟩ := (rawOpen_iff U).1 hU _ hUp
    obtain ⟨d, hd, hdl⟩ := dy_dense (qe p.1) ε hε
    exact ⟨pt d p.2, hU' _ rfl (by rw [qe_pt]; exact hdl), by dsimp only; rw [isDyadic_iff, qe_pt]; exact hd⟩
  · exact ⟨pt 1 0, by rw [isDyadic_iff, qe_pt]; exact dy_one, by rw [Ne, H0iff, qe_pt]; norm_num⟩
  · exact ⟨pt (1 / 3) 0, by rw [isDyadic_iff, qe_pt]; exact not_dy_third⟩

end X65

open OMA.S_mo_65360 in
theorem OMA.solution : type_of% @OMA.S_mo_65360.main :=
  ⟨fun G H hM => X65.part1 G H hM, fun G Q π H hH hk => X65.part2 G Q π H hH hk,
    fun G H hH hp => X65.part3 G H hH hp, fun G X A _ h2 x0 x1 h => X65.part4 G A h2 x0 x1 h,
    fun F => X65.part5 F, X65.part6⟩
