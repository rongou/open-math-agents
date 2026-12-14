import OMAStatements.S_mo_100636
import Mathlib

-- Problem: mo-100636
-- Upstream: https://mathoverflow.net/questions/100636
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_100636
open OMA.S_mo_100636

theorem exInv {X Y : Type} (f : X → Y) (hi : Function.Injective f) (hs : Function.Surjective f) :
    ∃ g : Y → X, (∀ y, f (g y) = y) ∧ ∀ x, g (f x) = x :=
  ⟨fun y => Classical.choose (hs y), fun y => Classical.choose_spec (hs y),
    fun x => hi (Classical.choose_spec (hs (f x)))⟩

def pullV {K X Y : Type} {F : FieldData K} (VY : VSpace F Y) (g : X → Y) (h : Y → X)
    (gh : ∀ y, g (h y) = y) (hg : ∀ x, h (g x) = x) : VSpace F X where
  zero := h VY.zero
  add := fun x y => h (VY.add (g x) (g y))
  neg := fun x => h (VY.neg (g x))
  smul := fun a x => h (VY.smul a (g x))
  add_assoc := fun x y z => by
    show h (VY.add (g (h (VY.add (g x) (g y)))) (g z)) = h (VY.add (g x) (g (h (VY.add (g y) (g z)))))
    rw [gh, gh, VY.add_assoc]
  zero_add := fun x => by
    show h (VY.add (g (h VY.zero)) (g x)) = x
    rw [gh, VY.zero_add, hg]
  add_zero := fun x => by
    show h (VY.add (g x) (g (h VY.zero))) = x
    rw [gh, VY.add_zero, hg]
  add_left_neg := fun x => by
    show h (VY.add (g (h (VY.neg (g x)))) (g x)) = h VY.zero
    rw [gh, VY.add_left_neg]
  add_comm := fun x y => by
    show h (VY.add (g x) (g y)) = h (VY.add (g y) (g x))
    rw [VY.add_comm]
  one_smul := fun x => by
    show h (VY.smul F.one (g x)) = x
    rw [VY.one_smul, hg]
  mul_smul := fun a b x => by
    show h (VY.smul (F.mul a b) (g x)) = h (VY.smul a (g (h (VY.smul b (g x)))))
    rw [gh, VY.mul_smul]
  smul_add := fun a x y => by
    show h (VY.smul a (g (h (VY.add (g x) (g y))))) =
      h (VY.add (g (h (VY.smul a (g x)))) (g (h (VY.smul a (g y)))))
    rw [gh, gh, gh, VY.smul_add]
  add_smul := fun a b x => by
    show h (VY.smul (F.add a b) (g x)) =
      h (VY.add (g (h (VY.smul a (g x)))) (g (h (VY.smul b (g x)))))
    rw [gh, gh, VY.add_smul]

def pullLin {K X Y : Type} {F : FieldData K} (VY : VSpace F Y) (g : X → Y) (h : Y → X)
    (gh : ∀ y, g (h y) = y) (hg : ∀ x, h (g x) = x) : LinMap (pullV VY g h gh hg) VY where
  toFun := g
  map_add := fun _ _ => gh _
  map_smul := fun _ _ => gh _

def pullLinInv {K X Y : Type} {F : FieldData K} (VY : VSpace F Y) (g : X → Y) (h : Y → X)
    (gh : ∀ y, g (h y) = y) (hg : ∀ x, h (g x) = x) : LinMap VY (pullV VY g h gh hg) where
  toFun := h
  map_add := fun x y => by
    show h (VY.add x y) = h (VY.add (g (h x)) (g (h y)))
    rw [gh, gh]
  map_smul := fun a x => by
    show h (VY.smul a x) = h (VY.smul a (g (h x)))
    rw [gh]

theorem vcancel {K V : Type} {F : FieldData K} (VV : VSpace F V) (x : V)
    (hx : VV.add x x = x) : x = VV.zero := by
  have := congrArg (VV.add (VV.neg x)) hx
  rw [← VV.add_assoc, VV.add_left_neg, VV.zero_add] at this
  exact this

theorem fcancel {K : Type} (F : FieldData K) (x : K) (hx : F.add x x = x) : x = F.zero := by
  have := congrArg (F.add (F.neg x)) hx
  rw [← F.add_assoc, F.add_left_neg, F.zero_add] at this
  exact this

theorem smulZero {K V : Type} {F : FieldData K} (VV : VSpace F V) (x : V) :
    VV.smul F.zero x = VV.zero :=
  vcancel VV _ (by rw [← VV.add_smul, F.zero_add])

theorem fzeroMul {K : Type} (F : FieldData K) (c : K) : F.mul F.zero c = F.zero :=
  fcancel F _ (by rw [F.mul_comm, ← F.left_distrib, F.zero_add])

theorem fmulZero {K : Type} (F : FieldData K) (c : K) : F.mul c F.zero = F.zero := by
  rw [F.mul_comm]; exact fzeroMul F c

theorem linZero {K U V : Type} {F : FieldData K} {VU : VSpace F U} {VV : VSpace F V}
    (f : LinMap VU VV) : f.toFun VU.zero = VV.zero :=
  vcancel VV _ (by rw [← f.map_add, VU.zero_add])

theorem p3a {K U V : Type} {F : FieldData K}
    {VU : VSpace F U} {VV : VSpace F V}
    (J : LinMap VU VV) (lam : LinFunc VV) (hC : HasCorankOne J lam) (v : V) :
    (InIm J v ↔ lam.toFun v = F.zero) ∧
      (InIm J v ↔ ¬ Function.Surjective (augMap J v)) := by
  obtain ⟨⟨v₀, hv₀⟩, hJ⟩ := hC
  refine ⟨hJ v, ?_, ?_⟩
  · intro hv hs
    obtain ⟨⟨u, t⟩, hut⟩ := hs v₀
    apply hv₀
    have hl := (hJ v).1 hv
    have hlu : lam.toFun (J.toFun u) = F.zero := (hJ _).1 ⟨u, rfl⟩
    rw [← hut]
    show lam.toFun (VV.add (J.toFun u) (VV.smul t v)) = F.zero
    rw [lam.map_add, lam.map_smul, hlu, hl, fmulZero, F.zero_add]
  · intro hns
    refine Classical.byContradiction fun hv => ?_
    apply hns
    intro w
    have hc : lam.toFun v ≠ F.zero := fun h => hv ((hJ v).2 h)
    obtain ⟨s, h1⟩ : ∃ s, F.mul s (lam.toFun v) = lam.toFun w :=
      ⟨F.mul (lam.toFun w) (F.inv (lam.toFun v)), by
        rw [F.mul_assoc, F.mul_comm (F.inv _), F.mul_inv_cancel _ hc, F.mul_one]⟩
    have h2 : F.add (F.mul (F.neg s) (lam.toFun v)) (F.mul s (lam.toFun v)) = F.zero := by
      rw [F.mul_comm (F.neg s), F.mul_comm s, ← F.left_distrib, F.add_left_neg, fmulZero]
    have hr : lam.toFun (VV.add w (VV.smul (F.neg s) v)) = F.zero := by
      rw [lam.map_add, lam.map_smul, ← h1, F.add_comm, h2]
    obtain ⟨u, hu⟩ := (hJ _).2 hr
    refine ⟨(u, s), ?_⟩
    show VV.add (J.toFun u) (VV.smul s v) = w
    rw [hu, VV.add_assoc, ← VV.add_smul, F.add_left_neg, smulZero, VV.add_zero]

theorem hm (t : Fin 3) : f3Mul t 0 = 0 :=
  match t with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl

end OMA.Aux_mo_100636

open OMA.S_mo_100636 OMA.Aux_mo_100636 in
theorem OMA.solution : type_of% @OMA.S_mo_100636.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K A B T1 F VA VB VT df delta hs hk
    have hresp : ∀ b1 b2, CokerRel df b1 b2 → delta.toFun b1 = delta.toFun b2 := by
      intro b1 b2 h
      have h0 : delta.toFun (VB.add b1 (VB.neg b2)) = VT.zero := (hk _).2 h
      have e : b1 = VB.add (VB.add b1 (VB.neg b2)) b2 := by
        rw [VB.add_assoc, VB.add_left_neg, VB.add_zero]
      calc delta.toFun b1 = delta.toFun (VB.add (VB.add b1 (VB.neg b2)) b2) := by rw [← e]
        _ = delta.toFun b2 := by rw [delta.map_add, h0, VT.zero_add]
    have hinj : ∀ b1 b2, delta.toFun b1 = delta.toFun b2 →
        Quot.mk (CokerRel df) b1 = Quot.mk (CokerRel df) b2 := by
      intro b1 b2 h
      apply Quot.sound
      apply (hk _).1
      show delta.toFun (VB.add b1 (VB.neg b2)) = VT.zero
      rw [delta.map_add, h, ← delta.map_add, VB.add_comm, VB.add_left_neg, linZero]
    let φf : Coker df → T1 := Quot.lift delta.toFun hresp
    have hφi : Function.Injective φf := by
      intro q1 q2
      obtain ⟨b1, rfl⟩ := Quot.exists_rep q1
      obtain ⟨b2, rfl⟩ := Quot.exists_rep q2
      exact hinj b1 b2
    have hφs : Function.Surjective φf := by
      intro t
      obtain ⟨b, hb⟩ := hs t
      exact ⟨Quot.mk _ b, hb⟩
    obtain ⟨inv, h1, h2⟩ := exInv φf hφi hφs
    exact ⟨pullV VT φf inv h1 h2, pullLin VT φf inv h1 h2, ⟨hφi, hφs⟩, fun b => rfl⟩
  · intro K E A B F VE VA VB piE df hs b
    constructor
    · rintro ⟨e, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨a, rfl⟩
      obtain ⟨e, rfl⟩ := hs a
      exact ⟨e, rfl⟩
  · intro K H1X H1T T1 Tloc F VHX VHT VT VL lerayInv alpha rho hL ha hk
    let ψf : H1X → KerSub rho := fun ξ => ⟨alpha.toFun (lerayInv.toFun ξ), (hk _).1 ⟨_, rfl⟩⟩
    have hi : Function.Injective ψf := by
      intro x y h
      exact hL.1 (ha (congrArg Subtype.val h))
    have hs : Function.Surjective ψf := by
      intro x
      obtain ⟨t, ht⟩ := x
      obtain ⟨h1, rfl⟩ := (hk t).2 ht
      obtain ⟨ξ, rfl⟩ := hL.2 h1
      exact ⟨ξ, rfl⟩
    obtain ⟨inv, h1, h2⟩ := exInv ψf hi hs
    exact ⟨pullV VHX inv ψf h2 h1, pullLinInv VHX inv ψf h2 h1, ⟨hi, hs⟩, fun ξ => rfl⟩
  · intro K U V F VU VV J lam hC v
    exact p3a J lam hC v
  · intro K A B I U V F VA VB VU VV df ev J lam hC hdf
    have hresp : ∀ b1 b2, CokerRel df b1 b2 →
        (fun b p => (lam p).toFun ((ev p).toFun b)) b1 =
          (fun b p => (lam p).toFun ((ev p).toFun b)) b2 := by
      intro b1 b2 h
      funext p
      obtain ⟨a, ha⟩ := h
      have h0 : (lam p).toFun ((ev p).toFun (df.toFun a)) = F.zero := ((hC p).2 _).1 (hdf p a)
      rw [ha] at h0
      have e : b1 = VB.add (VB.add b1 (VB.neg b2)) b2 := by
        rw [VB.add_assoc, VB.add_left_neg, VB.add_zero]
      show (lam p).toFun ((ev p).toFun b1) = (lam p).toFun ((ev p).toFun b2)
      calc (lam p).toFun ((ev p).toFun b1)
          = (lam p).toFun ((ev p).toFun (VB.add (VB.add b1 (VB.neg b2)) b2)) := by rw [← e]
        _ = _ := by rw [(ev p).map_add, (lam p).map_add, h0, F.zero_add]
    refine ⟨Quot.lift (fun b p => (lam p).toFun ((ev p).toFun b)) hresp, fun b p => rfl, fun b => ?_⟩
    constructor
    · intro h p
      exact (p3a (J p) (lam p) (hC p) _).2.1 ((p3a (J p) (lam p) (hC p) _).1.2 (h p))
    · intro h p
      exact (p3a (J p) (lam p) (hC p) _).1.1 ((p3a (J p) (lam p) (hC p) _).2.2 (h p))
  · have hC : HasCorankOne J_rank1 lam_proj2 := by
      refine ⟨⟨(0, 1), by decide⟩, fun v => ?_⟩
      constructor
      · rintro ⟨u, rfl⟩
        rfl
      · intro hv
        obtain ⟨a, b⟩ := v
        have hb : b = 0 := hv
        subst hb
        exact ⟨(a, 0), rfl⟩
    have hIn : InIm J_rank1 (1, 0) := ⟨(1, 0), rfl⟩
    have hOut : ¬ InIm J_rank1 (0, 1) := fun h => absurd ((hC.2 _).1 h) (by decide)
    refine ⟨hC, hIn, (p3a J_rank1 lam_proj2 hC _).2.1 hIn, hOut,
      Classical.byContradiction fun hns => hOut ((p3a J_rank1 lam_proj2 hC _).2.2 hns), ?_, ?_⟩
    · rintro ⟨u, hu⟩
      have h := congrArg Prod.fst hu
      change (0 : Fin 3) = 1 at h
      exact absurd h (by decide)
    · intro hs
      obtain ⟨⟨u, t⟩, hp⟩ := hs (0, 1)
      have h := congrArg Prod.snd hp
      change f3Add 0 (f3Mul t 0) = 1 at h
      rw [hm t] at h
      exact absurd h (by decide)
