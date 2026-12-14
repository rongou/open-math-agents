import OMAStatements.S_mo_164475
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_164475

section GrpLemmas

variable {G : Type} (g : GrpData G)

theorem GrpData.cancel_left' {a b c : G} (h : g.mul a b = g.mul a c) : b = c := by
  have := congrArg (g.mul (g.inv a)) h
  rwa [← g.mul_assoc, ← g.mul_assoc, g.inv_mul, g.one_mul, g.one_mul] at this

theorem GrpData.eq_inv_of_mul' {a b : G} (h : g.mul a b = g.one) : a = g.inv b := by
  have : g.mul (g.mul a b) (g.inv b) = g.mul g.one (g.inv b) := by rw [h]
  rwa [g.mul_assoc, g.mul_inv, g.mul_one, g.one_mul] at this

theorem GrpData.inv_mul_one_iff' (a b : G) : g.mul (g.inv a) b = g.one ↔ a = b := by
  constructor
  · intro h
    have := congrArg (g.mul a) h
    rwa [← g.mul_assoc, g.mul_inv, g.one_mul, g.mul_one, eq_comm] at this
  · rintro rfl
    exact g.inv_mul a

theorem GrpData.inv_one' : g.inv g.one = g.one := by
  have := g.mul_inv g.one
  rwa [g.one_mul] at this

end GrpLemmas

theorem hom_one' {G H : Type} {gG : GrpData G} {gH : GrpData H} {f : G → H}
    (hf : GrpHom gG gH f) : f gG.one = gH.one := by
  have h := hf.map_mul gG.one gG.one
  rw [gG.one_mul] at h
  have h2 : gH.mul (f gG.one) gH.one = gH.mul (f gG.one) (f gG.one) := by
    rw [gH.mul_one]; exact h
  exact (GrpData.cancel_left' gH h2).symm

theorem hom_inv' {G H : Type} {gG : GrpData G} {gH : GrpData H} {f : G → H}
    (hf : GrpHom gG gH f) (a : G) : f (gG.inv a) = gH.inv (f a) := by
  apply GrpData.eq_inv_of_mul' gH
  rw [← hf.map_mul, gG.inv_mul, hom_one' hf]

theorem hom_coset' {G H : Type} {gG : GrpData G} {gH : GrpData H} {f : G → H}
    (hf : GrpHom gG gH f) (a b : G) : f (gG.mul (gG.inv a) b) = gH.one ↔ f a = f b := by
  rw [hf.map_mul, hom_inv' hf, GrpData.inv_mul_one_iff']

theorem act_inv_act' {G B : Type} {gG : GrpData G} {act : G → B → B} (hact : GrpAct gG act)
    (a : G) (x : B) : act (gG.inv a) (act a x) = x := by
  rw [← hact.act_mul, gG.inv_mul, hact.act_one]

theorem pointFix_subgrp' {G B : Type} {gG : GrpData G} {act : G → B → B} (hact : GrpAct gG act)
    (S : B → Prop) : Subgrp gG (PointFix act S) where
  one_mem := fun x _ => hact.act_one x
  mul_mem := fun {a b} ha hb x hx => by rw [hact.act_mul, hb x hx, ha x hx]
  inv_mem := fun {a} ha x hx => by
    have := act_inv_act' hact a x
    rwa [ha x hx] at this

theorem kerSub' {G Ω : Type} {gG : GrpData G} {gΩ : GrpData Ω} {κ : G → Ω}
    (hκ : GrpHom gG gΩ κ) (P : G → Prop) (hP : Subgrp gG P) :
    Subgrp gG (fun g => P g ∧ HomKer gΩ κ g) where
  one_mem := ⟨hP.one_mem, hom_one' hκ⟩
  mul_mem := fun {a b} ha hb => ⟨hP.mul_mem ha.1 hb.1, by
    unfold HomKer
    rw [hκ.map_mul, ha.2, hb.2, gΩ.one_mul]⟩
  inv_mem := fun {a} ha => ⟨hP.inv_mem ha.1, by
    unfold HomKer
    rw [hom_inv' hκ, ha.2, GrpData.inv_one']⟩

theorem part1' (G Ω B : Type) (gG : GrpData G) (gΩ : GrpData Ω) (κ : G → Ω)
    (act : G → B → B) (G' N : G → Prop) (S : B → Prop)
    (hκ : GrpHom gG gΩ κ) (hact : GrpAct gG act) (hG' : Subgrp gG G')
    (hsurj : ∀ ω : Ω, ∃ g' : G, G' g' ∧ κ g' = ω) :
      Subgrp gG (fun g => G' g ∧ HomKer gΩ κ g) ∧
      Subgrp gG (PointFix act S) ∧
      Subgrp gG (Parahoric gΩ κ act S) ∧
      (∀ g1 g2, G' g1 → G' g2 →
        (SameCoset gG (fun g => G' g ∧ HomKer gΩ κ g) g1 g2 ↔ κ g1 = κ g2)) ∧
      (∀ g1 g2, PointFix act S g1 → PointFix act S g2 →
        (SameCoset gG (Parahoric gΩ κ act S) g1 g2 ↔ κ g1 = κ g2)) ∧
      (∀ g, PointFix act S g → ∃ g', G' g' ∧ κ g' = κ g ∧
        ∀ h', G' h' → κ h' = κ g → SameCoset gG (fun g => G' g ∧ HomKer gΩ κ g) g' h') ∧
      (∀ g1 g2 g1' g2', PointFix act S g1 → PointFix act S g2 → G' g1' → G' g2' →
        κ g1' = κ g1 → κ g2' = κ g2 →
        (SameCoset gG (Parahoric gΩ κ act S) g1 g2 ↔
          SameCoset gG (fun g => G' g ∧ HomKer gΩ κ g) g1' g2') ∧
        κ (gG.mul g1' g2') = κ (gG.mul g1 g2)) ∧
      (NSurj gG gΩ κ act N S →
        ∀ ω : Ω, (∃ g, PointFix act S g ∧ κ g = ω) ↔
          (∃ n, N n ∧ PointFix act S n ∧ κ n = ω)) := by
  have hFix := pointFix_subgrp' hact S
  have hKer := kerSub' hκ G' hG'
  have hPar : Subgrp gG (Parahoric gΩ κ act S) := kerSub' hκ _ hFix
  have c1 : ∀ g1 g2, G' g1 → G' g2 →
      (SameCoset gG (fun g => G' g ∧ HomKer gΩ κ g) g1 g2 ↔ κ g1 = κ g2) := by
    intro g1 g2 h1 h2
    unfold SameCoset HomKer
    rw [← hom_coset' hκ]
    exact ⟨fun h => h.2, fun h => ⟨hG'.mul_mem (hG'.inv_mem h1) h2, h⟩⟩
  have c2 : ∀ g1 g2, PointFix act S g1 → PointFix act S g2 →
      (SameCoset gG (Parahoric gΩ κ act S) g1 g2 ↔ κ g1 = κ g2) := by
    intro g1 g2 h1 h2
    unfold SameCoset Parahoric HomKer
    rw [← hom_coset' hκ]
    exact ⟨fun h => h.2, fun h => ⟨hFix.mul_mem (hFix.inv_mem h1) h2, h⟩⟩
  refine ⟨hKer, hFix, hPar, c1, c2, ?_, ?_, ?_⟩
  · intro g _
    obtain ⟨g', hg', hk⟩ := hsurj (κ g)
    exact ⟨g', hg', hk, fun h' hh' hk' => (c1 g' h' hg' hh').2 (hk.trans hk'.symm)⟩
  · intro g1 g2 g1' g2' h1 h2 h1' h2' k1 k2
    refine ⟨?_, ?_⟩
    · rw [c2 g1 g2 h1 h2, c1 g1' g2' h1' h2', k1, k2]
    · rw [hκ.map_mul, hκ.map_mul, k1, k2]
  · intro hN ω
    constructor
    · rintro ⟨g, hg, rfl⟩
      obtain ⟨n, p, hn, hnS, hp, rfl⟩ := hN g hg
      refine ⟨n, hn, hnS, ?_⟩
      rw [hκ.map_mul, hp.2, gΩ.mul_one]
    · rintro ⟨n, -, hnS, rfl⟩
      exact ⟨n, hnS, rfl⟩

section P2

variable {W Ω A : Type} {gW : GrpData W} {gΩ : GrpData Ω} {α : Ω → W → W}
  {hα : AutAct gW gΩ α} {act : (W × Ω) → A → A}

theorem split_act' (hact : GrpAct (semidirectGrp gW gΩ α hα) act) (w : W) (ω : Ω) (x : A) :
    act (w, ω) x = act (w, gΩ.one) (act (gW.one, ω) x) := by
  rw [← hact.act_mul]
  congr 1
  show (w, ω) = (gW.mul w (α gΩ.one gW.one), gΩ.mul gΩ.one ω)
  rw [hα.act_one, gW.mul_one, gΩ.one_mul]

theorem split_fix' (hact : GrpAct (semidirectGrp gW gΩ α hα) act) {a0 : A → Prop}
    (hP : AlcoveParabolic act gW gΩ a0) (S : A → Prop) (hS : ∀ x, S x → a0 x) (w : W) (ω : Ω) :
    PointFix act S (w, ω) ↔ PointFix act S (w, gΩ.one) ∧ PointFix act S (gW.one, ω) := by
  constructor
  · intro h
    have key : ∀ x, S x → act (gW.one, ω) x = x := by
      intro x hx
      have h2 := hP.2 w (fun y => ∃ x, S x ∧ y = act (gW.one, ω) x)
        (by rintro y ⟨x, hx, rfl⟩; exact hP.1 ω x (hS x hx))
        (by rintro y ⟨x, hx, rfl⟩; rw [← split_act' hact, h x hx]; exact hS x hx)
        _ ⟨x, hx, rfl⟩
      rw [← split_act' hact, h x hx] at h2
      exact h2.symm
    refine ⟨fun x hx => ?_, key⟩
    have := h x hx
    rwa [split_act' hact, key x hx] at this
  · rintro ⟨h1, h2⟩ x hx
    rw [split_act' hact, h2 x hx, h1 x hx]

theorem coset_snd' (hact : GrpAct (semidirectGrp gW gΩ α hα) act) (S : A → Prop)
    (x y : W × Ω) (hx : PointFix act S x) (hy : PointFix act S y) :
    SameCoset (semidirectGrp gW gΩ α hα) (Parahoric gΩ Prod.snd act S) x y ↔ x.2 = y.2 := by
  have hsub := pointFix_subgrp' hact S
  unfold SameCoset Parahoric HomKer
  have e : ((semidirectGrp gW gΩ α hα).mul ((semidirectGrp gW gΩ α hα).inv x) y).2 =
      gΩ.mul (gΩ.inv x.2) y.2 := rfl
  rw [e, GrpData.inv_mul_one_iff']
  exact ⟨fun h => h.2, fun h => ⟨hsub.mul_mem (hsub.inv_mem hx) hy, h⟩⟩

theorem img_fix' (hact : GrpAct (semidirectGrp gW gΩ α hα) act) {a0 : A → Prop}
    (hP : AlcoveParabolic act gW gΩ a0) (S : A → Prop) (hS : ∀ x, S x → a0 x) (ω : Ω) :
    (∃ x : W × Ω, PointFix act S x ∧ x.2 = ω) ↔ PointFix act S (gW.one, ω) := by
  constructor
  · rintro ⟨⟨w, ω'⟩, h, rfl⟩
    exact ((split_fix' hact hP S hS w ω').1 h).2
  · intro h
    exact ⟨(gW.one, ω), h, rfl⟩

theorem translate_img' (hact : GrpAct (semidirectGrp gW gΩ α hα) act) {a0 : A → Prop}
    (hP : AlcoveParabolic act gW gΩ a0) (S : A → Prop) (w0 : W) (hS : ∀ x, S x → a0 x)
    (ω : Ω) :
    (∃ x : W × Ω, PointFix act
      (translateSet (semidirectGrp gW gΩ α hα) act (w0, gΩ.one) S) x ∧ x.2 = ω) ↔
      PointFix act S (gW.one, ω) := by
  set E := semidirectGrp gW gΩ α hα with hE
  set g : W × Ω := (w0, gΩ.one) with hg
  have hmem : ∀ y, S y → translateSet E act g S (act g y) := by
    intro y hy
    unfold translateSet
    rw [act_inv_act' hact]
    exact hy
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hc : PointFix act S (E.mul (E.mul (E.inv g) x) g) := by
      intro y hy
      rw [hact.act_mul, hact.act_mul, hx _ (hmem y hy), act_inv_act' hact]
    have h2 : (E.mul (E.mul (E.inv g) x) g).2 = x.2 := by
      show gΩ.mul (gΩ.mul (gΩ.inv gΩ.one) x.2) gΩ.one = x.2
      rw [GrpData.inv_one', gΩ.one_mul, gΩ.mul_one]
    have := ((split_fix' hact hP S hS (E.mul (E.mul (E.inv g) x) g).1
      (E.mul (E.mul (E.inv g) x) g).2).1 hc).2
    rwa [h2] at this
  · intro h
    refine ⟨E.mul (E.mul g (gW.one, ω)) (E.inv g), ?_, ?_⟩
    · intro y hy
      unfold translateSet at hy
      rw [hact.act_mul, hact.act_mul, h _ hy, ← hact.act_mul, E.mul_inv, hact.act_one]
    · show gΩ.mul (gΩ.mul gΩ.one ω) (gΩ.inv gΩ.one) = ω
      rw [GrpData.inv_one', gΩ.one_mul, gΩ.mul_one]

end P2

theorem fin_mod_eq' (n : ℕ) {x y : ℕ} (hx : x < n) (hy : y < n)
    (h : (x : ZMod n) = (y : ZMod n)) : x = y := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h

theorem cast_shift' (n : ℕ) (hn : 0 < n) (i k : ℕ) :
    (((i + (n - k % n)) % n : ℕ) : ZMod n) = (i : ZMod n) - k := by
  rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub (Nat.mod_lt _ hn).le, ZMod.natCast_mod,
    ZMod.natCast_self]
  ring

theorem cyc_act' (n : ℕ) (hn : 0 < n) : GrpAct (cycGrp n hn) (cycShift n hn) where
  act_one := fun t => by
    funext i
    simp only [cycShift, cycGrp]
    congr 1
    apply Fin.ext
    apply fin_mod_eq' n (Nat.mod_lt _ hn) i.2
    rw [cast_shift' n hn]
    simp
  act_mul := fun a b t => by
    funext i
    simp only [cycShift, cycGrp]
    congr 1
    apply Fin.ext
    apply fin_mod_eq' n (Nat.mod_lt _ hn) (Nat.mod_lt _ hn)
    rw [cast_shift' n hn, cast_shift' n hn, cast_shift' n hn]
    simp only [ZMod.natCast_mod, Nat.cast_add]
    ring

theorem vert_act' (n : ℕ) (hn : 0 < n) : GrpAct (cycGrp n hn) (cycVertAct n hn) where
  act_one := fun i => by
    apply Fin.ext
    simp [cycVertAct, cycGrp, Nat.mod_eq_of_lt i.2]
  act_mul := fun a b i => by
    apply Fin.ext
    simp only [cycVertAct, cycGrp]
    apply fin_mod_eq' n (Nat.mod_lt _ hn) (Nat.mod_lt _ hn)
    simp only [ZMod.natCast_mod, Nat.cast_add]
    ring

theorem shift_zero' (n : ℕ) (hn : 0 < n) (k : Fin n) (t : Fin n → Int)
    (h : cycShift n hn k t = t) (ht : ∀ i : Fin n, t i = t ⟨0, hn⟩ → i.1 = 0) : k = ⟨0, hn⟩ := by
  have hidx : (k.1 + (n - k.1 % n)) % n = 0 := by
    rw [Nat.mod_eq_of_lt k.2, Nat.add_sub_cancel' k.2.le, Nat.mod_self]
  have := congrFun h k
  simp only [cycShift, hidx] at this
  apply Fin.ext
  exact ht k this.symm

theorem part3' (n : Nat) (hn : 0 < n) :
      GrpAct (cycGrp n hn) (cycShift n hn) ∧
      GrpAct (cycGrp n hn) (cycVertAct n hn) ∧
      (∀ (t : Fin n → Int) (k : Fin n),
        cycShift n hn k t = t → SetStab (cycVertAct n hn) (barySupport t) k) ∧
      (∀ k : Fin n, cycShift n hn k (fun _ => 1) = (fun _ => 1)) ∧
      (∀ k : Fin n,
        cycShift n hn k (fun i => if i.1 = 0 then 1 else 0) =
          (fun i => if i.1 = 0 then 1 else 0) →
        k = ⟨0, hn⟩) ∧
      (2 ≤ n →
        (∀ k : Fin n, SetStab (cycVertAct n hn)
          (barySupport (fun i : Fin n => if i.1 = 0 then (2 : Int) else 1)) k) ∧
        (∀ k : Fin n, cycShift n hn k (fun i : Fin n => if i.1 = 0 then (2 : Int) else 1) =
          (fun i : Fin n => if i.1 = 0 then (2 : Int) else 1) → k = ⟨0, hn⟩)) := by
  refine ⟨cyc_act' n hn, vert_act' n hn, ?_, fun k => rfl, ?_, ?_⟩
  · intro t k h x
    have := congrFun h (cycVertAct n hn k x)
    have e : t (cycVertAct n hn k x) = t x := by
      rw [← this]
      simp only [cycShift, cycVertAct]
      congr 1
      apply Fin.ext
      apply fin_mod_eq' n (Nat.mod_lt _ hn) x.2
      rw [cast_shift' n hn]
      simp only [ZMod.natCast_mod, Nat.cast_add]
      ring
    unfold barySupport
    rw [e]
  · intro k h
    refine shift_zero' n hn k _ h ?_
    intro i hi
    by_contra hne
    simp [hne] at hi
  · intro _
    refine ⟨?_, ?_⟩
    · intro k x
      unfold barySupport
      constructor <;> intro _ <;> dsimp only <;> split_ifs <;> norm_num
    · intro k h
      refine shift_zero' n hn k _ h ?_
      intro i hi
      by_contra hne
      simp [hne] at hi

theorem part4' :
    (GrpHom pgl2WeylGrp boolGrp pgl2Kappa ∧
      GrpAct pgl2WeylGrp pgl2Act ∧
      (∀ w, PointFix pgl2Act (pgl2Singleton 0) w → pgl2Kappa w = false) ∧
      (∀ b : Bool, ∃ w, PointFix pgl2Act (pgl2Singleton 1) w ∧ pgl2Kappa w = b) ∧
      (pgl2Act (1, false) 3 ≠ 3 ∧
        ∀ b : Bool, ∃ w, PointFix pgl2Act (pgl2Singleton 3) w ∧ pgl2Kappa w = b) ∧
      (∀ w, PointFix pgl2Act pgl2TwoAlcoves w → w = pgl2WeylGrp.one) ∧
      (SetStab pgl2Act pgl2TwoAlcoves (2, false) ∧
        pgl2Kappa (2, false) = false ∧
        ¬ PointFix pgl2Act pgl2TwoAlcoves (2, false))) := by
  refine ⟨⟨?_⟩, ⟨?_, ?_⟩, ?_, ?_, ⟨by decide, ?_⟩, ?_, ?_, by decide, ?_⟩
  · rintro ⟨a1, a2⟩ ⟨b1, b2⟩
    cases a2 <;> simp only [pgl2WeylGrp, pgl2Kappa, boolGrp] <;>
      rcases Int.emod_two_eq_zero_or_one a1 with h1 | h1 <;>
      rcases Int.emod_two_eq_zero_or_one b1 with h2 | h2
    all_goals simp [h1, h2] <;> omega
  · intro t
    simp [pgl2WeylGrp, pgl2Act]
  · rintro ⟨a1, a2⟩ ⟨b1, b2⟩ t
    cases a2 <;> cases b2 <;> simp [pgl2WeylGrp, pgl2Act] <;> ring
  · rintro ⟨m, s⟩ h
    have := h 0 rfl
    cases s <;> simp [pgl2Act] at this <;> subst this <;> decide
  · intro b
    cases b
    · exact ⟨(0, true), fun x hx => by simp [pgl2Act], by decide⟩
    · refine ⟨(1, false), fun x hx => ?_, by decide⟩
      simp only [pgl2Singleton] at hx
      subst hx
      decide
  · intro b
    cases b
    · exact ⟨(0, true), fun x hx => by simp [pgl2Act], by decide⟩
    · refine ⟨(3, false), fun x hx => ?_, by decide⟩
      simp only [pgl2Singleton] at hx
      subst hx
      decide
  · rintro ⟨m, s⟩ h
    have h0 := h 0 (Or.inl rfl)
    have h2 := h 2 (Or.inr (Or.inl rfl))
    cases s <;> simp [pgl2Act] at h0 h2 ⊢
    · omega
    · simp [pgl2WeylGrp]; omega
  · intro x
    simp [pgl2TwoAlcoves, pgl2Act]
    omega
  · intro h
    have := h 0 (Or.inl rfl)
    simp [pgl2Act] at this

theorem part5' :
      (∀ k : Fin 4, cycShift 4 (Nat.zero_lt_succ 3) k pgl4Vertex = pgl4Vertex ↔ k.1 = 0) ∧
      (∀ k : Fin 4, cycShift 4 (Nat.zero_lt_succ 3) k pgl4EdgeMid = pgl4EdgeMid ↔
        (k.1 = 0 ∨ k.1 = 2)) ∧
      (∀ k : Fin 4, SetStab (cycVertAct 4 (Nat.zero_lt_succ 3)) (barySupport pgl4EdgeOff) k ↔
        (k.1 = 0 ∨ k.1 = 2)) ∧
      (∀ k : Fin 4, cycShift 4 (Nat.zero_lt_succ 3) k pgl4EdgeOff = pgl4EdgeOff ↔ k.1 = 0) ∧
      (∀ k : Fin 4, cycShift 4 (Nat.zero_lt_succ 3) k pgl4Bary = pgl4Bary) := by
  refine ⟨?_, ?_, ?_, ?_, fun k => rfl⟩
  · decide
  · decide
  · unfold SetStab barySupport
    decide
  · decide

end OMA.S_mo_164475

open OMA.S_mo_164475 in
theorem OMA.solution : type_of% @OMA.S_mo_164475.main := by
  refine ⟨?_, ?_, fun n hn => part3' n hn, part4', part5'⟩
  · intro G Ω B gG gΩ κ act G' N S hκ hact hG' hsurj kerG' GS GS0
    exact part1' G Ω B gG gΩ κ act G' N S hκ hact hG' hsurj
  · intro W Ω A gW gΩ α hα act a0 gExt hact hP
    refine ⟨fun S hS => ⟨fun w ω => split_fix' hact hP S hS w ω,
      fun x y hx hy => coset_snd' hact S x y hx hy, fun ω => img_fix' hact hP S hS ω⟩, ?_⟩
    intro S w0 hS wS ω
    exact translate_img' hact hP S w0 hS ω
