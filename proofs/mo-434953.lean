import OMAStatements.S_mo_434953
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_434953.Pf

instance azero (A : AbGroup) : Zero A.Carrier := ⟨A.zero⟩
instance aadd (A : AbGroup) : Add A.Carrier := ⟨A.add⟩
instance aneg (A : AbGroup) : Neg A.Carrier := ⟨A.neg⟩

instance acg (A : AbGroup) : AddCommGroup A.Carrier where
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero x := by
    show A.add x A.zero = x
    rw [A.add_comm]; exact A.zero_add x
  add_comm := A.add_comm
  neg_add_cancel := A.add_left_neg
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem ab_add (A : AbGroup) (x y : A.Carrier) : A.add x y = x + y := rfl
theorem ab_neg (A : AbGroup) (x : A.Carrier) : A.neg x = -x := rfl
theorem ab_zero (A : AbGroup) : A.zero = (0 : A.Carrier) := rfl
theorem ab_sub (A : AbGroup) (x y : A.Carrier) : abSub x y = x - y := by
  show x + -y = x - y
  rw [sub_eq_add_neg]

def toAH {A B : AbGroup} (f : AbHom A B) : A.Carrier →+ B.Carrier :=
  AddMonoidHom.mk' f.toFun f.map_add

theorem h_add {A B : AbGroup} (f : AbHom A B) (x y : A.Carrier) :
    f.toFun (x + y) = f.toFun x + f.toFun y := f.map_add x y
theorem h_zero {A B : AbGroup} (f : AbHom A B) : f.toFun 0 = 0 := (toAH f).map_zero
theorem h_neg {A B : AbGroup} (f : AbHom A B) (x : A.Carrier) :
    f.toFun (-x) = -f.toFun x := (toAH f).map_neg x
theorem h_sub {A B : AbGroup} (f : AbHom A B) (x y : A.Carrier) :
    f.toFun (x - y) = f.toFun x - f.toFun y := (toAH f).map_sub x y

theorem int_carrier_add (x y : intGroup.Carrier) : (x + y : intGroup.Carrier) = ((x : Int) + y : Int) := rfl
theorem int_carrier_neg (x : intGroup.Carrier) : (-x : intGroup.Carrier) = (-(x : Int) : Int) := rfl

theorem iota_sub (RI : RealWithInt) (a b : Int) :
    RI.iota.toFun (a - b) = RI.iota.toFun a - RI.iota.toFun b := by
  have := h_sub RI.iota a b
  exact this

theorem iota_neg (RI : RealWithInt) (a : Int) :
    RI.iota.toFun (-a) = - RI.iota.toFun a := h_neg RI.iota a

theorem iota_add (RI : RealWithInt) (a b : Int) :
    RI.iota.toFun (a + b) = RI.iota.toFun a + RI.iota.toFun b := h_add RI.iota a b

section
variable {RI : RealWithInt} (D : SphereBundleData RI)

theorem wd (y1 y2 : D.C2n1S.Carrier) (w1 w2 : D.C2nM.Carrier)
    (h1 : D.d1S.toFun y1 = 0) (h2 : D.d1S.toFun y2 = 0)
    (he : D.pi1.toFun y1 + D.d2M.toFun w1 = D.pi1.toFun y2 + D.d2M.toFun w2) :
    ∃ k : Int, D.Q.toFun y1 + D.P.toFun w1 - (D.Q.toFun y2 + D.P.toFun w2) =
      RI.iota.toFun k := by
  obtain ⟨τ, hτ⟩ := D.pi2_surj (w2 - w1)
  refine ⟨D.u.toFun (y1 - y2 - D.d2S.toFun τ), ?_⟩
  have hv := D.fiber_norm (y1 - y2 - D.d2S.toFun τ) ?_ ?_
  · rw [← hv, h_sub, h_sub, D.dQ_eq_piP, hτ, h_sub]; abel
  · rw [h_sub, h_sub, h1, h2, D.dS_sq]; show (0 : D.C2n2S.Carrier) - 0 - 0 = 0; abel
  · rw [h_sub, h_sub, D.pi_comm2, hτ, h_sub]
    have : D.pi1.toFun y1 - D.pi1.toFun y2 = D.d2M.toFun w2 - D.d2M.toFun w1 := by
      rw [sub_eq_sub_iff_add_eq_add, he]; abel
    rw [this]; abel_nf; rfl

theorem dT (w : D.C2nM.Carrier) :
    D.Q.toFun (D.s1.toFun (D.d2M.toFun w)) =
      D.P.toFun w - RI.iota.toFun (D.e.toFun w) +
        RI.iota.toFun (D.u.toFun (D.s1.toFun (D.d2M.toFun w))) := by
  obtain ⟨τ, hτ⟩ := D.pi2_surj w
  have hv := D.fiber_norm (D.s1.toFun (D.d2M.toFun w) - D.d2S.toFun τ) ?_ ?_
  · rw [h_sub, h_sub, D.dQ_eq_piP, D.du_eq_pie, hτ, h_sub] at hv
    rw [← sub_eq_zero]; rw [← sub_eq_zero] at hv; rw [← hv]; abel
  · rw [h_sub, D.s1_cycle _ (D.dM_sq w), D.dS_sq]; exact sub_self _
  · rw [h_sub, D.pi1_s1, D.pi_comm2, hτ]; exact sub_self _

theorem T1_val (x : D.C2n1M.Carrier) :
    (liftT1 D).toFun x = D.Q.toFun (D.s1.toFun x) - RI.iota.toFun (D.u.toFun (D.s1.toFun x)) :=
  ab_sub _ _ _

theorem T1_lift (z : D.C2n1M.Carrier) (y : D.C2n1S.Carrier) (w : D.C2nM.Carrier)
    (hz : D.d1M.toFun z = 0) (hy : D.d1S.toFun y = 0)
    (he : z = D.pi1.toFun y + D.d2M.toFun w) :
    ∃ k : Int, (liftT1 D).toFun z - (D.Q.toFun y + D.P.toFun w) = RI.iota.toFun k := by
  obtain ⟨k, hk⟩ := wd D (D.s1.toFun z) y 0 w (D.s1_cycle z hz) hy
    (by rw [D.pi1_s1, h_zero, add_zero]; exact he)
  refine ⟨@HSub.hSub ℤ ℤ ℤ _ k (D.u.toFun (D.s1.toFun z)), ?_⟩
  erw [iota_sub]; rw [← hk, T1_val, h_zero]; abel

theorem T0_lift (z : D.C2n1M.Carrier) (y : D.C2n1S.Carrier) (w : D.C2nM.Carrier)
    (hz : D.d1M.toFun z = 0) (hy : D.d1S.toFun y = 0)
    (he : z = D.pi1.toFun y + D.d2M.toFun w) :
    ∃ k : Int, (liftT0 D).toFun z - (D.Q.toFun y + D.P.toFun w) = RI.iota.toFun k := by
  obtain ⟨k, hk⟩ := wd D (D.s1.toFun z) y 0 w (D.s1_cycle z hz) hy
    (by rw [D.pi1_s1, h_zero, add_zero]; exact he)
  refine ⟨k, ?_⟩
  rw [← hk, h_zero]; show D.Q.toFun (D.s1.toFun z) - _ = _; abel

theorem T1_d (w : D.C2nM.Carrier) :
    (liftT1 D).toFun (D.d2M.toFun w) = D.P.toFun w - RI.iota.toFun (D.e.toFun w) := by
  rw [T1_val, dT]; abel

theorem T0_d (w : D.C2nM.Carrier) :
    (liftT0 D).toFun (D.d2M.toFun w) =
      D.P.toFun w - RI.iota.toFun ((cocycleC0 D).toFun w) := by
  show D.Q.toFun (D.s1.toFun (D.d2M.toFun w)) = _
  rw [dT]
  show _ = D.P.toFun w - RI.iota.toFun (abSub (D.e.toFun w) (D.u.toFun (D.s1.toFun (D.d2M.toFun w))))
  rw [ab_sub, h_sub]; abel

def negUS : AbHom D.C2n1M intGroup where
  toFun x := -(D.u.toFun (D.s1.toFun x))
  map_add x y := by
    show _ = (_ + _ : intGroup.Carrier)
    rw [ab_add, h_add, h_add]; abel

theorem C0_coh : IntCohomologous D.d2M (cocycleC0 D) D.e := by
  refine ⟨negUS D, fun w => ?_⟩
  rw [ab_sub]
  show D.e.toFun w - D.u.toFun (D.s1.toFun (D.d2M.toFun w)) - D.e.toFun w = _
  show _ = -(D.u.toFun (D.s1.toFun (D.d2M.toFun w)))
  abel

theorem indep (T : AbHom D.C2n1M RI.R) (c : AbHom D.C2nM intGroup)
    (diffInt : D.C2n1M.Carrier → Int)
    (hT : ∀ z : D.C2n1M.Carrier, D.d1M.toFun z = D.C2n2M.zero →
      abSub (T.toFun z) ((liftT1 D).toFun z) = RI.iota.toFun (diffInt z))
    (hc : ∀ w : D.C2nM.Carrier,
      T.toFun (D.d2M.toFun w) = abSub (D.P.toFun w) (RI.iota.toFun (c.toFun w))) :
    IntCohomologous D.d2M c D.e := by
  have hadd : ∀ z1 z2 : D.C2n1M.Carrier, D.d1M.toFun z1 = 0 → D.d1M.toFun z2 = 0 →
      diffInt (z1 + z2) = diffInt z1 + diffInt z2 := by
    intro z1 z2 h1 h2
    apply RI.iota_inj
    have h12 : D.d1M.toFun (z1 + z2) = 0 := by rw [h_add, h1, h2, add_zero]
    rw [iota_add, ← hT _ h1, ← hT _ h2, ← hT _ h12, ab_sub, ab_sub, ab_sub, h_add,
      h_add (liftT1 D)]
    abel
  let k : AbHom D.C2n1M intGroup :=
    { toFun := fun x => -(diffInt (D.cycleRetract.toFun x))
      map_add := fun x y => by
        show _ = (_ + _ : intGroup.Carrier)
        rw [ab_add, h_add, hadd _ _ (D.retract_cycle x) (D.retract_cycle y)]
        change -(diffInt _ + diffInt _) = @HAdd.hAdd ℤ ℤ ℤ _ (-(diffInt _)) (-(diffInt _))
        omega }
  refine ⟨k, fun w => ?_⟩
  have hcyc : D.d1M.toFun (D.d2M.toFun w) = 0 := D.dM_sq w
  have h1 := hT _ hcyc
  rw [hc, ab_sub, ab_sub, T1_d] at h1
  have h2 : RI.iota.toFun (diffInt (D.d2M.toFun w)) =
      RI.iota.toFun (@HSub.hSub ℤ ℤ ℤ _ (D.e.toFun w) (c.toFun w)) := by
    rw [← h1]; erw [iota_sub]; abel
  have h3 := RI.iota_inj _ _ h2
  change @HAdd.hAdd ℤ ℤ ℤ _ (c.toFun w) (@Neg.neg ℤ _ (D.e.toFun w)) =
    -(diffInt (D.cycleRetract.toFun (D.d2M.toFun w)))
  rw [D.retract_id_on_cycle _ hcyc, h3]
  omega

end

def mkAb (A : Type) [AddCommGroup A] : AbGroup where
  Carrier := A
  zero := 0
  add := (· + ·)
  neg := Neg.neg
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_left_neg := neg_add_cancel

def mkHom {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) :
    AbHom (mkAb A) (mkAb B) := ⟨f, f.map_add⟩

def mkHomZ {A : Type} [AddCommGroup A] (f : A →+ ℤ) : AbHom (mkAb A) intGroup :=
  ⟨f, f.map_add⟩

def wRI : RealWithInt where
  R := mkAb ℚ
  iota := ⟨fun n => Int.castAddHom ℚ n, fun x y => (Int.castAddHom ℚ).map_add x y⟩
  iota_inj _ _ h := Int.cast_inj.mp h

def qHom : ℤ × ℤ →+ ℚ :=
  AddMonoidHom.mk' (fun p => (p.1 : ℚ) / 2 + p.2) (by intro a b; simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]; ring)

theorem qz (t : ℤ) : ((0 : ℤ) : ℚ) / 2 + (t : ℚ) = t := by simp

def wD : SphereBundleData wRI where
  C2nM := mkAb ℤ
  C2n1M := mkAb ℤ
  C2n2M := mkAb ℤ
  d2M := mkHom 0
  d1M := mkHom 0
  dM_sq _ := rfl
  C2nS := mkAb ℤ
  C2n1S := mkAb (ℤ × ℤ)
  C2n2S := mkAb ℤ
  d2S := mkHom (AddMonoidHom.inr ℤ ℤ)
  d1S := mkHom 0
  dS_sq _ := rfl
  pi2 := mkHom (AddMonoidHom.id ℤ)
  pi1 := mkHom (AddMonoidHom.fst ℤ ℤ)
  pi0 := mkHom (AddMonoidHom.id ℤ)
  pi_comm2 _ := rfl
  pi_comm1 _ := rfl
  Q := ⟨fun p => qHom p, fun x y => qHom.map_add x y⟩
  P := ⟨fun p => Int.castAddHom ℚ p, fun x y => (Int.castAddHom ℚ).map_add x y⟩
  dQ_eq_piP τ := qz τ
  u := mkHomZ (AddMonoidHom.snd ℤ ℤ)
  e := mkHomZ (AddMonoidHom.id ℤ)
  du_eq_pie _ := rfl
  fiber_norm v _ h := by
    obtain ⟨a, b⟩ := v
    change a = 0 at h
    subst h
    exact qz b
  s1 := mkHom (AddMonoidHom.inl ℤ ℤ)
  pi1_s1 _ := rfl
  s1_cycle _ _ := rfl
  pi2_surj w := ⟨w, rfl⟩
  cycleRetract := mkHom (AddMonoidHom.id ℤ)
  retract_cycle _ := rfl
  retract_id_on_cycle _ _ := rfl

theorem witness : ∃ (RI : RealWithInt) (D : SphereBundleData RI) (w0 : D.C2nM.Carrier)
    (z0 : D.C2n1M.Carrier),
      D.e.toFun w0 ≠ intGroup.zero ∧
      D.d1M.toFun z0 = D.C2n2M.zero ∧
      ¬ ModInt RI ((liftT0 D).toFun z0) RI.R.zero := by
  refine ⟨wRI, wD, (1 : ℤ), (1 : ℤ), ?_, rfl, ?_⟩
  · show (1 : ℤ) ≠ 0
    decide
  · rintro ⟨k, hk⟩
    have hk' : ((1 : ℤ) : ℚ) / 2 + ((0 : ℤ) : ℚ) + -0 = (k : ℚ) := hk
    have h2 : (1 : ℚ) = 2 * (k : ℚ) := by
      simp at hk'; linarith
    have h3 : (1 : ℤ) = 2 * k := by exact_mod_cast h2
    omega

end OMA.S_mo_434953.Pf

theorem OMA.solution : type_of% @OMA.S_mo_434953.main := by
  refine ⟨fun RI D => ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩, OMA.S_mo_434953.Pf.witness⟩
  · intro z hz
    refine ⟨D.s1.toFun z, D.C2nM.zero, D.s1_cycle z hz, ?_⟩
    show z = D.pi1.toFun (D.s1.toFun z) + D.d2M.toFun 0
    rw [D.pi1_s1, OMA.S_mo_434953.Pf.h_zero, add_zero]
  · intro z y1 y2 w1 w2 h1 h2 e1 e2
    obtain ⟨k, hk⟩ := OMA.S_mo_434953.Pf.wd D y1 y2 w1 w2 h1 h2 (e1.symm.trans e2)
    exact ⟨k, by rw [OMA.S_mo_434953.Pf.ab_sub]; exact hk⟩
  · intro z y w hz hy he
    obtain ⟨k, hk⟩ := OMA.S_mo_434953.Pf.T1_lift D z y w hz hy he
    exact ⟨k, by rw [OMA.S_mo_434953.Pf.ab_sub]; exact hk⟩
  · intro w
    rw [OMA.S_mo_434953.Pf.ab_sub]; exact OMA.S_mo_434953.Pf.T1_d D w
  · intro z y w hz hy he
    obtain ⟨k, hk⟩ := OMA.S_mo_434953.Pf.T0_lift D z y w hz hy he
    exact ⟨k, by rw [OMA.S_mo_434953.Pf.ab_sub]; exact hk⟩
  · intro w
    rw [OMA.S_mo_434953.Pf.ab_sub]; exact OMA.S_mo_434953.Pf.T0_d D w
  · exact OMA.S_mo_434953.Pf.C0_coh D
  · exact OMA.S_mo_434953.Pf.indep D
