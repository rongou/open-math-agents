import OMAStatements.S_mo_263525
import Mathlib

-- Problem: mo-263525
-- Upstream: https://mathoverflow.net/questions/263525
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_263525

open OMA.S_mo_263525

private theorem hom_neg {A B : AbGroup} (f : AbHom A B) (x : A.carrier) :
    f.toFun (A.neg x) = B.neg (f.toFun x) := by
  have h0 : f.toFun A.zero = B.zero := by
    have h := f.map_add A.zero A.zero
    rw [A.zero_add] at h
    calc
      f.toFun A.zero = B.add (f.toFun A.zero) B.zero := (B.add_zero _).symm
      _ = B.add (f.toFun A.zero)
          (B.add (f.toFun A.zero) (B.neg (f.toFun A.zero))) := by rw [B.add_neg]
      _ = B.add (B.add (f.toFun A.zero) (f.toFun A.zero))
          (B.neg (f.toFun A.zero)) := (B.add_assoc _ _ _).symm
      _ = B.add (f.toFun A.zero) (B.neg (f.toFun A.zero)) := by rw [← h]
      _ = B.zero := B.add_neg _
  have h := f.map_add x (A.neg x)
  rw [A.add_neg, h0] at h
  calc
    f.toFun (A.neg x) = B.add B.zero (f.toFun (A.neg x)) := (B.zero_add _).symm
    _ = B.add (B.add (B.neg (f.toFun x)) (f.toFun x)) (f.toFun (A.neg x)) := by
      rw [B.add_comm (B.neg (f.toFun x)), B.add_neg]
    _ = B.add (B.neg (f.toFun x)) (B.add (f.toFun x) (f.toFun (A.neg x))) :=
      B.add_assoc _ _ _
    _ = B.add (B.neg (f.toFun x)) B.zero := by rw [← h]
    _ = B.neg (f.toFun x) := B.add_zero _

private theorem pull_push {CHZ CHE CHX CHXt : AbGroup}
    (D : BlowupZeroCycleData CHZ CHE CHX CHXt) (y : CHXt.carrier) :
    D.piPull.toFun (D.piPush.toFun y) = y := by
  obtain ⟨e, x, rfl⟩ := D.beta_surj y
  have he := (D.beta_ker e (CHX.neg (D.iPush.toFun (D.gPush.toFun e)))).mpr
    ⟨D.gPush.toFun e, (D.phi_gPush e).symm, rfl⟩
  rw [hom_neg] at he
  have hj : D.jPush.toFun e = D.piPull.toFun (D.iPush.toFun (D.gPush.toFun e)) := by
    calc
      D.jPush.toFun e = CHXt.add (D.jPush.toFun e) CHXt.zero :=
        (CHXt.add_zero _).symm
      _ = CHXt.add (D.jPush.toFun e)
          (CHXt.add (CHXt.neg (D.piPull.toFun (D.iPush.toFun (D.gPush.toFun e))))
            (D.piPull.toFun (D.iPush.toFun (D.gPush.toFun e)))) := by
        rw [CHXt.add_comm (CHXt.neg _), CHXt.add_neg]
      _ = CHXt.add
          (CHXt.add (D.jPush.toFun e)
            (CHXt.neg (D.piPull.toFun (D.iPush.toFun (D.gPush.toFun e)))))
          (D.piPull.toFun (D.iPush.toFun (D.gPush.toFun e))) :=
        (CHXt.add_assoc _ _ _).symm
      _ = _ := by rw [he, CHXt.zero_add]
  rw [D.piPush.map_add, D.piPush_jPush, D.piPush_piPull, D.piPull.map_add, hj]

private theorem cone_normal {P : Type} (v : P) (c : ZeroCycle P) :
    ConeRatEquiv v c [(cycleDeg c, v)] := by
  induction c with
  | nil =>
    exact (ConeRatEquiv.zero_term []).symm
  | cons t c ih =>
    obtain ⟨m, p⟩ := t
    exact (ConeRatEquiv.ruling m p c).trans
      ((ConeRatEquiv.cons_congr (m, v) ih).trans (ConeRatEquiv.merge m (cycleDeg c) []))

private theorem cone_degree {P : Type} {v : P} {c1 c2 : ZeroCycle P}
    (h : ConeRatEquiv v c1 c2) : cycleDeg c1 = cycleDeg c2 := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | ruling => rfl
  | merge => simp [cycleDeg, add_assoc]
  | cons_congr term _ ih =>
    obtain ⟨m, p⟩ := term
    simp [cycleDeg, ih]
  | zero_term => simp [cycleDeg]

private theorem genus_pos (d : Nat) (hd : 3 ≤ d) : 1 ≤ planeCurveGenus d := by
  have h1 : 2 ≤ d - 1 := by omega
  have h2 : 1 ≤ d - 2 := by omega
  have h := Nat.mul_le_mul h1 h2
  unfold planeCurveGenus
  omega

private theorem genus_small (d : Nat) (hd : d = 1 ∨ d = 2) : planeCurveGenus d = 0 := by
  rcases hd with rfl | rfl <;> rfl

private theorem torsion_elem (g : Nat) (hg : 1 ≤ g) :
    ∃ t : Int × (Fin (2 * g) → Bool),
      t ≠ pic2TorsionZero g ∧ t.1 = 0 ∧
      pic2TorsionAdd g t t = pic2TorsionZero g := by
  refine ⟨(0, fun _ => true), ?_, rfl, rfl⟩
  intro h
  have hi : 0 < 2 * g := by omega
  have e := congrArg (fun x : Int × (Fin (2 * g) → Bool) => x.2 ⟨0, hi⟩) h
  simp [pic2TorsionZero] at e

private theorem no_torsion_embed (g : Nat) (hg : 1 ≤ g) :
    ¬ ∃ f : (Int × (Fin (2 * g) → Bool)) → Int,
      (∀ x y, f (pic2TorsionAdd g x y) = f x + f y) ∧
      (∀ x y, f x = f y → x = y) := by
  rintro ⟨f, hf, hinj⟩
  obtain ⟨t, ht, _, hdouble⟩ := torsion_elem g hg
  have hz := hf (pic2TorsionZero g) (pic2TorsionZero g)
  change f (pic2TorsionZero g) = _ at hz
  have hfz : f (pic2TorsionZero g) = 0 := by omega
  have he := hf t t
  rw [hdouble, hfz] at he
  exact ht (hinj t _ (by omega))

private theorem proj_zero_inj (g : Nat) (hg : g = 0) :
    ∀ x y : Int × (Fin (2 * g) → Bool), x.1 = y.1 → x = y := by
  subst g
  intro x y h
  apply Prod.ext h
  funext i
  exact Fin.elim0 i

end OMA.Aux_mo_263525

theorem OMA.solution : type_of% @OMA.S_mo_263525.main := by
  open OMA.S_mo_263525 OMA.Aux_mo_263525 in
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro CHZ CHE CHX CHXt D
    refine ⟨D.piPush_piPull, pull_push D, ?_, ?_⟩
    · intro x1 x2 h
      simpa only [D.piPush_piPull] using congrArg D.piPush.toFun h
    · intro y
      exact ⟨D.piPush.toFun y, pull_push D y⟩
  · intro r i hr hi hir
    omega
  · intro r k hr hk
    omega
  · intro P v
    refine ⟨cone_normal v, ?_⟩
    intro c1 c2
    constructor
    · exact cone_degree
    · intro h
      exact (cone_normal v c1).trans (h ▸ (cone_normal v c2).symm)
  · intro d hd
    constructor
    · intro hz
      by_contra h
      have hp := genus_pos d (by omega)
      omega
    · exact genus_small d
  · exact genus_pos
  · intro d hd
    exact ⟨no_torsion_embed _ (genus_pos d hd), torsion_elem _ (genus_pos d hd)⟩
  · intro d hd
    exact ⟨proj_zero_inj _ (genus_small d hd), fun m => ⟨(m, fun _ => false), rfl⟩⟩
