import OMAStatements.S_mo_171417
import Mathlib

open OMA.S_mo_171417

namespace OMA.P_mo_171417

variable {R : RawCommRing} {L M : RawLieAlg R}

def ag (h : IsLieAlg L) : AddCommGroup L.car :=
  letI : Add L.car := ⟨L.add⟩
  letI : Neg L.car := ⟨L.neg⟩
  letI : Zero L.car := ⟨L.zero⟩
  { AddGroup.ofRightAxioms h.add_assoc (fun x => (h.add_comm x L.zero).trans (h.zero_add x)) h.add_neg with
    add_comm := h.add_comm }

theorem az (h : IsLieAlg L) (a : L.car) : L.add a L.zero = a :=
  (h.add_comm _ _).trans (h.zero_add _)

theorem mapz (h : IsLieAlg L) (k : IsLieAlg M) (f : L.car → M.car)
    (hf : ∀ a b, f (L.add a b) = M.add (f a) (f b)) : f L.zero = M.zero := by
  letI := ag k
  have e := hf L.zero L.zero
  rw [h.zero_add] at e
  change f L.zero = f L.zero + f L.zero at e
  change f L.zero = 0
  exact add_left_cancel (show f L.zero + f L.zero = f L.zero + 0 by rw [← e, add_zero])

theorem mapn (h : IsLieAlg L) (k : IsLieAlg M) (f : L.car → M.car)
    (hf : ∀ a b, f (L.add a b) = M.add (f a) (f b)) (a : L.car) :
    f (L.neg a) = M.neg (f a) := by
  letI := ag k
  have e := hf a (L.neg a)
  rw [h.add_neg, mapz h k f hf] at e
  change 0 = f a + f (L.neg a) at e
  change f (L.neg a) = -f a
  exact eq_neg_of_add_eq_zero_right e.symm

theorem anti (h : IsLieAlg L) (a b : L.car) : L.br a b = L.neg (L.br b a) := by
  letI := ag h
  have e := h.br_self (L.add a b)
  rw [h.br_add_left, h.br_add_right, h.br_add_right, h.br_self, h.br_self, h.zero_add, az h] at e
  change L.br a b + L.br b a = 0 at e
  change L.br a b = - L.br b a
  exact eq_neg_of_add_eq_zero_left e

theorem grp {G H : RawGrp} {φ : RawGrpAction G H}
    (g : IsGrp G) (h : IsGrp H) (p : IsGrpAction φ) : IsGrp (semidirectGrp φ) := by
  constructor <;> intros <;> apply Prod.ext <;>
    simp [semidirectGrp, g.mul_assoc, h.mul_assoc, p.act_mul, p.act_map_mul,
      p.act_one, p.act_map_one, g.one_mul, g.mul_one, h.one_mul, h.mul_one,
      g.inv_mul, g.mul_inv, h.inv_mul, h.mul_inv, p.act_map_inv]
  rw [← p.act_mul, g.mul_inv, p.act_one, h.mul_inv]

set_option maxHeartbeats 4000000 in
theorem lie {G H : RawLieAlg R} {d : RawLieDerAction G H}
    (g : IsLieAlg G) (h : IsLieAlg H) (p : IsLieDerAction d) : IsLieAlg (semidirectLie d) := by
  letI := ag h
  have ha : ∀ a b : H.car, H.add a b = a + b := fun _ _ => rfl
  have hn : ∀ a : H.car, H.neg a = -a := fun _ => rfl
  have hz : H.zero = (0 : H.car) := rfl
  have bn := fun a => mapn h h (H.br a) (h.br_add_right a)
  have nb := fun b => mapn h h (fun a => H.br a b) (fun a c => h.br_add_left a c b)
  have dn := fun a => mapn h h (d.act a) (p.act_add_right a)
  have sn := fun r => mapn h h (H.smul r) (h.smul_add r)
  constructor <;> intros <;> apply Prod.ext
  all_goals dsimp only [semidirectLie, lieSub]
  all_goals first
    | apply g.add_assoc
    | apply h.add_assoc
    | apply g.zero_add
    | apply h.zero_add
    | apply g.add_neg
    | apply h.add_neg
    | apply g.add_comm
    | apply h.add_comm
    | apply g.smul_add
    | apply h.smul_add
    | apply g.add_smul
    | apply h.add_smul
    | apply g.mul_smul
    | apply h.mul_smul
    | apply g.one_smul
    | apply h.one_smul
    | apply g.br_add_left
    | apply g.br_add_right
    | apply g.br_smul_left
    | apply g.br_smul_right
    | apply g.br_self
    | apply g.jacobi
    | skip
  all_goals simp only [h.br_add_left, h.br_add_right, h.br_smul_left, h.br_smul_right,
      h.br_self, h.smul_add, p.act_add_left, p.act_add_right, p.act_smul_left, p.act_smul_right,
      p.act_der, p.act_br, bn, nb, dn, sn, lieSub]
  all_goals try (simp only [ha, hn, hz]; abel)
  rename_i a b c
  change H.car × G.car at a b c
  simp only [anti h (d.act a.2 b.1) c.1, anti h (d.act b.2 c.1) a.1,
    anti h (d.act c.2 a.1) b.1]
  have hj := h.jacobi a.1 b.1 c.1
  simp only [ha, hz] at hj
  simp only [ha, hn, hz]
  rw [← hj]
  abel

set_option maxHeartbeats 1000000 in
theorem hhom (D : RawSemidirectAdjointData) (v : IsValidAdjointData D) (a : D.H.car) :
    IsLieHom (semidirectLie D.dphi) (semidirectLie D.dphi)
      (fun yx => (D.hLie.add (D.adH a yx.1) (D.gamma a yx.2), yx.2)) := by
  let h := v.hLie_ok
  letI := ag h
  have ha : ∀ a b : D.hLie.car, D.hLie.add a b = a + b := fun _ _ => rfl
  have hn : ∀ a : D.hLie.car, D.hLie.neg a = -a := fun _ => rfl
  have bn := fun a => mapn h h (D.hLie.br a) (h.br_add_right a)
  have nb := fun b => mapn h h (fun a => D.hLie.br a b) (fun a c => h.br_add_left a c b)
  have sn := fun r => mapn h h (D.hLie.smul r) (h.smul_add r)
  have an := mapn h h (D.adH a) (v.adH_hom a).map_add
  constructor <;> intros <;> apply Prod.ext <;>
    simp only [semidirectLie, lieSub, (v.adH_hom a).map_add, (v.adH_hom a).map_smul,
      (v.adH_hom a).map_br, v.gamma_add, v.gamma_smul, h.smul_add, h.br_add_left,
      h.br_add_right, v.dphi_ok.act_add_right, an]
  all_goals try (simp only [ha, hn]; abel)
  rename_i x y
  rw [anti h (D.adH a x.1) (D.gamma a y.2)]
  have m₁ := v.gamma_br_mixed a x.2 y.1
  have m₂ := v.gamma_br_mixed a y.2 x.1
  have m₃ := v.gamma_mc a x.2 y.2
  simp only [lieSub, ha, hn] at m₁ m₂ m₃
  simp only [ha, hn]
  rw [← m₁, ← m₂, ← m₃]
  abel

theorem ghom (D : RawSemidirectAdjointData) (v : IsValidAdjointData D) (a : D.G.car) :
    IsLieHom (semidirectLie D.dphi) (semidirectLie D.dphi)
      (fun yx => (D.Phi a yx.1, D.adG a yx.2)) := by
  have pn := mapn v.hLie_ok v.hLie_ok (D.Phi a) (v.Phi_hom a).map_add
  constructor <;> intros <;> apply Prod.ext <;>
    simp [semidirectLie, lieSub, (v.Phi_hom a).map_add, (v.Phi_hom a).map_smul,
      (v.Phi_hom a).map_br, (v.adG_hom a).map_add, (v.adG_hom a).map_smul,
      (v.adG_hom a).map_br, pn, v.Phi_dphi_equiv]

theorem comp (D : RawSemidirectAdjointData) (v : IsValidAdjointData D)
    (p q : D.H.car × D.G.car) (x : D.hLie.car × D.gLie.car) :
    semidirectAdMap D ((semidirectGrp D.φ).mul p q) x =
      semidirectAdMap D p (semidirectAdMap D q x) := by
  apply Prod.ext <;> simp only [semidirectAdMap, semidirectGrp, v.adG_mul, v.adH_mul, v.Phi_mul,
    v.gamma_cocycle, v.gamma_equiv, (v.Phi_hom _).map_add, (v.adH_hom _).map_add,
    v.Phi_adH_equiv, v.hLie_ok.add_assoc]

theorem identity (D : RawSemidirectAdjointData) (v : IsValidAdjointData D)
    (x : D.hLie.car × D.gLie.car) : semidirectAdMap D (semidirectGrp D.φ).one x = x := by
  apply Prod.ext <;> simp [semidirectAdMap, semidirectGrp, v.adG_one, v.adH_one, v.Phi_one, v.gamma_one, az v.hLie_ok]

theorem part2 : part2_canonical_adjoint := by
  intro D v
  refine ⟨?_, identity D v, comp D v, ?_, ?_, ?_⟩
  · intro hg
    have h := hhom D v hg.1
    have g := ghom D v hg.2
    let f := fun yx : D.hLie.car × D.gLie.car =>
      (D.hLie.add (D.adH hg.1 yx.1) (D.gamma hg.1 yx.2), yx.2)
    exact ⟨fun x y => (congrArg f (g.map_add x y)).trans (h.map_add _ _),
      fun r x => (congrArg f (g.map_smul r x)).trans (h.map_smul _ _),
      fun x y => (congrArg f (g.map_br x y)).trans (h.map_br _ _)⟩
  · intro p x
    have h := grp v.G_ok v.H_ok v.φ_ok
    constructor
    · exact (comp D v p ((semidirectGrp D.φ).inv p) x).symm.trans
        ((congrArg (fun q => semidirectAdMap D q x) (h.mul_inv p)).trans (identity D v x))
    · exact (comp D v ((semidirectGrp D.φ).inv p) p x).symm.trans
        ((congrArg (fun q => semidirectAdMap D q x) (h.inv_mul p)).trans (identity D v x))
  · intro A h k l p x
    have e : (semidirectGrp D.φ).mul (p.1, D.G.one) (D.H.one, p.2) = p := by
      simp [semidirectGrp, v.φ_ok.act_one, v.G_ok.one_mul, v.H_ok.mul_one]
    calc
      A p x = A ((semidirectGrp D.φ).mul (p.1, D.G.one) (D.H.one, p.2)) x :=
        congrArg (fun q => A q x) e.symm
      _ = A (p.1, D.G.one) (A (D.H.one, p.2) x) := h _ _ _
      _ = semidirectAdMap D (p.1, D.G.one) (semidirectAdMap D (D.H.one, p.2) x) := by rw [l, k]
      _ = semidirectAdMap D ((semidirectGrp D.φ).mul (p.1, D.G.one) (D.H.one, p.2)) x :=
        (comp D v _ _ _).symm
      _ = semidirectAdMap D p x := congrArg (fun q => semidirectAdMap D q x) e
  · intro hp hg h g y x
    simp [semidirectAdMap, hp, hg, az v.hLie_ok]

theorem ia (a b : Int) : Int.add a b = a + b := rfl
theorem im (a b : Int) : Int.mul a b = a * b := rfl
theorem ine (a : Int) : Int.neg a = -a := rfl

end OMA.P_mo_171417

open OMA.P_mo_171417
theorem OMA.solution : type_of% @OMA.S_mo_171417.main := by
  refine ⟨⟨fun G H φ => grp, fun R g h d _ => lie⟩, part2, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor
    all_goals try (constructor <;> intros)
    all_goals intros
    all_goals try (constructor <;> intros)
    all_goals try (simp only [heisRawData, intRing, intAddGrp, int2AddGrp, intAbLie, int2AbLie,
      heisGrpAction, heisDerAction, lieSub, ia, im, ine])
    all_goals first | rfl | (apply Prod.ext <;> dsimp only <;> ring) | ring
  · constructor
    all_goals try (constructor <;> intros)
    all_goals intros
    all_goals try (constructor <;> intros)
    all_goals try (simp only [heisZeroGammaRawData, intRing, intAddGrp, int2AddGrp, intAbLie, int2AbLie,
      heisGrpAction, heisDerAction, lieSub, ia, im, ine])
    all_goals first | rfl | (apply Prod.ext <;> dsimp only <;> ring) | ring
  · intros
    apply Prod.ext <;> try rfl
    apply Prod.ext <;> dsimp [semidirectAdMap] <;> ring
  · constructor
    · rfl
    · change (((1 : Int), (0 : Int)), (0 : Int)) ≠ ((0, 0), 0)
      decide
  · decide
