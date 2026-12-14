import OMAStatements.S_mo_289470

open OMA.S_mo_289470

namespace OMA.P_mo_289470

variable {A : Type} [CommRing A] [Algebra ℝ A]

lemma sh_lin1 (l : List (X A)) : ∀ (s : ℤ) (f1 f2 g : F A) (c : ℤ),
    sh s (f1 + c • f2) g l = sh s f1 g l + c • sh s f2 g l := by
  induction l with
  | nil =>
    intro s f1 f2 g c
    simp only [sh, Pi.add_apply, Pi.smul_apply, add_mul, smul_mul_assoc]
  | cons x l ih =>
    intro s f1 f2 g c
    rw [sh.eq_2, sh.eq_2, sh.eq_2]
    have e : ins x (f1 + c • f2) = ins x f1 + c • ins x f2 := rfl
    rw [e, ih, ih]
    simp only [zsmul_eq_mul]
    ring

lemma sh_lin2 (l : List (X A)) : ∀ (s : ℤ) (f g1 g2 : F A) (c : ℤ),
    sh s f (g1 + c • g2) l = sh s f g1 l + c • sh s f g2 l := by
  induction l with
  | nil =>
    intro s f g1 g2 c
    simp only [sh, Pi.add_apply, Pi.smul_apply]
    simp only [zsmul_eq_mul]
    ring
  | cons x l ih =>
    intro s f g1 g2 c
    rw [sh.eq_2, sh.eq_2, sh.eq_2]
    have e : ins x (g1 + c • g2) = ins x g1 + c • ins x g2 := rfl
    rw [e, ih, ih]
    simp only [zsmul_eq_mul]
    ring

lemma lie_lin (x : X A) (l : List (X A)) : ∀ (f1 f2 : F A) (c : ℤ),
    lie x (f1 + c • f2) l = lie x f1 l + c • lie x f2 l := by
  induction l with
  | nil =>
    intro f1 f2 c
    simp only [lie, Pi.add_apply, Pi.smul_apply, map_add, map_zsmul]
  | cons y l ih =>
    intro f1 f2 c
    rw [lie.eq_2, lie.eq_2, lie.eq_2]
    have e : ins y (f1 + c • f2) = ins y f1 + c • ins y f2 := rfl
    rw [e, ih]
    simp only [ins, Pi.add_apply, Pi.smul_apply]
    simp only [zsmul_eq_mul]
    ring

lemma extD_lin (l : List (X A)) : ∀ (f1 f2 : F A) (c : ℤ),
    extD (f1 + c • f2) l = extD f1 l + c • extD f2 l := by
  induction l with
  | nil =>
    intro f1 f2 c
    simp only [extD, smul_zero, add_zero]
  | cons y l ih =>
    intro f1 f2 c
    rw [extD.eq_2, extD.eq_2, extD.eq_2]
    have e : ins y (f1 + c • f2) = ins y f1 + c • ins y f2 := rfl
    rw [e, ih, lie_lin]
    simp only [zsmul_eq_mul]
    ring

lemma ins_sh (x : X A) (s : ℤ) (f g : F A) :
    ins x (sh s f g) = sh (-s) (ins x f) g + s • sh s f (ins x g) := by
  funext l
  simp only [ins, Pi.add_apply, Pi.smul_apply, zsmul_eq_mul]
  rw [sh.eq_2]
  rfl

lemma ins_lie (x y : X A) (f : F A) :
    ins y (lie x f) = lie x (ins y f) + (-1 : ℤ) • ins ⁅x, y⁆ f := by
  funext l
  simp only [Pi.add_apply, Pi.smul_apply, neg_one_smul, Pi.neg_apply]
  show lie x f (y :: l) = _
  rw [lie.eq_2, sub_eq_add_neg]

lemma ins_extD (x : X A) (f : F A) :
    ins x (extD f) = lie x f + (-1 : ℤ) • extD (ins x f) := by
  funext l
  simp only [Pi.add_apply, Pi.smul_apply, neg_one_smul, Pi.neg_apply]
  show extD f (x :: l) = _
  rw [extD.eq_2, sub_eq_add_neg]

lemma lie_sh (x : X A) (l : List (X A)) : ∀ (s : ℤ) (f g : F A),
    lie x (sh s f g) l = sh s (lie x f) g l + sh s f (lie x g) l := by
  induction l with
  | nil =>
    intro s f g
    simp only [lie, sh, Derivation.leibniz, smul_eq_mul]
    ring
  | cons y l ih =>
    intro s f g
    rw [lie.eq_2, ins_sh, lie_lin, ih, ih, sh.eq_2, sh.eq_2,
      show ins ⁅x, y⁆ (sh s f g) l = sh s f g (⁅x, y⁆ :: l) from rfl, sh.eq_2, ins_lie, ins_lie,
      sh_lin1, sh_lin2]
    simp only [ins, zsmul_eq_mul]
    push_cast
    ring

lemma leib (l : List (X A)) : ∀ (s : ℤ), s * s = 1 → ∀ (f g : F A),
    extD (sh s f g) l = sh (-s) (extD f) g l + (s : A) * sh s f (extD g) l := by
  induction l with
  | nil =>
    intro s _ f g
    simp only [extD, sh, zero_mul, mul_zero, add_zero]
  | cons x l ih =>
    intro s hs f g
    have hs' : (s : A) * (s : A) = 1 := by rw [← Int.cast_mul, hs, Int.cast_one]
    have hn : (-s) * (-s) = 1 := by rw [neg_mul_neg, hs]
    rw [extD.eq_2, lie_sh, ins_sh, extD_lin, ih (-s) hn, ih s hs, sh.eq_2, sh.eq_2, ins_extD,
      ins_extD, sh_lin1, sh_lin2, neg_neg]
    simp only [zsmul_eq_mul]
    push_cast
    linear_combination (-sh s f (lie x g) l) * hs'

end OMA.P_mo_289470

theorem OMA.solution : type_of% @OMA.S_mo_289470.main := by
  intro A _ _ p q a b l _
  have h1 : ((-1 : ℤ) ^ p) * ((-1 : ℤ) ^ p) = 1 := by rw [← mul_pow]; norm_num
  have h := OMA.P_mo_289470.leib l ((-1 : ℤ) ^ p) h1 (ev a) (ev b)
  have e : -((-1 : ℤ) ^ p) = (-1) ^ (p + 1) := by ring
  rw [e] at h
  exact h
