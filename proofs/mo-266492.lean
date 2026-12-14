import OMAStatements.S_mo_266492

/-!
Disproof of Denis T's signed pentagon assertion in MathOverflow question 266492
(https://mathoverflow.net/questions/266492). The counterexample is the regular
wreath product of the cyclic group of order two with the elementary abelian
group of order eight. The question cites a related regular-action construction
of Gupta and Levin (Arch. Math. 34, 1980).
-/

namespace PentagonCounterexample

open OMA.S_mo_266492

abbrev H := ZMod 2 × ZMod 2 × ZMod 2
abbrev V := H → ZMod 2
abbrev HM := Multiplicative H
abbrev VM := Multiplicative V

def translate (h : HM) : MulAut VM where
  toFun f := Multiplicative.ofAdd fun t => f.toAdd (t + h.toAdd)
  invFun f := Multiplicative.ofAdd fun t => f.toAdd (t - h.toAdd)
  left_inv f := by
    apply Multiplicative.toAdd.injective
    funext t
    show f.toAdd (t - h.toAdd + h.toAdd) = f.toAdd t
    rw [sub_add_cancel]
  right_inv f := by
    apply Multiplicative.toAdd.injective
    funext t
    show f.toAdd (t + h.toAdd - h.toAdd) = f.toAdd t
    rw [add_sub_cancel_right]
  map_mul' _ _ := rfl

def action : HM →* MulAut VM where
  toFun := translate
  map_one' := by
    ext f t
    show f.toAdd (t + 0) = f.toAdd t
    rw [add_zero]
  map_mul' h k := by
    ext f t
    show f.toAdd (t + (h.toAdd + k.toAdd)) = f.toAdd (t + h.toAdd + k.toAdd)
    rw [add_assoc]

abbrev G := VM ⋊[action] HM

def base (f : V) : G := SemidirectProduct.inl (Multiplicative.ofAdd f)

def top (h : H) : G := SemidirectProduct.inr (Multiplicative.ofAdd h)

def diff (h : H) (f : V) : V := fun t => f t + f (t + h)

theorem hinv (h : HM) : h⁻¹ = h := Multiplicative.toAdd.injective (ZModModule.neg_eq_self h.toAdd)

theorem vinv (f : VM) : f⁻¹ = f := Multiplicative.toAdd.injective (ZModModule.neg_eq_self f.toAdd)

theorem bracket_right (x y : G) : (bracket x y).right = 1 := by
  show x.right⁻¹ * y.right⁻¹ * x.right * y.right = 1
  rw [mul_right_comm, mul_assoc x.right⁻¹, inv_mul_cancel, mul_one, inv_mul_cancel]

theorem bracket_base (f : V) (y : G) :
    bracket (base f) y = base (diff y.right.toAdd f) := by
  apply SemidirectProduct.ext
  · simp only [bracket, SemidirectProduct.mul_left, SemidirectProduct.mul_right,
      SemidirectProduct.inv_left, SemidirectProduct.inv_right, base, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, inv_one, one_mul, mul_one, map_one, MulAut.one_apply, vinv, hinv]
    apply Multiplicative.toAdd.injective
    funext t
    show f t + y.left.toAdd (t + y.right.toAdd) + f (t + y.right.toAdd) +
      y.left.toAdd (t + y.right.toAdd) = f t + f (t + y.right.toAdd)
    rw [add_right_comm (f t + _) (f (t + y.right.toAdd)) (y.left.toAdd (t + y.right.toAdd))]
    rw [add_assoc (f t), ZModModule.add_self, add_zero]
  · exact bracket_right _ _

theorem double_diff (h : H) (f : V) : diff h (diff h f) = 0 := by
  funext t
  show f t + f (t + h) + (f (t + h) + f (t + h + h)) = 0
  rw [add_assoc t, ZModModule.add_self h, add_zero]
  rw [← add_assoc (f t + f (t + h)), add_assoc (f t), ZModModule.add_self, add_zero,
    ZModModule.add_self]

theorem group_engel : engelThree G := by
  intro x y
  have hb : bracket x y = base (bracket x y).left.toAdd := by
    apply SemidirectProduct.ext
    · rfl
    · exact bracket_right x y
  rw [hb, bracket_base, bracket_base, double_diff]
  exact (SemidirectProduct.inl : VM →* G).map_one

theorem bracket_top (a b : H) : bracket (top a) (top b) = 1 := by
  have h : Commute (top a) (top b) :=
    (Commute.all (Multiplicative.ofAdd a) (Multiplicative.ofAdd b)).map
      (SemidirectProduct.inr : HM →* G)
  unfold bracket
  rw [mul_assoc (top a)⁻¹, h.inv_right.eq.symm]
  group

def e₁ : H := (1, 0, 0)
def e₂ : H := (0, 1, 0)
def e₃ : H := (0, 0, 1)
def delta (h : H) : ZMod 2 := if h = 0 then 1 else 0

theorem first_nontrivial :
    bracket (bracket (bracket (base delta) (top e₁)) (top e₂)) (top e₃) ≠ 1 := by
  rw [bracket_base, bracket_base, bracket_base]
  intro he
  have h := congrArg (fun x => x.left.toAdd 0) he
  change diff e₃ (diff e₂ (diff e₁ delta)) 0 = 0 at h
  exact (by decide : diff e₃ (diff e₂ (diff e₁ delta)) 0 ≠ 0) h

theorem no_pentagon (s : Fin 5 → Bool) :
    pentagon s (base delta) (top e₁) (top e₂) (top e₃) ≠ 1 := by
  have hb₁ (x : G) : bracket x 1 = 1 := by simp [bracket]
  have hb₂ (x : G) : bracket 1 x = 1 := by simp [bracket]
  have hs (b : Bool) : signed b (1 : G) = 1 := by cases b <;> simp [signed]
  unfold pentagon
  rw [bracket_top, bracket_top]
  simp only [hb₁, hb₂, hs, mul_one]
  cases s 0 <;> simpa [signed] using first_nontrivial

end PentagonCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_266492.main) := by
  rintro ⟨s, hs⟩
  exact PentagonCounterexample.no_pentagon s
    ((hs PentagonCounterexample.G).mp PentagonCounterexample.group_engel _ _ _ _)
