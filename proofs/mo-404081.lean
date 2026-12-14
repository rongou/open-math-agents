import OMAStatements.S_mo_404081
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

open OMA.S_mo_404081

namespace OMA.P_mo_404081

instance (G : AbGroup) : AddCommGroup G.Carrier := by
  letI : Add G.Carrier := ⟨G.add⟩
  letI : Neg G.Carrier := ⟨G.neg⟩
  letI : Zero G.Carrier := ⟨G.zero⟩
  exact { AddGroup.ofRightAxioms G.add_assoc G.add_zero G.add_neg with add_comm := G.add_comm }

theorem stdAdd (G : AbGroup) (x y : G.Carrier) : G.add x y = x + y := rfl
theorem stdNeg (G : AbGroup) (x : G.Carrier) : G.neg x = -x := rfl
theorem stdZero (G : AbGroup) : G.zero = (0 : G.Carrier) := rfl
theorem stdSub (G : AbGroup) (x y : G.Carrier) : abSub G x y = x - y := rfl

def minusHom {G H : AbGroup} (f g : AbHom G H) : AbHom G H where
  toFun x := abSub H (f.toFun x) (g.toFun x)
  map_add x y := by simp only [f.map_add, g.map_add]; simp only [stdSub, stdAdd]; abel
  map_zero := by simp only [f.map_zero, g.map_zero]; simp only [stdSub, stdZero, sub_self]
  map_neg x := by simp only [f.map_neg, g.map_neg]; simp only [stdSub, stdNeg]; abel

def composeHom {G H J : AbGroup} (f : AbHom H J) (g : AbHom G H) : AbHom G J where
  toFun x := f.toFun (g.toFun x)
  map_add x y := by rw [g.map_add, f.map_add]
  map_zero := by rw [g.map_zero, f.map_zero]
  map_neg x := by rw [g.map_neg, f.map_neg]

def secondHom {G H J : AbGroup} (f : AbHom G (abProd H J)) : AbHom G J where
  toFun x := (f.toFun x).2
  map_add x y := congrArg Prod.snd (f.map_add x y)
  map_zero := congrArg Prod.snd f.map_zero
  map_neg x := congrArg Prod.snd (f.map_neg x)

def pairHom {G H J : AbGroup} (f : AbHom G H) (g : AbHom G J) : AbHom G (abProd H J) where
  toFun x := (f.toFun x, g.toFun x)
  map_add x y := Prod.ext (f.map_add x y) (g.map_add x y)
  map_zero := Prod.ext f.map_zero g.map_zero
  map_neg x := Prod.ext (f.map_neg x) (g.map_neg x)

def zeroHom (G H : AbGroup) : AbHom G H where
  toFun _ := H.zero
  map_add _ _ := (H.zero_add _).symm
  map_zero := rfl
  map_neg _ := by simp only [stdZero, stdNeg, neg_zero]

theorem mapSub {G H : AbGroup} (f : AbHom G H) (x y : G.Carrier) :
    f.toFun (abSub G x y) = abSub H (f.toFun x) (f.toFun y) := by
  simp only [abSub, f.map_add, f.map_neg]

abbrev intGroup : AbGroup :=
  ⟨Int, 0, (· + ·), Neg.neg, add_assoc, zero_add, add_zero, add_neg_cancel, add_comm⟩

def intScale (a : Int) : AbHom intGroup intGroup :=
  ⟨fun x => a*x, by intros; exact mul_add .., by exact mul_zero _, by intros; exact mul_neg ..⟩

def coeff (b : Bool) (n : Int) : Int := if b = true ∧ n = 0 then 1 else 0

theorem coeffSq (b : Bool) (n : Int) : coeff b n * coeff b (n+1) = 0 := by
  unfold coeff
  split_ifs <;> simp_all <;> omega

abbrev C (b : Bool) : ChainComplex where
  obj _ := intGroup
  d n := intScale (coeff b n)
  d_sq n x := by
    change coeff b n * (coeff b (n+1) * x) = 0
    rw [← mul_assoc, coeffSq, zero_mul]

def zmap (A B : ChainComplex) : ChainMap A B where
  f _ := zeroHom _ _
  comm n x := (B.d n).map_zero

def sgm (b : Bool) : ChainHomotopy
    (compChainMap (zmap (C false) (C false)) (zmap (C false) (C false)))
    (compChainMap (zmap (C b) (C false)) (zmap (C false) (C b))) where
  h n := zeroHom _ _
  eq n x := by simp [C, zeroHom, compChainMap, zmap, intScale, intGroup, abSub, coeff]

def row (a b : Int) : AbHom (abProd intGroup intGroup) intGroup where
  toFun x := a*x.1 + b*x.2
  map_add x y := by change a*(x.1+y.1)+b*(x.2+y.2) = _; dsimp [intGroup]; ring
  map_zero := by change a*0+b*0 = 0; simp
  map_neg x := by change a*(-x.1)+b*(-x.2) = -(a*x.1+b*x.2); ring

def cand (b : Bool) : ChainMap (homotopyFiber (zmap (C false) (C false)))
    (homotopyFiber (zmap (C b) (C false))) where
  f n := pairHom (row (coeff b n) 0) (row 0 (if b then 0 else 1))
  comm n x := by
    change Int × Int at x
    apply Prod.ext
    · change coeff b n * (coeff b (n+1)*x.1 + 0*x.2) = _
      simp [pairHom, row, homotopyFiber, C, zmap, zeroHom, intScale, intGroup, coeff, abSub]
      omega
    · simp [pairHom, row, homotopyFiber, C, zmap, zeroHom, intScale, intGroup, coeff, abSub]

def tw (b : Bool) : ChainHomotopy
    (compChainMap (fiberProj (zmap (C b) (C false))) (cand b))
    (compChainMap (zmap (C false) (C b)) (fiberProj (zmap (C false) (C false)))) where
  h n := row (if b then 1 else 0) 0
  eq n x := by
    change Int × Int at x
    cases b <;> simp [row, C, intScale, homotopyFiber, zmap, zeroHom, intGroup,
      coeff, abSub, compChainMap, fiberProj, cand, pairHom]

end OMA.P_mo_404081

open OMA.P_mo_404081

theorem OMA.solution : type_of% @OMA.S_mo_404081.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro Y Z Y' Z' g g' beta gamma sigma delta tau
    constructor
    · intro n x
      have ha := congrArg Prod.snd ((fibInducedMap g g' beta gamma sigma).comm n x)
      have hd := congrArg Prod.snd (delta.comm n x)
      have ht := congrArg (g'.f (n+1)).toFun (tau.eq n x)
      simp only [homotopyFiber, fibInducedMap, compChainMap, fiberProj, abProd] at ha hd ht
      simp only [AbHom.map_add, mapSub, ← g'.comm] at ht
      simp only [pastedLoop, homotopyFiber, abProd, AbHom.map_add, mapSub, ← g'.comm] at ha hd ht ⊢
      simp only [stdAdd, stdSub, stdZero, stdNeg] at ha hd ht ⊢
      linear_combination (norm := abel) hd - ha + ht
    · constructor
      · rintro ⟨k, ⟨K⟩⟩
        refine ⟨⟨fun n => minusHom (secondHom (k.h n)) (composeHom (g'.f (n+1+1)) (K.H n)), ?_⟩⟩
        intro n x
        have hk := congrArg Prod.snd (k.eq n x)
        have hK := congrArg (g'.f (n+1+1)).toFun (K.eq n x)
        simp only [homotopyFiber, fibInducedMap, abProd, abSub] at hk
        simp only [postCompDeg1, fiberProj, mapSub, ← g'.comm] at hK
        simp only [minusHom, secondHom, composeHom, pastedLoop, zeroDeg1, mapSub, ← g'.comm]
        simp only [homotopyFiber, abProd, abSub] at hK ⊢
        simp only [stdAdd, stdNeg, stdSub, stdZero] at hk hK ⊢
        linear_combination (norm := abel) -hk - hK
      · rintro ⟨H⟩
        let k : ChainHomotopy delta (fibInducedMap g g' beta gamma sigma) :=
          ⟨fun n => pairHom (tau.h n) (H.H n), by
            intro n x
            apply Prod.ext
            · exact tau.eq n x
            · have h := H.eq n x
              simp only [pastedLoop, zeroDeg1, homotopyFiber, abSub, abProd] at h
              dsimp only [pairHom, homotopyFiber, fibInducedMap, abProd, abSub]
              simp only [stdAdd, stdSub, stdNeg, stdZero] at h ⊢
              linear_combination (norm := abel) -h⟩
        refine ⟨k, ⟨⟨fun n => zeroHom _ _, ?_⟩⟩⟩
        intro n x
        simp only [zeroHom, AbHom.map_zero, k, postCompDeg1, fiberProj, pairHom]
        simp only [stdSub, stdZero, sub_self]
  · refine ⟨C false, C false, C false, C false, zmap _ _, zmap _ _, zmap _ _, zmap _ _, sgm false, cand false, tw false, ?_, ?_⟩
    · rintro ⟨H⟩
      have h := H.eq 0 ((0 : Int), (1 : Int))
      have hz := (H.H 0).map_zero
      change (H.H 0).toFun ((0 : Int), (0 : Int)) = (0 : Int) at hz
      change (0 : Int) * (H.H 1).toFun ((0 : Int), (1 : Int)) +
        -(H.H 0).toFun ((0 : Int), (0 : Int)) = -1 at h
      simp [hz] at h
    · rintro ⟨k⟩
      have h := congrArg Prod.snd (k.eq 0 ((0 : Int), (1 : Int)))
      have hz := (k.h 0).map_zero
      change (k.h 0).toFun ((0 : Int), (0 : Int)) = ((0 : Int), (0 : Int)) at hz
      change (0 : Int) + -(0 * ((k.h 1).toFun ((0 : Int), (1 : Int))).2) +
        ((k.h 0).toFun ((0 : Int), (0 : Int))).2 = 1 at h
      simp [hz] at h
  · refine ⟨C false, C false, C true, C false, zmap _ _, zmap _ _, zmap _ _, zmap _ _, sgm true, cand true, tw true, ?_, ?_, ?_, ?_⟩
    · refine ⟨0, ((1 : Int), (0 : Int)), ?_⟩
      change ((1 : Int), (0 : Int)) ≠ (0, 0)
      decide
    · refine ⟨0, ((1 : Int), (0 : Int)), ?_⟩
      change (1 : Int) ≠ 0
      decide
    · refine ⟨⟨fun n => zeroHom _ _, ?_⟩⟩
      intro n x
      change Int × Int at x
      change (0 : Int)*0 + -0 = (0 + -0) + (0 + -(0*x.1 + 0*x.2)) + -0
      simp
    · refine ⟨⟨fun n => pairHom ((tw true).h n) (zeroHom _ _), ?_⟩⟩
      intro n x
      change Int × Int at x
      apply Prod.ext
      · exact (tw true).eq n x
      · change (0 : Int) + -(0*0) + 0 = (0*x.1 + 0*x.2) + -(0 + -0)
        simp
