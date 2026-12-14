import OMAStatements.S_mo_446376
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.Int.Defs

open OMA.S_mo_446376
open scoped BigOperators

namespace OMA.P_mo_446376

theorem firstPart : part1_discrete_fiber_sheaf_pushforward := by
  constructor
  · intro X Y G U
    let W := preimageOpen (projYMap (discreteTop X) Y) U
    let Wi := fun i : X => sliceOpen X Y i U
    have hs : ∀ i z, (Wi i).1 z → W.1 z := fun _ _ hp => hp.2
    have hc : ∀ z, W.1 z → ∃ i, (Wi i).1 z := fun z hz => ⟨z.1, rfl, hz⟩
    refine ⟨?_, ?_, ?_⟩
    · intro a b
      funext i
      exact G.res_hom (hs i) a b
    · intro s t h
      exact G.locality W Wi hs hc s t (fun i => congrFun h i)
    · intro si
      obtain ⟨s, h⟩ := G.gluing W Wi hs hc si (by
        intro i j V hi hj
        by_cases he : i = j
        · subst j
          rfl
        · apply G.locality (I := Empty) V (fun e => nomatch e)
            (fun e => nomatch e)
          · intro z hz
            exact (he ((hi z hz).1.symm.trans (hj z hz).1)).elim
          · intro e
            exact nomatch e)
      exact ⟨s, funext h⟩
  · refine ⟨fun _ => (1 : Int), ?_⟩
    rintro ⟨N, h⟩
    exact Int.one_ne_zero (h N (Nat.le_refl N))

def isoTrans {C : Cat.{1}} {A B D : C.Obj} (f : CatIso C A B)
    (g : CatIso C B D) : CatIso C A D where
  hom := C.comp g.hom f.hom
  inv := C.comp f.inv g.inv
  hom_inv := by
    rw [C.assoc, ← C.assoc f.hom, f.hom_inv, C.id_comp, g.hom_inv]
  inv_hom := by
    rw [C.assoc, ← C.assoc g.inv, g.inv_hom, C.id_comp, f.inv_hom]

def isoSymm {C : Cat.{1}} {A B : C.Obj} (f : CatIso C A B) : CatIso C B A :=
  ⟨f.inv, f.hom, f.inv_hom, f.hom_inv⟩

def mapIso {C D : Cat.{1}} (F : C.Obj → D.Obj)
    (fm : ∀ {A B : C.Obj}, C.Hom A B → D.Hom (F A) (F B))
    (hi : ∀ A, fm (C.id A) = D.id (F A))
    (hc : ∀ {A B E : C.Obj} (g : C.Hom B E) (f : C.Hom A B),
      fm (C.comp g f) = D.comp (fm g) (fm f))
    {A B : C.Obj} (f : CatIso C A B) : CatIso D (F A) (F B) where
  hom := fm f.hom
  inv := fm f.inv
  hom_inv := by rw [← hc, f.hom_inv, hi]
  inv_hom := by rw [← hc, f.inv_hom, hi]

def tensorRight (IC : IntegralCalculus) {S : IC.Space} {A B : (IC.D S).Obj}
    (f : CatIso (IC.D S) A B) (Q : (IC.D S).Obj) :
    CatIso (IC.D S) (IC.tensor A Q) (IC.tensor B Q) :=
  mapIso (fun T => IC.tensor T Q) (fun g => IC.tensor_map g ((IC.D S).id Q))
    (fun _ => IC.tensor_map_id _ _)
    (fun g h => by
      rw [← IC.tensor_map_comp, (IC.D S).id_comp]) f

def push2Iso (IC : IntegralCalculus) (X Y : IC.Space)
    {A B : (IC.D (IC.prod X Y)).Obj} (f : CatIso (IC.D (IC.prod X Y)) A B) :
    CatIso (IC.D Y) (IC.push2 X Y A) (IC.push2 X Y B) :=
  mapIso (IC.push2 X Y) (fun g => IC.push2_map (X := X) (Y := Y) g)
    (IC.push2_map_id (X := X) (Y := Y))
    (fun g h => IC.push2_map_comp (X := X) (Y := Y) g h) f

def pushYZIso (IC : IntegralCalculus) (X Y Z : IC.Space)
    {A B : (IC.D (IC.prod (IC.prod X Y) Z)).Obj} (f : CatIso (IC.D (IC.prod (IC.prod X Y) Z)) A B) :
    CatIso (IC.D (IC.prod Y Z)) (IC.pushYZ X Y Z A) (IC.pushYZ X Y Z B) :=
  mapIso (IC.pushYZ X Y Z) (fun g => IC.pushYZ_map (X := X) (Y := Y) (Z := Z) g)
    (IC.pushYZ_map_id (X := X) (Y := Y) (Z := Z))
    (fun g h => IC.pushYZ_map_comp (X := X) (Y := Y) (Z := Z) g h) f

theorem secondPart : part2_fourier_mukai_integral_calculus := by
  intro IC X Y Z P Q A
  let E := IC.pi1 X Z A
  let F := IC.tensor (IC.pi1 X Y A) P
  let T := IC.tensor (IC.piXY X Y Z P) (IC.piYZ X Y Z Q)
  let H := IC.tensor (IC.piXZ X Y Z E) T
  let a := tensorRight IC (IC.base_change X Y Z F) Q
  let b := IC.proj_formula_YZ X Y Z (IC.piXY X Y Z F) Q
  let c := tensorRight IC (IC.piXY_tensor X Y Z (IC.pi1 X Y A) P) (IC.piYZ X Y Z Q)
  let d := tensorRight IC (tensorRight IC (IC.pull_compat X Y Z A) (IC.piXY X Y Z P)) (IC.piYZ X Y Z Q)
  let e := IC.tensor_assoc (IC.piXZ X Y Z E) (IC.piXY X Y Z P) (IC.piYZ X Y Z Q)
  let f := IC.fubini X Y Z H
  let g := isoSymm (IC.proj_formula_XZ X Y Z E T)
  exact ⟨isoTrans (push2Iso IC Y Z (isoTrans a (isoTrans b (pushYZIso IC X Y Z
    (isoTrans c (isoTrans d e)))))) (isoTrans f (push2Iso IC X Z g))⟩

theorem sumFin_eq {n : Nat} (f : Fin n → Int) : sumFin f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    rw [sumFin, Fin.sum_univ_castSucc, ih]
    rfl

theorem thirdPart : part3_concrete_finite_fiber_summation_model := by
  constructor
  · intro m n k P Q A z
    simp only [finFM, finConv, sumFin_eq]
    change (∑ y : Fin n, (∑ x : Fin m, A x * P (x, y)) * Q (y,z)) =
      ∑ x : Fin m, A x * (∑ y : Fin n, P (x,y) * Q (y,z))
    simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  · refine ⟨fun _ => 1, fun _ => 1, fun _ => 1, ?_, ?_⟩ <;> decide

end OMA.P_mo_446376

theorem OMA.solution : type_of% @OMA.S_mo_446376.main := by
  exact ⟨OMA.P_mo_446376.firstPart, OMA.P_mo_446376.secondPart, OMA.P_mo_446376.thirdPart⟩
