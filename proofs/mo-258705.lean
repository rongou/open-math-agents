import OMAStatements.S_mo_258705
import Mathlib
open CategoryTheory OMA.S_mo_258705
namespace Work
abbrev C (G : ProfiniteGrp.{0}) := G →* Multiplicative K
def ev (G : ProfiniteGrp.{0}) : G →* Multiplicative (C G → K) where
  toFun x := Multiplicative.ofAdd fun c => (c x).toAdd
  map_one' := by ext c; exact (c.map_one)
  map_mul' x y := by ext c; exact c.map_mul x y
abbrev V (G : ProfiniteGrp.{0}) := Additive (ev G).range
instance (G : ProfiniteGrp.{0}) : Module K (V G) := AddCommGroup.zmodModule (n := 2) (by
  intro x
  rw [two_nsmul]
  change (x.toMul * x.toMul : (ev G).range) = 1
  apply Subtype.ext
  funext c
  change _ + _ = (0 : K)
  exact (by decide : ∀ a : ZMod 2, a + a = 0) _) 
def push {G H : ProfiniteGrp.{0}} (f : G ⟶ H) : (ev G).range →* (ev H).range where
  toFun x := ⟨Multiplicative.ofAdd (fun c => x.val.toAdd (c.comp f.hom.toMonoidHom)), by
    obtain ⟨a,ha⟩ := x.property
    exact ⟨f a, by rw [← ha]; rfl⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl
noncomputable def F : ProfiniteGrp.{0} ⥤ ModuleCat.{0} K where
  obj G := ModuleCat.of K (V G)
  map f := ModuleCat.ofHom ((push f).toAdditive.toZModLinearMap 2)
  map_id _ := by apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl
  map_comp _ _ := by apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl

def q (G : ProfiniteGrp.{0}) := (ev G).rangeRestrict
lemma inj (G : ProfiniteGrp.{0}) (h : Elementary G) : Function.Injective (q G) := by
  obtain ⟨n,⟨e⟩⟩ := h
  intro x y he
  apply e.injective
  funext i
  let c : C G := (AddMonoidHom.toMultiplicative (⟨⟨fun v : Fin n → K => v i, rfl⟩, fun _ _ => rfl⟩ : (Fin n → K) →+ K)).comp e.toMonoidHom
  exact congrArg (fun z : (ev G).range => z.val.toAdd c) he
instance (G : ProfiniteGrp.{0}) : LieRing (V G) where
  bracket _ _ := 0
  add_lie _ _ _ := by simp
  lie_add _ _ _ := by simp
  lie_self _ := rfl
  leibniz_lie _ _ _ := by simp
instance (G : ProfiniteGrp.{0}) : LieAlgebra K (V G) where
  lie_smul t _ _ := (smul_zero t).symm
noncomputable abbrev LF : ProfiniteGrp.{0} ⥤ LieObj where
  obj G := ⟨V G⟩
  map f := { (F.map f).hom with map_lie' := by intros; rfl }
  map_id _ := rfl
  map_comp _ _ := rfl
end Work
open Work
theorem OMA.solution : type_of% @OMA.S_mo_258705.main := by
  refine ⟨LF, ?_⟩
  intro G H h k
  let i := MulEquiv.ofBijective (q G) ⟨inj G h, (ev G).rangeRestrict_surjective⟩
  let j := MulEquiv.ofBijective (q H) ⟨inj H k, (ev H).rangeRestrict_surjective⟩
  constructor
  · intro f g he
    ext x
    apply inj H k
    dsimp [LF] at he x ⊢
    exact congrArg (fun l : (V G →ₗ⁅K⁆ V H) => (l (Additive.ofMul (q G x))).toMul) he
  · intro l
    dsimp [LF] at l
    let m : (ev G).range →* (ev H).range := l.toLinearMap.toAddMonoidHom.toMultiplicative
    let a := j.symm.toMonoidHom.comp (m.comp i.toMonoidHom)
    haveI : Finite G := by obtain ⟨n,⟨e⟩⟩ := h; exact Finite.of_injective e e.injective
    haveI : DiscreteTopology G := Finite.instDiscreteTopology
    let f : G ⟶ H := ConcreteCategory.ofHom (C := ProfiniteGrp) (X := G) (Y := H) ⟨a, continuous_of_discreteTopology⟩
    refine ⟨f, LieHom.ext fun x => ?_⟩
    dsimp [LF] at x
    obtain ⟨y,hy⟩ := i.surjective x.toMul
    change (push f) x.toMul = m x.toMul
    rw [← hy]
    exact j.apply_symm_apply (m (i y))
