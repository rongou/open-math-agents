-- Upstream: statements/mo-225681.lean (declaration OMA.S_mo_225681.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_225681
import Mathlib

open OMA.S_mo_225681

namespace SB225681

lemma ginv_inv (G : Grp) (g : G.Carrier) : G.inv (G.inv g) = g :=
  calc G.inv (G.inv g) = G.mul (G.inv (G.inv g)) G.one := (G.mul_one _).symm
    _ = G.mul (G.inv (G.inv g)) (G.mul (G.inv g) g) := by rw [G.inv_mul]
    _ = G.mul (G.mul (G.inv (G.inv g)) (G.inv g)) g := (G.mul_assoc _ _ _).symm
    _ = g := by rw [G.inv_mul, G.one_mul]

lemma frob1 (G H : Grp) (ι : GrpHom H G) (M : GMod H) :
    (∀ α, frobConst G H ι M (frobEval G H ι M α) = α) ∧
    (∀ m, frobEval G H ι M (frobConst G H ι M m) = m) := by
  refine ⟨fun α => ?_, fun m => Subtype.ext rfl⟩
  apply Subtype.ext; apply Subtype.ext; funext g
  show α.1.1 G.one = α.1.1 g
  have h := congrArg (fun x => x.1 G.one) (α.2 (G.inv g))
  change α.1.1 (G.mul (G.inv (G.inv g)) G.one) = α.1.1 G.one at h
  rw [ginv_inv, G.mul_one] at h
  exact h.symm

lemma frob2 (G H : Grp) (ι : GrpHom H G) (M N : GMod H) (f : GModHom M N)
    (α : Invariants (indMod G H ι M)) :
    frobEval G H ι N (invMap (indMap G H ι f) α) = invMap f (frobEval G H ι M α) :=
  Subtype.ext rfl

def mapMod (G H : Grp) (ι : GrpHom H G) (M : GMod H) : GMod H where
  Carrier := G.Carrier → M.Carrier
  act h α := fun g => M.act h (α (G.mul g (ι.toFun h)))
  act_one α := by
    funext g
    show M.act H.one (α (G.mul g (ι.toFun H.one))) = α g
    rw [ι.map_one, G.mul_one, M.act_one]
  act_mul h1 h2 α := by
    funext g
    show M.act (H.mul h1 h2) (α (G.mul g (ι.toFun (H.mul h1 h2)))) =
      M.act h1 (M.act h2 (α (G.mul (G.mul g (ι.toFun h1)) (ι.toFun h2))))
    rw [ι.map_mul, ← G.mul_assoc, M.act_mul]

def mapHom (G H : Grp) (ι : GrpHom H G) {M N : GMod H} (f : GModHom M N) :
    GModHom (mapMod G H ι M) (mapMod G H ι N) where
  toFun α := fun g => f.toFun (α g)
  map_act h α := by
    funext g
    exact f.map_act _ _

lemma part3 (G H : Grp) (ι : GrpHom H G) (hS : IsSplitLinearlyReductive H) :
    IsExactInd G H ι := by
  rintro M N f ⟨sec, hsec⟩ β
  obtain ⟨x, hx⟩ := hS (mapMod G H ι M) (mapMod G H ι N) (mapHom G H ι f)
    ⟨fun b g => sec (b g), fun b => funext fun g => hsec _⟩
    ⟨β.1, fun h => funext fun g => β.2 h g⟩
  refine ⟨⟨x.1, fun h g => congrFun (x.2 h) g⟩, Subtype.ext ?_⟩
  have hv := congrArg Subtype.val hx
  exact hv

def U : Grp where
  Carrier := Bool
  one := false
  mul := xor
  inv := id
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  inv_mul := by decide
  mul_inv := by decide

def MU : GMod U where
  Carrier := Bool
  act := xor
  act_one := by intro m; cases m <;> rfl
  act_mul := by intro a b m; cases a <;> cases b <;> cases m <;> rfl

def NU : GMod U where
  Carrier := Unit
  act := fun _ m => m
  act_one := fun _ => rfl
  act_mul := fun _ _ _ => rfl

def fU : GModHom MU NU where
  toFun := fun _ => ()
  map_act := fun _ _ => rfl

lemma fU_split : IsSplitSurj fU := ⟨fun _ => false, fun _ => rfl⟩

def yU : Invariants NU := ⟨(), fun _ => rfl⟩

lemma noinv (x : Invariants MU) : False := by
  obtain ⟨b, hb⟩ := x
  cases b
  · exact Bool.noConfusion (hb true : true = false)
  · exact Bool.noConfusion (hb true : false = true)

lemma notSLR : ¬ IsSplitLinearlyReductive U := by
  intro h
  obtain ⟨x, _⟩ := h MU NU fU fU_split yU
  exact noinv x

def idU : GrpHom U U where
  toFun := id
  map_one := rfl
  map_mul := fun _ _ => rfl

lemma exactU : IsExactInd U U idU := by
  rintro M N f ⟨sec, hsec⟩ β
  refine ⟨⟨fun g => M.act g (sec (β.1 false)), fun h g => ?_⟩, Subtype.ext ?_⟩
  · show M.act h (M.act (U.mul g (idU.toFun h)) (sec (β.1 false))) = M.act g (sec (β.1 false))
    rw [← M.act_mul]
    congr 1
    revert h g
    intro h g
    cases h <;> cases g <;> rfl
  · funext g
    show f.toFun (M.act g (sec (β.1 false))) = β.1 g
    rw [f.map_act, hsec]
    have e : U.mul false (idU.toFun g) = g := by cases g <;> rfl
    have hb := β.2 g false
    rw [e] at hb
    rw [← hb, ← N.act_mul]
    have hg : U.mul g g = U.one := by cases g <;> rfl
    rw [hg, N.act_one]

end SB225681

open SB225681 in
theorem OMA.solution : type_of% @OMA.S_mo_225681.main := by
  refine ⟨frob1, frob2, part3, fun G H ι hG => ?_,
    ⟨U, MU, NU, fU, fU_split, ⟨yU, fun x _ => noinv x⟩, notSLR⟩, ⟨U, U, idU, notSLR, exactU⟩⟩
  have dir : IsExactInd G H ι → IsSplitLinearlyReductive H := by
    intro hE M N f hf y
    obtain ⟨x, hx⟩ := hG _ _ (indMap G H ι f) (hE M N f hf) (frobConst G H ι N y)
    refine ⟨frobEval G H ι M x, ?_⟩
    rw [← frob2, hx]
    exact (frob1 G H ι N).2 y
  exact ⟨⟨dir, part3 G H ι⟩, fun ⟨h1, h2⟩ => h1 (dir h2)⟩
