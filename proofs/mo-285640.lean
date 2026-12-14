import OMAStatements.S_mo_285640
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Int.Init

open OMA.S_mo_285640

namespace OMA.P_mo_285640

theorem fibers (W A : AbelianCharGroup) (dec : DecidableEq A.Carrier)
    (ψ : CharGroupIso W A) (I : LocalInvData A) :
    (∀ η : W.Carrier → A.Carrier,
      (IsBijective η ∧ PreservesInv I ψ η) ↔
        ∃ σ : A.Carrier → A.Carrier,
          IsBijective σ ∧ (∀ a, I.eval (σ a) = I.eval a) ∧
          η = fun ρ => σ (ψ.toFun ρ)) ∧
    ((∀ η : W.Carrier → A.Carrier,
        IsBijective η → PreservesInv I ψ η → η = ψ.toFun) ↔
      (∀ a b, I.eval a = I.eval b → a = b)) := by
  have factor : ∀ η : W.Carrier → A.Carrier,
      (IsBijective η ∧ PreservesInv I ψ η) ↔
        ∃ σ : A.Carrier → A.Carrier,
          IsBijective σ ∧ (∀ a, I.eval (σ a) = I.eval a) ∧
          η = fun ρ => σ (ψ.toFun ρ) := by
    intro η
    constructor
    · rintro ⟨⟨g, hg, hg'⟩, hp⟩
      refine ⟨fun a => η (ψ.invFun a), ⟨fun a => ψ.toFun (g a), ?_, ?_⟩, ?_, ?_⟩
      · intro a
        simp only [hg, ψ.right_inv]
      · intro a
        simp only [ψ.left_inv, hg']
      · intro a
        exact (hp (ψ.invFun a)).trans (congrArg I.eval (ψ.right_inv a))
      · funext ρ
        simp only [ψ.left_inv]
    · rintro ⟨σ, ⟨g, hg, hg'⟩, hp, rfl⟩
      refine ⟨⟨fun a => ψ.invFun (g a), ?_, ?_⟩, fun ρ => hp (ψ.toFun ρ)⟩
      · intro ρ
        simp only [hg, ψ.left_inv]
      · intro a
        simp only [ψ.right_inv, hg']
  refine ⟨factor, ?_⟩
  constructor
  · intro unique a b hab
    letI := dec
    let σ := Equiv.swap a b
    have hs : ∀ x, I.eval (σ x) = I.eval x := by
      intro x
      change I.eval (Equiv.swap a b x) = I.eval x
      rw [Equiv.swap_apply_def]
      split
      · rename_i hx
        rw [hx]
        exact hab.symm
      · split
        · rename_i hx
          rw [hx]
          exact hab
        · rfl
    have h := (factor (fun ρ => σ (ψ.toFun ρ))).mpr
      ⟨σ, ⟨σ.symm, σ.left_inv, σ.right_inv⟩, hs, rfl⟩
    have eq := congrFun (unique _ h.1 h.2) (ψ.invFun a)
    change σ (ψ.toFun (ψ.invFun a)) = ψ.toFun (ψ.invFun a) at eq
    rw [ψ.right_inv] at eq
    exact ((Equiv.swap_apply_left a b).symm.trans eq).symm
  · intro inj η _ hp
    funext ρ
    exact inj _ _ (hp ρ)

def negIso : CharGroupIso archWeightGroup archWeightGroup where
  toFun := Int.neg
  invFun := Int.neg
  left_inv := Int.neg_neg
  right_inv := Int.neg_neg
  map_mul := fun _ _ => Int.neg_add

theorem negPreserves : PreservesInv archLEInv (idCharGroupIso archWeightGroup) negIso.toFun :=
  Int.natAbs_neg

theorem negDistinct : negIso.toFun ≠ fun x => x := by
  intro h
  have hh : -(1 : Int) = 1 := congrFun h (1 : Int)
  omega

theorem archLinear (η : CharGroupIso archWeightGroup archWeightGroup)
    (f : Int → Int) (add : ∀ x y, f (x + y) = f x + f y)
    (one : η.toFun (1 : Int) = f 1) : η.toFun = f := by
  let g : Int → Int := η.toFun
  change g 1 = f 1 at one
  change g = f
  have map (x y : Int) : g (x + y) = g x + g y := η.map_mul x y
  funext z
  refine z.inductionOn' 0 ?_ ?_ ?_
  · have h := map 0 0
    have h' := add 0 0
    simp only [Int.add_zero] at h h'
    omega
  · intro k _ ih
    rw [map, add, ih, one]
  · intro k _ ih
    have hk : k - 1 + 1 = k := by omega
    have h := map (k - 1) 1
    have h' := add (k - 1) 1
    rw [hk, ih, one] at h
    rw [hk] at h'
    omega

end OMA.P_mo_285640

open OMA.P_mo_285640

theorem OMA.solution : type_of% @OMA.S_mo_285640.main := by
  refine ⟨fibers, ⟨⟨negIso, negPreserves, negDistinct⟩, ?_, ?_⟩, ?_, ?_⟩
  · intro η hp
    have h : (η.toFun (1 : Int) : Int).natAbs = (1 : Int).natAbs := hp (1 : Int)
    rcases Int.natAbs_eq_natAbs_iff.mp h with h | h
    · exact Or.inl (archLinear η (fun x => x) (fun _ _ => rfl) h)
    · exact Or.inr (archLinear η Int.neg (fun _ _ => Int.neg_add) h)
  · intro η _ h
    exact archLinear η (fun x => x) (fun _ _ => rfl) h
  · intro W A ψ I T sep
    have unique (η : W.Carrier → A.Carrier) (hp : PreservesInv I ψ η)
        (twist : ∀ t ρ, T t → η (W.mul (ψ.invFun t) ρ) = A.mul t (η ρ)) :
        η = ψ.toFun := by
      funext ρ
      apply sep
      intro t ht
      have h := hp (W.mul (ψ.invFun t) ρ)
      rw [twist t ρ ht, ψ.map_mul, ψ.right_inv] at h
      exact h
    refine ⟨unique, ?_⟩
    intro η hp hm ht
    apply unique η hp
    intro t ρ hT
    rw [hm, ht t hT]
  · constructor
    · intro S inj η h
      funext ρ
      exact inj _ _ (fun v => (h v ρ).trans (S.compat v ρ).symm)
    · exact ⟨negIso, fun _ => negIso, negDistinct, fun _ => negPreserves, fun _ _ => rfl⟩
