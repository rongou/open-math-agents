import OMAStatements.S_mo_511454
import Mathlib

noncomputable section
open scoped TensorProduct
open Bialgebra Algebra.TensorProduct OMA.S_mo_511454
private abbrev D := Multiplicative (ZMod 2)
private abbrev G := D × D
private abbrev H := MonoidAlgebra ℂ G
private abbrev e (g : G) : H := MonoidAlgebra.single g 1
private def sw : G →* H := (MonoidAlgebra.of ℂ G).comp (MulEquiv.prodComm : G ≃* G).toMonoidHom
private def T : H →+* H := MonoidAlgebra.liftNCRingHom ((algebraMap ℂ H).comp (starRingEnd ℂ)) sw (by intros; apply Commute.all)
private lemma sg (g : G) (c : ℂ) : T (MonoidAlgebra.single g c) = MonoidAlgebra.single (g.2,g.1) (star c) := by simp [T, sw, MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, Prod.swap]
private local instance : StarRing H where
  star := T
  star_involutive a := by
    have eqn : T.comp T = RingHom.id H := by ext <;> simp [T, sw, MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single]
    exact DFunLike.congr_fun eqn a
  star_mul a b := by simp [mul_comm]
  star_add := T.map_add
private local instance : StarModule ℂ H where
  star_smul r a := by
    change T (r • a) = star r • T a
    simp [Algebra.smul_def, sg]; rfl
private lemma co (g : G) : comulAlgHom ℂ H (e g) = (e g) ⊗ₜ[ℂ] (e g) := by simp [e]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511454.main) := by
  intro h
  classical
  let d : D := Multiplicative.ofAdd 1
  let x := e (d,1)
  let K := Algebra.adjoin ℂ {x}
  have hx : x ∈ K := Algebra.subset_adjoin (Set.mem_singleton _)
  have hk : IsKacAlgebra H := by
    constructor
    · infer_instance
    · intro a
      have he : (comulAlgHom ℂ H).toRingHom.comp T = (starRingEnd _).comp (comulAlgHom ℂ H).toRingHom := by
        have hs (u : G) (r : ℂ) : star (MonoidAlgebra.single u r : H) = MonoidAlgebra.single (u.2,u.1) (star r) := sg u r
        ext g <;> simp [T, sw, MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single] <;> change _ = star (_ ⊗ₜ[ℂ] _) <;> simp [hs, Prod.swap] <;> rfl
      exact DFunLike.congr_fun he a
  have hc : IsLeftCoidealSubalgebra K := by
    let F := map (AlgHom.id ℂ H) K.val
    change K ≤ F.range.comap (comulAlgHom ℂ H)
    apply Algebra.adjoin_le
    intro y hy
    obtain rfl : y = x := Set.mem_singleton_iff.mp hy
    exact ⟨x ⊗ₜ[ℂ] (⟨x,hx⟩ : K), by simp [F,x,co]⟩
  have bad := h H hk K hc x hx
  let A := MonoidAlgebra ℂ D
  let P : H →ₐ[ℂ] A := MonoidAlgebra.lift ℂ A G ((MonoidAlgebra.of ℂ D).comp (MonoidHom.snd D D))
  let Q : H →ₐ[ℂ] A := MonoidAlgebra.lift ℂ A G 1
  have hh : K ≤ P.equalizer Q := by
    apply Algebra.adjoin_le
    intro y hy
    obtain rfl : y = x := Set.mem_singleton_iff.mp hy
    change P x = Q x
    simp [P,Q,x,e,MonoidAlgebra.of_apply]
    rfl
  have eq := hh bad
  change P (T x) = Q (T x) at eq
  simp [x,e,sg,P,Q,MonoidAlgebra.of_apply] at eq
  change MonoidAlgebra.single d (1 : ℂ) = MonoidAlgebra.single 1 1 at eq
  have ff := congrArg (fun z : A => z.coeff d) eq
  have hd : d ≠ 1 := by decide
  simp [MonoidAlgebra.coeff_single, hd, Ne.symm hd] at ff
