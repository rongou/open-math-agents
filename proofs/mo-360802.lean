import OMAStatements.S_mo_360802
import Mathlib.Logic.Equiv.Defs

/-!
# Proof of MathOverflow 360802 — 2-Categorical Constructions Preserving/Inducing Yoneda Structures

Pure constructive proof (zero `Classical.choice`) of all six clauses:
1. Lifting a Yoneda structure `Y` on `K` along `AlgebraYonedaLift K Y M` to `EM2Cat K M`;
2. Lifting a Yoneda structure `Y` on `K` along `CoalgebraYonedaLift K Y W` to `CoEM2Cat K W`;
3. Binary product preservation `prod2Cat K₁ K₂`;
4. Non-identity 2-cell witness in `witness2Cat`;
5. Non-vacuous Yoneda structure on `witness2Cat` with non-identity strict 2-monad and
   non-identity strict 2-comonad liftings;
6. Non-existence of any Yoneda structure on `bad2Cat` with an admissible object.
-/

namespace OMA.P_mo_360802

open OMA.S_mo_360802

/-! ### 1. Elementary `cast2` and `IsLeftKanExt` Transport Lemmas -/

private theorem cast2_trans (K : Strict2Cat) {A B : K.Obj}
    {u₁ u₂ u₃ v₁ v₂ v₃ : K.Hom1 A B}
    (hu₁ : u₁ = u₂) (hu₂ : u₂ = u₃) (hv₁ : v₁ = v₂) (hv₂ : v₂ = v₃)
    (γ : K.Hom2 u₁ v₁) :
    cast2 K hu₂ hv₂ (cast2 K hu₁ hv₁ γ) = cast2 K (hu₁.trans hu₂) (hv₁.trans hv₂) γ := by
  cases hu₁; cases hu₂; cases hv₁; cases hv₂; rfl

private theorem cast2_vcomp (K : Strict2Cat) {A B : K.Obj}
    {u₁ u₂ v₁ v₂ w₁ w₂ : K.Hom1 A B}
    (hu : u₁ = u₂) (hv : v₁ = v₂) (hw : w₁ = w₂)
    (x : K.Hom2 v₁ w₁) (y : K.Hom2 u₁ v₁) :
    cast2 K hu hw (K.vcomp x y) = K.vcomp (cast2 K hv hw x) (cast2 K hu hv y) := by
  cases hu; cases hv; cases hw; rfl

private theorem cast2_hcomp (K : Strict2Cat) {A B C : K.Obj}
    {u₁ u₂ u₁' u₂' : K.Hom1 A B} {v₁ v₂ v₁' v₂' : K.Hom1 B C}
    (hu₁ : u₁ = u₁') (hu₂ : u₂ = u₂') (hv₁ : v₁ = v₁') (hv₂ : v₂ = v₂')
    (γ : K.Hom2 v₁ v₂) (δ : K.Hom2 u₁ u₂) :
    K.hcomp (cast2 K hv₁ hv₂ γ) (cast2 K hu₁ hu₂ δ) =
      cast2 K (by rw [hv₁, hu₁]) (by rw [hv₂, hu₂]) (K.hcomp γ δ) := by
  cases hu₁; cases hu₂; cases hv₁; cases hv₂; rfl

private theorem cast2_onHom2 {K L : Strict2Cat} (F : Strict2Functor K L)
    {A B : K.Obj} {u₁ u₂ v₁ v₂ : K.Hom1 A B}
    (hu : u₁ = u₂) (hv : v₁ = v₂) (γ : K.Hom2 u₁ v₁) :
    F.onHom2 (cast2 K hu hv γ) =
      cast2 L (congrArg F.onHom1 hu) (congrArg F.onHom1 hv) (F.onHom2 γ) := by
  cases hu; cases hv; rfl

private theorem algHom2_ext {K : Strict2Cat} {M : Strict2Monad K} {A B : AlgObj M}
    {f g : AlgHom1 A B} {α β : AlgHom2 f g} (h : α.cell = β.cell) : α = β := by
  cases α; cases β; dsimp only at h; cases h; rfl

private theorem coalgHom2_ext {K : Strict2Cat} {W : Strict2Comonad K} {A B : CoalgObj W}
    {f g : CoalgHom1 A B} {α β : CoalgHom2 f g} (h : α.cell = β.cell) : α = β := by
  cases α; cases β; dsimp only at h; cases h; rfl

private def isLeftKanExt_castObj {K : Strict2Cat} {A B C₁ C₂ : K.Obj} (hC : C₁ = C₂)
    {f : K.Hom1 A B} {g : K.Hom1 A C₁} {e : K.Hom1 B C₁} {χ : K.Hom2 g (K.comp1 e f)}
    (hK : IsLeftKanExt K f g e χ) :
    IsLeftKanExt K f (hC ▸ g) (hC ▸ e) (cast2Obj K hC χ) := by
  cases hC; exact hK

private def isLeftKanExt_castEq {K : Strict2Cat} {A B C : K.Obj}
    {f : K.Hom1 A B} {g : K.Hom1 A C} {e : K.Hom1 B C}
    {χ₁ χ₂ : K.Hom2 g (K.comp1 e f)} (hχ : χ₁ = χ₂)
    (hK : IsLeftKanExt K f g e χ₁) :
    IsLeftKanExt K f g e χ₂ := by
  cases hχ; exact hK

/-! ### 2. Lifting Yoneda Structures to 2-Monad Algebras `EM2Cat K M` -/

private def alg_leftKan {K : Strict2Cat} {M : Strict2Monad K} {A B C : AlgObj M}
    (f : AlgHom1 A B) (g : AlgHom1 A C) (e : AlgHom1 B C)
    (χ : AlgHom2 g (emComp1 e f))
    (hBase : IsLeftKanExt K f.mor g.mor e.mor χ.cell)
    (hPres : IsLeftKanExt K (M.T.onHom1 f.mor)
      (K.comp1 C.act (M.T.onHom1 g.mor))
      (K.comp1 C.act (M.T.onHom1 e.mor))
      (cast2 K rfl (by dsimp only [emComp1]; rw [K.comp1_assoc, M.T.map_comp1])
        (whiskerL K C.act (M.T.onHom2 χ.cell)))) :
    IsLeftKanExt (EM2Cat K M) f g e χ := by
  intro (h : AlgHom1 B C)
  -- Forward map on 2-cells in EM2Cat K M
  let toF : AlgHom2 e h → AlgHom2 g (emComp1 h f) :=
    fun θ => emVcomp (emHcomp θ (emId2 f)) χ
  -- Helper: given φ : AlgHom2 g (emComp1 h f), its underlying θ₀ commutes with actions
  have hInvComm : ∀ (φ : AlgHom2 g (emComp1 h f)),
      let θ₀ := (hBase h.mor).val.symm φ.cell
      cast2 K e.comm h.comm (whiskerR K θ₀ B.act) = whiskerL K C.act (M.T.onHom2 θ₀) := by
    intro φ
    dsimp only
    let θ₀ : K.Hom2 e.mor h.mor := (hBase h.mor).val.symm φ.cell
    have hθ₀ : K.vcomp (whiskerR K θ₀ f.mor) χ.cell = φ.cell := by
      have h1 := (hBase h.mor).property θ₀
      have h2 := (hBase h.mor).val.apply_symm_apply φ.cell
      exact h1.symm.trans h2
    -- Prove equality by injectivity of hPres at (C.act ∘ T h.mor)
    let eqvP := (hPres (K.comp1 C.act (M.T.onHom1 h.mor))).val
    let propP := (hPres (K.comp1 C.act (M.T.onHom1 h.mor))).property
    apply eqvP.injective
    rw [propP, propP]
    -- Both sides paste to cast2 ... (whiskerL K C.act (M.T.onHom2 φ.cell))
    let χc : K.Hom2 g.mor (K.comp1 e.mor f.mor) := χ.cell
    let φc : K.Hom2 g.mor (K.comp1 h.mor f.mor) := φ.cell
    have hθ₀' : K.vcomp (whiskerR K θ₀ f.mor) χc = φc := hθ₀
    have hRHS : K.vcomp
        (whiskerR K (whiskerL K C.act (M.T.onHom2 θ₀)) (M.T.onHom1 f.mor))
        (cast2 K rfl (by rw [K.comp1_assoc, M.T.map_comp1])
          (whiskerL K C.act (M.T.onHom2 χc))) =
        cast2 K rfl (by rw [K.comp1_assoc, M.T.map_comp1])
          (whiskerL K C.act (M.T.onHom2 φc)) := by
      have step1 : whiskerR K (whiskerL K C.act (M.T.onHom2 θ₀)) (M.T.onHom1 f.mor) =
          cast2 K (by rw [K.comp1_assoc, M.T.map_comp1]) (by rw [K.comp1_assoc, M.T.map_comp1])
            (whiskerL K C.act (M.T.onHom2 (whiskerR K θ₀ f.mor))) := by
        change K.hcomp (K.hcomp (K.id2 C.act) (M.T.onHom2 θ₀)) (K.id2 (M.T.onHom1 f.mor)) = _
        have ha := K.hcomp_assoc (K.id2 C.act) (M.T.onHom2 θ₀) (K.id2 (M.T.onHom1 f.mor))
        change cast2 K (K.comp1_assoc _ _ _) (K.comp1_assoc _ _ _) _ = _ at ha
        have hb : K.hcomp (M.T.onHom2 θ₀) (K.id2 (M.T.onHom1 f.mor)) =
            cast2 K (M.T.map_comp1 e.mor f.mor) (M.T.map_comp1 h.mor f.mor)
              (M.T.onHom2 (K.hcomp θ₀ (K.id2 f.mor))) := by
          rw [← M.T.map_id2 f.mor, ← M.T.map_hcomp θ₀ (K.id2 f.mor)]
        have hc := cast2_hcomp K (M.T.map_comp1 e.mor f.mor) (M.T.map_comp1 h.mor f.mor) rfl rfl
          (K.id2 C.act) (M.T.onHom2 (K.hcomp θ₀ (K.id2 f.mor)))
        change K.hcomp (K.id2 C.act) (cast2 K _ _ _) = _ at hc
        have hstep : cast2 K (K.comp1_assoc C.act (M.T.onHom1 e.mor) (M.T.onHom1 f.mor))
            (K.comp1_assoc C.act (M.T.onHom1 h.mor) (M.T.onHom1 f.mor))
            (K.hcomp (K.hcomp (K.id2 C.act) (M.T.onHom2 θ₀)) (K.id2 (M.T.onHom1 f.mor))) =
            cast2 K (by rw [M.T.map_comp1]) (by rw [M.T.map_comp1])
              (K.hcomp (K.id2 C.act) (M.T.onHom2 (K.hcomp θ₀ (K.id2 f.mor)))) := by
          rw [ha, hb, hc]
        have hinv : K.hcomp (K.hcomp (K.id2 C.act) (M.T.onHom2 θ₀)) (K.id2 (M.T.onHom1 f.mor)) =
            cast2 K (K.comp1_assoc C.act (M.T.onHom1 e.mor) (M.T.onHom1 f.mor)).symm
              (K.comp1_assoc C.act (M.T.onHom1 h.mor) (M.T.onHom1 f.mor)).symm
              (cast2 K (K.comp1_assoc C.act (M.T.onHom1 e.mor) (M.T.onHom1 f.mor))
                (K.comp1_assoc C.act (M.T.onHom1 h.mor) (M.T.onHom1 f.mor))
                (K.hcomp (K.hcomp (K.id2 C.act) (M.T.onHom2 θ₀)) (K.id2 (M.T.onHom1 f.mor)))) := by
          rw [cast2_trans]; rfl
        rw [hinv, hstep, cast2_trans]; rfl
      rw [step1, ← cast2_vcomp K rfl _ _]
      congr 1
      change K.vcomp (K.hcomp (K.id2 C.act) (M.T.onHom2 (whiskerR K θ₀ f.mor)))
        (K.hcomp (K.id2 C.act) (M.T.onHom2 χc)) =
        K.hcomp (K.id2 C.act) (M.T.onHom2 φc)
      rw [K.interchange, K.vcomp_id_left, ← M.T.map_vcomp, hθ₀']
    have hLHS : K.vcomp
        (whiskerR K (cast2 K e.comm h.comm (whiskerR K θ₀ B.act)) (M.T.onHom1 f.mor))
        (cast2 K rfl (by rw [K.comp1_assoc, M.T.map_comp1])
          (whiskerL K C.act (M.T.onHom2 χc))) =
        cast2 K rfl (by rw [K.comp1_assoc, M.T.map_comp1])
          (whiskerL K C.act (M.T.onHom2 φc)) := by
      have hχ : cast2 K rfl
          (by rw [K.comp1_assoc, M.T.map_comp1] :
            K.comp1 C.act (M.T.onHom1 (K.comp1 e.mor f.mor)) =
              K.comp1 (K.comp1 C.act (M.T.onHom1 e.mor)) (M.T.onHom1 f.mor))
          (whiskerL K C.act (M.T.onHom2 χc)) =
          cast2 K g.comm
            (by rw [K.comp1_assoc, f.comm, ← K.comp1_assoc, e.comm] :
              K.comp1 (K.comp1 e.mor f.mor) A.act =
                K.comp1 (K.comp1 C.act (M.T.onHom1 e.mor)) (M.T.onHom1 f.mor))
            (whiskerR K χc A.act) := by
        have hχ2 : cast2 K g.comm
            (by rw [K.comp1_assoc, f.comm, ← K.comp1_assoc, e.comm, K.comp1_assoc, M.T.map_comp1] :
              K.comp1 (K.comp1 e.mor f.mor) A.act = K.comp1 C.act (M.T.onHom1 (K.comp1 e.mor f.mor)))
            (whiskerR K χc A.act) =
            whiskerL K C.act (M.T.onHom2 χc) := χ.comm2
        rw [← hχ2, cast2_trans]
      -- Rewrite whiskerR of cast2 of whiskerR θ₀ B.act using hcomp_assoc and f.comm
      have hθ_step : whiskerR K (cast2 K e.comm h.comm (whiskerR K θ₀ B.act)) (M.T.onHom1 f.mor) =
          cast2 K (by rw [K.comp1_assoc, f.comm, ← K.comp1_assoc, e.comm])
            (by rw [K.comp1_assoc, f.comm, ← K.comp1_assoc, h.comm])
            (whiskerR K (whiskerR K θ₀ f.mor) A.act) := by
        change K.hcomp (cast2 K e.comm h.comm (K.hcomp θ₀ (K.id2 B.act))) (K.id2 (M.T.onHom1 f.mor)) = _
        have h1 := cast2_hcomp K rfl rfl e.comm h.comm (K.hcomp θ₀ (K.id2 B.act)) (K.id2 (M.T.onHom1 f.mor))
        change K.hcomp (cast2 K e.comm h.comm (K.hcomp θ₀ (K.id2 B.act))) (K.id2 (M.T.onHom1 f.mor)) = _ at h1
        rw [h1]
        have ha1 := K.hcomp_assoc θ₀ (K.id2 B.act) (K.id2 (M.T.onHom1 f.mor))
        change cast2 K (K.comp1_assoc _ _ _) (K.comp1_assoc _ _ _) _ = _ at ha1
        have ha2 := K.hcomp_assoc θ₀ (K.id2 f.mor) (K.id2 A.act)
        change cast2 K (K.comp1_assoc _ _ _) (K.comp1_assoc _ _ _) _ = _ at ha2
        have hid : K.hcomp (K.id2 B.act) (K.id2 (M.T.onHom1 f.mor)) =
            cast2 K f.comm f.comm (K.hcomp (K.id2 f.mor) (K.id2 A.act)) := by
          rw [K.hcomp_id2, K.hcomp_id2]
          have hc : ∀ {u v : K.Hom1 (M.T.onObj A.carrier) B.carrier} (eq : u = v),
              K.id2 v = cast2 K eq eq (K.id2 u) := by intro _ _ eq; cases eq; rfl
          exact hc f.comm
        have h2 : K.hcomp θ₀ (K.hcomp (K.id2 B.act) (K.id2 (M.T.onHom1 f.mor))) =
            cast2 K (by rw [f.comm]) (by rw [f.comm])
              (K.hcomp θ₀ (K.hcomp (K.id2 f.mor) (K.id2 A.act))) := by
          rw [hid]
          exact cast2_hcomp K f.comm f.comm rfl rfl θ₀ (K.hcomp (K.id2 f.mor) (K.id2 A.act))
        have h3 : K.hcomp (K.hcomp θ₀ (K.id2 B.act)) (K.id2 (M.T.onHom1 f.mor)) =
            cast2 K (by rw [K.comp1_assoc, f.comm, ← K.comp1_assoc])
              (by rw [K.comp1_assoc, f.comm, ← K.comp1_assoc])
              (K.hcomp (K.hcomp θ₀ (K.id2 f.mor)) (K.id2 A.act)) := by
          have hinv : K.hcomp (K.hcomp θ₀ (K.id2 B.act)) (K.id2 (M.T.onHom1 f.mor)) =
              cast2 K (K.comp1_assoc e.mor B.act (M.T.onHom1 f.mor)).symm
                (K.comp1_assoc h.mor B.act (M.T.onHom1 f.mor)).symm
                (cast2 K (K.comp1_assoc e.mor B.act (M.T.onHom1 f.mor))
                  (K.comp1_assoc h.mor B.act (M.T.onHom1 f.mor))
                  (K.hcomp (K.hcomp θ₀ (K.id2 B.act)) (K.id2 (M.T.onHom1 f.mor)))) := by
            rw [cast2_trans]; rfl
          rw [hinv, ha1, h2, ← ha2, cast2_trans, cast2_trans]
        rw [h3, cast2_trans]; rfl
      rw [hχ, hθ_step, ← cast2_vcomp K g.comm _ _]
      have hv : K.vcomp (whiskerR K (whiskerR K θ₀ f.mor) A.act) (whiskerR K χc A.act) =
          whiskerR K φc A.act := by
        change K.vcomp (K.hcomp (whiskerR K θ₀ f.mor) (K.id2 A.act)) (K.hcomp χc (K.id2 A.act)) =
          K.hcomp φc (K.id2 A.act)
        rw [K.interchange, K.vcomp_id_left, hθ₀']
      rw [hv]
      have hφ : cast2 K g.comm
          (by rw [K.comp1_assoc, f.comm, ← K.comp1_assoc, h.comm, K.comp1_assoc, M.T.map_comp1] :
            K.comp1 (K.comp1 h.mor f.mor) A.act = K.comp1 C.act (M.T.onHom1 (K.comp1 h.mor f.mor)))
          (whiskerR K φc A.act) =
          whiskerL K C.act (M.T.onHom2 φc) := φ.comm2
      rw [← hφ, cast2_trans]
    exact hLHS.trans hRHS.symm
  let invF : AlgHom2 g (emComp1 h f) → AlgHom2 e h :=
    fun φ => ⟨(hBase h.mor).val.symm φ.cell, hInvComm φ⟩
  refine ⟨⟨toF, invF, ?_, ?_⟩, ?_⟩
  · intro θ
    apply algHom2_ext
    change (hBase h.mor).val.symm (K.vcomp (whiskerR K θ.cell f.mor) χ.cell) = θ.cell
    rw [← (hBase h.mor).property θ.cell]
    exact (hBase h.mor).val.left_inv θ.cell
  · intro φ
    apply algHom2_ext
    change K.vcomp (whiskerR K ((hBase h.mor).val.symm φ.cell) f.mor) χ.cell = φ.cell
    rw [← (hBase h.mor).property ((hBase h.mor).val.symm φ.cell)]
    exact (hBase h.mor).val.right_inv φ.cell
  · intro θ; rfl

/-- Construct the lifted Yoneda structure on `EM2Cat K M` from `AlgebraYonedaLift K Y M`. -/
def liftYonedaAlg {K : Strict2Cat} (Y : YonedaStructure K) (M : Strict2Monad K)
    (L : AlgebraYonedaLift K Y M) : YonedaStructure (EM2Cat K M) where
  Adm f := Y.Adm f.mor
  adm_comp g hf := Y.adm_comp g.mor hf
  P A hA := L.pAlg A hA
  y A hA := ⟨(L.pAlg_carrier A hA).symm ▸ Y.y A.carrier hA, L.y_comm A hA⟩
  y_adm A hA := by
    have h : ∀ {C₁ C₂ : K.Obj} (hC : C₁ = C₂) (u : K.Hom1 A.carrier C₁),
        Y.Adm u → Y.Adm (hC ▸ u) := by intro _ _ hC u hu; cases hC; exact hu
    exact h (L.pAlg_carrier A hA).symm (Y.y A.carrier hA) (Y.y_adm A.carrier hA)
  nerve {A B} hA f hf := ⟨(L.pAlg_carrier A hA).symm ▸ Y.nerve hA f.mor hf, L.nerve_comm hA f hf⟩
  chi {A B} hA f hf := ⟨cast2Obj K (L.pAlg_carrier A hA).symm (Y.chi hA f.mor hf), L.chi_comm2 hA f hf⟩
  nerve_leftKan {A B} hA f hf :=
    alg_leftKan f
      ⟨(L.pAlg_carrier A hA).symm ▸ Y.y A.carrier hA, L.y_comm A hA⟩
      ⟨(L.pAlg_carrier A hA).symm ▸ Y.nerve hA f.mor hf, L.nerve_comm hA f hf⟩
      ⟨cast2Obj K (L.pAlg_carrier A hA).symm (Y.chi hA f.mor hf), L.chi_comm2 hA f hf⟩
      (isLeftKanExt_castObj (L.pAlg_carrier A hA).symm (Y.nerve_leftKan hA f.mor hf))
      (L.nerve_pres hA f hf)
  y_dense (A : AlgObj M) (hA : Y.Adm (K.id1 A.carrier)) := by
    let yA : AlgHom1 A (L.pAlg A hA) :=
      ⟨(L.pAlg_carrier A hA).symm ▸ Y.y A.carrier hA, L.y_comm A hA⟩
    let χ_dense : AlgHom2 yA (emComp1 (emId1 (L.pAlg A hA)) yA) :=
      cast2 (EM2Cat K M) rfl ((EM2Cat K M).comp1_id_left yA).symm (emId2 yA)
    have hcell_eq : χ_dense.cell =
        cast2 K rfl (K.comp1_id_left yA.mor).symm (K.id2 yA.mor) := by
      have hc : ∀ {u₁ u₂ v₁ v₂ : AlgHom1 A (L.pAlg A hA)} (hu : u₁ = u₂) (hv : v₁ = v₂)
          (γ : AlgHom2 u₁ v₁),
          (cast2 (EM2Cat K M) hu hv γ).cell =
            cast2 K (congrArg AlgHom1.mor hu) (congrArg AlgHom1.mor hv) γ.cell := by
        intro _ _ _ _ hu hv γ; cases hu; cases hv; rfl
      exact hc rfl ((EM2Cat K M).comp1_id_left yA).symm (emId2 yA)
    have hBase0 : IsLeftKanExt K yA.mor yA.mor (K.id1 (L.pAlg A hA).carrier)
        (cast2 K rfl (K.comp1_id_left yA.mor).symm (K.id2 yA.mor)) := by
      have h : ∀ {C₁ C₂ : K.Obj} (hC : C₁ = C₂) (u : K.Hom1 A.carrier C₁),
          IsLeftKanExt K u u (K.id1 C₁) (cast2 K rfl (K.comp1_id_left u).symm (K.id2 u)) →
          IsLeftKanExt K (hC ▸ u) (hC ▸ u) (K.id1 C₂)
            (cast2 K rfl (K.comp1_id_left (hC ▸ u)).symm (K.id2 (hC ▸ u))) := by
        intro _ _ hC u hK; cases hC; exact hK
      exact h (L.pAlg_carrier A hA).symm (Y.y A.carrier hA) (Y.y_dense A.carrier hA)
    have hBase : IsLeftKanExt K yA.mor yA.mor (emId1 (L.pAlg A hA)).mor χ_dense.cell :=
      isLeftKanExt_castEq hcell_eq.symm hBase0
    have hPres_eq :
        cast2 K rfl
          (by rw [K.comp1_assoc, M.T.map_id1, K.comp1_id_left] :
            K.comp1 (L.pAlg A hA).act (M.T.onHom1 yA.mor) =
              K.comp1 (K.comp1 (L.pAlg A hA).act (M.T.onHom1 (K.id1 (L.pAlg A hA).carrier)))
                (M.T.onHom1 yA.mor))
          (K.id2 (K.comp1 (L.pAlg A hA).act (M.T.onHom1 yA.mor))) =
        cast2 K rfl
          (by rw [K.comp1_assoc, M.T.map_comp1] :
            K.comp1 (L.pAlg A hA).act (M.T.onHom1 (K.comp1 (K.id1 (L.pAlg A hA).carrier) yA.mor)) =
              K.comp1 (K.comp1 (L.pAlg A hA).act (M.T.onHom1 (K.id1 (L.pAlg A hA).carrier)))
                (M.T.onHom1 yA.mor))
          (whiskerL K (L.pAlg A hA).act (M.T.onHom2 (χ_dense.cell : K.Hom2 yA.mor (K.comp1 (K.id1 (L.pAlg A hA).carrier) yA.mor)))) := by
      rw [hcell_eq, cast2_onHom2 M.T rfl (K.comp1_id_left yA.mor).symm (K.id2 yA.mor), M.T.map_id2]
      change _ = cast2 K rfl _ (K.hcomp (K.id2 (L.pAlg A hA).act) (cast2 K rfl _ (K.id2 (M.T.onHom1 yA.mor))))
      have hc := cast2_hcomp K rfl (congrArg M.T.onHom1 (K.comp1_id_left yA.mor).symm) rfl rfl
        (K.id2 (L.pAlg A hA).act) (K.id2 (M.T.onHom1 yA.mor))
      change K.hcomp (K.id2 (L.pAlg A hA).act) (cast2 K rfl _ _) = _ at hc
      rw [hc, K.hcomp_id2, cast2_trans]
    exact alg_leftKan yA yA (emId1 (L.pAlg A hA)) χ_dense hBase
      (isLeftKanExt_castEq hPres_eq (L.dense_pres A hA))

/-! ### 3. Lifting Yoneda Structures to 2-Comonad Coalgebras `CoEM2Cat K W` -/

private def coalg_leftKan {K : Strict2Cat} {W : Strict2Comonad K} {A B C : CoalgObj W}
    (f : CoalgHom1 A B) (g : CoalgHom1 A C) (e : CoalgHom1 B C)
    (χ : CoalgHom2 g (coemComp1 e f))
    (hBase : IsLeftKanExt K f.mor g.mor e.mor χ.cell)
    (hPres : IsLeftKanExt K f.mor
      (K.comp1 C.coact g.mor)
      (K.comp1 C.coact e.mor)
      (cast2 K rfl (K.comp1_assoc _ _ _).symm (whiskerL K C.coact χ.cell))) :
    IsLeftKanExt (CoEM2Cat K W) f g e χ := by
  intro (h : CoalgHom1 B C)
  let toF : CoalgHom2 e h → CoalgHom2 g (coemComp1 h f) :=
    fun θ => coemVcomp (coemHcomp θ (coemId2 f)) χ
  have hInvComm : ∀ (φ : CoalgHom2 g (coemComp1 h f)),
      let θ₀ := (hBase h.mor).val.symm φ.cell
      cast2 K e.comm h.comm (whiskerR K (W.G.onHom2 θ₀) B.coact) = whiskerL K C.coact θ₀ := by
    intro φ
    dsimp only
    let θ₀ : K.Hom2 e.mor h.mor := (hBase h.mor).val.symm φ.cell
    have hθ₀ : K.vcomp (whiskerR K θ₀ f.mor) χ.cell = φ.cell := by
      have h1 := (hBase h.mor).property θ₀
      have h2 := (hBase h.mor).val.apply_symm_apply φ.cell
      exact h1.symm.trans h2
    let eqvP := (hPres (K.comp1 C.coact h.mor)).val
    let propP := (hPres (K.comp1 C.coact h.mor)).property
    apply eqvP.injective
    rw [propP, propP]
    let χc : K.Hom2 g.mor (K.comp1 e.mor f.mor) := χ.cell
    let φc : K.Hom2 g.mor (K.comp1 h.mor f.mor) := φ.cell
    have hθ₀' : K.vcomp (whiskerR K θ₀ f.mor) χc = φc := hθ₀
    have hRHS : K.vcomp
        (whiskerR K (whiskerL K C.coact θ₀) f.mor)
        (cast2 K rfl (K.comp1_assoc C.coact e.mor f.mor).symm (whiskerL K C.coact χc)) =
        cast2 K rfl (K.comp1_assoc C.coact h.mor f.mor).symm (whiskerL K C.coact φc) := by
      have ha := K.hcomp_assoc (K.id2 C.coact) θ₀ (K.id2 f.mor)
      change cast2 K (K.comp1_assoc _ _ _) (K.comp1_assoc _ _ _) _ = _ at ha
      have h1 : whiskerR K (whiskerL K C.coact θ₀) f.mor =
          cast2 K (K.comp1_assoc C.coact e.mor f.mor).symm (K.comp1_assoc C.coact h.mor f.mor).symm
            (whiskerL K C.coact (whiskerR K θ₀ f.mor)) := by
        change K.hcomp (K.hcomp (K.id2 C.coact) θ₀) (K.id2 f.mor) =
          cast2 K _ _ (K.hcomp (K.id2 C.coact) (K.hcomp θ₀ (K.id2 f.mor)))
        rw [← ha, cast2_trans]; rfl
      rw [h1, ← cast2_vcomp K rfl (K.comp1_assoc C.coact e.mor f.mor).symm (K.comp1_assoc C.coact h.mor f.mor).symm]
      congr 1
      change K.vcomp (K.hcomp (K.id2 C.coact) (whiskerR K θ₀ f.mor)) (K.hcomp (K.id2 C.coact) χc) =
        K.hcomp (K.id2 C.coact) φc
      rw [K.interchange, K.vcomp_id_left, hθ₀']
    have hLHS : K.vcomp
        (whiskerR K (cast2 K e.comm h.comm (whiskerR K (W.G.onHom2 θ₀) B.coact)) f.mor)
        (cast2 K rfl (K.comp1_assoc C.coact e.mor f.mor).symm (whiskerL K C.coact χc)) =
        cast2 K rfl (K.comp1_assoc C.coact h.mor f.mor).symm (whiskerL K C.coact φc) := by
      have hχ : cast2 K rfl (K.comp1_assoc C.coact e.mor f.mor).symm (whiskerL K C.coact χc) =
          cast2 K g.comm (by rw [W.G.map_comp1, K.comp1_assoc, f.comm, ← K.comp1_assoc, e.comm])
            (whiskerR K (W.G.onHom2 χc) A.coact) := by
        have hχ2 : cast2 K g.comm
            (by rw [W.G.map_comp1, K.comp1_assoc, f.comm, ← K.comp1_assoc, e.comm, K.comp1_assoc] :
              K.comp1 (W.G.onHom1 (K.comp1 e.mor f.mor)) A.coact = K.comp1 C.coact (K.comp1 e.mor f.mor))
            (whiskerR K (W.G.onHom2 χc) A.coact) =
            whiskerL K C.coact χc := χ.comm2
        rw [← hχ2, cast2_trans]
      have hθ_step :
          whiskerR K (cast2 K e.comm h.comm (whiskerR K (W.G.onHom2 θ₀) B.coact)) f.mor =
          cast2 K (by rw [W.G.map_comp1, K.comp1_assoc, f.comm, ← K.comp1_assoc, e.comm])
            (by rw [W.G.map_comp1, K.comp1_assoc, f.comm, ← K.comp1_assoc, h.comm])
            (whiskerR K (W.G.onHom2 (whiskerR K θ₀ f.mor)) A.coact) := by
        change K.hcomp (cast2 K e.comm h.comm (K.hcomp (W.G.onHom2 θ₀) (K.id2 B.coact))) (K.id2 f.mor) = _
        have h1 := cast2_hcomp K rfl rfl e.comm h.comm (K.hcomp (W.G.onHom2 θ₀) (K.id2 B.coact)) (K.id2 f.mor)
        change K.hcomp (cast2 K e.comm h.comm (K.hcomp (W.G.onHom2 θ₀) (K.id2 B.coact))) (K.id2 f.mor) = _ at h1
        rw [h1]
        have ha1 := K.hcomp_assoc (W.G.onHom2 θ₀) (K.id2 B.coact) (K.id2 f.mor)
        change cast2 K (K.comp1_assoc _ _ _) (K.comp1_assoc _ _ _) _ = _ at ha1
        have ha2 := K.hcomp_assoc (W.G.onHom2 θ₀) (K.id2 (W.G.onHom1 f.mor)) (K.id2 A.coact)
        change cast2 K (K.comp1_assoc _ _ _) (K.comp1_assoc _ _ _) _ = _ at ha2
        have hid : K.hcomp (K.id2 B.coact) (K.id2 f.mor) =
            cast2 K f.comm f.comm (K.hcomp (K.id2 (W.G.onHom1 f.mor)) (K.id2 A.coact)) := by
          rw [K.hcomp_id2, K.hcomp_id2]
          have hc : ∀ {u v : K.Hom1 A.carrier (W.G.onObj B.carrier)} (eq : u = v),
              K.id2 v = cast2 K eq eq (K.id2 u) := by intro _ _ eq; cases eq; rfl
          exact hc f.comm
        have h2 : K.hcomp (W.G.onHom2 θ₀) (K.hcomp (K.id2 B.coact) (K.id2 f.mor)) =
            cast2 K (by rw [f.comm]) (by rw [f.comm])
              (K.hcomp (W.G.onHom2 θ₀) (K.hcomp (K.id2 (W.G.onHom1 f.mor)) (K.id2 A.coact))) := by
          rw [hid]
          exact cast2_hcomp K f.comm f.comm rfl rfl (W.G.onHom2 θ₀)
            (K.hcomp (K.id2 (W.G.onHom1 f.mor)) (K.id2 A.coact))
        have h3 : K.hcomp (W.G.onHom2 θ₀) (K.id2 (W.G.onHom1 f.mor)) =
            cast2 K (W.G.map_comp1 e.mor f.mor) (W.G.map_comp1 h.mor f.mor)
              (W.G.onHom2 (K.hcomp θ₀ (K.id2 f.mor))) := by
          rw [← W.G.map_id2 f.mor, ← W.G.map_hcomp θ₀ (K.id2 f.mor)]
        have h4 : K.hcomp (K.hcomp (W.G.onHom2 θ₀) (K.id2 (W.G.onHom1 f.mor))) (K.id2 A.coact) =
            cast2 K (by rw [W.G.map_comp1]) (by rw [W.G.map_comp1])
              (K.hcomp (W.G.onHom2 (K.hcomp θ₀ (K.id2 f.mor))) (K.id2 A.coact)) := by
          rw [h3]
          exact cast2_hcomp K rfl rfl (W.G.map_comp1 e.mor f.mor) (W.G.map_comp1 h.mor f.mor)
            (W.G.onHom2 (K.hcomp θ₀ (K.id2 f.mor))) (K.id2 A.coact)
        have h5 : K.hcomp (K.hcomp (W.G.onHom2 θ₀) (K.id2 B.coact)) (K.id2 f.mor) =
            cast2 K (by rw [W.G.map_comp1, K.comp1_assoc, f.comm, ← K.comp1_assoc])
              (by rw [W.G.map_comp1, K.comp1_assoc, f.comm, ← K.comp1_assoc])
              (K.hcomp (W.G.onHom2 (K.hcomp θ₀ (K.id2 f.mor))) (K.id2 A.coact)) := by
          have hinv : K.hcomp (K.hcomp (W.G.onHom2 θ₀) (K.id2 B.coact)) (K.id2 f.mor) =
              cast2 K (K.comp1_assoc (W.G.onHom1 e.mor) B.coact f.mor).symm
                (K.comp1_assoc (W.G.onHom1 h.mor) B.coact f.mor).symm
                (cast2 K (K.comp1_assoc (W.G.onHom1 e.mor) B.coact f.mor)
                  (K.comp1_assoc (W.G.onHom1 h.mor) B.coact f.mor)
                  (K.hcomp (K.hcomp (W.G.onHom2 θ₀) (K.id2 B.coact)) (K.id2 f.mor))) := by
            rw [cast2_trans]; rfl
          rw [hinv, ha1, h2, ← ha2, h4, cast2_trans, cast2_trans, cast2_trans]
        rw [h5, cast2_trans]; rfl
      rw [hχ, hθ_step, ← cast2_vcomp K g.comm _ _]
      have hv : K.vcomp (whiskerR K (W.G.onHom2 (whiskerR K θ₀ f.mor)) A.coact)
          (whiskerR K (W.G.onHom2 χc) A.coact) =
          whiskerR K (W.G.onHom2 φc) A.coact := by
        change K.vcomp (K.hcomp (W.G.onHom2 (whiskerR K θ₀ f.mor)) (K.id2 A.coact))
          (K.hcomp (W.G.onHom2 χc) (K.id2 A.coact)) =
          K.hcomp (W.G.onHom2 φc) (K.id2 A.coact)
        rw [K.interchange, K.vcomp_id_left, ← W.G.map_vcomp, hθ₀']
      rw [hv]
      have hφ : cast2 K g.comm
          (by rw [W.G.map_comp1, K.comp1_assoc, f.comm, ← K.comp1_assoc, h.comm, K.comp1_assoc] :
            K.comp1 (W.G.onHom1 (K.comp1 h.mor f.mor)) A.coact = K.comp1 C.coact (K.comp1 h.mor f.mor))
          (whiskerR K (W.G.onHom2 φc) A.coact) =
          whiskerL K C.coact φc := φ.comm2
      rw [← hφ, cast2_trans]
    exact hLHS.trans hRHS.symm
  let invF : CoalgHom2 g (coemComp1 h f) → CoalgHom2 e h :=
    fun φ => ⟨(hBase h.mor).val.symm φ.cell, hInvComm φ⟩
  refine ⟨⟨toF, invF, ?_, ?_⟩, ?_⟩
  · intro θ
    apply coalgHom2_ext
    change (hBase h.mor).val.symm (K.vcomp (whiskerR K θ.cell f.mor) χ.cell) = θ.cell
    rw [← (hBase h.mor).property θ.cell]
    exact (hBase h.mor).val.left_inv θ.cell
  · intro φ
    apply coalgHom2_ext
    change K.vcomp (whiskerR K ((hBase h.mor).val.symm φ.cell) f.mor) χ.cell = φ.cell
    rw [← (hBase h.mor).property ((hBase h.mor).val.symm φ.cell)]
    exact (hBase h.mor).val.right_inv φ.cell
  · intro θ; rfl

/-- Construct the lifted Yoneda structure on `CoEM2Cat K W` from `CoalgebraYonedaLift K Y W`. -/
def liftYonedaCoalg {K : Strict2Cat} (Y : YonedaStructure K) (W : Strict2Comonad K)
    (L : CoalgebraYonedaLift K Y W) : YonedaStructure (CoEM2Cat K W) where
  Adm f := Y.Adm f.mor
  adm_comp g hf := Y.adm_comp g.mor hf
  P A hA := L.pCoalg A hA
  y A hA := ⟨(L.pCoalg_carrier A hA).symm ▸ Y.y A.carrier hA, L.y_comm A hA⟩
  y_adm A hA := by
    have h : ∀ {C₁ C₂ : K.Obj} (hC : C₁ = C₂) (u : K.Hom1 A.carrier C₁),
        Y.Adm u → Y.Adm (hC ▸ u) := by intro _ _ hC u hu; cases hC; exact hu
    exact h (L.pCoalg_carrier A hA).symm (Y.y A.carrier hA) (Y.y_adm A.carrier hA)
  nerve {A B} hA f hf := ⟨(L.pCoalg_carrier A hA).symm ▸ Y.nerve hA f.mor hf, L.nerve_comm hA f hf⟩
  chi {A B} hA f hf := ⟨cast2Obj K (L.pCoalg_carrier A hA).symm (Y.chi hA f.mor hf), L.chi_comm2 hA f hf⟩
  nerve_leftKan {A B} hA f hf :=
    coalg_leftKan f
      ⟨(L.pCoalg_carrier A hA).symm ▸ Y.y A.carrier hA, L.y_comm A hA⟩
      ⟨(L.pCoalg_carrier A hA).symm ▸ Y.nerve hA f.mor hf, L.nerve_comm hA f hf⟩
      ⟨cast2Obj K (L.pCoalg_carrier A hA).symm (Y.chi hA f.mor hf), L.chi_comm2 hA f hf⟩
      (isLeftKanExt_castObj (L.pCoalg_carrier A hA).symm (Y.nerve_leftKan hA f.mor hf))
      (L.nerve_pres hA f hf)
  y_dense (A : CoalgObj W) hA := by
    let yA : CoalgHom1 A (L.pCoalg A hA) :=
      ⟨(L.pCoalg_carrier A hA).symm ▸ Y.y A.carrier hA, L.y_comm A hA⟩
    let χ_dense : CoalgHom2 yA (coemComp1 (coemId1 (L.pCoalg A hA)) yA) :=
      cast2 (CoEM2Cat K W) rfl ((CoEM2Cat K W).comp1_id_left yA).symm (coemId2 yA)
    have hcell_eq : χ_dense.cell =
        cast2 K rfl (K.comp1_id_left yA.mor).symm (K.id2 yA.mor) := by
      have hc : ∀ {u₁ u₂ v₁ v₂ : CoalgHom1 A (L.pCoalg A hA)} (hu : u₁ = u₂) (hv : v₁ = v₂)
          (γ : CoalgHom2 u₁ v₁),
          (cast2 (CoEM2Cat K W) hu hv γ).cell =
            cast2 K (congrArg CoalgHom1.mor hu) (congrArg CoalgHom1.mor hv) γ.cell := by
        intro _ _ _ _ hu hv γ; cases hu; cases hv; rfl
      exact hc rfl ((CoEM2Cat K W).comp1_id_left yA).symm (coemId2 yA)
    have hBase0 : IsLeftKanExt K yA.mor yA.mor (K.id1 (L.pCoalg A hA).carrier)
        (cast2 K rfl (K.comp1_id_left yA.mor).symm (K.id2 yA.mor)) := by
      have h : ∀ {C₁ C₂ : K.Obj} (hC : C₁ = C₂) (u : K.Hom1 A.carrier C₁),
          IsLeftKanExt K u u (K.id1 C₁) (cast2 K rfl (K.comp1_id_left u).symm (K.id2 u)) →
          IsLeftKanExt K (hC ▸ u) (hC ▸ u) (K.id1 C₂)
            (cast2 K rfl (K.comp1_id_left (hC ▸ u)).symm (K.id2 (hC ▸ u))) := by
        intro _ _ hC u hK; cases hC; exact hK
      exact h (L.pCoalg_carrier A hA).symm (Y.y A.carrier hA) (Y.y_dense A.carrier hA)
    have hBase : IsLeftKanExt K yA.mor yA.mor (coemId1 (L.pCoalg A hA)).mor χ_dense.cell :=
      isLeftKanExt_castEq hcell_eq.symm hBase0
    have hPres_eq :
        cast2 K rfl (by rw [K.comp1_assoc, K.comp1_id_left])
          (K.id2 (K.comp1 (L.pCoalg A hA).coact yA.mor)) =
        cast2 K rfl (K.comp1_assoc (L.pCoalg A hA).coact (K.id1 (L.pCoalg A hA).carrier) yA.mor).symm
          (whiskerL K (L.pCoalg A hA).coact χ_dense.cell) := by
      rw [hcell_eq]
      change _ = cast2 K rfl _ (K.hcomp (K.id2 (L.pCoalg A hA).coact) (cast2 K rfl _ (K.id2 yA.mor)))
      have hc := cast2_hcomp K rfl (K.comp1_id_left yA.mor).symm rfl rfl
        (K.id2 (L.pCoalg A hA).coact) (K.id2 yA.mor)
      change K.hcomp (K.id2 (L.pCoalg A hA).coact) (cast2 K rfl _ _) = _ at hc
      rw [hc, K.hcomp_id2, cast2_trans]
    exact coalg_leftKan yA yA (coemId1 (L.pCoalg A hA)) χ_dense hBase
      (isLeftKanExt_castEq hPres_eq (L.dense_pres A hA))

/-! ### 4. Binary Product Preservation `prod2Cat K₁ K₂` -/

private def prod_leftKan {K₁ K₂ : Strict2Cat}
    {A₁ B₁ C₁ : K₁.Obj} {f₁ : K₁.Hom1 A₁ B₁} {g₁ : K₁.Hom1 A₁ C₁}
    {e₁ : K₁.Hom1 B₁ C₁} {χ₁ : K₁.Hom2 g₁ (K₁.comp1 e₁ f₁)}
    {A₂ B₂ C₂ : K₂.Obj} {f₂ : K₂.Hom1 A₂ B₂} {g₂ : K₂.Hom1 A₂ C₂}
    {e₂ : K₂.Hom1 B₂ C₂} {χ₂ : K₂.Hom2 g₂ (K₂.comp1 e₂ f₂)}
    (hK₁ : IsLeftKanExt K₁ f₁ g₁ e₁ χ₁) (hK₂ : IsLeftKanExt K₂ f₂ g₂ e₂ χ₂) :
    IsLeftKanExt (prod2Cat K₁ K₂) (A := (A₁, A₂)) (B := (B₁, B₂)) (C := (C₁, C₂))
      (f₁, f₂) (g₁, g₂) (e₁, e₂) (χ₁, χ₂) := by
  intro h
  refine ⟨⟨fun θ => ((hK₁ h.1).val θ.1, (hK₂ h.2).val θ.2),
           fun φ => ((hK₁ h.1).val.symm φ.1, (hK₂ h.2).val.symm φ.2),
           fun θ => Prod.ext ((hK₁ h.1).val.left_inv θ.1) ((hK₂ h.2).val.left_inv θ.2),
           fun φ => Prod.ext ((hK₁ h.1).val.right_inv φ.1) ((hK₂ h.2).val.right_inv φ.2)⟩,
          fun θ => Prod.ext ((hK₁ h.1).property θ.1) ((hK₂ h.2).property θ.2)⟩

/-- Product Yoneda structure on `prod2Cat K₁ K₂`. -/
def prodYoneda {K₁ K₂ : Strict2Cat}
    (Y₁ : YonedaStructure K₁) (Y₂ : YonedaStructure K₂) :
    YonedaStructure (prod2Cat K₁ K₂) where
  Adm f := Y₁.Adm f.1 ∧ Y₂.Adm f.2
  adm_comp g hf := ⟨Y₁.adm_comp g.1 hf.1, Y₂.adm_comp g.2 hf.2⟩
  P A hA := (Y₁.P A.1 hA.1, Y₂.P A.2 hA.2)
  y A hA := (Y₁.y A.1 hA.1, Y₂.y A.2 hA.2)
  y_adm A hA := ⟨Y₁.y_adm A.1 hA.1, Y₂.y_adm A.2 hA.2⟩
  nerve hA f hf := (Y₁.nerve hA.1 f.1 hf.1, Y₂.nerve hA.2 f.2 hf.2)
  chi hA f hf := (Y₁.chi hA.1 f.1 hf.1, Y₂.chi hA.2 f.2 hf.2)
  nerve_leftKan hA f hf :=
    prod_leftKan (Y₁.nerve_leftKan hA.1 f.1 hf.1) (Y₂.nerve_leftKan hA.2 f.2 hf.2)
  y_dense A hA := by
    have hc : ∀ {p₁ p₂ q₁ q₂ : (prod2Cat K₁ K₂).Hom1 A (Y₁.P A.1 hA.1, Y₂.P A.2 hA.2)}
        (hp : p₁ = p₂) (hq : q₁ = q₂)
        (γ : (prod2Cat K₁ K₂).Hom2 p₁ q₁),
        cast2 (prod2Cat K₁ K₂) hp hq γ =
          (cast2 K₁ (congrArg Prod.fst hp) (congrArg Prod.fst hq) γ.1,
           cast2 K₂ (congrArg Prod.snd hp) (congrArg Prod.snd hq) γ.2) := by
      intro _ _ _ _ hp hq γ; cases hp; cases hq; rfl
    have hK := prod_leftKan (Y₁.y_dense A.1 hA.1) (Y₂.y_dense A.2 hA.2)
    let yP : (prod2Cat K₁ K₂).Hom1 A (Y₁.P A.1 hA.1, Y₂.P A.2 hA.2) :=
      (Y₁.y A.1 hA.1, Y₂.y A.2 hA.2)
    have heq :
        ((cast2 K₁ rfl (K₁.comp1_id_left (Y₁.y A.1 hA.1)).symm (K₁.id2 (Y₁.y A.1 hA.1)),
          cast2 K₂ rfl (K₂.comp1_id_left (Y₂.y A.2 hA.2)).symm (K₂.id2 (Y₂.y A.2 hA.2))) :
          (prod2Cat K₁ K₂).Hom2 yP ((prod2Cat K₁ K₂).comp1 ((prod2Cat K₁ K₂).id1 (Y₁.P A.1 hA.1, Y₂.P A.2 hA.2)) yP)) =
        cast2 (prod2Cat K₁ K₂) rfl ((prod2Cat K₁ K₂).comp1_id_left yP).symm
          ((prod2Cat K₁ K₂).id2 yP) := by
      rw [hc]; rfl
    exact isLeftKanExt_castEq heq hK

/-! ### 5. Concrete Positive Witnesses on `witness2Cat` -/

/-- Non-vacuous Yoneda structure on `pos2Cat`. -/
def posYoneda : YonedaStructure pos2Cat where
  Adm _ := True
  adm_comp _ _ := trivial
  P _ _ := true
  y
    | false, _ => false
    | true, _ => PUnit.unit
  y_adm _ _ := trivial
  nerve {a b} _ f _ :=
    match a, b, f with
    | false, false, _ => false
    | false, true, _ => PUnit.unit
    | true, false, f => PEmpty.elim f
    | true, true, _ => PUnit.unit
  chi {a b} _ f _ :=
    match a, b, f with
    | false, false, _ => ⟨Or.inl rfl⟩
    | false, true, _ => ⟨Or.inl rfl⟩
    | true, false, f => PEmpty.elim f
    | true, true, _ => PUnit.unit
  nerve_leftKan {a b} _ f _ := by
    intro h
    cases a <;> cases b
    · refine ⟨⟨fun _ => ⟨Or.inl rfl⟩, fun _ => ⟨Or.inl rfl⟩,
        fun θ => by cases θ; rfl, fun φ => by cases φ; rfl⟩,
        fun _ => rfl⟩
    · refine ⟨⟨fun _ => ⟨Or.inl rfl⟩, fun _ => PUnit.unit,
        fun θ => by cases θ; rfl, fun φ => by cases φ; rfl⟩,
        fun _ => rfl⟩
    · exact PEmpty.elim f
    · refine ⟨⟨fun _ => PUnit.unit, fun _ => PUnit.unit,
        fun θ => by cases θ; rfl, fun φ => by cases φ; rfl⟩,
        fun _ => rfl⟩
  y_dense a _ := by
    intro h
    cases a
    · refine ⟨⟨fun _ => ⟨Or.inl rfl⟩, fun _ => PUnit.unit,
        fun θ => by cases θ; rfl, fun φ => by cases φ; rfl⟩,
        fun _ => rfl⟩
    · refine ⟨⟨fun _ => PUnit.unit, fun _ => PUnit.unit,
        fun θ => by cases θ; rfl, fun φ => by cases φ; rfl⟩,
        fun _ => rfl⟩

/-- Non-vacuous Yoneda structure on `boolIndisc2Cat`. -/
def boolIndiscYoneda : YonedaStructure boolIndisc2Cat where
  Adm _ := True
  adm_comp _ _ := trivial
  P _ _ := true
  y _ _ := PUnit.unit
  y_adm _ _ := trivial
  nerve _ _ _ := PUnit.unit
  chi _ _ _ := PUnit.unit
  nerve_leftKan _ _ _ _ :=
    ⟨⟨fun _ => PUnit.unit, fun _ => PUnit.unit,
      fun θ => by cases θ; rfl, fun φ => by cases φ; rfl⟩,
     fun _ => rfl⟩
  y_dense _ _ _ :=
    ⟨⟨fun _ => PUnit.unit, fun _ => PUnit.unit,
      fun θ => by cases θ; rfl, fun φ => by cases φ; rfl⟩,
     fun _ => rfl⟩

/-- Non-vacuous Yoneda structure on `witness2Cat = pos2Cat × boolIndisc2Cat`. -/
def witnessYoneda : YonedaStructure witness2Cat :=
  prodYoneda posYoneda boolIndiscYoneda

/-- Non-identity strict 2-monad on `witness2Cat`: `(a, b) ↦ (a, true)`. -/
def witnessMonad : Strict2Monad witness2Cat where
  T := {
    onObj := fun p => (p.1, true)
    onHom1 := fun f => (f.1, PUnit.unit)
    onHom2 := fun α => (α.1, PUnit.unit)
    map_id1 := fun _ => rfl
    map_comp1 := fun _ _ => rfl
    map_id2 := fun _ => rfl
    map_vcomp := fun _ _ => rfl
    map_hcomp := fun _ _ => rfl
  }
  eta p := (pos2Cat.id1 p.1, PUnit.unit)
  mu p := (pos2Cat.id1 p.1, PUnit.unit)
  eta_nat1 {A B} f := Prod.ext ((pos2Cat.comp1_id_right f.1).trans (pos2Cat.comp1_id_left f.1).symm) rfl
  eta_nat2 {A B f g} α := by
    cases A with | mk a1 a2 =>
    cases B with | mk b1 b2 =>
    cases a1 <;> cases b1
    · rfl
    · rfl
    · exact PEmpty.elim f.1
    · rfl
  mu_nat1 {A B} f := Prod.ext ((pos2Cat.comp1_id_right f.1).trans (pos2Cat.comp1_id_left f.1).symm) rfl
  mu_nat2 {A B f g} α := by
    cases A with | mk a1 a2 =>
    cases B with | mk b1 b2 =>
    cases a1 <;> cases b1
    · rfl
    · rfl
    · exact PEmpty.elim f.1
    · rfl
  unit_left p := Prod.ext (pos2Cat.comp1_id_left (pos2Cat.id1 p.1)) rfl
  unit_right p := Prod.ext (pos2Cat.comp1_id_left (pos2Cat.id1 p.1)) rfl
  assoc p := rfl

/-- Lifting data for `witnessYoneda` along the non-identity strict 2-monad `witnessMonad`. -/
def witnessAlgLift : AlgebraYonedaLift witness2Cat witnessYoneda witnessMonad where
  pAlg _ _ := {
    carrier := (true, true)
    act := (PUnit.unit, PUnit.unit)
    act_unit := rfl
    act_mul := rfl
  }
  pAlg_carrier _ _ := rfl
  y_comm A _ := by
    cases A with | mk c act hu hm =>
    cases c with | mk a1 a2 =>
    cases a1 <;> rfl
  nerve_comm {A B} _ f _ := by
    cases A with | mk cA actA huA hmA =>
    cases B with | mk cB actB huB hmB =>
    cases cA with | mk a1 a2 =>
    cases cB with | mk b1 b2 =>
    cases a1 <;> cases b1
    · rfl
    · rfl
    · exact PEmpty.elim f.mor.1
    · rfl
  chi_comm2 {A B} _ f _ := by
    cases A with | mk cA actA huA hmA =>
    cases B with | mk cB actB huB hmB =>
    cases cA with | mk a1 a2 =>
    cases cB with | mk b1 b2 =>
    cases a1 <;> cases b1
    · rfl
    · rfl
    · exact PEmpty.elim f.mor.1
    · rfl
  nerve_pres {A B} _ f _ := by
    intro h
    cases A with | mk cA actA huA hmA =>
    cases B with | mk cB actB huB hmB =>
    cases cA with | mk a1 a2 =>
    cases cB with | mk b1 b2 =>
    cases a1 <;> cases b1
    · refine ⟨⟨fun _ => (⟨Or.inl rfl⟩, PUnit.unit), fun _ => (⟨Or.inl rfl⟩, PUnit.unit),
        fun θ => by cases θ with | mk t1 t2 => cases t1; cases t2; rfl,
        fun φ => by cases φ with | mk p1 p2 => cases p1; cases p2; rfl⟩,
        fun _ => rfl⟩
    · refine ⟨⟨fun _ => (⟨Or.inl rfl⟩, PUnit.unit), fun _ => (PUnit.unit, PUnit.unit),
        fun θ => by cases θ with | mk t1 t2 => cases t1; cases t2; rfl,
        fun φ => by cases φ with | mk p1 p2 => cases p1; cases p2; rfl⟩,
        fun _ => rfl⟩
    · exact PEmpty.elim f.mor.1
    · refine ⟨⟨fun _ => (PUnit.unit, PUnit.unit), fun _ => (PUnit.unit, PUnit.unit),
        fun θ => by cases θ with | mk t1 t2 => cases t1; cases t2; rfl,
        fun φ => by cases φ with | mk p1 p2 => cases p1; cases p2; rfl⟩,
        fun _ => rfl⟩
  dense_pres A _ := by
    intro h
    cases A with | mk cA actA huA hmA =>
    cases cA with | mk a1 a2 =>
    cases a1
    · refine ⟨⟨fun _ => (⟨Or.inl rfl⟩, PUnit.unit), fun _ => (PUnit.unit, PUnit.unit),
        fun θ => by cases θ with | mk t1 t2 => cases t1; cases t2; rfl,
        fun φ => by cases φ with | mk p1 p2 => cases p1; cases p2; rfl⟩,
        fun _ => rfl⟩
    · refine ⟨⟨fun _ => (PUnit.unit, PUnit.unit), fun _ => (PUnit.unit, PUnit.unit),
        fun θ => by cases θ with | mk t1 t2 => cases t1; cases t2; rfl,
        fun φ => by cases φ with | mk p1 p2 => cases p1; cases p2; rfl⟩,
        fun _ => rfl⟩

/-- Non-identity strict 2-comonad on `witness2Cat`: `(a, b) ↦ (a, false)`. -/
def witnessComonad : Strict2Comonad witness2Cat where
  G := {
    onObj := fun p => (p.1, false)
    onHom1 := fun f => (f.1, PUnit.unit)
    onHom2 := fun α => (α.1, PUnit.unit)
    map_id1 := fun _ => rfl
    map_comp1 := fun _ _ => rfl
    map_id2 := fun _ => rfl
    map_vcomp := fun _ _ => rfl
    map_hcomp := fun _ _ => rfl
  }
  eps p := (pos2Cat.id1 p.1, PUnit.unit)
  delta p := (pos2Cat.id1 p.1, PUnit.unit)
  eps_nat1 {A B} f := Prod.ext ((pos2Cat.comp1_id_left f.1).trans (pos2Cat.comp1_id_right f.1).symm) rfl
  eps_nat2 {A B f g} α := by
    cases A with | mk a1 a2 =>
    cases B with | mk b1 b2 =>
    cases a1 <;> cases b1
    · rfl
    · rfl
    · exact PEmpty.elim f.1
    · rfl
  delta_nat1 {A B} f := Prod.ext ((pos2Cat.comp1_id_left f.1).trans (pos2Cat.comp1_id_right f.1).symm) rfl
  delta_nat2 {A B f g} α := by
    cases A with | mk a1 a2 =>
    cases B with | mk b1 b2 =>
    cases a1 <;> cases b1
    · rfl
    · rfl
    · exact PEmpty.elim f.1
    · rfl
  counit_left p := Prod.ext (pos2Cat.comp1_id_left (pos2Cat.id1 p.1)) rfl
  counit_right p := Prod.ext (pos2Cat.comp1_id_left (pos2Cat.id1 p.1)) rfl
  coassoc p := rfl

/-- Lifting data for `witnessYoneda` along the non-identity strict 2-comonad `witnessComonad`. -/
def witnessCoalgLift : CoalgebraYonedaLift witness2Cat witnessYoneda witnessComonad where
  pCoalg _ _ := {
    carrier := (true, true)
    coact := (PUnit.unit, PUnit.unit)
    coact_counit := rfl
    coact_comul := rfl
  }
  pCoalg_carrier _ _ := rfl
  y_comm A _ := by
    cases A with | mk c coact hu hm =>
    cases c with | mk a1 a2 =>
    cases a1 <;> rfl
  nerve_comm {A B} _ f _ := by
    cases A with | mk cA coactA huA hmA =>
    cases B with | mk cB coactB huB hmB =>
    cases cA with | mk a1 a2 =>
    cases cB with | mk b1 b2 =>
    cases a1 <;> cases b1
    · rfl
    · rfl
    · exact PEmpty.elim f.mor.1
    · rfl
  chi_comm2 {A B} _ f _ := by
    cases A with | mk cA coactA huA hmA =>
    cases B with | mk cB coactB huB hmB =>
    cases cA with | mk a1 a2 =>
    cases cB with | mk b1 b2 =>
    cases a1 <;> cases b1
    · rfl
    · rfl
    · exact PEmpty.elim f.mor.1
    · rfl
  nerve_pres {A B} _ f _ := by
    intro h
    cases A with | mk cA coactA huA hmA =>
    cases B with | mk cB coactB huB hmB =>
    cases cA with | mk a1 a2 =>
    cases cB with | mk b1 b2 =>
    cases a1 <;> cases b1
    · refine ⟨⟨fun _ => (⟨Or.inl rfl⟩, PUnit.unit), fun _ => (⟨Or.inl rfl⟩, PUnit.unit),
        fun θ => by cases θ with | mk t1 t2 => cases t1; cases t2; rfl,
        fun φ => by cases φ with | mk p1 p2 => cases p1; cases p2; rfl⟩,
        fun _ => rfl⟩
    · refine ⟨⟨fun _ => (⟨Or.inl rfl⟩, PUnit.unit), fun _ => (PUnit.unit, PUnit.unit),
        fun θ => by cases θ with | mk t1 t2 => cases t1; cases t2; rfl,
        fun φ => by cases φ with | mk p1 p2 => cases p1; cases p2; rfl⟩,
        fun _ => rfl⟩
    · exact PEmpty.elim f.mor.1
    · refine ⟨⟨fun _ => (PUnit.unit, PUnit.unit), fun _ => (PUnit.unit, PUnit.unit),
        fun θ => by cases θ with | mk t1 t2 => cases t1; cases t2; rfl,
        fun φ => by cases φ with | mk p1 p2 => cases p1; cases p2; rfl⟩,
        fun _ => rfl⟩
  dense_pres A _ := by
    intro h
    cases A with | mk cA coactA huA hmA =>
    cases cA with | mk a1 a2 =>
    cases a1
    · refine ⟨⟨fun _ => (⟨Or.inl rfl⟩, PUnit.unit), fun _ => (PUnit.unit, PUnit.unit),
        fun θ => by cases θ with | mk t1 t2 => cases t1; cases t2; rfl,
        fun φ => by cases φ with | mk p1 p2 => cases p1; cases p2; rfl⟩,
        fun _ => rfl⟩
    · refine ⟨⟨fun _ => (PUnit.unit, PUnit.unit), fun _ => (PUnit.unit, PUnit.unit),
        fun θ => by cases θ with | mk t1 t2 => cases t1; cases t2; rfl,
        fun φ => by cases φ with | mk p1 p2 => cases p1; cases p2; rfl⟩,
        fun _ => rfl⟩

/-! ### 6. Concrete Negative Witness on `bad2Cat` -/

private theorem bad2Cat_no_yoneda :
    ¬ ∃ Y : YonedaStructure bad2Cat, Y.Adm (bad2Cat.id1 PUnit.unit) := by
  rintro ⟨Y, hA⟩
  have hTrue : Y.Adm (A := PUnit.unit) (B := PUnit.unit) true := by
    have h := Y.adm_comp (A := PUnit.unit) (B := PUnit.unit) (C := PUnit.unit) true hA
    exact h
  let e : Bool := Y.nerve hA true hTrue
  have hχ : Y.y PUnit.unit hA = (e || true) := (Y.chi hA true hTrue).down
  have hy : Y.y PUnit.unit hA = true := hχ.trans (Bool.or_true e)
  have he_false : e = false :=
    ((Y.nerve_leftKan hA true hTrue false).val.symm ⟨hy⟩).down
  have he_true : e = true :=
    ((Y.nerve_leftKan hA true hTrue true).val.symm ⟨hy⟩).down
  exact Bool.noConfusion (he_false.symm.trans he_true)

/-! ### 7. Main Proof -/

private theorem proofMain :
    (∀ (K : Strict2Cat) (Y : YonedaStructure K) (M : Strict2Monad K),
      AlgebraYonedaLift K Y M →
      ∃ Y_alg : YonedaStructure (EM2Cat K M),
        (∀ {A B : AlgObj M} (f : AlgHom1 A B), Y_alg.Adm f ↔ Y.Adm f.mor) ∧
        (∀ (A : AlgObj M) (hA : Y_alg.Adm (emId1 A)) (hA' : Y.Adm (K.id1 A.carrier)),
          (Y_alg.P A hA).carrier = Y.P A.carrier hA')) ∧
    (∀ (K : Strict2Cat) (Y : YonedaStructure K) (W : Strict2Comonad K),
      CoalgebraYonedaLift K Y W →
      ∃ Y_coalg : YonedaStructure (CoEM2Cat K W),
        (∀ {A B : CoalgObj W} (f : CoalgHom1 A B), Y_coalg.Adm f ↔ Y.Adm f.mor) ∧
        (∀ (A : CoalgObj W) (hA : Y_coalg.Adm (coemId1 A)) (hA' : Y.Adm (K.id1 A.carrier)),
          (Y_coalg.P A hA).carrier = Y.P A.carrier hA')) ∧
    (∀ (K₁ K₂ : Strict2Cat),
      YonedaStructure K₁ → YonedaStructure K₂ → Nonempty (YonedaStructure (prod2Cat K₁ K₂))) ∧
    (∃ (f g : witness2Cat.Hom1 (false, false) (true, true)),
        f ≠ g ∧ Nonempty (witness2Cat.Hom2 f g)) ∧
    (∃ (Y : YonedaStructure witness2Cat),
      (∀ A : witness2Cat.Obj, Y.Adm (witness2Cat.id1 A)) ∧
      (∃ (M : Strict2Monad witness2Cat),
        M.T.onObj (false, false) ≠ (false, false) ∧ Nonempty (AlgebraYonedaLift witness2Cat Y M)) ∧
      (∃ (W : Strict2Comonad witness2Cat),
        W.G.onObj (true, true) ≠ (true, true) ∧ Nonempty (CoalgebraYonedaLift witness2Cat Y W))) ∧
    (¬ ∃ Y : YonedaStructure bad2Cat, Y.Adm (bad2Cat.id1 PUnit.unit)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, bad2Cat_no_yoneda⟩
  · intro K Y M L
    exact ⟨liftYonedaAlg Y M L, fun _ => Iff.rfl, fun A hA _ => L.pAlg_carrier A hA⟩
  · intro K Y W L
    exact ⟨liftYonedaCoalg Y W L, fun _ => Iff.rfl, fun A hA _ => L.pCoalg_carrier A hA⟩
  · intro K₁ K₂ Y₁ Y₂
    exact ⟨prodYoneda Y₁ Y₂⟩
  · refine ⟨(false, PUnit.unit), (true, PUnit.unit), ?_, ⟨(⟨Or.inl rfl⟩, PUnit.unit)⟩⟩
    intro h; cases h
  · refine ⟨witnessYoneda, fun _ => ⟨trivial, trivial⟩,
      ⟨witnessMonad, ?_, ⟨witnessAlgLift⟩⟩,
      ⟨witnessComonad, ?_, ⟨witnessCoalgLift⟩⟩⟩
    · intro h; cases h
    · intro h; cases h

end OMA.P_mo_360802

theorem OMA.solution : type_of% @OMA.S_mo_360802.main :=
  OMA.P_mo_360802.proofMain
