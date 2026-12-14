import OMAStatements.S_mo_422502

namespace OMA.P_mo_422502

open OMA.S_mo_422502

/-! ### Part 0: `castSq` coherence helpers (purely constructive) -/

private theorem castSq_rfl {D : PseudoDoubleCat} {A B C E : D.Obj}
    {f : D.HMor A B} {g : D.HMor C E} {u : D.VMor A C} {v : D.VMor B E}
    (α : D.Square f g u v) : castSq rfl rfl α = α := rfl

private theorem castSq_trans {D : PseudoDoubleCat} {A B C E : D.Obj}
    {f₁ f₂ f₃ : D.HMor A B} {g₁ g₂ g₃ : D.HMor C E}
    {u : D.VMor A C} {v : D.VMor B E}
    (hf₁ : f₁ = f₂) (hg₁ : g₁ = g₂) (hf₂ : f₂ = f₃) (hg₂ : g₂ = g₃)
    (α : D.Square f₁ g₁ u v) :
    castSq hf₂ hg₂ (castSq hf₁ hg₁ α) = castSq (hf₁.trans hf₂) (hg₁.trans hg₂) α := by
  subst hf₁; subst hg₁; subst hf₂; subst hg₂; rfl

private theorem castSq_hcompSq_left {D : PseudoDoubleCat} {A B C A' B' C' : D.Obj}
    {f₁ f₁' : D.HMor A B} {f₂ : D.HMor B C}
    {g₁ g₁' : D.HMor A' B'} {g₂ : D.HMor B' C'}
    {u : D.VMor A A'} {v : D.VMor B B'} {w : D.VMor C C'}
    (hf : f₁ = f₁') (hg : g₁ = g₁')
    (α : D.Square f₁ g₁ u v) (β : D.Square f₂ g₂ v w) :
    D.hcompSq (castSq hf hg α) β =
      castSq (congrArg (D.hcomp f₂) hf) (congrArg (D.hcomp g₂) hg) (D.hcompSq α β) := by
  subst hf; subst hg; rfl

private theorem castSq_hcompSq_right {D : PseudoDoubleCat} {A B C A' B' C' : D.Obj}
    {f₁ : D.HMor A B} {f₂ f₂' : D.HMor B C}
    {g₁ : D.HMor A' B'} {g₂ g₂' : D.HMor B' C'}
    {u : D.VMor A A'} {v : D.VMor B B'} {w : D.VMor C C'}
    (hf : f₂ = f₂') (hg : g₂ = g₂')
    (α : D.Square f₁ g₁ u v) (β : D.Square f₂ g₂ v w) :
    D.hcompSq α (castSq hf hg β) =
      castSq (congrArg (fun k => D.hcomp k f₁) hf) (congrArg (fun k => D.hcomp k g₁) hg)
        (D.hcompSq α β) := by
  subst hf; subst hg; rfl

private theorem castSq_vcompSq {D : PseudoDoubleCat} {A B C E F G : D.Obj}
    {f₁ f₂ : D.HMor A B} {g₁ g₂ : D.HMor C E} {h₁ h₂ : D.HMor F G}
    {u₁ : D.VMor A C} {v₁ : D.VMor B E} {u₂ : D.VMor C F} {v₂ : D.VMor E G}
    (hf : f₁ = f₂) (hg : g₁ = g₂) (hh : h₁ = h₂)
    (α : D.Square f₁ g₁ u₁ v₁) (β : D.Square g₁ h₁ u₂ v₂) :
    D.vcompSq (castSq hf hg α) (castSq hg hh β) = castSq hf hh (D.vcompSq α β) := by
  subst hf; subst hg; subst hh; rfl

private theorem castSq_hcomp_assoc {D : PseudoDoubleCat} {A B C E A' B' C' E' : D.Obj}
    {f₁ : D.HMor A B} {f₂ : D.HMor B C} {f₃ : D.HMor C E}
    {g₁ : D.HMor A' B'} {g₂ : D.HMor B' C'} {g₃ : D.HMor C' E'}
    {u : D.VMor A A'} {v : D.VMor B B'} {w : D.VMor C C'} {x : D.VMor E E'}
    (α : D.Square f₁ g₁ u v) (β : D.Square f₂ g₂ v w) (γ : D.Square f₃ g₃ w x) :
    castSq (D.hassoc f₃ f₂ f₁) (D.hassoc g₃ g₂ g₁) (D.hcompSq α (D.hcompSq β γ)) =
      D.hcompSq (D.hcompSq α β) γ :=
  D.hcompSq_assoc α β γ

private theorem castSq_hid_left {D : PseudoDoubleCat} {A B A' B' : D.Obj}
    {f : D.HMor A B} {g : D.HMor A' B'} {u : D.VMor A A'} {v : D.VMor B B'}
    (α : D.Square f g u v) :
    castSq (D.hcomp_id f) (D.hcomp_id g) (D.hcompSq (D.hidSq u) α) = α :=
  D.hcompSq_hid_left α

private theorem castSq_hid_right {D : PseudoDoubleCat} {A B A' B' : D.Obj}
    {f : D.HMor A B} {g : D.HMor A' B'} {u : D.VMor A A'} {v : D.VMor B B'}
    (α : D.Square f g u v) :
    castSq (D.hid_comp f) (D.hid_comp g) (D.hcompSq α (D.hidSq v)) = α :=
  D.hcompSq_hid_right α

private theorem castSq_vunitInv_nat {D : PseudoDoubleCat} {A B : D.Obj} (f : D.HMor A B) :
    castSq ((D.hid_comp f).trans (D.hcomp_id f).symm)
      ((D.hid_comp f).trans (D.hcomp_id f).symm)
      (D.hcompSq (D.vidSq f) (D.vunitInv B)) =
    D.hcompSq (D.vunitInv A) (D.vcompSq (D.vidSq f) (D.vidSq f)) :=
  D.vunitInv_nat f

/-! ### Part 1: Derived 2-Cell Composition Laws in Any `DoubleNNO` -/

/-- **Identity Law**: `indSq (vidSq z) (vidSq s) = vidSq (hid N)`. -/
private theorem doubleNNO_identity
    (D : PseudoDoubleCat) (one N : D.Obj) (z : D.HMor one N) (s : D.HMor N N)
    (NNO : DoubleNNO D one N z s) :
    NNO.indSq (D.vidSq z) (D.vidSq s) = D.vidSq (D.hid N) := by
  symm
  apply NNO.eta
  · rw [D.vidSq_hid N]
    exact castSq_hid_right (D.vidSq z)
  · rw [D.vidSq_hid N]
    exact (castSq_hid_right (D.vidSq s)).trans (castSq_hid_left (D.vidSq s)).symm

/-- **Vertical Composition Law (Relator Functoriality)** for `DoubleNNO`. -/
private theorem doubleNNO_vcomp
    (D : PseudoDoubleCat) (one N : D.Obj) (z : D.HMor one N) (s : D.HMor N N)
    (NNO : DoubleNNO D one N z s) (P Q : D.VMor N N)
    (β₁ : D.Square z z (D.vid one) P)
    (β₂ : D.Square z z (D.vid one) Q)
    (σ₁ : D.Square s s P P)
    (σ₂ : D.Square s s Q Q) :
    NNO.indSq
      (castSq (D.hcomp_id z) (D.hcomp_id z)
        (D.hcompSq (D.vunitInv one) (D.vcompSq β₁ β₂)))
      (D.vcompSq σ₁ σ₂) =
    castSq (D.hid_comp (D.hid N)) (D.hid_comp (D.hid N))
      (D.hcompSq (D.vunitInv N) (D.vcompSq (NNO.indSq β₁ σ₁) (NNO.indSq β₂ σ₂))) := by
  symm
  apply NNO.eta
  · -- Base law `β₀` via `vunitInv_nat` + `interchange`
    let u₁ := NNO.indSq β₁ σ₁
    let u₂ := NNO.indSq β₂ σ₂
    have h1 :
        castSq (D.hid_comp z) (D.hid_comp z)
          (D.hcompSq (D.vidSq z)
            (castSq (D.hid_comp (D.hid N)) (D.hid_comp (D.hid N))
              (D.hcompSq (D.vunitInv N) (D.vcompSq u₁ u₂)))) =
        castSq ((congrArg (fun k => D.hcomp k z) (D.hid_comp (D.hid N))).trans (D.hid_comp z))
          ((congrArg (fun k => D.hcomp k z) (D.hid_comp (D.hid N))).trans (D.hid_comp z))
          (D.hcompSq (D.vidSq z) (D.hcompSq (D.vunitInv N) (D.vcompSq u₁ u₂))) := by
      rw [castSq_hcompSq_right, castSq_trans]
    rw [h1]
    have hAssoc := castSq_hcomp_assoc (D.vidSq z) (D.vunitInv N) (D.vcompSq u₁ u₂)
    have h2 :
        castSq ((congrArg (fun k => D.hcomp k z) (D.hid_comp (D.hid N))).trans (D.hid_comp z))
          ((congrArg (fun k => D.hcomp k z) (D.hid_comp (D.hid N))).trans (D.hid_comp z))
          (D.hcompSq (D.vidSq z) (D.hcompSq (D.vunitInv N) (D.vcompSq u₁ u₂))) =
        castSq ((D.hassoc (D.hid N) (D.hid N) z).symm.trans
            ((congrArg (fun k => D.hcomp k z) (D.hid_comp (D.hid N))).trans (D.hid_comp z)))
          ((D.hassoc (D.hid N) (D.hid N) z).symm.trans
            ((congrArg (fun k => D.hcomp k z) (D.hid_comp (D.hid N))).trans (D.hid_comp z)))
          (D.hcompSq (D.hcompSq (D.vidSq z) (D.vunitInv N)) (D.vcompSq u₁ u₂)) := by
      rw [← hAssoc, castSq_trans]
    rw [h2]
    have hNat := castSq_vunitInv_nat z
    have h3 :
        D.hcompSq (D.hcompSq (D.vidSq z) (D.vunitInv N)) (D.vcompSq u₁ u₂) =
        castSq (congrArg (D.hcomp (D.hid N)) ((D.hid_comp z).trans (D.hcomp_id z).symm)).symm
          (congrArg (D.hcomp (D.hid N)) ((D.hid_comp z).trans (D.hcomp_id z).symm)).symm
          (D.hcompSq (D.hcompSq (D.vunitInv one) (D.vcompSq (D.vidSq z) (D.vidSq z)))
            (D.vcompSq u₁ u₂)) := by
      rw [← hNat, castSq_hcompSq_left, castSq_trans]
      rfl
    rw [h3, castSq_trans]
    have hAssoc2 := castSq_hcomp_assoc (D.vunitInv one)
      (D.vcompSq (D.vidSq z) (D.vidSq z)) (D.vcompSq u₁ u₂)
    rw [← hAssoc2, castSq_trans]
    rw [← D.interchange (D.vidSq z) u₁ (D.vidSq z) u₂]
    have hβ₁ : D.hcompSq (D.vidSq z) u₁ = castSq (D.hid_comp z).symm (D.hid_comp z).symm β₁ := by
      rw [← NNO.beta_zero β₁ σ₁, castSq_trans]; rfl
    have hβ₂ : D.hcompSq (D.vidSq z) u₂ = castSq (D.hid_comp z).symm (D.hid_comp z).symm β₂ := by
      rw [← NNO.beta_zero β₂ σ₂, castSq_trans]; rfl
    rw [hβ₁, hβ₂, castSq_vcompSq, castSq_hcompSq_right, castSq_trans]
  · -- Step law `β_S` via `vunitInv_nat` + `interchange`
    let u₁ := NNO.indSq β₁ σ₁
    let u₂ := NNO.indSq β₂ σ₂
    -- Simplify LHS
    have hL1 :
        castSq (D.hid_comp s) (D.hid_comp s)
          (D.hcompSq (D.vidSq s)
            (castSq (D.hid_comp (D.hid N)) (D.hid_comp (D.hid N))
              (D.hcompSq (D.vunitInv N) (D.vcompSq u₁ u₂)))) =
        castSq ((congrArg (fun k => D.hcomp k s) (D.hid_comp (D.hid N))).trans (D.hid_comp s))
          ((congrArg (fun k => D.hcomp k s) (D.hid_comp (D.hid N))).trans (D.hid_comp s))
          (D.hcompSq (D.vidSq s) (D.hcompSq (D.vunitInv N) (D.vcompSq u₁ u₂))) := by
      rw [castSq_hcompSq_right, castSq_trans]
    rw [hL1]
    have hAssoc := castSq_hcomp_assoc (D.vidSq s) (D.vunitInv N) (D.vcompSq u₁ u₂)
    have hL2 :
        castSq ((congrArg (fun k => D.hcomp k s) (D.hid_comp (D.hid N))).trans (D.hid_comp s))
          ((congrArg (fun k => D.hcomp k s) (D.hid_comp (D.hid N))).trans (D.hid_comp s))
          (D.hcompSq (D.vidSq s) (D.hcompSq (D.vunitInv N) (D.vcompSq u₁ u₂))) =
        castSq ((D.hassoc (D.hid N) (D.hid N) s).symm.trans
            ((congrArg (fun k => D.hcomp k s) (D.hid_comp (D.hid N))).trans (D.hid_comp s)))
          ((D.hassoc (D.hid N) (D.hid N) s).symm.trans
            ((congrArg (fun k => D.hcomp k s) (D.hid_comp (D.hid N))).trans (D.hid_comp s)))
          (D.hcompSq (D.hcompSq (D.vidSq s) (D.vunitInv N)) (D.vcompSq u₁ u₂)) := by
      rw [← hAssoc, castSq_trans]
    rw [hL2]
    have hNat := castSq_vunitInv_nat s
    have hL3 :
        D.hcompSq (D.hcompSq (D.vidSq s) (D.vunitInv N)) (D.vcompSq u₁ u₂) =
        castSq (congrArg (D.hcomp (D.hid N)) ((D.hid_comp s).trans (D.hcomp_id s).symm)).symm
          (congrArg (D.hcomp (D.hid N)) ((D.hid_comp s).trans (D.hcomp_id s).symm)).symm
          (D.hcompSq (D.hcompSq (D.vunitInv N) (D.vcompSq (D.vidSq s) (D.vidSq s)))
            (D.vcompSq u₁ u₂)) := by
      rw [← hNat, castSq_hcompSq_left, castSq_trans]
      rfl
    rw [hL3, castSq_trans]
    have hAssoc2 := castSq_hcomp_assoc (D.vunitInv N)
      (D.vcompSq (D.vidSq s) (D.vidSq s)) (D.vcompSq u₁ u₂)
    rw [← hAssoc2, castSq_trans]
    rw [← D.interchange (D.vidSq s) u₁ (D.vidSq s) u₂]
    have hσ₁ : D.hcompSq (D.vidSq s) u₁ =
        castSq ((D.hcomp_id s).trans (D.hid_comp s).symm)
          ((D.hcomp_id s).trans (D.hid_comp s).symm)
          (D.hcompSq u₁ σ₁) := by
      have hb := NNO.beta_succ β₁ σ₁
      calc D.hcompSq (D.vidSq s) u₁
          = castSq (D.hid_comp s).symm (D.hid_comp s).symm
              (castSq (D.hid_comp s) (D.hid_comp s) (D.hcompSq (D.vidSq s) u₁)) := by
            rw [castSq_trans]; rfl
        _ = castSq (D.hid_comp s).symm (D.hid_comp s).symm
              (castSq (D.hcomp_id s) (D.hcomp_id s) (D.hcompSq u₁ σ₁)) := by rw [hb]
        _ = _ := by rw [castSq_trans]
    have hσ₂ : D.hcompSq (D.vidSq s) u₂ =
        castSq ((D.hcomp_id s).trans (D.hid_comp s).symm)
          ((D.hcomp_id s).trans (D.hid_comp s).symm)
          (D.hcompSq u₂ σ₂) := by
      have hb := NNO.beta_succ β₂ σ₂
      calc D.hcompSq (D.vidSq s) u₂
          = castSq (D.hid_comp s).symm (D.hid_comp s).symm
              (castSq (D.hid_comp s) (D.hid_comp s) (D.hcompSq (D.vidSq s) u₂)) := by
            rw [castSq_trans]; rfl
        _ = castSq (D.hid_comp s).symm (D.hid_comp s).symm
              (castSq (D.hcomp_id s) (D.hcomp_id s) (D.hcompSq u₂ σ₂)) := by rw [hb]
        _ = _ := by rw [castSq_trans]
    rw [hσ₁, hσ₂, castSq_vcompSq, castSq_hcompSq_right, castSq_trans]
    rw [D.interchange u₁ σ₁ u₂ σ₂]
    -- Simplify RHS to match
    rw [castSq_hcompSq_left, castSq_trans]
    have hAssocR := castSq_hcomp_assoc (D.vunitInv N) (D.vcompSq u₁ u₂) (D.vcompSq σ₁ σ₂)
    rw [← hAssocR, castSq_trans]

/-- **Horizontal Fusion / Naturality Law** for `DoubleNNO`. -/
private theorem doubleNNO_fusion
    (D : PseudoDoubleCat) (one N : D.Obj) (z : D.HMor one N) (s : D.HMor N N)
    (NNO : DoubleNNO D one N z s) (P Q : D.VMor N N)
    (β₁ : D.Square z z (D.vid one) P)
    (σ₁ : D.Square s s P P)
    (β₂ : D.Square z z (D.vid one) Q)
    (σ₂ : D.Square s s Q Q)
    (α : D.Square (D.hid N) (D.hid N) P Q)
    (hβ : castSq (D.hid_comp z) (D.hid_comp z) (D.hcompSq β₁ α) = β₂)
    (hσ : castSq (D.hid_comp s) (D.hid_comp s) (D.hcompSq σ₁ α) =
      castSq (D.hcomp_id s) (D.hcomp_id s) (D.hcompSq α σ₂)) :
    castSq (D.hid_comp (D.hid N)) (D.hid_comp (D.hid N))
      (D.hcompSq (NNO.indSq β₁ σ₁) α) = NNO.indSq β₂ σ₂ := by
  apply NNO.eta
  · let u₁ := NNO.indSq β₁ σ₁
    rw [castSq_hcompSq_right, castSq_trans]
    have hA := castSq_hcomp_assoc (D.vidSq z) u₁ α
    have h1 :
        castSq ((congrArg (fun k => D.hcomp k z) (D.hid_comp (D.hid N))).trans (D.hid_comp z))
          ((congrArg (fun k => D.hcomp k z) (D.hid_comp (D.hid N))).trans (D.hid_comp z))
          (D.hcompSq (D.vidSq z) (D.hcompSq u₁ α)) =
        castSq ((D.hassoc (D.hid N) (D.hid N) z).symm.trans
            ((congrArg (fun k => D.hcomp k z) (D.hid_comp (D.hid N))).trans (D.hid_comp z)))
          ((D.hassoc (D.hid N) (D.hid N) z).symm.trans
            ((congrArg (fun k => D.hcomp k z) (D.hid_comp (D.hid N))).trans (D.hid_comp z)))
          (D.hcompSq (D.hcompSq (D.vidSq z) u₁) α) := by
      rw [← hA, castSq_trans]
    rw [h1]
    have hβ₁ : D.hcompSq (D.vidSq z) u₁ = castSq (D.hid_comp z).symm (D.hid_comp z).symm β₁ := by
      rw [← NNO.beta_zero β₁ σ₁, castSq_trans]; rfl
    rw [hβ₁, castSq_hcompSq_left, castSq_trans]
    exact hβ
  · let u₁ := NNO.indSq β₁ σ₁
    -- LHS
    rw [castSq_hcompSq_right, castSq_trans]
    have hA1 := castSq_hcomp_assoc (D.vidSq s) u₁ α
    have hL :
        castSq ((congrArg (fun k => D.hcomp k s) (D.hid_comp (D.hid N))).trans (D.hid_comp s))
          ((congrArg (fun k => D.hcomp k s) (D.hid_comp (D.hid N))).trans (D.hid_comp s))
          (D.hcompSq (D.vidSq s) (D.hcompSq u₁ α)) =
        castSq ((D.hassoc (D.hid N) (D.hid N) s).symm.trans
            ((congrArg (fun k => D.hcomp k s) (D.hid_comp (D.hid N))).trans (D.hid_comp s)))
          ((D.hassoc (D.hid N) (D.hid N) s).symm.trans
            ((congrArg (fun k => D.hcomp k s) (D.hid_comp (D.hid N))).trans (D.hid_comp s)))
          (D.hcompSq (D.hcompSq (D.vidSq s) u₁) α) := by
      rw [← hA1, castSq_trans]
    rw [hL]
    have hσ₁ : D.hcompSq (D.vidSq s) u₁ =
        castSq ((D.hcomp_id s).trans (D.hid_comp s).symm)
          ((D.hcomp_id s).trans (D.hid_comp s).symm)
          (D.hcompSq u₁ σ₁) := by
      have hb := NNO.beta_succ β₁ σ₁
      calc D.hcompSq (D.vidSq s) u₁
          = castSq (D.hid_comp s).symm (D.hid_comp s).symm
              (castSq (D.hid_comp s) (D.hid_comp s) (D.hcompSq (D.vidSq s) u₁)) := by
            rw [castSq_trans]; rfl
        _ = castSq (D.hid_comp s).symm (D.hid_comp s).symm
              (castSq (D.hcomp_id s) (D.hcomp_id s) (D.hcompSq u₁ σ₁)) := by rw [hb]
        _ = _ := by rw [castSq_trans]
    rw [hσ₁, castSq_hcompSq_left, castSq_trans]
    have hA2 := castSq_hcomp_assoc u₁ σ₁ α
    rw [← hA2, castSq_trans]
    have hσα : D.hcompSq σ₁ α =
        castSq ((D.hcomp_id s).trans (D.hid_comp s).symm)
          ((D.hcomp_id s).trans (D.hid_comp s).symm)
          (D.hcompSq α σ₂) := by
      calc D.hcompSq σ₁ α
          = castSq (D.hid_comp s).symm (D.hid_comp s).symm
              (castSq (D.hid_comp s) (D.hid_comp s) (D.hcompSq σ₁ α)) := by
            rw [castSq_trans]; rfl
        _ = castSq (D.hid_comp s).symm (D.hid_comp s).symm
              (castSq (D.hcomp_id s) (D.hcomp_id s) (D.hcompSq α σ₂)) := by rw [hσ]
        _ = _ := by rw [castSq_trans]
    rw [hσα, castSq_hcompSq_right, castSq_trans]
    -- RHS
    rw [castSq_hcompSq_left, castSq_trans]
    have hA3 := castSq_hcomp_assoc u₁ α σ₂
    rw [← hA3, castSq_trans]

/-! ### Part 2: Positive Witness 1 — Double Category of Relations (`Rel`) -/

private def relNatNNO : DoubleNNO relDoubleCat Unit Nat (fun _ => 0) Nat.succ where
  indSq := fun {P} β σ =>
    ⟨fun a b hab => by
      subst hab
      induction a with
      | zero => exact β.down () () rfl
      | succ n ih => exact σ.down n n ih⟩
  beta_zero := fun _ _ => rfl
  beta_succ := fun _ _ => rfl
  eta := fun _ _ _ _ _ => rfl

/-! ### Part 3: Positive Witness 2 — Constructive Double Category of Spans (`Span(Set)`) -/

private theorem spanSquare_ext {A B C D : Type} {f : A → B} {g : C → D}
    {u : Span A C} {v : Span B D} {α β : SpanSquare f g u v}
    (h : ∀ x, α.map x = β.map x) : α = β := by
  cases α; cases β
  simp only [SpanSquare.mk.injEq]
  exact funext h

private def spanNatNNO : DoubleNNO spanDoubleCat Unit Nat (fun _ => 0) Nat.succ where
  indSq := fun {P} β σ =>
    { map := fun n => Nat.rec (β.map ()) (fun _ acc => σ.map acc) n
      comm_left := fun n => by
        induction n with
        | zero => exact β.comm_left ()
        | succ k ih => exact (σ.comm_left _).trans (congrArg Nat.succ ih)
      comm_right := fun n => by
        induction n with
        | zero => exact β.comm_right ()
        | succ k ih => exact (σ.comm_right _).trans (congrArg Nat.succ ih) }
  beta_zero := fun β σ => by
    apply spanSquare_ext
    intro u
    cases u
    rfl
  beta_succ := fun β σ => by
    apply spanSquare_ext
    intro n
    rfl
  eta := fun β σ θ h0 hs => by
    apply spanSquare_ext
    intro n
    induction n with
    | zero =>
        exact congrFun (congrArg SpanSquare.map h0) ()
    | succ k ih =>
        have hstep := congrFun (congrArg SpanSquare.map hs) k
        exact hstep.trans (congrArg σ.map ih)

private theorem span_witnesses :
    ∃ NNO : DoubleNNO spanDoubleCat Unit Nat (fun _ => 0) Nat.succ,
      NNO.indSq (boolBaseSq false) boolStepId ≠ NNO.indSq (boolBaseSq true) boolStepId ∧
      (NNO.indSq (boolBaseSq false) boolStepNot).map (0 : Nat) = ((0 : Nat), false) ∧
      (NNO.indSq (boolBaseSq false) boolStepNot).map (1 : Nat) = ((1 : Nat), true) ∧
      (∃ θ : spanDoubleCat.Square (spanDoubleCat.hid Nat) (spanDoubleCat.hid Nat)
            (spanDoubleCat.vid Nat) boolSpan,
        spanDoubleCat.hcompSq (spanDoubleCat.vidSq (fun _ : Unit => (0 : Nat))) θ =
          boolBaseSq false ∧
        spanDoubleCat.hcompSq (spanDoubleCat.vidSq Nat.succ) θ ≠
          spanDoubleCat.hcompSq θ boolStepId) ∧
      (∃ θ : spanDoubleCat.Square (spanDoubleCat.hid Nat) (spanDoubleCat.hid Nat)
            (spanDoubleCat.vid Nat) boolSpan,
        spanDoubleCat.hcompSq (spanDoubleCat.vidSq Nat.succ) θ =
          spanDoubleCat.hcompSq θ boolStepId ∧
        spanDoubleCat.hcompSq (spanDoubleCat.vidSq (fun _ : Unit => (0 : Nat))) θ ≠
          boolBaseSq false) := by
  refine ⟨spanNatNNO, ?_, rfl, rfl, ?_, ?_⟩
  · -- Distinct base squares yield distinct induction squares with the same boundary
    intro heq
    have h0 := congrArg (fun sq => (sq.map (0 : Nat)).2) heq
    exact Bool.noConfusion h0
  · -- Square satisfying `β₀` for `boolBaseSq false` but violating `β_S` for `boolStepId`
    let θBad : spanDoubleCat.Square (spanDoubleCat.hid Nat) (spanDoubleCat.hid Nat)
        (spanDoubleCat.vid Nat) boolSpan :=
      ⟨fun (n : Nat) => match n with | 0 => ((0 : Nat), false) | k + 1 => (k + 1, true),
       fun (n : Nat) => by cases n <;> rfl,
       fun (n : Nat) => by cases n <;> rfl⟩
    refine ⟨θBad, ?_, ?_⟩
    · apply spanSquare_ext; intro u; cases u; rfl
    · intro heq
      have h0 := congrArg (fun sq => (sq.map (0 : Nat)).2) heq
      exact Bool.noConfusion h0
  · -- Square satisfying `β_S` for `boolStepId` but violating `β₀` for `boolBaseSq false`
    let θTrue : spanDoubleCat.Square (spanDoubleCat.hid Nat) (spanDoubleCat.hid Nat)
        (spanDoubleCat.vid Nat) boolSpan :=
      spanNatNNO.indSq (boolBaseSq true) boolStepId
    refine ⟨θTrue, spanNatNNO.beta_succ (boolBaseSq true) boolStepId, ?_⟩
    intro heq
    have h0 := congrArg (fun sq => (sq.map ()).2) heq
    exact Bool.noConfusion h0

end OMA.P_mo_422502

/-! ### Final Theorem Binding (`OMA.solution`) -/

theorem OMA.solution : type_of% @OMA.S_mo_422502.main :=
  ⟨OMA.P_mo_422502.doubleNNO_identity,
   OMA.P_mo_422502.doubleNNO_vcomp,
   OMA.P_mo_422502.doubleNNO_fusion,
   ⟨OMA.P_mo_422502.relNatNNO⟩,
   OMA.P_mo_422502.span_witnesses⟩
