import OMAStatements.S_mo_385322
import Mathlib

namespace OMA.W2664

open OMA.S_mo_385322

universe u

theorem lift_cond {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (s : Set R)
    (h : ∀ x ∈ s, f x = 0) : ∀ a ∈ Ideal.span s, f a = 0 := by
  intro a ha
  have hle : Ideal.span s ≤ RingHom.ker f :=
    Ideal.span_le.mpr (fun x hx => RingHom.mem_ker.mpr (h x hx))
  exact RingHom.mem_ker.mp (hle ha)

section gen

variable {D : Type u} [CommRing D] {d : ℕ} (E : FreeAlgData D d)

theorem bc_ext {B : Type u} [CommRing B] {ψ : D →+* B} {x y : BaseChange E ψ}
    (h : ∀ l, x.coord l = y.coord l) : x = y := by
  cases x; cases y
  simp only [BaseChange.mk.injEq]
  funext l
  exact h l

def yPt {B : Type u} [CommRing B] (ψ : D →+* B) {m : ℕ} (b : Fin m × Fin d → B) :
    Fin m → BaseChange E ψ := fun i => ⟨fun k => b (i, k)⟩

theorem hC {B : Type u} [CommRing B] (ψ : D →+* B) {m : ℕ} (b : Fin m × Fin d → B) :
    (MvPolynomial.eval₂Hom ψ b).comp (MvPolynomial.C : D →+* MvPolynomial (Fin m × Fin d) D) = ψ := by
  ext a
  simp

theorem key {B : Type u} [CommRing B] (ψ : D →+* B) {m : ℕ} (b : Fin m × Fin d → B) :
    (baseChangeFunctorMap E MvPolynomial.C ψ (MvPolynomial.eval₂Hom ψ b) (hC ψ b)).comp
      (MvPolynomial.eval₂Hom (baseChangeMap E MvPolynomial.C)
        (yPt E (MvPolynomial.C : D →+* MvPolynomial (Fin m × Fin d) D) MvPolynomial.X))
    = MvPolynomial.eval₂Hom (baseChangeMap E ψ) (yPt E ψ b) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
    apply bc_ext
    intro l
    change MvPolynomial.eval₂ ψ b (MvPolynomial.C (a.coord l)) = ψ (a.coord l)
    simp
  · intro i
    simp only [RingHom.comp_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
    apply bc_ext
    intro l
    change MvPolynomial.eval₂ ψ b (MvPolynomial.X (i, l)) = b (i, l)
    simp

theorem key' {B : Type u} [CommRing B] (ψ : D →+* B) {m r : ℕ}
    (P : AffinePres (BaseChange E (RingHom.id D)) m r) (b : Fin m × Fin d → B)
    (j : Fin r) (l : Fin d) :
    MvPolynomial.eval₂ ψ b (weilRel E P j l) =
      (MvPolynomial.eval₂ (baseChangeMap E ψ) (yPt E ψ b) (P.rels j)).coord l := by
  have h := congrArg (fun f => (f (P.rels j)).coord l) (key E ψ b)
  exact h

variable {m r : ℕ} (P : AffinePres (BaseChange E (RingHom.id D)) m r)

theorem α_ext {B : Type u} [CommRing B] (α α' : WeilCoordRing E P →+* B)
    (h : α.comp (weilStructMap E P) = α'.comp (weilStructMap E P))
    (hX : ∀ i k, α (Ideal.Quotient.mk (weilIdeal E P) (MvPolynomial.X (i, k))) =
      α' (Ideal.Quotient.mk (weilIdeal E P) (MvPolynomial.X (i, k)))) : α = α' := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro a
    exact RingHom.congr_fun h a
  · intro p
    exact hX p.1 p.2

theorem β_ext {B : Type u} [CommRing B] {ψ : D →+* B} (β β' : CoordRing P →+* BaseChange E ψ)
    (h : β.comp (coordStructMap P) = β'.comp (coordStructMap P))
    (hX : ∀ i k, (β (Ideal.Quotient.mk (presIdeal P) (MvPolynomial.X i))).coord k =
      (β' (Ideal.Quotient.mk (presIdeal P) (MvPolynomial.X i))).coord k) : β = β' := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro a
    exact RingHom.congr_fun h a
  · intro i
    apply bc_ext
    intro k
    exact hX i k

theorem α_mk {B : Type u} [CommRing B] (ψ : D →+* B) (α : WeilCoordRing E P →+* B)
    (hα : α.comp (weilStructMap E P) = ψ) :
    α.comp (Ideal.Quotient.mk (weilIdeal E P)) =
      MvPolynomial.eval₂Hom ψ (fun p => α (Ideal.Quotient.mk (weilIdeal E P) (MvPolynomial.X p))) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    have h := RingHom.congr_fun hα a
    simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
    exact h
  · intro p
    simp

theorem β_mk {B : Type u} [CommRing B] (ψ : D →+* B) (β : CoordRing P →+* BaseChange E ψ)
    (hβ : β.comp (coordStructMap P) = baseChangeMap E ψ) :
    β.comp (Ideal.Quotient.mk (presIdeal P)) =
      MvPolynomial.eval₂Hom (baseChangeMap E ψ)
        (yPt E ψ (fun p => (β (Ideal.Quotient.mk (presIdeal P) (MvPolynomial.X p.1))).coord p.2)) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    have h := RingHom.congr_fun hβ a
    simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
    exact h
  · intro i
    simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
    apply bc_ext
    intro k
    rfl

noncomputable def pts {B : Type u} [CommRing B] (ψ : D →+* B) :
    { α : WeilCoordRing E P →+* B // α.comp (weilStructMap E P) = ψ } ≃
    { b : Fin m × Fin d → B // ∀ j l, MvPolynomial.eval₂ ψ b (weilRel E P j l) = 0 } where
  toFun α := ⟨fun p => α.1 (Ideal.Quotient.mk (weilIdeal E P) (MvPolynomial.X p)), by
    intro j l
    have h := RingHom.congr_fun (α_mk E P ψ α.1 α.2) (weilRel E P j l)
    have h0 : Ideal.Quotient.mk (weilIdeal E P) (weilRel E P j l) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j, l, rfl⟩)
    rw [RingHom.comp_apply, h0, map_zero] at h
    exact h.symm⟩
  invFun b := ⟨Ideal.Quotient.lift (weilIdeal E P) (MvPolynomial.eval₂Hom ψ b.1)
    (lift_cond _ _ (by
      rintro _ ⟨j, l, rfl⟩
      exact b.2 j l)), by
    ext a
    change MvPolynomial.eval₂ ψ b.1 (MvPolynomial.C a) = ψ a
    simp⟩
  left_inv α := by
    apply Subtype.ext
    apply α_ext
    · rw [α.2]
      ext a
      change MvPolynomial.eval₂ ψ _ (MvPolynomial.C a) = ψ a
      simp
    · intro i k
      change MvPolynomial.eval₂ ψ _ (MvPolynomial.X (i, k)) = _
      simp
  right_inv b := by
    apply Subtype.ext
    funext p
    change MvPolynomial.eval₂ ψ _ (MvPolynomial.X p) = _
    simp

theorem pts_symm_X {B : Type u} [CommRing B] (ψ : D →+* B)
    (b : { b : Fin m × Fin d → B // ∀ j l, MvPolynomial.eval₂ ψ b (weilRel E P j l) = 0 })
    (p : Fin m × Fin d) :
    ((pts E P ψ).symm b).1 (Ideal.Quotient.mk (weilIdeal E P) (MvPolynomial.X p)) = b.1 p := by
  change MvPolynomial.eval₂ ψ _ (MvPolynomial.X p) = _
  simp

theorem toB_cond {B : Type u} [CommRing B] (ψ : D →+* B)
    (b : { b : Fin m × Fin d → B // ∀ j l, MvPolynomial.eval₂ ψ b (weilRel E P j l) = 0 }) :
    ∀ a ∈ presIdeal P, MvPolynomial.eval₂Hom (baseChangeMap E ψ) (yPt E ψ b.1) a = 0 := by
  apply lift_cond
  rintro _ ⟨j, rfl⟩
  apply bc_ext
  intro l
  have h := key' E ψ P b.1 j l
  rw [b.2 j l] at h
  exact h.symm

noncomputable def toB {B : Type u} [CommRing B] (ψ : D →+* B)
    (α : { α : WeilCoordRing E P →+* B // α.comp (weilStructMap E P) = ψ }) :
    { β : CoordRing P →+* BaseChange E ψ // β.comp (coordStructMap P) = baseChangeMap E ψ } :=
  ⟨Ideal.Quotient.lift (presIdeal P)
      (MvPolynomial.eval₂Hom (baseChangeMap E ψ) (yPt E ψ (pts E P ψ α).1))
      (toB_cond E P ψ (pts E P ψ α)), by
    ext a
    change MvPolynomial.eval₂ (baseChangeMap E ψ) _ (MvPolynomial.C a) = _
    simp⟩

theorem toB_X {B : Type u} [CommRing B] (ψ : D →+* B)
    (α : { α : WeilCoordRing E P →+* B // α.comp (weilStructMap E P) = ψ }) (i : Fin m) (k : Fin d) :
    ((toB E P ψ α).1 (Ideal.Quotient.mk (presIdeal P) (MvPolynomial.X i))).coord k =
      α.1 (Ideal.Quotient.mk (weilIdeal E P) (MvPolynomial.X (i, k))) := by
  change (MvPolynomial.eval₂ (baseChangeMap E ψ) (yPt E ψ (pts E P ψ α).1) (MvPolynomial.X i)).coord k = _
  rw [MvPolynomial.eval₂_X]
  rfl

theorem fromB_cond {B : Type u} [CommRing B] (ψ : D →+* B)
    (β : { β : CoordRing P →+* BaseChange E ψ // β.comp (coordStructMap P) = baseChangeMap E ψ }) :
    ∀ j l, MvPolynomial.eval₂ ψ
      (fun p => (β.1 (Ideal.Quotient.mk (presIdeal P) (MvPolynomial.X p.1))).coord p.2)
      (weilRel E P j l) = 0 := by
  intro j l
  rw [key']
  have h := RingHom.congr_fun (β_mk E P ψ β.1 β.2) (P.rels j)
  have h0 : Ideal.Quotient.mk (presIdeal P) (P.rels j) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j, rfl⟩)
  rw [RingHom.comp_apply, h0, map_zero] at h
  have h2 := congrArg (fun x => x.coord l) h
  exact h2.symm

noncomputable def fromB {B : Type u} [CommRing B] (ψ : D →+* B)
    (β : { β : CoordRing P →+* BaseChange E ψ // β.comp (coordStructMap P) = baseChangeMap E ψ }) :
    { α : WeilCoordRing E P →+* B // α.comp (weilStructMap E P) = ψ } :=
  (pts E P ψ).symm ⟨_, fromB_cond E P ψ β⟩

theorem fromB_X {B : Type u} [CommRing B] (ψ : D →+* B)
    (β : { β : CoordRing P →+* BaseChange E ψ // β.comp (coordStructMap P) = baseChangeMap E ψ })
    (i : Fin m) (k : Fin d) :
    (fromB E P ψ β).1 (Ideal.Quotient.mk (weilIdeal E P) (MvPolynomial.X (i, k))) =
      (β.1 (Ideal.Quotient.mk (presIdeal P) (MvPolynomial.X i))).coord k := by
  unfold fromB
  rw [pts_symm_X]

noncomputable def adj {B : Type u} [CommRing B] (ψ : D →+* B) :
    { α : WeilCoordRing E P →+* B // α.comp (weilStructMap E P) = ψ } ≃
    { β : CoordRing P →+* BaseChange E ψ // β.comp (coordStructMap P) = baseChangeMap E ψ } where
  toFun := toB E P ψ
  invFun := fromB E P ψ
  left_inv α := by
    apply Subtype.ext
    apply α_ext
    · rw [α.2, (fromB E P ψ (toB E P ψ α)).2]
    · intro i k
      rw [fromB_X, toB_X]
  right_inv β := by
    apply Subtype.ext
    apply β_ext
    · rw [β.2, (toB E P ψ (fromB E P ψ β)).2]
    · intro i k
      rw [toB_X, fromB_X]

theorem functor_struct {B₁ B₂ : Type u} [CommRing B₁] [CommRing B₂]
    (ψ₁ : D →+* B₁) (ψ₂ : D →+* B₂) (h : B₁ →+* B₂) (hcomm : h.comp ψ₁ = ψ₂) :
    (baseChangeFunctorMap E ψ₁ ψ₂ h hcomm).comp (baseChangeMap E ψ₁) = baseChangeMap E ψ₂ := by
  ext x
  apply bc_ext
  intro l
  change h (ψ₁ (x.coord l)) = ψ₂ (x.coord l)
  rw [← hcomm]
  rfl

theorem part1 : ∃ (adj : ∀ (B : Type u) [CommRing B] (ψ : D →+* B),
        { α : WeilCoordRing E P →+* B // α.comp (weilStructMap E P) = ψ } ≃
        { β : CoordRing P →+* BaseChange E ψ // β.comp (coordStructMap P) = baseChangeMap E ψ }),
      ∀ (B₁ B₂ : Type u) [CommRing B₁] [CommRing B₂]
        (ψ₁ : D →+* B₁) (ψ₂ : D →+* B₂) (h : B₁ →+* B₂) (hcomm : h.comp ψ₁ = ψ₂)
        (α : { α : WeilCoordRing E P →+* B₁ // α.comp (weilStructMap E P) = ψ₁ }),
        (adj B₂ ψ₂ ⟨h.comp α.1, by rw [RingHom.comp_assoc, α.2, hcomm]⟩).1 =
        (baseChangeFunctorMap E ψ₁ ψ₂ h hcomm).comp (adj B₁ ψ₁ α).1 := by
  refine ⟨fun B _ ψ => adj E P ψ, ?_⟩
  intro B₁ B₂ _ _ ψ₁ ψ₂ h hcomm α
  apply β_ext
  · refine Eq.trans (toB E P ψ₂ _).2 ?_
    rw [RingHom.comp_assoc]
    change _ = (baseChangeFunctorMap E ψ₁ ψ₂ h hcomm).comp ((toB E P ψ₁ α).1.comp (coordStructMap P))
    rw [(toB E P ψ₁ α).2, functor_struct]
  · intro i k
    change ((toB E P ψ₂ _).1 _).coord k = h (((toB E P ψ₁ α).1 _).coord k)
    rw [toB_X, toB_X]
    rfl

theorem part2 (m₁ r₁ m₂ r₂ : ℕ)
      (P₁ : AffinePres (BaseChange E (RingHom.id D)) m₁ r₁)
      (P₂ : AffinePres (BaseChange E (RingHom.id D)) m₂ r₂)
      (φ : CoordRing P₁ →+* CoordRing P₂)
      (hφ : φ.comp (coordStructMap P₁) = coordStructMap P₂) :
      ∃! (resφ : WeilCoordRing E P₁ →+* WeilCoordRing E P₂),
        resφ.comp (weilStructMap E P₁) = weilStructMap E P₂ ∧
        ∀ (B : Type u) [CommRing B] (ψ : D →+* B)
          (α : WeilCoordRing E P₂ →+* B),
          α.comp (weilStructMap E P₂) = ψ →
          ∀ (β₂ : CoordRing P₂ →+* BaseChange E ψ),
            β₂.comp (coordStructMap P₂) = baseChangeMap E ψ →
            (∀ i k, (β₂ (Ideal.Quotient.mk (presIdeal P₂) (MvPolynomial.X i))).coord k =
              α (Ideal.Quotient.mk (weilIdeal E P₂) (MvPolynomial.X (i, k)))) →
            ∀ i k,
              ((β₂.comp φ) (Ideal.Quotient.mk (presIdeal P₁) (MvPolynomial.X i))).coord k =
              (α.comp resφ) (Ideal.Quotient.mk (weilIdeal E P₁) (MvPolynomial.X (i, k))) := by
  let idα : { α : WeilCoordRing E P₂ →+* WeilCoordRing E P₂ //
      α.comp (weilStructMap E P₂) = weilStructMap E P₂ } := ⟨RingHom.id _, RingHom.id_comp _⟩
  let βu := toB E P₂ (weilStructMap E P₂) idα
  let γ : { β : CoordRing P₁ →+* BaseChange E (weilStructMap E P₂) //
      β.comp (coordStructMap P₁) = baseChangeMap E (weilStructMap E P₂) } :=
    ⟨βu.1.comp φ, by rw [RingHom.comp_assoc, hφ, βu.2]⟩
  let res := fromB E P₁ (weilStructMap E P₂) γ
  have hu : ∀ i k, (βu.1 (Ideal.Quotient.mk (presIdeal P₂) (MvPolynomial.X i))).coord k =
      Ideal.Quotient.mk (weilIdeal E P₂) (MvPolynomial.X (i, k)) := by
    intro i k
    exact toB_X E P₂ (weilStructMap E P₂) idα i k
  refine ⟨res.1, ⟨res.2, ?_⟩, ?_⟩
  · intro B _ ψ α hα β₂ hβ₂ hc i k
    have e : β₂ = (baseChangeFunctorMap E (weilStructMap E P₂) ψ α hα).comp βu.1 := by
      apply β_ext
      · rw [hβ₂, RingHom.comp_assoc, βu.2, functor_struct]
      · intro i k
        rw [hc i k]
        change _ = α ((βu.1 _).coord k)
        rw [hu]
    change (β₂ (φ _)).coord k = α (res.1 _)
    rw [fromB_X, e]
    rfl
  · rintro res' ⟨h1, h2⟩
    apply α_ext
    · rw [h1, res.2]
    · intro i k
      have h := h2 (WeilCoordRing E P₂) (weilStructMap E P₂) (RingHom.id _) (RingHom.id_comp _)
        βu.1 βu.2 hu i k
      rw [fromB_X]
      exact h.symm

end gen

section gauss

theorem coord_mul {D B : Type u} [CommRing D] [CommRing B] {d : ℕ}
    (E : FreeAlgData D d) (ψ : D →+* B) (x y : BaseChange E ψ) (l : Fin d) :
    (x * y).coord l = ∑ a : Fin d, ∑ b : Fin d, x.coord a * y.coord b * ψ (E.mulConst a b l) := rfl

theorem coord_one {D B : Type u} [CommRing D] [CommRing B] {d : ℕ}
    (E : FreeAlgData D d) (ψ : D →+* B) (l : Fin d) :
    (1 : BaseChange E ψ).coord l = ψ (E.oneCoord l) := rfl

theorem coord_zero {D B : Type u} [CommRing D] [CommRing B] {d : ℕ}
    (E : FreeAlgData D d) (ψ : D →+* B) (l : Fin d) :
    (0 : BaseChange E ψ).coord l = 0 := rfl

theorem coord_sub {D B : Type u} [CommRing D] [CommRing B] {d : ℕ}
    (E : FreeAlgData D d) (ψ : D →+* B) (x y : BaseChange E ψ) (l : Fin d) :
    (x - y).coord l = x.coord l - y.coord l := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  rfl

theorem g000 : gaussianAlgData.mulConst 0 0 0 = 1 := rfl
theorem g001 : gaussianAlgData.mulConst 0 0 1 = 0 := rfl
theorem g010 : gaussianAlgData.mulConst 0 1 0 = 0 := rfl
theorem g011 : gaussianAlgData.mulConst 0 1 1 = 1 := rfl
theorem g100 : gaussianAlgData.mulConst 1 0 0 = 0 := rfl
theorem g101 : gaussianAlgData.mulConst 1 0 1 = 1 := rfl
theorem g110 : gaussianAlgData.mulConst 1 1 0 = -1 := rfl
theorem g111 : gaussianAlgData.mulConst 1 1 1 = 0 := rfl
theorem go0 : gaussianAlgData.oneCoord 0 = 1 := rfl
theorem go1 : gaussianAlgData.oneCoord 1 = 0 := rfl

theorem gm_eq : gmGaussianPres = ⟨fun _ => MvPolynomial.X 0 * MvPolynomial.X 1 - 1⟩ := rfl

theorem rel0 (j : Fin 1) : weilRel gaussianAlgData gmGaussianPres j 0 =
    MvPolynomial.X (0, 0) * MvPolynomial.X (1, 0) - MvPolynomial.X (0, 1) * MvPolynomial.X (1, 1) - 1 := by
  rw [gm_eq]
  unfold weilRel
  simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
    MvPolynomial.eval₂_one, coord_sub, coord_mul, coord_one, Fin.sum_univ_two]
  change _ * _ * MvPolynomial.C (gaussianAlgData.mulConst 0 0 0) +
      _ * _ * MvPolynomial.C (gaussianAlgData.mulConst 0 1 0) +
      (_ * _ * MvPolynomial.C (gaussianAlgData.mulConst 1 0 0) +
      _ * _ * MvPolynomial.C (gaussianAlgData.mulConst 1 1 0)) -
      MvPolynomial.C (gaussianAlgData.oneCoord 0) = _
  rw [g000, g010, g100, g110, go0]
  simp only [map_one, map_zero, map_neg]
  ring

theorem rel1 (j : Fin 1) : weilRel gaussianAlgData gmGaussianPres j 1 =
    MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) + MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0) := by
  rw [gm_eq]
  unfold weilRel
  simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
    MvPolynomial.eval₂_one, coord_sub, coord_mul, coord_one, Fin.sum_univ_two]
  change _ * _ * MvPolynomial.C (gaussianAlgData.mulConst 0 0 1) +
      _ * _ * MvPolynomial.C (gaussianAlgData.mulConst 0 1 1) +
      (_ * _ * MvPolynomial.C (gaussianAlgData.mulConst 1 0 1) +
      _ * _ * MvPolynomial.C (gaussianAlgData.mulConst 1 1 1)) -
      MvPolynomial.C (gaussianAlgData.oneCoord 1) = _
  rw [g001, g011, g101, g111, go1]
  simp only [map_one, map_zero]
  ring

def e4 (B : Type) : (Fin 2 × Fin 2 → B) ≃ B × B × B × B where
  toFun b := (b (0, 0), b (0, 1), b (1, 0), b (1, 1))
  invFun q := fun p => if p.1 = 0 then (if p.2 = 0 then q.1 else q.2.1)
    else (if p.2 = 0 then q.2.2.1 else q.2.2.2)
  left_inv b := by
    funext ⟨i, k⟩
    fin_cases i <;> fin_cases k <;> rfl
  right_inv q := by
    rcases q with ⟨a, b, c, e⟩
    rfl

noncomputable def gpts (B : Type) [CommRing B] (ψ : ℤ →+* B) :
    { α : WeilCoordRing gaussianAlgData gmGaussianPres →+* B //
         α.comp (weilStructMap gaussianAlgData gmGaussianPres) = ψ } ≃
    { q : B × B × B × B // q.1 * q.2.2.1 - q.2.1 * q.2.2.2 - 1 = 0 ∧
        q.1 * q.2.2.2 + q.2.1 * q.2.2.1 = 0 } :=
  (pts gaussianAlgData gmGaussianPres ψ).trans
    (Equiv.subtypeEquiv (e4 B) (by
      intro b
      constructor
      · intro h
        have h0 := h 0 0
        have h1 := h 0 1
        rw [rel0] at h0
        rw [rel1] at h1
        simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
          MvPolynomial.eval₂_one, MvPolynomial.eval₂_add] at h0 h1
        exact ⟨h0, h1⟩
      · rintro ⟨h0, h1⟩ j l
        fin_cases l
        · change MvPolynomial.eval₂ ψ b (weilRel gaussianAlgData gmGaussianPres j 0) = 0
          rw [rel0]
          simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
            MvPolynomial.eval₂_one, MvPolynomial.eval₂_add]
          exact h0
        · change MvPolynomial.eval₂ ψ b (weilRel gaussianAlgData gmGaussianPres j 1) = 0
          rw [rel1]
          simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
            MvPolynomial.eval₂_one, MvPolynomial.eval₂_add]
          exact h1))

def v4 : Fin 4 → ℤ × ℤ × ℤ × ℤ :=
  ![(1, 0, 1, 0), (-1, 0, -1, 0), (0, 1, 0, -1), (0, -1, 0, 1)]

theorem zcount : Nonempty ({ q : ℤ × ℤ × ℤ × ℤ // q.1 * q.2.2.1 - q.2.1 * q.2.2.2 - 1 = 0 ∧
        q.1 * q.2.2.2 + q.2.1 * q.2.2.1 = 0 } ≃ Fin 4) := by
  have hv : ∀ k : Fin 4, (v4 k).1 * (v4 k).2.2.1 - (v4 k).2.1 * (v4 k).2.2.2 - 1 = 0 ∧
        (v4 k).1 * (v4 k).2.2.2 + (v4 k).2.1 * (v4 k).2.2.1 = 0 := by decide
  have hinj : ∀ a b : Fin 4, v4 a = v4 b → a = b := by decide
  refine ⟨(Equiv.ofBijective (fun k => ⟨v4 k, hv k⟩) ⟨?_, ?_⟩).symm⟩
  · intro a b h
    exact hinj a b (congrArg Subtype.val h)
  · rintro ⟨⟨x0, x1, y0, y1⟩, h1, h2⟩
    simp only at h1 h2
    have hN : (x0 ^ 2 + x1 ^ 2) * (y0 ^ 2 + y1 ^ 2) = 1 := by
      linear_combination (x0 * y0 - x1 * y1 + 1) * h1 + (x0 * y1 + x1 * y0) * h2
    have hx : x0 ^ 2 + x1 ^ 2 = 1 := Int.eq_one_of_mul_eq_one_right (by positivity) hN
    have hy0 : x0 = y0 := by linear_combination (-x0) * h1 - x1 * h2 + y0 * hx
    have hy1 : y1 = -x1 := by linear_combination x0 * h2 - x1 * h1 - y1 * hx
    subst hy1
    subst hy0
    have a1 : -1 ≤ x0 := by nlinarith
    have a2 : x0 ≤ 1 := by nlinarith
    have a3 : -1 ≤ x1 := by nlinarith
    have a4 : x1 ≤ 1 := by nlinarith
    interval_cases x0 <;> interval_cases x1 <;> simp at hx
    · exact ⟨1, Subtype.ext rfl⟩
    · exact ⟨3, Subtype.ext rfl⟩
    · exact ⟨2, Subtype.ext rfl⟩
    · exact ⟨0, Subtype.ext rfl⟩

theorem f2_cases (x : ℤ ⧸ Ideal.span ({(2 : ℤ)} : Set ℤ)) : x = 0 ∨ x = 1 := by
  obtain ⟨n, rfl⟩ := Ideal.Quotient.mk_surjective x
  rcases Int.emod_two_eq_zero_or_one n with h | h
  · left
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact Int.dvd_of_emod_eq_zero h
  · right
    rw [← map_one (Ideal.Quotient.mk (Ideal.span ({(2 : ℤ)} : Set ℤ))), Ideal.Quotient.eq,
      Ideal.mem_span_singleton]
    omega

theorem f2_two : (1 : ℤ ⧸ Ideal.span ({(2 : ℤ)} : Set ℤ)) + 1 = 0 := by
  rw [← map_one (Ideal.Quotient.mk (Ideal.span ({(2 : ℤ)} : Set ℤ))), ← map_add,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  norm_num

theorem f2_one : (1 : ℤ ⧸ Ideal.span ({(2 : ℤ)} : Set ℤ)) ≠ 0 := by
  rw [← map_one (Ideal.Quotient.mk (Ideal.span ({(2 : ℤ)} : Set ℤ))), Ne,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  norm_num

theorem fcount : Nonempty ({ q : (ℤ ⧸ Ideal.span ({(2 : ℤ)} : Set ℤ)) × (ℤ ⧸ Ideal.span ({(2 : ℤ)} : Set ℤ)) ×
        (ℤ ⧸ Ideal.span ({(2 : ℤ)} : Set ℤ)) × (ℤ ⧸ Ideal.span ({(2 : ℤ)} : Set ℤ)) //
        q.1 * q.2.2.1 - q.2.1 * q.2.2.2 - 1 = 0 ∧
        q.1 * q.2.2.2 + q.2.1 * q.2.2.1 = 0 } ≃ Fin 2) := by
  have h2 := f2_two
  have h10 := f2_one
  have hv0 : ((1 : ℤ ⧸ Ideal.span ({(2 : ℤ)} : Set ℤ)), (0 : ℤ ⧸ Ideal.span ({(2 : ℤ)} : Set ℤ)),
      (1 : ℤ ⧸ Ideal.span ({(2 : ℤ)} : Set ℤ)), (0 : ℤ ⧸ Ideal.span ({(2 : ℤ)} : Set ℤ))) ∈
      { q : (ℤ ⧸ Ideal.span ({(2 : ℤ)} : Set ℤ)) × (ℤ ⧸ Ideal.span ({(2 : ℤ)} : Set ℤ)) ×
        (ℤ ⧸ Ideal.span ({(2 : ℤ)} : Set ℤ)) × (ℤ ⧸ Ideal.span ({(2 : ℤ)} : Set ℤ)) |
        q.1 * q.2.2.1 - q.2.1 * q.2.2.2 - 1 = 0 ∧ q.1 * q.2.2.2 + q.2.1 * q.2.2.1 = 0 } := by
    simp
  have hv1 : ((0 : ℤ ⧸ Ideal.span ({(2 : ℤ)} : Set ℤ)), (1 : ℤ ⧸ Ideal.span ({(2 : ℤ)} : Set ℤ)),
      (0 : ℤ ⧸ Ideal.span ({(2 : ℤ)} : Set ℤ)), (1 : ℤ ⧸ Ideal.span ({(2 : ℤ)} : Set ℤ))) ∈
      { q : (ℤ ⧸ Ideal.span ({(2 : ℤ)} : Set ℤ)) × (ℤ ⧸ Ideal.span ({(2 : ℤ)} : Set ℤ)) ×
        (ℤ ⧸ Ideal.span ({(2 : ℤ)} : Set ℤ)) × (ℤ ⧸ Ideal.span ({(2 : ℤ)} : Set ℤ)) |
        q.1 * q.2.2.1 - q.2.1 * q.2.2.2 - 1 = 0 ∧ q.1 * q.2.2.2 + q.2.1 * q.2.2.1 = 0 } := by
    refine ⟨?_, ?_⟩
    · change (0 : ℤ ⧸ Ideal.span ({(2 : ℤ)} : Set ℤ)) * 0 - 1 * 1 - 1 = 0
      linear_combination (-1 : ℤ ⧸ Ideal.span ({(2 : ℤ)} : Set ℤ)) * h2
    · change (0 : ℤ ⧸ Ideal.span ({(2 : ℤ)} : Set ℤ)) * 1 + 1 * 0 = 0
      simp
  refine ⟨(Equiv.ofBijective (fun k : Fin 2 => if k = 0 then ⟨_, hv0⟩ else ⟨_, hv1⟩)
    ⟨?_, ?_⟩).symm⟩
  · intro a b h
    have h' := congrArg (fun q => q.1.1) h
    fin_cases a <;> fin_cases b <;> simp at h' ⊢
    · exact h10 h'
    · exact h10 h'.symm
  · rintro ⟨⟨x0, x1, y0, y1⟩, h1, h2'⟩
    simp only at h1 h2'
    rcases f2_cases x0 with rfl | rfl <;> rcases f2_cases x1 with rfl | rfl
    · exfalso
      apply h10
      linear_combination (-1 : ℤ ⧸ Ideal.span ({(2 : ℤ)} : Set ℤ)) * h1
    · have e1 : y1 = 1 := by linear_combination (-1 : ℤ ⧸ Ideal.span ({(2 : ℤ)} : Set ℤ)) * h1 - h2
      have e0 : y0 = 0 := by linear_combination h2'
      subst e1 e0
      exact ⟨1, Subtype.ext (by simp)⟩
    · have e0 : y0 = 1 := by linear_combination h1
      have e1 : y1 = 0 := by linear_combination h2'
      subst e1 e0
      exact ⟨0, Subtype.ext (by simp)⟩
    · exfalso
      apply h10
      linear_combination y0 * h2 - h1 - h2'

theorem part3a :
    (let eps : BaseChange gaussianAlgData (Ideal.Quotient.mk (Ideal.span ({(2 : ℤ)} : Set ℤ))) := ⟨fun _ => (1 : ℤ ⧸ Ideal.span ({(2 : ℤ)} : Set ℤ))⟩
     eps ≠ 0 ∧ eps * eps = 0) := by
  intro eps
  constructor
  · intro h
    have h' := congrArg (fun x => x.coord 0) h
    exact f2_one h'
  · apply bc_ext
    intro l
    rw [coord_mul, coord_zero]
    simp only [Fin.sum_univ_two]
    fin_cases l
    · change (1 : (ℤ ⧸ Ideal.span ({(2 : ℤ)} : Set ℤ))) * 1 * Ideal.Quotient.mk _ (gaussianAlgData.mulConst 0 0 0) + 1 * 1 * Ideal.Quotient.mk _ (gaussianAlgData.mulConst 0 1 0) +
        (1 * 1 * Ideal.Quotient.mk _ (gaussianAlgData.mulConst 1 0 0) + 1 * 1 * Ideal.Quotient.mk _ (gaussianAlgData.mulConst 1 1 0)) = 0
      rw [g000, g010, g100, g110]
      simp only [map_one, map_zero, map_neg]
      ring
    · change (1 : (ℤ ⧸ Ideal.span ({(2 : ℤ)} : Set ℤ))) * 1 * Ideal.Quotient.mk _ (gaussianAlgData.mulConst 0 0 1) + 1 * 1 * Ideal.Quotient.mk _ (gaussianAlgData.mulConst 0 1 1) +
        (1 * 1 * Ideal.Quotient.mk _ (gaussianAlgData.mulConst 1 0 1) + 1 * 1 * Ideal.Quotient.mk _ (gaussianAlgData.mulConst 1 1 1)) = 0
      rw [g001, g011, g101, g111]
      simp only [map_one, map_zero, map_neg]
      linear_combination f2_two

end gauss

theorem aux.{v} : type_of% @OMA.S_mo_385322.main.{v} := by
  refine ⟨?_, ?_, ?_⟩
  · intro D _ d m r E P
    exact part1 E P
  · intro D _ d E m₁ r₁ m₂ r₂ P₁ P₂ φ hφ
    exact part2 E m₁ r₁ m₂ r₂ P₁ P₂ φ hφ
  · intro F2 mod2
    refine ⟨part3a, ⟨rel0 _, rel1 _⟩, ?_, ?_⟩
    · obtain ⟨e⟩ := zcount
      exact ⟨(gpts ℤ (RingHom.id ℤ)).trans e⟩
    · obtain ⟨e⟩ := fcount
      exact ⟨(gpts F2 mod2).trans e⟩

end OMA.W2664

theorem OMA.solution : type_of% @OMA.S_mo_385322.main := OMA.W2664.aux
