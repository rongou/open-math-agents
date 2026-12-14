import OMAStatements.S_mo_472288
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_472288

namespace OMA.X472288

section P12
variable {K L G : Type} [CommRing K] [CommRing L] [Algebra K L] [Group G]

theorem hom_ext' {T₁ T₂ : LAlg L} (f g : LAlgHom T₁ T₂) (h : ∀ x, f.toFun x = g.toFun x) :
    f = g := by
  cases f; cases g
  simp only [LAlgHom.mk.injEq]
  funext x; exact h x

theorem map_congr' (Y : LFunctor L) {T₁ T₂ : LAlg L} (f g : LAlgHom T₁ T₂)
    (h : ∀ x, f.toFun x = g.toFun x) (y : Y.obj T₁) : Y.map f y = Y.map g y := by
  rw [hom_ext' f g h]

theorem map_id' (Y : LFunctor L) {T : LAlg L} (f : LAlgHom T T)
    (h : ∀ x, f.toFun x = x) (y : Y.obj T) : Y.map f y = y := by
  rw [map_congr' Y f ⟨id, rfl, fun _ _ => rfl, rfl, fun _ _ => rfl, fun _ => rfl⟩ h, Y.map_id]

theorem map_comp' (Y : LFunctor L) {T₁ T₂ T₃ : LAlg L} (f : LAlgHom T₁ T₂) (g : LAlgHom T₂ T₃)
    (k : LAlgHom T₁ T₃) (h : ∀ x, k.toFun x = g.toFun (f.toFun x)) (y : Y.obj T₁) :
    Y.map g (Y.map f y) = Y.map k y := by
  rw [← Y.map_comp]
  exact map_congr' Y _ _ (fun x => (h x).symm) y

theorem map_transport (gal : GaloisAction K L G) (Y : LFunctor L) (T T₂ : LAlg L)
    (x : ∀ σ : G, Y.obj (twistLAlg gal σ T)) {a b : G} (e : a = b)
    (h₁ : LAlgHom (twistLAlg gal a T) T₂) (h₂ : LAlgHom (twistLAlg gal b T) T₂)
    (hh : ∀ z, h₁.toFun z = h₂.toFun z) : Y.map h₁ (x a) = Y.map h₂ (x b) := by
  subst e
  exact map_congr' Y _ _ hh _

def oneInv (gal : GaloisAction K L G) (T : LAlg L) : LAlgHom T (twistLAlg gal 1 T) where
  toFun := id
  map_one := rfl
  map_mul _ _ := rfl
  map_zero := rfl
  map_add _ _ := rfl
  commutes l := congrArg T.struct (gal.act_one l).symm

def mulHom (gal : GaloisAction K L G) (T : LAlg L) (σ ρ : G) :
    LAlgHom (twistLAlg gal (σ * ρ) T) (twistLAlg gal ρ (twistLAlg gal σ T)) where
  toFun := id
  map_one := rfl
  map_mul _ _ := rfl
  map_zero := rfl
  map_add _ _ := rfl
  commutes l := congrArg T.struct (gal.act_mul σ ρ l)

def idHom (T : LAlg L) : LAlgHom T T := ⟨id, rfl, fun _ _ => rfl, rfl, fun _ _ => rfl, fun _ => rfl⟩

theorem twist_one (gal : GaloisAction K L G) (T : LAlg L) : twistLAlg gal 1 T = T := by
  cases T with
  | mk c r s =>
    unfold twistLAlg
    congr 1
    ext l
    simp [gal.act_one]

def bwd (gal : GaloisAction K L G) (Y : LFunctor L) (R : SemilinearGAlg gal) (y : Y.obj R.alg) :
    GalProd gal Y R.alg := fun σ => Y.map (R.gmap σ) y

theorem bwd_fixed (gal : GaloisAction K L G) (Y : LFunctor L) (R : SemilinearGAlg gal)
    (y : Y.obj R.alg) (τ : G) : galProdDiagAct gal Y R τ (bwd gal Y R y) = bwd gal Y R y := by
  funext σ
  refine (congrArg (Y.map (twistInvMulHom gal τ σ R.alg)) (Y.map_comp _ _ y).symm).trans ?_
  refine (Y.map_comp _ _ y).symm.trans ?_
  refine map_congr' Y _ _ (fun z => ?_) y
  show (R.gmap τ).toFun ((R.gmap (τ⁻¹ * σ)).toFun z) = (R.gmap σ).toFun z
  rw [← R.gmap_mul, mul_inv_cancel_left]

theorem pillar1 (gal : GaloisAction K L G) (Y : LFunctor L) (R : SemilinearGAlg gal) :
    Nonempty ({ x : GalProd gal Y R.alg // ∀ τ : G, galProdDiagAct gal Y R τ x = x } ≃
        Y.obj R.alg) := by
  refine ⟨{ toFun := fun x => Y.map (twistOneHom gal R.alg) (x.1 1)
            invFun := fun y => ⟨bwd gal Y R y, bwd_fixed gal Y R y⟩
            left_inv := ?_
            right_inv := ?_ }⟩
  · rintro ⟨x, hx⟩
    apply Subtype.ext
    funext σ
    show Y.map (R.gmap σ) (Y.map (twistOneHom gal R.alg) (x 1)) = x σ
    have hs := congrFun (hx σ) σ
    unfold galProdDiagAct galProdShift at hs
    beta_reduce at hs
    refine (Y.map_comp _ _ _).symm.trans ?_
    refine Eq.trans ?_ hs
    refine Eq.trans ?_ (Y.map_comp _ _ _)
    exact (map_transport gal Y R.alg _ x (inv_mul_cancel σ) _ _ (fun z => rfl)).symm
  · intro y
    show Y.map (twistOneHom gal R.alg) (Y.map (R.gmap 1) y) = y
    rw [← Y.map_comp]
    exact map_id' Y _ (fun z => R.gmap_one z) y

theorem pillar2a (gal : GaloisAction K L G) (Y₁ Y₂ : LFunctor L)
    (F : ∀ T : LAlg L, GalProd gal Y₁ T → GalProd gal Y₂ T) (hF : IsGalEquivMor gal Y₁ Y₂ F) :
    (∃ g : ∀ T : LAlg L, Y₁.obj T → Y₂.obj T, F = diagMor gal Y₁ Y₂ g) ↔
        ∃ g : ∀ T : LAlg L, Y₁.obj T → Y₂.obj T,
          ∀ (T : LAlg L) (x : GalProd gal Y₁ T),
            Y₂.map (twistOneHom gal T) (F T x 1) =
              g T (Y₁.map (twistOneHom gal T) (x 1)) := by
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨fun T y => Y₂.map (twistOneHom gal T) (g (twistLAlg gal 1 T)
      (Y₁.map (oneInv gal T) y)), fun T x => ?_⟩
    show Y₂.map (twistOneHom gal T) (g _ (x 1)) = Y₂.map (twistOneHom gal T)
      (g _ (Y₁.map (oneInv gal T) (Y₁.map (twistOneHom gal T) (x 1))))
    congr 2
    refine Eq.trans ?_ (Y₁.map_comp _ _ _)
    exact (map_id' Y₁ _ (fun z => rfl) _).symm
  · rintro ⟨g, hg⟩
    refine ⟨g, ?_⟩
    funext T x σ
    let x0 : GalProd gal Y₁ (twistLAlg gal σ T) := fun ρ => Y₁.map (mulHom gal T σ ρ) (x (σ * ρ))
    have hx : galProdShift gal Y₁ σ T x0 = x := by
      funext ρ
      show Y₁.map (twistInvMulHom gal σ ρ T) (Y₁.map (mulHom gal T σ (σ⁻¹ * ρ))
        (x (σ * (σ⁻¹ * ρ)))) = x ρ
      refine (Y₁.map_comp _ _ _).symm.trans ?_
      refine (map_transport gal Y₁ T _ x (mul_inv_cancel_left σ ρ) _ (idHom _)
        (fun z => rfl)).trans ?_
      exact Y₁.map_id _ _
    have h1 := congrFun (hF σ T x0) σ
    rw [hx] at h1
    rw [h1]
    show Y₂.map (twistInvMulHom gal σ σ T) (F (twistLAlg gal σ T) x0 (σ⁻¹ * σ)) =
      g (twistLAlg gal σ T) (x σ)
    rw [map_transport gal Y₂ (twistLAlg gal σ T) _ (F (twistLAlg gal σ T) x0) (inv_mul_cancel σ) _
      (twistOneHom gal _) (fun z => rfl), hg]
    congr 1
    show Y₁.map (twistOneHom gal (twistLAlg gal σ T)) (Y₁.map (mulHom gal T σ 1) (x (σ * 1))) = x σ
    refine (Y₁.map_comp _ _ _).symm.trans ?_
    refine (map_transport gal Y₁ T _ x (mul_one σ) _ (idHom _) (fun z => rfl)).trans ?_
    exact Y₁.map_id _ _

theorem pillar2b (gal : GaloisAction K L G) (Y₁ Y₂ : LFunctor L)
    (hne : ∀ T : LAlg L, Nonempty (Y₁.obj T))
    (g₁ g₂ : ∀ T : LAlg L, Y₁.obj T → Y₂.obj T)
    (h : diagMor gal Y₁ Y₂ g₁ = diagMor gal Y₁ Y₂ g₂) : g₁ = g₂ := by
  classical
  have key : ∀ (T : LAlg L) (z : Y₁.obj (twistLAlg gal 1 T)),
      g₁ (twistLAlg gal 1 T) z = g₂ (twistLAlg gal 1 T) z := by
    intro T z
    let x : GalProd gal Y₁ T := fun σ =>
      if hσ : σ = 1 then (by subst hσ; exact z) else Classical.choice (hne _)
    have hx1 : x 1 = z := by simp [x]
    have := congrFun (congrFun (congrFun h T) x) 1
    change g₁ (twistLAlg gal 1 T) (x 1) = g₂ (twistLAlg gal 1 T) (x 1) at this
    rwa [hx1] at this
  funext T y
  have := key T
  rw [twist_one] at this
  exact this y

end P12


section P3sec
open MvPolynomial

section P3
variable {K L G : Type} {d : ℕ} [Field K] [Field L] [Algebra K L]
  [Group G] [Fintype G] [DecidableEq G]

def Mx (B : FiniteGaloisBasis K L G d) (σ : G) (j : Fin d) : L := B.gal.act σ (B.β j)

def Mg (B : FiniteGaloisBasis K L G d) : Matrix G G L :=
  (Matrix.of fun (σ : G) (j : Fin d) => B.gal.act σ (B.β j)).submatrix id B.idxEquiv

noncomputable def Nx (B : FiniteGaloisBasis K L G d) (j : Fin d) (τ : G) : L :=
  (Mg B)⁻¹ (B.idxEquiv.symm j) τ

theorem NM (B : FiniteGaloisBasis K L G d) (j k : Fin d) :
    ∑ σ, Nx B j σ * Mx B σ k = if j = k then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.nonsing_inv_mul (Mg B) B.charMat_unit)
    (B.idxEquiv.symm j)) (B.idxEquiv.symm k)
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  simp only [Nx, Mx]
  convert h using 2
  · simp [Mg]
  · simp

theorem MN (B : FiniteGaloisBasis K L G d) (σ τ : G) :
    ∑ j, Mx B σ j * Nx B j τ = if σ = τ then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.mul_nonsing_inv (Mg B) B.charMat_unit) σ) τ
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  rw [← h, ← Equiv.sum_comp B.idxEquiv]
  simp [Nx, Mx, Mg]

noncomputable def Phi (B : FiniteGaloisBasis K L G d) :
    MvPolynomial (Fin d) L →ₐ[L] MvPolynomial G L :=
  aeval (fun j => ∑ τ, C (Nx B j τ) * X τ)

theorem Z_eq (B : FiniteGaloisBasis K L G d) (σ : G) :
    galoisLinearForm B.gal B.β σ = ∑ j, C (Mx B σ j) * X j := rfl

theorem psi_phi (B : FiniteGaloisBasis K L G d) (p : MvPolynomial (Fin d) L) :
    galoisCoordMap B.gal B.β (Phi B p) = p := by
  have : (galoisCoordMap B.gal B.β).comp (Phi B) = AlgHom.id L _ := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply, Phi, aeval_X, map_sum, map_mul, galoisCoordMap, aeval_C,
      AlgHom.id_apply, Z_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ k : Fin d, (∑ τ : G, (algebraMap L (MvPolynomial (Fin d) L)) (Nx B j τ) *
        (C (Mx B τ k) * X k)) = (C (if j = k then (1 : L) else 0) : MvPolynomial (Fin d) L) * X k := by
      intro k
      rw [← NM B j k, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun τ _ => ?_)
      rw [MvPolynomial.algebraMap_eq, C_mul]; ring
    simp only [this]
    simp
  exact congrArg (fun f => f p) this

theorem phi_psi (B : FiniteGaloisBasis K L G d) (H : MvPolynomial G L) :
    Phi B (galoisCoordMap B.gal B.β H) = H := by
  have : (Phi B).comp (galoisCoordMap B.gal B.β) = AlgHom.id L _ := by
    apply MvPolynomial.algHom_ext
    intro σ
    simp only [AlgHom.comp_apply, Phi, aeval_X, map_sum, map_mul, galoisCoordMap, aeval_C,
      AlgHom.id_apply, Z_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ τ : G, (∑ j : Fin d, (algebraMap L (MvPolynomial G L)) (Mx B σ j) *
        (C (Nx B j τ) * X τ)) = (C (if σ = τ then (1 : L) else 0) : MvPolynomial G L) * X τ := by
      intro τ
      rw [← MN B σ τ, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [MvPolynomial.algebraMap_eq, C_mul]; ring
    simp only [this]
    simp
  exact congrArg (fun f => f H) this

theorem dZ (B : FiniteGaloisBasis K L G d) (σ : G) (j : Fin d) :
    pderiv j (galoisLinearForm B.gal B.β σ) = C (Mx B σ j) := by
  rw [Z_eq, map_sum]
  simp only [pderiv_C_mul, pderiv_X]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk; simp [Pi.single_apply, hk]
  · simp

theorem chain (B : FiniteGaloisBasis K L G d) (H : MvPolynomial G L) (j : Fin d) :
    pderiv j (galoisCoordMap B.gal B.β H) =
      ∑ σ, galoisCoordMap B.gal B.β (pderiv σ H) * C (Mx B σ j) := by
  induction H using MvPolynomial.induction_on with
  | C a => simp [galoisCoordMap]
  | add p q hp hq => simp [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    have psiX : galoisCoordMap B.gal B.β (X n) = galoisLinearForm B.gal B.β n := aeval_X _ _
    rw [map_mul, Derivation.leibniz, hp, psiX, dZ]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib,
      pderiv_X, psiX]
    have h1 : ∑ x, galoisCoordMap B.gal B.β p * galoisCoordMap B.gal B.β (Pi.single (M := fun _ : G => MvPolynomial G L) x 1 n) *
        C (Mx B x j) = galoisCoordMap B.gal B.β p * C (Mx B n j) := by
      rw [Finset.sum_eq_single n]
      · simp
      · intro b _ hb; simp [Pi.single_eq_of_ne (Ne.symm hb)]
      · simp
    rw [h1, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem Mx_one (B : FiniteGaloisBasis K L G d) (j : Fin d) : Mx B 1 j = B.β j :=
  B.gal.act_one _

theorem dF (B : FiniteGaloisBasis K L G d) (P : Fin d → MvPolynomial (Fin d) K) (j : Fin d) :
    pderiv j (polyLift B.β P) =
      ∑ i, C (B.β i) * MvPolynomial.map (algebraMap K L) (pderiv j (P i)) := by
  unfold polyLift
  simp [map_sum, pderiv_C_mul, pderiv_map]

theorem lin_poly (B : FiniteGaloisBasis K L G d) (A : Fin d → MvPolynomial (Fin d) K)
    (h : ∑ i, C (B.β i) * MvPolynomial.map (algebraMap K L) (A i) = 0) : ∀ i, A i = 0 := by
  intro i
  ext s
  have h2 := congrArg (coeff s) h
  simp only [coeff_sum, coeff_C_mul, coeff_map, coeff_zero] at h2
  rw [coeff_zero]
  refine B.β_linIndep (fun i => coeff s (A i)) ?_ i
  rw [← h2]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem cr_ident (B : FiniteGaloisBasis K L G d) (P : Fin d → MvPolynomial (Fin d) K)
    (j : Fin d) :
    ∑ i, C (B.β i) * MvPolynomial.map (algebraMap K L)
      (∑ k, C (B.mulMat j i k) * pderiv ⟨0, B.hd⟩ (P k)) =
    C (B.β j) * ∑ k, C (B.β k) * MvPolynomial.map (algebraMap K L) (pderiv ⟨0, B.hd⟩ (P k)) := by
  simp only [map_sum, map_mul, map_C, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [← mul_assoc, ← C_mul, B.mulMat_spec j k, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [C_mul]; ring

theorem AB (B : FiniteGaloisBasis K L G d) (P : Fin d → MvPolynomial (Fin d) K)
    (h : ∃! Q : Polynomial L,
      polyLift B.β P = Polynomial.aeval (galoisLinearForm B.gal B.β (1 : G)) Q) :
    ∃ D : MvPolynomial (Fin d) L,
      ∀ j : Fin d, pderiv j (polyLift B.β P) = C (B.β j) * D := by
  obtain ⟨Q, hQ, -⟩ := h
  refine ⟨Polynomial.aeval (galoisLinearForm B.gal B.β (1 : G)) (Polynomial.derivative Q),
    fun j => ?_⟩
  rw [hQ, Derivation.map_aeval, dZ, Mx_one, smul_eq_mul, mul_comm]

theorem BD (B : FiniteGaloisBasis K L G d) (P : Fin d → MvPolynomial (Fin d) K)
    (h : ∃ D : MvPolynomial (Fin d) L,
      ∀ j : Fin d, pderiv j (polyLift B.β P) = C (B.β j) * D) :
    ∃ H : MvPolynomial G L, galoisCoordMap B.gal B.β H = polyLift B.β P ∧
      ∀ σ : G, σ ≠ 1 → pderiv σ H = 0 := by
  obtain ⟨D, hD⟩ := h
  set H := Phi B (polyLift B.β P) with hHdef
  have hH : galoisCoordMap B.gal B.β H = polyLift B.β P := psi_phi B _
  refine ⟨H, hH, fun τ hτ => ?_⟩
  let v : G → MvPolynomial (Fin d) L := fun σ =>
    galoisCoordMap B.gal B.β (pderiv σ H) - if σ = 1 then D else 0
  have hv : ∀ j, ∑ σ, v σ * C (Mx B σ j) = 0 := by
    intro j
    have h1 := chain B H j
    rw [hH, hD j, ← Mx_one] at h1
    simp only [v, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    rw [← h1]; ring
  have hvτ : v τ = ∑ j, (∑ σ, v σ * C (Mx B σ j)) * C (Nx B j τ) := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← C_mul, ← Finset.mul_sum, ← map_sum, MN]
    simp
  simp only [hv, zero_mul, Finset.sum_const_zero] at hvτ
  have h2 : galoisCoordMap B.gal B.β (pderiv τ H) = 0 := by
    simpa [v, hτ] using hvτ
  rw [← phi_psi B (pderiv τ H), h2, map_zero]

theorem supp_one [CharZero L] (H : MvPolynomial G L) (hd : ∀ σ : G, σ ≠ 1 → pderiv σ H = 0)
    (t : G →₀ ℕ) (ht : t ∈ H.support) (σ : G) (hσ : σ ≠ 1) : t σ = 0 := by
  by_contra hne
  have hle : Finsupp.single σ 1 ≤ t := by
    rw [Finsupp.single_le_iff]; omega
  have hc := coeff_pderiv (i := σ) H (t - Finsupp.single σ 1)
  rw [hd σ hσ, coeff_zero, tsub_add_cancel_of_le hle] at hc
  have h3 : (((t - Finsupp.single σ 1 : G →₀ ℕ) σ : ℕ) : L) + 1 = (t σ : L) := by
    rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
    rw [Nat.cast_sub (by omega)]; simp
  rw [h3] at hc
  have h4 : coeff t H ≠ 0 := (mem_support_iff.1 ht)
  have h5 : (t σ : L) ≠ 0 := by exact_mod_cast hne
  exact (mul_ne_zero h4 h5) hc.symm

theorem DA [CharZero L] (B : FiniteGaloisBasis K L G d) (P : Fin d → MvPolynomial (Fin d) K)
    (h : ∃ H : MvPolynomial G L, galoisCoordMap B.gal B.β H = polyLift B.β P ∧
      ∀ σ : G, σ ≠ 1 → pderiv σ H = 0) :
    ∃! Q : Polynomial L,
      polyLift B.β P = Polynomial.aeval (galoisLinearForm B.gal B.β (1 : G)) Q := by
  obtain ⟨H, hH, hd⟩ := h
  let Q₀ : Polynomial L := ∑ t ∈ H.support, Polynomial.monomial (t 1) (coeff t H)
  have hQ₀ : Polynomial.aeval (X 1 : MvPolynomial G L) Q₀ = H := by
    conv_rhs => rw [← H.support_sum_monomial_coeff]
    simp only [Q₀, map_sum, Polynomial.aeval_monomial]
    refine Finset.sum_congr rfl (fun t ht => ?_)
    have : t = Finsupp.single 1 (t 1) := by
      ext σ
      by_cases hσ : σ = 1
      · subst hσ; simp
      · rw [Finsupp.single_eq_of_ne hσ, supp_one H hd t ht σ hσ]
    rw [show (monomial t (coeff t H) : MvPolynomial G L) =
      monomial (Finsupp.single 1 (t 1)) (coeff t H) from congrArg (fun s => monomial s (coeff t H)) this]
    rw [← C_mul_X_pow_eq_monomial, MvPolynomial.algebraMap_eq]
  have psiX : galoisCoordMap B.gal B.β (X 1) = galoisLinearForm B.gal B.β 1 := aeval_X _ _
  have inj : ∀ Q₁ Q₂ : Polynomial L, Polynomial.aeval (X 1 : MvPolynomial G L) Q₁ =
      Polynomial.aeval (X 1 : MvPolynomial G L) Q₂ → Q₁ = Q₂ := by
    intro Q₁ Q₂ e
    have := congrArg (MvPolynomial.aeval (fun _ : G => (Polynomial.X : Polynomial L))) e
    simpa [← Polynomial.aeval_algHom_apply] using this
  refine ⟨Q₀, ?_, fun Q hQ => ?_⟩
  · rw [← hH, ← hQ₀, ← Polynomial.aeval_algHom_apply, psiX]
  · apply inj
    rw [hQ₀]
    have := congrArg (Phi B) hQ
    rw [← Polynomial.aeval_algHom_apply, ← psiX, phi_psi, ← hH, phi_psi] at this
    exact this.symm

theorem BC (B : FiniteGaloisBasis K L G d) (P : Fin d → MvPolynomial (Fin d) K) :
    (∃ D : MvPolynomial (Fin d) L,
          ∀ j : Fin d, MvPolynomial.pderiv j (polyLift B.β P) = MvPolynomial.C (B.β j) * D) ↔
        (∀ j i : Fin d,
          MvPolynomial.pderiv j (P i) =
            ∑ k : Fin d, MvPolynomial.C (B.mulMat j i k) * MvPolynomial.pderiv ⟨0, B.hd⟩ (P k)) := by
  constructor
  · rintro ⟨D, hD⟩ j
    have h0 := hD ⟨0, B.hd⟩
    rw [B.β_zero, C_1, one_mul] at h0
    have hj := hD j
    rw [← h0, dF, dF, ← cr_ident] at hj
    have := lin_poly B (fun i => pderiv j (P i) -
      ∑ k, C (B.mulMat j i k) * pderiv ⟨0, B.hd⟩ (P k)) (by
        simp only [map_sub, mul_sub, Finset.sum_sub_distrib]
        rw [hj, sub_self])
    intro i
    exact sub_eq_zero.1 (this i)
  · intro h
    refine ⟨pderiv ⟨0, B.hd⟩ (polyLift B.β P), fun j => ?_⟩
    rw [dF, dF, ← cr_ident]
    simp only [h j]

theorem pillar3 [CharZero L] (B : FiniteGaloisBasis K L G d) (P : Fin d → MvPolynomial (Fin d) K) :
      ((∃! Q : Polynomial L,
          polyLift B.β P = Polynomial.aeval (galoisLinearForm B.gal B.β (1 : G)) Q) ↔
        (∃ D : MvPolynomial (Fin d) L,
          ∀ j : Fin d, MvPolynomial.pderiv j (polyLift B.β P) = MvPolynomial.C (B.β j) * D)) ∧
      ((∃ D : MvPolynomial (Fin d) L,
          ∀ j : Fin d, MvPolynomial.pderiv j (polyLift B.β P) = MvPolynomial.C (B.β j) * D) ↔
        (∀ j i : Fin d,
          MvPolynomial.pderiv j (P i) =
            ∑ k : Fin d, MvPolynomial.C (B.mulMat j i k) * MvPolynomial.pderiv ⟨0, B.hd⟩ (P k))) ∧
      ((∃ D : MvPolynomial (Fin d) L,
          ∀ j : Fin d, MvPolynomial.pderiv j (polyLift B.β P) = MvPolynomial.C (B.β j) * D) ↔
        (∃ H : MvPolynomial G L,
          galoisCoordMap B.gal B.β H = polyLift B.β P ∧
          ∀ σ : G, σ ≠ 1 → MvPolynomial.pderiv σ H = 0)) :=
  ⟨⟨AB B P, fun h => DA B P (BD B P h)⟩, BC B P, ⟨BD B P, fun h => AB B P (DA B P h)⟩⟩

end P3

end P3sec

noncomputable abbrev fpoly : Polynomial (ZMod 2) := Polynomial.X ^ 2 + Polynomial.X + 1

theorem fpoly_irr : Irreducible fpoly := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · have : fpoly.natDegree = 2 := by unfold fpoly; compute_degree!
    rw [this]; decide
  · intro x
    show ¬ (Polynomial.eval x (Polynomial.X ^ 2 + Polynomial.X + 1) = 0)
    rw [Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one]
    revert x; decide

instance factIrr : Fact (Irreducible fpoly) := ⟨fpoly_irr⟩

abbrev F4 := AdjoinRoot fpoly

noncomputable def om : F4 := AdjoinRoot.root fpoly

theorem two_eq : (2 : F4) = 0 := by
  have : (2 : F4) = algebraMap (ZMod 2) F4 2 := (map_ofNat (algebraMap (ZMod 2) F4) 2).symm
  rw [this]
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2, map_zero]

theorem om_sq : om ^ 2 = om + 1 := by
  have h := AdjoinRoot.eval₂_root fpoly
  simp only [fpoly, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_one] at h
  have h2 := two_eq
  unfold om
  linear_combination h - (AdjoinRoot.root fpoly + 1) * h2

theorem one_ne : (1 : F4) ≠ 0 := one_ne_zero

noncomputable def frobH : F4 →ₐ[ZMod 2] F4 :=
  AdjoinRoot.liftAlgHom fpoly (Algebra.ofId (ZMod 2) F4) (om ^ 2) (by
    simp only [fpoly, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_one]
    have := om_sq
    have h2 := two_eq
    linear_combination (om ^ 2 + om + 3 : F4) * this + (2 * om + 2 : F4) * h2)

theorem frobH_om : frobH om = om ^ 2 := by
  unfold frobH om; exact AdjoinRoot.liftAlgHom_root _ _ _ _

theorem frobH_invol (x : F4) : frobH (frobH x) = x := by
  have : frobH.comp frobH = AlgHom.id (ZMod 2) F4 := by
    apply AdjoinRoot.algHom_ext
    show frobH (frobH om) = om
    rw [frobH_om, map_pow, frobH_om]
    have := om_sq
    have h2 := two_eq
    linear_combination (om ^ 2 + om + 2 : F4) * this + (om + 1 : F4) * h2
  exact congrArg (fun f => f x) this


noncomputable def frob : F4 ≃ₐ[ZMod 2] F4 :=
  AlgEquiv.ofAlgHom frobH frobH (AlgHom.ext frobH_invol) (AlgHom.ext frobH_invol)

theorem frob_apply (x : F4) : frob x = frobH x := rfl

abbrev G2 := Multiplicative (ZMod 2)

noncomputable def act2 (g : G2) : F4 ≃ₐ[ZMod 2] F4 :=
  if Multiplicative.toAdd g = 0 then AlgEquiv.refl else frob

theorem g2_cases (g : G2) : g = 1 ∨ g = Multiplicative.ofAdd 1 := by revert g; decide

theorem act2_one (l : F4) : act2 1 l = l := by simp [act2]

theorem act2_gen (l : F4) : act2 (Multiplicative.ofAdd 1) l = frobH l := by
  simp [act2, frob_apply]

theorem gen_sq : (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1 = (1 : G2) := by
  decide

noncomputable def gal2 : GaloisAction (ZMod 2) F4 G2 where
  act := act2
  act_one := act2_one
  act_mul := by
    intro σ τ l
    rcases g2_cases σ with rfl | rfl <;> rcases g2_cases τ with rfl | rfl
    · simp [act2_one]
    · simp [act2_one]
    · simp [act2_one]
    · rw [gen_sq, act2_one, act2_gen, act2_gen, frobH_invol]

noncomputable def β2 : Fin 2 → F4 := ![1, om]

theorem om_ne : ∀ c : Fin 2 → ZMod 2,
    (∑ i : Fin 2, algebraMap (ZMod 2) F4 (c i) * β2 i) = 0 → ∀ i, c i = 0 := by
  intro c h
  have hz : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  simp only [Fin.sum_univ_two, β2, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_one] at h
  have sq := om_sq
  have h2 := two_eq
  have h1 : (1 : F4) ≠ 0 := one_ne_zero
  have key : c 0 = 0 ∧ c 1 = 0 := by
    rcases hz (c 0) with h0 | h0 <;> rcases hz (c 1) with h1' | h1' <;> rw [h0, h1'] at h <;>
      simp only [map_zero, map_one, zero_mul, one_mul, zero_add, add_zero] at h
    · exact ⟨h0, h1'⟩
    · exfalso; apply h1; rw [h] at sq; linear_combination -sq
    · exact absurd h h1
    · exfalso; apply h1; linear_combination (2 - om) * h + sq
  intro i
  fin_cases i
  · exact key.1
  · exact key.2

def mm2 : Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod 2) := ![!![1, 0; 0, 1], !![0, 1; 1, 1]]

theorem mm2_spec : ∀ j k : Fin 2,
    β2 j * β2 k = ∑ i : Fin 2, algebraMap (ZMod 2) F4 (mm2 j i k) * β2 i := by
  have sq := om_sq
  intro j k
  fin_cases j <;> fin_cases k <;> simp [β2, mm2, Fin.sum_univ_two]
  linear_combination sq


def e2 : G2 ≃ Fin 2 := Multiplicative.toAdd

theorem det_unit :
    IsUnit (((Matrix.of fun (σ : G2) (j : Fin 2) => gal2.act σ (β2 j)).submatrix id e2).det) := by
  let A' : Matrix (Fin 2) (Fin 2) F4 := fun a j => gal2.act (e2.symm a) (β2 j)
  have hA : (Matrix.of fun (σ : G2) (j : Fin 2) => gal2.act σ (β2 j)).submatrix id e2 =
      A'.submatrix e2 e2 := by
    ext σ τ
    show gal2.act σ (β2 (e2 τ)) = gal2.act (e2.symm (e2 σ)) (β2 (e2 τ))
    rw [Equiv.symm_apply_apply]
  rw [hA, Matrix.det_submatrix_equiv_self, Matrix.det_fin_two]
  have e0 : e2.symm 0 = (1 : G2) := rfl
  have e1 : e2.symm 1 = Multiplicative.ofAdd (1 : ZMod 2) := rfl
  simp only [A', e0, e1]
  show IsUnit (act2 1 (β2 0) * act2 (Multiplicative.ofAdd 1) (β2 1) -
    act2 1 (β2 1) * act2 (Multiplicative.ofAdd 1) (β2 0))
  rw [act2_one, act2_one, act2_gen, act2_gen]
  simp only [β2, Matrix.cons_val_zero, Matrix.cons_val_one, map_one, frobH_om]
  have sq := om_sq
  have : (1 : F4) * om ^ 2 - om * 1 = 1 := by linear_combination sq
  rw [this]; exact isUnit_one

noncomputable def B4 : FiniteGaloisBasis (ZMod 2) F4 G2 2 where
  gal := gal2
  β := β2
  hd := by norm_num
  β_zero := rfl
  β_linIndep := om_ne
  mulMat := mm2
  mulMat_spec := mm2_spec
  idxEquiv := e2
  charMat_unit := det_unit

noncomputable def P4 : Fin 2 → MvPolynomial (Fin 2) (ZMod 2) := fun i => MvPolynomial.X i ^ 2

theorem pd0 (j i : Fin 2) : MvPolynomial.pderiv j (P4 i) = 0 := by
  unfold P4
  rw [pow_two, Derivation.leibniz]
  simp only [smul_eq_mul]
  exact CharTwo.add_self_eq_zero _

theorem noQ : ¬ ∃ Q : Polynomial F4,
    polyLift B4.β P4 = Polynomial.aeval (galoisLinearForm B4.gal B4.β (1 : G2)) Q := by
  rintro ⟨Q, hQ⟩
  have hZ : galoisLinearForm B4.gal B4.β (1 : G2) =
      MvPolynomial.X 0 + MvPolynomial.C om * MvPolynomial.X 1 := by
    simp only [galoisLinearForm, Fin.sum_univ_two, B4, gal2, act2_one]
    simp [β2]
  have hF : polyLift B4.β P4 =
      MvPolynomial.X 0 ^ 2 + MvPolynomial.C om * MvPolynomial.X 1 ^ 2 := by
    simp only [polyLift, Fin.sum_univ_two, B4, P4]
    simp [β2]
  rw [hZ, hF] at hQ
  let ev0 : MvPolynomial (Fin 2) F4 →ₐ[F4] Polynomial F4 :=
    MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then Polynomial.X else 0)
  let ev1 : MvPolynomial (Fin 2) F4 →ₐ[F4] Polynomial F4 :=
    MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then 0 else Polynomial.X)
  have h0 := congrArg ev0 hQ
  rw [← Polynomial.aeval_algHom_apply] at h0
  simp [ev0] at h0
  have h1 := congrArg ev1 hQ
  rw [← Polynomial.aeval_algHom_apply, ← h0] at h1
  simp [ev1] at h1
  have h2 := congrArg (fun p => Polynomial.coeff p 2) h1
  rw [mul_pow, ← Polynomial.C_pow, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow,
    if_pos rfl, if_pos rfl] at h2
  have sq := om_sq
  exact one_ne_zero (α := F4) (by linear_combination -h2 - sq)

end OMA.X472288

theorem OMA.solution : type_of% @OMA.S_mo_472288.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K L G _ _ _ _ gal Y R
    exact OMA.X472288.pillar1 gal Y R
  · intro K L G _ _ _ _ gal Y₁ Y₂ F hF
    exact ⟨OMA.X472288.pillar2a gal Y₁ Y₂ F hF,
      fun hne g₁ g₂ h => OMA.X472288.pillar2b gal Y₁ Y₂ hne g₁ g₂ h⟩
  · intro K L G d _ _ _ _ _ _ _ B P
    exact OMA.X472288.pillar3 B P
  · refine ⟨ZMod 2, OMA.X472288.F4, OMA.X472288.G2, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, OMA.X472288.B4, OMA.X472288.P4, by decide,
      fun j i => by simp [OMA.X472288.pd0], OMA.X472288.noQ⟩
