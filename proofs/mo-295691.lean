import OMAStatements.S_mo_295691
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole

open Polynomial OMA.S_mo_295691

namespace OMA_Helpers

section LinearAlgebraHelpers

variable {k : Type} [Field k]

/-- Basis-independence of `localLFactor`. -/
private lemma localLFactor_eq_of_basis {U ι : Type} [AddCommGroup U] [Module k U]
    [FiniteDimensional k U] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι k U) (f : ℕ) (A : U →ₗ[k] U) :
    localLFactor U f A =
      (1 - (X ^ f : Polynomial k) • (LinearMap.toMatrix b b A).map C).det := by
  unfold localLFactor
  let b0 := Module.finBasis k U
  let P : Matrix (Fin (Module.finrank k U)) ι (Polynomial k) := (b0.toMatrix b).map C
  let Q : Matrix ι (Fin (Module.finrank k U)) (Polynomial k) := (b.toMatrix b0).map C
  have hPQ : P * Q = 1 := by
    rw [← Matrix.map_mul, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.map_one C (map_zero C) (map_one C)]
  have hQP : Q * P = 1 := by
    rw [← Matrix.map_mul, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.map_one C (map_zero C) (map_one C)]
  have hconj : (LinearMap.toMatrix b0 b0 A).map C = P * (LinearMap.toMatrix b b A).map C * Q := by
    have hmat : LinearMap.toMatrix b0 b0 A = b0.toMatrix b * LinearMap.toMatrix b b A * b.toMatrix b0 := by
      have h1 : b0.toMatrix b = LinearMap.toMatrix b b0 LinearMap.id :=
        (LinearMap.toMatrix_id_eq_basis_toMatrix b b0).symm
      have h2 : b.toMatrix b0 = LinearMap.toMatrix b0 b LinearMap.id :=
        (LinearMap.toMatrix_id_eq_basis_toMatrix b0 b).symm
      rw [h1, h2, ← LinearMap.toMatrix_comp b b b0, ← LinearMap.toMatrix_comp b0 b b0]
      simp
    rw [hmat, Matrix.map_mul, Matrix.map_mul]
  have hconj_poly :
      (1 - (X ^ f : Polynomial k) • (LinearMap.toMatrix b0 b0 A).map C) =
      P * (1 - (X ^ f : Polynomial k) • (LinearMap.toMatrix b b A).map C) * Q := by
    rw [hconj, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hPQ,
      Matrix.mul_smul, Matrix.smul_mul]
  rw [hconj_poly]
  have hcard : Fintype.card (Fin (Module.finrank k U)) = Fintype.card ι := by
    rw [Fintype.card_fin, ← Module.finrank_eq_card_basis b]
  let e : Fin (Module.finrank k U) ≃ ι := Fintype.equivOfCardEq hcard
  let P' : Matrix ι ι (Polynomial k) := P.submatrix e.symm id
  let Q' : Matrix ι ι (Polynomial k) := Q.submatrix id e.symm
  have hQP' : Q' * P' = Q * P := by
    apply Matrix.ext; intro i j
    simp only [P', Q', Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
    exact Equiv.sum_comp e.symm (fun x => Q i x * P x j)
  have hmid : (P * (1 - (X ^ f : Polynomial k) • (LinearMap.toMatrix b b A).map C) * Q).submatrix e.symm e.symm =
      P' * (1 - (X ^ f : Polynomial k) • (LinearMap.toMatrix b b A).map C) * Q' := by
    apply Matrix.ext; intro i j; simp [P', Q', Matrix.mul_apply]
  rw [← Matrix.det_reindex_self e, Matrix.reindex_apply, hmid, Matrix.det_mul, Matrix.det_mul]
  calc P'.det * (1 - (X ^ f : Polynomial k) • (LinearMap.toMatrix b b A).map C).det * Q'.det
      = (1 - (X ^ f : Polynomial k) • (LinearMap.toMatrix b b A).map C).det * (Q'.det * P'.det) := by ring
    _ = (1 - (X ^ f : Polynomial k) • (LinearMap.toMatrix b b A).map C).det * (Q' * P').det := by
        rw [Matrix.det_mul]
    _ = (1 - (X ^ f : Polynomial k) • (LinearMap.toMatrix b b A).map C).det := by
        rw [hQP', hQP, Matrix.det_one, mul_one]

/-- Linear-equivalence invariance of `localLFactor`. -/
private lemma localLFactor_conj {U W : Type} [AddCommGroup U] [Module k U] [FiniteDimensional k U]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (e : U ≃ₗ[k] W) (f : ℕ) (A : U →ₗ[k] U) (B : W →ₗ[k] W)
    (hAB : ∀ u, e (A u) = B (e u)) :
    localLFactor U f A = localLFactor W f B := by
  let b := Module.finBasis k U
  let bW := b.map e
  rw [localLFactor_eq_of_basis b, localLFactor_eq_of_basis bW]
  congr 1
  apply Matrix.ext
  intro i j
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply]
  congr 2
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
  simp only [bW, Module.Basis.map_apply, Module.Basis.map_repr, LinearEquiv.trans_apply,
    ← hAB, LinearEquiv.symm_apply_apply]

/-- Block cyclic shift matrix on `Fin f × ι` associated to `M : Matrix ι ι k`. -/
private def shiftMat {ι : Type} [DecidableEq ι] (f : ℕ) (M : Matrix ι ι k) :
    Matrix (Fin f × ι) (Fin f × ι) k :=
  fun p q =>
    if p.1.1 = 0 ∧ q.1.1 + 1 = f then M p.2 q.2
    else if p.1.1 = q.1.1 + 1 ∧ p.2 = q.2 then 1
    else 0

/-- Key block companion matrix determinant identity:
`det(1 - X · shiftMat f M) = det(1 - X^f · M)` for `f ≥ 1`. -/
private lemma det_one_sub_X_shiftMat {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : ℕ) (hf : 0 < f) (M : Matrix ι ι k) :
    (1 - (X : Polynomial k) • (shiftMat f M).map C).det =
      (1 - (X ^ f : Polynomial k) • M.map C).det := by
  let E : Matrix (Fin f × ι) (Fin f × ι) (Polynomial k) :=
    fun p q => if q.1.1 ≤ p.1.1 ∧ p.2 = q.2 then X ^ (p.1.1 - q.1.1) else 0
  have hE_tri : E.BlockTriangular (fun p : Fin f × ι => OrderDual.toDual p.1) := by
    intro p q hpq
    have hlt : p.1.1 < q.1.1 := hpq
    simp only [E]
    rw [if_neg (fun h => not_le.mpr hlt h.1)]
  have hE_det : E.det = 1 := by
    rw [hE_tri.det_fintype]
    apply Finset.prod_eq_one
    intro r _
    have hblk : Matrix.toSquareBlock E (fun p : Fin f × ι => OrderDual.toDual p.1) r = 1 := by
      apply Matrix.ext
      intro ⟨p, hp⟩ ⟨q, hq⟩
      have hpq : p.1 = q.1 := by
        have h1 : OrderDual.toDual p.1 = r := hp
        have h2 : OrderDual.toDual q.1 = r := hq
        exact OrderDual.ofDual.injective (h1.trans h2.symm)
      have h1 : (Matrix.toSquareBlock E (fun p : Fin f × ι => OrderDual.toDual p.1) r) ⟨p, hp⟩ ⟨q, hq⟩ = E p q := rfl
      have h2 : (1 : Matrix {x : Fin f × ι // OrderDual.toDual x.1 = r}
          {x : Fin f × ι // OrderDual.toDual x.1 = r} (Polynomial k)) ⟨p, hp⟩ ⟨q, hq⟩ =
          if p = q then 1 else 0 := by
        simp [Matrix.one_apply]
      rw [h1, h2]
      dsimp only [E]
      rw [hpq]
      by_cases h2' : p.2 = q.2
      · have hpeq : p = q := Prod.ext hpq h2'
        simp [h2', hpeq]
      · have hpne : p ≠ q := fun h => h2' (congrArg Prod.snd h)
        simp [h2', hpne]
    rw [hblk, Matrix.det_one]
  let B : Matrix (Fin f × ι) (Fin f × ι) (Polynomial k) :=
    1 - (X : Polynomial k) • (shiftMat f M).map C
  let N : Matrix (Fin f × ι) (Fin f × ι) (Polynomial k) := E * B
  have hN_entry : ∀ p q : Fin f × ι,
      N p q =
        (if p = q then 1 else 0) -
          if q.1.1 + 1 = f then X ^ (p.1.1 + 1) * C (M p.2 q.2) else 0 := by
    intro p q
    simp only [N, Matrix.mul_apply, B, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      Matrix.map_apply, smul_eq_mul, mul_sub]
    have hsum1 : ∑ r : Fin f × ι, E p r * (if r = q then (1 : Polynomial k) else 0) = E p q := by
      rw [Finset.sum_eq_single q]
      · simp
      · intro r _ hrq; simp [hrq]
      · intro h; exact (h (Finset.mem_univ q)).elim
    rw [hsum1]
    have hsum2 : ∑ r : Fin f × ι, E p r * (X * C (shiftMat f M r q)) =
        (if q.1.1 + 1 = f then X ^ (p.1.1 + 1) * C (M p.2 q.2) else 0) +
        (if q.1.1 < p.1.1 ∧ p.2 = q.2 then X ^ (p.1.1 - q.1.1) else 0) := by
      by_cases hqf : q.1.1 + 1 = f
      · simp only [hqf, ↓reduceIte]
        have hnotlt : ¬ q.1.1 < p.1.1 := by have := p.1.2; omega
        simp only [hnotlt, false_and, ↓reduceIte, add_zero]
        let r0 : Fin f × ι := (⟨0, hf⟩, p.2)
        rw [Finset.sum_eq_single r0]
        · have h0le : (0 : ℕ) ≤ p.1.1 := Nat.zero_le _
          simp only [r0, E, shiftMat, hqf, h0le, and_self, ↓reduceIte, Nat.sub_zero]
          rw [pow_succ']
          ring
        · intro r _ hr
          by_cases h1 : r.1.1 = 0 ∧ r.2 = p.2
          · exfalso; apply hr; ext
            · exact h1.1
            · exact h1.2
          · by_cases h2 : r.1.1 = 0
            · have hne : p.2 ≠ r.2 := fun h => h1 ⟨h2, h.symm⟩
              simp [E, hne]
            · have hrne : r.1.1 ≠ f := ne_of_lt r.1.2
              simp [shiftMat, h2, hqf, hrne]
        · intro h; exact (h (Finset.mem_univ r0)).elim
      · simp only [hqf, ↓reduceIte, zero_add]
        have hqsucc : q.1.1 + 1 < f := by have := q.1.2; omega
        let r1 : Fin f × ι := (⟨q.1.1 + 1, hqsucc⟩, q.2)
        rw [Finset.sum_eq_single r1]
        · simp only [r1, E, shiftMat, hqf, and_false, ↓reduceIte, true_and]
          by_cases hcond : q.1.1 < p.1.1 ∧ p.2 = q.2
          · have hle : q.1.1 + 1 ≤ p.1.1 := hcond.1
            rw [if_pos ⟨hle, hcond.2⟩, if_pos hcond, map_one, mul_one, ← pow_succ,
              show p.1.1 - (q.1.1 + 1) + 1 = p.1.1 - q.1.1 by omega]
          · have hnot : ¬ (q.1.1 + 1 ≤ p.1.1 ∧ p.2 = q.2) := by
              intro ⟨h1, h2⟩; exact hcond ⟨by omega, h2⟩
            rw [if_neg hnot, if_neg hcond, zero_mul]
        · intro r _ hr
          by_cases h1 : r.1.1 = q.1.1 + 1 ∧ r.2 = q.2
          · exfalso; apply hr; ext
            · exact h1.1
            · exact h1.2
          · simp [shiftMat, hqf, h1]
        · intro h; exact (h (Finset.mem_univ r1)).elim
    rw [hsum2]
    by_cases hpq : p = q
    · subst hpq
      simp only [E, le_refl, and_self, ↓reduceIte, Nat.sub_self, pow_zero, lt_irrefl, false_and,
        add_zero]
    · simp only [hpq, ↓reduceIte]
      by_cases hqf : q.1.1 + 1 = f
      · have hnotle : ¬ q.1.1 ≤ p.1.1 ∨ p.2 ≠ q.2 := by
          by_cases h1 : p.1 = q.1
          · right; intro h2; exact hpq (Prod.ext h1 h2)
          · left; have := p.1.2; intro hle; apply h1; ext; omega
        have hE0 : E p q = 0 := by
          simp only [E]
          rcases hnotle with h1 | h2
          · rw [if_neg (fun h => h1 h.1)]
          · rw [if_neg (fun h => h2 h.2)]
        have hnotlt : ¬ q.1.1 < p.1.1 := by have := p.1.2; omega
        simp [hE0, hqf, hnotlt]
      · simp only [hqf, ↓reduceIte, zero_add, sub_zero]
        by_cases h2 : p.2 = q.2
        · have hne1 : p.1.1 ≠ q.1.1 := fun h => hpq (Prod.ext (Fin.ext h) h2)
          by_cases hlt : q.1.1 < p.1.1
          · have hle : q.1.1 ≤ p.1.1 := le_of_lt hlt
            dsimp only [E]
            rw [if_pos ⟨hle, h2⟩, if_pos ⟨hlt, h2⟩, sub_self]
          · have hnotle : ¬ q.1.1 ≤ p.1.1 := by omega
            dsimp only [E]
            rw [if_neg (fun h => hnotle h.1), if_neg (fun h => hlt h.1), sub_self]
        · dsimp only [E]
          rw [if_neg (fun h => h2 h.2), if_neg (fun h => h2 h.2), sub_self]
  have hN_tri : N.BlockTriangular Prod.fst := by
    intro p q hpq
    have hlt : q.1.1 < p.1.1 := hpq
    have hqf : ¬ (q.1.1 + 1 = f) := by have := p.1.2; omega
    have hne : p ≠ q := fun h => ne_of_gt hlt (congrArg (fun x : Fin f × ι => x.1.1) h)
    rw [hN_entry, if_neg hne, if_neg hqf, sub_zero]
  have hN_det : N.det = (1 - (X ^ f : Polynomial k) • M.map C).det := by
    rw [hN_tri.det_fintype]
    let rlast : Fin f := ⟨f - 1, Nat.sub_lt hf Nat.one_pos⟩
    rw [Finset.prod_eq_single rlast]
    · let e : {p : Fin f × ι // p.1 = rlast} ≃ ι :=
        { toFun := fun p => p.1.2
          invFun := fun a => ⟨(rlast, a), rfl⟩
          left_inv := fun ⟨⟨r, a⟩, hr⟩ => Subtype.ext (Prod.ext hr.symm rfl)
          right_inv := fun _ => rfl }
      rw [← Matrix.det_reindex_self e]
      congr 1
      apply Matrix.ext
      intro a b
      change N (rlast, a) (rlast, b) = (if a = b then 1 else 0) - X ^ f * C (M a b)
      rw [hN_entry]
      have hlast : rlast.1 + 1 = f := Nat.sub_add_cancel hf
      rw [if_pos hlast, hlast]
      by_cases hab : a = b <;> simp [hab]
    · intro r _ hr
      have hrf : r.1 + 1 ≠ f := by
        intro h
        apply hr
        apply Fin.ext
        change r.1 = f - 1
        omega
      have hblk : Matrix.toSquareBlock N Prod.fst r = 1 := by
        apply Matrix.ext
        intro ⟨p, hp⟩ ⟨q, hq⟩
        have hqf : q.1.1 + 1 ≠ f := by rw [hq]; exact hrf
        have h1 : (Matrix.toSquareBlock N Prod.fst r) ⟨p, hp⟩ ⟨q, hq⟩ = N p q := rfl
        have h2 : (1 : Matrix {x : Fin f × ι // x.1 = r}
            {x : Fin f × ι // x.1 = r} (Polynomial k)) ⟨p, hp⟩ ⟨q, hq⟩ =
            if p = q then 1 else 0 := by
          simp [Matrix.one_apply]
        rw [h1, h2, hN_entry, if_neg hqf, sub_zero]
      rw [hblk, Matrix.det_one]
    · intro h; exact (h (Finset.mem_univ rlast)).elim
  calc
    (1 - (X : Polynomial k) • (shiftMat f M).map C).det
        = E.det * B.det := by rw [hE_det, one_mul]
    _ = N.det := (Matrix.det_mul E B).symm
    _ = (1 - (X ^ f : Polynomial k) • M.map C).det := hN_det

/-- Cyclic shift operator on `Fin f → U` associated to `A : U →ₗ[k] U` (`f ≥ 1`). -/
private def cyclicShiftLin {U : Type} [AddCommGroup U] [Module k U]
    (f : ℕ) (hf : 0 < f) (A : U →ₗ[k] U) : (Fin f → U) →ₗ[k] (Fin f → U) where
  toFun u r :=
    if h0 : r.1 = 0 then A (u ⟨f - 1, Nat.sub_lt hf Nat.one_pos⟩)
    else u ⟨r.1 - 1, by omega⟩
  map_add' u v := by
    funext r; by_cases h0 : r.1 = 0 <;> simp [h0]
  map_smul' c u := by
    funext r; by_cases h0 : r.1 = 0 <;> simp [h0]

private lemma localLFactor_cyclicShift {U : Type} [AddCommGroup U] [Module k U]
    [FiniteDimensional k U] (f : ℕ) (hf : 0 < f) (A : U →ₗ[k] U) :
    localLFactor (Fin f → U) 1 (cyclicShiftLin f hf A) = localLFactor U f A := by
  let bU := Module.finBasis k U
  let bF : Module.Basis (Fin f × Fin (Module.finrank k U)) k (Fin f → U) :=
    (Pi.basis (fun _ : Fin f => bU)).reindex (Equiv.sigmaEquivProd _ _)
  rw [localLFactor_eq_of_basis bF, localLFactor_eq_of_basis bU, pow_one]
  have hmat : LinearMap.toMatrix bF bF (cyclicShiftLin f hf A) =
      shiftMat f (LinearMap.toMatrix bU bU A) := by
    apply Matrix.ext
    intro ⟨r, a⟩ ⟨s, b⟩
    rw [LinearMap.toMatrix_apply, shiftMat]
    have hrepr : ∀ (u : Fin f → U), bF.repr u (r, a) = bU.repr (u r) a := by
      intro u
      simp [bF, Module.Basis.repr_reindex_apply, Pi.basis_repr]
    rw [hrepr]
    simp only [bF, Module.Basis.reindex_apply, Equiv.sigmaEquivProd_symm_apply,
      Pi.basis_apply, cyclicShiftLin, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hr0 : r.1 = 0
    · rw [dif_pos hr0]
      simp only [hr0, true_and]
      by_cases hsf : s.1 + 1 = f
      · have hs : s = ⟨f - 1, Nat.sub_lt hf Nat.one_pos⟩ := by apply Fin.ext; dsimp; omega
        rw [if_pos hsf, hs, Pi.single_eq_same, LinearMap.toMatrix_apply]
      · have hs : (⟨f - 1, Nat.sub_lt hf Nat.one_pos⟩ : Fin f) ≠ s := by
          intro h; apply hsf; have := congrArg Fin.val h; dsimp at this; omega
        rw [if_neg hsf, Pi.single_eq_of_ne hs, map_zero, map_zero, Finsupp.zero_apply]
        have hne0 : ¬ (0 = s.1 + 1 ∧ a = b) := fun h => by omega
        rw [if_neg hne0]
    · rw [dif_neg hr0]
      simp only [hr0, false_and, ↓reduceIte]
      by_cases hrs : r.1 = s.1 + 1
      · have hs : (⟨r.1 - 1, by omega⟩ : Fin f) = s := by apply Fin.ext; dsimp; omega
        rw [hs, Pi.single_eq_same, Module.Basis.repr_self, Finsupp.single_apply]
        by_cases hab : a = b <;> simp [hrs, hab, eq_comm]
      · have hs : (⟨r.1 - 1, by omega⟩ : Fin f) ≠ s := by
          intro h; apply hrs; have := congrArg Fin.val h; dsimp at this; omega
        rw [Pi.single_eq_of_ne hs, map_zero, Finsupp.zero_apply]
        simp [hrs]
  rw [hmat]
  exact det_one_sub_X_shiftMat f hf (LinearMap.toMatrix bU bU A)

/-- Determinant of a block-diagonal operator on a finite product of vector spaces. -/
private lemma localLFactor_pi_diag {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (U : Ω → Type) [∀ o, AddCommGroup (U o)] [∀ o, Module k (U o)] [∀ o, FiniteDimensional k (U o)]
    (A : ∀ o, U o →ₗ[k] U o) :
    localLFactor (∀ o, U o) 1
      ({ toFun := fun u o => A o (u o)
         map_add' := fun u v => by funext o; simp
         map_smul' := fun c u => by funext o; simp } : (∀ o, U o) →ₗ[k] (∀ o, U o)) =
    ∏ o : Ω, localLFactor (U o) 1 (A o) := by
  let b : ∀ o, Module.Basis (Fin (Module.finrank k (U o))) k (U o) := fun o => Module.finBasis k (U o)
  let bPi : Module.Basis ((o : Ω) × Fin (Module.finrank k (U o))) k (∀ o, U o) := Pi.basis b
  rw [localLFactor_eq_of_basis bPi]
  let eΩ : Ω ≃ Fin (Fintype.card Ω) := Fintype.equivFin Ω
  let M : Matrix ((o : Ω) × Fin (Module.finrank k (U o))) ((o : Ω) × Fin (Module.finrank k (U o))) (Polynomial k) :=
    1 - (X ^ 1 : Polynomial k) • (LinearMap.toMatrix bPi bPi
      ({ toFun := fun u o => A o (u o)
         map_add' := fun u v => by funext o; simp
         map_smul' := fun c u => by funext o; simp } : (∀ o, U o) →ₗ[k] (∀ o, U o))).map C
  have hM_tri : M.BlockTriangular (fun p => eΩ p.1) := by
    intro p q hpq
    have hne : p.1 ≠ q.1 := fun h => ne_of_gt hpq (congrArg eΩ h)
    have hne_pq : p ≠ q := fun h => hne (congrArg Sigma.fst h)
    simp only [M, Matrix.sub_apply, Matrix.one_apply, if_neg hne_pq, Matrix.smul_apply,
      Matrix.map_apply, LinearMap.toMatrix_apply, bPi, Pi.basis_apply, Pi.basis_repr,
      LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_of_ne hne, map_zero, Finsupp.zero_apply,
      zero_sub, smul_eq_mul, mul_zero, neg_zero]
  change M.det = _
  rw [hM_tri.det_fintype]
  rw [← Equiv.prod_comp eΩ]
  apply Finset.prod_congr rfl
  intro o _
  rw [localLFactor_eq_of_basis (b o)]
  let eqv : {p : (o' : Ω) × Fin (Module.finrank k (U o')) // eΩ p.1 = eΩ o} ≃ Fin (Module.finrank k (U o)) :=
    { toFun := fun ⟨⟨o', i⟩, h⟩ => cast (by have ho : o' = o := eΩ.injective h; rw [ho]) i
      invFun := fun i => ⟨⟨o, i⟩, rfl⟩
      left_inv := fun ⟨⟨o', i⟩, h⟩ => by
        have ho : o' = o := eΩ.injective h
        subst ho; rfl
      right_inv := fun _ => rfl }
  rw [← Matrix.det_reindex_self eqv]
  congr 1
  apply Matrix.ext
  intro i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.toSquareBlock_def,
    Matrix.of_apply, eqv, Equiv.coe_fn_symm_mk, M, Matrix.sub_apply, Matrix.one_apply,
    Sigma.mk.injEq, heq_eq_eq, true_and, Matrix.smul_apply, Matrix.map_apply,
    LinearMap.toMatrix_apply, bPi, Pi.basis_apply, Pi.basis_repr, LinearMap.coe_mk,
    AddHom.coe_mk, Pi.single_eq_same]

end LinearAlgebraHelpers

section MackeyHelpers

variable {G : Type} [Group G]

private lemma F_zpow_norm (I : Subgroup G) (F : G)
    (hnorm : ∀ x : G, F * x * F⁻¹ ∈ I ↔ x ∈ I) (m : ℤ) (y : G) :
    F ^ m * y * (F ^ m)⁻¹ ∈ I ↔ y ∈ I := by
  induction m using Int.induction_on generalizing y with
  | zero => simp
  | succ n ih =>
      rw [zpow_add_one, mul_inv_rev]
      have h1 : F ^ (n : ℤ) * (F * y * F⁻¹) * (F ^ (n : ℤ))⁻¹ ∈ I ↔ F * y * F⁻¹ ∈ I := ih _
      simpa [mul_assoc] using h1.trans (hnorm y)
  | pred n ih =>
      rw [zpow_sub_one, mul_inv_rev]
      have h1 : F ^ (-(n : ℤ)) * (F⁻¹ * y * F) * (F ^ (-(n : ℤ)))⁻¹ ∈ I ↔ F⁻¹ * y * F ∈ I := ih _
      have h2 : F⁻¹ * y * F ∈ I ↔ y ∈ I := by
        have := (hnorm (F⁻¹ * y * F)).symm
        simpa [mul_assoc] using this
      simpa [mul_assoc] using h1.trans h2

private lemma F_pow_norm (I : Subgroup G) (F : G)
    (hnorm : ∀ x : G, F * x * F⁻¹ ∈ I ↔ x ∈ I) (n : ℕ) (y : G) :
    F ^ n * y * (F ^ n)⁻¹ ∈ I ↔ y ∈ I := by
  simpa using F_zpow_norm I F hnorm (n : ℤ) y

private lemma mem_D_eq_mul_zpow (I : Subgroup G) (F : G)
    (hnorm : ∀ x : G, F * x * F⁻¹ ∈ I ↔ x ∈ I) {d : G}
    (hd : d ∈ Subgroup.closure ((I : Set G) ∪ {F})) :
    ∃ (x : G) (_ : x ∈ I) (m : ℤ), d = x * F ^ m := by
  refine Subgroup.closure_induction (p := fun d _ => ∃ (x : G) (_ : x ∈ I) (m : ℤ), d = x * F ^ m)
    ?_ ?_ ?_ ?_ hd
  · rintro y (hyI | rfl)
    · exact ⟨y, hyI, 0, by simp⟩
    · exact ⟨1, I.one_mem, 1, by simp⟩
  · exact ⟨1, I.one_mem, 0, by simp⟩
  · rintro _ _ _ _ ⟨x₁, hx₁, m₁, rfl⟩ ⟨x₂, hx₂, m₂, rfl⟩
    have hx₂' : F ^ m₁ * x₂ * (F ^ m₁)⁻¹ ∈ I := (F_zpow_norm I F hnorm m₁ x₂).mpr hx₂
    refine ⟨x₁ * (F ^ m₁ * x₂ * (F ^ m₁)⁻¹), I.mul_mem hx₁ hx₂', m₁ + m₂, ?_⟩
    rw [zpow_add]; group
  · rintro _ _ ⟨x, hx, m, rfl⟩
    have hx' : F ^ (-m) * x⁻¹ * (F ^ (-m))⁻¹ ∈ I :=
      (F_zpow_norm I F hnorm (-m) x⁻¹).mpr (I.inv_mem hx)
    refine ⟨F ^ (-m) * x⁻¹ * (F ^ (-m))⁻¹, hx', -m, ?_⟩
    rw [mul_inv_rev, zpow_neg]; group

private lemma exists_pos_return (H : Subgroup G) [Fintype (G ⧸ H)] (I : Subgroup G) (F : G) (g : G) :
    ∃ f : ℕ, 0 < f ∧ ∃ x ∈ I, g⁻¹ * x⁻¹ * F ^ f * g ∈ H := by
  obtain ⟨a, b, hne, hab⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => ((F ^ n * g : G) : G ⧸ H))
  wlog hlt : a < b generalizing a b
  · exact this b a hne.symm hab.symm (by omega)
  refine ⟨b - a, by omega, 1, I.one_mem, ?_⟩
  have hq : (F ^ a * g : G)⁻¹ * (F ^ b * g) ∈ H := QuotientGroup.eq.mp hab
  have hpow : (F ^ a)⁻¹ * F ^ b = F ^ (b - a) := by
    have : F ^ a * F ^ (b - a) = F ^ b := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
    calc (F ^ a)⁻¹ * F ^ b = (F ^ a)⁻¹ * (F ^ a * F ^ (b - a)) := by rw [this]
      _ = F ^ (b - a) := by group
  have heq : g⁻¹ * (1 : G)⁻¹ * F ^ (b - a) * g = (F ^ a * g)⁻¹ * (F ^ b * g) := by
    rw [← hpow]; group
  rw [heq]
  exact hq

end MackeyHelpers

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_295691.main := by
  intro k G V _ _ _ _ _ H _ ρ I F hnorm _ _
  classical
  let D := Subgroup.closure ((I : Set G) ∪ {F})
  have hrep_ex : ∀ 𝒪 : MulAction.orbitRel.Quotient D (G ⧸ H),
      ∃ g : G, Quotient.mk'' (g : G ⧸ H) = 𝒪 := by
    intro 𝒪
    rcases Quotient.exists_rep 𝒪 with ⟨q, rfl⟩
    rcases Quotient.exists_rep q with ⟨g, rfl⟩
    exact ⟨g, rfl⟩
  choose rep hrep using hrep_ex
  let P (𝒪 : MulAction.orbitRel.Quotient D (G ⧸ H)) (f : ℕ) : Prop :=
    0 < f ∧ ∃ x ∈ I, (rep 𝒪)⁻¹ * x⁻¹ * F ^ f * rep 𝒪 ∈ H
  have hP_ex : ∀ 𝒪, ∃ f, P 𝒪 f := fun 𝒪 => OMA_Helpers.exists_pos_return H I F (rep 𝒪)
  let deg : MulAction.orbitRel.Quotient D (G ⧸ H) → ℕ := fun 𝒪 => Nat.find (hP_ex 𝒪)
  have hdeg_spec : ∀ 𝒪, P 𝒪 (deg 𝒪) := fun 𝒪 => Nat.find_spec (hP_ex 𝒪)
  have hdeg_min : ∀ 𝒪 r, 0 < r → r < deg 𝒪 → ∀ y ∈ I, (rep 𝒪)⁻¹ * y⁻¹ * F ^ r * rep 𝒪 ∉ H := by
    intro 𝒪 r hr hlt y hy hH
    exact Nat.find_min (hP_ex 𝒪) hlt ⟨hr, y, hy, hH⟩
  choose x hx hH_mem using fun 𝒪 => (hdeg_spec 𝒪).2
  let h₀ : MulAction.orbitRel.Quotient D (G ⧸ H) → H :=
    fun 𝒪 => ⟨(rep 𝒪)⁻¹ * (x 𝒪)⁻¹ * F ^ deg 𝒪 * rep 𝒪, hH_mem 𝒪⟩
  have hrel : ∀ 𝒪, F ^ deg 𝒪 * rep 𝒪 = x 𝒪 * rep 𝒪 * (h₀ 𝒪).1 := by
    intro 𝒪
    simp only [h₀]; group
  refine ⟨rep, deg, h₀, x, hx, hrel, hrep, fun 𝒪 => ⟨(hdeg_spec 𝒪).1, hdeg_min 𝒪⟩, ?_⟩
  have hmod_step : ∀ (𝒪 : MulAction.orbitRel.Quotient D (G ⧸ H)) (q : ℤ),
      ∃ (y : G) (_ : y ∈ I) (h : H), F ^ (q * (deg 𝒪 : ℤ)) * rep 𝒪 = y * rep 𝒪 * h.1 := by
    intro 𝒪 q
    induction q using Int.induction_on with
    | zero => exact ⟨1, I.one_mem, 1, by simp⟩
    | succ n ih =>
        rcases ih with ⟨y, hy, h, hEq⟩
        have hstep : F ^ (((n : ℤ) + 1) * (deg 𝒪 : ℤ)) * rep 𝒪 =
            F ^ (deg 𝒪) * (F ^ ((n : ℤ) * (deg 𝒪 : ℤ)) * rep 𝒪) := by
          rw [add_mul, one_mul, zpow_add, mul_assoc, zpow_natCast]
          have : F ^ ((n : ℤ) * (deg 𝒪 : ℤ)) * F ^ deg 𝒪 = F ^ deg 𝒪 * F ^ ((n : ℤ) * (deg 𝒪 : ℤ)) := by
            rw [← zpow_natCast, ← zpow_add, ← zpow_add, add_comm]
          rw [← mul_assoc, this, mul_assoc]
        rw [hstep, hEq]
        have hy' : F ^ deg 𝒪 * y * (F ^ deg 𝒪)⁻¹ ∈ I := (OMA_Helpers.F_pow_norm I F hnorm (deg 𝒪) y).mpr hy
        refine ⟨(F ^ deg 𝒪 * y * (F ^ deg 𝒪)⁻¹) * x 𝒪, I.mul_mem hy' (hx 𝒪), h₀ 𝒪 * h, ?_⟩
        calc F ^ deg 𝒪 * (y * rep 𝒪 * h.1)
            = (F ^ deg 𝒪 * y * (F ^ deg 𝒪)⁻¹) * (F ^ deg 𝒪 * rep 𝒪) * h.1 := by group
          _ = (F ^ deg 𝒪 * y * (F ^ deg 𝒪)⁻¹) * (x 𝒪 * rep 𝒪 * (h₀ 𝒪).1) * h.1 := by rw [hrel 𝒪]
          _ = ((F ^ deg 𝒪 * y * (F ^ deg 𝒪)⁻¹) * x 𝒪) * rep 𝒪 * (h₀ 𝒪 * h).1 := by
              simp only [Subgroup.coe_mul]; group
    | pred n ih =>
        rcases ih with ⟨y, hy, h, hEq⟩
        have hinv_rel : (F ^ deg 𝒪)⁻¹ * rep 𝒪 =
            ((F ^ deg 𝒪)⁻¹ * (x 𝒪)⁻¹ * F ^ deg 𝒪) * rep 𝒪 * (h₀ 𝒪)⁻¹.1 := by
          calc (F ^ deg 𝒪)⁻¹ * rep 𝒪
              = (F ^ deg 𝒪)⁻¹ * (x 𝒪)⁻¹ * (x 𝒪 * rep 𝒪 * (h₀ 𝒪).1) * (h₀ 𝒪).1⁻¹ := by group
            _ = (F ^ deg 𝒪)⁻¹ * (x 𝒪)⁻¹ * (F ^ deg 𝒪 * rep 𝒪) * (h₀ 𝒪).1⁻¹ := by rw [← hrel 𝒪]
            _ = ((F ^ deg 𝒪)⁻¹ * (x 𝒪)⁻¹ * F ^ deg 𝒪) * rep 𝒪 * (h₀ 𝒪)⁻¹.1 := by
                simp only [Subgroup.coe_inv]; group
        have hxinv' : (F ^ deg 𝒪)⁻¹ * (x 𝒪)⁻¹ * F ^ deg 𝒪 ∈ I := by
          have := (OMA_Helpers.F_zpow_norm I F hnorm (-(deg 𝒪 : ℤ)) (x 𝒪)⁻¹).mpr (I.inv_mem (hx 𝒪))
          simpa using this
        have hy' : (F ^ deg 𝒪)⁻¹ * y * F ^ deg 𝒪 ∈ I := by
          have := (OMA_Helpers.F_zpow_norm I F hnorm (-(deg 𝒪 : ℤ)) y).mpr hy
          simpa using this
        have hstep : F ^ ((-(n : ℤ) - 1) * (deg 𝒪 : ℤ)) * rep 𝒪 =
            (F ^ deg 𝒪)⁻¹ * (F ^ ((-(n : ℤ)) * (deg 𝒪 : ℤ)) * rep 𝒪) := by
          rw [sub_mul, one_mul, zpow_sub, zpow_natCast]
          have : F ^ (-(n : ℤ) * (deg 𝒪 : ℤ)) * (F ^ deg 𝒪)⁻¹ = (F ^ deg 𝒪)⁻¹ * F ^ (-(n : ℤ) * (deg 𝒪 : ℤ)) := by
            rw [← zpow_natCast, ← zpow_neg, ← zpow_add, ← zpow_add, add_comm]
          rw [this, mul_assoc]
        rw [hstep, hEq]
        refine ⟨((F ^ deg 𝒪)⁻¹ * y * F ^ deg 𝒪) * ((F ^ deg 𝒪)⁻¹ * (x 𝒪)⁻¹ * F ^ deg 𝒪),
          I.mul_mem hy' hxinv', (h₀ 𝒪)⁻¹ * h, ?_⟩
        calc (F ^ deg 𝒪)⁻¹ * (y * rep 𝒪 * h.1)
            = ((F ^ deg 𝒪)⁻¹ * y * F ^ deg 𝒪) * ((F ^ deg 𝒪)⁻¹ * rep 𝒪) * h.1 := by group
          _ = ((F ^ deg 𝒪)⁻¹ * y * F ^ deg 𝒪) * (((F ^ deg 𝒪)⁻¹ * (x 𝒪)⁻¹ * F ^ deg 𝒪) * rep 𝒪 * (h₀ 𝒪)⁻¹.1) * h.1 := by
              rw [hinv_rel]
          _ = (((F ^ deg 𝒪)⁻¹ * y * F ^ deg 𝒪) * ((F ^ deg 𝒪)⁻¹ * (x 𝒪)⁻¹ * F ^ deg 𝒪)) * rep 𝒪 * ((h₀ 𝒪)⁻¹ * h).1 := by
              simp only [Subgroup.coe_mul]; group
  have hdecomp : ∀ g : G, ∃ (𝒪 : MulAction.orbitRel.Quotient D (G ⧸ H)) (r : Fin (deg 𝒪))
      (y : G) (_ : y ∈ I) (h : H), g = y * F ^ r.1 * rep 𝒪 * h.1 := by
    intro g
    let 𝒪 : MulAction.orbitRel.Quotient D (G ⧸ H) := Quotient.mk'' (g : G ⧸ H)
    have hsame : Quotient.mk'' (rep 𝒪 : G ⧸ H) = Quotient.mk'' (g : G ⧸ H) := hrep 𝒪
    have horb : ∃ d : D, d • (rep 𝒪 : G ⧸ H) = (g : G ⧸ H) := by
      have hrel' : MulAction.orbitRel D (G ⧸ H) (g : G ⧸ H) (rep 𝒪 : G ⧸ H) :=
        Quotient.exact' hsame.symm
      rcases hrel' with ⟨d, hd⟩
      exact ⟨d, hd⟩
    rcases horb with ⟨⟨d, hdD⟩, hd⟩
    rcases OMA_Helpers.mem_D_eq_mul_zpow I F hnorm hdD with ⟨y₁, hy₁, m, rfl⟩
    have hqH : (y₁ * F ^ m * rep 𝒪 : G)⁻¹ * g ∈ H := by
      have : ((y₁ * F ^ m * rep 𝒪 : G) : G ⧸ H) = (g : G ⧸ H) := hd
      exact QuotientGroup.eq.mp this
    let h₁ : H := ⟨(y₁ * F ^ m * rep 𝒪)⁻¹ * g, hqH⟩
    have hg1 : g = y₁ * F ^ m * rep 𝒪 * h₁.1 := by simp only [h₁]; group
    have hdeg_pos : (0 : ℤ) < (deg 𝒪 : ℤ) := Int.natCast_pos.mpr (hdeg_spec 𝒪).1
    let q : ℤ := m / (deg 𝒪 : ℤ)
    let rZ : ℤ := m % (deg 𝒪 : ℤ)
    have hr_nonneg : 0 ≤ rZ := Int.emod_nonneg m (ne_of_gt hdeg_pos)
    have hr_lt : rZ < (deg 𝒪 : ℤ) := Int.emod_lt_of_pos m hdeg_pos
    let r : Fin (deg 𝒪) := ⟨rZ.toNat, by omega⟩
    have hm_eq : m = (r.1 : ℤ) + q * (deg 𝒪 : ℤ) := by
      have hdiv := Int.emod_add_mul_ediv m (deg 𝒪 : ℤ)
      have hrZ : (r.1 : ℤ) = rZ := Int.toNat_of_nonneg hr_nonneg
      linarith
    rcases hmod_step 𝒪 q with ⟨y₂, hy₂, h₂, hy₂eq⟩
    have hy₂' : F ^ r.1 * y₂ * (F ^ r.1)⁻¹ ∈ I :=
      (OMA_Helpers.F_pow_norm I F hnorm r.1 y₂).mpr hy₂
    refine ⟨𝒪, r, y₁ * (F ^ r.1 * y₂ * (F ^ r.1)⁻¹), I.mul_mem hy₁ hy₂', h₂ * h₁, ?_⟩
    rw [hg1, hm_eq, zpow_add, zpow_natCast]
    calc y₁ * (F ^ r.1 * F ^ (q * (deg 𝒪 : ℤ))) * rep 𝒪 * h₁.1
        = y₁ * F ^ r.1 * (F ^ (q * (deg 𝒪 : ℤ)) * rep 𝒪) * h₁.1 := by group
      _ = y₁ * F ^ r.1 * (y₂ * rep 𝒪 * h₂.1) * h₁.1 := by rw [hy₂eq]
      _ = (y₁ * (F ^ r.1 * y₂ * (F ^ r.1)⁻¹)) * F ^ r.1 * rep 𝒪 * (h₂ * h₁).1 := by
          simp only [Subgroup.coe_mul]; group
  have huniq : ∀ {𝒪₁ 𝒪₂ : MulAction.orbitRel.Quotient D (G ⧸ H)}
      {r₁ : Fin (deg 𝒪₁)} {r₂ : Fin (deg 𝒪₂)} {y₁ y₂ : G},
      y₁ ∈ I → y₂ ∈ I → ∀ {h₁ h₂ : H},
      y₁ * F ^ r₁.1 * rep 𝒪₁ * h₁.1 = y₂ * F ^ r₂.1 * rep 𝒪₂ * h₂.1 →
      ∃ h𝒪 : 𝒪₁ = 𝒪₂, cast (by rw [h𝒪]) r₁ = r₂ := by
    intro 𝒪₁ 𝒪₂ r₁ r₂ y₁ y₂ hy₁ hy₂ h₁ h₂ hEq
    have hD1 : y₁ * F ^ r₁.1 ∈ D :=
      D.mul_mem (Subgroup.subset_closure (Or.inl hy₁))
        (D.pow_mem (Subgroup.subset_closure (Or.inr rfl)) r₁.1)
    have hD2 : y₂ * F ^ r₂.1 ∈ D :=
      D.mul_mem (Subgroup.subset_closure (Or.inl hy₂))
        (D.pow_mem (Subgroup.subset_closure (Or.inr rfl)) r₂.1)
    have h𝒪 : 𝒪₁ = 𝒪₂ := by
      rw [← hrep 𝒪₁, ← hrep 𝒪₂]
      apply Quotient.sound'
      refine ⟨⟨(y₁ * F ^ r₁.1)⁻¹ * (y₂ * F ^ r₂.1), D.mul_mem (D.inv_mem hD1) hD2⟩, ?_⟩
      change (((y₁ * F ^ r₁.1)⁻¹ * (y₂ * F ^ r₂.1) * rep 𝒪₂ : G) : G ⧸ H) = (rep 𝒪₁ : G ⧸ H)
      rw [QuotientGroup.eq]
      have hH_calc : ((y₁ * F ^ r₁.1)⁻¹ * (y₂ * F ^ r₂.1) * rep 𝒪₂)⁻¹ * rep 𝒪₁ = h₂.1 * h₁.1⁻¹ := by
        have h' : (y₁ * F ^ r₁.1 * rep 𝒪₁)⁻¹ * (y₂ * F ^ r₂.1 * rep 𝒪₂) = h₁.1 * h₂.1⁻¹ := by
          calc (y₁ * F ^ r₁.1 * rep 𝒪₁)⁻¹ * (y₂ * F ^ r₂.1 * rep 𝒪₂)
              = (y₁ * F ^ r₁.1 * rep 𝒪₁)⁻¹ * (y₂ * F ^ r₂.1 * rep 𝒪₂ * h₂.1) * h₂.1⁻¹ := by group
            _ = (y₁ * F ^ r₁.1 * rep 𝒪₁)⁻¹ * (y₁ * F ^ r₁.1 * rep 𝒪₁ * h₁.1) * h₂.1⁻¹ := by rw [← hEq]
            _ = h₁.1 * h₂.1⁻¹ := by group
        have h'' := congrArg Inv.inv h'
        simpa [mul_assoc] using h''
      rw [hH_calc]
      exact H.mul_mem h₂.2 (H.inv_mem h₁.2)
    subst h𝒪
    clear hD1 hD2
    refine ⟨rfl, ?_⟩
    simp only [cast_eq]
    by_contra hne
    have hne_val : r₁.1 ≠ r₂.1 := fun h => hne (Fin.ext h)
    wlog hlt : r₁.1 < r₂.1 generalizing r₁ r₂ y₁ y₂ h₁ h₂
    · exact this hy₂ hy₁ hEq.symm (Ne.symm hne) (Ne.symm hne_val) (by omega)
    have hdiff_pos : 0 < r₂.1 - r₁.1 := by omega
    have hdiff_lt : r₂.1 - r₁.1 < deg 𝒪₁ := by have := r₂.2; omega
    let y : G := (F ^ r₁.1)⁻¹ * (y₂⁻¹ * y₁) * F ^ r₁.1
    have hyI : y ∈ I := by
      have := (OMA_Helpers.F_zpow_norm I F hnorm (-(r₁.1 : ℤ)) (y₂⁻¹ * y₁)).mpr
        (I.mul_mem (I.inv_mem hy₂) hy₁)
      simpa [y] using this
    have hpow : (F ^ r₁.1)⁻¹ * F ^ r₂.1 = F ^ (r₂.1 - r₁.1) := by
      have : F ^ r₁.1 * F ^ (r₂.1 - r₁.1) = F ^ r₂.1 := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
      calc (F ^ r₁.1)⁻¹ * F ^ r₂.1 = (F ^ r₁.1)⁻¹ * (F ^ r₁.1 * F ^ (r₂.1 - r₁.1)) := by rw [this]
        _ = F ^ (r₂.1 - r₁.1) := by group
    have hmemH : (rep 𝒪₁)⁻¹ * y⁻¹ * F ^ (r₂.1 - r₁.1) * rep 𝒪₁ ∈ H := by
      have hcalc : (rep 𝒪₁)⁻¹ * y⁻¹ * F ^ (r₂.1 - r₁.1) * rep 𝒪₁ = h₁.1 * h₂.1⁻¹ := by
        have hstep : y₁ * F ^ r₁.1 * rep 𝒪₁ * (h₁.1 * h₂.1⁻¹) = y₂ * F ^ r₂.1 * rep 𝒪₁ := by
          calc y₁ * F ^ r₁.1 * rep 𝒪₁ * (h₁.1 * h₂.1⁻¹)
              = (y₁ * F ^ r₁.1 * rep 𝒪₁ * h₁.1) * h₂.1⁻¹ := by group
            _ = (y₂ * F ^ r₂.1 * rep 𝒪₁ * h₂.1) * h₂.1⁻¹ := by rw [hEq]
            _ = y₂ * F ^ r₂.1 * rep 𝒪₁ := by group
        have hstep2 : (rep 𝒪₁)⁻¹ * (F ^ r₁.1)⁻¹ * (y₁⁻¹ * y₂) * F ^ r₂.1 * rep 𝒪₁ = h₁.1 * h₂.1⁻¹ := by
          calc (rep 𝒪₁)⁻¹ * (F ^ r₁.1)⁻¹ * (y₁⁻¹ * y₂) * F ^ r₂.1 * rep 𝒪₁
              = (y₁ * F ^ r₁.1 * rep 𝒪₁)⁻¹ * (y₂ * F ^ r₂.1 * rep 𝒪₁) := by group
            _ = (y₁ * F ^ r₁.1 * rep 𝒪₁)⁻¹ * (y₁ * F ^ r₁.1 * rep 𝒪₁ * (h₁.1 * h₂.1⁻¹)) := by rw [← hstep]
            _ = h₁.1 * h₂.1⁻¹ := by group
        rw [← hstep2, ← hpow]
        simp only [y]; group
      rw [hcalc]
      exact H.mul_mem h₁.2 (H.inv_mem h₂.2)
    exact hdeg_min 𝒪₁ (r₂.1 - r₁.1) hdiff_pos hdiff_lt y hyI hmemH
  let toFun : indInvariants H ρ I →ₗ[k] (∀ 𝒪, Fin (deg 𝒪) → localInvariants H ρ I (rep 𝒪)) :=
    { toFun := fun φ 𝒪 r =>
        ⟨φ.1.1 (F ^ r.1 * rep 𝒪), fun h hh => by
          have hconj : F ^ r.1 * (rep 𝒪 * h.1 * (rep 𝒪)⁻¹) * (F ^ r.1)⁻¹ ∈ I :=
            (OMA_Helpers.F_pow_norm I F hnorm r.1 _).mpr hh
          have hinv := congrArg (fun ψ : IndRep H ρ => ψ.1 (F ^ r.1 * rep 𝒪))
            (φ.2 _ hconj)
          have heq : (F ^ r.1 * (rep 𝒪 * h.1 * (rep 𝒪)⁻¹) * (F ^ r.1)⁻¹)⁻¹ * (F ^ r.1 * rep 𝒪) =
              (F ^ r.1 * rep 𝒪) * h⁻¹.1 := by
            simp only [Subgroup.coe_inv]; group
          simp only [indAction, LinearMap.coe_mk, AddHom.coe_mk, heq] at hinv
          have hright := φ.1.2 (F ^ r.1 * rep 𝒪) h⁻¹
          rw [inv_inv] at hright
          rw [hright] at hinv
          exact hinv⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hbij : Function.Bijective toFun := by
    constructor
    · intro φ₁ φ₂ hEq
      apply Subtype.ext; apply Subtype.ext; funext g
      rcases hdecomp g with ⟨𝒪, r, y, hy, h, rfl⟩
      have h1 := congrArg (fun ψ : IndRep H ρ => ψ.1 (y * F ^ r.1 * rep 𝒪)) (φ₁.2 y hy)
      have h2 := congrArg (fun ψ : IndRep H ρ => ψ.1 (y * F ^ r.1 * rep 𝒪)) (φ₂.2 y hy)
      have hcancel : y⁻¹ * (y * F ^ r.1 * rep 𝒪) = F ^ r.1 * rep 𝒪 := by group
      simp only [indAction, LinearMap.coe_mk, AddHom.coe_mk, hcancel] at h1 h2
      rw [φ₁.1.2 (y * F ^ r.1 * rep 𝒪) h, φ₂.1.2 (y * F ^ r.1 * rep 𝒪) h, ← h1, ← h2]
      have hv : (toFun φ₁ 𝒪 r).1 = (toFun φ₂ 𝒪 r).1 :=
        congrArg Subtype.val (congrFun (congrFun hEq 𝒪) r)
      exact congrArg (ρ h⁻¹) hv
    · intro u
      let ψ : G → V := fun g =>
        let 𝒪 := (hdecomp g).choose
        let r := (hdecomp g).choose_spec.choose
        let h := (hdecomp g).choose_spec.choose_spec.choose_spec.choose_spec.choose
        ρ h⁻¹ (u 𝒪 r).1
      have hψ_well : ∀ {𝒪₁ 𝒪₂ : MulAction.orbitRel.Quotient D (G ⧸ H)}
          {r₁ : Fin (deg 𝒪₁)} {r₂ : Fin (deg 𝒪₂)} {y₁ y₂ : G},
          y₁ ∈ I → y₂ ∈ I → ∀ {h₁ h₂ : H},
          y₁ * F ^ r₁.1 * rep 𝒪₁ * h₁.1 = y₂ * F ^ r₂.1 * rep 𝒪₂ * h₂.1 →
          ρ h₂⁻¹ (u 𝒪₂ r₂).1 = ρ h₁⁻¹ (u 𝒪₁ r₁).1 := by
        intro 𝒪₁ 𝒪₂ r₁ r₂ y₁ y₂ hy₁ hy₂ h₁ h₂ hEq'
        rcases huniq hy₁ hy₂ hEq' with ⟨h𝒪, hr⟩
        subst h𝒪
        simp only [cast_eq] at hr
        subst hr
        have hconj : rep 𝒪₁ * (h₂ * h₁⁻¹).1 * (rep 𝒪₁)⁻¹ ∈ I := by
          have hstep : rep 𝒪₁ * (h₂ * h₁⁻¹).1 * (rep 𝒪₁)⁻¹ =
              (F ^ r₁.1)⁻¹ * (y₂⁻¹ * y₁) * F ^ r₁.1 := by
            have h1 : y₂ * F ^ r₁.1 * rep 𝒪₁ * h₂.1 = y₁ * F ^ r₁.1 * rep 𝒪₁ * h₁.1 := hEq'.symm
            calc rep 𝒪₁ * (h₂ * h₁⁻¹).1 * (rep 𝒪₁)⁻¹
                = rep 𝒪₁ * ((y₂ * F ^ r₁.1 * rep 𝒪₁)⁻¹ * (y₂ * F ^ r₁.1 * rep 𝒪₁ * h₂.1) * h₁.1⁻¹) * (rep 𝒪₁)⁻¹ := by
                    simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group
              _ = rep 𝒪₁ * ((y₂ * F ^ r₁.1 * rep 𝒪₁)⁻¹ * (y₁ * F ^ r₁.1 * rep 𝒪₁ * h₁.1) * h₁.1⁻¹) * (rep 𝒪₁)⁻¹ := by rw [h1]
              _ = (F ^ r₁.1)⁻¹ * (y₂⁻¹ * y₁) * F ^ r₁.1 := by group
          rw [hstep]
          have := (OMA_Helpers.F_zpow_norm I F hnorm (-(r₁.1 : ℤ)) (y₂⁻¹ * y₁)).mpr
            (I.mul_mem (I.inv_mem hy₂) hy₁)
          simpa using this
        have hinv := (u 𝒪₁ r₁).2 (h₂ * h₁⁻¹) hconj
        calc ρ h₂⁻¹ (u 𝒪₁ r₁).1 = ρ h₂⁻¹ (ρ (h₂ * h₁⁻¹) (u 𝒪₁ r₁).1) := by rw [hinv]
          _ = (ρ h₂⁻¹ * ρ (h₂ * h₁⁻¹)) (u 𝒪₁ r₁).1 := rfl
          _ = ρ (h₂⁻¹ * (h₂ * h₁⁻¹)) (u 𝒪₁ r₁).1 := by rw [← map_mul]
          _ = ρ h₁⁻¹ (u 𝒪₁ r₁).1 := by simp
      have hψ_eval : ∀ (𝒪 : MulAction.orbitRel.Quotient D (G ⧸ H)) (r : Fin (deg 𝒪))
          (y : G) (_ : y ∈ I) (h : H),
          ψ (y * F ^ r.1 * rep 𝒪 * h.1) = ρ h⁻¹ (u 𝒪 r).1 := by
        intro 𝒪 r y hy h
        dsimp only [ψ]
        exact hψ_well hy (hdecomp _).choose_spec.choose_spec.choose_spec.choose
          (hdecomp _).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
      let φInd : IndRep H ρ :=
        ⟨ψ, fun g h => by
          rcases hdecomp g with ⟨𝒪, r, y, hy, h₁, rfl⟩
          have heq : y * F ^ r.1 * rep 𝒪 * h₁.1 * h.1 = y * F ^ r.1 * rep 𝒪 * (h₁ * h).1 := by
            simp only [Subgroup.coe_mul, mul_assoc]
          rw [heq, hψ_eval 𝒪 r y hy (h₁ * h), hψ_eval 𝒪 r y hy h₁, mul_inv_rev, map_mul]
          rfl⟩
      let φInv : indInvariants H ρ I :=
        ⟨φInd, fun y hy => by
          apply Subtype.ext; funext g
          rcases hdecomp g with ⟨𝒪, r, y₁, hy₁, h₁, rfl⟩
          have heq : y⁻¹ * (y₁ * F ^ r.1 * rep 𝒪 * h₁.1) = (y⁻¹ * y₁) * F ^ r.1 * rep 𝒪 * h₁.1 := by group
          simp only [indAction, LinearMap.coe_mk, AddHom.coe_mk, φInd, heq]
          rw [hψ_eval 𝒪 r (y⁻¹ * y₁) (I.mul_mem (I.inv_mem hy) hy₁) h₁, hψ_eval 𝒪 r y₁ hy₁ h₁]⟩
      refine ⟨φInv, ?_⟩
      funext 𝒪 r
      apply Subtype.ext
      have heq : F ^ r.1 * rep 𝒪 = (1 : G) * F ^ r.1 * rep 𝒪 * (1 : H).1 := by simp
      change ψ (F ^ r.1 * rep 𝒪) = (u 𝒪 r).1
      rw [heq, hψ_eval 𝒪 r 1 I.one_mem 1]
      simp
  let eMackey : indInvariants H ρ I ≃ₗ[k] (∀ 𝒪, Fin (deg 𝒪) → localInvariants H ρ I (rep 𝒪)) :=
    LinearEquiv.ofBijective toFun hbij
  let B : (∀ 𝒪, Fin (deg 𝒪) → localInvariants H ρ I (rep 𝒪)) →ₗ[k]
      (∀ 𝒪, Fin (deg 𝒪) → localInvariants H ρ I (rep 𝒪)) :=
    { toFun := fun u 𝒪 =>
        OMA_Helpers.cyclicShiftLin (deg 𝒪) (hdeg_spec 𝒪).1
          (localFrob H ρ I F hnorm (rep 𝒪) (deg 𝒪) (h₀ 𝒪) (x 𝒪) (hx 𝒪) (hrel 𝒪)) (u 𝒪)
      map_add' := fun u v => by funext 𝒪; simp
      map_smul' := fun c u => by funext 𝒪; simp }
  have hconj : ∀ φ, eMackey (frobOnInd H ρ I F hnorm φ) = B (eMackey φ) := by
    intro φ
    funext 𝒪 r
    apply Subtype.ext
    change φ.1.1 (F⁻¹ * (F ^ r.1 * rep 𝒪)) = _
    by_cases hr0 : r.1 = 0
    · simp only [B, LinearMap.coe_mk, AddHom.coe_mk, OMA_Helpers.cyclicShiftLin]
      rw [dif_pos hr0, hr0, pow_zero, one_mul]
      change φ.1.1 (F⁻¹ * rep 𝒪) = ρ (h₀ 𝒪) (φ.1.1 (F ^ (deg 𝒪 - 1) * rep 𝒪))
      let x' : G := F⁻¹ * (x 𝒪)⁻¹ * F
      have hx' : x' ∈ I := by
        have := (hnorm x').mp
        apply this
        simpa [x', mul_assoc] using I.inv_mem (hx 𝒪)
      have hpos := (hdeg_spec 𝒪).1
      have hpow : F * F ^ (deg 𝒪 - 1) = F ^ deg 𝒪 := by
        rw [← pow_succ', Nat.sub_add_cancel hpos]
      have hF_inv : F⁻¹ * rep 𝒪 = x' * (F ^ (deg 𝒪 - 1) * rep 𝒪) * (h₀ 𝒪)⁻¹.1 := by
        calc F⁻¹ * rep 𝒪
            = F⁻¹ * (x 𝒪)⁻¹ * (x 𝒪 * rep 𝒪 * (h₀ 𝒪).1) * (h₀ 𝒪).1⁻¹ := by group
          _ = F⁻¹ * (x 𝒪)⁻¹ * (F ^ deg 𝒪 * rep 𝒪) * (h₀ 𝒪).1⁻¹ := by rw [← hrel 𝒪]
          _ = F⁻¹ * (x 𝒪)⁻¹ * (F * F ^ (deg 𝒪 - 1) * rep 𝒪) * (h₀ 𝒪).1⁻¹ := by rw [← hpow]
          _ = x' * (F ^ (deg 𝒪 - 1) * rep 𝒪) * (h₀ 𝒪)⁻¹.1 := by
              simp only [x', Subgroup.coe_inv]; group
      rw [hF_inv, φ.1.2 (x' * (F ^ (deg 𝒪 - 1) * rep 𝒪)) (h₀ 𝒪)⁻¹, inv_inv]
      have hinv := congrArg (fun ψ : IndRep H ρ => ψ.1 (x' * (F ^ (deg 𝒪 - 1) * rep 𝒪))) (φ.2 x' hx')
      have hcancel : x'⁻¹ * (x' * (F ^ (deg 𝒪 - 1) * rep 𝒪)) = F ^ (deg 𝒪 - 1) * rep 𝒪 := by group
      simp only [indAction, LinearMap.coe_mk, AddHom.coe_mk, hcancel] at hinv
      rw [← hinv]
    · simp only [B, LinearMap.coe_mk, AddHom.coe_mk, OMA_Helpers.cyclicShiftLin, dif_neg hr0,
        eMackey, LinearEquiv.ofBijective_apply, toFun]
      have hpow : F⁻¹ * (F ^ r.1 * rep 𝒪) = F ^ (r.1 - 1) * rep 𝒪 := by
        have h1 : F * F ^ (r.1 - 1) = F ^ r.1 := by
          rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hr0)]
        rw [← h1]; group
      rw [hpow]
  have h1 := OMA_Helpers.localLFactor_conj
    (U := indInvariants H ρ I)
    (W := ∀ 𝒪, Fin (deg 𝒪) → localInvariants H ρ I (rep 𝒪))
    eMackey 1 (frobOnInd H ρ I F hnorm) B hconj
  have h2 := OMA_Helpers.localLFactor_pi_diag
    (fun 𝒪 => Fin (deg 𝒪) → localInvariants H ρ I (rep 𝒪))
    (fun 𝒪 => OMA_Helpers.cyclicShiftLin (deg 𝒪) (hdeg_spec 𝒪).1
      (localFrob H ρ I F hnorm (rep 𝒪) (deg 𝒪) (h₀ 𝒪) (x 𝒪) (hx 𝒪) (hrel 𝒪)))
  calc localLFactor (indInvariants H ρ I) 1 (frobOnInd H ρ I F hnorm)
      = localLFactor (∀ 𝒪, Fin (deg 𝒪) → localInvariants H ρ I (rep 𝒪)) 1 B := h1
    _ = ∏ 𝒪, localLFactor (Fin (deg 𝒪) → localInvariants H ρ I (rep 𝒪)) 1
          (OMA_Helpers.cyclicShiftLin (deg 𝒪) (hdeg_spec 𝒪).1
            (localFrob H ρ I F hnorm (rep 𝒪) (deg 𝒪) (h₀ 𝒪) (x 𝒪) (hx 𝒪) (hrel 𝒪))) := h2
    _ = ∏ 𝒪, localLFactor (localInvariants H ρ I (rep 𝒪)) (deg 𝒪)
          (localFrob H ρ I F hnorm (rep 𝒪) (deg 𝒪) (h₀ 𝒪) (x 𝒪) (hx 𝒪) (hrel 𝒪)) := by
        apply Finset.prod_congr rfl
        intro 𝒪 _
        exact OMA_Helpers.localLFactor_cyclicShift (deg 𝒪) (hdeg_spec 𝒪).1
          (localFrob H ρ I F hnorm (rep 𝒪) (deg 𝒪) (h₀ 𝒪) (x 𝒪) (hx 𝒪) (hrel 𝒪))
