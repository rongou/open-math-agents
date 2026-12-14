import OMAStatements.S_mo_318869
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_318869.Aux

open OMA.S_mo_318869

/-! Part 1 -/

section P1
variable {n₁ n₂ : ℕ} (C₁ : CurvatureSpace n₁) (C₂ : CurvatureSpace n₂)

theorem cs_add_right {n : ℕ} (C : CurvatureSpace n) (u v₁ v₂ : Fin n → ℝ) :
    C.ip u (fun i => v₁ i + v₂ i) = C.ip u v₁ + C.ip u v₂ := by
  rw [C.ip_symm, C.ip_add_left, C.ip_symm v₁, C.ip_symm v₂]

theorem cs_smul_right {n : ℕ} (C : CurvatureSpace n) (c : ℝ) (u v : Fin n → ℝ) :
    C.ip u (fun i => c * v i) = c * C.ip u v := by
  rw [C.ip_symm, C.ip_smul_left, C.ip_symm]

theorem pIP_symm (u v : Fin (n₁ + n₂) → ℝ) : prodIP C₁ C₂ u v = prodIP C₁ C₂ v u := by
  unfold prodIP; rw [C₁.ip_symm, C₂.ip_symm]

theorem pIP_add_left (u₁ u₂ v : Fin (n₁ + n₂) → ℝ) :
    prodIP C₁ C₂ (fun i => u₁ i + u₂ i) v = prodIP C₁ C₂ u₁ v + prodIP C₁ C₂ u₂ v := by
  unfold prodIP
  have h1 : fstVec (fun i => u₁ i + u₂ i) = fun i => fstVec u₁ i + fstVec u₂ i := rfl
  have h2 : sndVec (fun i => u₁ i + u₂ i) = fun i => sndVec u₁ i + sndVec u₂ i := rfl
  rw [h1, h2, C₁.ip_add_left, C₂.ip_add_left]; ring

theorem pIP_smul_left (c : ℝ) (u v : Fin (n₁ + n₂) → ℝ) :
    prodIP C₁ C₂ (fun i => c * u i) v = c * prodIP C₁ C₂ u v := by
  unfold prodIP
  have h1 : fstVec (fun i => c * u i) = fun i => c * fstVec u i := rfl
  have h2 : sndVec (fun i => c * u i) = fun i => c * sndVec u i := rfl
  rw [h1, h2, C₁.ip_smul_left, C₂.ip_smul_left]; ring

theorem pIP_pos (u : Fin (n₁ + n₂) → ℝ) (hu : u ≠ 0) : 0 < prodIP C₁ C₂ u u := by
  unfold prodIP
  have a1 := C₁.ip_nonneg (fstVec u)
  have a2 := C₂.ip_nonneg (sndVec u)
  by_contra hc
  have e1 : C₁.ip (fstVec u) (fstVec u) = 0 := by linarith
  have e2 : C₂.ip (sndVec u) (sndVec u) = 0 := by linarith
  have f1 := C₁.ip_eq_zero _ e1
  have f2 := C₂.ip_eq_zero _ e2
  apply hu
  funext i
  rcases i with ⟨i, hi⟩
  by_cases h : i < n₁
  · have := congrFun f1 ⟨i, h⟩
    exact this
  · have := congrFun f2 ⟨i - n₁, by omega⟩
    simp only [sndVec] at this
    have e : (⟨n₁ + (i - n₁), by omega⟩ : Fin (n₁ + n₂)) = ⟨i, hi⟩ := by
      apply Fin.ext; simp; omega
    rw [e] at this
    exact this

theorem part1 (u v : Fin (n₁ + n₂) → ℝ)
    (huv : ∀ c : ℝ, u ≠ fun i => c * v i) (hv : v ≠ 0) :
    0 < prodIP C₁ C₂ u u * prodIP C₁ C₂ v v - prodIP C₁ C₂ u v ^ 2 ∧
    prodSecCurv C₁ C₂ u v ≤ 0 := by
  have hvv := pIP_pos C₁ C₂ v hv
  set t := prodIP C₁ C₂ u v / prodIP C₁ C₂ v v with ht
  let w : Fin (n₁ + n₂) → ℝ := fun i => u i + (-t) * v i
  have hw : w ≠ 0 := by
    intro h
    apply huv t
    funext i
    have := congrFun h i
    simp only [w, Pi.zero_apply] at this
    linarith
  have hww := pIP_pos C₁ C₂ w hw
  have expand : prodIP C₁ C₂ w w = prodIP C₁ C₂ u u - 2 * t * prodIP C₁ C₂ u v +
      t ^ 2 * prodIP C₁ C₂ v v := by
    simp only [w]
    rw [pIP_add_left, pIP_smul_left, pIP_symm C₁ C₂ u, pIP_add_left, pIP_smul_left,
      pIP_symm C₁ C₂ v (fun i => u i + -t * v i), pIP_add_left, pIP_smul_left,
      pIP_symm C₁ C₂ v u]
    ring
  have key : prodIP C₁ C₂ u u * prodIP C₁ C₂ v v - prodIP C₁ C₂ u v ^ 2 =
      prodIP C₁ C₂ v v * prodIP C₁ C₂ w w := by
    rw [expand, ht]
    field_simp
    ring
  have hpos : 0 < prodIP C₁ C₂ u u * prodIP C₁ C₂ v v - prodIP C₁ C₂ u v ^ 2 := by
    rw [key]; exact mul_pos hvv hww
  refine ⟨hpos, ?_⟩
  unfold prodSecCurv
  apply div_nonpos_of_nonpos_of_nonneg _ hpos.le
  unfold prodR
  have := C₁.R_nonpos (fstVec u) (fstVec v)
  have := C₂.R_nonpos (sndVec u) (sndVec v)
  linarith

end P1

/-! Part 2 -/

instance toGroup (G : Grp) : Group G.Carrier where
  mul := G.mul
  one := G.one
  inv := G.inv
  mul_assoc := G.mul_assoc
  one_mul := G.one_mul
  mul_one := G.mul_one
  inv_mul_cancel := G.inv_mul_cancel

theorem powNat_eq (G : Grp) (g : G.Carrier) (n : ℕ) :
    powNat G g n = g ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show G.mul (powNat G g n) g = _
    rw [ih, pow_succ]
    rfl

theorem zpow_eq (G : Grp) (g : G.Carrier) (n : ℤ) :
    zpow G g n = g ^ n := by
  cases n with
  | ofNat n =>
    show powNat G g n = _
    rw [powNat_eq]
    exact (zpow_natCast g n).symm
  | negSucc n =>
    show G.inv (powNat G g (n + 1)) = _
    rw [powNat_eq, zpow_negSucc]
    rfl

theorem part2 (G : Grp) (z : G.Carrier) (e : ℤ) (pairs : List (G.Carrier × G.Carrier))
    (hz : IsCentral G z) (he : e ≠ 0) (hcp : commProd G pairs = zpow G z e) :
    ¬ HasVirtuallySplitCenter G z := by
  rintro ⟨d, H, ⟨hd, t, ht⟩, k, φ, hk, hzk, hφ, hφne⟩
  let HS : Subgroup G.Carrier :=
    { carrier := {x | H.mem x}
      mul_mem' := fun ha hb => H.mul_mem ha hb
      one_mem' := H.one_mem
      inv_mem' := fun ha => H.inv_mem ha }
  have hfin : Finite (G.Carrier ⧸ HS) := by
    apply Finite.of_surjective (fun i : Fin d => (QuotientGroup.mk (t i)⁻¹ : G.Carrier ⧸ HS))
    intro q
    induction q using QuotientGroup.induction_on with
    | H g =>
      obtain ⟨i, hi, -⟩ := ht g⁻¹
      refine ⟨i, ?_⟩
      show (QuotientGroup.mk (t i)⁻¹ : G.Carrier ⧸ HS) = QuotientGroup.mk g
      rw [QuotientGroup.eq]
      have : (g⁻¹ * (t i)⁻¹)⁻¹ ∈ HS := HS.inv_mem hi
      simpa using this
  have : HS.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hφ1 : φ 1 = 0 := by
    have := hφ 1 1 H.one_mem H.one_mem
    have h11 : G.mul 1 1 = 1 := G.one_mul 1
    rw [h11] at this
    linarith
  let ϕ : HS →* Multiplicative ℤ :=
    { toFun := fun h => Multiplicative.ofAdd (φ h.1)
      map_one' := by simp [hφ1]
      map_mul' := fun a b => by
        show Multiplicative.ofAdd (φ (G.mul a.1 b.1)) = _
        rw [hφ a.1 b.1 a.2 b.2]
        rfl }
  have zc : ∀ g : G.Carrier, z * g = g * z := hz
  have key : ∀ (m : ℕ) (g₀ : G.Carrier), g₀⁻¹ * z ^ m * g₀ ∈ HS → g₀⁻¹ * z ^ m * g₀ = z ^ m := by
    intro m g₀ _
    have hc : Commute (z ^ m) g₀ := (Commute.pow_left (zc g₀) m)
    rw [mul_assoc, hc.eq, ← mul_assoc, inv_mul_cancel, one_mul]
  have htr := MonoidHom.transfer_eq_pow ϕ z key
  set N := HS.index with hN
  have hzN : z ^ N ∈ HS := MonoidHom.transfer_eq_pow_aux z key
  let ψ := ϕ.transfer
  have hcomm : ∀ l : List (G.Carrier × G.Carrier), ψ (commProd G l) = 1 := by
    intro l
    induction l with
    | nil => exact map_one ψ
    | cons p rest ih =>
      obtain ⟨a, b⟩ := p
      show ψ (comm G a b * commProd G rest) = 1
      rw [map_mul, ih, mul_one]
      show ψ ((a * b) * (a⁻¹ * b⁻¹)) = 1
      simp only [map_mul, map_inv]
      apply Multiplicative.toAdd.injective
      simp only [toAdd_mul, toAdd_inv, toAdd_one]
      ring
  have h1 := hcomm pairs
  rw [hcp, zpow_eq, map_zpow, htr] at h1
  have h2 : e * φ (z ^ N) = 0 := by
    have := congrArg Multiplicative.toAdd h1
    rw [toAdd_zpow, toAdd_one, smul_eq_mul] at this
    exact this
  have h3 : φ (z ^ N) = 0 := by
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd h he
    · exact h
  have hpow : ∀ x : G.Carrier, x ∈ HS → ∀ m : ℕ, φ (x ^ m) = m * φ x := by
    intro x hx m
    induction m with
    | zero => simpa using hφ1
    | succ m ih =>
      rw [pow_succ]
      have := hφ (x ^ m) x (HS.pow_mem hx m) hx
      rw [show x ^ m * x = G.mul (x ^ m) x from rfl, this, ih]
      push_cast; ring
  have hzk' : z ^ k ∈ HS := by
    have := hzk
    rw [powNat_eq] at this
    exact this
  have e1 := hpow _ hzN k
  have e2 := hpow _ hzk' N
  rw [← pow_mul, mul_comm N k, pow_mul, e2, h3] at e1
  have hN0 : N ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  apply hφne
  rw [powNat_eq]
  have : (N : ℤ) ≠ 0 := by exact_mod_cast hN0
  have e3 : (N : ℤ) * φ (z ^ k) = k * 0 := e1
  rcases mul_eq_zero.mp (by linarith : (N : ℤ) * φ (z ^ k) = 0) with h | h
  · exact absurd h this
  · exact h


/-! Part 3 -/

section P3
variable (g : ℕ) (hg : 0 < g) (e : ℤ)

theorem sc_powNat (n : ℕ) :
    powNat (surfaceCircleGrp g hg e) (fiberGen g) n = (fun _ => (0, 0), (n : ℤ)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (surfaceCircleGrp g hg e).mul (powNat (surfaceCircleGrp g hg e) (fiberGen g) n) _ = _
    rw [ih]
    simp only [surfaceCircleGrp, fiberGen]
    apply Prod.ext
    · funext i; simp
    · simp

theorem sc_zpow (k : ℤ) :
    zpow (surfaceCircleGrp g hg e) (fiberGen g) k = (fun _ => (0, 0), k) := by
  cases k with
  | ofNat n => exact sc_powNat g hg e n
  | negSucc n =>
    show (surfaceCircleGrp g hg e).inv (powNat (surfaceCircleGrp g hg e) (fiberGen g) (n + 1)) = _
    rw [sc_powNat]
    simp only [surfaceCircleGrp]
    apply Prod.ext
    · funext i; simp
    · simp [Int.negSucc_eq]

theorem sc_central : IsCentral (surfaceCircleGrp g hg e) (fiberGen g) := by
  intro x
  simp only [surfaceCircleGrp, fiberGen]
  apply Prod.ext
  · funext i; simp [add_comm]
  · simp; ring

def hA (g : ℕ) (hg : 0 < g) : (Fin g → ℤ × ℤ) × ℤ :=
  (fun i => if i = ⟨0, hg⟩ then (1, 0) else (0, 0), 0)

def hB (g : ℕ) (hg : 0 < g) : (Fin g → ℤ × ℤ) × ℤ :=
  (fun i => if i = ⟨0, hg⟩ then (0, 1) else (0, 0), 0)

theorem sc_comm : comm (surfaceCircleGrp g hg e) (hA g hg) (hB g hg) = (fun _ => (0, 0), e) := by
  simp only [comm, surfaceCircleGrp, hA, hB]
  apply Prod.ext
  · funext i
    by_cases h : i = ⟨0, hg⟩ <;> simp [h]
  · simp

theorem commProd_rep (G : Grp) (m : ℕ) :
    commProd G (List.replicate m (G.one, G.one)) = G.one := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show G.mul (comm G G.one G.one) (commProd G (List.replicate m (G.one, G.one))) = G.one
    rw [ih]
    show (1 : G.Carrier) * 1 * (1⁻¹ * 1⁻¹) * 1 = 1
    simp

theorem sc_pairs : ∃ pairs : List ((surfaceCircleGrp g hg e).Carrier ×
      (surfaceCircleGrp g hg e).Carrier),
    pairs.length = g ∧
    commProd (surfaceCircleGrp g hg e) pairs = zpow (surfaceCircleGrp g hg e) (fiberGen g) e := by
  refine ⟨(hA g hg, hB g hg) :: List.replicate (g - 1)
    ((surfaceCircleGrp g hg e).one, (surfaceCircleGrp g hg e).one), ?_, ?_⟩
  · simp; omega
  · show (surfaceCircleGrp g hg e).mul (comm _ _ _) (commProd _ _) = _
    rw [commProd_rep, sc_comm, sc_zpow]
    exact (surfaceCircleGrp g hg e).mul_one _

def topSub (G : Grp) : Subgrp G where
  mem := fun _ => True
  one_mem := trivial
  mul_mem := fun _ _ => trivial
  inv_mem := fun _ => trivial

theorem part3 :
    IsCentral (surfaceCircleGrp g hg e) (fiberGen g) ∧
    (∀ k : ℤ, k ≠ 0 → zpow (surfaceCircleGrp g hg e) (fiberGen g) k ≠
      (surfaceCircleGrp g hg e).one) ∧
    (∃ pairs : List ((surfaceCircleGrp g hg e).Carrier × (surfaceCircleGrp g hg e).Carrier),
      pairs.length = g ∧
      commProd (surfaceCircleGrp g hg e) pairs = zpow (surfaceCircleGrp g hg e) (fiberGen g) e) ∧
    (HasVirtuallySplitCenter (surfaceCircleGrp g hg e) (fiberGen g) ↔ e = 0) := by
  refine ⟨sc_central g hg e, ?_, sc_pairs g hg e, ?_⟩
  · intro k hk h
    rw [sc_zpow] at h
    exact hk (congrArg Prod.snd h)
  · constructor
    · intro hv
      by_contra he
      obtain ⟨pairs, -, hp⟩ := sc_pairs g hg e
      exact part2 _ _ e pairs (sc_central g hg e) he hp hv
    · rintro rfl
      refine ⟨1, topSub _, ⟨Nat.one_pos, fun _ => (surfaceCircleGrp g hg 0).one,
        fun x => ⟨0, trivial, fun y _ => Subsingleton.elim _ _⟩⟩, 1, fun x => x.2,
        Nat.one_pos, trivial, ?_, ?_⟩
      · intro a b _ _
        show a.2 + b.2 + 0 * _ * _ = a.2 + b.2
        ring
      · rw [sc_powNat]; simp

end P3

/-! Part 4 -/

section P4

def toM (A : SL2Z) : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![A.a, A.b; A.c, A.d], by rw [Matrix.det_fin_two_of]; exact A.det_eq⟩

theorem toM_mul (A B : SL2Z) : toM (SL2Z.mul A B) = toM A * toM B := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;>
    simp [toM, SL2Z.mul, Matrix.mul_apply, Fin.sum_univ_two]

theorem toM_one : toM SL2Z.one = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toM, SL2Z.one]

theorem toM_negOne : toM SL2Z.negOne = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toM, SL2Z.negOne]

theorem toM_inv (A : SL2Z) : toM (SL2Z.inv A) = (toM A)⁻¹ := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_inv]
  fin_cases i <;> fin_cases j <;>
    simp [toM, SL2Z.inv, Matrix.adjugate_fin_two]

theorem toM_powNat (A : SL2Z) (n : ℕ) : toM (SL2Z.powNat A n) = toM A ^ n := by
  induction n with
  | zero => exact toM_one
  | succ n ih =>
    show toM (SL2Z.mul (SL2Z.powNat A n) A) = _
    rw [toM_mul, ih, pow_succ]

theorem toM_zpow (A : SL2Z) (n : ℤ) : toM (SL2Z.zpow A n) = toM A ^ n := by
  cases n with
  | ofNat n =>
    show toM (SL2Z.powNat A n) = _
    rw [toM_powNat]
    exact (zpow_natCast _ n).symm
  | negSucc n =>
    show toM (SL2Z.inv (SL2Z.powNat A (n + 1))) = _
    rw [toM_inv, toM_powNat, zpow_negSucc]

def actM (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) (v : ℤ × ℤ) : ℤ × ℤ :=
  ((M : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * v.1 + (M : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * v.2,
   (M : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * v.1 + (M : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * v.2)

theorem act_eq (A : SL2Z) (v : ℤ × ℤ) : SL2Z.act A v = actM (toM A) v := by
  simp [SL2Z.act, actM, toM]

theorem actM_mul (M N : Matrix.SpecialLinearGroup (Fin 2) ℤ) (v : ℤ × ℤ) :
    actM (M * N) v = actM M (actM N v) := by
  simp only [actM, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  apply Prod.ext <;> simp <;> ring

theorem actM_one (v : ℤ × ℤ) : actM 1 v = v := by
  simp [actM]

theorem act_add (A : SL2Z) (v w : ℤ × ℤ) : SL2Z.act A (v + w) = SL2Z.act A v + SL2Z.act A w := by
  simp only [SL2Z.act]
  apply Prod.ext <;> simp <;> ring

theorem act_neg (A : SL2Z) (v : ℤ × ℤ) : SL2Z.act A (-v) = -SL2Z.act A v := by
  simp only [SL2Z.act]
  apply Prod.ext <;> simp <;> ring

theorem act_zero (A : SL2Z) : SL2Z.act A 0 = 0 := by
  simp [SL2Z.act]

theorem act_zpow_add (A : SL2Z) (m n : ℤ) (v : ℤ × ℤ) :
    SL2Z.act (SL2Z.zpow A (m + n)) v = SL2Z.act (SL2Z.zpow A m) (SL2Z.act (SL2Z.zpow A n) v) := by
  rw [act_eq, act_eq, act_eq, toM_zpow, toM_zpow, toM_zpow, zpow_add, actM_mul]

theorem act_zpow_zero (A : SL2Z) (v : ℤ × ℤ) : SL2Z.act (SL2Z.zpow A 0) v = v := by
  rw [act_eq, toM_zpow, zpow_zero, actM_one]

def tbMul (A : SL2Z) (x y : (ℤ × ℤ) × ℤ) : (ℤ × ℤ) × ℤ :=
  (x.1 + SL2Z.act (SL2Z.zpow A x.2) y.1, x.2 + y.2)

def tbInv (A : SL2Z) (x : (ℤ × ℤ) × ℤ) : (ℤ × ℤ) × ℤ :=
  (SL2Z.act (SL2Z.zpow A (-x.2)) (-x.1), -x.2)

theorem tbm_eq (A : SL2Z) (x y : (ℤ × ℤ) × ℤ) :
    tbMul A x y = (x.1 + SL2Z.act (SL2Z.zpow A x.2) y.1, x.2 + y.2) := rfl

theorem tbi_eq (A : SL2Z) (x : (ℤ × ℤ) × ℤ) :
    tbInv A x = (SL2Z.act (SL2Z.zpow A (-x.2)) (-x.1), -x.2) := rfl

def tbGrp (A : SL2Z) : Grp where
  Carrier := (ℤ × ℤ) × ℤ
  mul := tbMul A
  one := ((0, 0), 0)
  inv := tbInv A
  mul_assoc := fun x y z => by
    rw [tbm_eq, tbm_eq, tbm_eq, tbm_eq]
    dsimp only
    rw [act_add, ← act_zpow_add, add_assoc, add_assoc]
  one_mul := fun x => by
    rw [tbm_eq]
    show ((0 : ℤ × ℤ) + SL2Z.act (SL2Z.zpow A 0) x.1, 0 + x.2) = x
    rw [act_zpow_zero, zero_add, zero_add]
  mul_one := fun x => by
    rw [tbm_eq]
    show (x.1 + SL2Z.act (SL2Z.zpow A x.2) 0, x.2 + 0) = x
    rw [act_zero, add_zero, add_zero]
  inv_mul_cancel := fun x => by
    rw [tbm_eq, tbi_eq]
    dsimp only
    rw [← act_add, neg_add_cancel, act_zero, neg_add_cancel]
    rfl
  mul_inv_cancel := fun x => by
    rw [tbm_eq, tbi_eq]
    dsimp only
    rw [← act_zpow_add, add_neg_cancel, act_zpow_zero, add_neg_cancel]
    rfl

theorem tb_snd_mul (A : SL2Z) (x y : (tbGrp A).Carrier) : (x * y).2 = x.2 + y.2 := rfl
theorem tb_snd_inv (A : SL2Z) (x : (tbGrp A).Carrier) : (x⁻¹).2 = -x.2 := rfl

theorem tb_comm_flat' (A : SL2Z) (p q : (ℤ × ℤ) × ℤ) (hp : p.2 = 0) (hq : q.2 = 0) :
    tbMul A p q = tbMul A q p := by
  rw [tbm_eq, tbm_eq, hp, hq, act_zpow_zero, act_zpow_zero, add_comm p.1]

theorem tb_comm_flat (A : SL2Z) (p q : (tbGrp A).Carrier) (hp : p.2 = 0) (hq : q.2 = 0) :
    p * q = q * p := tb_comm_flat' A p q hp hq

theorem tb_vert (A : SL2Z) (a b : ℤ) :
    tbMul A ((0, 0), a) (tbInv A ((0, 0), b)) = ((0, 0), a - b) := by
  simp [tbMul, tbInv, SL2Z.act, sub_eq_add_neg]

theorem tb_vert_inv (A : SL2Z) (a : ℤ) : tbInv A ((0, 0), a) = ((0, 0), -a) := by
  simp [tbInv, SL2Z.act]

theorem tb_horiz (A : SL2Z) (c d : ℤ) :
    tbMul A ((c, 0), 0) (tbInv A ((d, 0), 0)) = ((c - d, 0), 0) := by
  simp only [tbm_eq, tbi_eq, neg_zero, act_zpow_zero]
  simp [sub_eq_add_neg]

theorem tb_e1 (A : SL2Z) (m : ℕ) (x : ℤ) :
    tbMul A ((0, 0), (m : ℤ)) ((x, 0), 0) = (SL2Z.act (SL2Z.powNat A m) (x, 0), (m : ℤ)) := by
  show ((0 : ℤ × ℤ) + SL2Z.act (SL2Z.zpow A (m : ℤ)) (x, 0), (m : ℤ) + 0) = _
  rw [zero_add, add_zero]
  rfl

theorem tb_e2 (A : SL2Z) (m : ℤ) (x : ℤ) :
    tbMul A ((x, 0), 0) ((0, 0), m) = ((x, 0), m) := by
  rw [tbm_eq]
  simp only [act_zpow_zero]
  simp

theorem comm_eq (G : Grp) (a b : G.Carrier) : comm G a b = a * b * (a⁻¹ * b⁻¹) := rfl

theorem cat_powNat_pos (k : ℕ) :
    0 ≤ (SL2Z.powNat catMap k).a ∧ 0 ≤ (SL2Z.powNat catMap k).b ∧
    0 ≤ (SL2Z.powNat catMap k).c ∧ 1 ≤ (SL2Z.powNat catMap k).d := by
  induction k with
  | zero => simp [SL2Z.powNat, SL2Z.one]
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    show 0 ≤ (SL2Z.powNat catMap k).a * 2 + (SL2Z.powNat catMap k).b * 1 ∧
      0 ≤ (SL2Z.powNat catMap k).a * 1 + (SL2Z.powNat catMap k).b * 1 ∧
      0 ≤ (SL2Z.powNat catMap k).c * 2 + (SL2Z.powNat catMap k).d * 1 ∧
      1 ≤ (SL2Z.powNat catMap k).c * 1 + (SL2Z.powNat catMap k).d * 1
    generalize SL2Z.powNat catMap k = P at h1 h2 h3 h4
    show 0 ≤ P.a * 2 + P.b * 1 ∧ 0 ≤ P.a * 1 + P.b * 1 ∧ 0 ≤ P.c * 2 + P.d * 1 ∧
      1 ≤ P.c * 1 + P.d * 1
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

theorem cat_c_pos (k : ℕ) : 1 ≤ (SL2Z.powNat catMap (k + 1)).c := by
  obtain ⟨_, _, h3, h4⟩ := cat_powNat_pos k
  show 1 ≤ (SL2Z.powNat catMap k).c * 2 + (SL2Z.powNat catMap k).d * 1
  generalize SL2Z.powNat catMap k = P at h3 h4
  nlinarith

theorem idx_mem (G : Grp) (H : Subgrp G) (t : G.Carrier → G.Carrier) (a b : G.Carrier)
    (ha : H.mem (G.mul a (G.inv (t a)))) (hb : H.mem (G.mul b (G.inv (t b)))) (hab : t a = t b) :
    H.mem (G.mul a (G.inv b)) := by
  have := H.mul_mem ha (H.inv_mem hb)
  have e : G.mul (G.mul a (G.inv (t a))) (G.inv (G.mul b (G.inv (t b)))) = G.mul a (G.inv b) := by
    show a * (t a)⁻¹ * (b * (t b)⁻¹)⁻¹ = a * b⁻¹
    rw [hab]; group
  rw [e] at this
  exact this

theorem not_virt_ab (n : ℕ) (H : Subgrp (tbGrp catMap)) (hH : HasFiniteIndex (tbGrp catMap) H n) :
    ¬ IsAbelianSubgrp (tbGrp catMap) H := by
  intro hab
  obtain ⟨hn, t, ht⟩ := hH
  choose f hf _ using ht
  let tt : (tbGrp catMap).Carrier → (tbGrp catMap).Carrier := fun g => t (f g)
  -- vertical element
  let zE : Fin (n + 1) → (tbGrp catMap).Carrier := fun m => ((0, 0), (m : ℤ))
  obtain ⟨a, b, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun m => f (zE m)) (by simp)
  have hz := idx_mem _ H tt (zE a) (zE b) (hf _) (hf _) (by simp only [tt]; rw [heq])
  have hzc : (tbGrp catMap).mul (zE a) ((tbGrp catMap).inv (zE b)) = ((0, 0), (a : ℤ) - b) :=
    tb_vert catMap _ _
  rw [hzc] at hz
  have hab' : ((a : ℕ) : ℤ) - b ≠ 0 := by
    intro h; apply hne; apply Fin.ext; omega
  have hz2 : ∃ m : ℕ, H.mem (((0, 0), ((m + 1 : ℕ) : ℤ)) : (tbGrp catMap).Carrier) := by
    rcases lt_or_gt_of_ne hab' with h | h
    · have := H.inv_mem hz
      have e : (tbGrp catMap).inv (((0, 0), (a : ℤ) - b) : (tbGrp catMap).Carrier) =
          ((0, 0), -((a : ℤ) - b)) := by
        exact tb_vert_inv catMap _
      rw [e] at this
      refine ⟨((b : ℤ) - a - 1).toNat, ?_⟩
      have hk : ((((b : ℤ) - a - 1).toNat + 1 : ℕ) : ℤ) = -((a : ℤ) - b) := by
        push_cast; rw [Int.toNat_of_nonneg (by omega)]; ring
      rw [hk]; exact this
    · refine ⟨((a : ℤ) - b - 1).toNat, ?_⟩
      have hk : ((((a : ℤ) - b - 1).toNat + 1 : ℕ) : ℤ) = (a : ℤ) - b := by
        push_cast; rw [Int.toNat_of_nonneg (by omega)]; ring
      rw [hk]; exact hz
  obtain ⟨m, hm⟩ := hz2
  -- horizontal element
  let xE : Fin (n + 1) → (tbGrp catMap).Carrier := fun i => (((i : ℤ), 0), 0)
  obtain ⟨c, d, hne2, heq2⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun m => f (xE m)) (by simp)
  have hx := idx_mem _ H tt (xE c) (xE d) (hf _) (hf _) (by simp only [tt]; rw [heq2])
  have hxc : (tbGrp catMap).mul (xE c) ((tbGrp catMap).inv (xE d)) = (((c : ℤ) - d, 0), 0) :=
    tb_horiz catMap _ _
  rw [hxc] at hx
  have hcd : ((c : ℕ) : ℤ) - d ≠ 0 := by
    intro h; apply hne2; apply Fin.ext; omega
  have := hab _ _ hm hx
  have e1 : (tbGrp catMap).mul (((0, 0), ((m + 1 : ℕ) : ℤ)) : (tbGrp catMap).Carrier)
      (((c : ℤ) - d, 0), 0) =
      (SL2Z.act (SL2Z.powNat catMap (m + 1)) ((c : ℤ) - d, 0), ((m + 1 : ℕ) : ℤ)) :=
    tb_e1 catMap _ _
  have e2 : (tbGrp catMap).mul (((c : ℤ) - d, 0), 0)
      (((0, 0), ((m + 1 : ℕ) : ℤ)) : (tbGrp catMap).Carrier) =
      (((c : ℤ) - d, 0), ((m + 1 : ℕ) : ℤ)) :=
    tb_e2 catMap _ _
  rw [e1, e2] at this
  have h2 := congrArg (fun p => p.1.2) this
  simp only [SL2Z.act, mul_zero, add_zero] at h2
  have hc := cat_c_pos m
  rcases mul_eq_zero.mp h2 with h | h
  · omega
  · exact hcd h

def evenSub (A : SL2Z) : Subgrp (tbGrp A) where
  mem := fun x => Even x.2
  one_mem := ⟨0, rfl⟩
  mul_mem := fun ha hb => Even.add ha hb
  inv_mem := fun ha => Even.neg ha

theorem act_even (A : SL2Z) (hA : A = SL2Z.one ∨ A = SL2Z.negOne) (n : ℤ) (hn : Even n)
    (v : ℤ × ℤ) : SL2Z.act (SL2Z.zpow A n) v = v := by
  rw [act_eq, toM_zpow]
  rcases hA with rfl | rfl
  · rw [toM_one, one_zpow, actM_one]
  · rw [toM_negOne, Even.neg_one_zpow hn, actM_one]

theorem tb_comm_even (A : SL2Z) (hA : A = SL2Z.one ∨ A = SL2Z.negOne) (a b : (ℤ × ℤ) × ℤ)
    (ha : Even a.2) (hb : Even b.2) : tbMul A a b = tbMul A b a := by
  rw [tbm_eq, tbm_eq, act_even A hA _ ha, act_even A hA _ hb, add_comm a.1, add_comm a.2]

theorem virt_ab (A : SL2Z) (hA : A = SL2Z.one ∨ A = SL2Z.negOne) :
    ∃ (n : ℕ) (H : Subgrp (tbGrp A)), HasFiniteIndex (tbGrp A) H n ∧
      IsAbelianSubgrp (tbGrp A) H := by
  refine ⟨2, evenSub A, ⟨by norm_num, fun i => ((0, 0), (i : ℤ)), ?_⟩, ?_⟩
  · intro x
    show ∃! i : Fin 2, Even (x.2 + -((i : ℕ) : ℤ))
    rcases Int.even_or_odd x.2 with h | h
    · refine ⟨0, by simpa using h, ?_⟩
      intro j hj
      fin_cases j
      · rfl
      · exfalso
        simp at hj
        rw [Int.even_add, even_neg] at hj
        rw [← Int.not_odd_iff_even] at h
        exact h (by simpa [parity_simps] using hj)
    · refine ⟨1, ?_, ?_⟩
      · simp
        rw [Int.even_add, even_neg]
        simp [Int.not_even_iff_odd.mpr h]
      · intro j hj
        fin_cases j
        · exfalso
          simp at hj
          rw [← Int.not_even_iff_odd] at h
          exact h hj
        · rfl
  · intro a b ha hb
    exact tb_comm_even A hA a b ha hb

theorem part4 (A : SL2Z) : ∃ (G : Grp) (toG : torusBundleCarrier → G.Carrier)
    (ofG : G.Carrier → torusBundleCarrier),
    (∀ x, ofG (toG x) = x) ∧
    (∀ y, toG (ofG y) = y) ∧
    (∀ x y, toG (torusBundleMul A x y) = G.mul (toG x) (toG y)) ∧
    (∀ x, toG (torusBundleInv A x) = G.inv (toG x)) ∧
    (A = catMap →
      (∀ a b c d : G.Carrier, comm G (comm G a b) (comm G c d) = G.one) ∧
      (∀ (n : ℕ) (H : Subgrp G), HasFiniteIndex G H n → ¬ IsAbelianSubgrp G H)) ∧
    ((A = SL2Z.one ∨ A = SL2Z.negOne) →
      ∃ (n : ℕ) (H : Subgrp G), HasFiniteIndex G H n ∧ IsAbelianSubgrp G H) := by
  refine ⟨tbGrp A, id, id, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, ?_,
    virt_ab A⟩
  rintro rfl
  refine ⟨?_, not_virt_ab⟩
  intro a b c d
  have h1 : (comm (tbGrp catMap) a b).2 = 0 := by
    rw [comm_eq, tb_snd_mul, tb_snd_mul, tb_snd_mul, tb_snd_inv, tb_snd_inv]; ring
  have h2 : (comm (tbGrp catMap) c d).2 = 0 := by
    rw [comm_eq, tb_snd_mul, tb_snd_mul, tb_snd_mul, tb_snd_inv, tb_snd_inv]; ring
  have hc := tb_comm_flat catMap _ _ h1 h2
  rw [comm_eq (tbGrp catMap) (comm _ a b)]
  show _ = (1 : (tbGrp catMap).Carrier)
  rw [hc]
  group

end P4

end OMA.S_mo_318869.Aux

open OMA.S_mo_318869 OMA.S_mo_318869.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_318869.main :=
  ⟨fun C₁ C₂ u v huv hv => part1 C₁ C₂ u v huv hv, part2, part3, part4⟩
