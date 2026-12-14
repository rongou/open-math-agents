import OMAStatements.S_mo_354755
import Mathlib

-- Problem: mo-354755
-- Upstream: https://mathoverflow.net/questions/354755
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_354755

open OMA.S_mo_354755
open scoped BigOperators

abbrev grpGroup (G : Grp) : Group G.Carrier where
  mul := G.mul
  one := G.one
  inv := G.inv
  mul_assoc := G.mul_assoc
  one_mul := G.one_mul
  mul_one := G.mul_one
  inv_mul_cancel := G.inv_mul

section Jordan

local instance (G : Grp) : Group G.Carrier := grpGroup G

theorem uniqueJD (G : JordanGrp) (g s u : G.grp.Carrier)
    (h : IsJordanDecomp G g s u) : s = G.sPart g ∧ u = G.uPart g := by
  obtain ⟨hs, hu, hmul, hc⟩ := h
  change s * u = g at hmul
  have hsu : Commute s u := hc
  have hgs : Commute g s := hmul ▸ (Commute.refl s).mul_left hsu.symm
  have hgu : Commute g u := hmul ▸ hsu.mul_left (Commute.refl u)
  have hSs : Commute (G.sPart g) s := G.sPart_comm_centralizer g s hgs.eq
  have hUu : Commute (G.uPart g) u := G.uPart_comm_centralizer g u hgu.eq
  have hj : G.sPart g * G.uPart g = g := G.jordan_mul g
  have heq : (G.sPart g)⁻¹ * s = G.uPart g * u⁻¹ := calc
    _ = (G.sPart g)⁻¹ * (s * u) * u⁻¹ := by group
    _ = (G.sPart g)⁻¹ * (G.sPart g * G.uPart g) * u⁻¹ := by rw [hmul, hj]
    _ = _ := by group
  have hss : G.isSemisimple ((G.sPart g)⁻¹ * s) :=
    G.ss_mul_comm _ _ (G.ss_inv _ (G.sPart_ss g)) hs hSs.inv_left.eq
  have huu : G.isUnipotent (G.uPart g * u⁻¹) :=
    G.unip_mul_comm _ _ (G.uPart_unip g) (G.unip_inv _ hu) hUu.inv_right.eq
  have he : (G.sPart g)⁻¹ * s = 1 :=
    G.ss_and_unip_eq_one _ hss (heq.symm ▸ huu)
  have hs' : s = G.sPart g := (eq_of_inv_mul_eq_one he).symm
  refine ⟨hs', ?_⟩
  apply mul_left_cancel (a := G.sPart g)
  rw [← hs', hmul, hs', hj]

theorem canonicalJD (G : JordanGrp) (g : G.grp.Carrier) :
    IsJordanDecomp G g (G.sPart g) (G.uPart g) :=
  ⟨G.sPart_ss g, G.uPart_unip g, G.jordan_mul g, G.jordan_comm g⟩

theorem mapJD (G H : JordanGrp) (f : GrpHom G.grp H.grp) (g s u : G.grp.Carrier)
    (h : IsJordanDecomp G g s u) (hs : H.isSemisimple (f.toFun s))
    (hu : H.isUnipotent (f.toFun u)) :
    IsJordanDecomp H (f.toFun g) (f.toFun s) (f.toFun u) := by
  refine ⟨hs, hu, ?_, ?_⟩
  · rw [← f.map_mul, h.2.2.1]
  · rw [← f.map_mul, ← f.map_mul, h.2.2.2]

theorem functorJD (G H : JordanGrp) (ψ : JordanHom G H) (g : G.grp.Carrier) :
    ψ.hom.toFun (G.sPart g) = H.sPart (ψ.hom.toFun g) ∧
    ψ.hom.toFun (G.uPart g) = H.uPart (ψ.hom.toFun g) :=
  uniqueJD _ _ _ _ (mapJD _ _ _ _ _ _ (canonicalJD G g)
    (ψ.map_ss _ (G.sPart_ss g)) (ψ.map_unip _ (G.uPart_unip g)))

theorem ss_iff_uPart (G : JordanGrp) (g : G.grp.Carrier) :
    G.isSemisimple g ↔ G.uPart g = G.grp.one := by
  constructor
  · intro h
    exact (uniqueJD G g g 1 ⟨h, G.unip_one, mul_one g,
      (mul_one g).trans (one_mul g).symm⟩).2.symm
  · intro h
    have hj : G.sPart g * G.uPart g = g := G.jordan_mul g
    change G.uPart g = 1 at h
    rw [h, mul_one] at hj
    exact hj ▸ G.sPart_ss g

theorem unip_iff_sPart (G : JordanGrp) (g : G.grp.Carrier) :
    G.isUnipotent g ↔ G.sPart g = G.grp.one := by
  constructor
  · intro h
    exact (uniqueJD G g 1 g ⟨G.ss_one, h, one_mul g,
      (one_mul g).trans (mul_one g).symm⟩).1.symm
  · intro h
    have hj : G.sPart g * G.uPart g = g := G.jordan_mul g
    change G.sPart g = 1 at h
    rw [h, one_mul] at hj
    exact hj ▸ G.uPart_unip g

theorem centralJD (G : ReductiveGrp) (z x : G.base.grp.Carrier)
    (hz : G.inZ z) :
    IsJordanDecomp G.base (G.base.grp.mul z x)
      (G.base.grp.mul z (G.base.sPart x)) (G.base.uPart x) := by
  have hZs : Commute z (G.base.sPart x) := G.Z_central z _ hz
  have hZu : Commute z (G.base.uPart x) := G.Z_central z _ hz
  have hsu : Commute (G.base.sPart x) (G.base.uPart x) := G.base.jordan_comm x
  refine ⟨G.base.ss_mul_comm _ _ (G.Z_ss z hz) (G.base.sPart_ss x) hZs.eq,
    G.base.uPart_unip x, ?_, (hZu.mul_left hsu).eq⟩
  change (z * G.base.sPart x) * G.base.uPart x = z * x
  rw [mul_assoc]
  exact congrArg (z * ·) (G.base.jordan_mul x)

theorem redParts (G : ReductiveGrp) (g z x : G.base.grp.Carrier)
    (hz : G.inZ z) (hx : G.inS x) (he : G.base.grp.mul z x = g) :
    G.base.sPart g = G.base.grp.mul z (G.base.sPart x) ∧
    G.base.uPart g = G.base.uPart x ∧ (G.base.isUnipotent g → G.inS g) := by
  obtain ⟨hs, hu⟩ := uniqueJD G.base g _ _ (he ▸ centralJD G z x hz)
  refine ⟨hs.symm, hu.symm, ?_⟩
  intro h
  have hj : G.base.sPart g * G.base.uPart g = g := G.base.jordan_mul g
  have hone : G.base.sPart g = 1 := (unip_iff_sPart G.base g).mp h
  rw [hone, one_mul, ← hu] at hj
  exact hj ▸ G.S_closed_uPart x hx

theorem redMap (G₁ G₂ : ReductiveGrp) (φ : GrpIso G₁.base.grp G₂.base.grp)
    (hZ : ∀ z, G₁.inZ z → G₂.inZ (φ.toHom.toFun z))
    (hS : ∀ x, G₁.inS x → G₁.base.isSemisimple x → G₂.base.isSemisimple (φ.toHom.toFun x))
    (hU : ∀ x, G₁.inS x → G₁.base.isUnipotent x → G₂.base.isUnipotent (φ.toHom.toFun x)) :
    (∀ g, G₁.base.isSemisimple g ↔ G₂.base.isSemisimple (φ.toHom.toFun g)) ∧
    (∀ g, G₁.base.isUnipotent g ↔ G₂.base.isUnipotent (φ.toHom.toFun g)) ∧
    (∀ g s u, IsJordanDecomp G₁.base g s u →
        IsJordanDecomp G₂.base (φ.toHom.toFun g) (φ.toHom.toFun s) (φ.toHom.toFun u)) := by
  have hparts : ∀ g, φ.toHom.toFun (G₁.base.sPart g) = G₂.base.sPart (φ.toHom.toFun g) ∧
      φ.toHom.toFun (G₁.base.uPart g) = G₂.base.uPart (φ.toHom.toFun g) := by
    intro g
    obtain ⟨z, x, hz, hx, he⟩ := G₁.decomp g
    obtain ⟨hs, hu, _⟩ := redParts G₁ g z x hz hx he
    have hss : G₂.base.isSemisimple (φ.toHom.toFun (G₁.base.sPart g)) := by
      rw [hs, φ.toHom.map_mul]
      exact G₂.base.ss_mul_comm _ _ (G₂.Z_ss _ (hZ z hz))
        (hS _ (G₁.S_closed_sPart x hx) (G₁.base.sPart_ss x)) (G₂.Z_central _ _ (hZ z hz))
    have huu : G₂.base.isUnipotent (φ.toHom.toFun (G₁.base.uPart g)) := by
      rw [hu]
      exact hU _ (G₁.S_closed_uPart x hx) (G₁.base.uPart_unip x)
    exact uniqueJD _ _ _ _ (mapJD _ _ _ _ _ _ (canonicalJD _ _) hss huu)
  have hinj : Function.Injective φ.toHom.toFun := fun a b h =>
    (φ.left_inv a).symm.trans ((congrArg φ.invHom.toFun h).trans (φ.left_inv b))
  have hOne (x : G₁.base.grp.Carrier) :
      x = G₁.base.grp.one ↔ φ.toHom.toFun x = G₂.base.grp.one := by
    rw [← φ.toHom.map_one]
    exact ⟨congrArg _, fun h => hinj h⟩
  have hs (g : G₁.base.grp.Carrier) :
      G₁.base.isSemisimple g ↔ G₂.base.isSemisimple (φ.toHom.toFun g) := by
    rw [ss_iff_uPart, ss_iff_uPart, ← (hparts g).2]
    exact hOne _
  have hu (g : G₁.base.grp.Carrier) :
      G₁.base.isUnipotent g ↔ G₂.base.isUnipotent (φ.toHom.toFun g) := by
    rw [unip_iff_sPart, unip_iff_sPart, ← (hparts g).1]
    exact hOne _
  refine ⟨hs, hu, ?_⟩
  intro g s u h
  exact mapJD _ _ _ _ _ _ h ((hs s).mp h.1) ((hu u).mp h.2.1)

end Jordan

section Torus

local instance (A : AbGrp) : CommGroup A.grp.Carrier :=
  { grpGroup A.grp with mul_comm := A.mul_comm }

theorem abPow_eq (A : AbGrp) (a : A.grp.Carrier) (k : ℕ) :
    abPow A a k = a ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [abPow, pow_succ, ih]
    rfl

theorem abZPow_eq (A : AbGrp) (a : A.grp.Carrier) (k : ℤ) :
    abZPow A a k = a ^ k := by
  cases k with
  | ofNat k => exact abPow_eq A a k
  | negSucc k =>
    change (abPow A a (k + 1))⁻¹ = (a ^ (k + 1))⁻¹
    rw [abPow_eq]

theorem finProd_eq (A : AbGrp) {n : ℕ} (f : Fin n → A.grp.Carrier) :
    finProd A f = ∏ i, f i := by
  induction n with
  | zero => simp [finProd]; rfl
  | succ n ih =>
    rw [finProd, Fin.prod_univ_castSucc, ih]
    rfl

theorem intSum_eq {n : ℕ} (f : Fin n → ℤ) :
    intSum f = ∑ i, f i := by
  induction n with
  | zero => simp [intSum]
  | succ n ih => rw [intSum, Fin.sum_univ_castSucc, ih]

theorem monomial_eq (A : AbGrp) {n : ℕ} (M : Fin n → Fin n → ℤ)
    (z : Fin n → A.grp.Carrier) (i : Fin n) :
    monomialMap A M z i = ∏ j, z j ^ M i j := by
  simp only [monomialMap, finProd_eq, abZPow_eq]

theorem zpow_sum_aux {C : Type*} [CommGroup C] {ι : Type*} (s : Finset ι)
    (a : C) (f : ι → ℤ) : a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.prod_insert hb, zpow_add, ih]

theorem monomial_comp (A : AbGrp) {n : ℕ} (M N : Fin n → Fin n → ℤ)
    (z : Fin n → A.grp.Carrier) :
    monomialMap A M (monomialMap A N z) = monomialMap A (matMul M N) z := by
  funext i
  simp only [monomial_eq, matMul, intSum_eq, zpow_sum_aux, ← Finset.prod_zpow, ← zpow_mul]
  rw [Finset.prod_comm]
  congr 1
  funext k
  congr 1
  funext j
  rw [mul_comm]

theorem monomial_id (A : AbGrp) {n : ℕ} (z : Fin n → A.grp.Carrier) :
    monomialMap A (matId n) z = z := by
  funext i
  rw [monomial_eq]
  rw [Finset.prod_eq_single i]
  · simp [matId]
  · intro b hb hne
    simp [matId, Ne.symm hne]
  · simp

def monomialHom (A : AbGrp) {n : ℕ} (M : Fin n → Fin n → ℤ) :
    GrpHom (torusGrp A n) (torusGrp A n) where
  toFun := monomialMap A M
  map_one := by
    funext i
    change monomialMap A M (fun _ => (1 : A.grp.Carrier)) i = 1
    simp [monomial_eq]
  map_mul := by
    intro z w
    change (Fin n → A.grp.Carrier) at z w
    funext i
    change monomialMap A M (fun j => z j * w j) i =
      monomialMap A M z i * monomialMap A M w i
    simp only [monomial_eq, mul_zpow, Finset.prod_mul_distrib]

theorem monomialIso (A : AbGrp) (n : ℕ) (M : GLZ n) :
    ∃ Φ : GrpIso (torusGrp A n) (torusGrp A n),
      (∀ z, Φ.toHom.toFun z = monomialMap A M.mat z) ∧
      (∀ z, Φ.invHom.toFun z = monomialMap A M.invMat z) := by
  refine ⟨⟨monomialHom A M.mat, monomialHom A M.invMat, ?_, ?_⟩, ?_, ?_⟩
  · intro z
    change (Fin n → A.grp.Carrier) at z
    change monomialMap A M.invMat (monomialMap A M.mat z) = z
    rw [monomial_comp, M.inv_mul, monomial_id]
  · intro z
    change (Fin n → A.grp.Carrier) at z
    change monomialMap A M.mat (monomialMap A M.invMat z) = z
    rw [monomial_comp, M.mul_inv, monomial_id]
  · intro z
    rfl
  · intro z
    rfl

end Torus


abbrev grpOf (C : Type) [Group C] : Grp where
  Carrier := C
  one := 1
  mul := (· * ·)
  inv := Inv.inv
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  inv_mul := inv_mul_cancel
  mul_inv := mul_inv_cancel

abbrev allUnip (C : Type) [Group C] : JordanGrp where
  grp := grpOf C
  isSemisimple := fun x => x = 1
  isUnipotent := fun _ => True
  ss_one := rfl
  unip_one := trivial
  ss_inv := by
    intro s h
    change s⁻¹ = 1
    change s = 1 at h
    simp [h]
  unip_inv := by intros; trivial
  ss_mul_comm := by
    intro s t hs ht _
    change s * t = 1
    change s = 1 at hs
    change t = 1 at ht
    simp [hs, ht]
  unip_mul_comm := by intros; trivial
  ss_and_unip_eq_one := fun _ h _ => h
  sPart := fun _ => 1
  uPart := id
  sPart_ss := fun _ => rfl
  uPart_unip := fun _ => trivial
  jordan_mul := one_mul
  jordan_comm := fun g => (one_mul g).trans (mul_one g).symm
  sPart_comm_centralizer := fun _ h _ => (one_mul h).trans (mul_one h).symm
  uPart_comm_centralizer := fun _ _ h => h

abbrev allSS (C : Type) [Group C] : JordanGrp where
  grp := grpOf C
  isSemisimple := fun _ => True
  isUnipotent := fun x => x = 1
  ss_one := trivial
  unip_one := rfl
  ss_inv := by intros; trivial
  unip_inv := by
    intro s h
    change s⁻¹ = 1
    change s = 1 at h
    simp [h]
  ss_mul_comm := by intros; trivial
  unip_mul_comm := by
    intro s t hs ht _
    change s * t = 1
    change s = 1 at hs
    change t = 1 at ht
    simp [hs, ht]
  ss_and_unip_eq_one := fun _ _ h => h
  sPart := id
  uPart := fun _ => 1
  sPart_ss := fun _ => trivial
  uPart_unip := fun _ => rfl
  jordan_mul := mul_one
  jordan_comm := fun g => (mul_one g).trans (one_mul g).symm
  sPart_comm_centralizer := fun _ _ h => h
  uPart_comm_centralizer := fun _ h _ => (one_mul h).trans (mul_one h).symm

abbrev exampleHom :
    GrpHom (allUnip (Multiplicative (ℤ × ℤ))).grp (allSS (Multiplicative ℤ)).grp where
  toFun := fun (x : Multiplicative (ℤ × ℤ)) => Multiplicative.ofAdd (Multiplicative.toAdd x).1
  map_one := rfl
  map_mul := by intros; rfl

theorem badHomExists :
    ∃ (G₁ G₂ : JordanGrp) (φ : GrpHom G₁.grp G₂.grp) (k u : G₁.grp.Carrier),
      (∀ y : G₂.grp.Carrier, ∃ x : G₁.grp.Carrier, φ.toFun x = y) ∧
      k ≠ G₁.grp.one ∧ φ.toFun k = G₂.grp.one ∧
      G₁.isUnipotent u ∧ u ≠ G₁.grp.one ∧
      G₂.isSemisimple (φ.toFun u) ∧ φ.toFun u ≠ G₂.grp.one ∧
      ¬ G₂.isUnipotent (φ.toFun u) := by
  refine ⟨allUnip (Multiplicative (ℤ × ℤ)), allSS (Multiplicative ℤ), exampleHom,
    Multiplicative.ofAdd ((0, 1) : ℤ × ℤ), Multiplicative.ofAdd ((1, 0) : ℤ × ℤ),
    ?_, ?_, rfl, trivial, ?_, trivial, ?_, ?_⟩
  · intro y
    exact ⟨Multiplicative.ofAdd (Multiplicative.toAdd y, 0), rfl⟩
  · change ((0, 1) : ℤ × ℤ) ≠ (0, 0)
    decide
  · change ((1, 0) : ℤ × ℤ) ≠ (0, 0)
    decide
  · change (1 : ℤ) ≠ 0
    decide
  · change (1 : ℤ) ≠ 0
    decide

end OMA.Aux_mo_354755

theorem OMA.solution : type_of% @OMA.S_mo_354755.main := by
  exact ⟨OMA.Aux_mo_354755.uniqueJD, OMA.Aux_mo_354755.functorJD,
    OMA.Aux_mo_354755.monomialIso, OMA.Aux_mo_354755.redMap,
    OMA.Aux_mo_354755.redParts, OMA.Aux_mo_354755.badHomExists⟩
