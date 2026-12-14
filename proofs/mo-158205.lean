import OMAStatements.S_mo_158205
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_158205

namespace OMA.X158205

instance kAdd (k : FieldStruct) : Add k.Carrier := ⟨k.add⟩
instance kMul (k : FieldStruct) : Mul k.Carrier := ⟨k.mul⟩
instance kNeg (k : FieldStruct) : Neg k.Carrier := ⟨k.neg⟩
instance kZero (k : FieldStruct) : Zero k.Carrier := ⟨k.zero⟩
instance kOne (k : FieldStruct) : One k.Carrier := ⟨k.one⟩
open Classical in
noncomputable instance kInv (k : FieldStruct) : Inv k.Carrier :=
  ⟨fun a => if a = k.zero then k.zero else k.inv a⟩

open Classical in
noncomputable instance kField (k : FieldStruct) : Field k.Carrier :=
  Field.ofMinimalAxioms k.Carrier k.add_assoc k.zero_add k.add_left_neg k.mul_assoc k.mul_comm
    k.one_mul (fun a ha => by
      show k.mul a (if a = k.zero then k.zero else k.inv a) = k.one
      rw [if_neg (show ¬ a = k.zero from ha)]; exact k.mul_inv_cancel a ha)
    (by show (if k.zero = k.zero then k.zero else k.inv k.zero) = k.zero; rw [if_pos rfl])
    k.left_distrib ⟨k.zero, k.one, k.zero_ne_one⟩

lemma k_add (k : FieldStruct) (a b : k.Carrier) : k.add a b = a + b := rfl
lemma k_mul (k : FieldStruct) (a b : k.Carrier) : k.mul a b = a * b := rfl
lemma k_neg (k : FieldStruct) (a : k.Carrier) : k.neg a = -a := rfl
lemma k_zero (k : FieldStruct) : k.zero = 0 := rfl
lemma k_one (k : FieldStruct) : k.one = 1 := rfl

lemma fieldOfNat_eq (k : FieldStruct) (n : ℕ) : fieldOfNat k n = (n : k.Carrier) := by
  induction n with
  | zero => simp [fieldOfNat, k_zero]
  | succ n ih => rw [fieldOfNat, ih, k_add, k_one]; push_cast; rfl

lemma charZero_of (k : FieldStruct) (hk : IsCharZero k) : CharZero k.Carrier := by
  refine charZero_of_inj_zero (fun n hn => ?_)
  by_contra h
  exact hk n (Nat.pos_of_ne_zero h) (by rw [fieldOfNat_eq, hn]; rfl)

lemma signK_eq (k : FieldStruct) (m : ℕ) : signK k m = (-1 : k.Carrier) ^ m := by
  unfold signK
  rcases Nat.even_or_odd m with h | h
  · rw [if_pos (Nat.even_iff.1 h), h.neg_one_pow]; rfl
  · rw [if_neg (by rw [Nat.odd_iff] at h; omega), h.neg_one_pow]; rfl

/-! ### Sign bridge -/

lemma finCount_eq {n : ℕ} (p : Fin n → Bool) :
    finCount p = ∑ i, (if p i = true then 1 else 0) := by
  induction n with
  | zero => simp [finCount]
  | succ n ih => rw [finCount, ih, Fin.sum_univ_succ]

lemma foldl_eq {α : Type} (c : α → ℕ) (l : List α) (a : ℕ) :
    l.foldl (fun acc i => acc + c i) a = a + (l.map c).sum := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => simp [ih]; ring

lemma invCount_eq {n : ℕ} (π : Fin n ≃ Fin n) :
    invCount π = ((Finset.univ : Finset (Fin n × Fin n)).filter
      (fun p => p.1 < p.2 ∧ π p.2 < π p.1)).card := by
  unfold invCount
  rw [foldl_eq, zero_add, ← Fin.sum_univ_def, Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [finCount_eq]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases h : i < j ∧ π j < π i
  · rw [if_pos h]
    exact if_pos (decide_eq_true (show (i : ℕ) < j ∧ ((π j : Fin n) : ℕ) < π i from h))
  · rw [if_neg h]
    exact if_neg (fun h' => h (of_decide_eq_true h'))

lemma signAux_eq_pow {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Equiv.Perm.signAux π = (-1) ^ (((Finset.univ : Finset (Fin n × Fin n)).filter
      (fun p => p.1 < p.2 ∧ π p.2 < π p.1)).card) := by
  unfold Equiv.Perm.signAux
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  congr 1
  refine Finset.card_bij (fun a _ => (a.2, a.1)) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Equiv.Perm.mem_finPairsLT] at ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨ha.1, lt_of_le_of_ne ha.2 (fun h => ?_)⟩
    exact absurd (π.injective h) (ne_of_gt ha.1)
  · rintro ⟨a1, a2⟩ _ ⟨b1, b2⟩ _ h
    simp only [Prod.mk.injEq] at h
    rw [h.1, h.2]
  · rintro ⟨i, j⟩ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    refine ⟨⟨j, i⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Equiv.Perm.mem_finPairsLT]
    exact ⟨h.1, le_of_lt h.2⟩

lemma sign_eq_signAux {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign π = Equiv.Perm.signAux π := by
  induction π using Equiv.Perm.swap_induction_on with
  | one => simp
  | swap_mul f x y hxy ih =>
    rw [Equiv.Perm.sign_mul, Equiv.Perm.signAux_mul, ih, Equiv.Perm.sign_swap hxy,
      Equiv.Perm.signAux_swap hxy]

lemma permSignK_eq (k : FieldStruct) {n : ℕ} (π : Fin n ≃ Fin n) :
    permSignK k π = ((Equiv.Perm.sign π : ℤ) : k.Carrier) := by
  unfold permSignK
  rw [signK_eq, sign_eq_signAux, signAux_eq_pow, ← invCount_eq]
  push_cast
  rfl

/-! ### Vector space bridges -/

noncomputable def kv (k : FieldStruct) (M : Type) [AddCommGroup M] [Module k.Carrier M] : KVec k where
  Carrier := M
  zero := 0
  add := (· + ·)
  neg := Neg.neg
  smul := (· • ·)
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_left_neg := neg_add_cancel
  smul_add := smul_add
  add_smul := add_smul
  smul_smul := mul_smul
  one_smul := fun x => one_smul _ x

noncomputable def lm {k : FieldStruct} {M N : Type} [AddCommGroup M] [Module k.Carrier M] [AddCommGroup N]
    [Module k.Carrier N] (f : M →ₗ[k.Carrier] N) : LinMap (kv k M) (kv k N) where
  toFun := f
  map_zero := f.map_zero
  map_add := f.map_add
  map_neg := f.map_neg
  map_smul := f.map_smul

abbrev KV {k : FieldStruct} (V : KVec k) : Type := V.Carrier

instance KVadd {k : FieldStruct} (V : KVec k) : Add (KV V) := ⟨V.add⟩
instance KVzero {k : FieldStruct} (V : KVec k) : Zero (KV V) := ⟨V.zero⟩
instance KVneg {k : FieldStruct} (V : KVec k) : Neg (KV V) := ⟨V.neg⟩

instance KVacg {k : FieldStruct} (V : KVec k) : AddCommGroup (KV V) where
  add_assoc := V.add_assoc
  zero_add := V.zero_add
  add_zero := fun a => by
    show V.add a V.zero = a
    rw [V.add_comm]; exact V.zero_add a
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel := V.add_left_neg
  add_comm := V.add_comm

lemma KV_add {k : FieldStruct} (V : KVec k) (a b : KV V) : V.add a b = a + b := rfl

instance KVmod {k : FieldStruct} (V : KVec k) : Module k.Carrier (KV V) where
  smul := V.smul
  one_smul := V.one_smul
  mul_smul := V.smul_smul
  smul_zero := fun c => by
    have h := V.smul_add c V.zero V.zero
    rw [V.zero_add] at h
    change (V.smul c V.zero : KV V) = V.smul c V.zero + V.smul c V.zero at h
    exact (add_eq_left.mp h.symm)
  smul_add := V.smul_add
  add_smul := V.add_smul
  zero_smul := fun x => by
    have h := V.add_smul k.zero k.zero x
    rw [k.zero_add] at h
    change (V.smul k.zero x : KV V) = V.smul k.zero x + V.smul k.zero x at h
    exact (add_eq_left.mp h.symm)

noncomputable def toLin {k : FieldStruct} {M : Type} [AddCommGroup M] [Module k.Carrier M] {V : KVec k}
    (L : LinMap (kv k M) V) : M →ₗ[k.Carrier] KV V where
  toFun := L.toFun
  map_add' := L.map_add
  map_smul' := L.map_smul

noncomputable def ofLin {k : FieldStruct} {M : Type} [AddCommGroup M] [Module k.Carrier M] {V : KVec k}
    (f : M →ₗ[k.Carrier] KV V) : LinMap (kv k M) V where
  toFun := f
  map_zero := f.map_zero
  map_add := f.map_add
  map_neg := f.map_neg
  map_smul := f.map_smul

lemma LinMap_ext {k : FieldStruct} {V W : KVec k} (L1 L2 : LinMap V W)
    (h : ∀ x, L1.toFun x = L2.toFun x) : L1 = L2 := by
  cases L1; cases L2
  simp only [LinMap.mk.injEq]
  funext x; exact h x

lemma finSum_eq {k : FieldStruct} {M : Type} [AddCommGroup M] [Module k.Carrier M] {n : ℕ}
    (f : Fin n → M) : finSum (kv k M) f = ∑ i, f i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Fin.sum_univ_succ, ← ih]; rfl

/-! ### Chains -/

abbrev Ch (k : FieldStruct) (X : SymSimplicialSet) (n : ℕ) := X.obj n →₀ k.Carrier

lemma faceMap_eq {n : ℕ} (i : Fin (n + 1)) : faceMap i = i.succAbove := by
  funext j
  unfold faceMap
  apply Fin.ext
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> simp

noncomputable def dX (k : FieldStruct) (X : SymSimplicialSet) (n : ℕ) :
    Ch k X (n + 1) →ₗ[k.Carrier] Ch k X n :=
  Finsupp.linearCombination k.Carrier (fun σ => ∑ i : Fin (n + 2),
    ((-1 : k.Carrier) ^ (i : ℕ)) • Finsupp.single (X.map (faceMap i) σ) (1 : k.Carrier))

lemma dX_single (k : FieldStruct) (X : SymSimplicialSet) (n : ℕ) (σ : X.obj (n + 1)) :
    dX k X n (Finsupp.single σ 1) = ∑ i : Fin (n + 2),
    ((-1 : k.Carrier) ^ (i : ℕ)) • Finsupp.single (X.map (faceMap i) σ) (1 : k.Carrier) := by
  simp [dX]

lemma succAbove_predAbove_val {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) :
    ((i.succAbove j : ℕ) = if (j : ℕ) < (i : ℕ) then (j : ℕ) else (j : ℕ) + 1) ∧
    ((j.predAbove i : ℕ) = if (j : ℕ) < (i : ℕ) then (i : ℕ) - 1 else (i : ℕ)) := by
  simp only [Fin.succAbove, Fin.predAbove, Fin.lt_def, Fin.val_castSucc, apply_dite Fin.val,
    Fin.val_pred, Fin.coe_castPred, dite_eq_ite, apply_ite Fin.val, Fin.val_succ]
  refine ⟨?_, ?_⟩ <;> trivial

lemma dd_sum {k : FieldStruct} {M : Type} [AddCommGroup M] [Module k.Carrier M] (n : ℕ)
    (F : (Fin (n + 1) → Fin (n + 3)) → M) :
    ∑ i : Fin (n + 3), ∑ j : Fin (n + 2),
      ((-1 : k.Carrier) ^ (i : ℕ) * (-1) ^ (j : ℕ)) • F (faceMap i ∘ faceMap j) = 0 := by
  rw [← Finset.sum_product']
  refine Finset.sum_involution (fun p _ => (p.1.succAbove p.2, p.2.predAbove p.1)) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ _
    simp only [faceMap_eq]
    have hc : (i.succAbove j).succAbove ∘ (j.predAbove i).succAbove = i.succAbove ∘ j.succAbove := by
      funext m; exact Fin.succAbove_succAbove_succAbove_predAbove i j m
    rw [hc, ← add_smul]
    convert zero_smul k.Carrier (F (i.succAbove ∘ j.succAbove)) using 2
    obtain ⟨h1, h2⟩ := succAbove_predAbove_val i j
    rw [← pow_add, ← pow_add, h1, h2]
    split_ifs with h
    · have hi : 1 ≤ (i : ℕ) := by omega
      have : (i : ℕ) + j = (j + (i - 1)) + 1 := by omega
      rw [this, pow_succ]; ring
    · have : (j : ℕ) + 1 + i = (i + j) + 1 := by omega
      rw [this, pow_succ]; ring
  · rintro ⟨i, j⟩ _ _ h
    simp only [Prod.mk.injEq] at h
    exact Fin.succAbove_ne i j h.1
  · intro p _; exact Finset.mem_univ _
  · rintro ⟨i, j⟩ _
    simp only [Prod.mk.injEq]
    refine ⟨Fin.succAbove_succAbove_predAbove i j, ?_⟩
    apply Fin.ext
    obtain ⟨h1, h2⟩ := succAbove_predAbove_val i j
    obtain ⟨h3, h4⟩ := succAbove_predAbove_val (i.succAbove j) (j.predAbove i)
    rw [h4, h1, h2]
    split_ifs <;> omega

lemma dX_dX (k : FieldStruct) (X : SymSimplicialSet) (n : ℕ) :
    (dX k X n).comp (dX k X (n + 1)) = 0 := by
  apply Finsupp.lhom_ext'
  intro σ
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply]
  rw [dX_single, map_sum]
  simp only [map_smul, dX_single, Finset.smul_sum, smul_smul]
  have := dd_sum (k := k) n (fun f => Finsupp.single (X.map f σ) (1 : k.Carrier))
  rw [← this]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [X.map_comp]

/-! ### Antisymmetrization -/

noncomputable def sgnK (k : FieldStruct) {n : ℕ} (π : Equiv.Perm (Fin n)) : k.Carrier :=
  ((Equiv.Perm.sign π : ℤ) : k.Carrier)

lemma sgnK_mul (k : FieldStruct) {n : ℕ} (π ρ : Equiv.Perm (Fin n)) :
    sgnK k (π * ρ) = sgnK k π * sgnK k ρ := by
  simp [sgnK, Equiv.Perm.sign_mul]

lemma sgnK_sq (k : FieldStruct) {n : ℕ} (π : Equiv.Perm (Fin n)) :
    sgnK k π * sgnK k π = 1 := by
  unfold sgnK
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp

noncomputable def cF (k : FieldStruct) (n : ℕ) : k.Carrier := ((Nat.factorial (n + 1) : k.Carrier))⁻¹

noncomputable def AltX (k : FieldStruct) (X : SymSimplicialSet) (n : ℕ) :
    Ch k X n →ₗ[k.Carrier] Ch k X n :=
  Finsupp.linearCombination k.Carrier (fun σ => cF k n • ∑ π : Equiv.Perm (Fin (n + 1)),
    sgnK k π • Finsupp.single (X.map π σ) (1 : k.Carrier))

lemma AltX_single (k : FieldStruct) (X : SymSimplicialSet) (n : ℕ) (σ : X.obj n) :
    AltX k X n (Finsupp.single σ 1) = cF k n • ∑ π : Equiv.Perm (Fin (n + 1)),
    sgnK k π • Finsupp.single (X.map π σ) (1 : k.Carrier) := by
  simp [AltX]

lemma AltX_equiv (k : FieldStruct) (X : SymSimplicialSet) (n : ℕ) (σ : X.obj n)
    (π : Equiv.Perm (Fin (n + 1))) :
    AltX k X n (Finsupp.single (X.map π σ) 1) = sgnK k π • AltX k X n (Finsupp.single σ 1) := by
  have h : ∀ ρ : Equiv.Perm (Fin (n + 1)), sgnK k ρ • Finsupp.single (X.map ρ (X.map π σ)) (1 : k.Carrier) =
      sgnK k π • (sgnK k (π * ρ) • Finsupp.single (X.map ⇑(π * ρ) σ) (1 : k.Carrier)) := by
    intro ρ
    rw [smul_smul, sgnK_mul, ← mul_assoc, sgnK_sq, one_mul, Equiv.Perm.coe_mul, X.map_comp]
  have key : ∑ ρ : Equiv.Perm (Fin (n + 1)), sgnK k ρ • Finsupp.single (X.map ρ (X.map π σ)) (1 : k.Carrier) =
      sgnK k π • ∑ τ : Equiv.Perm (Fin (n + 1)), sgnK k τ • Finsupp.single (X.map τ σ) (1 : k.Carrier) := by
    simp_rw [h]
    rw [← Finset.smul_sum]
    congr 1
    exact Equiv.sum_comp (Equiv.mulLeft π) (fun τ => sgnK k τ • Finsupp.single (X.map ⇑τ σ) (1 : k.Carrier))
  rw [AltX_single, AltX_single, key, smul_comm]

lemma card_perm_ne (k : FieldStruct) [CharZero k.Carrier] (n : ℕ) :
    ((Nat.factorial (n + 1) : ℕ) : k.Carrier) ≠ 0 := by
  exact_mod_cast (Nat.factorial_pos _).ne'

lemma AltX_idem (k : FieldStruct) [CharZero k.Carrier] (X : SymSimplicialSet) (n : ℕ) :
    (AltX k X n).comp (AltX k X n) = AltX k X n := by
  apply Finsupp.lhom_ext'
  intro σ
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  conv_lhs => rw [AltX_single]
  simp only [map_smul, map_sum, AltX_equiv, smul_smul, sgnK_sq, one_smul]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul k.Carrier, smul_smul, cF, inv_mul_cancel₀ (card_perm_ne k n), one_smul]

lemma AltX_zero (k : FieldStruct) (X : SymSimplicialSet) (c : Ch k X 0) : AltX k X 0 c = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb]
  | single σ a =>
    rw [← mul_one a, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, AltX_single]
    congr 1
    have h1 : ∀ π : Equiv.Perm (Fin (0 + 1)), π = 1 := fun π =>
      Equiv.ext (fun x => by
        apply Fin.ext
        have h2 := (π x).isLt
        have h3 := ((1 : Equiv.Perm (Fin (0 + 1))) x).isLt
        omega)
    rw [Fintype.sum_eq_single 1 (fun π hπ => absurd (h1 π) hπ)]
    rw [Equiv.Perm.coe_one, X.map_id]
    simp [cF, sgnK]

/-! ### Reindexing permutations against faces -/

noncomputable def Φ {n : ℕ} (i : Fin (n + 2)) (p : Fin (n + 2) × Equiv.Perm (Fin (n + 1))) :
    Equiv.Perm (Fin (n + 2)) :=
  (Fin.cycleRange p.1).symm * Equiv.Perm.decomposeFin.symm (0, p.2) * Fin.cycleRange i

lemma Φ_apply_i {n : ℕ} (i : Fin (n + 2)) (p : Fin (n + 2) × Equiv.Perm (Fin (n + 1))) :
    Φ i p i = p.1 := by
  simp [Φ, Equiv.Perm.coe_mul, Fin.cycleRange_self]

lemma Φ_comp {n : ℕ} (i : Fin (n + 2)) (p : Fin (n + 2) × Equiv.Perm (Fin (n + 1))) :
    ⇑(Φ i p) ∘ faceMap i = faceMap p.1 ∘ ⇑p.2 := by
  funext m
  simp only [Function.comp_apply, faceMap_eq, Φ, Equiv.Perm.coe_mul]
  have h1 : Fin.cycleRange i (i.succAbove m) = m.succ := by
    rw [← Fin.cycleRange_symm_succ, Equiv.apply_symm_apply]
  rw [h1, Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply,
    Fin.cycleRange_symm_succ]

lemma Φ_sign (k : FieldStruct) {n : ℕ} (i : Fin (n + 2)) (p : Fin (n + 2) × Equiv.Perm (Fin (n + 1))) :
    sgnK k (Φ i p) * (-1) ^ (i : ℕ) = (-1) ^ (p.1 : ℕ) * sgnK k p.2 := by
  simp only [Φ, sgnK_mul]
  simp only [sgnK, Equiv.Perm.sign_symm, Fin.sign_cycleRange, Equiv.Perm.decomposeFin.symm_sign,
    if_pos rfl, one_mul]
  push_cast
  rw [mul_comm ((-1 : k.Carrier) ^ (p.1 : ℕ)), mul_assoc, mul_assoc, ← pow_add, ← two_mul, pow_mul]
  simp
  ring

lemma Φ_bij {n : ℕ} (i : Fin (n + 2)) : Function.Bijective (Φ i) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · rintro ⟨j, ρ⟩ ⟨j', ρ'⟩ h
    have hj : j = j' := by
      have := congrArg (fun π => π i) h
      simpa [Φ_apply_i] using this
    subst hj
    simp only [Φ, mul_left_inj, mul_right_inj] at h
    have := Equiv.Perm.decomposeFin.symm.injective h
    simp only [Prod.mk.injEq, true_and] at this
    rw [this]
  · simp [Fintype.card_perm, Nat.factorial_succ]

lemma reindex (k : FieldStruct) {M : Type} [AddCommGroup M] [Module k.Carrier M] {n : ℕ}
    (i : Fin (n + 2)) (G : (Fin (n + 1) → Fin (n + 2)) → M) :
    ∑ π : Equiv.Perm (Fin (n + 2)), (sgnK k π * (-1) ^ (i : ℕ)) • G (⇑π ∘ faceMap i) =
      ∑ j : Fin (n + 2), ∑ ρ : Equiv.Perm (Fin (n + 1)),
        ((-1) ^ (j : ℕ) * sgnK k ρ) • G (faceMap j ∘ ⇑ρ) := by
  rw [← Finset.sum_product', ← (Φ_bij i).sum_comp]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Φ_sign, Φ_comp]

lemma AltX_d (k : FieldStruct) [CharZero k.Carrier] (X : SymSimplicialSet) (n : ℕ) :
    (dX k X n).comp (AltX k X (n + 1)) = (AltX k X n).comp (dX k X n) := by
  apply Finsupp.lhom_ext'
  intro σ
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  rw [AltX_single, dX_single, map_smul, map_sum, map_sum]
  simp only [map_smul, dX_single, AltX_single, Finset.smul_sum, smul_smul]
  simp_rw [← X.map_comp]
  set G : (Fin (n + 1) → Fin (n + 2)) → Ch k X n := fun f => Finsupp.single (X.map f σ) (1 : k.Carrier)
    with hG
  set T := ∑ j : Fin (n + 2), ∑ ρ : Equiv.Perm (Fin (n + 1)),
        ((-1) ^ (j : ℕ) * sgnK k ρ) • G (faceMap j ∘ ⇑ρ) with hT
  have hL : (∑ π : Equiv.Perm (Fin (n + 2)), ∑ i : Fin (n + 2),
      (cF k (n + 1) * (sgnK k π * (-1) ^ (i : ℕ))) • G (⇑π ∘ faceMap i)) =
      cF k (n + 1) • ∑ i : Fin (n + 2), ∑ π : Equiv.Perm (Fin (n + 2)),
        (sgnK k π * (-1) ^ (i : ℕ)) • G (⇑π ∘ faceMap i) := by
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun π _ => ?_)
    rw [smul_smul]
  have hR : (∑ j : Fin (n + 2), ∑ ρ : Equiv.Perm (Fin (n + 1)),
      ((-1) ^ (j : ℕ) * (cF k n * sgnK k ρ)) • G (faceMap j ∘ ⇑ρ)) = cF k n • T := by
    rw [hT, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun ρ _ => ?_)
    rw [smul_smul]; congr 1; ring
  change (∑ π : Equiv.Perm (Fin (n + 2)), ∑ i : Fin (n + 2),
      (cF k (n + 1) * (sgnK k π * (-1) ^ (i : ℕ))) • G (⇑π ∘ faceMap i)) =
    (∑ j : Fin (n + 2), ∑ ρ : Equiv.Perm (Fin (n + 1)),
      ((-1) ^ (j : ℕ) * (cF k n * sgnK k ρ)) • G (faceMap j ∘ ⇑ρ))
  rw [hL, hR]
  simp_rw [reindex k _ G]
  rw [← hT, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul k.Carrier,
    smul_smul]
  have hc : cF k (n + 1) * ((n + 2 : ℕ) : k.Carrier) = cF k n := by
    unfold cF
    rw [Nat.factorial_succ (n + 1)]
    push_cast
    have h1 : ((n : k.Carrier) + 1 + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
    have h2 : ((Nat.factorial (n + 1) : ℕ) : k.Carrier) ≠ 0 := card_perm_ne k n
    field_simp
    ring
  rw [hc]

/-! ### Models and acyclic-model homotopy -/

abbrev E (n : ℕ) : SymSimplicialSet where
  obj m := Fin (m + 1) → Fin (n + 1)
  map f τ := τ ∘ f
  map_id _ := rfl
  map_comp _ _ _ := rfl

noncomputable def push (k : FieldStruct) (X : SymSimplicialSet) {n m : ℕ} (σ : X.obj n) :
    Ch k (E n) m →ₗ[k.Carrier] Ch k X m :=
  Finsupp.lmapDomain k.Carrier k.Carrier (fun τ : Fin (m + 1) → Fin (n + 1) => X.map τ σ)

lemma push_single (k : FieldStruct) (X : SymSimplicialSet) {n m : ℕ} (σ : X.obj n)
    (τ : (E n).obj m) (a : k.Carrier) :
    push k X σ (Finsupp.single τ a) = Finsupp.single (X.map τ σ) a :=
  Finsupp.mapDomain_single

lemma mapE (X : SymSimplicialSet) {n m l : ℕ} (σ : X.obj n) (τ : (E n).obj m)
    (f : Fin (l + 1) → Fin (m + 1)) : X.map f (X.map τ σ) = X.map ((E n).map f τ) σ :=
  (X.map_comp τ f σ).symm

lemma push_d (k : FieldStruct) (X : SymSimplicialSet) {n m : ℕ} (σ : X.obj n) :
    (push k X σ).comp (dX k (E n) m) = (dX k X m).comp (push (m := m + 1) k X σ) := by
  apply Finsupp.lhom_ext'
  intro τ
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  rw [dX_single, push_single, dX_single, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_smul, push_single, mapE]

lemma push_Alt (k : FieldStruct) (X : SymSimplicialSet) {n m : ℕ} (σ : X.obj n) :
    (push k X σ).comp (AltX k (E n) m) = (AltX k X m).comp (push k X σ) := by
  apply Finsupp.lhom_ext'
  intro τ
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  rw [AltX_single, push_single, AltX_single, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl (fun π _ => ?_)
  rw [map_smul, push_single, mapE]

lemma push_push (k : FieldStruct) (X : SymSimplicialSet) {n n' m : ℕ} (σ : X.obj n)
    (τ : (E n).obj n') :
    (push k X σ).comp (push (m := m) k (E n) (n := n') τ) = push k X (X.map τ σ) := by
  apply Finsupp.lhom_ext'
  intro ρ
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  rw [push_single, push_single, push_single, mapE]

lemma push_id (k : FieldStruct) (X : SymSimplicialSet) {n : ℕ} (σ : X.obj n) :
    push k X σ (Finsupp.single (id : Fin (n + 1) → Fin (n + 1)) 1) = Finsupp.single σ 1 := by
  rw [push_single, X.map_id]

noncomputable def cone (k : FieldStruct) (n m : ℕ) : Ch k (E n) m →ₗ[k.Carrier] Ch k (E n) (m + 1) :=
  Finsupp.lmapDomain k.Carrier k.Carrier
    (fun τ : Fin (m + 1) → Fin (n + 1) => (Fin.cons (0 : Fin (n + 1)) τ : Fin (m + 2) → Fin (n + 1)))

lemma cone_single (k : FieldStruct) (n m : ℕ) (τ : (E n).obj m) (a : k.Carrier) :
    cone k n m (Finsupp.single τ a) =
      Finsupp.single (Fin.cons (0 : Fin (n + 1)) τ : (E n).obj (m + 1)) a :=
  Finsupp.mapDomain_single

lemma cons_succAbove_zero {n m : ℕ} (τ : Fin (m + 2) → Fin (n + 1)) :
    (Fin.cons (0 : Fin (n + 1)) τ : Fin (m + 3) → Fin (n + 1)) ∘ faceMap (0 : Fin (m + 3)) = τ := by
  funext x
  simp [faceMap_eq]

lemma cons_succAbove_succ {n m : ℕ} (τ : Fin (m + 2) → Fin (n + 1)) (i : Fin (m + 2)) :
    (Fin.cons (0 : Fin (n + 1)) τ : Fin (m + 3) → Fin (n + 1)) ∘ faceMap i.succ =
      (Fin.cons (0 : Fin (n + 1)) (τ ∘ faceMap i) : Fin (m + 2) → Fin (n + 1)) := by
  funext x
  refine Fin.cases ?_ (fun y => ?_) x
  · simp [faceMap_eq]
  · simp [faceMap_eq, Fin.succ_succAbove_succ]

lemma cone_htpy (k : FieldStruct) (n m : ℕ) (c : Ch k (E n) (m + 1)) :
    dX k (E n) (m + 1) (cone k n (m + 1) c) + cone k n m (dX k (E n) m c) = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, map_add, map_add, map_add]
    rw [add_add_add_comm, ha, hb]
  | single τ a =>
    rw [← mul_one a, ← smul_eq_mul, ← Finsupp.smul_single]
    simp only [map_smul]
    rw [← smul_add]
    congr 1
    rw [cone_single, dX_single, dX_single, Fin.sum_univ_succ, map_sum]
    have h0 : (E n).map (faceMap (0 : Fin (m + 3)))
        (Fin.cons (0 : Fin (n + 1)) τ : Fin (m + 3) → Fin (n + 1)) = τ :=
      cons_succAbove_zero τ
    rw [h0]
    have hs : ∀ i : Fin (m + 2), ((-1 : k.Carrier) ^ ((i.succ : Fin (m + 3)) : ℕ)) •
        Finsupp.single ((E n).map (faceMap i.succ)
          (Fin.cons (0 : Fin (n + 1)) τ : Fin (m + 3) → Fin (n + 1))) (1 : k.Carrier) +
        cone k n m (((-1 : k.Carrier) ^ (i : ℕ)) • Finsupp.single ((E n).map (faceMap i) τ) 1) = 0 := by
      intro i
      rw [map_smul, cone_single]
      change ((-1 : k.Carrier) ^ ((i.succ : Fin (m + 3)) : ℕ)) •
        Finsupp.single ((Fin.cons (0 : Fin (n + 1)) τ : Fin (m + 3) → Fin (n + 1)) ∘ faceMap i.succ)
          (1 : k.Carrier) + _ = 0
      rw [cons_succAbove_succ, ← add_smul, Fin.val_succ, pow_succ]
      simp
    rw [Fin.val_zero, pow_zero, one_smul, add_assoc, ← Finset.sum_add_distrib, Finset.sum_eq_zero (fun i _ => hs i),
      add_zero]

noncomputable def iota (k : FieldStruct) (n : ℕ) : Ch k (E n) n :=
  Finsupp.single (id : Fin (n + 1) → Fin (n + 1)) 1

noncomputable def zz (k : FieldStruct) : (n : ℕ) → Ch k (E n) (n + 1)
  | 0 => cone k 0 0 (iota k 0 - AltX k (E 0) 0 (iota k 0))
  | n + 1 => cone k (n + 1) (n + 1) (iota k (n + 1) - AltX k (E (n + 1)) (n + 1) (iota k (n + 1)) -
      ∑ i : Fin (n + 2), ((-1 : k.Carrier) ^ (i : ℕ)) •
        push k (E (n + 1)) (m := n + 1) (faceMap i : (E (n + 1)).obj n) (zz k n))

noncomputable def RR (k : FieldStruct) : (n : ℕ) → Ch k (E n) n
  | 0 => 0
  | n + 1 => ∑ i : Fin (n + 2), ((-1 : k.Carrier) ^ (i : ℕ)) •
        push k (E (n + 1)) (m := n + 1) (faceMap i : (E (n + 1)).obj n) (zz k n)

noncomputable def ww (k : FieldStruct) (n : ℕ) : Ch k (E n) n :=
  iota k n - AltX k (E n) n (iota k n) - RR k n

lemma zz_eq (k : FieldStruct) (n : ℕ) : zz k n = cone k n n (ww k n) := by
  cases n with
  | zero => simp [zz, ww, RR]
  | succ n => rfl

lemma ww_zero (k : FieldStruct) : ww k 0 = 0 := by
  simp [ww, RR, AltX_zero]

lemma RR_cancel (k : FieldStruct) (n : ℕ) :
    ∑ i : Fin (n + 2), ((-1 : k.Carrier) ^ (i : ℕ)) •
      push k (E (n + 1)) (m := n) (faceMap i : (E (n + 1)).obj n) (RR k n) = 0 := by
  cases n with
  | zero => simp [RR]
  | succ n =>
    simp only [RR, map_sum, map_smul, Finset.smul_sum, smul_smul]
    have h := dd_sum (k := k) n (fun f => push k (E (n + 2)) (m := n + 1) (f : (E (n + 2)).obj n) (zz k n))
    rw [← h]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    congr 1
    rw [← LinearMap.comp_apply, push_push]

lemma d_iota (k : FieldStruct) (n : ℕ) :
    dX k (E (n + 1)) n (iota k (n + 1)) = ∑ i : Fin (n + 2), ((-1 : k.Carrier) ^ (i : ℕ)) •
      push k (E (n + 1)) (m := n) (faceMap i : (E (n + 1)).obj n) (iota k n) := by
  rw [iota, dX_single]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [iota, push_single]
  rfl

lemma d_zz (k : FieldStruct) [CharZero k.Carrier] (n : ℕ) : dX k (E n) n (zz k n) = ww k n := by
  induction n with
  | zero => rw [zz_eq, ww_zero, map_zero, map_zero]
  | succ n ih =>
    have hw : dX k (E (n + 1)) n (ww k (n + 1)) = 0 := by
      have hR : dX k (E (n + 1)) n (RR k (n + 1)) = dX k (E (n + 1)) n (iota k (n + 1)) -
          AltX k (E (n + 1)) n (dX k (E (n + 1)) n (iota k (n + 1))) := by
        simp only [RR, map_sum, map_smul]
        have e : ∀ i : Fin (n + 2), dX k (E (n + 1)) n
            (push k (E (n + 1)) (m := n + 1) (faceMap i : (E (n + 1)).obj n) (zz k n)) =
            push k (E (n + 1)) (m := n) (faceMap i : (E (n + 1)).obj n) (ww k n) := by
          intro i
          rw [← LinearMap.comp_apply, ← push_d, LinearMap.comp_apply, ih]
        simp_rw [e]
        unfold ww
        simp only [map_sub, smul_sub, Finset.sum_sub_distrib]
        rw [RR_cancel, sub_zero, d_iota, map_sum]
        congr 1
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [map_smul, ← LinearMap.comp_apply, push_Alt, LinearMap.comp_apply]
      unfold ww
      rw [map_sub, map_sub, hR, ← LinearMap.comp_apply, AltX_d, LinearMap.comp_apply]
      abel
    rw [zz_eq]
    have := cone_htpy k (n + 1) n (ww k (n + 1))
    rw [hw, map_zero, add_zero] at this
    exact this

noncomputable def HX (k : FieldStruct) (X : SymSimplicialSet) (n : ℕ) :
    Ch k X n →ₗ[k.Carrier] Ch k X (n + 1) :=
  Finsupp.linearCombination k.Carrier (fun σ => push k X σ (zz k n))

lemma HX_zero (k : FieldStruct) [CharZero k.Carrier] (X : SymSimplicialSet) :
    (dX k X 0).comp (HX k X 0) = 0 := by
  apply Finsupp.lhom_ext'
  intro σ
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply]
  simp only [HX, Finsupp.linearCombination_single, one_smul]
  rw [← LinearMap.comp_apply, ← push_d, LinearMap.comp_apply, d_zz, ww_zero, map_zero]

lemma HX_succ (k : FieldStruct) [CharZero k.Carrier] (X : SymSimplicialSet) (n : ℕ) :
    (dX k X (n + 1)).comp (HX k X (n + 1)) + (HX k X n).comp (dX k X n) =
      LinearMap.id - AltX k X (n + 1) := by
  apply Finsupp.lhom_ext'
  intro σ
  apply LinearMap.ext_ring
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, Finsupp.lsingle_apply,
    LinearMap.id_apply]
  simp only [HX, Finsupp.linearCombination_single, one_smul]
  rw [← LinearMap.comp_apply, ← push_d, LinearMap.comp_apply, d_zz]
  rw [dX_single, map_sum]
  have e : ∀ i : Fin (n + 2), (Finsupp.linearCombination k.Carrier (fun σ => push k X σ (zz k n)))
      (((-1 : k.Carrier) ^ (i : ℕ)) • Finsupp.single (X.map (faceMap i) σ) 1) =
      push k X σ (((-1 : k.Carrier) ^ (i : ℕ)) •
        push k (E (n + 1)) (m := n + 1) (faceMap i : (E (n + 1)).obj n) (zz k n)) := by
    intro i
    rw [map_smul, Finsupp.linearCombination_single, one_smul, map_smul, ← LinearMap.comp_apply,
      push_push]
  simp_rw [e]
  rw [← map_sum]
  change push k X σ (ww k (n + 1)) + push k X σ (RR k (n + 1)) = _
  rw [← map_add]
  unfold ww
  rw [sub_add_cancel, map_sub, ← LinearMap.comp_apply, push_Alt, LinearMap.comp_apply, iota, push_id]

/-! ### Homology from homotopy equivalence -/

lemma kvec_add_zero {k : FieldStruct} (V : KVec k) (a : V.Carrier) : V.add a V.zero = a := by
  rw [V.add_comm]; exact V.zero_add a

lemma ind_comp {k : FieldStruct} {C D F : ChainComplex k} (f : ChainMap C D) (g : ChainMap D F)
    (n : ℕ) : inducedHomologyMap (compChainMap g f) n =
      inducedHomologyMap g n ∘ inducedHomologyMap f n := by
  funext x
  induction x using Quot.ind with
  | mk x =>
    rcases n with _ | n
    · rfl
    · obtain ⟨v, hv⟩ := x
      rfl

lemma ind_htpy {k : FieldStruct} {C : ChainComplex k} (f : ChainMap C C)
    (H : ChainHomotopy f (idChainMap C)) (n : ℕ) : inducedHomologyMap f n = id := by
  funext x
  induction x using Quot.ind with
  | mk x =>
    apply Quot.sound
    rcases n with _ | n
    · exact ⟨(H.h 0).toFun x, H.homotopy_zero x⟩
    · obtain ⟨v, hv⟩ := x
      refine ⟨(H.h (n + 1)).toFun v, ?_⟩
      have := H.homotopy_succ n v
      rw [hv, (H.h n).map_zero, kvec_add_zero] at this
      exact this

lemma bij_of_htpy {k : FieldStruct} {C D : ChainComplex k} (f : ChainMap C D) (g : ChainMap D C)
    (h : IsChainHomotopyEquiv f g) (n : ℕ) : Function.Bijective (inducedHomologyMap f n) := by
  obtain ⟨⟨H1⟩, ⟨H2⟩⟩ := h
  refine Function.bijective_iff_has_inverse.mpr ⟨inducedHomologyMap g n, ?_, ?_⟩
  · intro x
    have := congrFun (ind_comp f g n) x
    rw [ind_htpy _ H1] at this
    exact this.symm
  · intro x
    have := congrFun (ind_comp g f n) x
    rw [ind_htpy _ H2] at this
    exact this.symm

/-! ### Assembly -/

noncomputable def CX (k : FieldStruct) (X : SymSimplicialSet) : ChainComplex k where
  obj n := kv k (Ch k X n)
  d n := lm (dX k X n)
  d_comp_d n x := by
    have := congrArg (fun f => f x) (dX_dX k X n)
    exact this

lemma AltX_range (k : FieldStruct) [CharZero k.Carrier] (X : SymSimplicialSet) (n : ℕ)
    (x : Ch k X (n + 1)) (hx : x ∈ LinearMap.range (AltX k X (n + 1))) :
    dX k X n x ∈ LinearMap.range (AltX k X n) := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨dX k X n y, by rw [← LinearMap.comp_apply, ← AltX_d, LinearMap.comp_apply]⟩

noncomputable def dA (k : FieldStruct) [CharZero k.Carrier] (X : SymSimplicialSet) (n : ℕ) :
    LinearMap.range (AltX k X (n + 1)) →ₗ[k.Carrier] LinearMap.range (AltX k X n) :=
  (dX k X n).restrict (AltX_range k X n)

noncomputable def AX (k : FieldStruct) [CharZero k.Carrier] (X : SymSimplicialSet) :
    ChainComplex k where
  obj n := kv k (LinearMap.range (AltX k X n))
  d n := lm (dA k X n)
  d_comp_d n x := by
    apply Subtype.ext
    have := congrArg (fun f => f x.1) (dX_dX k X n)
    exact this

noncomputable def qX (k : FieldStruct) [CharZero k.Carrier] (X : SymSimplicialSet) :
    ChainMap (CX k X) (AX k X) where
  f n := lm (AltX k X n).rangeRestrict
  comm n x := by
    apply Subtype.ext
    exact LinearMap.congr_fun (AltX_d k X n) x

noncomputable def gX (k : FieldStruct) [CharZero k.Carrier] (X : SymSimplicialSet) :
    ChainMap (AX k X) (CX k X) where
  f n := lm (LinearMap.range (AltX k X n)).subtype
  comm n x := rfl

lemma isSing (k : FieldStruct) (X : SymSimplicialSet) :
    IsSingChainComplex X (CX k X) (fun n σ => Finsupp.single σ (1 : k.Carrier)) := by
  refine ⟨fun n V φ => ?_, fun n σ => ?_⟩
  · refine ⟨ofLin (Finsupp.linearCombination k.Carrier (φ : X.obj n → KV V)), fun σ => ?_, ?_⟩
    · show Finsupp.linearCombination k.Carrier (φ : X.obj n → KV V) (Finsupp.single σ 1) = φ σ
      rw [Finsupp.linearCombination_single, one_smul]
    · intro L' hL'
      apply LinMap_ext
      intro x
      have : toLin L' = Finsupp.linearCombination k.Carrier (φ : X.obj n → KV V) := by
        apply Finsupp.lhom_ext'
        intro σ
        apply LinearMap.ext_ring
        simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.linearCombination_single,
          one_smul]
        exact hL' σ
      exact LinearMap.congr_fun this x
  · show dX k X n (Finsupp.single σ 1) = _
    rw [dX_single]
    refine Eq.trans ?_ (finSum_eq (k := k) (M := Ch k X n) _).symm
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [signK_eq]
    rfl

lemma L_Alt {k : FieldStruct} [CharZero k.Carrier] {X : SymSimplicialSet} {n : ℕ} {V : KVec k}
    (L : LinMap ((CX k X).obj n) V)
    (hL : ∀ (σ : X.obj n) (π : Fin (n + 1) ≃ Fin (n + 1)),
      L.toFun (Finsupp.single (X.map π σ) 1) = V.smul (permSignK k π) (L.toFun (Finsupp.single σ 1))) :
    (toLin (M := Ch k X n) L).comp (AltX k X n) = toLin (M := Ch k X n) L := by
  apply Finsupp.lhom_ext'
  intro σ
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  rw [AltX_single, map_smul, map_sum]
  have e : ∀ π : Equiv.Perm (Fin (n + 1)), (toLin (M := Ch k X n) L) (sgnK k π • Finsupp.single (X.map π σ) (1 : k.Carrier)) =
      (1 : k.Carrier) • (toLin (M := Ch k X n) L) (Finsupp.single σ 1) := by
    intro π
    rw [map_smul]
    change sgnK k π • L.toFun (Finsupp.single (X.map π σ) 1) = _
    rw [hL, permSignK_eq]
    change sgnK k π • (sgnK k π • L.toFun (Finsupp.single σ 1)) = _
    rw [smul_smul, sgnK_sq]
    rfl
  simp_rw [e]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, one_smul,
    ← Nat.cast_smul_eq_nsmul k.Carrier, smul_smul, cF, inv_mul_cancel₀ (card_perm_ne k n), one_smul]

lemma isQuot (k : FieldStruct) [CharZero k.Carrier] (X : SymSimplicialSet) :
    IsOrientedUnparamQuot X (CX k X) (AX k X) (qX k X) (fun n σ => Finsupp.single σ (1 : k.Carrier)) := by
  refine ⟨fun n σ π => ?_, fun n V L hL => ?_⟩
  · apply Subtype.ext
    show AltX k X n (Finsupp.single (X.map π σ) 1) = permSignK k π • AltX k X n (Finsupp.single σ 1)
    rw [AltX_equiv, permSignK_eq]
    rfl
  · refine ⟨ofLin ((toLin (M := Ch k X n) L).comp (LinearMap.range (AltX k X n)).subtype),
      fun x => ?_, ?_⟩
    · show (toLin (M := Ch k X n) L) (AltX k X n x) = L.toFun x
      exact LinearMap.congr_fun (L_Alt L hL) x
    · intro M hM
      apply LinMap_ext
      rintro ⟨a, y, rfl⟩
      have := hM y
      change M.toFun ⟨AltX k X n y, _⟩ = L.toFun y at this
      rw [this]
      show L.toFun y = (toLin (M := Ch k X n) L) (AltX k X n y)
      exact (LinearMap.congr_fun (L_Alt L hL) y).symm

lemma htpy1_zero (k : FieldStruct) [CharZero k.Carrier] (X : SymSimplicialSet) (x : Ch k X 0) :
    dX k X 0 ((-HX k X 0) x) = AltX k X 0 x + -x := by
  rw [LinearMap.neg_apply, map_neg, ← LinearMap.comp_apply, HX_zero, AltX_zero]
  simp

lemma htpy1_succ (k : FieldStruct) [CharZero k.Carrier] (X : SymSimplicialSet) (n : ℕ)
    (x : Ch k X (n + 1)) :
    dX k X (n + 1) ((-HX k X (n + 1)) x) + (-HX k X n) (dX k X n x) = AltX k X (n + 1) x + -x := by
  have := LinearMap.congr_fun (HX_succ k X n) x
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply] at this
  rw [LinearMap.neg_apply, LinearMap.neg_apply, map_neg, ← neg_add, this]
  abel

noncomputable def htpy1 (k : FieldStruct) [CharZero k.Carrier] (X : SymSimplicialSet) :
    ChainHomotopy (compChainMap (gX k X) (qX k X)) (idChainMap (CX k X)) where
  h n := lm (-HX k X n)
  homotopy_zero x := htpy1_zero k X x
  homotopy_succ n x := htpy1_succ k X n x

noncomputable def htpy2 (k : FieldStruct) [CharZero k.Carrier] (X : SymSimplicialSet) :
    ChainHomotopy (compChainMap (qX k X) (gX k X)) (idChainMap (AX k X)) where
  h n := lm 0
  homotopy_zero x := by
    obtain ⟨a, y, rfl⟩ := x
    apply Subtype.ext
    show dX k X 0 0 = AltX k X 0 (AltX k X 0 y) + -AltX k X 0 y
    rw [← LinearMap.comp_apply, AltX_idem]; simp
  homotopy_succ n x := by
    obtain ⟨a, y, rfl⟩ := x
    apply Subtype.ext
    show dX k X (n + 1) 0 + 0 = AltX k X (n + 1) (AltX k X (n + 1) y) + -AltX k X (n + 1) y
    rw [← LinearMap.comp_apply, AltX_idem]; simp

lemma face_swap : (swapTwo : Fin 2 → Fin 2) ∘ faceMap (0 : Fin 2) = faceMap (1 : Fin 2) := by
  funext x
  have hx : x = 0 := Subsingleton.elim _ _
  subst hx
  decide

lemma face_swap' : (swapTwo : Fin 2 → Fin 2) ∘ faceMap (1 : Fin 2) = faceMap (0 : Fin 2) := by
  funext x
  have hx : x = 0 := Subsingleton.elim _ _
  subst hx
  decide

end OMA.X158205

open Classical in
theorem OMA.X158205.part2 (k : FieldStruct) (hk : IsCharZero k) :
    ∀ (X : SymSimplicialSet) (σ : X.obj 1),
        X.map (faceMap (0 : Fin 2)) σ ≠ X.map (faceMap (1 : Fin 2)) σ →
        ∀ (C : ChainComplex k) (single : ∀ n : Nat, X.obj n → (C.obj n).Carrier),
          IsSingChainComplex X C single →
          (C.d 0).toFun ((C.obj 1).add (single 1 σ)
            ((C.obj 1).neg (single 1 (X.map swapTwo σ)))) ≠ (C.obj 0).zero := by
  intro X σ hne C single hC h0
  have hk' : CharZero k.Carrier := OMA.X158205.charZero_of k hk
  obtain ⟨L, hL, -⟩ := hC.1 0 (OMA.X158205.kv k k.Carrier)
    (fun τ => if τ = X.map (faceMap (0 : Fin 2)) σ then (1 : k.Carrier) else 0)
  have hd := hC.2 0
  have hx0 : X.map (faceMap (0 : Fin 2)) (X.map swapTwo σ) = X.map (faceMap 1) σ := by
    rw [← X.map_comp, OMA.X158205.face_swap]
  have hx1 : X.map (faceMap (1 : Fin 2)) (X.map swapTwo σ) = X.map (faceMap 0) σ := by
    rw [← X.map_comp, OMA.X158205.face_swap']
  have e1 : (C.d 0).toFun (single 1 σ) = (C.obj 0).add
      ((C.obj 0).smul (signK k 0) (single 0 (X.map (faceMap (0 : Fin 2)) σ)))
      ((C.obj 0).add ((C.obj 0).smul (signK k 1) (single 0 (X.map (faceMap (1 : Fin 2)) σ)))
        (C.obj 0).zero) := hd σ
  have e2 : (C.d 0).toFun (single 1 (X.map swapTwo σ)) = (C.obj 0).add
      ((C.obj 0).smul (signK k 0) (single 0 (X.map (faceMap (1 : Fin 2)) σ)))
      ((C.obj 0).add ((C.obj 0).smul (signK k 1) (single 0 (X.map (faceMap (0 : Fin 2)) σ)))
        (C.obj 0).zero) := by
    rw [← hx0, ← hx1]; exact hd _
  have h := congrArg L.toFun h0
  rw [L.map_zero, (C.d 0).map_add, (C.d 0).map_neg, e1, e2] at h
  have v0 : L.toFun (single 0 (X.map (faceMap (0 : Fin 2)) σ)) = (1 : k.Carrier) := by
    rw [hL]; exact if_pos rfl
  have v1 : L.toFun (single 0 (X.map (faceMap (1 : Fin 2)) σ)) = (0 : k.Carrier) := by
    rw [hL]; exact if_neg (Ne.symm hne)
  simp only [L.map_add, L.map_neg, L.map_smul, L.map_zero, v0, v1] at h
  dsimp only [OMA.X158205.kv] at h
  simp only [OMA.X158205.signK_eq] at h
  norm_num at h

theorem OMA.solution : type_of% @OMA.S_mo_158205.main := by
  intro k hk
  have hk' : CharZero k.Carrier := OMA.X158205.charZero_of k hk
  refine ⟨fun X => ?_, OMA.X158205.part2 k hk⟩
  have hE : IsChainHomotopyEquiv (OMA.X158205.qX k X) (OMA.X158205.gX k X) :=
    ⟨⟨OMA.X158205.htpy1 k X⟩, ⟨OMA.X158205.htpy2 k X⟩⟩
  exact ⟨OMA.X158205.CX k X, OMA.X158205.AX k X, fun n σ => Finsupp.single σ (1 : k.Carrier),
    OMA.X158205.qX k X, OMA.X158205.gX k X, OMA.X158205.isSing k X, OMA.X158205.isQuot k X, hE,
    fun n => OMA.X158205.bij_of_htpy _ _ hE n⟩
