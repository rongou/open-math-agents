import OMAStatements.S_mo_434332
/- Crux. For every n : ℕ, every type k with CommRing k, and every a b : Fin n,
   Polynomial.C (glE n k a b) * capelliDet n k =
   capelliDet n k * Polynomial.C (glE n k a b) in Polynomial (Ugl n k). -/
import Mathlib.Tactic
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Algebra.MvPolynomial.Funext

open scoped BigOperators
open OMA.S_mo_434332

namespace OMA
noncomputable section

variable {n : ℕ} {k : Type*} [CommRing k]

private theorem gl_bracket (a b i j : Fin n) :
    glE n k a b * glE n k i j - glE n k i j * glE n k a b =
      (if b = i then glE n k a j else 0) -
      (if a = j then glE n k i b else 0) := by
  classical
  letI : LieRing (Matrix (Fin n) (Fin n) k) := LieRing.ofAssociativeRing
  letI : LieRing (Ugl n k) := LieRing.ofAssociativeRing
  change
    ⁅UniversalEnvelopingAlgebra.ι k (Matrix.single a b (1 : k)),
      UniversalEnvelopingAlgebra.ι k (Matrix.single i j (1 : k))⁆ = _
  rw [← LieHom.map_lie]
  change UniversalEnvelopingAlgebra.ι k
    (Matrix.single a b (1 : k) * Matrix.single i j (1 : k) -
      Matrix.single i j (1 : k) * Matrix.single a b (1 : k)) = _
  have ms (a b i j : Fin n) :
      Matrix.single a b (1 : k) * Matrix.single i j (1 : k) =
        if b = i then Matrix.single a j 1 else 0 := by
    ext s t
    by_cases hs : s = a <;> by_cases ht : t = j <;>
      by_cases hb : b = i <;>
      simp_all [Matrix.mul_apply, Matrix.single_apply, eq_comm]
  rw [ms, ms, map_sub]
  by_cases h₁ : b = i <;> by_cases h₂ : a = j <;>
    simp [h₁, h₂, eq_comm, glE]

private def comm {A : Type*} [Ring A] (x y : A) := x * y - y * x

private theorem comm_mul {A : Type*} [Ring A] (x y z : A) :
    comm x (y * z) = comm x y * z + y * comm x z := by
  unfold comm
  noncomm_ring

private theorem comm_add {A : Type*} [Ring A] (x y z : A) :
    comm x (y + z) = comm x y + comm x z := by
  unfold comm
  noncomm_ring

private theorem comm_sum {A ι : Type*} [Ring A] (x : A) (s : Finset ι) (f : ι → A) :
    comm x (∑ i ∈ s, f i) = ∑ i ∈ s, comm x (f i) := by
  simp [comm, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]

private theorem comm_zsmul {A : Type*} [Ring A] (x y : A) (s : ℤ) :
    comm x (s • y) = s • comm x y := by
  simp only [comm, zsmul_eq_mul, ← mul_assoc, (Int.commute_cast x s).eq, mul_sub]

private theorem matrix_expansion (m : Matrix (Fin n) (Fin n) k) :
    m = ∑ i, ∑ j, m i j • Matrix.single i j (1 : k) := by
  classical
  ext i j
  simp [Matrix.single_apply, Matrix.sum_apply, Matrix.smul_apply, eq_comm, ite_and]


private theorem central_of_basis (z : Ugl n k)
    (hz : ∀ a b : Fin n, comm (glE n k a b) z = 0) :
    z ∈ Subalgebra.center k (Ugl n k) := by
  rw [Subalgebra.mem_center_iff]
  letI : LieRing (Matrix (Fin n) (Fin n) k) := LieRing.ofAssociativeRing
  intro b
  obtain ⟨t, rfl⟩ := (UniversalEnvelopingAlgebra.ringCon k (Matrix (Fin n) (Fin n) k)).mkₐ_surjective (α := k) b
  change Commute (UniversalEnvelopingAlgebra.mkAlgHom k (Matrix (Fin n) (Fin n) k) t) z
  induction t using TensorAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_left r z
  | ι m =>
    change Commute (UniversalEnvelopingAlgebra.ι k m) z
    rw [matrix_expansion m]
    simp only [map_sum, map_smul]
    refine Commute.sum_left _ _ _ ?_
    intro i _
    apply Commute.sum_left
    intro j _
    rw [Algebra.smul_def]
    apply Commute.mul_left (Algebra.commute_algebraMap_left _ _)
    exact sub_eq_zero.mp (hz i j)
  | mul a b ha hb => rw [map_mul]; exact ha.mul_left hb
  | add a b ha hb => rw [map_add]; exact ha.add_left hb

private def ordProd {A : Type*} [Monoid A] {m : ℕ} (f : Fin m → A) : A :=
  ((List.finRange m).map f).prod

private theorem ordProd_succ {A : Type*} [Monoid A] {m : ℕ} (f : Fin (m+1) → A) :
    ordProd f = f 0 * ordProd (f ∘ Fin.succ) := by
  simp [ordProd, List.finRange_succ, List.map_map]

private theorem ordProd_update_split {A : Type*} [Monoid A] {m : ℕ}
    (f : Fin m → A) (i : Fin m) (a : A) :
    ordProd (Function.update f i a) =
      (((List.finRange m).take i).map f).prod * a *
        (((List.finRange m).drop (i+1)).map f).prod := by
  have hi : i.val < (List.finRange m).length := by simpa
  have split : List.finRange m =
      (List.finRange m).take i ++ (i :: (List.finRange m).drop (i+1)) := by
    conv_lhs => rw [← List.take_append_drop i.val (List.finRange m)]
    rw [List.drop_eq_getElem_cons hi]
    congr
    simp
  have hn (j) (hj : j ∈ (List.finRange m).take i) : j ≠ i := by
    rw [List.mem_take_iff_getElem] at hj
    obtain ⟨t, ht, rfl⟩ := hj
    simp only [List.getElem_finRange, Fin.ne_iff_vne, Fin.val_cast]
    exact Nat.ne_of_lt ((Nat.lt_min.mp ht).1)
  have hd (j) (hj : j ∈ (List.finRange m).drop (i+1)) : j ≠ i := by
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hj
    simp only [List.getElem_drop, List.getElem_finRange, Fin.ne_iff_vne, Fin.val_cast]
    omega
  unfold ordProd
  rw (occs := .pos [1]) [split]
  simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons,
    Function.update_self, mul_assoc]
  rw [List.map_congr_left (fun j hj => Function.update_of_ne (hn j hj) _ _),
    List.map_congr_left (fun j hj => Function.update_of_ne (hd j hj) _ _)]

private theorem ordProd_update_zero {A : Type*} [Ring A] {m : ℕ} (f : Fin m → A) (i : Fin m) :
    ordProd (Function.update f i 0) = 0 := by simp [ordProd_update_split]

private theorem ordProd_update_sub {A : Type*} [Ring A] {m : ℕ} (f : Fin m → A)
    (i : Fin m) (a b : A) :
    ordProd (Function.update f i (a - b)) =
      ordProd (Function.update f i a) - ordProd (Function.update f i b) := by
  simp [ordProd_update_split, mul_sub, sub_mul]

private theorem comm_ordProd {A : Type*} [Ring A] (x : A) {m : ℕ} (f : Fin m → A) :
    comm x (ordProd f) =
      ∑ i, ordProd (Function.update f i (comm x (f i))) := by
  induction m with
  | zero => simp [ordProd, comm]
  | succ m ih =>
    rw [ordProd_succ, comm_mul, ih, Fin.sum_univ_succ, Finset.mul_sum]
    congr 1
    · rw [ordProd_succ, Function.update_self]
      congr 2
    · apply Finset.sum_congr rfl
      intro i _
      rw [ordProd_succ, Function.update_of_ne (Ne.symm i.succ_ne_zero),
        Function.update_comp_eq_of_injective (f := Fin.succ) f (Fin.succ_injective m)]
      rfl

private def basic (i j : Fin n) : Polynomial (Ugl n k) :=
  Polynomial.C (glE n k i j)

private def entry (i j : Fin n) (t : Polynomial (Ugl n k)) :=
  basic (k := k) i j + if i = j then t else 0

private theorem basic_bracket (a b i j : Fin n) :
    comm (basic (k := k) a b) (basic i j) =
      (if b = i then basic a j else 0) -
      (if a = j then basic i b else 0) := by
  have h := congrArg (Polynomial.C : Ugl n k →+* _) (gl_bracket (k := k) a b i j)
  simpa only [map_sub, map_mul, apply_ite, map_zero, basic, comm] using h

private theorem entry_bracket (a b i j : Fin n) (t : Polynomial (Ugl n k))
    (ht : ∀ x, Commute t x) :
    comm (basic (k := k) a b) (entry i j t) =
      (if b = i then entry a j t else 0) -
      (if a = j then entry i b t else 0) := by
  have hz : comm (basic (k := k) a b) (if i = j then t else 0) = 0 := by
    split_ifs
    · exact sub_eq_zero.mpr (ht _).symm.eq
    · simp [comm]
  simp only [entry, comm_add, hz, add_zero, basic_bracket]
  simp only [if_congr (eq_comm : i = b ↔ b = i) rfl rfl]
  split_ifs <;> abel

private theorem entry_mul (a b i j : Fin n) (t : Polynomial (Ugl n k))
    (ht : ∀ x, Commute t x) :
    entry (k := k) a i (t+1) * entry b j t =
      basic a i * basic b j +
      (if b = j then t * basic a i else 0) +
      (if a = i then t * basic b j + basic b j else 0) +
      (if a = i ∧ b = j then t * t + t else 0) := by
  simp only [entry, ite_and]
  split_ifs <;>
    simp only [add_mul, mul_add, one_mul, mul_one, zero_add, add_zero, zero_mul,
      mul_zero, ← (ht (basic a i)).eq] <;> abel

private theorem ite_add' {A : Type*} [AddZeroClass A] (p : Prop) [Decidable p] (a b : A) :
    (if p then a+b else 0) = (if p then a else 0) + (if p then b else 0) := by
  split_ifs <;> simp

set_option maxHeartbeats 2000000 in
private theorem entry_pair (a b i j : Fin n) (t : Polynomial (Ugl n k))
    (ht : ∀ x, Commute t x) :
    (entry (k := k) a i (t+1) * entry b j t - entry b i (t+1) * entry a j t) +
      (entry a j (t+1) * entry b i t - entry b j (t+1) * entry a i t) = 0 := by
  have h₁ := basic_bracket (k := k) a i b j
  have h₂ := basic_bracket (k := k) a j b i
  simp only [comm] at h₁ h₂
  calc
    _ = (basic a i * basic b j - basic b j * basic a i) +
        (basic a j * basic b i - basic b i * basic a j) +
        (if a = i then basic b j else 0) - (if b = i then basic a j else 0) +
        (if a = j then basic b i else 0) - (if b = j then basic a i else 0) := by
      simp only [entry_mul _ _ _ _ _ ht, ite_add',
        show (b = i ∧ a = j) ↔ (a = j ∧ b = i) from and_comm,
        show (b = j ∧ a = i) ↔ (a = i ∧ b = j) from and_comm]
      abel
    _ = 0 := by rw [h₁, h₂]; simp only [eq_comm (a := i), eq_comm (a := j)]; abel

set_option maxHeartbeats 1000000 in
private theorem entry_pair_self (a b i : Fin n) (t : Polynomial (Ugl n k))
    (ht : ∀ x, Commute t x) :
    entry (k := k) a i (t+1) * entry b i t - entry b i (t+1) * entry a i t = 0 := by
  have h := basic_bracket (k := k) a i b i
  simp only [comm] at h
  calc
    _ = (basic a i * basic b i - basic b i * basic a i) +
        (if a = i then basic b i else 0) - (if b = i then basic a i else 0) := by
      simp only [entry_mul _ _ _ _ _ ht, ite_add',
        show (b = i ∧ a = i) ↔ (a = i ∧ b = i) from and_comm]
      abel
    _ = 0 := by rw [h]; simp only [eq_comm (a := i)]; abel

private def shift (j : Fin n) : Polynomial (Ugl n k) :=
  Polynomial.X + ((n - 1 - j.val : ℕ) : Polynomial (Ugl n k))

private theorem shift_central (j : Fin n) (x : Polynomial (Ugl n k)) :
    Commute (shift j) x :=
  (Polynomial.commute_X x).add_left (Nat.cast_commute _ x)

private theorem shift_adj (i j : Fin n) (h : j.val = i.val + 1) :
    shift (k := k) i = shift j + 1 := by
  have hn : n - 1 - i.val = n - 1 - j.val + 1 := by omega
  simp [shift, hn, add_assoc]

-- Row and column labels may repeat. The shift depends on the position of a column.
private def shiftedDet (r c : Fin n → Fin n) : Polynomial (Ugl n k) :=
  ∑ σ : Equiv.Perm (Fin n),
    (Equiv.Perm.sign σ : ℤ) • ordProd (fun j => entry (r (σ j)) (c j) (shift j))

private theorem shiftedDet_id :
    shiftedDet (k := k) (id : Fin n → Fin n) id = capelliDet n k := by
  unfold shiftedDet capelliDet
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  unfold ordProd
  congr 1
  apply List.map_congr_left
  intro j _
  by_cases h : σ j = j
  · simp [id, entry, basic, shift, h, Polynomial.C_add, add_assoc, add_comm, add_left_comm]
  · simp [id, entry, basic, shift, h]

private theorem sum_cancel {ι A : Type*} [Fintype ι] [AddCommMonoid A]
    (f : ι → A) (s : ι → ι) (hs : Function.Involutive s)
    (hn : ∀ i, s i ≠ i) (h : ∀ i, f i + f (s i) = 0) :
    ∑ i, f i = 0 := by
  classical
  exact Finset.sum_involution (fun i _ => s i) (fun i _ => h i)
    (fun i _ _ => hn i) (fun _ _ => Finset.mem_univ _) (fun i _ => hs i)

private theorem sign_left_swap {i j : Fin n} (h : i ≠ j) (σ : Equiv.Perm (Fin n)) :
    (Equiv.Perm.sign (Equiv.swap i j * σ) : ℤ) = -(Equiv.Perm.sign σ : ℤ) := by
  simp [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap h]

private theorem sign_right_swap {i j : Fin n} (h : i ≠ j) (σ : Equiv.Perm (Fin n)) :
    (Equiv.Perm.sign (σ * Equiv.swap i j) : ℤ) = -(Equiv.Perm.sign σ : ℤ) := by
  simp [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap h]

private theorem swap_not_one {i j : Fin n} (h : i ≠ j) :
    (Equiv.swap i j : Equiv.Perm (Fin n)) ≠ 1 := by
  intro he
  exact h (by simpa using (Equiv.congr_fun he i).symm)

private theorem shiftedDet_row_duplicate (r c : Fin n → Fin n) {i j : Fin n}
    (hn : i ≠ j) (he : r i = r j) : shiftedDet (k := k) r c = 0 := by
  classical
  unfold shiftedDet
  apply sum_cancel _ (fun σ => Equiv.swap i j * σ)
  · intro σ
    simp only [← mul_assoc, Equiv.swap_mul_self, one_mul]
  · intro σ h
    exact swap_not_one hn (mul_right_cancel (h.trans (one_mul σ).symm))
  · intro σ
    simp only [sign_left_swap hn, neg_zsmul, Equiv.Perm.mul_apply]
    have hr (v : Fin n) : r (Equiv.swap i j v) = r v := by
      by_cases h₁ : v = i
      · simp [h₁, he]
      by_cases h₂ : v = j
      · simp [h₂, he]
      simp [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
    simp only [hr, add_neg_cancel]

private theorem ordProd_adj_split {A : Type*} [Monoid A] {m : ℕ} (f : Fin m → A)
    (i j : Fin m) (h : j.val = i.val + 1) :
    ordProd f =
      (((List.finRange m).take i).map f).prod *
        (f i * f j) * (((List.finRange m).drop (j+1)).map f).prod := by
  have hi : i.val < (List.finRange m).length := by simpa
  have hj : j.val < (List.finRange m).length := by simpa
  unfold ordProd
  conv_lhs =>
    rw [← List.take_append_drop i.val (List.finRange m), List.drop_eq_getElem_cons hi,
      ← h, List.drop_eq_getElem_cons hj]
  simp [mul_assoc, List.getElem_finRange]

private theorem adj_context {m : ℕ} {A : Type*} [Ring A] (i j : Fin m)
    (h : j.val = i.val + 1) (f : Fin 4 → Fin m → A)
    (hf : ∀ (s : Fin 4) (z : Fin m), z ≠ i → z ≠ j → f s z = f 0 z) :
    ∀ s : Fin 4, ordProd (f s) =
      (((List.finRange m).take i).map (f 0)).prod *
        (f s i * f s j) * (((List.finRange m).drop (j+1)).map (f 0)).prod := by
  intro s
  rw [ordProd_adj_split (f s) i j h]
  congr 2
  · refine congrArg (fun l : List A => l.prod) (List.map_congr_left ?_)
    intro z hz
    obtain ⟨v, hv, rfl⟩ := List.mem_take_iff_getElem.mp hz
    have hv' := (Nat.lt_min.mp hv).1
    apply hf <;> simp only [List.getElem_finRange, Fin.ne_iff_vne, Fin.val_cast] <;> omega
  · apply List.map_congr_left
    intro z hz
    obtain ⟨v, hv, rfl⟩ := List.mem_iff_getElem.mp hz
    apply hf <;> simp only [List.getElem_drop, List.getElem_finRange, Fin.ne_iff_vne,
      Fin.val_cast] <;> omega

set_option maxHeartbeats 1500000 in
private theorem shiftedDet_col_swap (r c : Fin n → Fin n) {i j : Fin n}
    (h : j.val = i.val + 1) :
    shiftedDet (k := k) r (c ∘ Equiv.swap i j) = -shiftedDet (k := k) r c := by
  classical
  have hn : i ≠ j := by
    intro he
    rw [he] at h
    omega
  apply eq_neg_of_add_eq_zero_left
  unfold shiftedDet
  rw [← Finset.sum_add_distrib]
  apply sum_cancel _ (fun σ => σ * Equiv.swap i j)
  · intro σ
    simp only [mul_assoc, Equiv.swap_mul_self, mul_one]
  · intro σ he
    exact swap_not_one hn (mul_left_cancel (he.trans (mul_one σ).symm))
  · intro σ
    let τ := Equiv.swap i j
    let f₀ := fun z => entry (r (σ z)) (c z) (shift (k := k) z)
    let f₁ := fun z => entry (r (σ (τ z))) (c z) (shift (k := k) z)
    let f₂ := fun z => entry (r (σ z)) (c (τ z)) (shift (k := k) z)
    let f₃ := fun z => entry (r (σ (τ z))) (c (τ z)) (shift (k := k) z)
    let f : Fin 4 → Fin n → Polynomial (Ugl n k) := ![f₀, f₁, f₂, f₃]
    have hf (s : Fin 4) (z : Fin n) (hz₁ : z ≠ i) (hz₂ : z ≠ j) : f s z = f 0 z := by
      have ht : τ z = z := Equiv.swap_apply_of_ne_of_ne hz₁ hz₂
      fin_cases s
      · rfl
      · change f₁ z = f₀ z
        dsimp [f₁, f₀]
        rw [ht]
      · change f₂ z = f₀ z
        dsimp [f₂, f₀]
        rw [ht]
      · change f₃ z = f₀ z
        dsimp [f₃, f₀]
        rw [ht]
    have ht (s : Fin 4) := adj_context i j h f hf s
    have hz : f 0 i * f 0 j - f 1 i * f 1 j + (f 2 i * f 2 j - f 3 i * f 3 j) = 0 := by
      change f₀ i * f₀ j - f₁ i * f₁ j + (f₂ i * f₂ j - f₃ i * f₃ j) = 0
      simp only [f₀, f₁, f₂, f₃, τ, Equiv.swap_apply_left, Equiv.swap_apply_right]
      rw [shift_adj i j h]
      exact entry_pair _ _ _ _ _ (shift_central j)
    have hp : ordProd (f 0) - ordProd (f 1) + (ordProd (f 2) - ordProd (f 3)) = 0 := by
      rw [ht 0, ht 1, ht 2, ht 3, ← sub_mul, ← mul_sub, ← sub_mul, ← mul_sub,
        ← add_mul, ← mul_add, hz, mul_zero, zero_mul]
    simp only [Equiv.Perm.mul_apply, sign_right_swap hn, neg_zsmul, Function.comp_apply]
    change (Equiv.Perm.sign σ : ℤ) • ordProd (f 2) +
        (Equiv.Perm.sign σ : ℤ) • ordProd (f 0) +
        (-((Equiv.Perm.sign σ : ℤ) • ordProd (f 3)) +
          -((Equiv.Perm.sign σ : ℤ) • ordProd (f 1))) = 0
    calc
      _ = (Equiv.Perm.sign σ : ℤ) •
          (ordProd (f 0) - ordProd (f 1) + (ordProd (f 2) - ordProd (f 3))) := by
        simp only [smul_add, smul_sub]
        abel
      _ = 0 := by rw [hp, smul_zero]

set_option maxHeartbeats 1000000 in
private theorem shiftedDet_col_duplicate_adj (r c : Fin n → Fin n) {i j : Fin n}
    (h : j.val = i.val + 1) (he : c i = c j) :
    shiftedDet (k := k) r c = 0 := by
  classical
  have hn : i ≠ j := by
    intro h'
    rw [h'] at h
    omega
  unfold shiftedDet
  apply sum_cancel _ (fun σ => σ * Equiv.swap i j)
  · intro σ
    simp only [mul_assoc, Equiv.swap_mul_self, mul_one]
  · intro σ h'
    exact swap_not_one hn (mul_left_cancel (h'.trans (mul_one σ).symm))
  · intro σ
    let τ := Equiv.swap i j
    let f₀ := fun z => entry (r (σ z)) (c z) (shift (k := k) z)
    let f₁ := fun z => entry (r (σ (τ z))) (c z) (shift (k := k) z)
    let f : Fin 4 → Fin n → Polynomial (Ugl n k) := ![f₀, f₁, f₀, f₀]
    have hf (s : Fin 4) (z : Fin n) (hz₁ : z ≠ i) (hz₂ : z ≠ j) : f s z = f 0 z := by
      have ht : τ z = z := Equiv.swap_apply_of_ne_of_ne hz₁ hz₂
      fin_cases s
      · rfl
      · change f₁ z = f₀ z
        dsimp [f₁, f₀]
        rw [ht]
      · rfl
      · rfl
    have hz : f 0 i * f 0 j - f 1 i * f 1 j = 0 := by
      change f₀ i * f₀ j - f₁ i * f₁ j = 0
      simp only [f₀, f₁, τ, Equiv.swap_apply_left, Equiv.swap_apply_right]
      rw [shift_adj i j h, ← he]
      exact entry_pair_self _ _ _ _ (shift_central j)
    have hp : ordProd (f 0) - ordProd (f 1) = 0 := by
      rw [adj_context i j h f hf 0, adj_context i j h f hf 1, ← sub_mul, ← mul_sub,
        hz, mul_zero, zero_mul]
    simp only [sign_right_swap hn, Equiv.Perm.mul_apply, neg_zsmul, ← sub_eq_add_neg, ← smul_sub]
    change (Equiv.Perm.sign σ : ℤ) • (ordProd (f 0) - ordProd (f 1)) = 0
    rw [hp, smul_zero]

private theorem shiftedDet_col_duplicate (r c : Fin n → Fin n) {i j : Fin n}
    (hn : i ≠ j) (he : c i = c j) : shiftedDet (k := k) r c = 0 := by
  wlog hi : i.val < j.val generalizing i j
  · exact this (Ne.symm hn) he.symm (by
      have hne : i.val ≠ j.val := fun h => hn (Fin.ext h)
      omega)
  let d := j.val - i.val
  have hd : j.val - i.val ≤ d := le_rfl
  clear_value d
  induction d generalizing i c with
  | zero => omega
  | succ d ih =>
    by_cases h : j.val = i.val + 1
    · exact shiftedDet_col_duplicate_adj r c h he
    · let i' : Fin n := ⟨i.val + 1, by omega⟩
      have hj : i'.val < j.val := by dsimp [i']; omega
      have hne : j ≠ i' := Fin.ne_of_gt (Fin.val_fin_lt.mp hj)
      have hswap : (c ∘ Equiv.swap i i') i' = (c ∘ Equiv.swap i i') j := by
        simp [Equiv.swap_apply_of_ne_of_ne hn.symm hne, he]
      have hh := ih (c ∘ Equiv.swap i i') (i := i') hne.symm hswap hj (by dsimp [i']; omega)
      rw [shiftedDet_col_swap r c (show i'.val = i.val + 1 from rfl), neg_eq_zero] at hh
      exact hh

private theorem comm_det_term (a b : Fin n) (σ : Equiv.Perm (Fin n)) :
    comm (basic (k := k) a b) (ordProd fun j => entry (σ j) j (shift j)) =
      (ordProd fun j => entry (Function.update id b a (σ j)) j (shift j)) -
      (ordProd fun j => entry (σ j) (Function.update id a b j) (shift j)) := by
  let f : Fin n → Polynomial (Ugl n k) := fun j => entry (σ j) j (shift j)
  let fa : Fin n → Polynomial (Ugl n k) := fun j => entry a j (shift j)
  let fb : Fin n → Polynomial (Ugl n k) := fun j => entry (σ j) b (shift j)
  have hr : (fun j => entry (Function.update id b a (σ j)) j (shift j)) =
      Function.update f (σ.symm b) (fa (σ.symm b)) := by
    funext j
    by_cases hj : j = σ.symm b
    · subst j
      simp [fa]
    · have hh : σ j ≠ b := fun h => hj (by simpa using congrArg σ.symm h)
      simp [Function.update_of_ne hh, Function.update_of_ne hj, f]
  have hc : (fun j => entry (σ j) (Function.update id a b j) (shift j)) =
      Function.update f a (fb a) := by
    funext j
    by_cases hj : j = a
    · subst j
      simp [fb]
    · simp [Function.update_of_ne hj, f]
  change comm (basic a b) (ordProd f) = _
  rw [hr, hc, comm_ordProd]
  calc
    _ = (∑ j, if j = σ.symm b then ordProd (Function.update f j (fa j)) else 0) -
        (∑ j, if j = a then ordProd (Function.update f j (fb j)) else 0) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      change ordProd (Function.update f j (comm (basic a b) (entry (σ j) j (shift j)))) = _
      rw [entry_bracket _ _ _ _ _ (shift_central j), ordProd_update_sub]
      have h : b = σ j ↔ j = σ.symm b := by
        constructor
        · intro he
          rw [he, σ.symm_apply_apply]
        · intro he
          rw [he, σ.apply_symm_apply]
      rw [if_congr h rfl rfl, if_congr (eq_comm : a = j ↔ j = a) rfl rfl]
      simp only [fa, fb]
      split_ifs <;> simp only [ordProd_update_zero]
    _ = _ := by simp

private theorem comm_det (a b : Fin n) :
    comm (basic (k := k) a b) (capelliDet n k) = 0 := by
  rw [← shiftedDet_id]
  change comm (basic (k := k) a b) (∑ σ : Equiv.Perm (Fin n),
    (Equiv.Perm.sign σ : ℤ) • ordProd (fun j => entry (σ j) j (shift j))) = _
  simp only [comm_sum, comm_zsmul, comm_det_term, smul_sub, Finset.sum_sub_distrib]
  change shiftedDet (Function.update id b a) id -
    shiftedDet id (Function.update id a b) = 0
  by_cases h : a = b
  · subst b
    have hid : Function.update (id : Fin n → Fin n) a a = id := by
      funext i
      by_cases h : i = a <;> simp [Function.update_apply, h]
    simp [hid]
  · have hr : Function.update (id : Fin n → Fin n) b a a = Function.update id b a b := by
      simp [Function.update_of_ne h]
    have hc : Function.update (id : Fin n → Fin n) a b a = Function.update id a b b := by
      simp [Function.update_of_ne (Ne.symm h)]
    rw [shiftedDet_row_duplicate _ _ h hr, shiftedDet_col_duplicate _ _ h hc, sub_zero]

private theorem capelli_central (n : ℕ) (k : Type*) [CommRing k] (r : ℕ) :
    capelliCoeff n k r ∈ Subalgebra.center k (Ugl n k) := by
  apply central_of_basis
  intro a b
  have h := congrArg (fun p : Polynomial (Ugl n k) => p.coeff (n-r)) (comm_det (k := k) a b)
  simpa only [comm, basic, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_mul_C, Polynomial.coeff_zero, capelliCoeff] using h

-- A product belongs to this span as soon as it begins with a strictly lower matrix unit.
private def lowerRight (n : ℕ) (k : Type*) [CommRing k] : Submodule k (Ugl n k) :=
  Submodule.span k {z | ∃ (i j : Fin n) (u : Ugl n k), j < i ∧ z = glE n k i j * u}

private theorem lower_le_hc : lowerRight n k ≤ hcKernel n k := by
  apply Submodule.span_mono
  exact Set.subset_union_left

private theorem lower_gen (i j : Fin n) (u : Ugl n k) (h : j < i) :
    glE n k i j * u ∈ lowerRight n k :=
  Submodule.subset_span ⟨i, j, u, h, rfl⟩

private theorem lower_mul_right (x y : Ugl n k) (h : x ∈ lowerRight n k) :
    x * y ∈ lowerRight n k := by
  change x ∈ Submodule.span k _ at h
  induction h using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i, j, u, hh, rfl⟩ := hz
    rw [mul_assoc]
    exact lower_gen i j _ hh
  | zero => simpa using (lowerRight n k).zero_mem
  | add x y hx hy ihx ihy => simpa [add_mul] using (lowerRight n k).add_mem ihx ihy
  | smul a x hx ih => simpa [smul_mul_assoc] using (lowerRight n k).smul_mem a ih

private theorem lower_diag_left (a : Fin n) (x : Ugl n k) (h : x ∈ lowerRight n k) :
    glE n k a a * x ∈ lowerRight n k := by
  change x ∈ Submodule.span k _ at h
  induction h using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i, j, u, hh, rfl⟩ := hz
    have eq := gl_bracket (k := k) a a i j
    rw [← mul_assoc, ← sub_add_cancel (glE n k a a * glE n k i j) (glE n k i j * glE n k a a),
      eq, add_mul, sub_mul, mul_assoc]
    refine (lowerRight n k).add_mem ((lowerRight n k).sub_mem ?_ ?_) (lower_gen i j _ hh)
    · split_ifs with h'
      · subst i
        exact lower_gen a j u hh
      · simpa using (lowerRight n k).zero_mem
    · split_ifs with h'
      · subst j
        exact lower_gen i a u hh
      · simpa using (lowerRight n k).zero_mem
  | zero => simpa using (lowerRight n k).zero_mem
  | add x y hx hy ihx ihy => simpa [mul_add] using (lowerRight n k).add_mem ihx ihy
  | smul a x hx ih => simpa [mul_smul_comm] using (lowerRight n k).smul_mem a ih

private theorem lower_nat_left (m : ℕ) (x : Ugl n k) (hx : x ∈ lowerRight n k) :
    (m : Ugl n k) * x ∈ lowerRight n k := by
  simpa [nsmul_eq_mul] using (lowerRight n k).nsmul_mem hx m

private theorem lower_diag_poly (j : Fin n) (p : Polynomial (Ugl n k))
    (hp : ∀ m, p.coeff m ∈ lowerRight n k) (m : ℕ) :
    ((Polynomial.X + Polynomial.C (((n-1-j.val : ℕ) : Ugl n k) + glE n k j j)) * p).coeff m
      ∈ lowerRight n k := by
  rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, add_mul]
  refine (lowerRight n k).add_mem ?_ ((lowerRight n k).add_mem
    (lower_nat_left _ _ (hp _)) (lower_diag_left _ _ (hp _)))
  rw [(Polynomial.commute_X p).eq]
  cases m with
  | zero => simpa using (lowerRight n k).zero_mem
  | succ m => simpa using hp m

private def detFactor (σ : Equiv.Perm (Fin n)) (j : Fin n) : Polynomial (Ugl n k) :=
  if σ j = j then
    Polynomial.X + Polynomial.C (((n-1-j.val : ℕ) : Ugl n k) + glE n k j j)
  else Polynomial.C (glE n k (σ j) j)

private theorem lower_diag_prefix (σ : Equiv.Perm (Fin n)) (l : List (Fin n))
    (hl : ∀ j ∈ l, σ j = j) (p : Polynomial (Ugl n k))
    (hp : ∀ m, p.coeff m ∈ lowerRight n k) (m : ℕ) :
    (((l.map (detFactor σ)).prod * p).coeff m) ∈ lowerRight n k := by
  induction l generalizing m with
  | nil => simpa using hp m
  | cons j l ih =>
    simp only [List.map_cons, List.prod_cons, mul_assoc, detFactor, hl j (by simp), if_true]
    apply lower_diag_poly
    intro d
    exact ih (fun i hi => hl i (by simp [hi])) d

private theorem lower_perm_coeff (σ : Equiv.Perm (Fin n)) (hs : σ ≠ 1) (m : ℕ) :
    (ordProd (detFactor σ) : Polynomial (Ugl n k)).coeff m ∈ lowerRight n k := by
  classical
  let s : Finset (Fin n) := Finset.univ.filter (fun j => σ j ≠ j)
  have hne : s.Nonempty := by
    by_contra h
    apply hs
    apply Equiv.ext
    intro j
    by_contra hj
    exact h ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  let i := s.min' hne
  have hi : σ i ≠ i := (Finset.mem_filter.mp (Finset.min'_mem s hne)).2
  have hlt (j : Fin n) (hj : j < i) : σ j = j := by
    by_contra h
    exact (not_le_of_gt hj) (Finset.min'_le s _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  have hgt : i < σ i := lt_of_le_of_ne (le_of_not_gt fun h =>
    hi (σ.injective (hlt _ h).symm).symm) hi.symm
  have hh : i.val < (List.finRange n).length := by simpa using i.isLt
  have hspl := (List.take_append_drop i.val (List.finRange n)).symm
  rw [List.drop_eq_getElem_cons hh] at hspl
  have hi' : (List.finRange n)[i.val] = i := by simp
  rw [hi'] at hspl
  unfold ordProd
  rw (occs := .pos [1]) [hspl]
  simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]
  refine lower_diag_prefix σ _ ?_ _ (fun d => ?_) m
  · intro j hj
    obtain ⟨v, hv, rfl⟩ := List.mem_take_iff_getElem.mp hj
    apply hlt
    simpa only [List.getElem_finRange, Fin.lt_def, Fin.val_cast] using (Nat.lt_min.mp hv).1
  · rw [detFactor, if_neg hi, Polynomial.coeff_C_mul]
    exact lower_gen (σ i) i _ hgt

private theorem lower_det_diff (n : ℕ) (k : Type*) [CommRing k] (m : ℕ) :
    (capelliDet n k).coeff m -
      (ordProd (detFactor (1 : Equiv.Perm (Fin n))) : Polynomial (Ugl n k)).coeff m ∈
        lowerRight n k := by
  classical
  change (∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) •
    ordProd (detFactor σ)).coeff m - _ ∈ _
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin n)))]
  simp only [map_one, Units.val_one, one_zsmul, Polynomial.coeff_add, add_sub_cancel_left]
  rw [Polynomial.finset_sum_coeff]
  apply (lowerRight n k).sum_mem
  intro σ hσ
  change (Polynomial.lcoeff (Ugl n k) m)
    ((Equiv.Perm.sign σ : ℤ) • ordProd (detFactor σ)) ∈ _
  rw [map_zsmul]
  exact (lowerRight n k).toAddSubgroup.zsmul_mem (lower_perm_coeff σ (Finset.ne_of_mem_erase hσ) m) _

-- Shifted diagonal entries and Capelli coefficients can be evaluated in one commutative algebra.
private def diagCentralizer (n : ℕ) (k : Type*) [CommRing k] :=
  Subalgebra.centralizer k (Set.range (fun i : Fin n => glE n k i i))

private abbrev Mixed (n : ℕ) (k : Type*) [CommRing k] :=
  ↥(Subalgebra.center k (diagCentralizer n k))

private def mixedInclusion (n : ℕ) (k : Type*) [CommRing k] : Mixed n k →ₐ[k] Ugl n k :=
  (diagCentralizer n k).val.comp (Subalgebra.center k (diagCentralizer n k)).val

private theorem diag_comm (i j : Fin n) : Commute (glE n k i i) (glE n k j j) := by
  apply sub_eq_zero.mp
  rw [gl_bracket]
  by_cases h : i = j
  · subst j
    simp
  · simp [h]

private def diagElem (i : Fin n) : Mixed n k :=
  ⟨⟨glE n k i i, by
     rw [diagCentralizer, Subalgebra.mem_centralizer_iff]
     rintro _ ⟨j, rfl⟩
     exact (diag_comm (k := k) j i).eq⟩, by
    rw [Subalgebra.mem_center_iff]
    intro z
    apply Subtype.ext
    exact ((Subalgebra.mem_centralizer_iff k).mp z.property) _ ⟨i, rfl⟩ |>.symm⟩

private def centralElem (z : Ugl n k) (hz : z ∈ Subalgebra.center k (Ugl n k)) : Mixed n k :=
  ⟨⟨z, by
     rw [diagCentralizer, Subalgebra.mem_centralizer_iff]
     intro _ _
     exact Subalgebra.mem_center_iff.mp hz _⟩, by
    rw [Subalgebra.mem_center_iff]
    intro u
    apply Subtype.ext
    exact Subalgebra.mem_center_iff.mp hz u⟩

private theorem mixed_eval {A : Type*} [CommRing A] [Algebra k A]
    (φ : A →ₐ[k] Ugl n k) (f : Fin n → A) (p : MvPolynomial (Fin n) k) :
    φ (MvPolynomial.aeval f p) =
      ∑ d ∈ p.support, algebraMap k (Ugl n k) (p.coeff d) *
          ordProd (fun i => (φ (f i)) ^ d i) := by
  classical
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', map_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [map_mul, φ.commutes]
  congr 1
  rw [← List.toFinset_finRange n, List.prod_toFinset _ (List.nodup_finRange n)]
  rw [← List.prod_hom _ φ, List.map_map]
  unfold ordProd
  congr 1
  exact List.map_congr_left (fun i _ => map_pow φ (f i) (d i))

private theorem diag_coeff (i : Fin n) :
    (ordProd (detFactor (1 : Equiv.Perm (Fin n))) : Polynomial (Ugl n k)).coeff (n-(i.val+1)) =
      mixedInclusion n k
        (MvPolynomial.aeval (fun j => diagElem (k := k) j + ((n-1-j.val : ℕ) : Mixed n k))
          (MvPolynomial.esymm (Fin n) k (i.val+1))) := by
  classical
  let f := fun j : Fin n => diagElem (k := k) j + ((n-1-j.val : ℕ) : Mixed n k)
  let φ := mixedInclusion n k
  let m := n-(i.val+1)
  have hp : (ordProd (detFactor (1 : Equiv.Perm (Fin n))) : Polynomial (Ugl n k)) =
      (∏ j, (Polynomial.X + Polynomial.C (f j))).map φ.toRingHom := by
    rw [← List.toFinset_finRange n, List.prod_toFinset _ (List.nodup_finRange n)]
    change _ = (Polynomial.mapRingHom φ.toRingHom) _
    rw [← List.prod_hom _ (Polynomial.mapRingHom φ.toRingHom), List.map_map]
    unfold ordProd
    congr 1
    apply List.map_congr_left
    intro j _
    change detFactor _ j = Polynomial.map φ.toRingHom (Polynomial.X + Polynomial.C (f j))
    change _ = (Polynomial.mapRingHom φ.toRingHom) (Polynomial.X + Polynomial.C (f j))
    rw [map_add]
    change _ = Polynomial.map φ.toRingHom Polynomial.X + Polynomial.map φ.toRingHom (Polynomial.C (f j))
    rw [Polynomial.map_X, Polynomial.map_C]
    simp only [f, detFactor, Equiv.Perm.one_apply, if_true, map_add, map_natCast]
    change Polynomial.X + (((n - 1 - j.val : ℕ) : Polynomial (Ugl n k)) + Polynomial.C (glE n k j j)) =
      Polynomial.X + (Polynomial.C (glE n k j j) + ((n - 1 - j.val : ℕ) : Polynomial (Ugl n k)))
    rw [add_comm ((n - 1 - j.val : ℕ) : Polynomial (Ugl n k))]
  rw [hp, Polynomial.coeff_map]
  have hn : n - (n - (i.val+1)) = i.val+1 := by omega
  change φ ((∏ j, (Polynomial.X + Polynomial.C (f j))).coeff m) =
    φ (MvPolynomial.aeval f (MvPolynomial.esymm (Fin n) k (i.val+1)))
  rw [Finset.prod_X_add_C_coeff _ f (show m ≤ Finset.univ.card by simp [m])]
  simp only [Finset.card_univ, Fintype.card_fin, m, hn, MvPolynomial.esymm,
    map_sum, map_prod, MvPolynomial.aeval_X]

private theorem lower_eval_diff {A : Type*} [CommRing A] [Algebra k A]
    (φ : A →ₐ[k] Ugl n k) (f g : Fin n → A)
    (h : ∀ i, φ (f i) - φ (g i) ∈ lowerRight n k) (p : MvPolynomial (Fin n) k) :
    φ (MvPolynomial.aeval f p) - φ (MvPolynomial.aeval g p) ∈ lowerRight n k := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C, AlgHom.commutes, sub_self]
    exact (lowerRight n k).zero_mem
  | add p q hp hq =>
    simpa only [map_add, add_sub_add_comm] using (lowerRight n k).add_mem hp hq
  | mul_X p j hp =>
    simp only [map_mul, MvPolynomial.aeval_X]
    let a := φ (MvPolynomial.aeval f p)
    let b := φ (MvPolynomial.aeval g p)
    let c := φ (f j)
    let d := φ (g j)
    have hc : b * (c-d) = (c-d) * b := by
      change φ _ * (φ _ - φ _) = (φ _ - φ _) * φ _
      rw [← map_sub, ← map_mul, ← map_mul, mul_comm]
    have hh : a*c-b*d = (a-b)*c + (c-d)*b := by rw [← hc]; noncomm_ring
    change a*c-b*d ∈ _
    rw [hh]
    exact (lowerRight n k).add_mem (lower_mul_right _ _ hp) (lower_mul_right _ _ (h j))

private theorem hc_inv_spec (p : MvPolynomial (Fin n) k) (hp : (rhoShift n k p).IsSymmetric)
    (hc : ∀ r, capelliCoeff n k r ∈ Subalgebra.center k (Ugl n k)) :
    harishChandraInv n k p hp ∈ Subalgebra.center k (Ugl n k) ∧
      harishChandraInv n k p hp - cartanEmbed n k p ∈ hcKernel n k := by
  classical
  let e := MvPolynomial.esymmAlgEquiv (Fin n) k (Fintype.card_fin n)
  let q := e.symm ⟨rhoShift n k p, hp⟩
  let c := fun j : Fin n => centralElem (capelliCoeff n k (j.val+1)) (hc _)
  let d := fun j : Fin n => diagElem (k := k) j
  let s : MvPolynomial (Fin n) k →ₐ[k] Mixed n k := MvPolynomial.aeval (fun j : Fin n => d j + ((n-1-j.val : ℕ) : Mixed n k))
  let f := fun j : Fin n => s (MvPolynomial.esymm (Fin n) k (j.val+1))
  let φ := mixedInclusion n k
  have hi : φ (MvPolynomial.aeval c q) = harishChandraInv n k p hp :=
    mixed_eval φ c q
  have hd : φ (MvPolynomial.aeval d p) = cartanEmbed n k p :=
    mixed_eval φ d p
  constructor
  · unfold harishChandraInv
    dsimp only
    apply (Subalgebra.center k (Ugl n k)).sum_mem
    intro b _
    apply (Subalgebra.center k (Ugl n k)).mul_mem (Subalgebra.algebraMap_mem _ _)
    induction List.finRange n with
    | nil => exact (Subalgebra.center k (Ugl n k)).one_mem
    | cons j l ih =>
      exact (Subalgebra.center k (Ugl n k)).mul_mem
        ((Subalgebra.center k (Ugl n k)).pow_mem (hc (j.val+1)) _) ih
  · have hf (j : Fin n) : φ (c j) - φ (f j) ∈ lowerRight n k := by
      change capelliCoeff n k (j.val+1) - mixedInclusion n k (f j) ∈ _
      rw [← diag_coeff (k := k) j]
      exact lower_det_diff n k _
    have he : MvPolynomial.aeval (fun j : Fin n => MvPolynomial.esymm (Fin n) k (j.val+1)) q =
        rhoShift n k p := by
      rw [← MvPolynomial.esymmAlgHom_apply, ← MvPolynomial.esymmAlgEquiv_apply]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨rhoShift n k p, hp⟩)
    have heval : MvPolynomial.aeval f q = MvPolynomial.aeval d p := by
      change (MvPolynomial.aeval f) q = _
      rw [← MvPolynomial.comp_aeval _ s, AlgHom.comp_apply, he]
      have hs : s.comp (rhoShift n k) = MvPolynomial.aeval d := by
        apply MvPolynomial.algHom_ext
        intro j
        simp [s, rhoShift, AlgHom.comp_apply, map_natCast]
      exact AlgHom.congr_fun hs p
    have h := lower_eval_diff φ c f hf q
    rw [hi, heval, hd] at h
    exact lower_le_hc h

private theorem rho_p2 (k : Type*) [CommRing k] :
    rhoShift 2 k ((MvPolynomial.X 0 + MvPolynomial.C 1) * MvPolynomial.X 1)
      = MvPolynomial.esymm (Fin 2) k 2 := by
  have hu : (Finset.univ : Finset (Fin 2)).card = 2 := by decide
  rw [MvPolynomial.esymm, show (Finset.univ : Finset (Fin 2)).powersetCard 2 = {Finset.univ} by simpa only [hu] using Finset.powersetCard_self (Finset.univ : Finset (Fin 2)), Finset.sum_singleton, Fin.prod_univ_two]
  have h0 : (2 - 1 - ((0 : Fin 2) : ℕ)) = 1 := by decide
  have h1 : (2 - 1 - ((1 : Fin 2) : ℕ)) = 0 := by decide
  simp [rhoShift, h0, h1]

private theorem perm_fin_two (σ : Equiv.Perm (Fin 2)) :
    σ = 1 ∨ σ = Equiv.swap 0 1 := by
  have h := σ.injective.ne (show (0 : Fin 2) ≠ 1 by decide)
  have hc (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hc (σ 0) with h0 | h0 <;> rcases hc (σ 1) with h1 | h1
  · exact False.elim (h (h0.trans h1.symm))
  · left
    apply Equiv.ext
    intro i
    fin_cases i
    · exact h0
    · exact h1
  · right
    apply Equiv.ext
    intro i
    fin_cases i
    · simpa using h0
    · simpa using h1
  · exact False.elim (h (h0.trans h1.symm))

private theorem coeff_two (k : Type*) [CommRing k] :
    capelliCoeff 2 k 2 =
      (glE 2 k 0 0 + 1) * glE 2 k 1 1 - glE 2 k 1 0 * glE 2 k 0 1 := by
  have hp : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact perm_fin_two σ
  have hn : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by
    intro h
    have he := Equiv.congr_fun h (0 : Fin 2)
    simpa using he
  unfold capelliCoeff capelliDet
  rw [hp, Finset.sum_insert (by simpa using hn), Finset.sum_singleton]
  simp [List.finRange_succ, Equiv.Perm.sign_swap, sub_eq_add_neg, add_left_comm, add_assoc, add_comm]
  abel

private theorem hc_two (k : Type*) [CommRing k] :
    let p2 : MvPolynomial (Fin 2) k :=
      (MvPolynomial.X 0 + MvPolynomial.C 1) * MvPolynomial.X 1
    ∃ (hp2 : (rhoShift 2 k p2).IsSymmetric),
      harishChandraInv 2 k p2 hp2 =
        (glE 2 k 0 0 + 1) * glE 2 k 1 1 - glE 2 k 1 0 * glE 2 k 0 1 := by
  classical
  dsimp only
  have hp : (rhoShift 2 k ((MvPolynomial.X 0 + MvPolynomial.C 1) * MvPolynomial.X 1)).IsSymmetric := by
    rw [rho_p2]
    exact MvPolynomial.esymm_isSymmetric _ _ _
  refine ⟨hp, ?_⟩
  have he := MvPolynomial.esymmAlgEquiv_symm_apply k (Fintype.card_fin 2) (1 : Fin 2)
  rw [← coeff_two]
  unfold harishChandraInv
  dsimp only
  have hq :
      (MvPolynomial.esymmAlgEquiv (Fin 2) k (Fintype.card_fin 2)).symm
        ⟨rhoShift 2 k ((MvPolynomial.X 0 + MvPolynomial.C 1) * MvPolynomial.X 1), hp⟩ =
        MvPolynomial.X 1 := by
    convert he using 2
    exact Subtype.ext (rho_p2 k)
  rw [hq]
  by_cases ht : Nontrivial k
  · letI := ht
    simp [MvPolynomial.support_X, MvPolynomial.coeff_X, List.finRange_succ,
      Finsupp.single_apply, show (0 : Fin 2) ≠ 1 by decide]
  · letI : Subsingleton k := not_nontrivial_iff_subsingleton.mp ht
    have h01 : (0 : Ugl 2 k) = 1 := by
      simpa using congrArg (algebraMap k (Ugl 2 k)) (Subsingleton.elim (0 : k) 1)
    exact (subsingleton_of_zero_eq_one h01).elim _ _

-- The matrix Lie algebra acts on polynomial functions by linear vector fields.
private abbrev MatPoly (n : ℕ) (k : Type*) [CommRing k] :=
  MvPolynomial (Fin n × Fin n) k

private def matrixDer (M : Matrix (Fin n) (Fin n) k) :
    Derivation k (MatPoly n k) (MatPoly n k) :=
  MvPolynomial.mkDerivation k (fun x => ∑ a, M a x.1 • MvPolynomial.X (a,x.2))

private theorem matrixDer_X (M : Matrix (Fin n) (Fin n) k) (i j : Fin n) :
    matrixDer M (MvPolynomial.X (i,j)) = ∑ a, M a i • MvPolynomial.X (a,j) :=
  MvPolynomial.mkDerivation_X _ _ (i,j)

private theorem matrixDer_single_X (a b i j : Fin n) :
    matrixDer (Matrix.single a b (1 : k)) (MvPolynomial.X (i,j)) =
      if i = b then MvPolynomial.X (a,j) else 0 := by
  classical
  rw [matrixDer_X]
  simp [Matrix.single_apply, eq_comm, ite_and, Finset.sum_ite]

local instance matLie : LieRing (Matrix (Fin n) (Fin n) k) :=
  LieRing.ofAssociativeRing

local instance endLie : LieRing (Module.End k (MatPoly n k)) :=
  LieRing.ofAssociativeRing

private def matrixDerHom : Matrix (Fin n) (Fin n) k →ₗ⁅k⁆ Module.End k (MatPoly n k) where
  toFun M := (matrixDer M).toLinearMap
  map_add' M N := by
    have h : matrixDer (M + N) = matrixDer M + matrixDer N := by
      apply MvPolynomial.derivation_ext
      rintro ⟨i,j⟩
      simp [matrixDer_X, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
    exact congrArg Derivation.toLinearMap h
  map_smul' c M := by
    have h : matrixDer (c • M) = c • matrixDer M := by
      apply MvPolynomial.derivation_ext
      rintro ⟨i,j⟩
      simp [matrixDer_X, Matrix.smul_apply, Finset.smul_sum, smul_smul]
    exact congrArg Derivation.toLinearMap h
  map_lie' {M N} := by
    have hprod (A B : Matrix (Fin n) (Fin n) k) (i j : Fin n) :
        matrixDer (A * B) (MvPolynomial.X (i,j)) =
          matrixDer A (matrixDer B (MvPolynomial.X (i,j))) := by
      rw [matrixDer_X, matrixDer_X B]
      simp only [map_sum]
      have hterm (b : Fin n) :
          matrixDer A (B b i • MvPolynomial.X (b,j)) =
            ∑ a, (A a b * B b i) • MvPolynomial.X (a,j) := by
        change (matrixDer A).toLinearMap (B b i • MvPolynomial.X (b,j)) = _
        rw [map_smul]
        change B b i • matrixDer A (MvPolynomial.X (b,j)) = _
        simp only [matrixDer_X, Finset.smul_sum, smul_smul, mul_comm (B b i)]
      simp only [hterm, Matrix.mul_apply, Finset.sum_smul]
      exact Finset.sum_comm
    have h : matrixDer (M * N - N * M) = ⁅matrixDer M, matrixDer N⁆ := by
      apply MvPolynomial.derivation_ext
      rintro ⟨i,j⟩
      rw [Derivation.commutator_apply, ← hprod M N, ← hprod N M]
      simp only [matrixDer_X, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]
    exact congrArg Derivation.toLinearMap h

private def matRep (n : ℕ) (k : Type*) [CommRing k] :
    Ugl n k →ₐ[k] Module.End k (MatPoly n k) :=
  UniversalEnvelopingAlgebra.lift k matrixDerHom

private theorem matRep_gl (i j : Fin n) (p : MatPoly n k) :
    matRep n k (glE n k i j) p = matrixDer (Matrix.single i j (1 : k)) p := by
  unfold matRep glE
  rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

private theorem deriv_prod {A : Type*} [CommRing A] [Algebra k A] {I : Type*} [DecidableEq I]
    (D : Derivation k A A) (s : Finset I) (f : I → A) :
    D (∏ i ∈ s, f i) = ∑ j ∈ s, ∏ i ∈ s, Function.update f j (D (f j)) i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, D.leibniz, smul_eq_mul, smul_eq_mul, ih,
      Finset.sum_insert hi, add_comm (f i * _), mul_comm (∏ j ∈ s, f j), Finset.mul_sum]
    congr 1
    · rw [Finset.prod_insert hi, Function.update_self]
      congr 1
      apply Finset.prod_congr rfl
      intro j hj
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
    · apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.prod_insert hi, Function.update_of_ne (Ne.symm (ne_of_mem_of_not_mem hj hi))]

private def colIndex (d : Fin n) (i : Fin (d.val+1)) : Fin n :=
  Fin.castLE (by omega) i

private def minor (d : Fin n) (r : Fin (d.val+1) → Fin n) : MatPoly n k :=
  Matrix.det (Matrix.of (fun i j => MvPolynomial.X (r i, colIndex d j)))

private theorem minor_deriv (a b d : Fin n) (r : Fin (d.val+1) → Fin n) :
    matrixDer (Matrix.single a b (1 : k)) (minor d r) =
      ∑ i, if r i = b then minor d (Function.update r i a) else 0 := by
  classical
  let D := matrixDer (Matrix.single a b (1 : k))
  have hm (r' : Fin (d.val+1) → Fin n) :
      minor (k := k) d r' = ∑ σ : Equiv.Perm (Fin (d.val+1)),
        (Equiv.Perm.sign σ : ℤ) • ∏ i, MvPolynomial.X (r' i, colIndex d (σ i)) := by
    unfold minor
    rw [← Matrix.det_transpose, Matrix.det_apply]
    rfl
  change D (minor d r) = _
  simp only [hm, map_sum, map_zsmul, deriv_prod]
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs with hi
  · apply Finset.sum_congr rfl
    intro σ _
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    by_cases hj : j = i
    · subst j
      simp [D, matrixDer_single_X, hi]
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]
  · apply Finset.sum_eq_zero
    intro σ _
    rw [Finset.prod_eq_zero (Finset.mem_univ i)]
    · simp
    · simp [D, matrixDer_single_X, hi]

private theorem minor_eq_zero_of_repeat (d : Fin n) (r : Fin (d.val+1) → Fin n)
    {i j : Fin (d.val+1)} (hn : i ≠ j) (h : r i = r j) :
    minor (k := k) d r = 0 := by
  apply Matrix.det_zero_of_row_eq hn
  funext t
  change MvPolynomial.X (r i, colIndex d t) = MvPolynomial.X (r j, colIndex d t)
  rw [h]

private def evalId : MatPoly n k →+* k :=
  MvPolynomial.eval (fun x => if x.1 = x.2 then 1 else 0)

private theorem eval_minor_diag (d : Fin n) :
    evalId (minor (k := k) d (colIndex d)) = 1 := by
  unfold minor
  rw [RingHom.map_det]
  have h : Matrix.of (fun i j : Fin (d.val+1) => evalId (MvPolynomial.X (colIndex d i, colIndex d j))) =
      (1 : Matrix (Fin (d.val+1)) (Fin (d.val+1)) k) := by
    ext i j
    have hh : colIndex d i = colIndex d j ↔ i = j := by
      simp [colIndex, Fin.ext_iff]
    simp [evalId, Matrix.one_apply, hh]
  change (Matrix.of (fun i j => evalId (MvPolynomial.X (colIndex d i, colIndex d j)))).det = _
  rw [h, Matrix.det_one]

private theorem lower_eval_minor (a b d : Fin n) (h : b < a)
    (r : Fin (d.val+1) → Fin n) (hr : Function.Injective r) :
    evalId (matrixDer (Matrix.single a b (1 : k)) (minor d r)) = 0 := by
  rw [minor_deriv, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  split_ifs with hi
  · unfold minor
    rw [RingHom.map_det]
    by_cases hb : b.val < d.val+1
    · let j : Fin (d.val+1) := ⟨b.val,hb⟩
      apply Matrix.det_eq_zero_of_column_eq_zero j
      intro t
      change evalId (MvPolynomial.X (Function.update r i a t, colIndex d j)) = 0
      have hcol : colIndex d j = b := Fin.ext rfl
      have hh : Function.update r i a t ≠ b := by
        by_cases ht : t = i
        · subst t
          simpa using (ne_of_gt h)
        · rw [Function.update_of_ne ht]
          exact fun ht' => ht (hr (ht'.trans hi.symm))
      simp [evalId, hcol, hh]
    · apply Matrix.det_eq_zero_of_row_eq_zero i
      intro j
      change evalId (MvPolynomial.X (Function.update r i a i, colIndex d j)) = 0
      rw [Function.update_self]
      have hh : a ≠ colIndex d j := by
        intro he
        have hv := congrArg Fin.val he
        simp only [colIndex, Fin.val_castLE] at hv
        have := j.isLt
        have := Fin.val_fin_lt.mpr h
        omega
      simp [evalId, hh]
  · simp

private theorem upper_minor_diag (a b d : Fin n) (h : a < b) :
    matrixDer (Matrix.single a b (1 : k)) (minor d (colIndex d)) = 0 := by
  rw [minor_deriv]
  apply Finset.sum_eq_zero
  intro i _
  split_ifs with hi
  · have ha : a.val < d.val+1 := by
      have hv : i.val = b.val := congrArg Fin.val hi
      have := i.isLt
      have := Fin.val_fin_lt.mpr h
      omega
    let j : Fin (d.val+1) := ⟨a.val,ha⟩
    have h' : i ≠ j := by
      intro he
      exact (ne_of_lt h) (show a = b from (Fin.ext rfl : colIndex d j = a).symm.trans (he ▸ hi))
    apply minor_eq_zero_of_repeat _ _ h'
    rw [Function.update_self, Function.update_of_ne (Ne.symm h')]
    exact (Fin.ext rfl : colIndex d j = a).symm
  · rfl

private theorem diag_minor_diag (a d : Fin n) :
    matrixDer (Matrix.single a a (1 : k)) (minor d (colIndex d)) =
      if a ≤ d then minor d (colIndex d) else 0 := by
  rw [minor_deriv]
  by_cases ha : a ≤ d
  · rw [if_pos ha]
    let i : Fin (d.val+1) := ⟨a.val, by have := Fin.val_fin_le.mpr ha; omega⟩
    rw [Finset.sum_eq_single i]
    · have hh : colIndex d i = a := Fin.ext rfl
      rw [if_pos hh, ← hh, Function.update_eq_self]
    · intro j _ hj
      rw [if_neg]
      intro hj'
      apply hj
      exact Fin.ext (show j.val = a.val from congrArg (Fin.val : Fin n → ℕ) hj')
    · simp
  · rw [if_neg ha]
    apply Finset.sum_eq_zero
    intro i _
    rw [if_neg]
    intro h
    apply ha
    have hv : i.val = a.val := congrArg Fin.val h
    exact Fin.val_fin_le.mp (by have := i.isLt; omega)

-- The first-column minors generate a stable subalgebra. At the identity, lower matrix
-- units act trivially after evaluation on this subalgebra.
private def flagAlgebra (n : ℕ) (k : Type*) [CommRing k] : Subalgebra k (MatPoly n k) :=
  Algebra.adjoin k {p | ∃ (d : Fin n) (r : Fin (d.val+1) → Fin n),
    Function.Injective r ∧ p = minor d r}

private theorem minor_mem_flag (d : Fin n) (r : Fin (d.val+1) → Fin n) :
    minor (k := k) d r ∈ flagAlgebra n k := by
  classical
  by_cases hr : Function.Injective r
  · exact Algebra.subset_adjoin ⟨d, r, hr, rfl⟩
  · have hh : ¬ ∀ i j, r i = r j → i = j := fun hc => hr (fun {_ _} => hc _ _)
    obtain ⟨i, hi⟩ := Classical.not_forall.mp hh
    obtain ⟨j, hj⟩ := Classical.not_forall.mp hi
    have hij : r i = r j := by
      by_contra hn
      exact hj (fun h => (hn h).elim)
    have hn : i ≠ j := fun h => hj (fun _ => h)
    rw [minor_eq_zero_of_repeat d r hn hij]
    exact (flagAlgebra n k).zero_mem

private theorem flag_deriv (a b : Fin n) (p : MatPoly n k) (hp : p ∈ flagAlgebra n k) :
    matrixDer (Matrix.single a b (1 : k)) p ∈ flagAlgebra n k ∧
      (b < a → evalId (matrixDer (Matrix.single a b (1 : k)) p) = 0) := by
  classical
  let D := matrixDer (Matrix.single a b (1 : k))
  change D p ∈ flagAlgebra n k ∧ (b < a → evalId (D p) = 0)
  apply Algebra.adjoin_induction (s := {p | ∃ (d : Fin n) (r : Fin (d.val+1) → Fin n),
      Function.Injective r ∧ p = minor d r}) (p := fun p _ =>
        D p ∈ flagAlgebra n k ∧ (b < a → evalId (D p) = 0)) _ _ _ _ hp
  · rintro z ⟨d, r, hr, rfl⟩
    refine ⟨?_, fun h => lower_eval_minor a b d h r hr⟩
    dsimp [D]
    rw [minor_deriv]
    apply (flagAlgebra n k).sum_mem
    intro i _
    split_ifs
    · exact minor_mem_flag _ _
    · exact (flagAlgebra n k).zero_mem
  · intro z
    simp only [Derivation.map_algebraMap, map_zero, implies_true, and_true]
    exact (flagAlgebra n k).zero_mem
  · intro x y hx hy ihx ihy
    exact ⟨by simpa only [map_add] using (flagAlgebra n k).add_mem ihx.1 ihy.1,
      fun h => by simp only [map_add, ihx.2 h, ihy.2 h, add_zero]⟩
  · intro x y hx hy ihx ihy
    constructor
    · rw [D.leibniz, smul_eq_mul, smul_eq_mul]
      exact (flagAlgebra n k).add_mem ((flagAlgebra n k).mul_mem hx ihy.1)
        ((flagAlgebra n k).mul_mem hy ihx.1)
    · intro h
      simp only [D.leibniz, smul_eq_mul, map_add, map_mul, ihx.2 h, ihy.2 h,
        mul_zero, add_zero]

private theorem flag_matRep (u : Ugl n k) (p : MatPoly n k) (hp : p ∈ flagAlgebra n k) :
    matRep n k u p ∈ flagAlgebra n k := by
  obtain ⟨t, rfl⟩ := (UniversalEnvelopingAlgebra.ringCon k
    (Matrix (Fin n) (Fin n) k)).mkₐ_surjective (α := k) u
  change matRep n k (UniversalEnvelopingAlgebra.mkAlgHom k (Matrix (Fin n) (Fin n) k) t) p ∈ _
  induction t using TensorAlgebra.induction generalizing p with
  | algebraMap r =>
    rw [AlgHom.commutes, AlgHom.commutes]
    change r • p ∈ _
    exact (flagAlgebra n k).smul_mem hp r
  | ι M =>
    change matRep n k (UniversalEnvelopingAlgebra.ι k M) p ∈ _
    rw [matrix_expansion M]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    apply (flagAlgebra n k).sum_mem
    intro i _
    apply (flagAlgebra n k).sum_mem
    intro j _
    change M i j • matRep n k (glE n k i j) p ∈ _
    rw [matRep_gl]
    exact (flagAlgebra n k).smul_mem ((flag_deriv i j p hp).1) _
  | mul u v hu hv =>
    simp only [map_mul, Module.End.mul_apply]
    exact hu _ (hv _ hp)
  | add u v hu hv =>
    simp only [map_add, LinearMap.add_apply]
    exact (flagAlgebra n k).add_mem (hu _ hp) (hv _ hp)

private theorem deriv_eigen_pow {A : Type*} [CommRing A] [Algebra k A]
    (D : Derivation k A A) (p : A) (c : k) (h : D p = c • p) (m : ℕ) :
    D (p ^ m) = ((m : k) * c) • p ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, D.leibniz, ih, h, Nat.cast_succ]
    simp only [smul_eq_mul, Algebra.smul_def, map_mul, map_add, map_one]
    ring

private theorem deriv_eigen_prod {A I : Type*} [CommRing A] [Algebra k A]
    (D : Derivation k A A) (s : Finset I) (f : I → A) (c : I → k)
    (h : ∀ i ∈ s, D (f i) = c i • f i) :
    D (∏ i ∈ s, f i) = (∑ i ∈ s, c i) • ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, D.leibniz, h i (by simp), ih (fun j hj => h j (by simp [hj])),
      Finset.sum_insert hi]
    simp only [smul_eq_mul, Algebra.smul_def, map_add]
    ring

-- Powers of the leading principal minors realize weights given by suffix sums.
private def highest (m : Fin n → ℕ) : MatPoly n k :=
  ∏ j, (minor (k := k) j (colIndex j)) ^ m j

private def tailSum {A : Type*} [AddCommMonoid A] (f : Fin n → A) (i : Fin n) : A :=
  ∑ j, if i ≤ j then f j else 0

private theorem eval_highest (m : Fin n → ℕ) : evalId (highest (k := k) m) = 1 := by
  simp [highest, map_prod, eval_minor_diag]

private theorem highest_mem_flag (m : Fin n → ℕ) : highest (k := k) m ∈ flagAlgebra n k := by
  apply (flagAlgebra n k).prod_mem
  intro j _
  exact (flagAlgebra n k).pow_mem (minor_mem_flag _ _) _

private theorem matRep_upper_highest (a b : Fin n) (h : a < b) (m : Fin n → ℕ) :
    matRep n k (glE n k a b) (highest m) = 0 := by
  rw [matRep_gl]
  unfold highest
  rw [deriv_eigen_prod _ _ _ (fun _ => (0 : k))]
  · simp
  · intro j _
    rw [deriv_eigen_pow _ _ 0 (by simp [upper_minor_diag a b j h])]
    simp

private theorem matRep_diag_highest (a : Fin n) (m : Fin n → ℕ) :
    matRep n k (glE n k a a) (highest m) =
      tailSum (fun j => (m j : k)) a • highest m := by
  rw [matRep_gl]
  unfold highest tailSum
  apply deriv_eigen_prod
  intro j _
  let c : k := if a ≤ j then 1 else 0
  have hc : (m j : k) * c = if a ≤ j then (m j : k) else 0 := by
    by_cases h : a ≤ j <;> simp [c,h]
  rw [← hc]
  apply deriv_eigen_pow
  by_cases h : a ≤ j <;> simp [c, diag_minor_diag a j, h]

private theorem hc_vanish (m : Fin n → ℕ) (u : Ugl n k) (hu : u ∈ hcKernel n k) :
    evalId (matRep n k u (highest m)) = 0 := by
  change u ∈ Submodule.span k _ at hu
  induction hu using Submodule.span_induction with
  | mem z hz =>
    rcases hz with ⟨i,j,w,h,rfl⟩ | ⟨i,j,w,h,rfl⟩
    · rw [map_mul, Module.End.mul_apply, matRep_gl]
      exact (flag_deriv i j _ (flag_matRep w _ (highest_mem_flag m))).2 h
    · rw [map_mul, Module.End.mul_apply, matRep_upper_highest i j h, map_zero, map_zero]
  | zero => simp
  | add x y hx hy ihx ihy => simp [ihx, ihy]
  | smul a x hx ih =>
    rw [map_smul, LinearMap.smul_apply, Algebra.smul_def, map_mul, ih, mul_zero]

private theorem end_pow_eigen {A : Type*} [AddCommGroup A] [Module k A]
    (f : Module.End k A) (x : A) (c : k) (h : f x = c • x) (m : ℕ) :
    (f ^ m) x = c ^ m • x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_smul, h, smul_smul, pow_succ]

private theorem matRep_cartan (m : Fin n → ℕ) (p : MvPolynomial (Fin n) k) :
    evalId (matRep n k (cartanEmbed n k p) (highest m)) =
      MvPolynomial.eval (tailSum (fun j => (m j : k))) p := by
  classical
  let v := highest (k := k) m
  let w := tailSum (fun j => (m j : k))
  have hl (d : Fin n →₀ ℕ) (l : List (Fin n)) :
      (matRep n k ((l.map fun i => (glE n k i i) ^ d i).prod)) v =
        (l.map fun i => w i ^ d i).prod • v := by
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.prod_cons, map_mul, map_pow, Module.End.mul_apply, ih, map_smul]
      have h : matRep n k (glE n k i i) v = w i • v := matRep_diag_highest i m
      rw [end_pow_eigen _ _ _ h, smul_smul, mul_comm (w i ^ d i)]
  unfold cartanEmbed
  rw [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']
  simp only [map_sum, LinearMap.sum_apply, map_mul, Module.End.mul_apply,
    AlgHom.commutes, Module.algebraMap_end_apply]
  apply Finset.sum_congr rfl
  intro d _
  change evalId (p.coeff d • matRep n k _ v) = _
  rw [hl, smul_smul, Algebra.smul_def, map_mul]
  rw [show evalId v = 1 from eval_highest m, mul_one]
  rw [show evalId (algebraMap k (MatPoly n k) _) = _ from (MvPolynomial.aeval (fun x : Fin n × Fin n =>
    if x.1 = x.2 then (1 : k) else 0)).commutes _]
  change _ * (List.map (fun i => w i ^ d i) (List.finRange n)).prod = _ * ∏ i, w i ^ d i
  rw [← List.toFinset_finRange n, List.prod_toFinset _ (List.nodup_finRange n)]
  rfl

private theorem tailSum_surj {A : Type*} [AddCommGroup A] (m : ℕ) :
    Function.Surjective (tailSum (n := m) (A := A)) := by
  induction m with
  | zero =>
    intro x
    exact ⟨x, Subsingleton.elim _ _⟩
  | succ m ih =>
    intro x
    obtain ⟨y, hy⟩ := ih (x ∘ Fin.succ)
    refine ⟨Fin.cases (x 0 - ∑ i, y i) y, ?_⟩
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [tailSum, Fin.sum_univ_succ]
      simp
    · rw [tailSum, Fin.sum_univ_succ]
      have hj : ¬ j.succ ≤ (0 : Fin (m+1)) := by
        intro h
        change j.val + 1 ≤ 0 at h
        omega
      simp only [hj, if_false, zero_add, Fin.cases_succ, Fin.succ_le_succ_iff]
      exact congrFun hy j

private theorem hc_inj (n : ℕ) (k : Type*) [CommRing k] [IsDomain k] [CharZero k]
    (p₁ p₂ : MvPolynomial (Fin n) k)
    (h : cartanEmbed n k p₁ - cartanEmbed n k p₂ ∈ hcKernel n k) : p₁ = p₂ := by
  let t : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k :=
    MvPolynomial.aeval (tailSum (fun i : Fin n => MvPolynomial.X i))
  have he (x : Fin n → k) (p : MvPolynomial (Fin n) k) :
      MvPolynomial.eval x (t p) = MvPolynomial.eval (tailSum x) p := by
    let e : MvPolynomial (Fin n) k →ₐ[k] k := MvPolynomial.aeval x
    change (e.comp t) p = (MvPolynomial.aeval (R := k) (tailSum x)) p
    have hh : e.comp t = MvPolynomial.aeval (tailSum x) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, t, MvPolynomial.aeval_X, e, tailSum, map_sum, apply_ite, map_zero]
    rw [hh]
  have hh : t p₁ = t p₂ := by
    apply MvPolynomial.funext_set (fun _ => Set.range (Nat.cast : ℕ → k))
    · exact fun _ => Set.infinite_range_of_injective Nat.cast_injective
    · intro x hx
      have hxx : ∀ i, ∃ m : ℕ, (m : k) = x i := fun i => hx i (Set.mem_univ i)
      choose m hm using hxx
      have hh := hc_vanish m _ h
      simp only [map_sub, LinearMap.sub_apply, matRep_cartan, sub_eq_zero] at hh
      have hx' : (fun j => (m j : k)) = x := funext hm
      simpa only [he, hx'] using hh
  letI : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  apply MvPolynomial.funext
  intro x
  obtain ⟨y, rfl⟩ := tailSum_surj (A := k) n x
  simpa only [he] using congrArg (MvPolynomial.eval y) hh

end
end OMA

theorem OMA.solution : type_of% @OMA.S_mo_434332.main := by
  refine ⟨OMA.capelli_central, ?_, OMA.hc_inj, OMA.hc_two⟩
  intro n k _ p hp
  exact OMA.hc_inv_spec p hp (OMA.capelli_central n k)
