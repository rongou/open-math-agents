import OMAStatements.S_mo_240083
/-
Crux. For every type A with a ring structure and a ℚ-algebra structure,
all a b : A with Commute a b, and every n : ℕ,
  ∑ k ∈ Finset.range (n + 1),
    (((n.choose k : ℚ) * bernoulli k) / (n - k + 1 : ℕ)) •
      (a ^ k * ∑ i ∈ Finset.range (n - k + 1), (a + b) ^ i * b ^ (n - k - i)) = b ^ n.
-/
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Multilinear.TensorProduct
import Mathlib.LinearAlgebra.TensorAlgebra.ToTensorPower
import Mathlib.GroupTheory.Perm.Fin

open Finset
namespace PBW
noncomputable section

private theorem geom_domain {A : Type*} [CommRing A] [IsDomain A] (a b : A)
    (ha : a ≠ 0) (n : ℕ) :
    (∑ i ∈ range (n+1), (a+b)^i * b^(n-i)) =
      ∑ i ∈ range (n+1), (n+1).choose (i+1) • (a^i * b^(n-i)) := by
  apply mul_right_cancel₀ ha
  apply add_right_cancel (b := b^(n+1))
  calc
    _ = (a+b)^(n+1) := by simpa using geom_sum₂_mul_add a b (n+1)
    _ = _ := by
      rw [(Commute.all a b).add_pow, Finset.sum_range_succ']
      simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one,
        Nat.sub_zero, Finset.sum_mul, nsmul_eq_mul]
      apply congrArg (fun x => x + b^(n+1))
      apply sum_congr rfl
      intro i hi
      rw [show n + 1 - (i + 1) = n-i by omega, pow_succ]
      ring

private theorem geom_comm {A : Type*} [CommRing A] (a b : A) (n : ℕ) :
    (∑ i ∈ range (n+1), (a+b)^i * b^(n-i)) =
      ∑ i ∈ range (n+1), (n+1).choose (i+1) • (a^i * b^(n-i)) := by
  let f : Bool → A := fun t => if t then a else b
  have h := geom_domain (MvPolynomial.X true : MvPolynomial Bool ℤ)
    (MvPolynomial.X false) (MvPolynomial.X_ne_zero _) n
  have e := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom A) f) h
  simpa [f] using e

private theorem geom_noncomm {A : Type*} [Ring A] {a b : A} (h : Commute a b) (n : ℕ) :
    (∑ i ∈ range (n+1), (a+b)^i * b^(n-i)) =
      ∑ i ∈ range (n+1), (n+1).choose (i+1) • (a^i * b^(n-i)) := by
  let s : Set A := {a, b}
  have hc : ∀ x ∈ s, ∀ y ∈ s, x * y = y * x := by
    intro x hx y hy
    simp only [s, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rfl
    · exact h
    · exact h.symm
    · rfl
  letI := Algebra.adjoinCommRingOfComm ℤ hc
  let a' : Algebra.adjoin ℤ s := ⟨a, Algebra.subset_adjoin (by simp [s])⟩
  let b' : Algebra.adjoin ℤ s := ⟨b, Algebra.subset_adjoin (by simp [s])⟩
  have e := congrArg (Algebra.adjoin ℤ s).val (geom_comm a' b' n)
  simpa [a', b'] using e

private theorem rat_factorial_ne (n : ℕ) : (n.factorial : ℚ) ≠ 0 := by
  exact_mod_cast Nat.factorial_ne_zero n

private theorem cast_choose_factorial (n k : ℕ) (hk : k ≤ n) :
    ((n.choose k : ℕ) : ℚ) * k.factorial * (n-k).factorial = n.factorial := by
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk

private theorem bern_coeff (n : ℕ) :
    (∑ k ∈ range (n+1),
      (bernoulli k / k.factorial) * (( (n-k+1).factorial : ℚ)⁻¹)) =
        if n = 0 then 1 else 0 := by
  calc
    _ = ∑ k ∈ range (n+1),
        (((n+1).choose k : ℚ) * bernoulli k) / (n+1).factorial := by
      apply sum_congr rfl
      intro k hk
      have he : n+1-k = n-k+1 := by simp only [mem_range] at hk; omega
      have h := cast_choose_factorial (n+1) k (by simp only [mem_range] at hk; omega)
      rw [he] at h
      field_simp [rat_factorial_ne]
      linear_combination -bernoulli k * h
    _ = _ := by
      rw [← sum_div, sum_bernoulli]
      cases n <;> simp

variable {A : Type*} [Ring A] [Algebra ℚ A]

private def bernS (a : A) : PowerSeries A :=
  PowerSeries.mk fun k => (bernoulli k / k.factorial) • a^k

private def integralS (a : A) : PowerSeries A :=
  PowerSeries.mk fun k => (( (k+1).factorial : ℚ)⁻¹) • a^k

private def expS (a : A) : PowerSeries A :=
  PowerSeries.mk fun k => ((k.factorial : ℚ)⁻¹) • a^k

private theorem bern_mul_integral (a : A) : bernS a * integralS a = 1 := by
  ext n
  simp only [PowerSeries.coeff_mul, bernS, integralS, PowerSeries.coeff_mk,
    PowerSeries.coeff_one]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun k j => (bernoulli k / k.factorial) • a^k * (( (j+1).factorial : ℚ)⁻¹) • a^j)]
  calc
    _ = (∑ k ∈ range (n+1),
        (bernoulli k / k.factorial) * (( (n-k+1).factorial : ℚ)⁻¹)) • a^n := by
      rw [Finset.sum_smul]
      apply sum_congr rfl
      intro k hk
      have hn : k + (n-k) = n := by simp only [mem_range] at hk; omega
      rw [smul_mul_smul_comm, ← pow_add, hn]
    _ = _ := by rw [bern_coeff]; split <;> simp_all

private theorem integral_mul_exp {a b : A} (h : Commute a b) (n : ℕ) :
    PowerSeries.coeff n (integralS a * expS b) =
      (( (n+1).factorial : ℚ)⁻¹) • ∑ i ∈ range (n+1), (a+b)^i * b^(n-i) := by
  simp only [PowerSeries.coeff_mul, integralS, expS, PowerSeries.coeff_mk]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun k j => (( (k+1).factorial : ℚ)⁻¹) • a^k * ((j.factorial : ℚ)⁻¹) • b^j),
    geom_noncomm h, Finset.smul_sum]
  apply sum_congr rfl
  intro k hk
  have he : n+1-(k+1) = n-k := by omega
  have hf := cast_choose_factorial (n+1) (k+1) (by simp only [mem_range] at hk; omega)
  rw [he] at hf
  rw [smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
  congr 1
  field_simp [rat_factorial_ne]
  linear_combination -hf

theorem bern_geom {a b : A} (h : Commute a b) (n : ℕ) :
    (∑ k ∈ range (n+1),
      (((n.choose k : ℚ) * bernoulli k) / (n-k+1 : ℕ)) •
        (a^k * ∑ i ∈ range (n-k+1), (a+b)^i * b^(n-k-i))) = b^n := by
  have he : bernS a * (integralS a * expS b) = expS b := by
    rw [← mul_assoc, bern_mul_integral, one_mul]
  have hc := congrArg (PowerSeries.coeff n) he
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun k j => PowerSeries.coeff k (bernS a) * PowerSeries.coeff j (integralS a * expS b))] at hc
  simp only [bernS, PowerSeries.coeff_mk] at hc
  simp only [integral_mul_exp h] at hc
  simp only [expS, PowerSeries.coeff_mk] at hc
  have hh := congrArg (fun z : A => (n.factorial : ℚ) • z) hc
  change (n.factorial : ℚ) • (_ : A) = (n.factorial : ℚ) • (_ : A) at hh
  rw [Finset.smul_sum] at hh
  simp only [smul_mul_smul_comm, smul_smul, mul_inv_cancel₀
    (rat_factorial_ne n), one_smul] at hh
  refine Eq.trans (sum_congr rfl ?_) hh
  intro k hk
  have hf := cast_choose_factorial n k (by simp only [mem_range] at hk; omega)
  congr 1
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp [rat_factorial_ne]
  rw [← hf]
  <;> ring
end

section Diagonal
open OMA.S_mo_240083
variable {R L : Type*} [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]

private theorem mulLeft_pow_apply {A : Type*} [Ring A] [Algebra R A]
    (y x : A) (n : ℕ) : ((LinearMap.mulLeft R y : Module.End R A)^n) x = y^n * x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, pow_succ']; simp [mul_assoc]

private theorem mulRight_pow_apply {A : Type*} [Ring A] [Algebra R A]
    (y x : A) (n : ℕ) : ((LinearMap.mulRight R y : Module.End R A)^n) x = x * y^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, pow_succ]; simp [mul_assoc]

private theorem ad_pow_apply (y x : L) (n : ℕ) :
    (((LinearMap.mulLeft R ((UniversalEnvelopingAlgebra.ι R) y) : Module.End R (UniversalEnvelopingAlgebra R L)) - LinearMap.mulRight R ((UniversalEnvelopingAlgebra.ι R) y))^n) ((UniversalEnvelopingAlgebra.ι R) x) =
      (UniversalEnvelopingAlgebra.ι R) (iterAd (List.replicate n y) x) := by
  induction n with
  | zero => simp [iterAd]
  | succ n ih =>
    letI : LieRing (UniversalEnvelopingAlgebra R L) := LieRing.ofAssociativeRing
    letI : LieAlgebra R (UniversalEnvelopingAlgebra R L) := LieAlgebra.ofAssociativeAlgebra
    rw [pow_succ', Module.End.mul_apply, ih, List.replicate_succ, iterAd, LieHom.map_lie]
    rfl

theorem bernoulli_word (x y : L) (n : ℕ) :
    (∑ k ∈ range (n+1),
      algebraMap ℚ R (((n.choose k : ℚ) * bernoulli k) / (n-k+1 : ℕ)) •
        ∑ i ∈ range (n-k+1), ((UniversalEnvelopingAlgebra.ι R) y)^i * (UniversalEnvelopingAlgebra.ι R) (iterAd (List.replicate k y) x) *
          ((UniversalEnvelopingAlgebra.ι R) y)^(n-k-i)) = (UniversalEnvelopingAlgebra.ι R) x * ((UniversalEnvelopingAlgebra.ι R) y)^n := by
  let a : Module.End R (UniversalEnvelopingAlgebra R L) := LinearMap.mulLeft R ((UniversalEnvelopingAlgebra.ι R) y)
  let b : Module.End R (UniversalEnvelopingAlgebra R L) := LinearMap.mulRight R ((UniversalEnvelopingAlgebra.ι R) y)
  letI : Algebra ℚ (Module.End R (UniversalEnvelopingAlgebra R L)) := Algebra.compHom _ (algebraMap ℚ R)
  have hab : Commute a b := by
    apply LinearMap.ext
    intro z
    exact (mul_assoc ((UniversalEnvelopingAlgebra.ι R) y) z ((UniversalEnvelopingAlgebra.ι R) y)).symm
  have hd : Commute (a-b) b := Commute.sub_left hab (Commute.refl b)
  have hsum (m k : ℕ) : Commute ((a-b)^k)
      (∑ i ∈ range (m+1), a^i * b^(m-i)) := by
    apply Commute.sum_right
    intro i hi
    exact ((Commute.sub_left (Commute.refl a) hab.symm).pow_pow _ _).mul_right (hd.pow_pow _ _)
  have hh := congrArg (fun f : Module.End R (UniversalEnvelopingAlgebra R L) => f ((UniversalEnvelopingAlgebra.ι R) x)) (bern_geom hd n)
  simp only [sub_add_cancel, LinearMap.sum_apply] at hh
  rw [show (b^n) ((UniversalEnvelopingAlgebra.ι R) x) = (UniversalEnvelopingAlgebra.ι R) x * ((UniversalEnvelopingAlgebra.ι R) y)^n from mulRight_pow_apply _ _ _] at hh
  refine Eq.trans (sum_congr rfl ?_) hh
  intro k hk
  rw [show (a-b)^k * (∑ i ∈ range (n-k+1), a^i * b^(n-k-i)) =
    _ from hsum (n-k) k]
  change _ = algebraMap ℚ R _ •
    (∑ i ∈ range (n-k+1), a^i * b^(n-k-i)) (((a-b)^k) ((UniversalEnvelopingAlgebra.ι R) x))
  rw [show ((a-b)^k) ((UniversalEnvelopingAlgebra.ι R) x) = (UniversalEnvelopingAlgebra.ι R) (iterAd (List.replicate k y) x) from ad_pow_apply _ _ _]
  congr 1
  simp only [LinearMap.sum_apply, Module.End.mul_apply, a, b,
    mulLeft_pow_apply, mulRight_pow_apply, mul_assoc]
end Diagonal
end PBW


open Finset OMA.S_mo_240083
open scoped TensorProduct
namespace PBW
noncomputable section
variable {R L : Type*} [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]

private abbrev Envel (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] :=
  UniversalEnvelopingAlgebra R L

private def unperm (n : ℕ) : MultilinearMap R (fun _ : Fin n => L) (Envel R L) :=
  (UniversalEnvelopingAlgebra.mkAlgHom R L).toLinearMap.compMultilinearMap
    (TensorAlgebra.tprod R L n)

private def symML (n : ℕ) : MultilinearMap R (fun _ : Fin n => L) (Envel R L) :=
  algebraMap ℚ R ((n.factorial : ℚ)⁻¹) •
    ∑ σ : Equiv.Perm (Fin n), (unperm n).domDomCongr σ

private theorem symML_apply {n : ℕ} (y : Fin n → L) :
    symML n y = symProduct (R := R) y := by
  simp only [symML, MultilinearMap.smul_apply, MultilinearMap.sum_apply,
    MultilinearMap.domDomCongr_apply, unperm, LinearMap.compMultilinearMap_apply,
    AlgHom.toLinearMap_apply, TensorAlgebra.tprod_apply, symProduct]
  congr 1
  apply sum_congr rfl
  intro σ hσ
  simp only [List.ofFn_comp', map_list_prod, List.map_map]
  rfl

private theorem sym_perm {n : ℕ} (y : Fin n → L) (τ : Equiv.Perm (Fin n)) :
    symProduct (R := R) (y ∘ τ) = symProduct y := by
  unfold symProduct
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ : Equiv.Perm (Fin n) =>
    (List.ofFn fun i => UniversalEnvelopingAlgebra.ι R (y (σ i))).prod)

private def tensorSym : TensorAlgebra R L →ₗ[R] Envel R L :=
  (DirectSum.toModule R ℕ _ fun n => PiTensorProduct.lift (symML n)).comp
    TensorAlgebra.equivDirectSum.toLinearEquiv.toLinearMap

private theorem tensorSym_tprod {n : ℕ} (y : Fin n → L) :
    tensorSym ((TensorAlgebra.tprod R L n) y) = symProduct y := by
  have h : TensorAlgebra.equivDirectSum ((TensorAlgebra.tprod R L n) y) =
      DirectSum.lof R ℕ (fun n => TensorPower R n L) n (PiTensorProduct.tprod R y) := by
    apply TensorAlgebra.equivDirectSum.symm.injective
    rw [AlgEquiv.symm_apply_apply]
    exact (TensorAlgebra.ofDirectSum_of_tprod y).symm
  change (DirectSum.toModule R ℕ _ fun n => PiTensorProduct.lift (symML n))
    (TensorAlgebra.equivDirectSum ((TensorAlgebra.tprod R L n) y)) = _
  rw [h, DirectSum.toModule_lof, PiTensorProduct.lift.tprod, symML_apply]

private theorem tensor_word_induction {P : TensorAlgebra R L → Prop}
    (word : ∀ (n : ℕ) (y : Fin n → L), P ((TensorAlgebra.tprod R L n) y))
    (zero : P 0)
    (smul : ∀ (r : R) (a : TensorAlgebra R L), P a → P (r • a))
    (add : ∀ a b, P a → P b → P (a+b))
    (a : TensorAlgebra R L) : P a := by
  rw [← TensorAlgebra.equivDirectSum.symm_apply_apply a]
  generalize TensorAlgebra.equivDirectSum a = t
  induction t using DirectSum.induction_on with
  | zero => simpa using zero
  | add a b ha hb => simpa only [map_add] using add _ _ ha hb
  | of n t =>
    induction t using PiTensorProduct.induction_on with
    | smul_tprod r y =>
      change P (TensorAlgebra.ofDirectSum
        (DirectSum.lof R ℕ (fun n => TensorPower R n L) n (r • PiTensorProduct.tprod R y)))
      rw [map_smul, map_smul]
      change P (r • TensorAlgebra.ofDirectSum
        (DirectSum.of (fun n => TensorPower R n L) n (PiTensorProduct.tprod R y)))
      rw [TensorAlgebra.ofDirectSum_of_tprod]
      exact smul r _ (word n y)
    | add x y hx hy => simpa only [map_add] using add _ _ hx hy

private def appendPerm {n m : ℕ} (e : Equiv.Perm (Fin n))
    (f : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (n+m)) :=
  finSumFinEquiv.symm.trans ((e.sumCongr f).trans finSumFinEquiv)

private theorem append_comp {n m : ℕ} (x : Fin n → L) (y : Fin m → L)
    (e : Equiv.Perm (Fin n)) (f : Equiv.Perm (Fin m)) :
    (Fin.append x y) ∘ (appendPerm e f) = Fin.append (x ∘ e) (y ∘ f) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [appendPerm, Function.comp_def]
  · simp [appendPerm, Function.comp_def]

private theorem swap_pair (x y : L) :
    (Fin.cons x (fun _ : Fin 1 => y)) ∘ Equiv.swap (0 : Fin 2) 1 =
      Fin.cons y (fun _ : Fin 1 => x) := by
  funext i
  fin_cases i <;> simp

private theorem tensorSym_swap (x y : L) (a b : TensorAlgebra R L) :
    tensorSym ((a * (TensorAlgebra.ι R x * TensorAlgebra.ι R y)) * b) =
      tensorSym ((a * (TensorAlgebra.ι R y * TensorAlgebra.ι R x)) * b) := by
  induction a using tensor_word_induction with
  | word n u =>
    induction b using tensor_word_induction with
    | word m v =>
      let p : Fin 2 → L := Fin.cons x (fun _ : Fin 1 => y)
      let q : Fin 2 → L := Fin.cons y (fun _ : Fin 1 => x)
      let e := appendPerm (appendPerm (Equiv.refl (Fin n)) (Equiv.swap (0 : Fin 2) 1))
        (Equiv.refl (Fin m))
      have he : (Fin.append (Fin.append u p) v) ∘ e = Fin.append (Fin.append u q) v := by
        simp only [e, append_comp, p, q, swap_pair]
        rfl
      have hp : (TensorAlgebra.tprod R L (n+2+m)) (Fin.append (Fin.append u p) v) =
          (TensorAlgebra.tprod R L n) u * (TensorAlgebra.ι R x * TensorAlgebra.ι R y) *
            (TensorAlgebra.tprod R L m) v := by
        simp only [TensorAlgebra.tprod_apply]
        rw [List.ofFn_comp' (Fin.append (Fin.append u p) v), List.ofFn_fin_append,
          List.ofFn_fin_append, List.map_append, List.map_append, List.prod_append,
          List.prod_append]
        simp [p, List.ofFn_succ, List.map_ofFn] <;> rfl
      have hq : (TensorAlgebra.tprod R L (n+2+m)) (Fin.append (Fin.append u q) v) =
          (TensorAlgebra.tprod R L n) u * (TensorAlgebra.ι R y * TensorAlgebra.ι R x) *
            (TensorAlgebra.tprod R L m) v := by
        simp only [TensorAlgebra.tprod_apply]
        rw [List.ofFn_comp' (Fin.append (Fin.append u q) v), List.ofFn_fin_append,
          List.ofFn_fin_append, List.map_append, List.map_append, List.prod_append,
          List.prod_append]
        simp [q, List.ofFn_succ, List.map_ofFn] <;> rfl
      rw [← hp, ← hq, tensorSym_tprod, tensorSym_tprod, ← he, sym_perm]
    | zero => simp
    | smul r b ih => simpa only [mul_smul_comm, map_smul] using congrArg (r • ·) ih
    | add a b ha hb => simp only [mul_add, map_add, ha, hb]
  | zero => simp
  | smul r a ih => simpa only [smul_mul_assoc, map_smul] using congrArg (r • ·) ih
  | add a b ha hb => simp only [add_mul, map_add, ha, hb]

private theorem tensorSym_rel {a b : TensorAlgebra R L}
    (h : TensorAlgebra.symRingCon R L a b) :
    ∀ l r, tensorSym ((l*a)*r) = tensorSym ((l*b)*r) := by
  change RingConGen.Rel (TensorAlgebra.SymRel R L) a b at h
  induction h with
  | of a b h =>
    cases h
    exact fun l r => tensorSym_swap _ _ l r
  | refl a => simp
  | symm h ih => exact fun l r => (ih l r).symm
  | trans h₁ h₂ ih₁ ih₂ => exact fun l r => (ih₁ l r).trans (ih₂ l r)
  | add h₁ h₂ ih₁ ih₂ => exact fun l r => by simp only [mul_add, add_mul, map_add, ih₁, ih₂]
  | @mul w x y z h₁ h₂ ih₁ ih₂ =>
    intro l r
    calc
      _ = tensorSym ((l*w)*(y*r)) := by simp only [mul_assoc]
      _ = tensorSym ((l*x)*(y*r)) := ih₁ l (y*r)
      _ = tensorSym ((l*x*y)*r) := by simp only [mul_assoc]
      _ = tensorSym ((l*x*z)*r) := ih₂ (l*x) r
      _ = _ := by simp only [mul_assoc]

def sym (R L : Type*) [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L] :
    SymmetricAlgebra R L →ₗ[R] Envel R L where
  toFun x := Quotient.liftOn x tensorSym fun a b h => by
    simpa only [one_mul, mul_one] using tensorSym_rel h 1 1
  map_add' x y := by
    induction x using Quotient.inductionOn
    induction y using Quotient.inductionOn
    exact map_add tensorSym _ _
  map_smul' r x := by
    induction x using Quotient.inductionOn
    exact map_smul tensorSym _ _

theorem sym_monomial {n : ℕ} (y : Fin n → L) :
    sym R L (∏ i, SymmetricAlgebra.ι R L (y i)) = symProduct y := by
  rw [← List.prod_ofFn, List.ofFn_comp' y (SymmetricAlgebra.ι R L)]
  have h : (List.map (SymmetricAlgebra.ι R L) (List.ofFn y)).prod =
      SymmetricAlgebra.algHom R L ((TensorAlgebra.tprod R L n) y) := by
    rw [TensorAlgebra.tprod_apply, List.ofFn_comp' y (TensorAlgebra.ι R), map_list_prod,
      List.map_map]
    rfl
  rw [h]
  exact tensorSym_tprod y

theorem sym_unique (f g : SymmetricAlgebra R L →ₗ[R] Envel R L)
    (hf : ∀ {n : ℕ} (y : Fin n → L), f (∏ i, SymmetricAlgebra.ι R L (y i)) = symProduct y)
    (hg : ∀ {n : ℕ} (y : Fin n → L), g (∏ i, SymmetricAlgebra.ι R L (y i)) = symProduct y) :
    f = g := by
  ext a
  have h : Function.Surjective (SymmetricAlgebra.algHom R L) := by
    intro z
    induction z using Quotient.inductionOn with
    | h t => exact ⟨t, rfl⟩
  obtain ⟨a, rfl⟩ := h a
  induction a using tensor_word_induction with
  | zero => simp
  | word n y =>
    have h : SymmetricAlgebra.algHom R L ((TensorAlgebra.tprod R L n) y) =
        ∏ i, SymmetricAlgebra.ι R L (y i) := by
      rw [← List.prod_ofFn, TensorAlgebra.tprod_apply]
      simp only [List.ofFn_comp', map_list_prod, List.map_map]
      rfl
    rw [h, hf, hg]
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul r a ha => simp only [map_smul, ha]
end
end PBW
namespace PBW
open Finset OMA.S_mo_240083
noncomputable section

variable {R L : Type*} [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]

private theorem rat_scale_nat {M : Type*} [AddCommMonoid M] [Module R M]
    (q : ℚ) (n : ℕ) (m : M) :
    algebraMap ℚ R q • (n • m) = algebraMap ℚ R (q * n) • m := by
  rw [← Nat.cast_smul_eq_nsmul R, smul_smul, map_mul, map_natCast]

private theorem inv_fact_mul_fact (n : ℕ) :
    (n.factorial : ℚ)⁻¹ * n.factorial = 1 := inv_mul_cancel₀ (rat_factorial_ne n)

private theorem symProduct_const (y : L) (n : ℕ) :
    symProduct (R := R) (fun _ : Fin n => y) = UniversalEnvelopingAlgebra.ι R y ^ n := by
  classical
  simp only [symProduct, List.ofFn_const, List.prod_replicate, sum_const, card_univ,
    Fintype.card_perm, Fintype.card_fin, rat_scale_nat, inv_fact_mul_fact, map_one, one_smul]

private theorem bernoulli_const (x y : L) (n : ℕ) :
    bernoulliStarMonomial (R := R) x (fun _ : Fin n => y) =
      ∑ k ∈ range (n + 1),
        algebraMap ℚ R ((n.choose k : ℚ) * bernoulli k) •
          (SymmetricAlgebra.ι R L (iterAd (List.replicate k y) x) *
            SymmetricAlgebra.ι R L y ^ (n - k)) := by
  classical
  simp only [bernoulliStarMonomial, List.ofFn_const, List.take_replicate, List.drop_replicate,
    List.prod_replicate]
  rw [sum_comm]
  simp only [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, smul_sum,
    rat_scale_nat, inv_fact_mul_fact, map_one, one_smul]
  apply sum_congr rfl
  intro k hk
  rw [min_eq_left (by simp only [mem_range] at hk; omega)]

private theorem perm_fin_fst {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) :
    (Equiv.Perm.decomposeFin σ).1 = σ 0 := by
  simp [Equiv.Perm.decomposeFin, Equiv.Perm.decomposeOption_apply, Equiv.permCongr_apply]

private theorem list_prod_update_const {A : Type*} [Monoid A]
    (v w : A) {n : ℕ} (j : Fin (n+1)) :
    (List.ofFn (Function.update (fun _ : Fin (n+1) => w) j v)).prod =
      w ^ (j : ℕ) * v * w ^ (n-(j : ℕ)) := by
  rw [List.ofFn_eq_map, (List.nodup_finRange _).map_update, if_pos (by simp),
    List.idxOf_finRange]
  change ((List.map (Function.const _ w) (List.finRange (n+1))).set j v).prod = _
  rw [List.map_const, List.length_finRange, List.prod_set]
  simp only [List.take_replicate, List.drop_replicate, List.prod_replicate, List.length_replicate,
    if_pos j.isLt, min_eq_left (Nat.le_of_lt j.isLt)]
  congr 1
  congr 1
  omega

private theorem inverse_succ_factorial_mul (n : ℕ) :
    (( (n+1).factorial : ℚ)⁻¹) * n.factorial = ((n+1 : ℕ) : ℚ)⁻¹ := by
  have hn : ((n+1 : ℕ) : ℚ) ≠ 0 := by positivity
  rw [Nat.factorial_succ, Nat.cast_mul]
  field_simp [rat_factorial_ne]

private theorem symProduct_spike (z y : L) (n : ℕ) :
    symProduct (R := R) (Fin.cons (α := fun _ => L) z (fun _ : Fin n => y)) =
      algebraMap ℚ R (((n+1 : ℕ) : ℚ)⁻¹) • ∑ i ∈ range (n+1),
        UniversalEnvelopingAlgebra.ι R y ^ i * UniversalEnvelopingAlgebra.ι R z *
          UniversalEnvelopingAlgebra.ι R y ^ (n-i) := by
  classical
  let F : ℕ → Envel R L := fun i =>
    UniversalEnvelopingAlgebra.ι R y ^ i * UniversalEnvelopingAlgebra.ι R z *
      UniversalEnvelopingAlgebra.ι R y ^ (n-i)
  have h (σ : Equiv.Perm (Fin (n+1))) :
      (List.ofFn (fun i => UniversalEnvelopingAlgebra.ι R
        (Fin.cons (α := fun _ => L) z (fun _ : Fin n => y) (σ i)))).prod = F (σ.symm 0) := by
    have hp : (fun i => UniversalEnvelopingAlgebra.ι R
        (Fin.cons (α := fun _ => L) z (fun _ : Fin n => y) (σ i))) =
          Function.update (fun _ : Fin (n+1) => UniversalEnvelopingAlgebra.ι R y)
            (σ.symm 0) (UniversalEnvelopingAlgebra.ι R z) := by
      funext i
      by_cases hi : i = σ.symm 0
      · subst i
        simp
      · have he : σ i ≠ 0 := by
          intro e
          apply hi
          rw [← e, σ.symm_apply_apply]
        rw [Function.update_of_ne hi]
        obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr he
        rw [← hj]
        rfl
    rw [hp, list_prod_update_const]
  unfold symProduct
  simp_rw [h]
  let e := (Equiv.inv (Equiv.Perm (Fin (n+1)))).trans Equiv.Perm.decomposeFin
  have he (σ : Equiv.Perm (Fin (n+1))) : (e σ).1 = σ.symm 0 := perm_fin_fst _
  simp_rw [← he]
  rw [e.sum_comp (fun x : Fin (n+1) × Equiv.Perm (Fin n) => F x.1), Fintype.sum_prod_type]
  simp only [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, ← smul_sum,
    Fin.sum_univ_eq_sum_range F, rat_scale_nat, inverse_succ_factorial_mul]
  rfl

private theorem sym_on_spike
    {f : SymmetricAlgebra R L →ₗ[R] Envel R L}
    (hf : ∀ {n : ℕ} (y : Fin n → L), f (∏ i, SymmetricAlgebra.ι R L (y i)) = symProduct y)
    (z y : L) (n : ℕ) :
    f (SymmetricAlgebra.ι R L z * SymmetricAlgebra.ι R L y ^ n) =
      algebraMap ℚ R (((n+1 : ℕ) : ℚ)⁻¹) • ∑ i ∈ range (n+1),
        UniversalEnvelopingAlgebra.ι R y ^ i * UniversalEnvelopingAlgebra.ι R z *
          UniversalEnvelopingAlgebra.ι R y ^ (n-i) := by
  have h := hf (Fin.cons (α := fun _ => L) z (fun _ : Fin n => y))
  simpa [symProduct_spike, Fin.prod_univ_succ] using h

theorem diagonal
    {f : SymmetricAlgebra R L →ₗ[R] Envel R L}
    (hf : ∀ {n : ℕ} (y : Fin n → L), f (∏ i, SymmetricAlgebra.ι R L (y i)) = symProduct y)
    (x y : L) (n : ℕ) :
    UniversalEnvelopingAlgebra.ι R x * f (SymmetricAlgebra.ι R L y ^ n) =
      f (∑ k ∈ range (n+1), algebraMap ℚ R ((n.choose k : ℚ) * bernoulli k) •
        (SymmetricAlgebra.ι R L (iterAd (List.replicate k y) x) *
          SymmetricAlgebra.ι R L y ^ (n-k))) := by
  have h := hf (fun _ : Fin n => y)
  simp only [prod_const, card_univ, Fintype.card_fin, symProduct_const] at h
  rw [h]
  simp only [map_sum, map_smul, sym_on_spike hf, smul_smul, ← map_mul, ← div_eq_mul_inv]
  exact (bernoulli_word x y n).symm

theorem sym_unit
    {f : SymmetricAlgebra R L →ₗ[R] Envel R L}
    (hf : ∀ {n : ℕ} (y : Fin n → L), f (∏ i, SymmetricAlgebra.ι R L (y i)) = symProduct y) :
    f 1 = 1 := by
  simpa [symProduct_const] using hf (fun _ : Fin 0 => (0 : L))

theorem sym_generator
    {f : SymmetricAlgebra R L →ₗ[R] Envel R L}
    (hf : ∀ {n : ℕ} (y : Fin n → L), f (∏ i, SymmetricAlgebra.ι R L (y i)) = symProduct y)
    (x : L) : f (SymmetricAlgebra.ι R L x) = UniversalEnvelopingAlgebra.ι R x := by
  simpa [symProduct_const] using hf (fun _ : Fin 1 => x)

end
end PBW
namespace PBW
open Finset OMA.S_mo_240083
open scoped TensorProduct
noncomputable section
variable {R L : Type*} [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]

private theorem polarization {M N : Type*} [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] {n : ℕ}
    (f : MultilinearMap R (fun _ : Fin n => M) N)
    (hs : ∀ (v : Fin n → M) (σ : Equiv.Perm (Fin n)), f (v ∘ σ) = f v)
    (hd : ∀ a : M, f (fun _ => a) = 0) (v : Fin n → M) : f v = 0 := by
  classical
  let image (g : Fin n → Fin n) := univ.image g
  let S (t : Finset (Fin n)) : N :=
    ∑ g ∈ univ.filter (fun g => image g = t), f (v ∘ g)
  have hS (t : Finset (Fin n)) : S t = 0 := by
    induction t using Finset.strongInductionOn with
    | _ t ih =>
      let subs := (univ : Finset (Finset (Fin n))).filter (· ⊆ t)
      have ht : t ∈ subs := by simp [subs]
      have hg : ∑ u ∈ subs, S u = 0 := by
        unfold S
        rw [sum_fiberwise_eq_sum_filter univ subs image]
        have he : univ.filter (fun g => image g ∈ subs) = Fintype.piFinset (fun _ : Fin n => t) := by
          ext g
          simp [subs, image, Fintype.mem_piFinset, image_subset_iff]
        rw [he]
        simpa only [Function.comp_def, ← f.map_sum_finset (fun _ j => v j)] using
          hd (∑ j ∈ t, v j)
      rw [sum_eq_single t (fun u hu he => ih u (ssubset_of_subset_of_ne
        ((mem_filter.mp hu).2) he)) (fun hn => False.elim (hn ht))] at hg
      exact hg
  have he : S univ = ∑ σ : Equiv.Perm (Fin n), f (v ∘ σ) := by
    unfold S
    have hv (g : Fin n → Fin n) (hg : g ∈ univ.filter (fun g => image g = univ)) :
        Function.Bijective g := by
      have hsur : Function.Surjective g := by
        intro j
        have h := (mem_filter.mp hg).2
        have hj : j ∈ image g := by simp [h]
        simpa [image] using hj
      exact ⟨Finite.injective_iff_surjective.mpr hsur, hsur⟩
    refine sum_bij' (fun g hg => Equiv.ofBijective g (hv g hg)) (fun σ _ => ⇑σ)
      (fun _ _ => mem_univ _) ?_ (fun _ _ => rfl) (fun _ _ => Equiv.ext fun _ => rfl)
      (fun _ _ => rfl)
    intro σ hσ
    simpa [image, Finset.eq_univ_iff_forall] using (show ∀ j, ∃ i, σ i = j from σ.surjective)
  have hw := hS univ
  rw [he] at hw
  simp only [hs, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin] at hw
  have hr := congrArg (fun z : N => algebraMap ℚ R ((n.factorial : ℚ)⁻¹) • z) hw
  simpa only [rat_scale_nat, inv_fact_mul_fact, map_one, one_smul, smul_zero] using hr

private def symmetrized {M N : Type*} [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] {n : ℕ}
    (f : MultilinearMap R (fun _ : Fin n => M) N) :
    MultilinearMap R (fun _ : Fin n => M) N :=
  algebraMap ℚ R ((n.factorial : ℚ)⁻¹) • ∑ σ : Equiv.Perm (Fin n), f.domDomCongr σ

private theorem symmetrized_apply {M N : Type*} [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] {n : ℕ}
    (f : MultilinearMap R (fun _ : Fin n => M) N) (v : Fin n → M) :
    symmetrized f v = algebraMap ℚ R ((n.factorial : ℚ)⁻¹) •
      ∑ σ : Equiv.Perm (Fin n), f (v ∘ σ) := by
  simp only [symmetrized, MultilinearMap.smul_apply, MultilinearMap.sum_apply,
    MultilinearMap.domDomCongr_apply]
  rfl

private theorem symmetrized_perm {M N : Type*} [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] {n : ℕ}
    (f : MultilinearMap R (fun _ : Fin n => M) N) (v : Fin n → M) (τ : Equiv.Perm (Fin n)) :
    symmetrized f (v ∘ τ) = symmetrized f v := by
  simp only [symmetrized_apply]
  rw [← Equiv.sum_comp (Equiv.mulLeft τ) (fun σ : Equiv.Perm (Fin n) => f (v ∘ σ))]
  rfl

private def wordML {A : Type*} [Ring A] [Algebra R A] (f : L →ₗ[R] A) (n : ℕ) :
    MultilinearMap R (fun _ : Fin n => L) A :=
  (TensorAlgebra.lift R f).toLinearMap.compMultilinearMap (TensorAlgebra.tprod R L n)

private theorem wordML_apply {A : Type*} [Ring A] [Algebra R A] (f : L →ₗ[R] A)
    {n : ℕ} (y : Fin n → L) :
    wordML f n y = (List.ofFn fun i => f (y i)).prod := by
  simp only [wordML, LinearMap.compMultilinearMap_apply, AlgHom.toLinearMap_apply,
    TensorAlgebra.tprod_apply, List.ofFn_comp' y, map_list_prod, List.map_map]
  have h : (⇑(TensorAlgebra.lift R f) ∘ ⇑(TensorAlgebra.ι R)) = ⇑f := by
    funext z
    exact TensorAlgebra.lift_ι_apply f z
  rw [h]

private def evEnd (x : L) : Module.End R L →ₗ[R] L where
  toFun f := f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem list_ad (xs : List L) (x : L) :
    ((xs.map (LieAlgebra.ad R L)).prod) x = iterAd xs x := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply, ih, iterAd]
    rfl

local instance : LieRing (Module.End R L) := LieRing.ofAssociativeRing
private def cutML (x : L) (k m : ℕ) :
    MultilinearMap R (fun _ : Fin (k+m) => L) (SymmetricAlgebra R L) :=
  let left := ((SymmetricAlgebra.ι R L).comp (evEnd x)).compMultilinearMap
    (wordML (LieAlgebra.ad R L).toLinearMap k)
  let right := wordML (SymmetricAlgebra.ι R L) m
  (TensorProduct.lift (LinearMap.mul R (SymmetricAlgebra R L))).compMultilinearMap
    ((left.domCoprod right).domDomCongr finSumFinEquiv)

private theorem cutML_apply (x : L) {k m : ℕ} (y : Fin (k+m) → L) :
    cutML x k m y =
      SymmetricAlgebra.ι R L (iterAd ((List.ofFn y).take k) x) *
        ((List.ofFn (fun i => SymmetricAlgebra.ι R L (y i))).drop k).prod := by
  have hy : List.ofFn y = List.ofFn (fun i => y (Fin.castAdd m i)) ++
      List.ofFn (fun i => y (Fin.natAdd k i)) := by
    rw [← List.ofFn_fin_append, Fin.append_castAdd_natAdd]
  simp only [cutML, LinearMap.compMultilinearMap_apply, MultilinearMap.domDomCongr_apply,
    MultilinearMap.domCoprod_apply, TensorProduct.lift.tmul,
    LinearMap.comp_apply, wordML_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  rw [List.ofFn_comp' (fun i => y (Fin.castAdd m i)), hy, List.ofFn_comp' y, hy,
    List.map_append]
  simp only [← List.ofFn_comp', List.length_ofFn] at *
  have htake := List.take_left
    (l₁ := List.ofFn (fun i => y (Fin.castAdd m i))) (l₂ := List.ofFn (fun i => y (Fin.natAdd k i)))
  have hdrop := List.drop_left
    (l₁ := List.ofFn (fun i => SymmetricAlgebra.ι R L (y (Fin.castAdd m i))))
    (l₂ := List.ofFn (fun i => SymmetricAlgebra.ι R L (y (Fin.natAdd k i))))
  simp only [List.length_ofFn] at htake hdrop
  rw [htake, hdrop]
  rw [List.ofFn_comp' (fun i => y (Fin.castAdd m i))]
  change SymmetricAlgebra.ι R L
    (((List.ofFn (fun i => y (Fin.castAdd m i))).map (LieAlgebra.ad R L)).prod x) * _ = _
  rw [list_ad]

private def bernML (x : L) (n : ℕ) :
    MultilinearMap R (fun _ : Fin n => L) (SymmetricAlgebra R L) :=
  symmetrized (∑ k : Fin (n+1),
    algebraMap ℚ R ((n.choose k : ℚ) * bernoulli k) •
      (cutML x k (n-k)).domDomCongr (finCongr (Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt))))

private theorem bernML_apply (x : L) {n : ℕ} (v : Fin n → L) :
    bernML (R := R) x n v = bernoulliStarMonomial x v := by
  simp only [bernML, symmetrized_apply, bernoulliStarMonomial, MultilinearMap.sum_apply,
    MultilinearMap.smul_apply, MultilinearMap.domDomCongr_apply, cutML_apply]
  congr 1
  apply sum_congr rfl
  intro σ hσ
  rw [Finset.sum_fin_eq_sum_range]
  apply sum_congr rfl
  intro k hk
  rw [dif_pos (mem_range.mp hk)]
  congr 1
  have hc := Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hk))
  rw [List.ofFn_congr hc, List.ofFn_congr hc]
  rfl

theorem mixed
    {f : SymmetricAlgebra R L →ₗ[R] Envel R L}
    (hf : ∀ {n : ℕ} (y : Fin n → L), f (∏ i, SymmetricAlgebra.ι R L (y i)) = symProduct y)
    (x : L) {n : ℕ} (v : Fin n → L) :
    UniversalEnvelopingAlgebra.ι R x * f (∏ i, SymmetricAlgebra.ι R L (v i)) =
      f (bernoulliStarMonomial x v) := by
  let g := (LinearMap.mulLeft R (UniversalEnvelopingAlgebra.ι R x)).compMultilinearMap
    (symML n) - f.compMultilinearMap (bernML x n)
  have hg (v : Fin n → L) : g v =
      UniversalEnvelopingAlgebra.ι R x * symProduct v - f (bernoulliStarMonomial x v) := by
    simp only [g, MultilinearMap.sub_apply, LinearMap.compMultilinearMap_apply,
      symML_apply, bernML_apply]
    rfl
  have hs (v : Fin n → L) (σ : Equiv.Perm (Fin n)) : g (v ∘ σ) = g v := by
    dsimp only [g]
    simp only [MultilinearMap.sub_apply, LinearMap.compMultilinearMap_apply,
      symML_apply, sym_perm, bernML, symmetrized_perm]
  have hd (y : L) : g (fun _ => y) = 0 := by
    rw [hg, symProduct_const, bernoulli_const, sub_eq_zero]
    have h := hf (fun _ : Fin n => y)
    simp only [prod_const, card_univ, Fintype.card_fin, symProduct_const] at h
    rw [← h]
    exact diagonal hf x y n
  rw [hf, ← sub_eq_zero, ← hg]
  exact polarization g hs hd v
end
end PBW
namespace PBW
open Finset OMA.S_mo_240083
noncomputable section
variable {R L : Type*} [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]

private theorem comm_word {A : Type*} [Ring A] (x : A) {n : ℕ} (w : Fin n → A) :
    x * (List.ofFn w).prod - (List.ofFn w).prod * x =
      ∑ j, (List.ofFn (Function.update w j (x * w j - w j * x))).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ]
    have h0 : (Function.update w 0 (x * w 0 - w 0 * x)) ∘ Fin.succ = w ∘ Fin.succ := by
      funext i
      simp
    have hs (j : Fin n) :
        (Function.update w j.succ (x * w j.succ - w j.succ * x)) ∘ Fin.succ =
          Function.update (w ∘ Fin.succ) j (x * w j.succ - w j.succ * x) := by
      funext i
      by_cases h : i = j
      · subst i
        simp
      · simp [Function.update_of_ne h, Function.update_of_ne (Fin.succ_injective _ |>.ne h)]
    simp only [List.ofFn_succ, List.prod_cons, Function.update_self, Fin.succ_ne_zero,
      Ne.symm, Function.update_of_ne]
    change _ = (x*w 0-w 0*x) * (List.ofFn ((Function.update w 0 _) ∘ Fin.succ)).prod +
      ∑ j : Fin n, w 0 * (List.ofFn ((Function.update w j.succ _) ∘ Fin.succ)).prod
    rw [h0, ← mul_sum]
    simp_rw [hs]
    have hi := ih (w ∘ Fin.succ)
    simp only [Function.comp_def] at hi ⊢
    rw [← hi]
    noncomm_ring

theorem sym_commutator
    {f : SymmetricAlgebra R L →ₗ[R] Envel R L}
    (hf : ∀ {n : ℕ} (y : Fin n → L), f (∏ i, SymmetricAlgebra.ι R L (y i)) = symProduct y)
    (x : L) {n : ℕ} (y : Fin n → L) :
    UniversalEnvelopingAlgebra.ι R x * f (∏ i, SymmetricAlgebra.ι R L (y i)) -
      f (∏ i, SymmetricAlgebra.ι R L (y i)) * UniversalEnvelopingAlgebra.ι R x =
      f (∑ j : Fin n, SymmetricAlgebra.ι R L ⁅x, y j⁆ *
        ∏ i ∈ univ.erase j, SymmetricAlgebra.ι R L (y i)) := by
  classical
  let D := (LinearMap.mulLeft R (UniversalEnvelopingAlgebra.ι R x)) -
    (LinearMap.mulRight R (UniversalEnvelopingAlgebra.ι R x))
  let z := fun j : Fin n => Function.update y j ⁅x, y j⁆
  have hprod (j : Fin n) : (∏ i, SymmetricAlgebra.ι R L (z j i)) =
      SymmetricAlgebra.ι R L ⁅x, y j⁆ * ∏ i ∈ univ.erase j, SymmetricAlgebra.ι R L (y i) := by
    rw [← sdiff_singleton_eq_erase, ← prod_update_of_mem (mem_univ j)]
    apply prod_congr rfl
    intro i hi
    by_cases h : i = j
    · subst i
      simp [z]
    · simp [z, Function.update_of_ne h]
  simp only [← hprod, map_sum, hf]
  change D (symProduct y) = _
  simp only [symProduct, map_smul, map_sum, ← smul_sum]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro σ hσ
  refine (comm_word (UniversalEnvelopingAlgebra.ι R x)
    (fun i => UniversalEnvelopingAlgebra.ι R (y (σ i)))).trans ?_
  rw [← Equiv.sum_comp σ (fun j => (List.ofFn fun i => UniversalEnvelopingAlgebra.ι R (z j (σ i))).prod)]
  apply sum_congr rfl
  intro j hj
  apply congrArg (fun w : Fin n → Envel R L => (List.ofFn w).prod)
  funext i
  by_cases h : i = j
  · subst i
    letI : LieRing (Envel R L) := LieRing.ofAssociativeRing
    letI : LieAlgebra R (Envel R L) := LieAlgebra.ofAssociativeAlgebra
    simp only [Function.update_self, z, LieHom.map_lie, LieRing.of_associative_ring_bracket]
  · simp [z, Function.update_of_ne h, Function.update_of_ne (σ.injective.ne h)]

theorem sym_surjective : Function.Surjective (sym R L) := by
  let S := LinearMap.range (sym R L)
  have hι (x : L) (b : Envel R L) (hb : b ∈ S) :
      UniversalEnvelopingAlgebra.ι R x * b ∈ S := by
    obtain ⟨b, rfl⟩ := hb
    have hs : Function.Surjective (SymmetricAlgebra.algHom R L) := by
      intro z
      induction z using Quotient.inductionOn with
      | h t => exact ⟨t, rfl⟩
    obtain ⟨a, rfl⟩ := hs b
    induction a using tensor_word_induction with
    | zero => simpa using S.zero_mem
    | add a b ha hb => simpa only [map_add, mul_add] using S.add_mem ha hb
    | smul r a ha => simpa only [map_smul, mul_smul_comm] using S.smul_mem r ha
    | word n y =>
      have h : SymmetricAlgebra.algHom R L ((TensorAlgebra.tprod R L n) y) =
          ∏ i, SymmetricAlgebra.ι R L (y i) := by
        rw [← List.prod_ofFn, TensorAlgebra.tprod_apply]
        simp only [List.ofFn_comp', map_list_prod, List.map_map]
        rfl
      exact ⟨bernoulliStarMonomial x y, (h ▸ mixed sym_monomial x y).symm⟩
  have h1 : (1 : Envel R L) ∈ S := ⟨1, sym_unit sym_monomial⟩
  intro z
  change z ∈ S
  suffices h : ∀ b : Envel R L, b ∈ S → z * b ∈ S by simpa only [mul_one] using h 1 h1
  obtain ⟨t, rfl⟩ : ∃ t, UniversalEnvelopingAlgebra.mkAlgHom R L t = z := by
    induction z using Quotient.inductionOn with
    | h t => exact ⟨t, rfl⟩
  induction t using TensorAlgebra.induction with
  | algebraMap r =>
    intro b hb
    simpa only [AlgHom.commutes, Algebra.smul_def] using S.smul_mem r hb
  | ι x => exact hι x
  | mul a c ha hc =>
    intro b hb
    simpa only [map_mul, mul_assoc] using ha _ (hc _ hb)
  | add a c ha hc =>
    intro b hb
    simpa only [map_add, add_mul] using S.add_mem (ha _ hb) (hc _ hb)
end
end PBW
namespace PBW
open Finset OMA.S_mo_240083
noncomputable section

private abbrev Pol := Polynomial ℚ
private abbrev V := ℕ → Pol
private abbrev E := Module.End ℚ V
local instance : LieRing E := LieRing.ofAssociativeRing
local instance : LieAlgebra ℚ E := LieAlgebra.ofAssociativeAlgebra

private def shift : E where
  toFun f i := match i with
    | 0 => 0
    | k+1 => f k
  map_add' f g := by funext i; cases i <;> simp
  map_smul' r f := by funext i; cases i <;> simp

private def diag : E where
  toFun f i := (Polynomial.X + Polynomial.C (i : ℚ)) * f i
  map_add' f g := by funext i; simp [mul_add]
  map_smul' r f := by funext i; simp [mul_smul_comm]

private def vac : V := fun i => if i = 0 then 1 else 0

private theorem diag_shift : ⁅diag, shift⁆ = shift := by
  apply LinearMap.ext
  intro f
  funext i
  cases i with
  | zero =>
    change (Polynomial.X + Polynomial.C (0 : ℚ)) * 0 - 0 = 0
    simp
  | succ i =>
    change (Polynomial.X + Polynomial.C ((i+1 : ℕ) : ℚ)) * f i -
      (Polynomial.X + Polynomial.C (i : ℚ)) * f i = f i
    rw [Nat.cast_add, Nat.cast_one, map_add, map_one]
    ring

private def pairOps : (Bool → ℚ) →ₗ[ℚ] E where
  toFun a := a false • shift + a true • diag
  map_add' a b := by
    change (a false + b false) • shift + (a true + b true) • diag = _
    simp only [add_smul]
    abel
  map_smul' r a := by
    change (r * a false) • shift + (r * a true) • diag = _
    simp only [mul_smul, smul_add, RingHom.id_apply]
    <;> rfl

private theorem pairOps_inj : Function.Injective pairOps := by
  intro a b hab
  have h₀ := congrArg (fun f : E => (f vac 1).coeff 0) hab
  have h₁ := congrArg (fun f : E => (f vac 0).coeff 1) hab
  have hfalse : a false = b false := by
    simpa [pairOps, shift, diag, vac] using h₀
  have htrue : a true = b true := by
    simpa [pairOps, shift, diag, vac] using h₁
  funext i
  cases i <;> assumption

private def affine : LieSubalgebra ℚ E where
  toSubmodule := LinearMap.range pairOps
  lie_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    refine ⟨fun i => if i then 0 else a true * b false - a false * b true, ?_⟩
    have hd : ⁅shift, diag⁆ = -shift := by rw [← lie_skew, diag_shift]
    change (a true * b false - a false * b true) • shift + (0 : ℚ) • diag =
      ⁅a false • shift + a true • diag, b false • shift + b true • diag⁆
    simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, smul_zero, hd, diag_shift,
      zero_add, add_zero, smul_neg, sub_smul, smul_smul, zero_smul]
    rw [mul_comm (a true) (b false), mul_comm (a false) (b true)]
    <;> abel

private def pairEquiv : (Bool → ℚ) ≃ₗ[ℚ] affine :=
  LinearEquiv.ofBijective (pairOps.codRestrict affine.toSubmodule fun a => ⟨a, rfl⟩)
    ⟨fun a b h => pairOps_inj (congrArg Subtype.val h), fun ⟨_, a, h⟩ =>
      ⟨a, Subtype.ext h⟩⟩

private def affineBasis : Module.Basis Bool ℚ affine :=
  (Pi.basisFun ℚ Bool).map pairEquiv

private def letter (b : Bool) : E := if b then diag else shift

private theorem affineBasis_val (b : Bool) : (affineBasis b : E) = letter b := by
  cases b <;> simp [affineBasis, Pi.basisFun_apply, pairEquiv, pairOps, letter]

private def rep : UniversalEnvelopingAlgebra ℚ affine →ₐ[ℚ] E :=
  UniversalEnvelopingAlgebra.lift ℚ affine.incl

private theorem rep_generator (b : Bool) :
    rep (UniversalEnvelopingAlgebra.ι ℚ (affineBasis b)) = letter b := by
  rw [rep, UniversalEnvelopingAlgebra.lift_ι_apply]
  exact affineBasis_val b

private def readCoeff (i j : ℕ) : E →ₗ[ℚ] ℚ where
  toFun f := (f vac i).coeff j
  map_add' f g := by simp
  map_smul' r f := by simp

private theorem word_coeff (w : List Bool) :
    (∀ i, i ≠ w.count false → ((w.map letter).prod vac i) = 0) ∧
    (∀ j, w.count true < j → readCoeff (w.count false) j (w.map letter).prod = 0) ∧
    readCoeff (w.count false) (w.count true) (w.map letter).prod = 1 := by
  induction w with
  | nil =>
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      simpa [vac] using hi
    · intro j hj
      change 0 < j at hj
      simp [readCoeff, vac, Polynomial.coeff_one, Nat.ne_of_gt hj]
    · simp [readCoeff, vac]
  | cons b w ih =>
    obtain ⟨hs, hb, ht⟩ := ih
    cases b with
    | false =>
      simp only [List.count_cons, show (false == true) = false by rfl, show (false == false) = true by rfl,
        List.map_cons, List.prod_cons, letter, Bool.false_eq_true, ↓reduceIte,
        Module.End.mul_apply, Nat.add_zero]
      refine ⟨?_, ?_, ?_⟩
      · intro i hi
        cases i with
        | zero => rfl
        | succ i =>
          apply hs
          intro h
          apply hi
          simp [h]
      · intro j hj
        exact hb j hj
      · exact ht
    | true =>
      simp only [List.count_cons, show (true == true) = true by rfl, show (true == false) = false by rfl,
        List.map_cons, List.prod_cons, letter, ↓reduceIte, Module.End.mul_apply, Nat.add_zero]
      refine ⟨?_, ?_, ?_⟩
      · intro i hi
        change (Polynomial.X + Polynomial.C (i : ℚ)) * ((w.map letter).prod vac i) = 0
        rw [hs i hi, mul_zero]
      · intro j hj
        cases j with
        | zero => omega
        | succ j =>
          change ((Polynomial.X + Polynomial.C ((w.count false : ℕ) : ℚ)) *
            ((w.map letter).prod vac (w.count false))).coeff (j+1) = 0
          rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
          change readCoeff (w.count false) j (w.map letter).prod +
            ((w.count false : ℕ) : ℚ) * readCoeff (w.count false) (j+1) (w.map letter).prod = 0
          rw [hb j (by omega), hb (j+1) (by omega)]
          simp
      · change ((Polynomial.X + Polynomial.C ((w.count false : ℕ) : ℚ)) *
          ((w.map letter).prod vac (w.count false))).coeff (w.count true+1) = 1
        rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
        change readCoeff (w.count false) (w.count true) (w.map letter).prod +
          ((w.count false : ℕ) : ℚ) *
            readCoeff (w.count false) (w.count true+1) (w.map letter).prod = 1
        rw [ht, hb _ (by omega)]
        simp

private def spoly : MvPolynomial Bool ℚ ≃ₐ[ℚ] SymmetricAlgebra ℚ affine :=
  (SymmetricAlgebra.equivMvPolynomial affineBasis).symm

private def composite : MvPolynomial Bool ℚ →ₗ[ℚ] E :=
  rep.toLinearMap ∘ₗ sym ℚ affine ∘ₗ spoly.toLinearEquiv.toLinearMap

private def labels (a b : ℕ) : Fin (a+b) → Bool :=
  Fin.append (fun _ : Fin a => false) (fun _ : Fin b => true)

private theorem count_labels (a b : ℕ) (σ : Equiv.Perm (Fin (a+b))) :
    (List.ofFn (labels a b ∘ σ)).count false = a ∧
      (List.ofFn (labels a b ∘ σ)).count true = b := by
  have hp := σ.ofFn_comp_perm (labels a b)
  rw [hp.count_eq false, hp.count_eq true]
  simp [labels, List.ofFn_fin_append, List.ofFn_const, List.count_replicate]

private theorem monomial_eq_bool (k : Bool →₀ ℕ) :
    MvPolynomial.monomial k (1 : ℚ) =
      MvPolynomial.X false ^ k false * MvPolynomial.X true ^ k true := by
  classical
  rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype]
  · simpa only [mul_comm] using
      Fintype.prod_bool (fun i : Bool => (MvPolynomial.X i : MvPolynomial Bool ℚ) ^ k i)
  · simp

private theorem composite_monomial (k : Bool →₀ ℕ) :
    composite (MvPolynomial.monomial k 1) =
      (( (k false + k true).factorial : ℚ)⁻¹) •
        ∑ σ : Equiv.Perm (Fin (k false + k true)),
          (List.map letter (List.ofFn (labels (k false) (k true) ∘ σ))).prod := by
  classical
  change rep (sym ℚ affine (spoly (MvPolynomial.monomial k 1))) = _
  rw [monomial_eq_bool, map_mul, map_pow, map_pow]
  have hx (i : Bool) : spoly (MvPolynomial.X i) = SymmetricAlgebra.ι ℚ affine (affineBasis i) :=
    SymmetricAlgebra.equivMvPolynomial_symm_X affineBasis i
  simp only [hx]
  have hh : (∏ i, SymmetricAlgebra.ι ℚ affine
      (affineBasis (labels (k false) (k true) i))) =
       SymmetricAlgebra.ι ℚ affine (affineBasis false) ^ k false *
       SymmetricAlgebra.ι ℚ affine (affineBasis true) ^ k true := by
    rw [← List.prod_ofFn, List.ofFn_comp' _ (fun b => SymmetricAlgebra.ι ℚ affine (affineBasis b))]
    simp [labels, List.ofFn_fin_append, List.ofFn_const]
  rw [← hh, sym_monomial, symProduct, map_smul, map_sum]
  congr 1
  apply sum_congr rfl
  intro σ hσ
  simp only [List.ofFn_comp' (fun i => labels (k false) (k true) (σ i))
    (fun b => UniversalEnvelopingAlgebra.ι ℚ (affineBasis b)), map_list_prod, List.map_map]
  simp only [Function.comp_def, rep_generator]

private theorem composite_coeff (k : Bool →₀ ℕ) (i j : ℕ) :
    (i ≠ k false ∨ k true < j → readCoeff i j (composite (MvPolynomial.monomial k 1)) = 0) ∧
      readCoeff (k false) (k true) (composite (MvPolynomial.monomial k 1)) = 1 := by
  classical
  rw [composite_monomial]
  simp only [map_smul, map_sum]
  constructor
  · intro h
    rw [Finset.sum_eq_zero, smul_zero]
    intro σ hσ
    have hw := word_coeff (List.ofFn (labels (k false) (k true) ∘ σ))
    obtain ⟨hf, ht⟩ := count_labels (k false) (k true) σ
    rw [hf, ht] at hw
    rcases h with h | h
    · change (((List.ofFn _).map letter).prod vac i).coeff j = _
      rw [hw.1 i h, Polynomial.coeff_zero]
    · by_cases hi : i = k false
      · subst i
        exact hw.2.1 j h
      · change (((List.ofFn _).map letter).prod vac i).coeff j = _
        rw [hw.1 i hi, Polynomial.coeff_zero]
  · have h (σ : Equiv.Perm (Fin (k false + k true))) :
        readCoeff (k false) (k true) ((List.ofFn (labels (k false) (k true) ∘ σ)).map letter).prod = 1 := by
      have hw := (word_coeff (List.ofFn (labels (k false) (k true) ∘ σ))).2.2
      obtain ⟨hf, ht⟩ := count_labels (k false) (k true) σ
      rwa [hf, ht] at hw
    simp only [h, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
      mul_one, smul_eq_mul, inv_fact_mul_fact]

private theorem composite_injective : Function.Injective composite := by
  classical
  apply (injective_iff_map_eq_zero composite).2
  intro p hp
  by_contra h
  have hs : p.support.Nonempty := by
    by_contra hh
    exact h (MvPolynomial.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp hh))
  let totalDegree : (Bool →₀ ℕ) → ℕ := fun k => k false + k true
  obtain ⟨k, hk, hmax⟩ := exists_max_image p.support totalDegree hs
  have hp' := congrArg (readCoeff (k false) (k true)) hp
  rw [map_zero] at hp'
  have hmon (l : Bool →₀ ℕ) : MvPolynomial.monomial l (MvPolynomial.coeff l p) =
      MvPolynomial.coeff l p • MvPolynomial.monomial l 1 := by simp [MvPolynomial.smul_monomial]
  have hsum :
      readCoeff (k false) (k true) (composite p) = MvPolynomial.coeff k p := by
    conv_lhs => rw [MvPolynomial.as_sum p]
    simp only [map_sum]
    rw [sum_eq_single k]
    · rw [hmon, map_smul, map_smul,
        (composite_coeff k (k false) (k true)).2, smul_eq_mul, mul_one]
    · intro l hl hne
      rw [hmon, map_smul, map_smul,
        (composite_coeff l (k false) (k true)).1 ?_, smul_zero]
      by_cases he : k false = l false
      · right
        have hle := hmax l hl
        have hd : k true ≠ l true := by
          intro ht
          apply hne
          ext i
          cases i <;> simp_all
        dsimp [totalDegree] at hle
        omega
      · exact Or.inl he
    · exact fun hn => False.elim (hn hk)
  rw [hsum] at hp'
  exact (MvPolynomial.mem_support_iff.mp hk) hp'

private theorem affine_sym_injective : Function.Injective (sym ℚ affine) := by
  intro a b h
  obtain ⟨p, rfl⟩ := spoly.surjective a
  obtain ⟨q, rfl⟩ := spoly.surjective b
  exact congrArg spoly (composite_injective (congrArg rep h))

private def affinePBW : SymmetricAlgebra ℚ affine ≃ₗ[ℚ] UniversalEnvelopingAlgebra ℚ affine :=
  LinearEquiv.ofBijective (sym ℚ affine) ⟨affine_sym_injective, sym_surjective⟩

private theorem affine_lie : ⁅affineBasis true, affineBasis false⁆ = affineBasis false := by
  apply Subtype.ext
  change ⁅(affineBasis true : E), (affineBasis false : E)⁆ = (affineBasis false : E)
  rw [affineBasis_val, affineBasis_val]
  exact diag_shift

private theorem affine_x_ne : affineBasis false ≠ 0 :=
  affineBasis.ne_zero false

end
end PBW
namespace PBW
open Finset OMA.S_mo_240083
noncomputable section

private theorem quadratic (L : Type) [LieRing L] [LieAlgebra ℚ L]
    (e : SymmetricAlgebra ℚ L ≃ₗ[ℚ] UniversalEnvelopingAlgebra ℚ L)
    (he : ∀ {n : ℕ} (v : Fin n → L),
      e (∏ i, SymmetricAlgebra.ι ℚ L (v i)) = symProduct v)
    (x y : L) :
    e.symm (UniversalEnvelopingAlgebra.ι ℚ x * e (SymmetricAlgebra.ι ℚ L y ^ 2)) =
        SymmetricAlgebra.ι ℚ L x * SymmetricAlgebra.ι ℚ L y ^ 2 +
          SymmetricAlgebra.ι ℚ L ⁅x, y⁆ * SymmetricAlgebra.ι ℚ L y +
          (1 / 6 : ℚ) • SymmetricAlgebra.ι ℚ L ⁅y, ⁅y, x⁆⁆ := by
  have h := diagonal (f := e.toLinearMap) he x y 2
  change UniversalEnvelopingAlgebra.ι ℚ x * e (SymmetricAlgebra.ι ℚ L y ^ 2) = e _ at h
  rw [h, e.symm_apply_apply]
  have hh : ⁅y, x⁆ = -⁅x, y⁆ := by exact (lie_skew y x).symm
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, List.replicate_succ,
    List.replicate_zero, iterAd]
  have h0 : algebraMap ℚ ℚ ((Nat.choose 2 0 : ℚ) * bernoulli 0) = 1 := by
    norm_num [bernoulli_zero]
  have h1 : algebraMap ℚ ℚ ((Nat.choose 2 1 : ℚ) * bernoulli 1) = -1 := by
    norm_num [bernoulli_one]
  have h2 : algebraMap ℚ ℚ ((Nat.choose 2 2 : ℚ) * bernoulli 2) = 1 / 6 := by
    norm_num [bernoulli_two]
  rw [h0, h1, h2]
  have hneg : (-1 : ℚ) • (SymmetricAlgebra.ι ℚ L ⁅y, x⁆ * SymmetricAlgebra.ι ℚ L y) =
      SymmetricAlgebra.ι ℚ L ⁅x, y⁆ * SymmetricAlgebra.ι ℚ L y := by
    rw [hh, map_neg, neg_mul, neg_smul, one_smul, neg_neg]
  change (1 : ℚ) • (_ * _ ^ (2 : ℕ)) + (-1 : ℚ) • (_ * _ ^ (1 : ℕ)) +
    (1 / 6 : ℚ) • (_ * _ ^ (0 : ℕ)) = _
  simp only [one_smul, pow_one, pow_zero, mul_one, hneg]

end
end PBW

open OMA.S_mo_240083 in
theorem OMA.solution : type_of% @OMA.S_mo_240083.main := by
  constructor
  · intro R L _ _ _ _
    refine ⟨PBW.sym R L, ⟨PBW.sym_monomial, PBW.sym_unit PBW.sym_monomial,
      PBW.sym_generator PBW.sym_monomial, PBW.mixed PBW.sym_monomial,
      PBW.diagonal PBW.sym_monomial, ?_, PBW.sym_commutator PBW.sym_monomial⟩, ?_⟩
    · intro e he x n y
      apply e.injective
      rw [e.apply_symm_apply]
      change UniversalEnvelopingAlgebra.ι R x * e.toLinearMap _ = e.toLinearMap _
      rw [he]
      exact PBW.mixed PBW.sym_monomial x y
    · intro f hf
      exact PBW.sym_unique f _ hf.1 PBW.sym_monomial
  · refine ⟨PBW.affine, inferInstance, inferInstance, PBW.affinePBW,
      PBW.affineBasis false, PBW.affineBasis true, ?_⟩
    have hm : ∀ {n : ℕ} (z : Fin n → PBW.affine),
        PBW.affinePBW (∏ i, SymmetricAlgebra.ι ℚ PBW.affine (z i)) = symProduct z := by
      intro n z
      exact PBW.sym_monomial z
    refine ⟨hm, ?_, ?_, PBW.quadratic _ PBW.affinePBW hm _ _⟩
    · simpa only [PBW.affine_lie] using PBW.affine_x_ne
    · simp only [PBW.affine_lie]
      apply smul_ne_zero (by norm_num : (1 / 6 : ℚ) ≠ 0)
      rw [← SymmetricAlgebra.equivMvPolynomial_symm_X PBW.affineBasis false]
      intro h
      apply MvPolynomial.X_ne_zero (R := ℚ) false
      apply PBW.spoly.injective
      exact h.trans (map_zero PBW.spoly).symm
