import OMAStatements.S_mo_39048
import Mathlib

namespace OMA.Aux153

open Matrix
open scoped Kronecker

abbrev ι := Fin 2 × Fin 2
abbrev R := MvPolynomial (Fin 4) ℚ

section gen
variable {A : Type} [CommRing A]

def Zm : Matrix (Fin 2) (Fin 2) A := !![1, 0; 0, -1]
def Xm : Matrix (Fin 2) (Fin 2) A := !![0, 1; 1, 0]

def Zk : Matrix ι ι A := Zm ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) A)
def Xk : Matrix ι ι A := Xm ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) A)
def Z2 : Matrix ι ι A := (1 : Matrix (Fin 2) (Fin 2) A) ⊗ₖ Zm
def X2 : Matrix ι ι A := (1 : Matrix (Fin 2) (Fin 2) A) ⊗ₖ Xm

lemma Zm_sq : (Zm : Matrix (Fin 2) (Fin 2) A) * Zm = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Zm]
lemma Xm_sq : (Xm : Matrix (Fin 2) (Fin 2) A) * Xm = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Xm]
lemma ZX_anti : (Zm : Matrix (Fin 2) (Fin 2) A) * Xm = -(Xm * Zm) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Zm, Xm]

lemma Zk_sq : (Zk : Matrix ι ι A) * Zk = 1 := by
  rw [Zk, ← mul_kronecker_mul, Zm_sq, one_mul, one_kronecker_one]
lemma Xk_sq : (Xk : Matrix ι ι A) * Xk = 1 := by
  rw [Xk, ← mul_kronecker_mul, Xm_sq, one_mul, one_kronecker_one]
lemma Z2_sq : (Z2 : Matrix ι ι A) * Z2 = 1 := by
  rw [Z2, ← mul_kronecker_mul, Zm_sq, one_mul, one_kronecker_one]
lemma X2_sq : (X2 : Matrix ι ι A) * X2 = 1 := by
  rw [X2, ← mul_kronecker_mul, Xm_sq, one_mul, one_kronecker_one]
lemma ZkXk : (Zk : Matrix ι ι A) * Xk = -(Xk * Zk) := by
  rw [Zk, Xk, ← mul_kronecker_mul, ← mul_kronecker_mul, ZX_anti, one_mul]
  ext i j; simp [kroneckerMap_apply]
lemma Z2X2 : (Z2 : Matrix ι ι A) * X2 = -(X2 * Z2) := by
  rw [Z2, X2, ← mul_kronecker_mul, ← mul_kronecker_mul, ZX_anti, one_mul]
  ext i j; simp [kroneckerMap_apply]
lemma comm_k2 (P Q : Matrix (Fin 2) (Fin 2) A) :
    (P ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) A)) * ((1 : Matrix (Fin 2) (Fin 2) A) ⊗ₖ Q)
      = ((1 : Matrix (Fin 2) (Fin 2) A) ⊗ₖ Q) * (P ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) A)) := by
  rw [← mul_kronecker_mul, ← mul_kronecker_mul]; simp
end gen

/-- the four generators over the polynomial ring -/
noncomputable def U : Matrix ι ι R := (MvPolynomial.X 0 : R) • Zk
noncomputable def V : Matrix ι ι R := (MvPolynomial.X 1 : R) • Xk
noncomputable def S : Matrix ι ι R := (MvPolynomial.X 2 : R) • Z2
noncomputable def T : Matrix ι ι R := (MvPolynomial.X 3 : R) • X2


open MvPolynomial in
lemma U_sq : U * U = (X 0 ^ 2 : R) • (1 : Matrix ι ι R) := by
  rw [U, smul_mul_smul_comm, Zk_sq, sq]
open MvPolynomial in
lemma V_sq : V * V = (X 1 ^ 2 : R) • (1 : Matrix ι ι R) := by
  rw [V, smul_mul_smul_comm, Xk_sq, sq]
open MvPolynomial in
lemma S_sq : S * S = (X 2 ^ 2 : R) • (1 : Matrix ι ι R) := by
  rw [S, smul_mul_smul_comm, Z2_sq, sq]
open MvPolynomial in
lemma T_sq : T * T = (X 3 ^ 2 : R) • (1 : Matrix ι ι R) := by
  rw [T, smul_mul_smul_comm, X2_sq, sq]
lemma UV : U * V = -(V * U) := by
  rw [U, V, smul_mul_smul_comm, smul_mul_smul_comm, ZkXk, smul_neg, mul_comm (MvPolynomial.X 0 : R)]
lemma ST : S * T = -(T * S) := by
  rw [S, T, smul_mul_smul_comm, smul_mul_smul_comm, Z2X2, smul_neg, mul_comm (MvPolynomial.X 2 : R)]
lemma comm_of (a b : R) (P Q : Matrix (Fin 2) (Fin 2) R) :
    Commute (a • (P ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) R))) (b • ((1 : Matrix (Fin 2) (Fin 2) R) ⊗ₖ Q)) := by
  show _ * _ = _ * _
  rw [smul_mul_smul_comm, smul_mul_smul_comm, comm_k2, mul_comm a]
lemma US : Commute U S := comm_of _ _ _ _
lemma UT : Commute U T := comm_of _ _ _ _
lemma VS : Commute V S := comm_of _ _ _ _
lemma VT : Commute V T := comm_of _ _ _ _

/-- monomials -/
noncomputable def Xe (e : Fin 4 → ℕ) : Matrix ι ι R := U ^ e 0 * V ^ e 1 * S ^ e 2 * T ^ e 3


section pdom
variable {A : Type} [CommRing A]

lemma Xm_Zm_pow (a : ℕ) :
    (Xm : Matrix (Fin 2) (Fin 2) A) * Zm ^ a = ((-1 : A) ^ a) • (Zm ^ a * Xm) := by
  induction a with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, ← neg_neg (Xm * Zm), ← ZX_anti]
    simp only [mul_neg, smul_neg, pow_succ, mul_assoc, neg_smul, one_smul, mul_neg_one, neg_mul,
      mul_smul]

lemma Xm_pow_Zm_pow (a b : ℕ) :
    (Xm : Matrix (Fin 2) (Fin 2) A) ^ b * Zm ^ a = ((-1 : A) ^ (b * a)) • (Zm ^ a * Xm ^ b) := by
  induction b with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_assoc, Xm_Zm_pow, mul_smul_comm, ← mul_assoc, ih, smul_mul_assoc, smul_smul,
      mul_assoc, ← pow_succ, ← pow_add]
    congr 2; ring

lemma kron_one_pow (P : Matrix (Fin 2) (Fin 2) A) (n : ℕ) :
    (P ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) A)) ^ n = (P ^ n) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) A) := by
  induction n with
  | zero => simp [one_kronecker_one]
  | succ n ih => rw [pow_succ, ih, ← mul_kronecker_mul, one_mul, pow_succ]

lemma one_kron_pow (P : Matrix (Fin 2) (Fin 2) A) (n : ℕ) :
    ((1 : Matrix (Fin 2) (Fin 2) A) ⊗ₖ P) ^ n = (1 : Matrix (Fin 2) (Fin 2) A) ⊗ₖ (P ^ n) := by
  induction n with
  | zero => simp [one_kronecker_one]
  | succ n ih => rw [pow_succ, ih, ← mul_kronecker_mul, one_mul, pow_succ]

end pdom

/-- constant part of a monomial -/
noncomputable def Pim (e : Fin 4 → ℕ) : Matrix ι ι R :=
  (Zm ^ e 0 * Xm ^ e 1) ⊗ₖ (Zm ^ e 2 * Xm ^ e 3)

noncomputable def monoR (e : Fin 4 → ℕ) : R :=
  MvPolynomial.X 0 ^ e 0 * MvPolynomial.X 1 ^ e 1 * MvPolynomial.X 2 ^ e 2 * MvPolynomial.X 3 ^ e 3

lemma Xe_eq (e : Fin 4 → ℕ) : Xe e = monoR e • Pim e := by
  simp only [Xe, U, V, S, T, smul_pow, Zk, Xk, Z2, X2, kron_one_pow, one_kron_pow,
    smul_mul_smul_comm, ← mul_kronecker_mul, one_mul, mul_one, Pim, monoR]

lemma Pim_mul (e f : Fin 4 → ℕ) :
    Pim e * Pim f = ((-1 : R) ^ (e 1 * f 0 + e 3 * f 2)) • Pim (e + f) := by
  simp only [Pim, ← mul_kronecker_mul]
  have h1 : Zm ^ e 0 * Xm ^ e 1 * (Zm ^ f 0 * Xm ^ f 1) =
      ((-1 : R) ^ (e 1 * f 0)) • (Zm ^ (e + f) 0 * Xm ^ (e + f) 1 : Matrix (Fin 2) (Fin 2) R) := by
    rw [mul_assoc, ← mul_assoc (Xm ^ e 1), Xm_pow_Zm_pow, smul_mul_assoc, mul_smul_comm,
      Pi.add_apply, Pi.add_apply, pow_add, pow_add]
    simp only [mul_assoc]
  have h2 : Zm ^ e 2 * Xm ^ e 3 * (Zm ^ f 2 * Xm ^ f 3) =
      ((-1 : R) ^ (e 3 * f 2)) • (Zm ^ (e + f) 2 * Xm ^ (e + f) 3 : Matrix (Fin 2) (Fin 2) R) := by
    rw [mul_assoc, ← mul_assoc (Xm ^ e 3), Xm_pow_Zm_pow, smul_mul_assoc, mul_smul_comm,
      Pi.add_apply, Pi.add_apply, pow_add, pow_add]
    simp only [mul_assoc]
  rw [h1, h2, smul_kronecker, kronecker_smul, smul_smul, pow_add, mul_comm]

lemma monoR_add (e f : Fin 4 → ℕ) : monoR (e + f) = monoR e * monoR f := by
  simp only [monoR, Pi.add_apply, pow_add]; ring

lemma Xe_mul_R (e f : Fin 4 → ℕ) :
    Xe e * Xe f = ((-1 : R) ^ (e 1 * f 0 + e 3 * f 2)) • Xe (e + f) := by
  rw [Xe_eq, Xe_eq, Xe_eq, smul_mul_smul_comm, Pim_mul, smul_smul, smul_smul, monoR_add]
  ring_nf

lemma Xe_mul (e f : Fin 4 → ℕ) :
    Xe e * Xe f = ((-1 : ℚ) ^ (e 1 * f 0 + e 3 * f 2)) • Xe (e + f) := by
  rw [Xe_mul_R, ← algebraMap_smul R ((-1 : ℚ) ^ (e 1 * f 0 + e 3 * f 2))]
  simp


noncomputable def Pmat : Subalgebra ℚ (Matrix ι ι R) := Algebra.adjoin ℚ {U, V, S, T}

lemma span_mul_mem {x y : Matrix ι ι R} (hx : x ∈ Submodule.span ℚ (Set.range Xe))
    (hy : y ∈ Submodule.span ℚ (Set.range Xe)) : x * y ∈ Submodule.span ℚ (Set.range Xe) := by
  induction hx using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨e, rfl⟩ := ha
    induction hy using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨f, rfl⟩ := hb
      rw [Xe_mul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨e + f, rfl⟩)
    | zero => simp
    | add b c _ _ hb hc => rw [mul_add]; exact Submodule.add_mem _ hb hc
    | smul r b _ hb => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hb
  | zero => simp
  | add a c _ _ ha hc => rw [add_mul]; exact Submodule.add_mem _ ha hc
  | smul r a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha

noncomputable def spanAlg : Subalgebra ℚ (Matrix ι ι R) :=
  (Submodule.span ℚ (Set.range Xe)).toSubalgebra
    (Submodule.subset_span ⟨0, by simp [Xe]⟩) (fun _ _ hx hy => span_mul_mem hx hy)

lemma gen_mem (e : Fin 4 → ℕ) : Xe e ∈ spanAlg := Submodule.subset_span ⟨e, rfl⟩

lemma Pmat_le_span : Subalgebra.toSubmodule Pmat ≤ Submodule.span ℚ (Set.range Xe) := by
  have : Pmat ≤ spanAlg := by
    apply Algebra.adjoin_le
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · simpa [Xe] using gen_mem ![1, 0, 0, 0]
    · simpa [Xe] using gen_mem ![0, 1, 0, 0]
    · simpa [Xe] using gen_mem ![0, 0, 1, 0]
    · simpa [Xe] using gen_mem ![0, 0, 0, 1]
  exact this


def par (n : ℕ) : Fin 2 := ⟨n % 2, Nat.mod_lt _ (by norm_num)⟩

noncomputable def toF (g : Fin 4 → ℕ) : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm g

lemma toF_inj : Function.Injective toF := Finsupp.equivFunOnFinite.symm.injective

lemma monoR_eq (e : Fin 4 → ℕ) : monoR e = MvPolynomial.monomial (toF e) 1 := by
  have hF : Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) + Finsupp.single 2 (e 2)
      + Finsupp.single 3 (e 3) = toF e := by
    ext i; fin_cases i <;> simp [toF]
  simp only [monoR, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul, hF]

lemma Zm_pow_mul_row0 (a : ℕ) (M : Matrix (Fin 2) (Fin 2) R) (j : Fin 2) :
    ((Zm : Matrix (Fin 2) (Fin 2) R) ^ a * M) 0 j = M 0 j := by
  have h2 : (Zm : Matrix (Fin 2) (Fin 2) R) ^ 2 = 1 := by rw [sq, Zm_sq]
  rw [pow_eq_pow_mod a h2]
  rcases Nat.mod_two_eq_zero_or_one a with h | h
  · rw [h, pow_zero, one_mul]
  · rw [h, pow_one]; simp [Zm, Matrix.mul_apply, Fin.sum_univ_two]

lemma Xm_pow_row0 (b : ℕ) (j : Fin 2) :
    ((Xm : Matrix (Fin 2) (Fin 2) R) ^ b) 0 j = if j = par b then 1 else 0 := by
  have h2 : (Xm : Matrix (Fin 2) (Fin 2) R) ^ 2 = 1 := by rw [sq, Xm_sq]
  rw [pow_eq_pow_mod b h2]
  rcases Nat.mod_two_eq_zero_or_one b with h | h
  · have : par b = 0 := Fin.ext h
    rw [h, pow_zero, this]; fin_cases j <;> simp [Matrix.one_apply]
  · have : par b = 1 := Fin.ext h
    rw [h, pow_one, this]; fin_cases j <;> simp [Xm]

lemma Pim_entry (e : Fin 4 → ℕ) (j1 j2 : Fin 2) :
    Pim e (0, 0) (j1, j2) =
      (if j1 = par (e 1) then 1 else 0) * (if j2 = par (e 3) then 1 else 0) := by
  rw [Pim, kroneckerMap_apply, Zm_pow_mul_row0, Zm_pow_mul_row0, Xm_pow_row0, Xm_pow_row0]

noncomputable def lam (g : Fin 4 → ℕ) : Matrix ι ι R →ₗ[ℚ] ℚ where
  toFun M := MvPolynomial.coeff (toF g) (M (0, 0) (par (g 1), par (g 3)))
  map_add' _ _ := by simp [MvPolynomial.coeff_add]
  map_smul' _ _ := by simp [MvPolynomial.coeff_smul]

lemma lam_Xe (g e : Fin 4 → ℕ) : lam g (Xe e) = if e = g then 1 else 0 := by
  show MvPolynomial.coeff (toF g) ((Xe e) (0, 0) (par (g 1), par (g 3))) = _
  rw [Xe_eq, Matrix.smul_apply, Pim_entry, monoR_eq, smul_eq_mul]
  by_cases h1 : par (g 1) = par (e 1) <;> by_cases h3 : par (g 3) = par (e 3)
  · simp only [h1, h3, if_true, mul_one, MvPolynomial.coeff_monomial]
    by_cases he : e = g
    · simp [he]
    · rw [if_neg (fun h => he (toF_inj h)), if_neg he]
  all_goals
    have he : e ≠ g := by rintro rfl; simp_all
    simp [h1, h3, if_neg he]

theorem Pmat_noZD {A B : Matrix ι ι R} (hA : A ∈ Pmat) (hB : B ∈ Pmat) (h : A * B = 0) :
    A = 0 ∨ B = 0 := by
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (Pmat_le_span hA)
  obtain ⟨d, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (Pmat_le_span hB)
  by_contra hne
  push Not at hne
  have hc : c.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, Finsupp.support_eq_empty]
    rintro rfl; exact hne.1 (by simp)
  have hd : d.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, Finsupp.support_eq_empty]
    rintro rfl; exact hne.2 (by simp)
  obtain ⟨e0, he0, f0, hf0, hu⟩ := UniqueSums.uniqueAdd_of_nonempty hc hd
  have key := congrArg (lam (e0 + f0)) h
  rw [map_zero, Finsupp.sum_mul] at key
  simp only [Finsupp.sum, Finset.mul_sum, smul_mul_smul_comm, Xe_mul, smul_smul, map_sum,
    map_smul, lam_Xe, smul_eq_mul] at key
  rw [Finset.sum_eq_single e0, Finset.sum_eq_single f0] at key
  · simp only [if_true, mul_one] at key
    have : c e0 * d f0 * (-1 : ℚ) ^ (e0 1 * f0 0 + e0 3 * f0 2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (Finsupp.mem_support_iff.mp he0) (Finsupp.mem_support_iff.mp hf0))
        (pow_ne_zero _ (by norm_num))
    exact this key
  · intro f hf hne'
    simp [hne']
  · intro hf; exact absurd hf0 hf
  · intro e he hne'
    apply Finset.sum_eq_zero
    intro f hf
    simp [if_neg (fun hsum => hne' (hu he hf hsum).1)]
  · intro he; exact absurd he0 he


lemma sq_mem (i : Fin 4) : ((MvPolynomial.X i : R) ^ 2) • (1 : Matrix ι ι R) ∈ Pmat := by
  have hU : U ∈ Pmat := Algebra.subset_adjoin (by simp)
  have hV : V ∈ Pmat := Algebra.subset_adjoin (by simp)
  have hS : S ∈ Pmat := Algebra.subset_adjoin (by simp)
  have hT : T ∈ Pmat := Algebra.subset_adjoin (by simp)
  fin_cases i
  · show ((MvPolynomial.X 0 : R) ^ 2) • (1 : Matrix ι ι R) ∈ Pmat
    rw [← U_sq]; exact Subalgebra.mul_mem _ hU hU
  · show ((MvPolynomial.X 1 : R) ^ 2) • (1 : Matrix ι ι R) ∈ Pmat
    rw [← V_sq]; exact Subalgebra.mul_mem _ hV hV
  · show ((MvPolynomial.X 2 : R) ^ 2) • (1 : Matrix ι ι R) ∈ Pmat
    rw [← S_sq]; exact Subalgebra.mul_mem _ hS hS
  · show ((MvPolynomial.X 3 : R) ^ 2) • (1 : Matrix ι ι R) ∈ Pmat
    rw [← T_sq]; exact Subalgebra.mul_mem _ hT hT

lemma expand_mem (q : R) : (MvPolynomial.expand 2 q) • (1 : Matrix ι ι R) ∈ Pmat := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    have : (MvPolynomial.expand 2 (MvPolynomial.C a : R)) • (1 : Matrix ι ι R)
        = a • (1 : Matrix ι ι R) := by
      rw [MvPolynomial.expand_C, MvPolynomial.C_eq_smul_one, smul_assoc, one_smul]
    rw [this]; exact Subalgebra.smul_mem _ (Subalgebra.one_mem _) _
  | add p q hp hq => rw [map_add, add_smul]; exact Subalgebra.add_mem _ hp hq
  | mul_X p i hp =>
    have e : (MvPolynomial.expand 2 (p * MvPolynomial.X i)) • (1 : Matrix ι ι R)
        = ((MvPolynomial.expand 2 p) • (1 : Matrix ι ι R)) *
          (((MvPolynomial.X i : R) ^ 2) • (1 : Matrix ι ι R)) := by
      rw [smul_mul_smul_comm, one_mul, map_mul, MvPolynomial.expand_X]
    rw [e]; exact Subalgebra.mul_mem _ hp (sq_mem i)



lemma Xe_mem (e : Fin 4 → ℕ) : Xe e ∈ Pmat := by
  have hU : U ∈ Pmat := Algebra.subset_adjoin (by simp)
  have hV : V ∈ Pmat := Algebra.subset_adjoin (by simp)
  have hS : S ∈ Pmat := Algebra.subset_adjoin (by simp)
  have hT : T ∈ Pmat := Algebra.subset_adjoin (by simp)
  unfold Xe
  exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _
    (Subalgebra.pow_mem _ hU _) (Subalgebra.pow_mem _ hV _)) (Subalgebra.pow_mem _ hS _))
    (Subalgebra.pow_mem _ hT _)

open MvPolynomial in
lemma pow_red (G : Matrix ι ι R) (c : R) (hG : G * G = c • (1 : Matrix ι ι R)) (n : ℕ) :
    G ^ n = (c ^ (n / 2)) • G ^ (n % 2) := by
  conv_lhs => rw [← Nat.div_add_mod n 2, pow_add, pow_mul, sq, hG, smul_pow, one_pow]
  rw [smul_mul_assoc, one_mul]

open MvPolynomial in
lemma Xe_red (e : Fin 4 → ℕ) :
    Xe e = (expand 2 (∏ i, X i ^ (e i / 2) : R)) • Xe (fun i => e i % 2) := by
  have h0 := pow_red U _ U_sq (e 0)
  have h1 := pow_red V _ V_sq (e 1)
  have h2 := pow_red S _ S_sq (e 2)
  have h3 := pow_red T _ T_sq (e 3)
  simp only [Xe, h0, h1, h2, h3, smul_mul_smul_comm, Fin.prod_univ_four, map_mul, map_pow,
    expand_X, ← pow_mul, mul_comm 2]
  try (congr 1; ring)


abbrev K := FractionRing R
def Fq : Type := FractionRing R
noncomputable instance : Field Fq := inferInstanceAs (Field (FractionRing R))
noncomputable instance : Algebra R Fq := inferInstanceAs (Algebra R (FractionRing R))
noncomputable instance : Algebra ℚ Fq := inferInstanceAs (Algebra ℚ (FractionRing R))
instance : IsFractionRing R Fq := inferInstanceAs (IsFractionRing R (FractionRing R))

noncomputable def ex2 : R →+* K :=
  (algebraMap R K).comp (MvPolynomial.expand 2 : R →ₐ[ℚ] R).toRingHom
lemma ex2_apply (q : R) : ex2 q = algebraMap R K (MvPolynomial.expand 2 q) := rfl
lemma ex2_inj : Function.Injective ex2 :=
  (IsFractionRing.injective R K).comp (MvPolynomial.expand_injective (by norm_num))

noncomputable def φ : Fq →+* K := IsFractionRing.lift ex2_inj

noncomputable instance algFM : Algebra Fq (Matrix ι ι K) :=
  RingHom.toAlgebra' ((Matrix.scalar ι).comp φ)
    (fun c x => Matrix.scalar_commute _ (fun r' => Commute.all _ _) x)

lemma fq_smul (f : Fq) (M : Matrix ι ι K) : f • M = φ f • M := by
  rw [Algebra.smul_def]
  show Matrix.scalar ι (φ f) * M = _
  rw [Matrix.scalar_apply, Matrix.smul_eq_diagonal_mul]

noncomputable def mapK : Matrix ι ι R →+* Matrix ι ι K := (algebraMap R K).mapMatrix

lemma mapK_smul (r : R) (M : Matrix ι ι R) : mapK (r • M) = algebraMap R K r • mapK M := by
  ext i j; simp [mapK]

lemma mapK_inj : Function.Injective mapK := by
  intro A B h
  refine Matrix.ext fun i j => ?_
  have := congrFun (congrFun h i) j
  exact IsFractionRing.injective R K this

noncomputable def Mk (π : Fin 4 → Fin 2) : Matrix ι ι K := mapK (Xe (fun i => (π i : ℕ)))

noncomputable def Dsp : Submodule Fq (Matrix ι ι K) := Submodule.span Fq (Set.range Mk)

lemma ex2_smul_mem (m : R) (π : Fin 4 → Fin 2) : ex2 m • Mk π ∈ Dsp := by
  have : ex2 m = φ (algebraMap R Fq m) := (IsFractionRing.lift_algebraMap _ _).symm
  rw [this, ← fq_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨π, rfl⟩)

lemma mapK_Xe_mem (e : Fin 4 → ℕ) : mapK (Xe e) ∈ Dsp := by
  rw [Xe_red, mapK_smul]
  have h := ex2_smul_mem (∏ i, MvPolynomial.X i ^ (e i / 2)) (fun i => ⟨e i % 2, Nat.mod_lt _ (by norm_num)⟩)
  simpa [Mk, ex2_apply] using h

lemma Mk_mul_mem (π ρ : Fin 4 → Fin 2) : Mk π * Mk ρ ∈ Dsp := by
  rw [Mk, Mk, ← map_mul, Xe_mul, ← algebraMap_smul R, mapK_smul]
  have h := mapK_Xe_mem ((fun i => (π i : ℕ)) + (fun i => (ρ i : ℕ)))
  have : algebraMap R K (algebraMap ℚ R ((-1 : ℚ) ^ ((π 1 : ℕ) * (ρ 0 : ℕ) + (π 3 : ℕ) * (ρ 2 : ℕ))))
      = φ (algebraMap ℚ Fq ((-1 : ℚ) ^ ((π 1 : ℕ) * (ρ 0 : ℕ) + (π 3 : ℕ) * (ρ 2 : ℕ)))) := by
    simp
  rw [this, ← fq_smul]
  exact Submodule.smul_mem _ _ h

lemma Dsp_mul {x y : Matrix ι ι K} (hx : x ∈ Dsp) (hy : y ∈ Dsp) : x * y ∈ Dsp := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨π, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨ρ, rfl⟩ := hy; exact Mk_mul_mem π ρ
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha

lemma one_mem_Dsp : (1 : Matrix ι ι K) ∈ Dsp := by
  have : Mk 0 ∈ Dsp := Submodule.subset_span (Set.mem_range_self 0)
  simpa [Mk, Xe] using this

noncomputable def Dalg : Subalgebra Fq (Matrix ι ι K) :=
  Submodule.toSubalgebra Dsp one_mem_Dsp (fun _ _ hx hy => Dsp_mul hx hy)


lemma ex2_ne (q : R) (hq : q ≠ 0) : ex2 q ≠ 0 := by
  intro h; apply hq; apply ex2_inj; rw [h, map_zero]

lemma mapK_expand (q : R) : mapK ((MvPolynomial.expand 2 q) • (1 : Matrix ι ι R)) = ex2 q • 1 := by
  rw [mapK_smul, map_one]; rfl

lemma clear (A : Matrix ι ι K) (hA : A ∈ Dsp) :
    ∃ q : R, q ≠ 0 ∧ ∃ A' ∈ Pmat, mapK A' = ex2 q • A := by
  induction hA using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨π, rfl⟩ := hx
    exact ⟨1, one_ne_zero, _, Xe_mem (fun i => (π i : ℕ)), by simp [Mk]⟩
  | zero => exact ⟨1, one_ne_zero, 0, Subalgebra.zero_mem _, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨q1, hq1, A1, hA1, e1⟩ := ha
    obtain ⟨q2, hq2, A2, hA2, e2⟩ := hb
    refine ⟨q1 * q2, mul_ne_zero hq1 hq2,
      (MvPolynomial.expand 2 q2) • (1 : Matrix ι ι R) * A1 +
        (MvPolynomial.expand 2 q1) • (1 : Matrix ι ι R) * A2,
      Subalgebra.add_mem _ (Subalgebra.mul_mem _ (expand_mem _) hA1)
        (Subalgebra.mul_mem _ (expand_mem _) hA2), ?_⟩
    rw [map_add, map_mul, map_mul, mapK_expand, mapK_expand, e1, e2, map_mul, smul_add]
    simp only [smul_mul_assoc, one_mul, smul_smul]
    ring_nf
  | smul f a _ ha =>
    obtain ⟨q1, hq1, A1, hA1, e1⟩ := ha
    obtain ⟨⟨n, d⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) f
    have hd : (d : R) ≠ 0 := nonZeroDivisors.coe_ne_zero d
    refine ⟨q1 * d, mul_ne_zero hq1 hd,
      (MvPolynomial.expand 2 n) • (1 : Matrix ι ι R) * A1,
      Subalgebra.mul_mem _ (expand_mem _) hA1, ?_⟩
    have hφ : φ (IsLocalization.mk' Fq n d) * ex2 d = ex2 n := by
      rw [φ, IsFractionRing.lift_mk', div_mul_cancel₀]
      exact ex2_ne _ hd
    simp only at *
    rw [map_mul, mapK_expand, e1, fq_smul, smul_smul, smul_mul_assoc, one_mul, smul_smul, map_mul]
    rw [← hφ]
    ring_nf

noncomputable instance : FiniteDimensional Fq Dalg := by
  have : FiniteDimensional Fq Dsp :=
    FiniteDimensional.span_of_finite Fq (Set.finite_range Mk)
  exact this

noncomputable instance : Nontrivial Dalg := ⟨⟨0, 1, by
  intro h
  have := congrArg (fun x : Dalg => (x : Matrix ι ι K) (0, 0) (0, 0)) h
  simp at this⟩⟩

instance : NoZeroDivisors Dalg := by
  constructor
  intro a b hab
  obtain ⟨q1, hq1, A1, hA1, e1⟩ := clear a.1 a.2
  obtain ⟨q2, hq2, A2, hA2, e2⟩ := clear b.1 b.2
  have hab' : (a : Matrix ι ι K) * b = 0 := by
    have := congrArg Subtype.val hab; simpa using this
  have : A1 * A2 = 0 := by
    apply mapK_inj
    rw [map_mul, e1, e2, map_zero, smul_mul_smul_comm, hab', smul_zero]
  rcases Pmat_noZD hA1 hA2 this with h | h
  · left
    rw [h, map_zero, eq_comm, smul_eq_zero] at e1
    rcases e1 with e | e
    · exact absurd e (ex2_ne _ hq1)
    · exact Subtype.ext e
  · right
    rw [h, map_zero, eq_comm, smul_eq_zero] at e2
    rcases e2 with e | e
    · exact absurd e (ex2_ne _ hq2)
    · exact Subtype.ext e

instance : IsDomain Dalg := NoZeroDivisors.to_isDomain _

noncomputable instance divD : DivisionRing Dalg := divisionRingOfFiniteDimensional Fq Dalg

/-- letters in M2(ℚ) : generator i with sign b -/
def Zq : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, -1]
def Xq : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 1, 0]

def NL : Fin 2 × Bool → Matrix (Fin 2) (Fin 2) ℚ
  | (0, true) => !![2, 0; 0, 0]
  | (0, false) => !![0, 0; 0, 2]
  | (1, true) => !![1, 1; 1, 1]
  | (1, false) => !![1, -1; -1, 1]

lemma NL_ne (l : Fin 2 × Bool) : NL l ≠ 0 := by
  obtain ⟨i, b⟩ := l
  intro h
  have := congrArg Matrix.trace h
  fin_cases i <;> cases b <;> simp [NL, Matrix.trace_fin_two] at this <;> norm_num at this

lemma NL_det (l : Fin 2 × Bool) : (NL l).det = 0 := by
  obtain ⟨i, b⟩ := l
  fin_cases i <;> cases b <;> simp [NL, Matrix.det_fin_two]

/-- the key step: if l' is not the inverse of l then NL l * NL l' * Y = NL l for some Y -/
lemma NL_step : ∀ (l l' : Fin 2 × Bool), (l.1 = l'.1 → l.2 = l'.2) →
    ∃ Y : Matrix (Fin 2) (Fin 2) ℚ, NL l * NL l' * Y = NL l
  | (0, true), (0, true), _ => ⟨!![1/2, 0; 0, 0], by ext a b; fin_cases a <;> fin_cases b <;> simp [NL, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num⟩
  | (0, true), (0, false), h => absurd (h rfl) (by decide)
  | (0, true), (1, true), _ => ⟨!![1, 0; 0, 0], by ext a b; fin_cases a <;> fin_cases b <;> simp [NL, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num⟩
  | (0, true), (1, false), _ => ⟨!![1, 0; 0, 0], by ext a b; fin_cases a <;> fin_cases b <;> simp [NL, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num⟩
  | (0, false), (0, true), h => absurd (h rfl) (by decide)
  | (0, false), (0, false), _ => ⟨!![0, 0; 0, 1/2], by ext a b; fin_cases a <;> fin_cases b <;> simp [NL, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num⟩
  | (0, false), (1, true), _ => ⟨!![0, 1; 0, 0], by ext a b; fin_cases a <;> fin_cases b <;> simp [NL, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num⟩
  | (0, false), (1, false), _ => ⟨!![0, -1; 0, 0], by ext a b; fin_cases a <;> fin_cases b <;> simp [NL, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num⟩
  | (1, true), (0, true), _ => ⟨!![1/2, 1/2; 0, 0], by ext a b; fin_cases a <;> fin_cases b <;> simp [NL, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num⟩
  | (1, true), (0, false), _ => ⟨!![0, 0; 1/2, 1/2], by ext a b; fin_cases a <;> fin_cases b <;> simp [NL, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num⟩
  | (1, true), (1, true), _ => ⟨!![1/2, 1/2; 0, 0], by ext a b; fin_cases a <;> fin_cases b <;> simp [NL, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num⟩
  | (1, true), (1, false), h => absurd (h rfl) (by decide)
  | (1, false), (0, true), _ => ⟨!![1/2, -1/2; 0, 0], by ext a b; fin_cases a <;> fin_cases b <;> simp [NL, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num⟩
  | (1, false), (0, false), _ => ⟨!![0, 0; -1/2, 1/2], by ext a b; fin_cases a <;> fin_cases b <;> simp [NL, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num⟩
  | (1, false), (1, true), h => absurd (h rfl) (by decide)
  | (1, false), (1, false), _ => ⟨!![1/2, -1/2; 0, 0], by ext a b; fin_cases a <;> fin_cases b <;> simp [NL, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num⟩

lemma chain_aux : ∀ (l : Fin 2 × Bool) (L : List (Fin 2 × Bool)),
    (l :: L).IsChain (fun a b => a.1 = b.1 → a.2 = b.2) →
    ∀ u : Matrix (Fin 2) (Fin 2) ℚ, u * NL l ≠ 0 → u * ((l :: L).map NL).prod ≠ 0
  | l, [], _, u, hu => by simpa using hu
  | l, l' :: L, h, u, hu => by
    rw [List.isChain_cons_cons] at h
    obtain ⟨Y, hY⟩ := NL_step l l' h.1
    have h2 : (u * NL l) * NL l' ≠ 0 := by
      intro h0
      apply hu
      rw [← hY, ← mul_assoc, ← mul_assoc, h0, zero_mul]
    have := chain_aux l' L h.2 (u * NL l) h2
    simpa [List.map_cons, List.prod_cons, mul_assoc] using this

lemma word_ne (L : List (Fin 2 × Bool)) (hL : FreeGroup.IsReduced L) (hne : L ≠ []) :
    (L.map NL).prod ≠ 0 := by
  obtain ⟨l, L', rfl⟩ := List.exists_cons_of_ne_nil hne
  have := chain_aux l L' hL 1 (by simpa using NL_ne l)
  simpa using this

lemma word_det (L : List (Fin 2 × Bool)) (hne : L ≠ []) : ((L.map NL).prod).det = 0 := by
  obtain ⟨l, L', rfl⟩ := List.exists_cons_of_ne_nil hne
  simp [Matrix.det_mul, NL_det]



noncomputable def ψ : Matrix ι ι R →+* Matrix ι ι ℚ := (MvPolynomial.eval (fun _ => (1 : ℚ))).mapMatrix

lemma ψU1 : ψ (1 + U) = NL (0, true) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
  ext ⟨a, b⟩ ⟨c, d⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [ψ, U, Zk, Zm, NL, kroneckerMap_apply, Matrix.one_apply] <;> norm_num
lemma ψU2 : ψ (1 - U) = NL (0, false) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
  ext ⟨a, b⟩ ⟨c, d⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [ψ, U, Zk, Zm, NL, kroneckerMap_apply, Matrix.one_apply] <;> norm_num
lemma ψV1 : ψ (1 + V) = NL (1, true) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
  ext ⟨a, b⟩ ⟨c, d⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [ψ, V, Xk, Xm, NL, kroneckerMap_apply, Matrix.one_apply] <;> norm_num
lemma ψV2 : ψ (1 - V) = NL (1, false) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
  ext ⟨a, b⟩ ⟨c, d⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [ψ, V, Xk, Xm, NL, kroneckerMap_apply, Matrix.one_apply] <;> norm_num
lemma ψS1 : ψ (1 + S) = (1 : Matrix (Fin 2) (Fin 2) ℚ) ⊗ₖ NL (0, true) := by
  ext ⟨a, b⟩ ⟨c, d⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [ψ, S, Z2, Zm, NL, kroneckerMap_apply, Matrix.one_apply] <;> norm_num
lemma ψS2 : ψ (1 - S) = (1 : Matrix (Fin 2) (Fin 2) ℚ) ⊗ₖ NL (0, false) := by
  ext ⟨a, b⟩ ⟨c, d⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [ψ, S, Z2, Zm, NL, kroneckerMap_apply, Matrix.one_apply] <;> norm_num
lemma ψT1 : ψ (1 + T) = (1 : Matrix (Fin 2) (Fin 2) ℚ) ⊗ₖ NL (1, true) := by
  ext ⟨a, b⟩ ⟨c, d⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [ψ, T, X2, Xm, NL, kroneckerMap_apply, Matrix.one_apply] <;> norm_num
lemma ψT2 : ψ (1 - T) = (1 : Matrix (Fin 2) (Fin 2) ℚ) ⊗ₖ NL (1, false) := by
  ext ⟨a, b⟩ ⟨c, d⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [ψ, T, X2, Xm, NL, kroneckerMap_apply, Matrix.one_apply] <;> norm_num


section letters

lemma one_add_mem (g : Fin 2 → Matrix ι ι R) (hmem : ∀ i, mapK (g i) ∈ Dsp) (i : Fin 2) :
    mapK (1 + g i) ∈ Dalg := by
  show mapK (1 + g i) ∈ Dsp
  rw [map_add, map_one]; exact Submodule.add_mem _ one_mem_Dsp (hmem i)

noncomputable def au (g : Fin 2 → Matrix ι ι R) (hmem : ∀ i, mapK (g i) ∈ Dsp)
    (hne : ∀ i, (1 : Matrix ι ι R) + g i ≠ 0) (i : Fin 2) : Dalgˣ :=
  Units.mk0 ⟨mapK (1 + g i), one_add_mem g hmem i⟩ (by
    intro h
    apply hne i
    apply mapK_inj
    rw [map_zero]
    exact congrArg Subtype.val h)

lemma au_val (g : Fin 2 → Matrix ι ι R) (hmem : ∀ i, mapK (g i) ∈ Dsp)
    (hne : ∀ i, (1 : Matrix ι ι R) + g i ≠ 0) (i : Fin 2) :
    (((au g hmem hne i : Dalgˣ) : Dalg) : Matrix ι ι K) = mapK (1 + g i) := rfl

lemma au_inv_val (g : Fin 2 → Matrix ι ι R) (hmem : ∀ i, mapK (g i) ∈ Dsp)
    (hne : ∀ i, (1 : Matrix ι ι R) + g i ≠ 0) (i : Fin 2) :
    ((((au g hmem hne i)⁻¹ : Dalgˣ) : Dalg) : Matrix ι ι K) * mapK (1 + g i) = 1 := by
  have h := congrArg (fun u : Dalgˣ => (((u : Dalg)) : Matrix ι ι K)) (inv_mul_cancel (au g hmem hne i))
  simp only [Units.val_mul, Subalgebra.coe_mul, Units.val_one, OneMemClass.coe_one] at h
  rw [← au_val g hmem hne i]
  exact h

noncomputable def lsgn (g : Fin 2 → Matrix ι ι R) (l : Fin 2 × Bool) : Matrix ι ι R :=
  if l.2 then 1 + g l.1 else 1 - g l.1
noncomputable def numW (g : Fin 2 → Matrix ι ι R) (L : List (Fin 2 × Bool)) : Matrix ι ι R :=
  (L.map (lsgn g)).prod
noncomputable def denW (c : Fin 2 → R) (L : List (Fin 2 × Bool)) : R :=
  (L.map (fun l => if l.2 then (1 : R) else 1 - c l.1)).prod

lemma mul_smul_one' (r : K) (M : Matrix ι ι K) : M * (r • (1 : Matrix ι ι K)) = r • M := by
  rw [mul_smul_comm, mul_one]

lemma lift_formula (g : Fin 2 → Matrix ι ι R) (c : Fin 2 → R)
    (hg : ∀ i, g i * g i = c i • (1 : Matrix ι ι R))
    (hmem : ∀ i, mapK (g i) ∈ Dsp) (hne : ∀ i, (1 : Matrix ι ι R) + g i ≠ 0)
    (L : List (Fin 2 × Bool)) :
    ((((FreeGroup.lift (au g hmem hne) (FreeGroup.mk L) : Dalgˣ) : Dalg)) : Matrix ι ι K) *
      (algebraMap R K (denW c L) • (1 : Matrix ι ι K)) = mapK (numW g L) := by
  induction L with
  | nil => simp [FreeGroup.lift_mk, denW, numW]
  | cons l L ih =>
    rw [FreeGroup.lift_mk] at ih ⊢
    rw [mul_smul_one'] at ih ⊢
    obtain ⟨i, b⟩ := l
    cases b
    · simp only [List.map_cons, List.prod_cons, cond_false, Units.val_mul, Subalgebra.coe_mul,
        denW, numW, map_mul, lsgn, Bool.false_eq_true, if_false] at ih ⊢
      rw [← ih]
      have hsq : mapK ((1 + g i) * (1 - g i)) = algebraMap R K (1 - c i) • (1 : Matrix ι ι K) := by
        have : (1 + g i) * (1 - g i) = (1 - c i) • (1 : Matrix ι ι R) := by
          rw [sub_smul, one_smul, ← hg i]; noncomm_ring
        rw [this, mapK_smul, map_one]
      have hm : mapK (1 - g i) = algebraMap R K (1 - c i) •
          ((((au g hmem hne i)⁻¹ : Dalgˣ) : Dalg) : Matrix ι ι K) := by
        calc mapK (1 - g i) = ((((au g hmem hne i)⁻¹ : Dalgˣ) : Dalg) : Matrix ι ι K) *
              mapK ((1 + g i) * (1 - g i)) := by
                rw [map_mul, ← mul_assoc, au_inv_val, one_mul]
          _ = _ := by rw [hsq, mul_smul_comm, mul_one]
      rw [hm, smul_mul_smul_comm]
    · simp only [List.map_cons, List.prod_cons, cond_true, Units.val_mul, Subalgebra.coe_mul,
        denW, numW, map_mul, lsgn, if_true, one_mul] at ih ⊢
      rw [← ih, au_val, mul_smul_comm]
end letters


lemma kron_left_prod (L : List (Matrix (Fin 2) (Fin 2) ℚ)) :
    (L.map (fun A => A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℚ))).prod = L.prod ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
  induction L with
  | nil => simp [one_kronecker_one]
  | cons A L ih => rw [List.map_cons, List.prod_cons, ih, List.prod_cons, ← mul_kronecker_mul, mul_one]

lemma kron_right_prod (L : List (Matrix (Fin 2) (Fin 2) ℚ)) :
    (L.map (fun A => (1 : Matrix (Fin 2) (Fin 2) ℚ) ⊗ₖ A)).prod = (1 : Matrix (Fin 2) (Fin 2) ℚ) ⊗ₖ L.prod := by
  induction L with
  | nil => simp [one_kronecker_one]
  | cons A L ih => rw [List.map_cons, List.prod_cons, ih, List.prod_cons, ← mul_kronecker_mul, mul_one]

noncomputable def g1 : Fin 2 → Matrix ι ι R := ![U, V]
noncomputable def g2 : Fin 2 → Matrix ι ι R := ![S, T]
noncomputable def c1 : Fin 2 → R := ![MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2]
noncomputable def c2 : Fin 2 → R := ![MvPolynomial.X 2 ^ 2, MvPolynomial.X 3 ^ 2]

lemma hg1 : ∀ i, g1 i * g1 i = c1 i • (1 : Matrix ι ι R) := by
  intro i; fin_cases i
  · exact U_sq
  · exact V_sq
lemma hg2 : ∀ i, g2 i * g2 i = c2 i • (1 : Matrix ι ι R) := by
  intro i; fin_cases i
  · exact S_sq
  · exact T_sq

lemma ψ1 : ∀ l, ψ (lsgn g1 l) = NL l ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
  rintro ⟨i, b⟩; fin_cases i <;> cases b <;> simp [lsgn, g1, ψU1, ψU2, ψV1, ψV2]
lemma ψ2 : ∀ l, ψ (lsgn g2 l) = (1 : Matrix (Fin 2) (Fin 2) ℚ) ⊗ₖ NL l := by
  rintro ⟨i, b⟩; fin_cases i <;> cases b <;> simp [lsgn, g2, ψS1, ψS2, ψT1, ψT2]

lemma ψnum1 (L : List (Fin 2 × Bool)) :
    ψ (numW g1 L) = (L.map NL).prod ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
  rw [numW, map_list_prod, List.map_map, ← kron_left_prod, List.map_map]
  congr 1; apply List.map_congr_left; intro l _; exact ψ1 l
lemma ψnum2 (L : List (Fin 2 × Bool)) :
    ψ (numW g2 L) = (1 : Matrix (Fin 2) (Fin 2) ℚ) ⊗ₖ (L.map NL).prod := by
  rw [numW, map_list_prod, List.map_map, ← kron_right_prod, List.map_map]
  congr 1; apply List.map_congr_left; intro l _; exact ψ2 l

lemma hmem1 : ∀ i, mapK (g1 i) ∈ Dsp := by
  intro i; fin_cases i
  · have := mapK_Xe_mem ![1, 0, 0, 0]; simpa [Xe, g1] using this
  · have := mapK_Xe_mem ![0, 1, 0, 0]; simpa [Xe, g1] using this
lemma hmem2 : ∀ i, mapK (g2 i) ∈ Dsp := by
  intro i; fin_cases i
  · have := mapK_Xe_mem ![0, 0, 1, 0]; simpa [Xe, g2] using this
  · have := mapK_Xe_mem ![0, 0, 0, 1]; simpa [Xe, g2] using this

lemma kron_ne (A B : Matrix (Fin 2) (Fin 2) ℚ) (hA : A ≠ 0) (hB : B ≠ 0) : A ⊗ₖ B ≠ 0 := by
  intro h
  obtain ⟨i, j, hij⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra hc; push_neg at hc; exact hA (Matrix.ext hc)
  obtain ⟨k, l, hkl⟩ : ∃ k l, B k l ≠ 0 := by
    by_contra hc; push_neg at hc; exact hB (Matrix.ext hc)
  have := congrFun (congrFun h (i, k)) (j, l)
  simp [kroneckerMap_apply] at this
  tauto

lemma hne1 : ∀ i, (1 : Matrix ι ι R) + g1 i ≠ 0 := by
  intro i h
  have := congrArg ψ h
  have h2 := ψ1 (i, true)
  simp only [lsgn, if_true] at h2
  rw [h2, map_zero] at this
  exact kron_ne _ _ (NL_ne _) one_ne_zero this
lemma hne2 : ∀ i, (1 : Matrix ι ι R) + g2 i ≠ 0 := by
  intro i h
  have := congrArg ψ h
  have h2 := ψ2 (i, true)
  simp only [lsgn, if_true] at h2
  rw [h2, map_zero] at this
  exact kron_ne _ _ one_ne_zero (NL_ne _) this

noncomputable def k1 : FreeGroup (Fin 2) →* Dalgˣ := FreeGroup.lift (au g1 hmem1 hne1)
noncomputable def k2 : FreeGroup (Fin 2) →* Dalgˣ := FreeGroup.lift (au g2 hmem2 hne2)

lemma gen_comm (i j : Fin 2) : Commute (au g1 hmem1 hne1 i) (au g2 hmem2 hne2 j) := by
  have hc0 : Commute (g1 i) (g2 j) := by
    fin_cases i <;> fin_cases j <;>
      simp only [g1, g2, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    · exact US
    · exact UT
    · exact VS
    · exact VT
  have hc : (1 + g1 i) * (1 + g2 j) = (1 + g2 j) * (1 + g1 i) := by
    simp only [add_mul, mul_add, one_mul, mul_one, hc0.eq]; abel
  apply Units.ext
  apply Subtype.ext
  rw [Units.val_mul, Units.val_mul, Subalgebra.coe_mul, Subalgebra.coe_mul, au_val, au_val,
    ← map_mul, ← map_mul, hc]

lemma lift_comm {G : Type*} [Group G] (a b : Fin 2 → G) (h : ∀ i j, Commute (a i) (b j)) :
    ∀ x y, Commute (FreeGroup.lift a x) (FreeGroup.lift b y) := by
  have hof : ∀ i y, Commute (a i) (FreeGroup.lift b y) := by
    intro i y
    induction y using FreeGroup.induction_on with
    | C1 => simp
    | of j => simpa using h i j
    | inv_of j hj => simpa using (h i j).inv_right
    | mul y z hy hz => rw [map_mul]; exact hy.mul_right hz
  intro x y
  induction x using FreeGroup.induction_on with
  | C1 => simp
  | of i => simpa using hof i y
  | inv_of i hi => simpa using (hof i y).inv_left
  | mul x z hx hz => rw [map_mul]; exact hx.mul_left hz

lemma k_comm : ∀ x y, Commute (k1 x) (k2 y) :=
  lift_comm _ _ gen_comm

noncomputable def fH : FreeGroup (Fin 2) × FreeGroup (Fin 2) →* Dalgˣ := MonoidHom.noncommCoprod k1 k2 k_comm


lemma ψ_smul (r : R) (M : Matrix ι ι R) :
    ψ (r • M) = (MvPolynomial.eval (fun _ => (1 : ℚ)) r) • ψ M := by
  ext i j; simp [ψ]

lemma W_ne (L : List (Fin 2 × Bool)) (hL : FreeGroup.IsReduced L) : (L.map NL).prod ≠ 0 := by
  by_cases h : L = []
  · subst h; simp
  · exact word_ne L hL h

theorem fH_inj : Function.Injective fH := by
  rw [injective_iff_map_eq_one]
  rintro ⟨x, y⟩ hxy
  have hval : (((k1 x : Dalg)) : Matrix ι ι K) * ((k2 y : Dalg) : Matrix ι ι K) = 1 := by
    have h := congrArg (fun u : Dalgˣ => ((u : Dalg) : Matrix ι ι K)) hxy
    simpa [fH, MonoidHom.noncommCoprod_apply] using h
  set L1 := x.toWord with hL1
  set L2 := y.toWord with hL2
  have e1 := lift_formula g1 c1 hg1 hmem1 hne1 L1
  have e2 := lift_formula g2 c2 hg2 hmem2 hne2 L2
  rw [hL1, FreeGroup.mk_toWord] at e1
  rw [hL2, FreeGroup.mk_toWord] at e2
  rw [mul_smul_one'] at e1 e2
  change algebraMap R K (denW c1 L1) • (((k1 x : Dalg)) : Matrix ι ι K) = mapK (numW g1 L1) at e1
  change algebraMap R K (denW c2 L2) • (((k2 y : Dalg)) : Matrix ι ι K) = mapK (numW g2 L2) at e2
  have key : numW g1 L1 * numW g2 L2 = (denW c1 L1 * denW c2 L2) • (1 : Matrix ι ι R) := by
    apply mapK_inj
    rw [map_mul, ← e1, ← e2, smul_mul_smul_comm, hval, mapK_smul, map_one, map_mul]
  have hk := congrArg ψ key
  rw [map_mul, ψnum1, ψnum2, ← mul_kronecker_mul, mul_one, one_mul, ψ_smul, map_one] at hk
  set W1 := (L1.map NL).prod
  set W2 := (L2.map NL).prod
  set e := MvPolynomial.eval (fun _ => (1 : ℚ)) (denW c1 L1 * denW c2 L2)
  have hW1 : W1 ≠ 0 := W_ne L1 FreeGroup.isReduced_toWord
  have hW2 : W2 ≠ 0 := W_ne L2 FreeGroup.isReduced_toWord
  by_cases h1 : L1 = []
  · by_cases h2 : L2 = []
    · have hx : x = 1 := FreeGroup.toWord_eq_nil_iff.mp h1
      have hy : y = 1 := FreeGroup.toWord_eq_nil_iff.mp h2
      simp [hx, hy]
    · exfalso
      have hd : W2.det = 0 := word_det L2 h2
      have := congrArg Matrix.det hk
      rw [Matrix.det_kronecker, hd, Matrix.det_smul, Matrix.det_one] at this
      have he : e = 0 := by
        have h4 : e ^ 4 = 0 := by simpa [Fintype.card_prod, eq_comm] using this
        exact pow_eq_zero_iff (by norm_num) |>.mp h4
      rw [he, zero_smul] at hk
      exact kron_ne _ _ hW1 hW2 hk
  · exfalso
    have hd : W1.det = 0 := word_det L1 h1
    have := congrArg Matrix.det hk
    rw [Matrix.det_kronecker, hd, Matrix.det_smul, Matrix.det_one] at this
    have he : e = 0 := by
      have h4 : e ^ 4 = 0 := by simpa [Fintype.card_prod, eq_comm] using this
      exact pow_eq_zero_iff (by norm_num) |>.mp h4
    rw [he, zero_smul] at hk
    exact kron_ne _ _ hW1 hW2 hk

end OMA.Aux153

namespace OMA.Aux153R

variable {D : Type} [DivisionRing D]

structure Aff (D : Type) [DivisionRing D] where
  t : D
  g : Dˣ

lemma Aff.ext' {x y : Aff D} (h1 : x.t = y.t) (h2 : x.g = y.g) : x = y := by
  cases x; cases y; simp_all

instance : Mul (Aff D) := ⟨fun x y => ⟨x.t + (x.g : D) * y.t, x.g * y.g⟩⟩
instance : One (Aff D) := ⟨⟨0, 1⟩⟩
instance : Inv (Aff D) := ⟨fun x => ⟨-(((x.g⁻¹ : Dˣ) : D) * x.t), x.g⁻¹⟩⟩

lemma Aff.mul_def (x y : Aff D) : x * y = ⟨x.t + (x.g : D) * y.t, x.g * y.g⟩ := rfl

instance : Group (Aff D) := Group.ofLeftAxioms
  (fun a b c => by
    apply Aff.ext' <;> simp only [Aff.mul_def, Units.val_mul, mul_add, mul_assoc, add_assoc])
  (fun a => by
    show (⟨0 + ((1 : Dˣ) : D) * a.t, 1 * a.g⟩ : Aff D) = a
    apply Aff.ext' <;> simp)
  (fun a => by
    show (⟨-(((a.g⁻¹ : Dˣ) : D) * a.t) + ((a.g⁻¹ : Dˣ) : D) * a.t, a.g⁻¹ * a.g⟩ : Aff D) = 1
    apply Aff.ext' <;> simp <;> rfl)

def gHom : Aff D →* Dˣ where
  toFun x := x.g
  map_one' := rfl
  map_mul' _ _ := rfl

abbrev F := FreeGroup (Fin 2)
abbrev H := F × F

/-- affine lift of a hom F → Dˣ: generator 0 ↦ fixes 0, generator 1 ↦ fixes 1 -/
def lift (k : F →* Dˣ) : F →* Aff D :=
  FreeGroup.lift (fun i => if i = 0 then (⟨0, k (FreeGroup.of 0)⟩ : Aff D)
    else ⟨1 - (k (FreeGroup.of 1) : D), k (FreeGroup.of 1)⟩)

lemma lift_g (k : F →* Dˣ) (x : F) : (lift k x).g = k x := by
  have : gHom.comp (lift k) = k := by
    ext i
    fin_cases i <;> simp [lift, gHom]
  exact DFunLike.congr_fun this x

def cu (k : F →* Dˣ) (x : F) : D := (lift k x).t

lemma cu_mul (k : F →* Dˣ) (x y : F) : cu k (x * y) = cu k x + (k x : D) * cu k y := by
  simp only [cu, map_mul, Aff.mul_def, lift_g]

lemma cu_one (k : F →* Dˣ) : cu k 1 = 0 := by
  simp only [cu, map_one]; rfl

lemma cu_a (k : F →* Dˣ) : cu k (FreeGroup.of 0) = 0 := by
  simp [cu, lift]

lemma cu_b (k : F →* Dˣ) : cu k (FreeGroup.of 1) = 1 - (k (FreeGroup.of 1) : D) := by
  simp [cu, lift]

lemma cu_inv (k : F →* Dˣ) (x : F) : cu k x⁻¹ = -(((k x)⁻¹ : Dˣ) : D) * cu k x := by
  have h := cu_mul k x⁻¹ x
  rw [inv_mul_cancel, cu_one, map_inv] at h
  have : cu k x⁻¹ = -((((k x)⁻¹ : Dˣ) : D) * cu k x) := by
    rw [eq_neg_iff_add_eq_zero]; exact h.symm
  rw [this, neg_mul]

/-- if all of k's values commute with z then so do the cocycle values -/
lemma cu_comm (k : F →* Dˣ) (z : D) (hz : ∀ x, Commute (k x : D) z) (x : F) :
    Commute (cu k x) z := by
  induction x using FreeGroup.induction_on with
  | C1 => rw [cu_one]; exact Commute.zero_left z
  | of i =>
    fin_cases i
    · simp [cu_a]
    · simp only [Fin.mk_one, cu_b]
      exact (Commute.one_left z).sub_left (hz _)
  | inv_of i h =>
    rw [cu_inv]
    exact ((hz _).units_inv_left.neg_left).mul_left h
  | mul x y hx hy =>
    rw [cu_mul]; exact hx.add_left ((hz x).mul_left hy)


section ext
variable (f : H →* Dˣ)

def k1 : F →* Dˣ := f.comp (MonoidHom.inl F F)
def k2 : F →* Dˣ := f.comp (MonoidHom.inr F F)

lemma f_split (h : H) : (f h : D) = (k1 f h.1 : D) * (k2 f h.2 : D) := by
  have : h = (h.1, 1) * (1, h.2) := by simp
  rw [this, map_mul, Units.val_mul]; simp [k1, k2]

lemma comm12 (x y : F) : Commute (k1 f x : D) (k2 f y : D) := by
  have : ((x, 1) : H) * (1, y) = (1, y) * (x, 1) := by simp
  have h2 := congrArg (fun z => (f z : D)) this
  simp only [map_mul, Units.val_mul] at h2
  exact h2

def cc (h h' : H) : D := cu (k1 f) h.1 * (k2 f h.2 : D) * cu (k2 f) h'.2

lemma cc_cocycle (h h' h'' : H) :
    cc f h h' + cc f (h * h') h'' = (f h : D) * cc f h' h'' + cc f h (h' * h'') := by
  obtain ⟨x, y⟩ := h; obtain ⟨x', y'⟩ := h'; obtain ⟨x'', y''⟩ := h''
  simp only [cc, Prod.mk_mul_mk, cu_mul, map_mul, Units.val_mul, f_split]
  have key : (k2 f y : D) * cu (k1 f) x' = cu (k1 f) x' * (k2 f y : D) :=
    ((cu_comm (k1 f) _ (fun z => comm12 f z y)) x').eq.symm
  simp only [mul_add, add_mul, mul_assoc]
  rw [← mul_assoc (k2 f y : D) (cu (k1 f) x'), key]
  simp only [mul_assoc]
  abel

lemma cc_one_left (h : H) : cc f 1 h = 0 := by simp [cc, cu_one]
lemma cc_one_right (h : H) : cc f h 1 = 0 := by simp [cc, cu_one]

structure E0 (f : H →* Dˣ) where
  m : D
  h : H

lemma E0.ext' {f : H →* Dˣ} {x y : E0 f} (h1 : x.m = y.m) (h2 : x.h = y.h) : x = y := by
  cases x; cases y; simp_all

instance : Mul (E0 f) := ⟨fun x y => ⟨x.m + (f x.h : D) * y.m + cc f x.h y.h, x.h * y.h⟩⟩
instance : One (E0 f) := ⟨⟨0, 1⟩⟩
instance : Inv (E0 f) := ⟨fun x => ⟨-((f x.h⁻¹ : D) * x.m + cc f x.h⁻¹ x.h), x.h⁻¹⟩⟩

lemma E0.mul_def (x y : E0 f) :
    x * y = ⟨x.m + (f x.h : D) * y.m + cc f x.h y.h, x.h * y.h⟩ := rfl

instance : Group (E0 f) := Group.ofLeftAxioms
  (fun a b c => by
    apply E0.ext'
    · simp only [E0.mul_def]
      have := cc_cocycle f a.h b.h c.h
      rw [map_mul, Units.val_mul]
      simp only [mul_add, mul_assoc]
      rw [← sub_eq_zero] at this ⊢
      convert this using 1; abel
    · simp only [E0.mul_def, mul_assoc])
  (fun a => by
    show (⟨0 + ((f 1 : Dˣ) : D) * a.m + cc f 1 a.h, 1 * a.h⟩ : E0 f) = a
    apply E0.ext' <;> simp [cc_one_left])
  (fun a => by
    show (⟨-((f a.h⁻¹ : D) * a.m + cc f a.h⁻¹ a.h) + (f a.h⁻¹ : D) * a.m + cc f a.h⁻¹ a.h,
      a.h⁻¹ * a.h⟩ : E0 f) = ⟨0, 1⟩
    apply E0.ext'
    · simp only; abel
    · simp)

lemma core_alg (A B C Dd pa pb qc qd : D)
    (hA : A ≠ 1) (hB : B ≠ 1) (hC : C ≠ 1) (hD : Dd ≠ 1)
    (cAC : Commute A C) (cAD : Commute A Dd) (cBC : Commute B C) (cBD : Commute B Dd)
    (Eac : pa + A * qc + 0 = qc + C * pa + 0)
    (Ead : pa + A * qd + 0 = qd + Dd * pa + 0)
    (Ebc : pb + B * qc + 0 = qc + C * pb + 0)
    (Ebd : pb + B * qd + (1 - B) * (1 - Dd) = qd + Dd * pb + 0) : False := by
  set α := 1 - A; set β := 1 - B; set γ := 1 - C; set δ := 1 - Dd
  have hα : α ≠ 0 := sub_ne_zero.mpr (Ne.symm hA)
  have hβ : β ≠ 0 := sub_ne_zero.mpr (Ne.symm hB)
  have hγ : γ ≠ 0 := sub_ne_zero.mpr (Ne.symm hC)
  have hδ : δ ≠ 0 := sub_ne_zero.mpr (Ne.symm hD)
  have h1 : γ * pa = α * qc := by
    simp only [γ, α, sub_mul, one_mul]; rw [← sub_eq_zero] at Eac ⊢
    convert Eac using 1; noncomm_ring
  have h2 : δ * pa = α * qd := by
    simp only [δ, α, sub_mul, one_mul]; rw [← sub_eq_zero] at Ead ⊢
    convert Ead using 1; noncomm_ring
  have h3 : γ * pb = β * qc := by
    simp only [γ, β, sub_mul, one_mul]; rw [← sub_eq_zero] at Ebc ⊢
    convert Ebc using 1; noncomm_ring
  have h4 : δ * pb = β * qd - β * δ := by
    simp only [δ, β, sub_mul, one_mul]; rw [← sub_eq_zero] at Ebd ⊢
    convert Ebd using 1; simp only [β, δ]; noncomm_ring
  have cm : ∀ X Y : D, Commute X Y → (1 - X) * (1 - Y) = (1 - Y) * (1 - X) := by
    intro X Y h
    simp only [sub_mul, mul_sub, one_mul, mul_one, h.eq]; abel
  have cαγ : α * γ = γ * α := cm A C cAC
  have cαδ : α * δ = δ * α := cm A Dd cAD
  have cβγ : β * γ = γ * β := cm B C cBC
  have cβδ : β * δ = δ * β := cm B Dd cBD
  have cαiγ : α⁻¹ * γ = γ * α⁻¹ := (Commute.inv_left₀ (show Commute α γ from cαγ)).eq
  have cαiδ : α⁻¹ * δ = δ * α⁻¹ := (Commute.inv_left₀ (show Commute α δ from cαδ)).eq
  have hqc : qc = α⁻¹ * (γ * pa) := by rw [h1, ← mul_assoc, inv_mul_cancel₀ hα, one_mul]
  have hqd : qd = α⁻¹ * (δ * pa) := by rw [h2, ← mul_assoc, inv_mul_cancel₀ hα, one_mul]
  have hpb : pb = β * (α⁻¹ * pa) := by
    apply mul_left_cancel₀ hγ
    rw [h3, hqc, ← mul_assoc α⁻¹, cαiγ, mul_assoc, ← mul_assoc β, cβγ, mul_assoc]
  have h5 : δ * pb = β * qd := by
    rw [hpb, hqd, ← mul_assoc δ, ← cβδ, mul_assoc, ← mul_assoc δ, ← cαiδ, mul_assoc]
  rw [h5] at h4
  have : β * δ = 0 := by
    have := congrArg (fun z => β * qd - z) h4
    simp only [sub_self, sub_sub_cancel] at this
    exact this.symm
  exact mul_ne_zero hβ hδ this

lemma eqn (σ : H →* E0 f) (hσ : ∀ h, (σ h).h = h) (x y : F) :
    (σ (x, 1)).m + (k1 f x : D) * (σ (1, y)).m + cu (k1 f) x * cu (k2 f) y
      = (σ (1, y)).m + (k2 f y : D) * (σ (x, 1)).m + 0 := by
  have hc : ((x, 1) : H) * (1, y) = (1, y) * (x, 1) := by simp
  have := congrArg E0.m (show σ (x, 1) * σ (1, y) = σ (1, y) * σ (x, 1) by
    rw [← map_mul, ← map_mul, hc])
  simp only [E0.mul_def, hσ, cc, cu_one, zero_mul, map_one, Units.val_one, mul_one] at this
  simpa [k1, k2] using this

lemma no_section (hf : Function.Injective f) (σ : H →* E0 f) (hσ : ∀ h, (σ h).h = h) : False := by
  have ne1 : ∀ h : H, h ≠ 1 → (f h : D) ≠ 1 := by
    intro h hh h1
    apply hh; apply hf; rw [map_one]; exact Units.val_eq_one.mp h1
  have e1 := eqn f σ hσ (FreeGroup.of 0) (FreeGroup.of 0)
  have e2 := eqn f σ hσ (FreeGroup.of 0) (FreeGroup.of 1)
  have e3 := eqn f σ hσ (FreeGroup.of 1) (FreeGroup.of 0)
  have e4 := eqn f σ hσ (FreeGroup.of 1) (FreeGroup.of 1)
  simp only [cu_a, cu_b, zero_mul, mul_zero] at e1 e2 e3 e4
  refine core_alg _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ (comm12 f _ _) (comm12 f _ _) (comm12 f _ _)
    (comm12 f _ _) e1 e2 e3 e4
  · exact ne1 _ (by simp [FreeGroup.of_ne_one])
  · exact ne1 _ (by simp [FreeGroup.of_ne_one])
  · exact ne1 _ (by simp [FreeGroup.of_ne_one])
  · exact ne1 _ (by simp [FreeGroup.of_ne_one])

end ext

section final
universe u v
variable {A : Type u} [DivisionRing A] (e : A ≃+* D) (f : H →* Dˣ)

def fA (e : A ≃+* D) (f : H →* Dˣ) : H →* Aˣ := (Units.map e.symm.toRingHom.toMonoidHom).comp f

lemma fA_inj (hf : Function.Injective f) : Function.Injective (fA e f) := by
  intro x y h
  apply hf
  have := congrArg (Units.map e.toRingHom.toMonoidHom) h
  simp only [fA, MonoidHom.comp_apply] at this
  ext
  have := congrArg Units.val this
  simpa using this

def rh (e : A ≃+* D) (f : H →* Dˣ) : E0 f →* (fA e f).range where
  toFun x := (fA e f).rangeRestrict x.h
  map_one' := by show (fA e f).rangeRestrict 1 = 1; exact map_one _
  map_mul' x y := by show (fA e f).rangeRestrict (x.h * y.h) = _; exact map_mul _ _ _

def il (e : A ≃+* D) (f : H →* Dˣ) : Multiplicative A →* E0 f where
  toFun a := ⟨e a.toAdd, 1⟩
  map_one' := by
    show (⟨e 0, 1⟩ : E0 f) = ⟨0, 1⟩
    rw [map_zero]
  map_mul' a b := by
    show (⟨e (a.toAdd + b.toAdd), 1⟩ : E0 f) = ⟨e a.toAdd + (f 1 : D) * e b.toAdd + cc f 1 1, 1 * 1⟩
    apply E0.ext' <;> simp [cc_one_left]

def ext0 (e : A ≃+* D) (f : H →* Dˣ) (hf : Function.Injective f) : GroupExtension (Multiplicative A) (ULift.{v} (E0 f)) (fA e f).range where
  inl := (MulEquiv.ulift.symm.toMonoidHom).comp (il e f)
  rightHom := (rh e f).comp MulEquiv.ulift.toMonoidHom
  inl_injective := by
    intro a b h
    have := congrArg (fun z : ULift (E0 f) => (MulEquiv.ulift z).m) h
    change e a.toAdd = e b.toAdd at this
    exact Multiplicative.toAdd.injective (e.injective this)
  range_inl_eq_ker_rightHom := by
    ext z
    simp only [MonoidHom.mem_range, MonoidHom.mem_ker, MonoidHom.comp_apply]
    constructor
    · rintro ⟨a, rfl⟩
      show (fA e f).rangeRestrict 1 = 1
      exact map_one _
    · intro hz
      have h1 : z.down.h = 1 := by
        apply MonoidHom.rangeRestrict_injective_iff.mpr (fA_inj e f hf)
        rw [map_one]; exact hz
      refine ⟨Multiplicative.ofAdd (e.symm z.down.m), ?_⟩
      apply MulEquiv.ulift.injective
      show (⟨e (e.symm z.down.m), 1⟩ : E0 f) = z.down
      apply E0.ext'
      · simp
      · exact h1.symm
  rightHom_surjective := by
    rintro ⟨y, h, rfl⟩
    refine ⟨ULift.up ⟨0, h⟩, ?_⟩
    rfl

lemma hyp0 (x : E0 f) (a : A) :
    x * il e f (Multiplicative.ofAdd a) * x⁻¹ =
      il e f (Multiplicative.ofAdd (((fA e f x.h : Aˣ) : A) * a)) := by
  rw [mul_inv_eq_iff_eq_mul]
  show (⟨x.m + (f x.h : D) * e a + cc f x.h 1, x.h * 1⟩ : E0 f) =
    ⟨e (((fA e f x.h : Aˣ) : A) * a) + (f 1 : D) * x.m + cc f 1 x.h, 1 * x.h⟩
  apply E0.ext'
  · simp [fA, cc_one_left, cc_one_right]; abel
  · simp

theorem red (hf : Function.Injective f) :
    ¬ (∀ (A : Type u) [DivisionRing A] (G : Subgroup Aˣ)
      (E : Type v) [Group E] (S : GroupExtension (Multiplicative A) E G),
      (∀ (e : E) (a : A),
        e * S.inl (Multiplicative.ofAdd a) * e⁻¹ =
          S.inl (Multiplicative.ofAdd (((S.rightHom e : Aˣ) : A) * a))) →
      Nonempty S.Splitting) := by
  intro H0
  set e : ULift.{u} D ≃+* D := ULift.ringEquiv
  let S : GroupExtension (Multiplicative (ULift.{u} D)) (ULift.{v} (E0 f)) (fA e f).range :=
    ext0 e f hf
  have hyp : ∀ (x : ULift.{v} (E0 f)) (a : ULift.{u} D),
      x * S.inl (Multiplicative.ofAdd a) * x⁻¹ =
        S.inl (Multiplicative.ofAdd (((S.rightHom x : (ULift.{u} D)ˣ) : ULift.{u} D) * a)) := by
    intro x a
    apply MulEquiv.ulift.injective
    have := hyp0 e f x.down a
    simp only [S, ext0, rh, map_mul, map_inv, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.apply_symm_apply, MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.coe_rangeRestrict]
    exact this
  obtain ⟨s⟩ := H0 (ULift.{u} D) _ _ S hyp
  let σ : H →* E0 f := MulEquiv.ulift.toMonoidHom.comp (s.toMonoidHom.comp (fA e f).rangeRestrict)
  refine no_section f hf σ (fun h => ?_)
  have h1 := s.rightInverse_rightHom ((fA e f).rangeRestrict h)
  apply MonoidHom.rangeRestrict_injective_iff.mpr (fA_inj e f hf)
  exact h1

end final
end OMA.Aux153R

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_39048.main) :=
  OMA.Aux153R.red OMA.Aux153.fH OMA.Aux153.fH_inj
