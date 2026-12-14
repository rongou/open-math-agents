import OMAStatements.S_mo_370535
import Mathlib

open OMA.S_mo_370535
open Matrix
open scoped Kronecker

namespace OMA.P_mo_370535

lemma sum_eq {n : Nat} (f : Fin n → Int) : finSum f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => rw [finSum, Fin.sum_univ_castSucc, ih]; rfl

lemma mul_eq {m n p : Nat} (A : Fin m → Fin n → Int)
    (B : Fin n → Fin p → Int) : Matrix.of (matMul A B) = Matrix.of A * Matrix.of B := by
  ext i j
  exact sum_eq _

lemma delta_eq {n : Nat} : Matrix.of (@kronDelta n) = (1 : Matrix (Fin n) (Fin n) Int) := by
  ext i j
  simp [kronDelta, Matrix.one_apply, Fin.ext_iff]

lemma inv_eq {m n : Nat} (A : Fin m → Fin n → Int) (B : Fin n → Fin m → Int)
    (h : ∀ i j, matMul A B i j = kronDelta i j) : Matrix.of A * Matrix.of B = 1 := by
  rw [← mul_eq, show matMul A B = kronDelta from funext fun i => funext fun j => h i j, delta_eq]

abbrev C (L : CartanLattice) := Matrix.of L.cartan
abbrev D (L : CartanLattice) := Matrix.of L.cartanInv
abbrev F (L : CartanLattice) := Matrix.of (coxeterMat L)

lemma cinv (L : CartanLattice) : C L * D L = 1 := inv_eq _ _ L.mul_inv
lemma invc (L : CartanLattice) : D L * C L = 1 := inv_eq _ _ L.inv_mul

lemma phi_eq (L : CartanLattice) : F L = -(D L * (C L)ᵀ) := by
  ext i j
  exact congrArg Neg.neg (congrFun (congrFun (mul_eq L.cartanInv (matTranspose L.cartan)) i) j)

lemma trace_eq (L : CartanLattice) : coxeterTrace L = Matrix.trace (F L) := sum_eq _

lemma adj (L : CartanLattice) : C L * F L = -(C L)ᵀ := by
  rw [phi_eq, Matrix.mul_neg, ← Matrix.mul_assoc, cinv, Matrix.one_mul]

lemma invariants (L1 L2 : CartanLattice) (e : EulerIsometry L1 L2) :
    L1.rank = L2.rank ∧
      (∀ i j : Fin L1.rank, matMul L1.cartan (coxeterMat L1) i j = -(matTranspose L1.cartan i j)) ∧
      (∀ i j : Fin L2.rank, matMul (matMul e.inv (coxeterMat L1)) e.mat i j = coxeterMat L2 i j) ∧
      coxeterTrace L1 = coxeterTrace L2 := by
  let P := Matrix.of e.mat
  let Q := Matrix.of e.inv
  have hp : P * Q = 1 := inv_eq _ _ e.mul_inv
  have hq : Q * P = 1 := inv_eq _ _ e.inv_mul
  have hc : Pᵀ * C L1 * P = C L2 := by
    have h := congrArg Matrix.of (funext fun i => funext fun j => e.preserves_cartan i j)
    rw [mul_eq, mul_eq] at h
    exact h
  have hr : L1.rank = L2.rank := by
    have h := Matrix.trace_mul_comm P Q
    rw [hp,hq,Matrix.trace_one,Matrix.trace_one] at h
    simpa using h
  have hh : C L2 * (Q * F L1 * P) = -(C L2)ᵀ := calc
    _ = Pᵀ * (C L1 * ((P * Q) * F L1)) * P := by
      rw [← hc]; simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [hp, Matrix.one_mul, adj, ← hc, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
      simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  have he : Q * F L1 * P = F L2 := calc
    _ = D L2 * (C L2 * (Q * F L1 * P)) := by
      rw [← Matrix.mul_assoc, invc, Matrix.one_mul]
    _ = _ := by rw [hh, Matrix.mul_neg, phi_eq]
  refine ⟨hr, ?_, ?_, ?_⟩
  · intro i j
    exact (congrFun (congrFun (mul_eq L1.cartan (coxeterMat L1)) i) j).trans (congrFun (congrFun (adj L1) i) j)
  · intro i j
    have h := mul_eq (matMul e.inv (coxeterMat L1)) e.mat
    have hh' := congrArg (fun M : Matrix (Fin L2.rank) (Fin L1.rank) Int => M * P)
      (mul_eq e.inv (coxeterMat L1))
    exact congrFun (congrFun (h.trans (hh'.trans he)) i) j
  · rw [trace_eq, trace_eq, ← he, Matrix.trace_mul_comm _ P, ← Matrix.mul_assoc, hp, Matrix.one_mul]

def K {m n : Nat} (A : Matrix (Fin m) (Fin m) Int) (B : Matrix (Fin n) (Fin n) Int) :
    Matrix (Fin (m*n)) (Fin (m*n)) Int :=
  (A ⊗ₖ B).submatrix finProdFinEquiv.symm finProdFinEquiv.symm

lemma K_eq {m n : Nat} (hn : 0 < n) (A : Fin m → Fin m → Int)
    (B : Fin n → Fin n → Int) : Matrix.of (kronMat hn A B) = K (Matrix.of A) (Matrix.of B) := by
  rfl

lemma KK {m n : Nat} (A C : Matrix (Fin m) (Fin m) Int) (B D : Matrix (Fin n) (Fin n) Int) :
    K A B * K C D = K (A*C) (B*D) := by
  rw [K,K,K, Matrix.submatrix_mul_equiv, Matrix.mul_kronecker_mul]

lemma Kone {m n : Nat} : K (1 : Matrix (Fin m) (Fin m) Int) (1 : Matrix (Fin n) (Fin n) Int) = 1 := by
  simp [K, Matrix.one_kronecker_one]

lemma Ktrans {m n : Nat} (A : Matrix (Fin m) (Fin m) Int) (B : Matrix (Fin n) (Fin n) Int) :
    (K A B)ᵀ = K Aᵀ Bᵀ := rfl

lemma Kneg {m n : Nat} (A : Matrix (Fin m) (Fin m) Int) (B : Matrix (Fin n) (Fin n) Int) :
    K (-A) (-B) = K A B := by
  ext i j
  simp [K, Matrix.submatrix, Matrix.kronecker_apply]

lemma Ktrace {m n : Nat} (A : Matrix (Fin m) (Fin m) Int) (B : Matrix (Fin n) (Fin n) Int) :
    Matrix.trace (K A B) = Matrix.trace A * Matrix.trace B := by
  rw [← Matrix.trace_kronecker]
  exact finProdFinEquiv.symm.sum_comp (fun i => (A ⊗ₖ B) i i)

def tensor (L1 L2 : CartanLattice) : CartanLattice where
  rank := L1.rank * L2.rank
  cartan := K (C L1) (C L2)
  cartanInv := K (D L1) (D L2)
  mul_inv := by
    intro i j
    have h : Matrix.of (matMul (K (C L1) (C L2)) (K (D L1) (D L2))) = Matrix.of kronDelta := by
      erw [mul_eq, delta_eq]
      change K (C L1) (C L2) * K (D L1) (D L2) = 1
      rw [KK, cinv, cinv, Kone]
    exact congrFun (congrFun h i) j
  inv_mul := by
    intro i j
    have h : Matrix.of (matMul (K (D L1) (D L2)) (K (C L1) (C L2))) = Matrix.of kronDelta := by
      erw [mul_eq, delta_eq]
      change K (D L1) (D L2) * K (C L1) (C L2) = 1
      rw [KK, invc, invc, Kone]
    exact congrFun (congrFun h i) j

lemma tensor_prop (L1 L2 : CartanLattice) (h2 : 0 < L2.rank) :
    IsTensorProduct (tensor L1 L2) L1 L2 h2 := by
  exact ⟨rfl, fun i j => congrFun (congrFun (K_eq h2 L1.cartan L2.cartan).symm i) j⟩

lemma tensor_phi (L1 L2 : CartanLattice) :
    F (tensor L1 L2) = -K (F L1) (F L2) := by
  rw [phi_eq, phi_eq L1, phi_eq L2]
  change -(K (D L1) (D L2) * (K (C L1) (C L2))ᵀ) = _
  rw [Ktrans, KK, Kneg]

lemma tensor_trace (L1 L2 : CartanLattice) :
    coxeterTrace (tensor L1 L2) = -(coxeterTrace L1 * coxeterTrace L2) := by
  calc
    coxeterTrace (tensor L1 L2) = Matrix.trace (-K (F L1) (F L2)) :=
      (trace_eq _).trans (congrArg (fun M : Matrix (Fin (L1.rank * L2.rank)) (Fin (L1.rank * L2.rank)) Int => Matrix.trace M) (tensor_phi L1 L2))
    _ = _ := by rw [Matrix.trace_neg, Ktrace, ← trace_eq, ← trace_eq]

lemma tensor_unique (L L1 L2 : CartanLattice) (h2 : 0 < L2.rank)
    (h : IsTensorProduct L L1 L2 h2) : L = tensor L1 L2 := by
  rcases L with ⟨n,A,B,hAB,hBA⟩
  rcases h with ⟨hr,hc⟩
  dsimp at hr
  subst n
  have hA : Matrix.of A = K (C L1) (C L2) := by
    exact (congrArg Matrix.of (funext fun i => funext fun j => hc i j)).trans (K_eq h2 _ _)
  have hBA' := inv_eq B A hBA
  have hB : Matrix.of B = K (D L1) (D L2) := calc
    Matrix.of B = Matrix.of B * (K (C L1) (C L2) * K (D L1) (D L2)) := by
      rw [KK, cinv, cinv, Kone, Matrix.mul_one]
    _ = _ := by
      rw [← hA, ← Matrix.mul_assoc, hBA', Matrix.one_mul]
  have hA' : A = K (C L1) (C L2) := hA
  have hB' : B = K (D L1) (D L2) := hB
  subst A
  subst B
  rfl

lemma prime_indec (L : CartanLattice) (h : IsPrimeNat L.rank) : IsDerivedIndecomposable L := by
  rintro ⟨L1,L2,T,h2,h1,h2',⟨hr,_⟩,⟨e⟩⟩
  have he := (invariants L T e).1
  rcases h.2 L1.rank L2.rank (hr.symm.trans he.symm) with h | h <;> omega

def A2 : CartanLattice :=
  ⟨2, cartanA2, fun i j => if i = j then 1 else if i.val + 1 = j.val then -1 else 0,
    by decide, by decide⟩

def A3 : CartanLattice :=
  ⟨3, cartanA3, fun i j => if i = j then 1 else if i.val + 1 = j.val then -1 else 0,
    by decide, by decide⟩

def D4 : CartanLattice :=
  ⟨4, cartanD4, fun i j => if i = j then 1 else if i.val = 0 then -1 else 0,
    by decide, by decide⟩

def isoD : EulerIsometry D4 (tensor A2 A2) :=
  ⟨!![-1,0,0,1;0,-1,0,-1;0,0,-1,-1;1,0,0,0],
   !![0,0,0,1;-1,-1,0,-1;-1,0,-1,-1;1,0,0,1],
   by decide, by decide, by decide⟩

end OMA.P_mo_370535

open OMA.P_mo_370535

theorem OMA.solution : type_of% @OMA.S_mo_370535.main := by
  refine ⟨invariants, ?_, prime_indec, ?_, ?_⟩
  · intro L1 L2 h2
    refine ⟨tensor L1 L2, tensor_prop L1 L2 h2, rfl, ?_, tensor_trace L1 L2⟩
    intro i j
    exact (congrFun (congrFun (tensor_phi L1 L2) i) j).trans (congrArg Neg.neg (congrFun (congrFun (K_eq h2 _ _).symm i) j))
  · rintro L ⟨L1,L2,T,h2,h1,h2',ht,⟨e⟩⟩
    obtain ⟨hr,_,_,he⟩ := invariants L T e
    refine ⟨L1,L2,h1,h2',hr.trans ht.1,?_⟩
    rw [he, tensor_unique T L1 L2 h2 ht, tensor_trace]
  · refine ⟨A2,A3,D4,⟨rfl,fun _ _ => rfl⟩,⟨rfl,fun _ _ => rfl⟩,⟨rfl,fun _ _ => rfl⟩,
      prime_indec A2 ?_,prime_indec A3 ?_,?_,by decide,by decide,by decide⟩
    · refine ⟨by decide, fun a b h => ?_⟩
      change a*b = 2 at h
      simpa only [Nat.isUnit_iff] using Nat.prime_two.isUnit_or_isUnit h.symm
    · refine ⟨by decide, fun a b h => ?_⟩
      change a*b = 3 at h
      simpa only [Nat.isUnit_iff] using Nat.prime_three.isUnit_or_isUnit h.symm
    · exact ⟨A2,A2,tensor A2 A2,by decide,by decide,by decide,tensor_prop A2 A2 (by decide),⟨isoD⟩⟩
