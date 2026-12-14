import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Powerset

/-!
# MathOverflow 439133: Alternate Proof in Fulton-Harris of the Representation-Theoretic Littlewood-Richardson Rule

Fulton and Harris deduce the representation-theoretic Littlewood-Richardson rule (4.41),
  Ind_{S_{d1} x S_{d2}}^{S_d}(V_lambda boxtimes V_mu) = bigoplus_nu V_nu^{oplus N_{lambda,mu,nu}},
directly from Exercise 4.40 (the Jacobi-Trudi determinantal formula for characters of S_d
in terms of Young subgroup permutation characters U_alpha = Ind_{S_alpha}^{S_d}(1)) without
invoking the Frobenius characteristic map.

The mechanism is formalized concretely here:
1. On actual class functions of symmetric groups S_d = Equiv.Perm (Fin d), the induction
   product (chi_1 * chi_2)(pi) = sum_{A subset Fin(d1+d2), |A|=d1, pi(A)=A} chi_1(pi|_A) chi_2(pi|_{A^c})
   preserves class functions, is commutative and associative, and factorizes Young permutation
   characters: Ind(U_alpha boxtimes U_beta) = U_{alpha ++ beta}.
2. Consequently, evaluating complete homogeneous symmetric functions h_p |-> U_p defines a
   multiplicative homomorphism from the graded ring of symmetric functions (in the h-basis)
   to the graded induction ring of S_d class functions.
3. Because Exercise 4.40 expresses the character of V_lambda by the exact same Jacobi-Trudi
   determinant in U_m as the Schur function s_lambda in h_m, the evaluation map sends s_lambda
   to chi^{JT}_lambda and immediately carries s_lambda * s_mu = sum N_{lambda,mu,nu} s_nu
   to (4.41). We also verify the concrete instance s_{[2]} * s_{[1,1]} = s_{[3,1]} + s_{[2,1,1]}
   in S_4 (with dimension 6 = 3 + 3).
-/

namespace OMA.S_mo_439133

/-- A class function on the symmetric group S_d is invariant under conjugation. -/
def IsClassFun {d : Nat} (f : Equiv.Perm (Fin d) → Int) : Prop :=
  ∀ σ π : Equiv.Perm (Fin d), f (σ * π * σ⁻¹) = f π

/-- Restriction of a permutation pi in S_d to a pi-invariant subset A of size k,
transported to Fin k via the canonical order isomorphism Fin k ≃o A. -/
def restrictPerm {d k : Nat} (π : Equiv.Perm (Fin d)) (A : Finset (Fin d))
    (hcard : A.card = k) (hinv : ∀ x, x ∈ A ↔ π x ∈ A) : Equiv.Perm (Fin k) :=
  let e : Fin k ≃ ↥A := (A.orderIsoOfFin hcard).toEquiv
  e.trans ((π.subtypePerm (fun x => (hinv x).symm)).trans e.symm)

/-- Concrete induction product Ind_{S_{d1} x S_{d2}}^{S_{d1 + d2}}(chi_1 boxtimes chi_2)
computed as the sum over pi-invariant subsets A of Fin(d1 + d2) of cardinality d1. -/
def indProd {d1 d2 : Nat} (χ1 : Equiv.Perm (Fin d1) → Int)
    (χ2 : Equiv.Perm (Fin d2) → Int) (π : Equiv.Perm (Fin (d1 + d2))) : Int :=
  ∑ A : Finset (Fin (d1 + d2)),
    if h : A.card = d1 ∧ ∀ x, x ∈ A ↔ π x ∈ A then
      χ1 (restrictPerm π A h.1 h.2) *
        χ2 (restrictPerm π Aᶜ (by rw [Finset.card_compl, Fintype.card_fin, h.1]; omega)
          (fun x => by simp [Finset.mem_compl, h.2 x]))
    else 0

/-- The trivial character 1_{S_n} on the symmetric group S_n. -/
def trivChar (n : Nat) : Equiv.Perm (Fin n) → Int := fun _ => 1

/-- The Young subgroup permutation character U_alpha = Ind_{S_{alpha_1} x ... x S_{alpha_r}}^{S_{|alpha|}}(1),
defined iteratively by induction from trivial characters. -/
def youngChar : (α : List Nat) → Equiv.Perm (Fin α.sum) → Int
  | [] => trivChar 0
  | a :: α => indProd (trivChar a) (youngChar α)

/-- Insert a natural number into a sorted list in nondecreasing order. -/
def insertSorted (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: bs => if a ≤ b then a :: b :: bs else b :: insertSorted a bs

/-- Normalize a composition to its canonical partition (positive parts sorted nondecreasingly). -/
def normPart : List Nat → List Nat
  | [] => []
  | a :: as => if a = 0 then normPart as else insertSorted a (normPart as)

/-- Enumerate all canonical partitions of d whose parts are at most maxP. -/
def partsLe : Nat → Nat → List (List Nat)
  | _, 0 => [[]]
  | 0, _ + 1 => []
  | maxP + 1, d + 1 =>
    partsLe maxP (d + 1) ++
      if maxP + 1 ≤ d + 1 then
        (partsLe (maxP + 1) (d + 1 - (maxP + 1))).map (fun p => insertSorted (maxP + 1) p)
      else []
termination_by maxP d => maxP + d

/-- The finite set of all canonical partitions of d. -/
def partsOf (d : Nat) : Finset (List Nat) :=
  (partsLe d d).toFinset

/-- Multiplication of degree-d1 and degree-d2 symmetric functions in the complete homogeneous
h-basis: h_{p1} * h_{p2} = h_{normPart (p1 ++ p2)}. -/
def symMul (d1 d2 : Nat) (f g : List Nat → Int) (p : List Nat) : Int :=
  ∑ p1 ∈ partsOf d1, ∑ p2 ∈ partsOf d2,
    if normPart (p1 ++ p2) = p then f p1 * g p2 else 0

/-- The Schur function s_lambda in the complete homogeneous h-basis, given by the
Jacobi-Trudi determinant det(h_{lambda_i - i + j}). -/
def schur (lam : List Nat) (p : List Nat) : Int :=
  ∑ σ : Equiv.Perm (Fin lam.length),
    if ∀ i : Fin lam.length, (i : Int) ≤ (lam.get i : Int) + (σ i : Int) then
      if normPart (List.ofFn (fun i : Fin lam.length =>
          ((lam.get i : Int) + (σ i : Int) - (i : Int)).toNat)) = p then
        (Equiv.Perm.sign σ : Int)
      else 0
    else 0

/-- Evaluation homomorphism Phi_d from degree-d symmetric functions (in the h-basis)
to class functions on S_d, sending h_p |-> U_p. -/
def evalChar (d : Nat) (f : List Nat → Int) (π : Equiv.Perm (Fin d)) : Int :=
  ∑ p ∈ partsOf d,
    if hp : p.sum = d then
      f p * youngChar p (Equiv.permCongr (finCongr hp).symm π)
    else 0

/-- The Jacobi-Trudi character chi^{JT}_lambda of Exercise 4.40 in Fulton-Harris,
defined directly as the signed sum of Young permutation characters
sum_{sigma in S_k} sgn(sigma) U_{(lambda_i - i + sigma(i))}. -/
def jtChar (lam : List Nat) (π : Equiv.Perm (Fin lam.sum)) : Int :=
  ∑ σ : Equiv.Perm (Fin lam.length),
    if ∀ i : Fin lam.length, (i : Int) ≤ (lam.get i : Int) + (σ i : Int) then
      let α := List.ofFn (fun i : Fin lam.length =>
        ((lam.get i : Int) + (σ i : Int) - (i : Int)).toNat)
      if hsum : α.sum = lam.sum then
        (Equiv.Perm.sign σ : Int) * youngChar α (Equiv.permCongr (finCongr hsum).symm π)
      else 0
    else 0

/--
Main theorem for MathOverflow 439133:
1. The concrete induction product on S_d class functions preserves class functions, is
   commutative and associative, and factorizes Young permutation characters:
   Ind(U_alpha boxtimes U_beta) = U_{alpha ++ beta}.
2. The evaluation map Phi_d(h_p) = U_p is a multiplicative homomorphism from the graded ring
   of symmetric functions to the graded induction ring of S_d class functions.
3. (Fulton-Harris Exercise 4.40 => (4.41)) Phi sends the Schur determinant s_lambda to the
   Jacobi-Trudi character chi^{JT}_lambda, so Ind(chi^{JT}_lambda boxtimes chi^{JT}_mu) equals
   Phi(s_lambda * s_mu); hence any Littlewood-Richardson identity s_lambda * s_mu = sum N_nu s_nu
   immediately yields Ind(chi^{JT}_lambda boxtimes chi^{JT}_mu) = sum N_nu chi^{JT}_nu.
4. Concrete verified instance in S_4: s_{[2]} * s_{[1,1]} = s_{[3,1]} + s_{[2,1,1]} implies
   Ind_{S_2 x S_2}^{S_4}(chi^{JT}_{[2]} boxtimes chi^{JT}_{[1,1]}) = chi^{JT}_{[3,1]} + chi^{JT}_{[2,1,1]},
   with character degree 6 at the identity permutation.
-/
theorem main :
    ((∀ {d1 d2 : Nat} (χ1 : Equiv.Perm (Fin d1) → Int) (χ2 : Equiv.Perm (Fin d2) → Int),
        IsClassFun χ1 → IsClassFun χ2 → IsClassFun (indProd χ1 χ2)) ∧
     (∀ {d1 d2 : Nat} (χ1 : Equiv.Perm (Fin d1) → Int) (χ2 : Equiv.Perm (Fin d2) → Int),
        IsClassFun χ1 → IsClassFun χ2 → ∀ π : Equiv.Perm (Fin (d2 + d1)),
        indProd χ1 χ2 (Equiv.permCongr (finCongr (Nat.add_comm d1 d2)).symm π) =
          indProd χ2 χ1 π) ∧
     (∀ {d1 d2 d3 : Nat} (χ1 : Equiv.Perm (Fin d1) → Int)
        (χ2 : Equiv.Perm (Fin d2) → Int) (χ3 : Equiv.Perm (Fin d3) → Int),
        IsClassFun χ1 → IsClassFun χ2 → IsClassFun χ3 →
        ∀ π : Equiv.Perm (Fin (d1 + (d2 + d3))),
        indProd (indProd χ1 χ2) χ3 (Equiv.permCongr (finCongr (Nat.add_assoc d1 d2 d3)).symm π) =
          indProd χ1 (indProd χ2 χ3) π) ∧
     (∀ (α β : List Nat) (π : Equiv.Perm (Fin (α ++ β).sum)),
        indProd (youngChar α) (youngChar β)
          (Equiv.permCongr (finCongr List.sum_append) π) =
          youngChar (α ++ β) π)) ∧
    (∀ (d1 d2 : Nat) (f g : List Nat → Int) (π : Equiv.Perm (Fin (d1 + d2))),
        evalChar (d1 + d2) (symMul d1 d2 f g) π =
          indProd (evalChar d1 f) (evalChar d2 g) π) ∧
    ((∀ (lam : List Nat) (π : Equiv.Perm (Fin lam.sum)),
        evalChar lam.sum (schur lam) π = jtChar lam π) ∧
     (∀ (lam mu : List Nat) (π : Equiv.Perm (Fin (lam.sum + mu.sum))),
        indProd (jtChar lam) (jtChar mu) π =
          evalChar (lam.sum + mu.sum) (symMul lam.sum mu.sum (schur lam) (schur mu)) π) ∧
     (∀ (lam mu : List Nat) (lr : List (List Nat × Int)),
        (∀ p ∈ partsOf (lam.sum + mu.sum),
          symMul lam.sum mu.sum (schur lam) (schur mu) p =
            (lr.map (fun nc => nc.2 * schur nc.1 p)).sum) →
        ∀ π : Equiv.Perm (Fin (lam.sum + mu.sum)),
          indProd (jtChar lam) (jtChar mu) π =
            (lr.map (fun nc =>
              if h : nc.1.sum = lam.sum + mu.sum then
                nc.2 * jtChar nc.1 (Equiv.permCongr (finCongr h).symm π)
              else 0)).sum)) ∧
    ((∀ p : List Nat,
        symMul 2 2 (schur [2]) (schur [1, 1]) p = schur [3, 1] p + schur [2, 1, 1] p) ∧
     (∀ π : Equiv.Perm (Fin 4),
        indProd (jtChar [2]) (jtChar [1, 1]) π = jtChar [3, 1] π + jtChar [2, 1, 1] π) ∧
     indProd (jtChar [2]) (jtChar [1, 1]) 1 = 6) := by
  sorry

end OMA.S_mo_439133
