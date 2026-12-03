import OMAReductions.R_arxiv_2009_03418_R1_H2_R2_H1_R1
import Mathlib

/-!
Proof of hypothesis H1 of reduction arxiv-2009.03418.R1.H2.R2.H1.R1.

The mathematical development below is the Lean formalization by OpenAI
(github.com/openai/math, directory lean/OAI/Combinatorics/CompleteCrossing and its
dependencies in lean/OAI/Combinatorics/Crossing), released under the Apache License 2.0.
It is ported here with small edits (lemma renames, helper lemmas) and concatenated into
one file. The final theorem is glue code connecting the OpenAI endpoint to the step.
-/

namespace OAI

theorem Z203 {α : Sort _} {c : Prop} {_ : Decidable c} {a b : α} (h : c) :
    (if c then a else b) = a := if_pos h

theorem Z137 {α : Sort _} {c : Prop} {_ : Decidable c} {a b : α} (h : ¬c) :
    (if c then a else b) = b := if_neg h

theorem Z138 {α : Sort _} {c : Prop} {_ : Decidable c} {a : c → α} {b : ¬c → α} (h : c) :
    (if hc : c then a hc else b hc) = a h := dif_pos h

end OAI

namespace OAI

/-! Symmetric double and quadruple sums over unordered pairs. -/

section

noncomputable section
open scoped BigOperators Classical
namespace Paper170

def Z23 {α : Type*} [Fintype α] [LinearOrder α] (f : α → α → ℝ) : ℝ :=
  ∑ i, ∑ p, if i < p then f i p else 0

theorem Z228 {α : Type*} [Fintype α] [LinearOrder α]
    (r : ℝ) (f : α → α → ℝ) :
    Z23 (fun i p => r * f i p) = r * Z23 f := by
  simp only [Z23, Finset.mul_sum, mul_ite, mul_zero]

theorem Z144 {α : Type*} [Fintype α] [LinearOrder α]
    (f : α → α → ℝ) (hsym : ∀ i p, f p i = f i p) (hdiag : ∀ i, f i i = 0) :
    (∑ i, ∑ p, f i p) = 2 * Z23 f := by
  have hpoint (i p : α) : f i p =
      (if i < p then f i p else 0) + (if p < i then f i p else 0) := by
    rcases lt_trichotomy i p with h | rfl | h
    · simp [h, not_lt_of_ge h.le]
    · simp [hdiag]
    · simp [h, not_lt_of_ge h.le]
  have hsum : (∑ i, ∑ p, f i p) =
      Z23 f + ∑ i, ∑ p, if p < i then f i p else 0 := by
    calc
      _ = ∑ i, ∑ p, ((if i < p then f i p else 0) +
          (if p < i then f i p else 0)) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro p _
        exact hpoint i p
      _ = _ := by simp only [Z23, Finset.sum_add_distrib]
  rw [hsum, Finset.sum_comm]
  have he : (∑ p, ∑ i, if p < i then f i p else 0) = Z23 f := by
    unfold Z23
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro i _
    rw [hsym]
  rw [he]
  ring

theorem Z218 {α : Type*} [Fintype α] [LinearOrder α]
    (f : α → α → α → α → ℝ)
    (hfirst : ∀ i p k q, f p i k q = f i p k q)
    (hsecond : ∀ i p k q, f i p q k = f i p k q)
    (hdiag₁ : ∀ i k q, f i i k q = 0) (hdiag₂ : ∀ i p k, f i p k k = 0) :
    (∑ i, ∑ p, ∑ k, ∑ q, f i p k q) =
      4 * Z23 (fun i p => Z23 (f i p)) := by
  have hs (i p : α) : (∑ k, ∑ q, f p i k q) = ∑ k, ∑ q, f i p k q := by
    simp only [hfirst]
  have hd (i : α) : (∑ k, ∑ q, f i i k q) = 0 := by simp [hdiag₁]
  rw [Z144 _ hs hd]
  have he : (fun i p => ∑ k, ∑ q, f i p k q) =
      (fun i p => 2 * Z23 (f i p)) := by
    funext i p
    exact Z144 _ (hsecond i p) (hdiag₂ i p)
  rw [he, Z228]
  ring

end Paper170

end
end

end OAI

namespace OAI

noncomputable section
namespace Zarankiewicz
open Polynomial
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def Z46 (node : ι → ℝ) : ℝ[X] := ∏ i, (X-C (node i))

def Z1 (node : ι → ℝ) (i : ι) : ℝ :=
  (Z46 node).derivative.eval (node i)

theorem Z89 (node : ι → ℝ) (i : ι) :
    Z1 node i = ∏ j ∈ Finset.univ.erase i, (node i-node j) := by
  unfold Z1 Z46
  change (Lagrange.nodal Finset.univ node).derivative.eval (node i) = _
  rw [Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ i), Lagrange.eval_nodal]

theorem Z56 (node : ι → ℝ) (hn : Function.Injective node) (i : ι) :
    Z1 node i ≠ 0 := by
  rw [Z89]
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  apply sub_ne_zero.mpr
  intro hij
  exact (Finset.mem_erase.mp hj).1 (hn hij).symm

theorem Z181 (node : ι → ℝ) (hn : Function.Injective node)
    (P : ℝ[X]) (hP : P.degree < (Fintype.card ι - 1 : ℕ)) :
    (∑ i, P.eval (node i) / Z1 node i) = 0 := by
  by_cases hcard : Fintype.card ι = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard
    simp
  have hp' : P.degree < (Finset.univ : Finset ι).card :=
    hP.trans_le (by exact_mod_cast Nat.sub_le (Fintype.card ι) 1)
  have he := Lagrange.coeff_eq_sum (s := Finset.univ) (v := node) hn.injOn hp'
  rw [Finset.card_univ, coeff_eq_zero_of_degree_lt hP] at he
  simpa only [Finset.card_univ, Z89] using he.symm

theorem Z98 (node : ι → ℝ) (hn : Function.Injective node)
    (k : ℕ) (hk : k+1 < Fintype.card ι) :
    (∑ i, node i ^ k / Z1 node i) = 0 := by
  have hdeg : (X^k : ℝ[X]).degree < (Fintype.card ι - 1 : ℕ) := by
    rw [degree_X_pow]
    exact_mod_cast (show k < Fintype.card ι-1 by omega)
  simpa only [eval_pow, eval_X] using Z181 node hn (X^k) hdeg

end Zarankiewicz

end

end OAI

namespace OAI

/-! Polynomial spaces, interpolation weights, crossing tensors, and support evaluation. -/

section

/-! Polynomial spaces and crossing tensors for complete graphs.

These definitions contain no mathematical theorem assumptions. -/

open scoped BigOperators Classical

noncomputable section

namespace Paper170

abbrev Poly2 := MvPolynomial (Fin 2) ℝ
abbrev Poly4 := MvPolynomial (Fin 4) ℝ

def Z5 {ι : Type*} [Fintype ι] (node : ι → ℝ) (i : ι) : ℝ :=
  (Zarankiewicz.Z1 node i)⁻¹

def Z37 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (node : ι → ℝ) (i : ι) : Polynomial ℝ :=
  ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (node j))

def Z18 (a b : ℕ) : Submodule ℝ Poly2 :=
  MvPolynomial.degreesLE ℝ (Fin 2)
    (Multiset.replicate a 0 + Multiset.replicate b 1)

def box4 (d : ℕ) : Submodule ℝ Poly4 :=
  MvPolynomial.degreesLE ℝ (Fin 4) (d • (Finset.univ : Finset (Fin 4)).val)

def Z13 : Poly4 →ₗ[ℝ] Poly4 :=
  (MvPolynomial.rename (Equiv.swap (0 : Fin 4) 1)).toLinearMap

def Z17 : Poly4 →ₗ[ℝ] Poly4 :=
  (MvPolynomial.rename (Equiv.swap (2 : Fin 4) 3)).toLinearMap

def Z0 (s : ℕ) : Submodule ℝ Poly4 :=
  box4 (s - 2) ⊓ LinearMap.ker (Z13 - LinearMap.id) ⊓
    LinearMap.ker (Z17 - LinearMap.id)

def Z14 (u v : ℝ) : Poly2 →ₗ[ℝ] ℝ :=
  (MvPolynomial.aeval ![u, v]).toLinearMap

def Z7 (x u y v : ℝ) : Poly4 →ₗ[ℝ] ℝ :=
  (MvPolynomial.aeval ![x, u, y, v]).toLinearMap

/-- The manuscript's one-based L_s, translated to zero-based Fin indices. -/
def Z32 (s : ℕ) : Finset (Fin (2 * s) × Fin (2 * s)) :=
  Finset.univ.filter fun pq =>
    (pq.1.val < s ∧ pq.2 < pq.1) ∨ (s ≤ pq.1.val ∧ pq.1 < pq.2)

abbrev Z11 (s : ℕ) := ↥(Z32 s)

def Z61 (s a b : ℕ) (node : Fin (2 * s) → ℝ) :
    Z18 a b →ₗ[ℝ] (Z11 s → ℝ) :=
  LinearMap.pi fun pq =>
    (Z14 (node pq.val.1) (node pq.val.2)).comp (Z18 a b).subtype

def Z38 {ι : Type*} (order : LinearOrder ι) (p q : ι) : ℝ :=
  letI := order
  if p < q then 1 / 2 else if q < p then -(1 / 2) else 0

def Z15 {ι : Type*} [Fintype ι]
    (node : ι → ℝ) (K : ι → ι → ℝ) (A B : Poly2) : ℝ :=
  ∑ p, ∑ q, K p q * (node p - node q) /
    (Zarankiewicz.Z1 node p * Zarankiewicz.Z1 node q) *
    Z14 (node p) (node q) A * Z14 (node p) (node q) B

def Z21 {ι : Type*} [Fintype ι]
    (node : ι → ℝ) (order : LinearOrder ι) (A B : Poly2) : ℝ :=
  Z15 node (Z38 order) A B

abbrev Z2 (n : ℕ) := Fin n → Fin n → Fin n → Fin n → ℝ

def Z116 {n : ℕ} (z : Fin n → Fin n → ℝ) (v : Fin n) : ℝ :=
  (∑ i, z i v) - ∑ p, z v p

def Z182 {n : ℕ} (J : Z2 n)
    (z z' : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ p, ∑ k, ∑ q, J i p k q * z i p * z' k q

def Z24 {n : ℕ} (node : Fin n → ℝ) (J : Z2 n)
    (H : Poly4) : ℝ :=
  ∑ i, ∑ p, ∑ k, ∑ q, J i p k q * Z5 node i * Z5 node p *
    Z5 node k * Z5 node q * Z7 (node i) (node p) (node k) (node q) H

/-- Canonical orientation within each edge; the two edges remain ordered. -/
def Z50 {n : ℕ} (J : Z2 n) :
    Finset ((Fin n × Fin n) × (Fin n × Fin n)) :=
  Finset.univ.filter fun a =>
    a.1.1 < a.1.2 ∧ a.2.1 < a.2.2 ∧
    a.1.1 ≠ a.2.1 ∧ a.1.1 ≠ a.2.2 ∧
    a.1.2 ≠ a.2.1 ∧ a.1.2 ≠ a.2.2 ∧
    J a.1.1 a.1.2 a.2.1 a.2.2 ≠ 0

abbrev Z48 {n : ℕ} (J : Z2 n) := ↥(Z50 J)

def Z4 {n : ℕ} (s : ℕ) (node : Fin n → ℝ) (J : Z2 n) :
    Z0 s →ₗ[ℝ] (Z48 J → ℝ) :=
  LinearMap.pi fun a => (Z7 (node a.val.1.1) (node a.val.1.2)
    (node a.val.2.1) (node a.val.2.2)).comp (Z0 s).subtype

/-- C=(x-y)(x-v)(u-y)(u-v), with coordinates x,u,y,v. -/
def Z6 : Poly4 :=
  (MvPolynomial.X 0 - MvPolynomial.X 2) *
  (MvPolynomial.X 0 - MvPolynomial.X 3) *
  (MvPolynomial.X 1 - MvPolynomial.X 2) *
  (MvPolynomial.X 1 - MvPolynomial.X 3)

/-- The complete six-difference product in the source's stated order. -/
def Z34 : Poly4 :=
  (MvPolynomial.X 0 - MvPolynomial.X 1) *
  (MvPolynomial.X 2 - MvPolynomial.X 3) * Z6

/-- Substitute x=y=t, leaving u,v as the two variables. -/
def Z8 (t : ℝ) : Poly4 →ₐ[ℝ] Poly2 :=
  MvPolynomial.aeval ![MvPolynomial.C t, MvPolynomial.X 0,
    MvPolynomial.C t, MvPolynomial.X 1]

/-- Substitute y=x, leaving x,u,v as three variables. -/
def Z16 : Poly4 →ₐ[ℝ] MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1,
    MvPolynomial.X 0, MvPolynomial.X 2]

def Z91 {n : ℕ} (node : Fin n → ℝ) (J : Z2 n)
    (a : Z48 J) : ℝ :=
  J a.val.1.1 a.val.1.2 a.val.2.1 a.val.2.2 *
    Z5 node a.val.1.1 * Z5 node a.val.1.2 *
    Z5 node a.val.2.1 * Z5 node a.val.2.2 *
    Z7 (node a.val.1.1) (node a.val.1.2) (node a.val.2.1) (node a.val.2.2)
      Z34

def Z44 {n : ℕ} (node : Fin n → ℝ) (J : Z2 n) :
    LinearMap.BilinForm ℝ (Z48 J → ℝ) :=
  Matrix.toBilin' (Matrix.diagonal (Z91 node J))

def Z70 {n : ℕ} (node : Fin n → ℝ) (a b : ℕ) (i p : Fin n) : ℝ :=
  Z5 node i * Z5 node p * node i ^ a * node p ^ b

def Z25 : Fin 4 → Poly4 :=
  ![MvPolynomial.X 0 - MvPolynomial.X 2,
    MvPolynomial.X 0 - MvPolynomial.X 3,
    MvPolynomial.X 1 - MvPolynomial.X 2,
    MvPolynomial.X 1 - MvPolynomial.X 3]

def Z74 (i : Fin 4) (U : Polynomial ℝ) : Poly4 :=
  Polynomial.aeval (MvPolynomial.X i) U

def Z90 (i j : Fin 4) (B : Poly2) : Poly4 :=
  MvPolynomial.aeval ![MvPolynomial.X i, MvPolynomial.X j] B

def Z12 (P : Poly4) (U V : Polynomial ℝ) (B : Poly2) : Poly4 :=
  P * (MvPolynomial.X 1 - MvPolynomial.X 3) *
    (MvPolynomial.X 1 - MvPolynomial.X 2) * (MvPolynomial.X 3 - MvPolynomial.X 0) *
    Z74 0 U * Z74 2 V * Z90 1 3 B

end Paper170

end
end

end OAI

namespace OAI

noncomputable section
namespace Zarankiewicz
open PolynomialModule
variable {W : Type*} [AddCommGroup W] [Module ℝ W]

def Z33 (k : ℕ) (p : PolynomialModule ℝ W) : Prop :=
  ∀ n, k ≤ n → p.coeff n = 0

theorem Z139 (k : ℕ) : Z33 k (0 : PolynomialModule ℝ W) := by
  intro n hn
  simp

theorem Z240 {k l : ℕ} {p : PolynomialModule ℝ W}
    (hp : Z33 k p) (hkl : k ≤ l) : Z33 l p :=
  fun n hn => hp n (hkl.trans hn)

theorem Z204 {k : ℕ} {p q : PolynomialModule ℝ W}
    (hp : Z33 k p) (hq : Z33 k q) : Z33 k (p + q) := by
  intro n hn
  simp [hp n hn, hq n hn]

theorem Z231 {k : ℕ} {p q : PolynomialModule ℝ W}
    (hp : Z33 k p) (hq : Z33 k q) : Z33 k (p - q) := by
  intro n hn
  change p.coeff n - q.coeff n = 0
  rw [hp n hn, hq n hn, sub_self]

theorem Z234 {k n : ℕ} (hn : n < k) (w : W) :
    Z33 k (single ℝ n w) := by
  intro j hj
  simp [show n ≠ j by omega]

theorem Z110 (p : PolynomialModule ℝ W) : Z33 0 p ↔ p = 0 := by
  constructor
  · intro h
    ext n
    exact h n (Nat.zero_le n)
  · rintro rfl
    exact Z139 0

def Z36 (t : ℝ) (p : PolynomialModule ℝ W) : PolynomialModule ℝ W :=
  (Polynomial.X - Polynomial.C t) • p

theorem Z219 (t : ℝ) (p : PolynomialModule ℝ W) :
    (Z36 t p).coeff 0 = -t • p.coeff 0 := by
  unfold Z36
  rw [sub_smul]
  change (((Polynomial.X : Polynomial ℝ) • p).coeff 0 -
    (Polynomial.C t • p).coeff 0) = _
  simp [← Polynomial.monomial_one_one_eq_X, ← Polynomial.monomial_zero_left]

theorem Z51 (t : ℝ) (p : PolynomialModule ℝ W) (n : ℕ) :
    (Z36 t p).coeff (n+1) = p.coeff n - t • p.coeff (n+1) := by
  unfold Z36
  rw [sub_smul]
  change (((Polynomial.X : Polynomial ℝ) • p).coeff (n+1) -
    (Polynomial.C t • p).coeff (n+1)) = _
  simp [← Polynomial.monomial_one_one_eq_X, ← Polynomial.monomial_zero_left]

theorem Z183 (t u : ℝ) (p : PolynomialModule ℝ W) :
    eval u (Z36 t p) = (u-t) • eval u p := by
  simp [Z36]

theorem Z194 {k : ℕ} {p : PolynomialModule ℝ W}
    (t : ℝ) (hp : Z33 k p) : Z33 (k+1) (Z36 t p) := by
  intro n hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  rw [Z51, hp j (by omega), hp (j+1) (by omega)]
  simp

theorem Z145 {p : PolynomialModule ℝ W} (hp : Z33 1 p) :
    p = single ℝ 0 (p.coeff 0) := by
  ext n
  cases n with
  | zero => simp
  | succ n => simp [hp (n+1) (by omega)]

theorem Z71 (t : ℝ) (k : ℕ) (p : PolynomialModule ℝ W)
    (hp : Z33 (k+1) p) (he : eval t p = 0) :
    ∃ q, Z33 k q ∧ Z36 t q = p := by
  induction k generalizing p with
  | zero =>
    have hc := Z145 hp
    have hz : p.coeff 0 = 0 := by
      rw [hc] at he
      simpa only [eval_single, pow_zero, one_smul] using he
    refine ⟨0, Z139 0, ?_⟩
    have hp0 : p = 0 := hc.trans (by rw [hz, single_zero])
    simp [Z36, hp0]
  | succ k ih =>
    let q₀ := single ℝ k (p.coeff (k+1))
    have hq₀ : Z33 (k+1) q₀ := Z234 (by omega) _
    let r := p - Z36 t q₀
    have hr : Z33 (k+1) r := by
      intro n hn
      rcases eq_or_lt_of_le hn with rfl | hn'
      · change p.coeff (k+1) - (Z36 t q₀).coeff (k+1) = 0
        rw [Z51]
        simp [q₀]
      · exact Z231 hp (Z194 t hq₀) n (by omega)
    have er : eval t r = 0 := by simp [r, Z183, he]
    obtain ⟨q, hq, eq⟩ := ih r hr er
    refine ⟨q + q₀, Z204 (Z240 hq (by omega)) hq₀, ?_⟩
    change (Polynomial.X - Polynomial.C t) • (q + q₀) = p
    rw [smul_add]
    change Z36 t q + Z36 t q₀ = p
    rw [eq]
    exact sub_add_cancel p _

theorem Z75 (t : ℝ) (k : ℕ) (p : PolynomialModule ℝ W)
    (hp : Z33 k p) (he : Z36 t p = 0) : p = 0 := by
  induction k with
  | zero => exact (Z110 p).mp hp
  | succ k ih =>
    have hc : p.coeff k = 0 := by
      have hh := congrArg (fun q : PolynomialModule ℝ W => q.coeff (k+1)) he
      rw [Z51, hp (k+1) (by omega)] at hh
      simpa using hh
    apply ih
    intro n hn
    rcases eq_or_lt_of_le hn with rfl | hn'
    · exact hc
    · exact hp n (by omega)

variable {ι : Type*}

def Z232 (U : ι → Submodule ℝ W) (node : ι → ℝ) (Z : Submodule ℝ W)
    (k : ℕ) : Submodule ℝ (PolynomialModule ℝ Z) where
  carrier := {p | Z33 k p ∧ ∀ i, Z.subtype (eval (node i) p) ∈ U i}
  zero_mem' := ⟨Z139 k, by simp⟩
  add_mem' := by
    intro p q hp hq
    refine ⟨Z204 hp.1 hq.1, ?_⟩
    intro i
    simpa using (U i).add_mem (hp.2 i) (hq.2 i)
  smul_mem' := by
    intro c p hp
    refine ⟨?_, ?_⟩
    · intro n hn
      change c • p.coeff n = 0
      rw [hp.1 n hn, smul_zero]
    · intro i
      simpa using (U i).smul_mem c (hp.2 i)

variable (U : ι → Submodule ℝ W) (node : ι → ℝ) (Z : Submodule ℝ W)

def Z92 (k : ℕ) : Z232 U node Z k →ₗ[ℝ] (Fin k → Z) where
  toFun p n := p.val.coeff n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem Z97 (k : ℕ) :
    Function.Injective (Z92 U node Z k) := by
  intro p q he
  apply Subtype.ext
  apply PolynomialModule.ext
  apply Finsupp.ext
  intro n
  by_cases hn : n < k
  · exact congrFun he ⟨n, hn⟩
  · rw [p.property.1 n (by omega), q.property.1 n (by omega)]

instance constrained_finiteDimensional [FiniteDimensional ℝ W] (k : ℕ) :
    FiniteDimensional ℝ (Z232 U node Z k) :=
  FiniteDimensional.of_injective (Z92 U node Z k)
    (Z97 U node Z k)

end Zarankiewicz

end

end OAI

namespace OAI

noncomputable section
namespace Zarankiewicz
open PolynomialModule
open scoped BigOperators
variable {W : Type*} [AddCommGroup W] [Module ℝ W]
variable {ι : Type*}

theorem Z196 (node : ι → ℝ) (hn : Function.Injective node)
    (s : Finset ι) (p : PolynomialModule ℝ W) (hp : Z33 s.card p)
    (he : ∀ i ∈ s, eval (node i) p = 0) : p = 0 := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty => exact (Z110 p).mp hp
  | @insert a s ha ih =>
    have hp' : Z33 (s.card+1) p := by simpa [Finset.card_insert_of_notMem ha] using hp
    obtain ⟨q, hq, eq⟩ := Z71 (node a) s.card p hp'
      (he a (Finset.mem_insert_self a s))
    have hqe : ∀ i ∈ s, eval (node i) q = 0 := by
      intro i hi
      have h := he i (Finset.mem_insert_of_mem hi)
      rw [← eq, Z183] at h
      have hia : node i - node a ≠ 0 := sub_ne_zero.mpr (fun e => ha (hn e ▸ hi))
      exact (smul_eq_zero.mp h).resolve_left hia
    have hq0 := ih q hq hqe
    rw [← eq, hq0]
    simp [Z36]

variable [Fintype ι]
variable (U : ι → Submodule ℝ W) (node : ι → ℝ) (Z : Submodule ℝ W)

end Zarankiewicz

end

end OAI

namespace OAI

noncomputable section
namespace Zarankiewicz
open PolynomialModule

abbrev Z53 := PolynomialModule ℝ (PolynomialModule ℝ ℝ)

def Z84 (p : Z53) (a b : ℕ) : ℝ := (p.coeff a).coeff b

def Z88 (u v : ℝ) : Z53 →ₗ[ℝ] ℝ := (eval v).comp (eval u)

def Z47 (r s : ℕ) (p : Z53) : Prop :=
  Z33 r p ∧ ∀ a, Z33 s (p.coeff a)

def Z85 : Z53 ≃ₗ[ℝ] (ℕ × ℕ →₀ ℝ) :=
  ((coeffLinearEquiv ℝ ℝ).trans
    (Finsupp.mapRange.linearEquiv (coeffLinearEquiv ℝ ℝ))).trans
    (Finsupp.curryLinearEquiv ℝ).symm

theorem Z195 (p : Z53) (a b : ℕ) : Z85 p (a,b) = Z84 p a b := rfl

def Z62 : Z53 ≃ₗ[ℝ] Z53 :=
  (Z85.trans (Finsupp.mapDomain.linearEquiv ℝ ℝ (Equiv.prodComm ℕ ℕ))).trans
    Z85.symm

theorem Z99 (p : Z53) (a b : ℕ) : Z84 (Z62 p) a b = Z84 p b a := by
  rw [← Z195]
  change Z85 (Z85.symm _) (a,b) = _
  rw [LinearEquiv.apply_symm_apply]
  exact Finsupp.mapDomain_equiv_apply (Z85 p) (a,b)

theorem Z242 {p q : Z53} (h : ∀ a b, Z84 p a b = Z84 q a b) : p = q := by
  apply PolynomialModule.ext
  apply Finsupp.ext
  intro a
  apply PolynomialModule.ext
  apply Finsupp.ext
  exact h a

theorem Z237 (p : Z53) : Z62 (Z62 p) = p := by
  apply Z242
  intro a b
  rw [Z99, Z99]

theorem Z238 (a b : ℕ) (c : ℝ) :
    Z62 (single ℝ a (single ℝ b c)) = single ℝ b (single ℝ a c) := by
  apply Z242
  intro i j
  rw [Z99]
  simp [Z84, Finsupp.single_apply]
  split_ifs <;> simp_all

theorem Z205 (p : Z53) (u v : ℝ) : Z88 u v (Z62 p) = Z88 v u p := by
  induction p using PolynomialModule.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | single a q =>
    induction q using PolynomialModule.induction_linear with
    | zero => simp
    | add p q hp hq => simp only [single_add, map_add, hp, hq]
    | single b c =>
      rw [Z238]
      simp [Z88, eval_single, smul_eq_mul]
      ring

theorem Z76 {r s : ℕ} {p : Z53} (hp : Z47 r s p) :
    Z47 s r (Z62 p) := by
  constructor
  · intro a ha
    apply PolynomialModule.ext
    apply Finsupp.ext
    intro b
    change Z84 (Z62 p) a b = 0
    rw [Z99]
    exact hp.2 b a ha
  · intro a b hb
    change Z84 (Z62 p) a b = 0
    rw [Z99]
    simp [Z84, hp.1 b hb]

def Z86 (k : ℕ) : Submodule ℝ (PolynomialModule ℝ ℝ) where
  carrier := {p | Z33 k p}
  zero_mem' := Z139 k
  add_mem' := Z204
  smul_mem' := by
    intro c p hp n hn
    change c • p.coeff n = 0
    rw [hp n hn, smul_zero]

theorem Z170 {W : Type*} [AddCommGroup W] [Module ℝ W]
    (Z : Submodule ℝ W) (t : ℝ) (k : ℕ) (q : PolynomialModule ℝ W)
    (hq : Z33 k q) (hc : ∀ n, (Z36 t q).coeff n ∈ Z) :
    ∀ n, q.coeff n ∈ Z := by
  have aux : ∀ d n, k-n = d → q.coeff n ∈ Z := by
    intro d
    induction d with
    | zero =>
      intro n hn
      rw [hq n (by omega)]
      exact Z.zero_mem
    | succ d ih =>
      intro n hn
      have hh := Z.add_mem (hc (n+1)) (Z.smul_mem t (ih (n+1) (by omega)))
      simpa only [Z51, sub_add_cancel] using hh
  intro n
  exact aux (k-n) n rfl

theorem Z217 (r s : ℕ) (p : Z53) (hp : Z47 (r+1) s p)
    (t : ℝ) (hz : eval t p = 0) :
    ∃ q : Z53, Z47 r s q ∧ Z36 t q = p := by
  obtain ⟨q, hq, he⟩ := Z71 t r p hp.1 hz
  refine ⟨q, ⟨hq, ?_⟩, he⟩
  apply Z170 (Z86 s) t r q hq
  intro n
  rw [he]
  exact hp.2 n

theorem Z57 (t u v : ℝ) (p : Z53) :
    Z88 u v (Z36 t p) = (u-t) * Z88 u v p := by
  change eval v (eval u (Z36 t p)) = _
  rw [Z183, _root_.map_smul]
  rfl

theorem Z146 {r s : ℕ} {p : Z53} (hp : Z47 r s p) (u : ℝ) :
    Z33 s (eval u p) := by
  change eval u p ∈ Z86 s
  change p.coeff.sum (fun a c => u^a • c) ∈ Z86 s
  apply Submodule.sum_mem
  intro a ha
  exact (Z86 s).smul_mem (u^a) (hp.2 a)

end Zarankiewicz

end

end OAI

namespace OAI

namespace Zarankiewicz
open Finset

def Z159 (s : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 (s+1)) ×ˢ (Icc 1 (s+1))).filter (fun z => z.2 < z.1)

def Z160 (s : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc (s+2) (2*s+1)) ×ˢ (Icc (s+2) (2*s+1))).filter (fun z => z.1 < z.2)

def Z93 (s : ℕ) : Finset (ℕ × ℕ) := Z159 s ∪ Z160 s

theorem Z223 (s p q : ℕ) :
    (p,q) ∈ Z159 s ↔ 1 ≤ q ∧ q < p ∧ p ≤ s+1 := by
  simp only [Z159, mem_filter, mem_product, mem_Icc]
  omega

theorem Z224 (s p q : ℕ) :
    (p,q) ∈ Z160 s ↔ s+1 < p ∧ p < q ∧ q ≤ 2*s+1 := by
  simp only [Z160, mem_filter, mem_product, mem_Icc]
  omega

theorem Z54 (s p q : ℕ) :
    (p,q) ∈ Z93 s ↔
      (1 ≤ q ∧ q < p ∧ p ≤ s+1) ∨ (s+1 < p ∧ p < q ∧ q ≤ 2*s+1) := by
  rw [Z93, mem_union, Z223, Z224]

def Z10 (s k : ℕ) : ℕ := if k ≤ s then s+1+k else k-s+1

theorem Z126 (s : ℕ) :
    Set.InjOn (Z10 s) (Set.Icc 1 (2*s-1)) := by
  intro p hp q hq he
  simp only [Set.mem_Icc] at hp hq
  unfold Z10 at he
  split_ifs at he <;> omega

theorem Z197 (s k : ℕ) (hk : k ∈ Icc 1 (2*s-1)) :
    Z10 s k ∈ Icc 1 (2*s+1) ∧
      Z10 s k ≠ s+1 ∧ Z10 s k ≠ 1 := by
  simp only [mem_Icc] at hk ⊢
  unfold Z10
  split_ifs <;> omega

theorem Z211 (s : ℕ) (hs : 1 ≤ s) (p q : ℕ)
    (hpq : (p,q) ∈ Z93 (s-1)) :
    (Z10 s q, Z10 s p) ∈ Z93 s ∧
      Z10 s q ≠ s+1 ∧ Z10 s p ≠ 1 := by
  rw [Z54] at hpq ⊢
  unfold Z10
  split_ifs <;> omega

end Zarankiewicz

end OAI

namespace OAI

noncomputable section
namespace Zarankiewicz
open PolynomialModule
open Finset

theorem Z100 {W : Type*} [AddCommGroup W] [Module ℝ W]
    (node : ℕ → ℝ) (S : Finset ℕ) (hn : Set.InjOn node (S : Set ℕ))
    (p : PolynomialModule ℝ W) (hp : Z33 S.card p)
    (he : ∀ i ∈ S, eval (node i) p = 0) : p = 0 := by
  let x : S → ℝ := fun i => node i.val
  have hx : Function.Injective x := by
    intro i j hij
    exact Subtype.ext (hn i.property j.property hij)
  apply Z196 x hx Finset.univ p
  · simpa using hp
  · intro i hi
    exact he i.val i.property

theorem Z184 (s : ℕ) (node : ℕ → ℝ)
    (hn : Set.InjOn node (Set.Icc 1 (2*s+1))) (p : Z53)
    (hp : Z47 s s p)
    (hv : ∀ a b, (a,b) ∈ Z93 s → Z88 (node a) (node b) p = 0) : p = 0 := by
  induction s generalizing node p with
  | zero => exact (Z110 p).mp hp.1
  | succ k ih =>
    have node_ne : ∀ a b, a ∈ Icc 1 (2*(k+1)+1) → b ∈ Icc 1 (2*(k+1)+1) →
        a ≠ b → node a ≠ node b := by
      intro a b ha hb hab he
      exact hab (hn (by simpa only [mem_Icc, Set.mem_Icc] using ha)
        (by simpa only [mem_Icc, Set.mem_Icc] using hb) he)

    have hrow : eval (node (k+2)) p = 0 := by
      apply Z100 node (Icc 1 (k+1))
      · intro a ha b hb he
        apply hn _ _ he <;> simp only [mem_coe, mem_Icc, Set.mem_Icc] at * <;> omega
      · simpa using Z146 hp (node (k+2))
      · intro q hq
        apply hv (k+2) q
        rw [Z54]
        simp only [mem_Icc] at hq
        left
        omega
    obtain ⟨p₁, hp₁, he₁⟩ := Z217 k (k+1) p hp (node (k+2)) hrow

    have hcol : eval (node 1) (Z62 p₁) = 0 := by
      apply Z100 node (Icc 2 (k+1))
      · intro a ha b hb he
        apply hn _ _ he <;> simp only [mem_coe, mem_Icc, Set.mem_Icc] at * <;> omega
      · simpa using Z146 (Z76 hp₁) (node 1)
      · intro a ha
        change Z88 (node 1) (node a) (Z62 p₁) = 0
        rw [Z205]
        have hpa : Z88 (node a) (node 1) p = 0 := by
          apply hv
          rw [Z54]
          simp only [mem_Icc] at ha
          left
          omega
        rw [← he₁, Z57] at hpa
        apply (mul_eq_zero.mp hpa).resolve_left
        apply sub_ne_zero.mpr
        apply node_ne a (k+2) <;> simp only [mem_Icc] at * <;> omega
    obtain ⟨r, hr, her⟩ := Z217 k k (Z62 p₁) (Z76 hp₁) (node 1) hcol

    let y : ℕ → ℝ := fun i => node (Z10 (k+1) i)
    have hyrange : ∀ a, a ∈ Icc 1 (2*k+1) →
        Z10 (k+1) a ∈ Icc 1 (2*(k+1)+1) ∧
          Z10 (k+1) a ≠ k+2 ∧ Z10 (k+1) a ≠ 1 := by
      intro a ha
      simpa only [show k+1+1 = k+2 from rfl] using
        Z197 (k+1) a (by simp only [mem_Icc] at *; omega)
    have hyn : Set.InjOn y (Set.Icc 1 (2*k+1)) := by
      intro a ha b hb he
      have ha' : a ∈ Icc 1 (2*k+1) := by simpa only [mem_Icc, Set.mem_Icc] using ha
      have hb' : b ∈ Icc 1 (2*k+1) := by simpa only [mem_Icc, Set.mem_Icc] using hb
      apply Z126 (k+1)
      · simp only [Set.mem_Icc] at *
        omega
      · simp only [Set.mem_Icc] at *
        omega
      · exact hn (by simpa only [Set.mem_Icc, mem_Icc] using (hyrange a ha').1)
          (by simpa only [Set.mem_Icc, mem_Icc] using (hyrange b hb').1) he
    have hrv : ∀ a b, (a,b) ∈ Z93 k → Z88 (y a) (y b) r = 0 := by
      intro a b hab
      have ha : a ∈ Icc 1 (2*k+1) := by
        rw [Z54] at hab
        simp only [mem_Icc]
        omega
      have hb : b ∈ Icc 1 (2*k+1) := by
        rw [Z54] at hab
        simp only [mem_Icc]
        omega
      have hpattern := Z211 (k+1) (by omega) a b (by simpa using hab)
      have hval := hv (Z10 (k+1) b) (Z10 (k+1) a) hpattern.1
      rw [← he₁, Z57] at hval
      have hfirst : node (Z10 (k+1) b) - node (k+2) ≠ 0 :=
        sub_ne_zero.mpr (node_ne _ _ (hyrange b hb).1 (by simp) (hyrange b hb).2.1)
      have hp₁val := (mul_eq_zero.mp hval).resolve_left hfirst
      have hswap : p₁ = Z62 (Z36 (node 1) r) := by rw [her, Z237]
      rw [hswap, Z205, Z57] at hp₁val
      apply (mul_eq_zero.mp hp₁val).resolve_left
      exact sub_ne_zero.mpr (node_ne _ _ (hyrange a ha).1 (by simp) (hyrange a ha).2.2)
    have hr0 := ih y hyn r hr hrv
    have hp₁0 : p₁ = 0 := by
      apply Z62.injective
      rw [← her, hr0]
      simp [Z36]
    rw [← he₁, hp₁0]
    simp [Z36]

end Zarankiewicz

end

end OAI

namespace OAI

/-! Bivariate interpolation degrees, spaces, pairings, and polynomial tests. -/

section

/-! Degree conventions and interpolation weights.
 -/

open scoped BigOperators
noncomputable section

namespace Paper170

theorem Z27 (a b : ℕ) (P : Poly2) :
    P ∈ Z18 a b ↔ P.degreeOf 0 ≤ a ∧ P.degreeOf 1 ≤ b := by
  change P.degrees ≤ _ ↔ _
  rw [Multiset.le_iff_count]
  simp [← MvPolynomial.degreeOf_def, Fin.forall_fin_two, Multiset.count_replicate]

theorem Z40 (d : ℕ) (P : Poly4) :
    P ∈ box4 d ↔ ∀ i, P.degreeOf i ≤ d := by
  change P.degrees ≤ _ ↔ _
  rw [Multiset.le_iff_count]
  simp [← MvPolynomial.degreeOf_def]

theorem Z3 (s : ℕ) (P : Poly4) :
    P ∈ Z0 s ↔
      (∀ i, P.degreeOf i ≤ s - 2) ∧ Z13 P = P ∧ Z17 P = P := by
  simp [Z0, Z40, sub_eq_zero, and_assoc]

theorem Z77 {ι : Type*} [Fintype ι] (node : ι → ℝ)
    (hn : Function.Injective node) (i : ι) : Z5 node i ≠ 0 := by
  classical
  exact inv_ne_zero (Zarankiewicz.Z56 node hn i)

theorem Z212 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (node : ι → ℝ) (hn : Function.Injective node) (i p : ι) (hip : i ≠ p) :
    (node p - node i) * Z5 node p =
      ((Z37 node i).derivative.eval (node p))⁻¹ := by
  have hF : Zarankiewicz.Z46 node =
      (Polynomial.X - Polynomial.C (node i)) * Z37 node i :=
    Lagrange.nodal_eq_mul_nodal_erase (Finset.mem_univ i)
  have hzero : (Z37 node i).eval (node p) = 0 :=
    Lagrange.eval_nodal_at_node (Finset.mem_erase.mpr ⟨hip.symm, Finset.mem_univ p⟩)
  have hd : Zarankiewicz.Z1 node p = (node p - node i) *
      (Z37 node i).derivative.eval (node p) := by
    rw [Zarankiewicz.Z1, hF, Polynomial.derivative_mul]
    simp [hzero]
  have hdiff : node p - node i ≠ 0 := sub_ne_zero.mpr (hn.ne hip.symm)
  rw [Z5, hd, mul_inv, ← mul_assoc, mul_inv_cancel₀ hdiff, one_mul]

theorem Z94 {n : ℕ} (node : Fin n → ℝ)
    (hn : Function.Injective node) (a b : ℕ) (ha : a + 1 < n) (hb : b + 1 < n) :
    ∀ v, Z116 (Z70 node a b) v = 0 := by
  have hsum (k : ℕ) (hk : k + 1 < n) : ∑ i, Z5 node i * node i ^ k = 0 := by
    simpa only [Z5, div_eq_mul_inv, mul_comm] using
      Zarankiewicz.Z98 node hn k (by simpa using hk)
  have hz (i p : Fin n) : Z70 node a b i p =
      (Z5 node i * node i ^ a) * (Z5 node p * node p ^ b) := by
    unfold Z70
    ring
  intro v
  simp only [Z116, hz, ← Finset.sum_mul, ← Finset.mul_sum, hsum a ha, hsum b hb,
    zero_mul, mul_zero, sub_self]

end Paper170

end
end

section

/-! Separate degree bounds for the local four-variable test polynomial. -/
noncomputable section
open scoped BigOperators
namespace Paper170

theorem Z22 {i : Fin 4} {P Q : Poly4} {a b : ℕ}
    (hP : P.degreeOf i ≤ a) (hQ : Q.degreeOf i ≤ b) : (P*Q).degreeOf i ≤ a+b :=
  (MvPolynomial.degreeOf_mul_le i P Q).trans (Nat.add_le_add hP hQ)

theorem Z95 (i k : Fin 4) (U : Polynomial ℝ) :
    (Z74 i U).degreeOf k ≤ if k=i then U.natDegree else 0 := by
  classical
  unfold Z74
  conv_lhs => rw [← Polynomial.sum_monomial_eq U, Polynomial.sum, map_sum]
  apply (MvPolynomial.degreeOf_sum_le k _ _).trans
  apply Finset.sup_le
  intro a ha
  rw [Polynomial.aeval_monomial]
  change (MvPolynomial.C (U.coeff a) * MvPolynomial.X i ^ a).degreeOf k ≤ _
  apply (MvPolynomial.degreeOf_C_mul_le _ k _).trans
  by_cases h : k=i
  · subst k
    simpa using Polynomial.le_natDegree_of_mem_supp a ha
  · simp only [Z137 h, MvPolynomial.degreeOf_X_pow_of_ne a h]
    exact Nat.le_refl 0

theorem Z171 (i j : Fin 4) (B : Poly2) :
    Z90 i j B = MvPolynomial.rename ![i,j] B := by
  have hf : (MvPolynomial.X ∘ (![i,j] : Fin 2 → Fin 4)) =
      (![MvPolynomial.X i, MvPolynomial.X j] : Fin 2 → Poly4) := by
    funext k
    fin_cases k <;> rfl
  simp only [Z90, MvPolynomial.rename_eq_aeval, hf]

theorem Z117 {σ : Type*} (f : σ → Fin 4) (B : MvPolynomial σ ℝ)
    (k : Fin 4) (hk : ∀i, f i ≠ k) : (MvPolynomial.rename f B).degreeOf k = 0 := by
  by_contra h
  obtain ⟨i, _, hi⟩ := MvPolynomial.mem_vars_rename f B
    (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mpr h)
  exact hk i hi

theorem Z161 (B : Poly2) (k : Fin 4) :
    (Z90 1 3 B).degreeOf k = ![0,B.degreeOf 0,0,B.degreeOf 1] k := by
  have hi : Function.Injective (![1,3] : Fin 2 → Fin 4) := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp at h ⊢
  rw [Z171]
  fin_cases k
  · exact Z117 _ B 0 (by intro i; fin_cases i <;> decide)
  · exact MvPolynomial.degreeOf_rename_of_injective hi 0
  · exact Z117 _ B 2 (by intro i; fin_cases i <;> decide)
  · exact MvPolynomial.degreeOf_rename_of_injective hi 1

theorem Z35 (i j k : Fin 4) :
    (MvPolynomial.X i - MvPolynomial.X j : Poly4).degreeOf k ≤
      max (if k=i then 1 else 0) (if k=j then 1 else 0) := by
  simpa only [MvPolynomial.degreeOf_X] using
    MvPolynomial.degreeOf_sub_le k (MvPolynomial.X i : Poly4) (MvPolynomial.X j)

theorem Z225 (s : ℕ) (hs : 2 ≤ s) (P : Poly4)
    (hP : P ∈ Z0 s) (U V : Polynomial ℝ)
    (hU : U.natDegree ≤ s) (hV : V.natDegree ≤ s) (B : Poly2)
    (hB : B ∈ Z18 (s-1) (s-1)) :
    Z12 P U V B ∈ box4 (2*s-1) := by
  apply (Z40 _ _).mpr
  intro k
  have hP := ((Z3 s P).mp hP).1 k
  have hB := (Z27 _ _ B).mp hB
  have h := Z22
    (Z22
      (Z22
        (Z22
          (Z22
            (Z22 hP (Z35 1 3 k))
            (Z35 1 2 k))
          (Z35 3 0 k))
        (Z95 0 k U))
      (Z95 2 k V))
    (Nat.le_of_eq (Z161 B k))
  change (Z12 P U V B).degreeOf k ≤ _ at h
  fin_cases k <;> norm_num [Fin.ext_iff] at h ⊢ <;> omega

end Paper170

end
end

section

/-! Interpolation moments remove row and column perturbations from the order pairing. -/
noncomputable section
open scoped BigOperators
namespace Paper170

theorem Z172 (u v : ℝ) (m : Fin 2 →₀ ℕ) (c : ℝ) :
    Z14 u v (MvPolynomial.monomial m c) = c*(u^m 0*v^m 1) := by
  simp only [Z14, AlgHom.toLinearMap_apply, MvPolynomial.aeval_monomial,
    Algebra.algebraMap_self, RingHom.id_apply]
  rw [Finsupp.prod_fintype]
  · simp [Fin.prod_univ_two]
  · intro i
    simp

theorem Z127 {ι : Type*} [Fintype ι]
    (node : ι → ℝ) (hn : Function.Injective node) (u : ℝ) (P : Poly2)
    (hP : P.degreeOf 1 + 1 < Fintype.card ι) :
    (∑q, Z14 u (node q) P / Zarankiewicz.Z1 node q) = 0 := by
  classical
  rw [P.as_sum]
  simp only [map_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro m hm
  have hmdeg := MvPolynomial.le_degreeOf_of_mem_support 1 hm
  have hz := Zarankiewicz.Z98 node hn (m 1) (by omega)
  calc
    (∑q, Z14 u (node q) (MvPolynomial.monomial m (P.coeff m)) /
        Zarankiewicz.Z1 node q) =
      (P.coeff m*u^m 0) * ∑q, node q^m 1 / Zarankiewicz.Z1 node q := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      rw [Z172]
      ring
    _ = 0 := by rw [hz,mul_zero]

theorem Z140 {ι : Type*} [Fintype ι]
    (node : ι → ℝ) (hn : Function.Injective node) (v : ℝ) (P : Poly2)
    (hP : P.degreeOf 0 + 1 < Fintype.card ι) :
    (∑p, Z14 (node p) v P / Zarankiewicz.Z1 node p) = 0 := by
  classical
  rw [P.as_sum]
  simp only [map_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro m hm
  have hmdeg := MvPolynomial.le_degreeOf_of_mem_support 0 hm
  have hz := Zarankiewicz.Z98 node hn (m 0) (by omega)
  calc
    (∑p, Z14 (node p) v (MvPolynomial.monomial m (P.coeff m)) /
        Zarankiewicz.Z1 node p) =
      (P.coeff m*v^m 1) * ∑p, node p^m 0 / Zarankiewicz.Z1 node p := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      rw [Z172]
      ring
    _ = 0 := by rw [hz,mul_zero]

theorem Z133 {ι : Type*} [Fintype ι] (node : ι → ℝ)
    (K L : ι → ι → ℝ) (A B : Poly2) :
    Z15 node (fun p q => K p q+L p q) A B =
      Z15 node K A B + Z15 node L A B := by
  simp [Z15, add_mul, add_div, Finset.sum_add_distrib]

theorem Z101 (u v : ℝ) (A B : Poly2) :
    Z14 u v ((MvPolynomial.X 0-MvPolynomial.X 1)*A*B) =
      (u-v)*Z14 u v A*Z14 u v B := by
  simp [Z14]

theorem Z128 {ι : Type*} [Fintype ι]
    (s : ℕ) (hs : 2 ≤ s) (hc : Fintype.card ι = 2*s)
    (node : ι → ℝ) (hn : Function.Injective node) (K : ι → ι → ℝ)
    (r c : ι → ℝ) (A B : Poly2)
    (hA : A ∈ Z18 (s-1) (s-2))
    (hB : B ∈ Z18 (s-2) (s-1)) :
    Z15 node (fun p q => K p q+r p+c q) A B =
      Z15 node K A B := by
  classical
  let C : Poly2 := (MvPolynomial.X 0-MvPolynomial.X 1)*A*B
  have hC (i : Fin 2) : C.degreeOf i + 1 < Fintype.card ι := by
    have hA := (Z27 _ _ A).mp hA
    have hB := (Z27 _ _ B).mp hB
    have h1 := MvPolynomial.degreeOf_mul_le i ((MvPolynomial.X 0-MvPolynomial.X 1)*A) B
    have h2 := MvPolynomial.degreeOf_mul_le i (MvPolynomial.X 0-MvPolynomial.X 1) A
    have h3 := MvPolynomial.degreeOf_sub_le i (MvPolynomial.X 0 : Poly2) (MvPolynomial.X 1)
    change C.degreeOf i ≤ _ at h1
    rw [hc]
    fin_cases i <;> norm_num [MvPolynomial.degreeOf_X, Fin.ext_iff] at h1 h2 h3 ⊢ <;> omega
  have hr : Z15 node (fun p _ => r p) A B = 0 := by
    unfold Z15
    apply Finset.sum_eq_zero
    intro p _
    calc
      (∑q, r p*(node p-node q)/
        (Zarankiewicz.Z1 node p*Zarankiewicz.Z1 node q)*
        Z14 (node p) (node q) A*Z14 (node p) (node q) B) =
        (r p/Zarankiewicz.Z1 node p) *
        ∑q, Z14 (node p) (node q) C/Zarankiewicz.Z1 node q := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro q _
          rw [show Z14 (node p) (node q) C = _ from Z101 _ _ A B]
          ring
      _ = 0 := by rw [Z127 node hn _ C (hC 1), mul_zero]
  have hcol : Z15 node (fun _ q => c q) A B = 0 := by
    unfold Z15
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro q _
    calc
      (∑p, c q*(node p-node q)/
        (Zarankiewicz.Z1 node p*Zarankiewicz.Z1 node q)*
        Z14 (node p) (node q) A*Z14 (node p) (node q) B) =
        (c q/Zarankiewicz.Z1 node q) *
        ∑p, Z14 (node p) (node q) C/Zarankiewicz.Z1 node p := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro p _
          rw [show Z14 (node p) (node q) C = _ from Z101 _ _ A B]
          ring
      _ = 0 := by rw [Z140 node hn _ C (hC 0), mul_zero]
  rw [Z133, Z133, hr, hcol, add_zero, add_zero]

end Paper170

end
end

section

/-! Coefficient spaces for the even-node interpolation argument. -/
noncomputable section
open scoped BigOperators
open Module
namespace Paper170

def Z55 : (Fin 2 →₀ ℕ) ≃ ℕ × ℕ where
  toFun m := (m 0, m 1)
  invFun p := Finsupp.equivFunOnFinite.symm ![p.1, p.2]
  left_inv m := by
    ext i
    fin_cases i <;> simp
  right_inv p := by simp

@[simp] theorem Z185 (a b : ℕ) : Z55.symm (a,b) 0 = a := rfl
@[simp] theorem Z198 (a b : ℕ) : Z55.symm (a,b) 1 = b := rfl

theorem Z129 (a b : ℕ) :
    Z18 a b = MvPolynomial.restrictSupport ℝ {m | m 0 ≤ a ∧ m 1 ≤ b} := by
  ext P
  rw [Z27, MvPolynomial.mem_restrictSupport_iff]
  simp only [MvPolynomial.degreeOf_le_iff, Set.subset_def, Finset.mem_coe, Set.mem_ofPred_eq]
  exact ⟨fun h m hm => ⟨h.1 m hm, h.2 m hm⟩,
    fun h => ⟨fun m hm => (h m hm).1, fun m hm => (h m hm).2⟩⟩

def Z186 (a b : ℕ) :
    {m : Fin 2 →₀ ℕ // m 0 ≤ a ∧ m 1 ≤ b} ≃ Fin (a+1) × Fin (b+1) where
  toFun m := (⟨m.val 0, by omega⟩, ⟨m.val 1, by omega⟩)
  invFun p := ⟨Z55.symm (p.1.val,p.2.val), by simp; omega⟩
  left_inv m := by
    apply Subtype.ext
    exact Z55.symm_apply_apply m.val
  right_inv p := by rfl

def Z206 (a b : ℕ) : Basis (Fin (a+1) × Fin (b+1)) ℝ (Z18 a b) :=
  ((MvPolynomial.basisRestrictSupport ℝ _).reindex (Z186 a b)).map
    (LinearEquiv.ofEq _ _ (Z129 a b).symm)

theorem Z229 (a b : ℕ) : FiniteDimensional ℝ (Z18 a b) :=
  Module.Finite.of_basis (Z206 a b)

theorem Z213 (a b : ℕ) :
    Module.finrank ℝ (Z18 a b) = (a+1)*(b+1) := by
  rw [Module.finrank_eq_card_basis (Z206 a b)]
  simp

/-- The coefficient-preserving bridge to the existing bivariate interpolation library. -/
def Z39 : Poly2 ≃ₗ[ℝ] Zarankiewicz.Z53 :=
  ((MvPolynomial.basisMonomials (Fin 2) ℝ).repr.trans
    (Finsupp.domLCongr Z55)).trans Zarankiewicz.Z85.symm

theorem Z78 (P : Poly2) (a b : ℕ) :
    Zarankiewicz.Z84 (Z39 P) a b =
      P.coeff (Z55.symm (a,b)) := by
  rw [← Zarankiewicz.Z195]
  change (Zarankiewicz.Z85 (Zarankiewicz.Z85.symm _)) _ = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem Z173 (m : Fin 2 →₀ ℕ) (c : ℝ) :
    Z39 (MvPolynomial.monomial m c) =
      PolynomialModule.single ℝ (m 0) (PolynomialModule.single ℝ (m 1) c) := by
  apply Zarankiewicz.Z242
  intro a b
  rw [Z78]
  simp only [MvPolynomial.coeff_monomial, Zarankiewicz.Z84,
    PolynomialModule.coeff_single, Finsupp.single_apply]
  by_cases hm : m = Z55.symm (a,b)
  · subst m
    simp
  · have hne : m 0 ≠ a ∨ m 1 ≠ b := by
      by_contra h
      simp only [not_or, not_not] at h
      apply hm
      apply Z55.injective
      exact Prod.ext h.1 h.2
    rcases hne with h | h
    · simp [hm, h]
    · by_cases ha : m 0 = a <;> simp [hm, h, ha]

theorem Z134 (P : Poly2) (u v : ℝ) :
    Zarankiewicz.Z88 u v (Z39 P) = Z14 u v P := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ => simp [hP, hQ]
  | monomial m c =>
    rw [Z173]
    simp only [Zarankiewicz.Z88, LinearMap.comp_apply, PolynomialModule.eval_single,
      map_smul, smul_eq_mul]
    simp only [Z14, AlgHom.toLinearMap_apply, MvPolynomial.aeval_monomial,
      Algebra.algebraMap_self, RingHom.id_apply]
    rw [Finsupp.prod_fintype]
    · simp [Fin.prod_univ_two]
      ring
    · intro i
      simp

theorem Z102 (a b : ℕ) (P : Poly2) (hP : P ∈ Z18 a b) :
    Zarankiewicz.Z47 (a+1) (b+1) (Z39 P) := by
  obtain ⟨ha,hb⟩ := (Z27 a b P).mp hP
  constructor
  · intro k hk
    apply PolynomialModule.ext
    apply Finsupp.ext
    intro j
    change Zarankiewicz.Z84 (Z39 P) k j = 0
    rw [Z78]
    by_contra h
    have := MvPolynomial.degreeOf_le_iff.mp ha _ (MvPolynomial.mem_support_iff.mpr h)
    simp only [Z185] at this
    omega
  · intro k j hj
    change Zarankiewicz.Z84 (Z39 P) k j = 0
    rw [Z78]
    by_contra h
    have := MvPolynomial.degreeOf_le_iff.mp hb _ (MvPolynomial.mem_support_iff.mpr h)
    simp only [Z198] at this
    omega

end Paper170

end
end

section

/-! Polynomial cycle tests and the span of products of bounded-degree polynomials. -/
noncomputable section
open scoped BigOperators
namespace Paper170

def Z118 {n : ℕ} (node : Fin n → ℝ) (J : Z2 n) : Poly4 →ₗ[ℝ] ℝ :=
  ∑ i, ∑ p, ∑ k, ∑ q,
    (J i p k q * Z5 node i * Z5 node p * Z5 node k * Z5 node q) •
      Z7 (node i) (node p) (node k) (node q)

theorem Z79 {n : ℕ} (node : Fin n → ℝ) (J : Z2 n) (P : Poly4) :
    Z118 node J P = Z24 node J P := by
  simp [Z118, Z24]

theorem Z226 (x u y v : ℝ) (m : Fin 4 →₀ ℕ) (c : ℝ) :
    Z7 x u y v (MvPolynomial.monomial m c) = c * (x^m 0 * u^m 1 * y^m 2 * v^m 3) := by
  simp only [Z7, AlgHom.toLinearMap_apply, MvPolynomial.aeval_monomial,
    Algebra.algebraMap_self, RingHom.id_apply]
  rw [Finsupp.prod_fintype]
  · simp [Fin.prod_univ_four]
  · intro i
    simp

theorem Z174 {n : ℕ} (node : Fin n → ℝ) (J : Z2 n)
    (m : Fin 4 →₀ ℕ) (c : ℝ) :
    Z24 node J (MvPolynomial.monomial m c) = c *
      Z182 J (Z70 node (m 0) (m 1)) (Z70 node (m 2) (m 3)) := by
  simp only [Z24, Z226, Z182, Finset.mul_sum, Z70]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro q _
  ring

theorem Z187 {n : ℕ} (hn : 2 ≤ n) (node : Fin n → ℝ)
    (hnode : Function.Injective node) (J : Z2 n)
    (hcycles : ∀ z z' : Fin n → Fin n → ℝ,
      (∀ v, Z116 z v = 0) → (∀ v, Z116 z' v = 0) →
        Z182 J z z' = 0)
    (H : Poly4) (hH : H ∈ box4 (n-2)) : Z24 node J H = 0 := by
  rw [← Z79, H.as_sum, map_sum]
  apply Finset.sum_eq_zero
  intro m hm
  rw [Z79, Z174]
  have hb (i : Fin 4) : m i + 1 < n := by
    have := MvPolynomial.degreeOf_le_iff.mp ((Z40 (n-2) H).mp hH i) m hm
    omega
  rw [hcycles _ _ (Z94 node hnode _ _ (hb 0) (hb 1))
    (Z94 node hnode _ _ (hb 2) (hb 3)), mul_zero]

theorem Z207 (s : ℕ) :
    Submodule.span ℝ {P : Polynomial ℝ | ∃ U V : Polynomial ℝ,
      U.natDegree ≤ s ∧ V.natDegree ≤ s ∧ P = U * V} = Polynomial.degreeLT ℝ (2*s+1) := by
  classical
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro P ⟨U,V,hU,hV,rfl⟩
    change U * V ∈ Polynomial.degreeLT ℝ (2*s+1)
    rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
    intro k hk
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have := Polynomial.natDegree_mul_le_of_le hU hV
    omega
  · rw [Polynomial.degreeLT_eq_span_X_pow, Submodule.span_le]
    intro P hP
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hP
    have hk : k ≤ 2*s := by rw [Finset.mem_range] at hk; omega
    apply Submodule.subset_span
    refine ⟨Polynomial.X ^ min k s, Polynomial.X ^ (k-min k s), ?_, ?_, ?_⟩
    · simp only [Polynomial.natDegree_X_pow]
      exact min_le_right _ _
    · simp only [Polynomial.natDegree_X_pow]
      omega
    · rw [← pow_add, Nat.add_sub_of_le (min_le_left k s)]

end Paper170

end
end

end OAI

namespace OAI

/-! Coordinate symmetry, polynomial quotients, collision divisibility, and specialization. -/

section

noncomputable section
open MvPolynomial
namespace Paper170

lemma Z141 {σ : Type*} (f : MvPolynomial σ ℝ)
    (φ : MvPolynomial σ ℝ →ₐ[ℝ] MvPolynomial σ ℝ)
    (hX : ∀ i, f ∣ X i - φ (X i)) (P : MvPolynomial σ ℝ) : f ∣ P - φ P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add P Q hP hQ =>
    have h := dvd_add hP hQ
    simpa only [map_add, sub_add_sub_comm] using h
  | mul_X P i hP =>
    have h := dvd_add (dvd_mul_of_dvd_left hP (X i))
      (dvd_mul_of_dvd_right (hX i) (φ P))
    convert h using 1
    rw [map_mul]
    ring

private def Z175 : MvPolynomial (Fin 3) ℝ →ₐ[ℝ] Poly4 :=
  MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 3]

theorem Z103 (P : Poly4) :
    Z16 P = 0 ↔ (X 0 - X 2 : Poly4) ∣ P := by
  let φ : Poly4 →ₐ[ℝ] Poly4 := Z175.comp Z16
  have hX : ∀ i, (X 0 - X 2 : Poly4) ∣ X i - φ (X i) := by
    intro i
    fin_cases i <;> simp [φ, Z175, Z16,
      Matrix.cons_val_two, Matrix.cons_val_three]
    exact ⟨-1, by ring⟩
  constructor
  · intro hP
    have h := Z141 (X 0 - X 2) φ hX P
    simpa [φ, hP] using h
  · rintro ⟨Q, rfl⟩
    simp [Z16, Matrix.cons_val_two]

end Paper170

end
end

section

noncomputable section
open MvPolynomial
namespace Paper170

lemma Z104 (i j : Fin 4) (hij : i ≠ j) :
    (X i - X j : Poly4).coeff (Finsupp.single i 1) = 1 := by
  simp [coeff_X, Finsupp.single_left_inj, Ne.symm hij]

lemma Z157 (i j : Fin 4) (hij : i ≠ j) (k : Fin 4) :
    (X i - X j : Poly4).degreeOf k = if k = i ∨ k = j then 1 else 0 := by
  have hupper := degreeOf_sub_le k (X i : Poly4) (X j)
  simp only [degreeOf_X] at hupper
  by_cases hki : k = i
  · subst k
    rw [Z203 (Or.inl rfl)]
    apply Nat.le_antisymm
    · simpa [hij] using hupper
    · have hm : Finsupp.single i 1 ∈ (X i - X j : Poly4).support :=
        mem_support_iff.mpr (by rw [Z104 i j hij]; norm_num)
      simpa using monomial_le_degreeOf i hm
  · by_cases hkj : k = j
    · subst k
      rw [Z203 (Or.inr rfl)]
      apply Nat.le_antisymm
      · simpa [hki] using hupper
      · have hc : (X i - X j : Poly4).coeff (Finsupp.single j 1) = -1 := by
          simp [coeff_X, Finsupp.single_left_inj, hij]
        have hm : Finsupp.single j 1 ∈ (X i - X j : Poly4).support :=
          mem_support_iff.mpr (by rw [hc]; norm_num)
        simpa using monomial_le_degreeOf j hm
    · rw [Z137 (not_or.mpr ⟨hki, hkj⟩)]
      exact Nat.eq_zero_of_le_zero (by simpa [hki, hkj] using hupper)

theorem Z58 (i j : Fin 4) (hij : i ≠ j) :
    Prime (X i - X j : Poly4) := by
  apply UniqueFactorizationMonoid.irreducible_iff_prime.mp
  apply irreducible_of_totalDegree_eq_one
  · apply Nat.le_antisymm
    · simpa using totalDegree_sub (X i : Poly4) (X j)
    · have h := degreeOf_le_totalDegree (X i - X j : Poly4) i
      simpa [Z157 i j hij] using h
  · intro r hr
    apply isUnit_of_dvd_one
    simpa only [Z104 i j hij] using hr (Finsupp.single i 1)

theorem Z111 :
    Pairwise (fun i j : Fin 4 => ¬ Associated (Z25 i) (Z25 j)) := by
  let w : Fin 4 → Fin 4 → ℝ := ![![0, 1, 0, 2], ![0, 1, 2, 0],
    ![1, 0, 0, 2], ![1, 0, 2, 0]]
  intro i j hij ha
  have hi : eval (w i) (Z25 i) = 0 := by
    fin_cases i <;> norm_num [w, Z25, Matrix.cons_val_two, Matrix.cons_val_three]
  have hj : eval (w i) (Z25 j) ≠ 0 := by
    fin_cases i <;> fin_cases j
    all_goals first | exact (hij rfl).elim | norm_num [w, Z25,
      Matrix.cons_val_two, Matrix.cons_val_three]
  obtain ⟨Q, hQ⟩ := ha.dvd
  have h := congrArg (eval (w i)) hQ
  simp only [eval_mul, hi, zero_mul] at h
  exact hj h

theorem Z72 :
    Z6 ≠ 0 ∧ Z13 Z6 = Z6 ∧
      Z17 Z6 = Z6 ∧
      ∀ i : Fin 4, Z6.degreeOf i = 2 := by
  have h02 := (Z58 0 2 (by decide)).ne_zero
  have h03 := (Z58 0 3 (by decide)).ne_zero
  have h12 := (Z58 1 2 (by decide)).ne_zero
  have h13 := (Z58 1 3 (by decide)).ne_zero
  refine ⟨mul_ne_zero (mul_ne_zero (mul_ne_zero h02 h03) h12) h13, ?_, ?_, ?_⟩
  · norm_num [Z6, Z13, Equiv.swap_apply_def, Fin.ext_iff]
    ring
  · norm_num [Z6, Z17, Equiv.swap_apply_def, Fin.ext_iff]
    ring
  · intro i
    rw [Z6, degreeOf_mul_eq (mul_ne_zero (mul_ne_zero h02 h03) h12) h13,
      degreeOf_mul_eq (mul_ne_zero h02 h03) h12, degreeOf_mul_eq h02 h03]
    fin_cases i <;> norm_num [Z157, Fin.ext_iff, show (0 : Fin 4) ≠ 2 by decide,
      show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 2 by decide,
      show (1 : Fin 4) ≠ 3 by decide]

end Paper170

end
end

section

noncomputable section
open scoped BigOperators Classical
open Module MvPolynomial
namespace Paper170

abbrev Z19 (d : ℕ) := Fin 4 → Fin (d + 1)

def Z20 {d : ℕ} (t : Z19 d) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (t i).val)

@[simp] lemma tupleExponent_apply {d : ℕ} (t : Z19 d) (i : Fin 4) :
    Z20 t i = (t i).val := rfl

def Z230 (d : ℕ) :
    {m : Fin 4 →₀ ℕ // ∀ i, m i ≤ d} ≃ Z19 d where
  toFun m i := ⟨m.val i, Nat.lt_succ_of_le (m.property i)⟩
  invFun t := ⟨Z20 t, fun i => Nat.le_of_lt_succ (t i).isLt⟩
  left_inv m := by apply Subtype.ext; ext i; rfl
  right_inv t := rfl

lemma Z188 (d : ℕ) :
    box4 d = MvPolynomial.restrictSupport ℝ {m | ∀ i, m i ≤ d} := by
  ext P
  rw [Z40, MvPolynomial.mem_restrictSupport_iff]
  simp only [degreeOf_le_iff, Set.subset_def, Finset.mem_coe, Set.mem_ofPred_eq]
  exact ⟨fun h m hm i => h i m hm, fun h i m hm => h m hm i⟩

def Z176 (d : ℕ) : Basis (Z19 d) ℝ (box4 d) :=
  ((MvPolynomial.basisRestrictSupport ℝ _).reindex (Z230 d)).map
    (LinearEquiv.ofEq _ _ (Z188 d).symm)

lemma Z243 (d : ℕ) : FiniteDimensional ℝ (box4 d) :=
  Module.Finite.of_basis (Z176 d)

@[simp] lemma boxBasis_repr (d : ℕ) (P : box4 d) (t : Z19 d) :
    (Z176 d).repr P t = P.val.coeff (Z20 t) := by
  rfl

theorem Z189 (s : ℕ) :
    FiniteDimensional ℝ (Z0 s) := by
  let := Z243 (s - 2)
  let f : Z0 s →ₗ[ℝ] box4 (s - 2) :=
    Submodule.inclusion (inf_le_left.trans inf_le_left)
  exact FiniteDimensional.of_injective f (Submodule.inclusion_injective _)

end Paper170

end
end

section

noncomputable section
namespace Paper170

@[simp] lemma Z105 (P Q : Poly4) :
    Z13 (P * Q) = Z13 P * Z13 Q := by
  exact map_mul (MvPolynomial.rename (Equiv.swap (0 : Fin 4) 1)) P Q

@[simp] lemma Z147 (P Q : Poly4) :
    Z17 (P * Q) = Z17 P * Z17 Q := by
  exact map_mul (MvPolynomial.rename (Equiv.swap (2 : Fin 4) 3)) P Q

theorem Z220 (s : ℕ) (_hs : 2 ≤ s) (P : Poly4)
    (hP : P ∈ Z0 s) (hP0 : P ≠ 0) (hdiv : Z6 ∣ P) :
    ∃ Q : Poly4, Q ≠ 0 ∧ P = Z6 * Q ∧
      Q ∈ Z0 s ∧
      (∀ i : Fin 4, Q.degreeOf i + 2 = P.degreeOf i) ∧
      Q.degreeOf 0 < P.degreeOf 0 := by
  obtain ⟨Q, hQ⟩ := hdiv
  have hQ0 : Q ≠ 0 := by
    intro h
    apply hP0
    simp [h, hQ]
  rcases Z72 with ⟨hc, hc1, hc2, hcd⟩
  rcases (Z3 s P).mp hP with ⟨hpdeg, hp1, hp2⟩
  have hdeg (i : Fin 4) : Q.degreeOf i + 2 = P.degreeOf i := by
    rw [hQ, MvPolynomial.degreeOf_mul_eq hc hQ0, hcd, add_comm]
  have hfirst : Z13 Q = Q := by
    apply mul_left_cancel₀ hc
    calc
      Z6 * Z13 Q = Z13 (Z6 * Q) := by
        rw [Z105, hc1]
      _ = Z6 * Q := by rw [← hQ, hp1, hQ]
  have hsecond : Z17 Q = Q := by
    apply mul_left_cancel₀ hc
    calc
      Z6 * Z17 Q = Z17 (Z6 * Q) := by
        rw [Z147, hc2]
      _ = Z6 * Q := by rw [← hQ, hp2, hQ]
  refine ⟨Q, hQ0, hQ, (Z3 s Q).mpr ⟨?_, hfirst, hsecond⟩,
    hdeg, ?_⟩
  · intro i
    have := hdeg i
    have := hpdeg i
    omega
  · have := hdeg 0
    omega

end Paper170

end
end

section

noncomputable section
open MvPolynomial
namespace Paper170

end Paper170

end
end

section

noncomputable section
open scoped BigOperators Classical
open MvPolynomial
namespace Paper170

def Z41 (u v : ℝ) : Poly4 →ₐ[ℝ] Polynomial ℝ :=
  MvPolynomial.aeval ![Polynomial.X, Polynomial.C u, Polynomial.X, Polynomial.C v]

lemma Z142 (u v : ℝ) (m : Fin 4 →₀ ℕ) (c : ℝ) :
    Z41 u v (monomial m c) =
      Polynomial.C (c * u ^ m 1 * v ^ m 3) * Polynomial.X ^ (m 0 + m 2) := by
  simp only [Z41, MvPolynomial.aeval_monomial,
    Polynomial.algebraMap_apply]
  rw [Finsupp.prod_fintype]
  · simp [Fin.prod_univ_four, pow_add]
    ring
  · intro i
    simp

lemma Z162 (s : ℕ) (P : Z0 s) (u v : ℝ) :
    (Z41 u v P.val).natDegree ≤ 2 * (s - 2) := by
  have hp := ((Z3 s P.val).mp P.property).1
  rw [P.val.as_sum, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  rw [Z142]
  have h0 := degreeOf_le_iff.mp (hp 0) m hm
  have h2 := degreeOf_le_iff.mp (hp 2) m hm
  calc
    (Polynomial.C (P.val.coeff m * u ^ m 1 * v ^ m 3) *
      Polynomial.X ^ (m 0 + m 2)).natDegree ≤ m 0 + m 2 := by
        simpa using Polynomial.natDegree_C_mul_le (P.val.coeff m * u ^ m 1 * v ^ m 3)
          (Polynomial.X ^ (m 0 + m 2) : Polynomial ℝ)
    _ ≤ 2 * (s - 2) := by omega

lemma Z96 (u v x : ℝ) (P : Poly4) :
    (Z41 u v P).eval x = Z7 x u x v P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [Z41, Z7]
  | add P Q hP hQ => simpa using congrArg₂ (· + ·) hP hQ
  | mul_X P i hP =>
    simp only [map_mul, Polynomial.eval_mul]
    rw [hP]
    fin_cases i <;> simp [Z41, Z7, Matrix.cons_val_two,
      Matrix.cons_val_three]

lemma Z239 (P : Poly4) (x u v : ℝ) :
    MvPolynomial.eval ![x, u, v] (Z16 P) = Z7 x u x v P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [Z16, Z7]
  | add P Q hP hQ => simpa using congrArg₂ (· + ·) hP hQ
  | mul_X P i hP =>
    simp only [map_mul]
    rw [hP]
    fin_cases i <;> simp [Z16, Z7, Matrix.cons_val_two,
      Matrix.cons_val_three]

lemma Z233 (P : Poly4) (x u v : ℝ) :
    Z14 u v (Z8 x P) = Z7 x u x v P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [Z8, Z7, Z14]
  | add P Q hP hQ => simpa using congrArg₂ (· + ·) hP hQ
  | mul_X P i hP =>
    change MvPolynomial.aeval ![u, v] _ = MvPolynomial.aeval ![x, u, x, v] _
    change MvPolynomial.aeval ![u, v] _ = MvPolynomial.aeval ![x, u, x, v] _ at hP
    simp only [map_mul]
    rw [hP]
    fin_cases i <;> simp [Z8, Matrix.cons_val_two,
      Matrix.cons_val_three]

lemma Z151 (s : ℕ) (node : Fin (2 * s + 1) → ℝ)
    (hn : Function.Injective node) (P : Z0 s)
    (hP : ∀ i, Z8 (node i) P.val = 0) :
    Z16 P.val = 0 := by
  have hpoly (u v : ℝ) : Z41 u v P.val = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hn
    · intro i
      rw [Z96, ← Z233, hP, map_zero]
    · have h := Z162 s P u v
      simp only [Fintype.card_fin]
      omega
  apply MvPolynomial.funext
  intro t
  have ht : t = ![t 0, t 1, t 2] := by ext i; fin_cases i <;> rfl
  rw [ht, Z239, ← Z96, hpoly]
  simp

end Paper170

end
end

section

noncomputable section
open scoped BigOperators Classical
open MvPolynomial
namespace Paper170

theorem Z235 {d : ℕ} {P : Poly4} (hP : P ∈ box4 d) (e : Equiv.Perm (Fin 4)) :
    rename e P ∈ box4 d := by
  apply (Z40 _ _).mpr
  intro i
  obtain ⟨j, rfl⟩ := e.surjective i
  rw [degreeOf_rename_of_injective e.injective]
  exact (Z40 _ _).mp hP j

theorem Z63 {d : ℕ} (e : Equiv.Perm (Fin 4)) (P : Poly4)
    (t : Z19 d) :
    (rename e P).coeff (Z20 t) =
      P.coeff (Z20 (fun i => t (e i))) := by
  have he : (Z20 (fun i => t (e i))).mapDomain e = Z20 t := by
    ext i
    simp [Finsupp.mapDomain_equiv_apply]
  rw [← he, coeff_rename_mapDomain e e.injective]

theorem Z163 {d : ℕ} {P Q : Poly4} (hP : P ∈ box4 d) (hQ : Q ∈ box4 d)
    (h : ∀ t : Z19 d, P.coeff (Z20 t) = Q.coeff (Z20 t)) :
    P = Q := by
  have he : (⟨P, hP⟩ : box4 d) = ⟨Q, hQ⟩ := by
    apply (Z176 d).repr.injective
    ext t
    exact h t
  exact congrArg Subtype.val he

theorem Z244 {α : Type*} (t : Fin 4 → α) : ![t 0, t 1, t 2, t 3] = t := by
  funext i
  fin_cases i <;> simp

abbrev Z30 (d : ℕ) := Sym2 (Fin (d + 1)) × Sym2 (Fin (d + 1))

def Z64 {d : ℕ} (t : Z19 d) : Z30 d :=
  (s(t 0, t 1), s(t 2, t 3))

theorem Z199 {d : ℕ} (t : Z19 d) :
    Z64 (fun i => t (Equiv.swap (0 : Fin 4) 1 i)) = Z64 t := by
  change (s(t 1, t 0), s(t 2, t 3)) = (s(t 0, t 1), s(t 2, t 3))
  exact Prod.ext Sym2.eq_swap rfl

theorem Z190 {d : ℕ} (t : Z19 d) :
    Z64 (fun i => t (Equiv.swap (2 : Fin 4) 3 i)) = Z64 t := by
  change (s(t 0, t 1), s(t 3, t 2)) = (s(t 0, t 1), s(t 2, t 3))
  exact Prod.ext rfl Sym2.eq_swap

theorem Z200 {s : ℕ} (P : Z0 s)
    (a b c d : Fin (s - 2 + 1)) :
    P.val.coeff (Z20 ![a, b, c, d]) = P.val.coeff (Z20 ![b, a, c, d]) := by
  have he : (fun i => (![a, b, c, d] : Z19 (s - 2))
      (Equiv.swap (0 : Fin 4) 1 i)) = ![b, a, c, d] := by
    funext i
    fin_cases i <;> simp [Equiv.swap_apply_def]
  have hp := ((Z3 s P.val).mp P.property).2.1
  change rename (Equiv.swap (0 : Fin 4) 1) P.val = P.val at hp
  have hc := Z63 (Equiv.swap (0 : Fin 4) 1) P.val ![a, b, c, d]
  rwa [he, hp] at hc

theorem Z191 {s : ℕ} (P : Z0 s)
    (a b c d : Fin (s - 2 + 1)) :
    P.val.coeff (Z20 ![a, b, c, d]) = P.val.coeff (Z20 ![a, b, d, c]) := by
  have he : (fun i => (![a, b, c, d] : Z19 (s - 2))
      (Equiv.swap (2 : Fin 4) 3 i)) = ![a, b, d, c] := by
    funext i
    fin_cases i <;> simp [Equiv.swap_apply_def]
  have hp := ((Z3 s P.val).mp P.property).2.2
  change rename (Equiv.swap (2 : Fin 4) 3) P.val = P.val at hp
  have hc := Z63 (Equiv.swap (2 : Fin 4) 3) P.val ![a, b, c, d]
  rwa [he, hp] at hc

def Z31 {s : ℕ} (P : Z0 s) :
    Z30 (s - 2) → ℝ := fun q =>
  Sym2.lift₂ ⟨(fun a b c d => P.val.coeff (Z20 ![a, b, c, d])),
    fun a b c d => ⟨Z200 P a b c d, Z191 P a b c d⟩⟩ q.1 q.2

@[simp] theorem Z143 {s : ℕ} (P : Z0 s)
    (t : Z19 (s - 2)) :
    Z31 P (Z64 t) = P.val.coeff (Z20 t) := by
  simp [Z31, Z64, Z244]

def Z65 (d : ℕ) (f : Z30 d → ℝ) : box4 d :=
  (Z176 d).equivFun.symm (fun t => f (Z64 t))

@[simp] theorem Z49 (d : ℕ) (f : Z30 d → ℝ)
    (t : Z19 d) :
    (Z65 d f).val.coeff (Z20 t) = f (Z64 t) := by
  change (Z176 d).equivFun ((Z176 d).equivFun.symm _) t = _
  rw [LinearEquiv.apply_symm_apply]

theorem Z208 (s : ℕ) (f : Z30 (s - 2) → ℝ) :
    (Z65 (s - 2) f).val ∈ Z0 s := by
  apply (Z3 _ _).mpr
  refine ⟨(Z40 _ _).mp (Z65 (s - 2) f).property, ?_, ?_⟩
  · apply Z163 (Z235 (Z65 (s - 2) f).property _)
      (Z65 (s - 2) f).property
    intro t
    change (rename (Equiv.swap (0 : Fin 4) 1) _).coeff (Z20 t) = _
    rw [Z63, Z49, Z49, Z199]
  · apply Z163 (Z235 (Z65 (s - 2) f).property _)
      (Z65 (s - 2) f).property
    intro t
    change (rename (Equiv.swap (2 : Fin 4) 3) _).coeff (Z20 t) = _
    rw [Z63, Z49, Z49, Z190]

def Z177 (s : ℕ) (f : Z30 (s - 2) → ℝ) : Z0 s :=
  ⟨(Z65 (s - 2) f).val, Z208 s f⟩

def Z152 (s : ℕ) :
    Z0 s ≃ₗ[ℝ] (Z30 (s - 2) → ℝ) where
  toFun := Z31
  invFun := Z177 s
  left_inv P := by
    apply Subtype.ext
    apply Z163 (Z65 (s - 2) (Z31 P)).property
      ((Z40 _ _).mpr ((Z3 _ _).mp P.property).1)
    intro t
    rw [Z49, Z143]
  right_inv f := by
    funext q
    rcases q with ⟨a, b⟩
    induction a using Sym2.ind
    induction b using Sym2.ind
    simp [Z31, Z177, Z49, Z64]
  map_add' P Q := by
    funext q
    rcases q with ⟨a, b⟩
    induction a using Sym2.ind
    induction b using Sym2.ind
    simp [Z31]
  map_smul' c P := by
    funext q
    rcases q with ⟨a, b⟩
    induction a using Sym2.ind
    induction b using Sym2.ind
    simp [Z31]

theorem Z153 (s : ℕ) (hs : 2 ≤ s) :
    Module.finrank ℝ (Z0 s) = (Nat.choose s 2) ^ 2 := by
  rw [(Z152 s).finrank_eq, Module.finrank_pi]
  simp only [Z30, Fintype.card_prod, Sym2.card, Fintype.card_fin]
  have he : s - 2 + 1 + 1 = s := by omega
  rw [he]
  ring

end Paper170

end
end

section

noncomputable section
open scoped BigOperators Classical
open MvPolynomial
namespace Paper170

lemma Z66 (i : Fin 4) : Prime (Z25 i) := by
  fin_cases i <;> exact Z58 _ _ (by decide)

lemma Z164 :
    Pairwise (fun i j : Fin 4 => IsRelPrime (Z25 i) (Z25 j)) := by
  intro i j hij
  rw [(Z66 i).irreducible.isRelPrime_iff_not_dvd,
    (Z66 i).dvd_prime_iff_associated (Z66 j)]
  exact Z111 hij

lemma Z73 (s : ℕ) (P : Z0 s)
    (hP : Z16 P.val = 0) : Z6 ∣ P.val := by
  have h02 := (Z103 P.val).mp hP
  rcases (Z3 s P.val).mp P.property with ⟨_, hp1, hp2⟩
  have h03 : (X 0 - X 3 : Poly4) ∣ P.val := by
    obtain ⟨Q, hQ⟩ := h02
    refine ⟨Z17 Q, ?_⟩
    have h := congrArg Z17 hQ
    rw [hp2, Z147] at h
    simpa [Z17, Equiv.swap_apply_def,
      Fin.ext_iff] using h
  have h12 : (X 1 - X 2 : Poly4) ∣ P.val := by
    obtain ⟨Q, hQ⟩ := h02
    refine ⟨Z13 Q, ?_⟩
    have h := congrArg Z13 hQ
    rw [hp1, Z105] at h
    simpa [Z13, Equiv.swap_apply_def,
      Fin.ext_iff] using h
  have h13 : (X 1 - X 3 : Poly4) ∣ P.val := by
    obtain ⟨Q, hQ⟩ := h03
    refine ⟨Z13 Q, ?_⟩
    have h := congrArg Z13 hQ
    rw [hp1, Z105] at h
    simpa [Z13, Equiv.swap_apply_def,
      Fin.ext_iff] using h
  have hdvd (i : Fin 4) : Z25 i ∣ P.val := by
    fin_cases i
    · exact h02
    · exact h03
    · exact h12
    · exact h13
  have h := Finset.prod_dvd_of_isRelPrime
    (fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) j _ hij =>
      Z164 hij) (fun i _ => hdvd i)
  simpa [Fin.prod_univ_four, Z25, Z6,
    Matrix.cons_val_two, Matrix.cons_val_three] using h

end Paper170

end
end

end OAI

namespace OAI

/-! The support form, injectivity criterion, and support-space dimension. -/

section

noncomputable section
open scoped BigOperators Classical
open MvPolynomial
namespace Paper170

theorem Z68 {n : ℕ} (node : Fin n → ℝ)
    (hn : Function.Injective node) (J : Z2 n) (a : Z48 J) :
    Z7 (node a.val.1.1) (node a.val.1.2) (node a.val.2.1) (node a.val.2.2)
      Z6 ≠ 0 := by
  rcases (Finset.mem_filter.mp a.property).2 with ⟨_, _, h02, h03, h12, h13, _⟩
  simpa [Z7, Z6, Matrix.cons_val_two, Matrix.cons_val_three] using
    mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (hn.ne h02))
      (sub_ne_zero.mpr (hn.ne h03))) (sub_ne_zero.mpr (hn.ne h12)))
      (sub_ne_zero.mpr (hn.ne h13))

lemma Z165 {n : ℕ} (node : Fin n → ℝ)
    (hn : Function.Injective node) (J : Z2 n) (a : Z48 J) :
    Z91 node J a ≠ 0 := by
  rcases (Finset.mem_filter.mp a.property).2 with ⟨h01, h23, _, _, _, _, hJ⟩
  have hc := Z68 node hn J a
  have hf : Z7 (node a.val.1.1) (node a.val.1.2) (node a.val.2.1)
      (node a.val.2.2) Z34 ≠ 0 := by
    simpa [Z34, Z7, Matrix.cons_val_two, Matrix.cons_val_three] using
      mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (hn.ne (ne_of_lt h01)))
        (sub_ne_zero.mpr (hn.ne (ne_of_lt h23)))) hc
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hJ
    (Z77 node hn _)) (Z77 node hn _))
      (Z77 node hn _)) (Z77 node hn _)) hf

theorem Z112 {n : ℕ} (node : Fin n → ℝ)
    (hn : Function.Injective node) (J : Z2 n) :
    (Z44 node J).Nondegenerate := by
  apply LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.mpr
  rw [Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun a _ => Z165 node hn J a

theorem Z214 {ι : Type*} [Fintype ι]
    (B : LinearMap.BilinForm ℝ (ι → ℝ)) (hB : B.Nondegenerate)
    (W : Submodule ℝ (ι → ℝ)) (hW : W ≤ B.orthogonal W) :
    2 * Module.finrank ℝ W ≤ Fintype.card ι := by
  have hle := Submodule.finrank_mono hW
  rw [LinearMap.BilinForm.finrank_orthogonal hB] at hle
  have hdim := Submodule.finrank_le W
  have hv : Module.finrank ℝ (ι → ℝ) = Fintype.card ι := by simp
  rw [hv] at hle hdim
  omega

end Paper170

end
end

section

noncomputable section
namespace Paper170

@[simp] lemma Z192 (x u y v : ℝ) (P Q : Poly4) :
    Z7 x u y v (P * Q) = Z7 x u y v P * Z7 x u y v Q :=
  map_mul (MvPolynomial.aeval ![x, u, y, v]) P Q

lemma Z69 {n s : ℕ} (hs : 2 ≤ s)
    (node : Fin n → ℝ) (hn : Function.Injective node) (J : Z2 n)
    (hdiv : ∀ P : Z0 s,
      Z4 s node J P = 0 → Z6 ∣ P.val) :
    Function.Injective (Z4 s node J) := by
  have hzero : ∀ d (P : Z0 s), P.val.degreeOf 0 = d →
      Z4 s node J P = 0 → P.val = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro P hd hP
      by_contra hP0
      obtain ⟨Q, hQ0, heq, hQmem, _, hQdeg⟩ := Z220 s hs P.val
        P.property hP0 (hdiv P hP)
      have hQ : Z4 s node J ⟨Q, hQmem⟩ = 0 := by
        funext a
        have hp := congrFun hP a
        change Z7 (node a.val.1.1) (node a.val.1.2)
          (node a.val.2.1) (node a.val.2.2) P.val = 0 at hp
        rw [heq, Z192] at hp
        exact (mul_eq_zero.mp hp).resolve_left (Z68 node hn J a)
      exact hQ0 (ih (Q.degreeOf 0) (by omega) ⟨Q, hQmem⟩ rfl hQ)
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro P hP
  exact Subtype.ext (hzero _ P rfl hP)

end Paper170

end
end

section

noncomputable section
namespace Paper170

lemma Z67 {n s : ℕ} (hs : 2 ≤ s)
    (node : Fin n → ℝ) (hn : Function.Injective node) (J : Z2 n)
    (hi : Function.Injective (Z4 s node J))
    (ho : ∀ P Q : Z0 s,
      Z44 node J (Z4 s node J P) (Z4 s node J Q) = 0) :
    2 * (Nat.choose s 2) ^ 2 ≤ (Z50 J).card := by
  let := Z189 s
  let f := Z4 s node J
  have hr : f.range ≤ (Z44 node J).orthogonal f.range := by
    rintro _ ⟨P, rfl⟩ _ ⟨Q, rfl⟩
    exact ho Q P
  have hd := Z214 (Z44 node J)
    (Z112 node hn J) f.range hr
  have he : Module.finrank ℝ f.range = Module.finrank ℝ (Z0 s) :=
    (LinearEquiv.ofInjective f hi).finrank_eq.symm
  rw [he, Z153 s hs, Fintype.card_coe] at hd
  exact hd

end Paper170

end
end

end OAI

namespace OAI

/-! Isotropic evaluation image and order-pairing identities. -/

section

noncomputable section
open scoped BigOperators Classical
open MvPolynomial
namespace Paper170

theorem Z135 (P : Poly4) (x u y v : ℝ) :
    Z7 x u y v (Z13 P) = Z7 u x y v P := by
  change aeval ![x, u, y, v] (rename (Equiv.swap (0 : Fin 4) 1) P) = aeval ![u, x, y, v] P
  rw [aeval_rename]
  congr 2
  funext i
  fin_cases i <;> simp [Equiv.swap_apply_def]

theorem Z119 (P : Poly4) (x u y v : ℝ) :
    Z7 x u y v (Z17 P) = Z7 x u v y P := by
  change aeval ![x, u, y, v] (rename (Equiv.swap (2 : Fin 4) 3) P) = aeval ![x, u, v, y] P
  rw [aeval_rename]
  congr 2
  funext i
  fin_cases i <;> simp [Equiv.swap_apply_def]

theorem Z59 (x u y v : ℝ) :
    Z7 x u y v Z34 =
      (x - u) * (y - v) * (x - y) * (x - v) * (u - y) * (u - v) := by
  simp [Z7, Z34, Z6]
  ring

def Z29 {n : ℕ} (node : Fin n → ℝ) (J : Z2 n) (P Q : Poly4)
    (i p k q : Fin n) : ℝ :=
  J i p k q * Z5 node i * Z5 node p * Z5 node k * Z5 node q *
    Z7 (node i) (node p) (node k) (node q) Z34 *
    Z7 (node i) (node p) (node k) (node q) P *
    Z7 (node i) (node p) (node k) (node q) Q

theorem Z215 {n s : ℕ} (node : Fin n → ℝ) (J : Z2 n)
    (hJ : ∀ i p k q, J p i k q = -J i p k q) (P Q : Z0 s)
    (i p k q : Fin n) :
    Z29 node J P.val Q.val p i k q = Z29 node J P.val Q.val i p k q := by
  have hp := ((Z3 s P.val).mp P.property).2.1
  have hq := ((Z3 s Q.val).mp Q.property).2.1
  have hep := Z135 P.val (node i) (node p) (node k) (node q)
  have heq := Z135 Q.val (node i) (node p) (node k) (node q)
  rw [hp] at hep
  rw [hq] at heq
  unfold Z29
  rw [hJ i p k q, ← hep, ← heq]
  simp only [Z59]
  ring

theorem Z209 {n s : ℕ} (node : Fin n → ℝ) (J : Z2 n)
    (hJ : ∀ i p k q, J i p q k = -J i p k q) (P Q : Z0 s)
    (i p k q : Fin n) :
    Z29 node J P.val Q.val i p q k = Z29 node J P.val Q.val i p k q := by
  have hp := ((Z3 s P.val).mp P.property).2.2
  have hq := ((Z3 s Q.val).mp Q.property).2.2
  have hep := Z119 P.val (node i) (node p) (node k) (node q)
  have heq := Z119 Q.val (node i) (node p) (node k) (node q)
  rw [hp] at hep
  rw [hq] at heq
  unfold Z29
  rw [hJ i p k q, ← hep, ← heq]
  simp only [Z59]
  ring

theorem Z80 {n : ℕ} (node : Fin n → ℝ) (J : Z2 n)
    (P Q : Poly4) (i p k q : Fin n)
    (h : i = p ∨ k = q ∨ i = k ∨ i = q ∨ p = k ∨ p = q ∨ J i p k q = 0) :
    Z29 node J P Q i p k q = 0 := by
  rcases h with h | h | h | h | h | h | h <;>
    simp [Z29, Z59, h]

theorem Z210 {n : ℕ} (J : Z2 n)
    (f : Fin n → Fin n → Fin n → Fin n → ℝ)
    (hzero : ∀ i p k q, i = k ∨ i = q ∨ p = k ∨ p = q ∨ J i p k q = 0 → f i p k q = 0) :
    (∑ a : Z48 J, f a.val.1.1 a.val.1.2 a.val.2.1 a.val.2.2) =
      Z23 (fun i p => Z23 (f i p)) := by
  let F (a : (Fin n × Fin n) × (Fin n × Fin n)) := f a.1.1 a.1.2 a.2.1 a.2.2
  change (∑ a : Z48 J, F a.val) = _
  rw [Finset.sum_coe_sort (Z50 J) F]
  simp only [Z50, Finset.sum_filter, Fintype.sum_prod_type, Z23, F]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro p _
  by_cases hip : i < p
  · simp only [hip, true_and, ite_true]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro q _
    by_cases hkq : k < q
    · simp only [hkq, true_and, ite_true]
      by_cases hgood : i ≠ k ∧ i ≠ q ∧ p ≠ k ∧ p ≠ q ∧ J i p k q ≠ 0
      · simp [hgood]
      · have hz : f i p k q = 0 := hzero i p k q (by tauto)
        simp [hz]
    · simp [hkq]
  · simp [hip]

theorem Z106 {n s : ℕ} (node : Fin n → ℝ)
    (J : Z2 n) (P Q : Z0 s) :
    Z44 node J (Z4 s node J P) (Z4 s node J Q) =
      Z23 (fun i p => Z23 (Z29 node J P.val Q.val i p)) := by
  calc
    _ = ∑ a : Z48 J, Z29 node J P.val Q.val
        a.val.1.1 a.val.1.2 a.val.2.1 a.val.2.2 := by
      simp only [Z44, Matrix.toBilin'_apply, Matrix.diagonal_apply,
        mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      apply Finset.sum_congr rfl
      intro a _
      change Z7 _ _ _ _ P.val * Z91 node J a * Z7 _ _ _ _ Q.val = _
      unfold Z91 Z29
      ring
    _ = _ := Z210 J _ (fun i p k q h =>
      Z80 node J P.val Q.val i p k q (Or.inr (Or.inr h)))

theorem Z201 {s : ℕ} (hs : 2 ≤ s) (P Q : Z0 s) :
    P.val * Q.val * Z34 ∈ box4 (2 * s - 1) := by
  apply (Z40 _ _).mpr
  intro i
  have hΔ : Z34.degreeOf i ≤ 3 := by
    have h := Z22
      (Z22 (Z35 0 1 i) (Z35 2 3 i))
      (le_of_eq (Z72.2.2.2 i))
    fin_cases i <;> norm_num [Z34] at h ⊢ <;> exact h
  have hp := ((Z3 s P.val).mp P.property).1 i
  have hq := ((Z3 s Q.val).mp Q.property).1 i
  exact (Z22 (Z22 hp hq) hΔ).trans (by omega)

theorem Z166 {n s : ℕ} (node : Fin n → ℝ) (J : Z2 n)
    (hfirst : ∀ i p k q, J p i k q = -J i p k q)
    (hsecond : ∀ i p k q, J i p q k = -J i p k q)
    (P Q : Z0 s) :
    Z24 node J (P.val * Q.val * Z34) =
      4 * Z44 node J (Z4 s node J P) (Z4 s node J Q) := by
  rw [Z106]
  have hterm : Z24 node J (P.val * Q.val * Z34) =
      ∑ i, ∑ p, ∑ k, ∑ q, Z29 node J P.val Q.val i p k q := by
    unfold Z24
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro q _
    rw [Z192, Z192]
    unfold Z29
    ring
  rw [hterm]
  exact Z218 _ (Z215 node J hfirst P Q)
    (Z209 node J hsecond P Q)
    (fun i k q => Z80 node J P.val Q.val i i k q (Or.inl rfl))
    (fun i p k => Z80 node J P.val Q.val i p k k (Or.inr (Or.inl rfl)))

theorem Z148 {s : ℕ} (hs : 2 ≤ s) (node : Fin (2 * s + 1) → ℝ)
    (_hnode : Function.Injective node) (J : Z2 (2 * s + 1))
    (_orders : ∀ i : Fin (2 * s + 1), LinearOrder {j : Fin (2 * s + 1) // j ≠ i})
    (_hloopLeft : ∀ i k q, J i i k q = 0)
    (_hloopRight : ∀ i p k, J i p k k = 0)
    (hreverseLeft : ∀ i p k q, J p i k q = -J i p k q)
    (hreverseRight : ∀ i p k q, J i p q k = -J i p k q)
    (_hskew : ∀ i p k q, J k q i p = -J i p k q)
    (_hlocal : ∀ i (p q : {j : Fin (2 * s + 1) // j ≠ i}),
      J i p.val i q.val = Z38 (_orders i) p q)
    (htests : ∀ H ∈ box4 (2 * s - 1), Z24 node J H = 0)
    (P Q : Z0 s) :
    Z44 node J (Z4 s node J P) (Z4 s node J Q) = 0 := by
  have h := htests _ (Z201 hs P Q)
  rw [Z166 node J hreverseLeft hreverseRight P Q] at h
  linarith

end Paper170

end
end

section

noncomputable section
open scoped BigOperators Classical
namespace Paper170

end Paper170

end
end

end OAI

namespace OAI

/-! Even triangular interpolation and unisolvence. -/

section

/-! The even two-triangle set, as actual ordered interpolation coordinates. -/
noncomputable section
namespace Paper170

theorem Z26 (s : ℕ) (p q : Fin (2*s)) :
    (p,q) ∈ Z32 s ↔
      (p.val < s ∧ q < p) ∨ (s ≤ p.val ∧ p < q) := by
  simp [Z32]

def Z167 (s : ℕ) :
    Z11 s ≃ ↥((Finset.univ : Finset (Fin s)).offDiag) where
  toFun pq := by
    obtain ⟨⟨p,q⟩, hpq⟩ := pq
    have hpq := (Z26 s p q).mp hpq
    by_cases h : p.val < s
    · exact ⟨(⟨p.val, h⟩, ⟨q.val, by rcases hpq with hq | hq <;> omega⟩), by
        simp only [Finset.mem_offDiag, Finset.mem_univ, true_and, ne_eq, Fin.mk.injEq]
        rcases hpq with hq | hq <;> omega⟩
    · exact ⟨(⟨p.val-s, by omega⟩, ⟨q.val-s, by omega⟩), by
        simp only [Finset.mem_offDiag, Finset.mem_univ, true_and, ne_eq, Fin.mk.injEq]
        rcases hpq with hq | hq <;> omega⟩
  invFun pq := by
    obtain ⟨⟨p,q⟩, hpq⟩ := pq
    have hpq : p ≠ q := (Finset.mem_offDiag.mp hpq).2.2
    by_cases h : q < p
    · exact ⟨(⟨p.val, by omega⟩, ⟨q.val, by omega⟩),
        (Z26 s _ _).mpr (Or.inl ⟨p.isLt,h⟩)⟩
    · exact ⟨(⟨p.val+s, by omega⟩, ⟨q.val+s, by omega⟩),
        (Z26 s _ _).mpr (Or.inr ⟨by change s ≤ p.val+s; omega,by
          have hpq := Fin.val_ne_of_ne hpq
          change p.val+s < q.val+s
          omega⟩)⟩
  left_inv pq := by
    obtain ⟨⟨p,q⟩, hpq⟩ := pq
    have hpq := (Z26 s p q).mp hpq
    apply Subtype.ext
    dsimp
    split_ifs with h h' h'
    · rfl
    · change ¬q.val < p.val at h'
      simp only [Fin.lt_def] at hpq
      omega
    · change q.val-s < p.val-s at h'
      simp only [Fin.lt_def] at hpq
      omega
    · apply Prod.ext <;> apply Fin.ext <;> dsimp <;>
        simp only [Fin.lt_def] at hpq <;> omega
  right_inv pq := by
    obtain ⟨⟨p,q⟩, hpq⟩ := pq
    apply Subtype.ext
    dsimp
    split_ifs with h h' h'
    · rfl
    · change ¬p.val < s at h'
      omega
    · change p.val+s < s at h'
      omega
    · apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega

theorem Z221 (s : ℕ) : (Z32 s).card = s*(s-1) := by
  have hc := Fintype.card_congr (Z167 s)
  simp only [Z11, Fintype.card_coe] at hc
  rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin] at hc
  simpa only [Nat.mul_sub_left_distrib, mul_one] using hc

end Paper170

end
end

section

/-! Even-node interpolation by adjoining one fresh node to the checked odd-node theorem. -/
noncomputable section
open PolynomialModule
open Zarankiewicz
namespace Paper170

theorem Z158 {r s : ℕ} {P : Z53} (hP : Z47 r s P) (t : ℝ) :
    Z47 (r+1) s (Z36 t P) := by
  refine ⟨Z194 t hP.1, ?_⟩
  intro a
  cases a with
  | zero =>
    rw [Z219]
    exact (Z86 s).smul_mem _ (hP.2 0)
  | succ a =>
    rw [Z51]
    exact Z231 (hP.2 a) ((Z86 s).smul_mem _ (hP.2 (a+1)))

theorem Z120 {n : ℕ} (r : Fin (n+1)) (node : Fin n → ℝ)
    (hn : Function.Injective node) (t : ℝ) (ht : ∀i, node i ≠ t) :
    Function.Injective (Fin.insertNth r t node) := by
  intro a b
  refine Fin.succAboveCases r ?_ (fun a => ?_) a
  · refine Fin.succAboveCases r ?_ (fun b => ?_) b
    · intro
      rfl
    · simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      intro h
      exact (ht b h.symm).elim
  · refine Fin.succAboveCases r ?_ (fun b => ?_) b
    · simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      intro h
      exact (ht a h).elim
    · simp only [Fin.insertNth_apply_succAbove]
      intro h
      exact congrArg r.succAbove (hn h)

theorem Z81 (s : ℕ) (node : Fin (2*s+1) → ℝ)
    (hn : Function.Injective node) (P : Z53) (hP : Z47 s s P)
    (hv : ∀a b : Fin (2*s+1),
      (b < a ∧ a.val ≤ s) ∨ (s < a.val ∧ a < b) → Z88 (node a) (node b) P = 0) :
    P = 0 := by
  let x : ℕ → ℝ := fun k => if h : 1 ≤ k ∧ k ≤ 2*s+1 then node ⟨k-1,by omega⟩ else 0
  have hx : Set.InjOn x (Set.Icc 1 (2*s+1)) := by
    intro a ha b hb he
    simp only [Set.mem_Icc] at ha hb
    simp only [x, Z138 ha, Z138 hb] at he
    have := congrArg Fin.val (hn he)
    dsimp at this
    omega
  apply Z184 s x hx P hP
  intro a b hab
  rw [Z54] at hab
  have ha : 1 ≤ a ∧ a ≤ 2*s+1 := by omega
  have hb : 1 ≤ b ∧ b ≤ 2*s+1 := by omega
  simp only [x, Z138 ha, Z138 hb]
  apply hv
  change (b-1 < a-1 ∧ a-1 ≤ s) ∨ (s < a-1 ∧ a-1 < b-1)
  omega

theorem Z121 (s : ℕ) (hs : 2 ≤ s)
    (node : Fin (2*s) → ℝ) (hn : Function.Injective node)
    (P : Z53) (hP : Z47 s (s-1) P)
    (hv : ∀a b, (a,b) ∈ Z32 s → Z88 (node a) (node b) P = 0) : P = 0 := by
  obtain ⟨t,ht⟩ := (Set.finite_range node).exists_notMem
  have hnt : ∀i, node i ≠ t := fun i h => ht ⟨i,h⟩
  let x : Fin (2*s+1) → ℝ := Fin.insertNth (0 : Fin (2*s+1)) t node
  let Q := Z62 (Z36 t (Z62 P))
  have hQ : Z47 s s Q := by
    have hb := Z76 (Z158 (Z76 hP) t)
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ s)] using hb
  have hev (u v : ℝ) : Z88 u v Q = (v-t)*Z88 u v P := by
    simp only [Q, Z205, Z57]
  have hzero : Q = 0 := by
    apply Z81 s x (Z120 _ node hn t hnt) Q hQ
    intro a b
    refine Fin.succAboveCases (0 : Fin (2*s+1)) ?_ (fun a => ?_) a
    · intro h
      have : False := by simp only [Fin.lt_def, Fin.val_zero] at h; omega
      exact this.elim
    · refine Fin.succAboveCases (0 : Fin (2*s+1)) ?_ (fun b => ?_) b
      · intro _
        simp only [hev, x, Fin.insertNth_apply_same, sub_self, zero_mul]
      · intro hab
        simp only [x, Fin.insertNth_apply_succAbove, hev]
        rw [hv a b]
        · exact mul_zero _
        · rw [Z26]
          simp only [Fin.succAbove_zero, Fin.val_succ, Fin.lt_def] at hab
          simp only [Fin.lt_def]
          omega
  have hroot : Z36 t (Z62 P) = 0 := by
    apply Z62.injective
    simpa only [map_zero] using hzero
  have hpzero := Z75 t (s-1) (Z62 P) (Z76 hP).1 hroot
  apply Z62.injective
  simpa only [map_zero] using hpzero

theorem Z113 (s : ℕ) (hs : 2 ≤ s)
    (node : Fin (2*s) → ℝ) (hn : Function.Injective node)
    (P : Z53) (hP : Z47 (s-1) s P)
    (hv : ∀a b, (a,b) ∈ Z32 s → Z88 (node a) (node b) P = 0) : P = 0 := by
  obtain ⟨t,ht⟩ := (Set.finite_range node).exists_notMem
  have hnt : ∀i, node i ≠ t := fun i h => ht ⟨i,h⟩
  let r : Fin (2*s+1) := ⟨s,by omega⟩
  let x : Fin (2*s+1) → ℝ := Fin.insertNth r t node
  have hQ : Z47 s s (Z36 t P) := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ s)] using Z158 hP t
  apply Z75 t (s-1) P hP.1
  apply Z81 s x (Z120 r node hn t hnt) _ hQ
  intro a b
  refine Fin.succAboveCases r ?_ (fun a => ?_) a
  · intro _
    simp only [Z57, x, Fin.insertNth_apply_same, sub_self, zero_mul]
  · refine Fin.succAboveCases r ?_ (fun b => ?_) b
    · intro hab
      have : False := by
        simp only [Fin.lt_def, r] at hab
        omega
      exact this.elim
    · intro hab
      simp only [x, Fin.insertNth_apply_succAbove, Z57]
      rw [hv a b]
      · exact mul_zero _
      · rw [Z26]
        simp only [Fin.lt_def, r, Fin.succAbove, Fin.val_castSucc] at hab
        simp only [Fin.lt_def]
        split_ifs at hab <;> simp only [Fin.val_castSucc, Fin.val_succ] at hab <;> omega

end Paper170

end
end

section

/-! Bijective interpolation on both even-node degree rectangles. -/
noncomputable section
namespace Paper170

theorem Z87 (s : ℕ) (hs : 2 ≤ s)
    (node : Fin (2*s) → ℝ) (hn : Function.Injective node)
    (P : Poly2) (hP : P ∈ Z18 (s-1) (s-2))
    (hv : ∀a b, (a,b) ∈ Z32 s → Z14 (node a) (node b) P = 0) : P = 0 := by
  apply Z39.injective
  rw [map_zero]
  apply Z121 s hs node hn (Z39 P)
  · convert Z102 (s-1) (s-2) P hP using 1 <;> omega
  · intro a b hab
    rw [Z134]
    exact hv a b hab

theorem Z82 (s : ℕ) (hs : 2 ≤ s)
    (node : Fin (2*s) → ℝ) (hn : Function.Injective node)
    (P : Poly2) (hP : P ∈ Z18 (s-2) (s-1))
    (hv : ∀a b, (a,b) ∈ Z32 s → Z14 (node a) (node b) P = 0) : P = 0 := by
  apply Z39.injective
  rw [map_zero]
  apply Z113 s hs node hn (Z39 P)
  · convert Z102 (s-2) (s-1) P hP using 1 <;> omega
  · intro a b hab
    rw [Z134]
    exact hv a b hab

theorem Z43 (s a b : ℕ) (node : Fin (2*s) → ℝ)
    (hdim : (a+1)*(b+1) = s*(s-1))
    (hv : ∀P ∈ Z18 a b,
      (∀i j, (i,j) ∈ Z32 s → Z14 (node i) (node j) P = 0) → P=0) :
    Function.Bijective (Z61 s a b node) := by
  let := Z229 a b
  have hi : Function.Injective (Z61 s a b node) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro P hP
    apply Subtype.ext
    apply hv P.val P.property
    intro i j hij
    exact congrFun hP ⟨(i,j),hij⟩
  refine ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hi⟩
  rw [Z213, Module.finrank_fintype_fun_eq_card]
  have hc : Fintype.card (Z11 s) = s*(s-1) := by
    rw [Fintype.card_coe, Z221]
  rw [hc,hdim]

theorem Z149 (s : ℕ) (hs : 2 ≤ s)
    (node : Fin (2*s) → ℝ) (hn : Function.Injective node) :
    Function.Bijective (Z61 s (s-1) (s-2) node) ∧
      Function.Bijective (Z61 s (s-2) (s-1) node) := by
  constructor
  · apply Z43
    · congr 1 <;> omega
    · exact Z87 s hs node hn
  · apply Z43
    · rw [Nat.mul_comm]
      congr 1 <;> omega
    · exact Z82 s hs node hn

end Paper170

end
end

end OAI

namespace OAI

/-! Triangular evaluation indices, division, and determinant factorization. -/

section

noncomputable section
open scoped Classical
namespace Paper170

end Paper170

end
end

section

/-! The literal row and column elimination used in the even-node proof. -/
noncomputable section
open PolynomialModule Zarankiewicz
namespace Paper170

end Paper170

end
end

section

noncomputable section
open PolynomialModule Zarankiewicz MvPolynomial
namespace Paper170

end Paper170

end
end

end OAI

namespace OAI

/-! Order-detecting interpolation and its kernel. -/

section

/-! The order pairing as a nonzero diagonal pairing on the even two-triangle set. -/
noncomputable section
open scoped BigOperators
namespace Paper170

def Z52 (s : ℕ) (node : Fin (2*s) → ℝ) (a : Z11 s) : ℝ :=
  (if a.val.1.val < s then -1 else 1) * (node a.val.1-node a.val.2) /
    (Zarankiewicz.Z1 node a.val.1 * Zarankiewicz.Z1 node a.val.2)

theorem Z83 (s : ℕ) (node : Fin (2*s) → ℝ)
    (hn : Function.Injective node) (a : Z11 s) : Z52 s node a ≠ 0 := by
  have ha := (Z26 s a.val.1 a.val.2).mp a.property
  have hne : a.val.1 ≠ a.val.2 := by rcases ha with ha | ha; exact ne_of_gt ha.2; exact ne_of_lt ha.2
  unfold Z52
  apply div_ne_zero
  · apply mul_ne_zero
    · split_ifs <;> norm_num
    · exact sub_ne_zero.mpr (hn.ne hne)
  · exact mul_ne_zero (Zarankiewicz.Z56 node hn _)
      (Zarankiewicz.Z56 node hn _)

theorem Z227 (s : ℕ) (node : Fin (2*s) → ℝ) (p q : Fin (2*s)) :
    (Z38 inferInstance p q + (if p.val < s then -(1/2) else 1/2)) * (node p-node q) =
      if (p,q) ∈ Z32 s then
        (if p.val < s then -1 else 1) * (node p-node q) else 0 := by
  rcases lt_trichotomy p q with hpq | rfl | hqp
  · have hqp := not_lt_of_ge (le_of_lt hpq)
    by_cases hp : p.val < s <;>
      simp [Z38, hpq, hqp, Z26, hp, not_lt.mp]
    ring
  · simp [Z38]
  · have hpq := not_lt_of_ge (le_of_lt hqp)
    by_cases hp : p.val < s <;>
      simp [Z38, hpq, hqp, Z26, hp, not_lt.mp]
    ring

theorem Z108 (s : ℕ) (hs : 2 ≤ s)
    (node : Fin (2*s) → ℝ) (hn : Function.Injective node) (A B : Poly2)
    (hA : A ∈ Z18 (s-1) (s-2)) (hB : B ∈ Z18 (s-2) (s-1)) :
    Z21 node inferInstance A B = ∑ a : Z11 s,
      Z52 s node a * Z14 (node a.val.1) (node a.val.2) A *
        Z14 (node a.val.1) (node a.val.2) B := by
  have hshift := Z128 s hs (by simp) node hn (Z38 inferInstance)
    (fun p => if p.val < s then -(1/2) else 1/2) (fun _ => 0) A B hA hB
  simp only [add_zero] at hshift
  rw [Z21, ← hshift]
  let F (a : Fin (2*s) × Fin (2*s)) : ℝ :=
    (if a.1.val < s then -1 else 1) * (node a.1-node a.2) /
      (Zarankiewicz.Z1 node a.1 * Zarankiewicz.Z1 node a.2) *
      Z14 (node a.1) (node a.2) A * Z14 (node a.1) (node a.2) B
  change _ = ∑ a : Z11 s, F a.val
  calc
    _ = ∑ a ∈ Z32 s, F a := by
      unfold Z15
      simp_rw [Z227]
      rw [Z32, Finset.sum_filter, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro q _
      by_cases ha : (p,q) ∈ Z32 s
      · have hh := (Z26 s p q).mp ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Z203 hh, F]
      · have hh := (Z26 s p q).not.mp ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Z137 hh, zero_div, zero_mul]
    _ = ∑ a : Z11 s, F a.val := (Finset.sum_coe_sort (Z32 s) F).symm

theorem Z193 {ι κ : Type*} [Fintype ι] [Fintype κ]
    (node : ι → ℝ) (e : κ ≃ ι) (p : κ) :
    Zarankiewicz.Z1 (node ∘ e) p = Zarankiewicz.Z1 node (e p) := by
  classical
  have h : Zarankiewicz.Z46 (node ∘ e) = Zarankiewicz.Z46 node := by
    unfold Zarankiewicz.Z46
    exact e.prod_comp (fun i => (Polynomial.X-Polynomial.C (node i) : Polynomial ℝ))
  simp only [Zarankiewicz.Z1, h, Function.comp_apply]

theorem Z202 {ι κ : Type*} [Fintype ι] [Fintype κ]
    (node : ι → ℝ) (e : κ ≃ ι) (K : ι → ι → ℝ) (A B : Poly2) :
    Z15 (node ∘ e) (fun p q => K (e p) (e q)) A B = Z15 node K A B := by
  unfold Z15
  simp_rw [Z193, Function.comp_apply]
  let F (p q : ι) : ℝ := K p q * (node p-node q) /
    (Zarankiewicz.Z1 node p*Zarankiewicz.Z1 node q) *
    Z14 (node p) (node q) A * Z14 (node p) (node q) B
  change (∑p : κ, ∑q : κ, F (e p) (e q)) = ∑p : ι, ∑q : ι, F p q
  calc
    _ = ∑p : κ, ∑q : ι, F (e p) q := by
      apply Finset.sum_congr rfl
      intro p _
      exact e.sum_comp (F (e p))
    _ = _ := e.sum_comp (fun p => ∑q, F p q)

theorem Z109 {ι κ : Type*} [Fintype ι] [Fintype κ]
    [LinearOrder ι] [LinearOrder κ] (node : ι → ℝ) (e : κ ≃o ι) (A B : Poly2) :
    Z21 (node ∘ e) inferInstance A B = Z21 node inferInstance A B := by
  have h : (fun p q => Z38 inferInstance (e p) (e q)) = Z38 (inferInstance : LinearOrder κ) := by
    funext p q
    simp only [Z38, e.lt_iff_lt]
  rw [Z21, ← h]
  exact Z202 node e.toEquiv _ A B

end Paper170

end
end

section

/-! Nonsingularity of the weighted half-order pairing for every node order. -/
noncomputable section
open scoped BigOperators
namespace Paper170

theorem Z122 (s : ℕ) (hs : 2 ≤ s)
    (node : Fin (2*s) → ℝ) (hn : Function.Injective node) :
    (∀ A ∈ Z18 (s-1) (s-2),
      (∀ B ∈ Z18 (s-2) (s-1), Z21 node inferInstance A B = 0) → A=0) ∧
    (∀ B ∈ Z18 (s-2) (s-1),
      (∀ A ∈ Z18 (s-1) (s-2), Z21 node inferInstance A B = 0) → B=0) := by
  classical
  obtain ⟨hfirst,hsecond⟩ := Z149 s hs node hn
  constructor
  · intro A hA hz
    apply Z87 s hs node hn A hA
    intro i j hij
    let a : Z11 s := ⟨(i,j),hij⟩
    obtain ⟨B,hB⟩ := hsecond.surjective (Pi.single a (1:ℝ))
    have he (b : Z11 s) : Z14 (node b.val.1) (node b.val.2) B.val =
        (Pi.single a (1:ℝ) : Z11 s → ℝ) b := congrFun hB b
    have hzero := hz B.val B.property
    rw [Z108 s hs node hn A B.val hA B.property] at hzero
    simp_rw [he] at hzero
    have hv : Z52 s node a * Z14 (node i) (node j) A = 0 := by
      simpa [Pi.single_apply, mul_ite, a] using hzero
    exact (mul_eq_zero.mp hv).resolve_left (Z83 s node hn a)
  · intro B hB hz
    apply Z82 s hs node hn B hB
    intro i j hij
    let a : Z11 s := ⟨(i,j),hij⟩
    obtain ⟨A,hA⟩ := hfirst.surjective (Pi.single a (1:ℝ))
    have he (b : Z11 s) : Z14 (node b.val.1) (node b.val.2) A.val =
        (Pi.single a (1:ℝ) : Z11 s → ℝ) b := congrFun hA b
    have hzero := hz A.val A.property
    rw [Z108 s hs node hn A.val B A.property hB] at hzero
    simp_rw [he] at hzero
    have hv : Z52 s node a * Z14 (node i) (node j) B = 0 := by
      simpa [Pi.single_apply, mul_ite, ite_mul, a] using hzero
    exact (mul_eq_zero.mp hv).resolve_left (Z83 s node hn a)

theorem Z154 {ι : Type*} [Fintype ι]
    (s : ℕ) (hs : 2 ≤ s) (hc : Fintype.card ι = 2*s)
    (node : ι → ℝ) (hn : Function.Injective node) (order : LinearOrder ι) :
    (∀ A ∈ Z18 (s-1) (s-2),
      (∀ B ∈ Z18 (s-2) (s-1), Z21 node order A B = 0) → A=0) ∧
    (∀ B ∈ Z18 (s-2) (s-1),
      (∀ A ∈ Z18 (s-1) (s-2), Z21 node order A B = 0) → B=0) := by
  let := order
  let e : Fin (2*s) ≃o ι := Fintype.orderIsoFinOfCardEq ι hc
  obtain ⟨hfirst,hsecond⟩ := Z122 s hs (node ∘ e) (hn.comp e.injective)
  constructor
  · intro A hA hz
    apply hfirst A hA
    intro B hB
    rw [Z109 node e]
    exact hz B hB
  · intro B hB hz
    apply hsecond B hB
    intro A hA
    rw [Z109 node e]
    exact hz A hA

theorem Z236 {ι : Type*} [Fintype ι]
    (s : ℕ) (hs : 2 ≤ s) (hc : Fintype.card ι = 2*s)
    (node : ι → ℝ) (hn : Function.Injective node) (order : LinearOrder ι)
    (A : Poly2) (hA : A ∈ Z18 (s-2) (s-2))
    (hzero : ∀ B ∈ Z18 (s-1) (s-1), Z21 node order A B = 0) : A=0 := by
  apply (Z154 s hs hc node hn order).1 A
  · rw [Z27] at hA ⊢
    exact ⟨hA.1.trans (by omega), hA.2⟩
  · intro B hB
    apply hzero B
    rw [Z27] at hB ⊢
    exact ⟨hB.1.trans (by omega), hB.2⟩

end Paper170

end
end

end OAI

namespace OAI

/-! Vertex specialization, local interpolation tests, and kernel vanishing. -/

section

/-! Evaluation symmetries and genuine degree bounds after fixing a vertex. -/
noncomputable section
open scoped BigOperators
namespace Paper170

theorem Z222 (P : Poly4) (x u y v : ℝ) :
    Z7 x u y v (Z13 P) = Z7 u x y v P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [Z13, Z7]
  | add P Q hP hQ => simpa using congrArg₂ (·+·) hP hQ
  | mul_X P i hP =>
    simp only [Z13, AlgHom.toLinearMap_apply, map_mul, MvPolynomial.rename_X] at hP ⊢
    change MvPolynomial.aeval ![x,u,y,v] _ = MvPolynomial.aeval ![u,x,y,v] _
    change MvPolynomial.aeval ![x,u,y,v] _ = MvPolynomial.aeval ![u,x,y,v] _ at hP
    simp only [map_mul]
    rw [hP]
    fin_cases i <;> simp [Equiv.swap_apply_def, Fin.ext_iff]

theorem Z216 (P : Poly4) (x u y v : ℝ) :
    Z7 x u y v (Z17 P) = Z7 x u v y P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [Z17, Z7]
  | add P Q hP hQ => simpa using congrArg₂ (·+·) hP hQ
  | mul_X P i hP =>
    simp only [Z17, AlgHom.toLinearMap_apply, map_mul, MvPolynomial.rename_X] at hP ⊢
    change MvPolynomial.aeval ![x,u,y,v] _ = MvPolynomial.aeval ![x,u,v,y] _
    change MvPolynomial.aeval ![x,u,y,v] _ = MvPolynomial.aeval ![x,u,v,y] _ at hP
    simp only [map_mul]
    rw [hP]
    fin_cases i <;> simp [Equiv.swap_apply_def, Fin.ext_iff]

theorem Z123 (x : ℝ) (m : Fin 4 →₀ ℕ) (c : ℝ) :
    Z8 x (MvPolynomial.monomial m c) =
      MvPolynomial.C (c*x^m 0*x^m 2) * MvPolynomial.X 0^m 1 * MvPolynomial.X 1^m 3 := by
  simp only [Z8, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  rw [Finsupp.prod_fintype]
  · simp [Fin.prod_univ_four]
    ring
  · intro i
    simp

theorem Z114 (s : ℕ) (P : Z0 s) (x : ℝ) :
    Z8 x P.val ∈ Z18 (s-2) (s-2) := by
  have hp := ((Z3 s P.val).mp P.property).1
  have hb (k : Fin 2) : (Z8 x P.val).degreeOf k ≤ s-2 := by
    rw [P.val.as_sum, map_sum]
    apply (MvPolynomial.degreeOf_sum_le k _ _).trans
    apply Finset.sup_le
    intro m hm
    rw [Z123]
    have h1 := MvPolynomial.degreeOf_le_iff.mp (hp 1) m hm
    have h3 := MvPolynomial.degreeOf_le_iff.mp (hp 3) m hm
    have hmul := MvPolynomial.degreeOf_mul_le k
      (MvPolynomial.C (P.val.coeff m*x^m 0*x^m 2)*MvPolynomial.X 0^m 1)
      (MvPolynomial.X 1^m 3)
    have hC := MvPolynomial.degreeOf_C_mul_le (MvPolynomial.X 0^m 1 : Poly2) k
      (P.val.coeff m*x^m 0*x^m 2)
    have hpow0 := MvPolynomial.degreeOf_pow_le k (MvPolynomial.X 0 : Poly2) (m 1)
    have hpow1 := MvPolynomial.degreeOf_pow_le k (MvPolynomial.X 1 : Poly2) (m 3)
    fin_cases k <;> norm_num [MvPolynomial.degreeOf_X, Fin.ext_iff] at hpow0 hpow1 hmul hC ⊢ <;> omega
  exact (Z27 _ _ _).mpr ⟨hb 0,hb 1⟩

theorem Z178 {n : ℕ} (node : Fin n → ℝ) (i : Fin n) :
    Zarankiewicz.Z46 (fun p : {j : Fin n // j ≠ i} => node p.val) =
      Z37 node i := by
  classical
  unfold Zarankiewicz.Z46 Z37
  exact (Finset.prod_subtype (Finset.univ.erase i) (by simp)
    (fun j => Polynomial.X-Polynomial.C (node j))).symm

theorem Z136 {n : ℕ} (node : Fin n → ℝ) (hn : Function.Injective node)
    (i : Fin n) (p : {j : Fin n // j ≠ i}) :
    Z5 (fun q : {j : Fin n // j ≠ i} => node q.val) p =
      (node p.val-node i)*Z5 node p.val := by
  classical
  rw [Z212 node hn i p.val p.property.symm]
  unfold Z5 Zarankiewicz.Z1
  rw [Z178]

theorem Z241 {n : ℕ} (i : Fin n) (f : Fin n → ℝ) (hi : f i=0) :
    (∑j, f j) = ∑j : {j : Fin n // j ≠ i}, f j.val := by
  classical
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), hi, add_zero]
  exact Finset.sum_subtype (Finset.univ.erase i) (by simp) f

end Paper170

end
end

section

/-! The kernel vanishes on every orientation of an independent supported edge pair. -/
noncomputable section
namespace Paper170

theorem Z45 {n s : ℕ} (node : Fin n → ℝ) (J : Z2 n)
    (P : Z0 s) (hP : Z4 s node J P = 0)
    {i p k q : Fin n} (hip : i<p) (hkq : k<q) (hik : i≠k) (hiq : i≠q)
    (hpk : p≠k) (hpq : p≠q) (hJ : J i p k q ≠ 0) :
    Z7 (node i) (node p) (node k) (node q) P.val = 0 := by
  classical
  let a : Z48 J := ⟨((i,p),(k,q)), by
    simp only [Z50, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hip,hkq,hik,hiq,hpk,hpq,hJ⟩⟩
  exact congrFun hP a

theorem Z130 {n s : ℕ} (node : Fin n → ℝ) (J : Z2 n)
    (hreverseLeft : ∀i p k q, J p i k q = -J i p k q)
    (hreverseRight : ∀i p k q, J i p q k = -J i p k q)
    (P : Z0 s) (hP : Z4 s node J P = 0)
    {i p k q : Fin n} (hip : i≠p) (hkq : k≠q) (hik : i≠k) (hiq : i≠q)
    (hpk : p≠k) (hpq : p≠q) (hJ : J i p k q ≠ 0) :
    Z7 (node i) (node p) (node k) (node q) P.val = 0 := by
  have hsym := (Z3 s P.val).mp P.property
  have he1 (x u y v : ℝ) : Z7 x u y v P.val = Z7 u x y v P.val := by
    rw [← Z222, hsym.2.1]
  have he2 (x u y v : ℝ) : Z7 x u y v P.val = Z7 x u v y P.val := by
    rw [← Z216, hsym.2.2]
  rcases lt_or_gt_of_ne hip with hip | hpi
  · rcases lt_or_gt_of_ne hkq with hkq | hqk
    · exact Z45 node J P hP hip hkq hik hiq hpk hpq hJ
    · rw [he2]
      apply Z45 node J P hP hip hqk hiq hik hpq hpk
      rw [hreverseRight i p k q]
      exact neg_ne_zero.mpr hJ
  · rw [he1]
    rcases lt_or_gt_of_ne hkq with hkq | hqk
    · apply Z45 node J P hP hpi hkq hpk hpq hik hiq
      rw [hreverseLeft i p k q]
      exact neg_ne_zero.mpr hJ
    · rw [he2]
      apply Z45 node J P hP hpi hqk hpq hpk hiq hik
      rw [hreverseLeft i p q k, hreverseRight i p k q, neg_neg]
      exact hJ

end Paper170

end
end

section

/-! The local test polynomial reduces the global tensor sum to its adjacent-edge pairings. -/
noncomputable section
open scoped BigOperators
namespace Paper170

theorem Z179 (x u y v : ℝ) (i : Fin 4) (U : Polynomial ℝ) :
    Z7 x u y v (Z74 i U) = U.eval (![x,u,y,v] i) := by
  change MvPolynomial.aeval ![x,u,y,v] (Polynomial.aeval (MvPolynomial.X i) U) = _
  rw [← Polynomial.aeval_algHom_apply]
  simp

theorem Z168 (x u y v : ℝ) (B : Poly2) :
    Z7 x u y v (Z90 1 3 B) = Z14 u v B := by
  have h : (MvPolynomial.aeval ![x,u,y,v]).comp
      (MvPolynomial.aeval ![MvPolynomial.X 1,MvPolynomial.X 3] : Poly2 →ₐ[ℝ] Poly4) =
      MvPolynomial.aeval ![u,v] := by
    ext i
    fin_cases i <;> simp
  exact congrArg (fun f : Poly2 →ₐ[ℝ] ℝ => f B) h

theorem Z28 (x u y v : ℝ) (P : Poly4)
    (U V : Polynomial ℝ) (B : Poly2) :
    Z7 x u y v (Z12 P U V B) =
      Z7 x u y v P * (u-v) * (u-y) * (v-x) *
        U.eval x * V.eval y * Z14 u v B := by
  have hm (Q R : Poly4) : Z7 x u y v (Q*R) = Z7 x u y v Q*Z7 x u y v R :=
    map_mul (MvPolynomial.aeval ![x,u,y,v]) Q R
  simp only [Z12, hm, Z179, Z168]
  simp [Z7]

def Z9 {n : ℕ} (node : Fin n → ℝ) (J : Z2 n) (H : Poly4)
    (i p k q : Fin n) : ℝ :=
  J i p k q * Z5 node i * Z5 node p * Z5 node k * Z5 node q *
    Z7 (node i) (node p) (node k) (node q) H

theorem Z124 {n s : ℕ} (node : Fin n → ℝ) (J : Z2 n)
    (hloopLeft : ∀i k q, J i i k q=0) (hloopRight : ∀i p k, J i p k k=0)
    (hreverseLeft : ∀i p k q, J p i k q = -J i p k q)
    (hreverseRight : ∀i p k q, J i p q k = -J i p k q)
    (P : Z0 s) (hP : Z4 s node J P=0)
    (U V : Polynomial ℝ) (B : Poly2) (i p k q : Fin n) (hik : i≠k) :
    Z9 node J (Z12 P.val U V B) i p k q = 0 := by
  by_cases hip : i=p
  · subst p
    simp [Z9, hloopLeft]
  by_cases hkq : k=q
  · subst q
    simp [Z9, hloopRight]
  by_cases hpq : p=q
  · subst q
    simp [Z9, Z28]
  by_cases hpk : p=k
  · subst k
    simp [Z9, Z28]
  by_cases hiq : i=q
  · subst q
    simp [Z9, Z28]
  by_cases hJ : J i p k q=0
  · simp [Z9, hJ]
  have hz := Z130 node J hreverseLeft hreverseRight P hP
    hip hkq hik hiq hpk hpq hJ
  simp [Z9, Z28, hz]

theorem Z169 {ι : Type*} [Fintype ι] (node : ι → ℝ)
    (order : LinearOrder ι) (A B : Poly2) :
    Z21 node order A B = ∑p, ∑q,
      Z38 order p q * (node p-node q) * Z5 node p * Z5 node q *
        Z14 (node p) (node q) A * Z14 (node p) (node q) B := by
  simp only [Z21, Z15, Z5, div_eq_mul_inv, mul_inv]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  ring

theorem Z150 {n : ℕ} (node : Fin n → ℝ)
    (hn : Function.Injective node) (J : Z2 n)
    (orders : ∀i : Fin n, LinearOrder {j : Fin n // j≠i})
    (hlocal : ∀i (p q : {j : Fin n // j≠i}), J i p.val i q.val=Z38 (orders i) p q)
    (P : Poly4) (U V : Polynomial ℝ) (B : Poly2) (i : Fin n)
    (p q : {j : Fin n // j≠i}) :
    Z9 node J (Z12 P U V B) i p.val i q.val =
      (Z5 node i)^2 * U.eval (node i) * V.eval (node i) *
      (Z38 (orders i) p q * (node p.val-node q.val) *
        Z5 (fun j : {j : Fin n // j≠i} => node j.val) p *
        Z5 (fun j : {j : Fin n // j≠i} => node j.val) q *
        Z14 (node p.val) (node q.val) (Z8 (node i) P) *
        Z14 (node p.val) (node q.val) B) := by
  rw [Z9, Z28, hlocal]
  rw [Z136 node hn, Z136 node hn, Z233]
  ring

theorem Z115 {n s : ℕ} (node : Fin n → ℝ)
    (hn : Function.Injective node) (J : Z2 n)
    (orders : ∀i : Fin n, LinearOrder {j : Fin n // j≠i})
    (hloopLeft : ∀i k q, J i i k q=0) (hloopRight : ∀i p k, J i p k k=0)
    (hreverseLeft : ∀i p k q, J p i k q = -J i p k q)
    (hreverseRight : ∀i p k q, J i p q k = -J i p k q)
    (hlocal : ∀i (p q : {j : Fin n // j≠i}), J i p.val i q.val=Z38 (orders i) p q)
    (P : Z0 s) (hP : Z4 s node J P=0)
    (U V : Polynomial ℝ) (B : Poly2) :
    Z24 node J (Z12 P.val U V B) =
      ∑i, (Z5 node i)^2 * U.eval (node i) * V.eval (node i) *
        Z21 (fun j : {j : Fin n // j≠i} => node j.val) (orders i)
          (Z8 (node i) P.val) B := by
  change (∑i, ∑p, ∑k, ∑q, Z9 node J (Z12 P.val U V B) i p k q)=_
  apply Finset.sum_congr rfl
  intro i _
  have hk (p : Fin n) :
      (∑k, ∑q, Z9 node J (Z12 P.val U V B) i p k q) =
      ∑q, Z9 node J (Z12 P.val U V B) i p i q := by
    apply Finset.sum_eq_single i
    · intro k _ hki
      apply Finset.sum_eq_zero
      intro q _
      exact Z124 node J hloopLeft hloopRight hreverseLeft hreverseRight
        P hP U V B i p k q hki.symm
    · simp
  simp_rw [hk]
  rw [Z241 i _ (by simp [Z9,hloopLeft])]
  have hq (p : {j : Fin n // j≠i}) :
      (∑q, Z9 node J (Z12 P.val U V B) i p.val i q) =
      ∑q : {j : Fin n // j≠i}, Z9 node J (Z12 P.val U V B) i p.val i q.val :=
    Z241 i _ (by simp [Z9,hloopRight])
  simp_rw [hq, Z150 node hn J orders hlocal]
  rw [Z169]
  simp only [Finset.mul_sum]

end Paper170

end
end

section

/-! Lagrange isolation of each vertex and the full kernel vertex-vanishing theorem. -/
noncomputable section
open scoped BigOperators
namespace Paper170

def Z42 {n : ℕ} (node : Fin n → ℝ)
    (orders : ∀i : Fin n, LinearOrder {j : Fin n // j≠i}) (P : Poly4) (B : Poly2) :
    Polynomial ℝ →ₗ[ℝ] ℝ :=
  ∑i, ((Z5 node i)^2 *
    Z21 (fun j : {j : Fin n // j≠i} => node j.val) (orders i)
      (Z8 (node i) P) B) • (Polynomial.aeval (node i)).toLinearMap

theorem Z60 {n : ℕ} (node : Fin n → ℝ)
    (orders : ∀i : Fin n, LinearOrder {j : Fin n // j≠i}) (P : Poly4) (B : Poly2)
    (W : Polynomial ℝ) :
    Z42 node orders P B W =
      ∑i, (Z5 node i)^2 * W.eval (node i) *
        Z21 (fun j : {j : Fin n // j≠i} => node j.val) (orders i)
          (Z8 (node i) P) B := by
  simp only [Z42, LinearMap.sum_apply, LinearMap.smul_apply,
    AlgHom.toLinearMap_apply, Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

section Z2
variable {s : ℕ} (hs : 2 ≤ s) (node : Fin (2*s+1) → ℝ)
    (hnode : Function.Injective node) (J : Z2 (2*s+1))
    (orders : ∀i : Fin (2*s+1), LinearOrder {j : Fin (2*s+1) // j≠i})
    (hloopLeft : ∀i k q, J i i k q=0) (hloopRight : ∀i p k, J i p k k=0)
    (hreverseLeft : ∀i p k q, J p i k q = -J i p k q)
    (hreverseRight : ∀i p k q, J i p q k = -J i p k q)
    (hskew : ∀i p k q, J k q i p = -J i p k q)
    (hlocal : ∀i (p q : {j : Fin (2*s+1) // j≠i}), J i p.val i q.val=Z38 (orders i) p q)
    (htests : ∀H ∈ box4 (2*s-1), Z24 node J H=0)

include hs hnode hloopLeft hloopRight hreverseLeft hreverseRight hlocal htests in
theorem Z131 (P : Z0 s)
    (hP : Z4 s node J P=0) (B : Poly2) (hB : B∈Z18 (s-1) (s-1))
    (W : Polynomial ℝ) (hW : W∈Polynomial.degreeLT ℝ (2*s+1)) :
    Z42 node orders P.val B W=0 := by
  have hspan : Submodule.span ℝ {Q : Polynomial ℝ | ∃U V : Polynomial ℝ,
      U.natDegree ≤ s ∧ V.natDegree ≤ s ∧ Q=U*V} ≤
        LinearMap.ker (Z42 node orders P.val B) := by
    rw [Submodule.span_le]
    rintro Q ⟨U,V,hU,hV,rfl⟩
    change Z42 node orders P.val B (U*V)=0
    have hz := htests (Z12 P.val U V B) (Z225 s hs P.val P.property U V hU hV B hB)
    rw [Z115 node hnode J orders hloopLeft hloopRight
      hreverseLeft hreverseRight hlocal P hP U V B] at hz
    rw [Z60]
    convert hz using 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Polynomial.eval_mul]
    ring
  rw [Z207] at hspan
  exact hspan hW

include hs hnode hloopLeft hloopRight hreverseLeft hreverseRight hlocal htests in
theorem Z155 (P : Z0 s)
    (hP : Z4 s node J P=0) (i : Fin (2*s+1)) (B : Poly2)
    (hB : B∈Z18 (s-1) (s-1)) :
    Z21 (fun j : {j : Fin (2*s+1) // j≠i} => node j.val) (orders i)
      (Z8 (node i) P.val) B = 0 := by
  classical
  let W := Lagrange.basis Finset.univ node i
  have hW : W∈Polynomial.degreeLT ℝ (2*s+1) := by
    apply Polynomial.mem_degreeLT.mpr
    rw [Lagrange.degree_basis hnode.injOn (Finset.mem_univ i)]
    simp only [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel_right]
    exact_mod_cast (show 2*s < 2*s+1 by omega)
  have hz := Z131 hs node hnode J orders hloopLeft hloopRight
    hreverseLeft hreverseRight hlocal htests P hP B hB W hW
  rw [Z60] at hz
  have heq : (∑j, (Z5 node j)^2 * W.eval (node j) *
      Z21 (fun k : {k : Fin (2*s+1) // k≠j} => node k.val) (orders j)
        (Z8 (node j) P.val) B) =
      (Z5 node i)^2 *
        Z21 (fun j : {j : Fin (2*s+1) // j≠i} => node j.val) (orders i)
          (Z8 (node i) P.val) B := by
    rw [Finset.sum_eq_single i]
    · rw [show W.eval (node i)=1 from Lagrange.eval_basis_self hnode.injOn (Finset.mem_univ i), mul_one]
    · intro j _ hji
      rw [show W.eval (node j)=0 from Lagrange.eval_basis_of_ne hji.symm (Finset.mem_univ j)]
      simp
    · simp
  rw [heq] at hz
  exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero 2 (Z77 node hnode i))

include hs hnode orders hloopLeft hloopRight hreverseLeft hreverseRight hskew hlocal htests in
theorem Z180 (P : Z0 s)
    (hP : Z4 s node J P=0) : ∀i, Z8 (node i) P.val=0 := by
  have hlocal' : ∀j (p q : {j' : Fin (2*s+1) // j'≠j}),
      J j p.val j q.val=Z38 (orders j) p q := by
    intro j p q
    by_cases hpq : p=q
    · subst q
      have hh := hskew j p.val j p.val
      have hz : J j p.val j p.val=0 := by linarith
      have hpp := @lt_irrefl _ (orders j).toPartialOrder.toPreorder p
      simp only [hz,Z38,Z137 hpp]
    · exact hlocal j p q
  intro i
  apply Z236 s hs (by simp [Fintype.card_subtype_compl])
    (fun j : {j : Fin (2*s+1) // j≠i} => node j.val)
    (hnode.comp Subtype.val_injective) (orders i) _ (Z114 s P (node i))
  intro B hB
  exact Z155 hs node hnode J orders hloopLeft hloopRight
    hreverseLeft hreverseRight hlocal' htests P hP i B hB

end Z2
end Paper170

end
end

end OAI

namespace OAI

/-! Polynomial injectivity and the lower bound on crossing-tensor support. -/

section

/-! The polynomial lower-bound argument for complete graphs. -/
noncomputable section
namespace Paper170
section Z2

variable {s : ℕ} (hs : 2 ≤ s) (node : Fin (2 * s + 1) → ℝ)
    (hnode : Function.Injective node) (J : Z2 (2 * s + 1))
    (orders : ∀ i : Fin (2 * s + 1), LinearOrder {j : Fin (2 * s + 1) // j ≠ i})
    (hloopLeft : ∀ i k q, J i i k q = 0)
    (hloopRight : ∀ i p k, J i p k k = 0)
    (hreverseLeft : ∀ i p k q, J p i k q = -J i p k q)
    (hreverseRight : ∀ i p k q, J i p q k = -J i p k q)
    (hskew : ∀ i p k q, J k q i p = -J i p k q)
    (hlocal : ∀ i (p q : {j : Fin (2 * s + 1) // j ≠ i}),
      J i p.val i q.val = Z38 (orders i) p q)
    (htests : ∀ H ∈ box4 (2 * s - 1), Z24 node J H = 0)

include hs hnode orders hloopLeft hloopRight hreverseLeft hreverseRight hskew hlocal htests

theorem Z156 (P : Z0 s)
    (hP : Z4 s node J P = 0) :
    Z16 P.val = 0 :=
  Z151 s node hnode P (Z180 hs node hnode J orders
    hloopLeft hloopRight hreverseLeft hreverseRight hskew hlocal htests P hP)

theorem Z125 (P : Z0 s)
    (hP : Z4 s node J P = 0) : Z6 ∣ P.val :=
  Z73 s P (Z156 hs node hnode J orders
    hloopLeft hloopRight hreverseLeft hreverseRight hskew hlocal htests P hP)

theorem Z132 : Function.Injective (Z4 s node J) :=
  Z69 hs node hnode J
    (Z125 hs node hnode J orders hloopLeft hloopRight
      hreverseLeft hreverseRight hskew hlocal htests)

theorem Z107 :
    2 * (Nat.choose s 2) ^ 2 ≤ (Z50 J).card :=
  Z67 hs node hnode J
    (Z132 hs node hnode J orders hloopLeft hloopRight
      hreverseLeft hreverseRight hskew hlocal htests)
    (Z148 hs node hnode J orders hloopLeft hloopRight
      hreverseLeft hreverseRight hskew hlocal htests)

end Z2
end Paper170

end
end

end OAI

theorem OMA.solution : OMA.R_arxiv_2009_03418_R1_H2_R2_H1_R1.H1 := by
  intro s hs n T good supp J hJ
  obtain ⟨orders, hll, hlr, hrl, hrr, hsk, hloc, hcyc⟩ := hJ
  let node : Fin (2 * s + 1) → ℝ := fun i => (i.val : ℝ)
  have hn : Function.Injective node := fun i j h => Fin.ext (Nat.cast_injective h)
  have ht : ∀ H ∈ OAI.Paper170.box4 (2 * s - 1),
      OAI.Paper170.Z24 node J H = 0 := by
    intro H hH
    have he : 2 * s + 1 - 2 = 2 * s - 1 := by omega
    exact OAI.Paper170.Z187 (by omega) node hn J hcyc H (he ▸ hH)
  have hl := OAI.Paper170.Z107 hs node hn J orders hll hlr hrl hrr
    hsk (fun i p q => by rw [hloc]; rfl) ht
  refine le_of_le_of_eq hl ?_
  unfold OAI.Paper170.Z50
  congr 1
