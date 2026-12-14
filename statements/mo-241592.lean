import Mathlib.Data.Int.Basic

namespace OMA.S_mo_241592

/-!
# Characteristics of c-vectors of acyclic cluster algebras and cyclic quivers

Following MathOverflow 241592 (referencing Speyer and Thomas, Acyclic Cluster Algebras
Revisited, Theorem 1.4), we study c-vectors of skew-symmetric cluster algebras whose
initial seed need not be acyclic, with particular emphasis on the oriented n-cycle quiver
C_n (n >= 3).

We formulate a four-part main theorem over integer n x n matrices (Fin n -> Fin n -> Int):
1. General extended Fomin-Zelevinsky mutation (B, C) -> mu_k(B, C): unconditional
   involution, skew-symmetry preservation, Nakanishi-Zelevinsky tropical duality
   C^T B_0 C = B, Z-unimodularity of C (so c-vectors form a Z-basis and are primitive),
   and GL_n(Z)-congruence between any two sign-coherent seeds (transferring to any
   acyclic seed).
2. Explicit acyclicity and Dynkin D_n realization of the oriented n-cycle C_n for all
   n >= 3: mutating (cycleB n, idMat n) along [0, 1, ..., n - 3] is sign-coherent at
   every step, yields an acyclic B-matrix (topologically ordered) and explicit c-matrix
   with entries in {-1, 0, 1}, and realizes a Z-congruence from the Barot-Geiss-Zelevinsky
   quasi-Cartan companion of C_n to the Dynkin Cartan matrix 2I - |B_acyc|.
3. Complete explicit realization of all 2n(n - 1) signed proper cyclic arcs as c-vectors
   of C_n via sign-coherent mutation sequences of length at most l for every start vertex
   a, every arc length 1 <= l <= n - 1, and both signs eps in {-1, +1}.
4. Exact quadratic-form characterization of cyclic-arc c-vectors: for every n >= 3, a
   {0, 1}-vector v satisfies the cyclic Tits quadratic-form equation q_cycle(v) = 1 iff
   v is a positive proper cyclic arc (and symmetrically for {-1, 0}-vectors), whereas the
   constant null vector 1 satisfies q_cycle(1) = 0.
-/

/-- Positive part [x]_+ = max(x, 0) on integers. -/
def posPart (x : Int) : Int :=
  if 0 ≤ x then x else 0

/-- Finite sum of an integer-valued function on Fin n. -/
def finSum : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | _ + 1, f => finSum (fun i => f i.castSucc) + f ⟨_, Nat.lt_succ_self _⟩

/-- Integer n x n identity matrix. -/
def idMat (n : Nat) : Fin n → Fin n → Int :=
  fun i j => if i = j then 1 else 0

/-- Matrix transpose on Fin n -> Fin n -> Int. -/
def matTranspose {n : Nat} (A : Fin n → Fin n → Int) : Fin n → Fin n → Int :=
  fun i j => A j i

/-- Matrix multiplication on Fin n -> Fin n -> Int. -/
def matMul {n : Nat} (A B : Fin n → Fin n → Int) : Fin n → Fin n → Int :=
  fun i j => finSum (fun k => A i k * B k j)

/-- A matrix B is skew-symmetric if B j i = -B i j for all i, j. -/
def IsSkewSymm {n : Nat} (B : Fin n → Fin n → Int) : Prop :=
  ∀ i j : Fin n, B j i = -B i j

/-- Fomin-Zelevinsky matrix mutation mu_k on the exchange matrix B. -/
def mutateB {n : Nat} (B : Fin n → Fin n → Int) (k : Fin n) : Fin n → Fin n → Int :=
  fun i j =>
    if i = k ∨ j = k then -B i j
    else B i j + posPart (B i k) * posPart (B k j) - posPart (-B i k) * posPart (-B k j)

/-- Extended matrix mutation mu_k on the C-matrix (columns are c-vectors). -/
def mutateC {n : Nat} (B C : Fin n → Fin n → Int) (k : Fin n) : Fin n → Fin n → Int :=
  fun i j =>
    if j = k then -C i j
    else C i j + posPart (C i k) * posPart (B k j) - posPart (-C i k) * posPart (-B k j)

/-- Iterated extended mutation along a list of mutation vertices. -/
def mutateSeq {n : Nat} (B C : Fin n → Fin n → Int) :
    List (Fin n) → (Fin n → Fin n → Int) × (Fin n → Fin n → Int)
  | [] => (B, C)
  | k :: ks => mutateSeq (mutateB B k) (mutateC B C k) ks

/-- Column k of C is sign-coherent (all entries >= 0 or all entries <= 0). -/
def IsSignCoherentCol {n : Nat} (C : Fin n → Fin n → Int) (k : Fin n) : Prop :=
  (∀ i : Fin n, 0 ≤ C i k) ∨ (∀ i : Fin n, C i k ≤ 0)

/-- A mutation sequence is sign-coherent if at every step the mutated column is sign-coherent. -/
def IsSignCoherentSeq {n : Nat} (B C : Fin n → Fin n → Int) : List (Fin n) → Prop
  | [] => True
  | k :: ks => IsSignCoherentCol C k ∧ IsSignCoherentSeq (mutateB B k) (mutateC B C k) ks

/-- A skew-symmetric exchange matrix B is acyclic if its quiver admits a topological ordering. -/
def IsAcyclic {n : Nat} (B : Fin n → Fin n → Int) : Prop :=
  ∃ τ : Fin n → Nat, ∀ i j : Fin n, 0 < B i j → τ i < τ j

/-- Skew-symmetric B-matrix of the oriented n-cycle quiver 0 -> 1 -> ... -> n-1 -> 0. -/
def cycleB (n : Nat) : Fin n → Fin n → Int :=
  fun i j =>
    (if (i.val + 1) % n = j.val then 1 else 0) -
    (if (j.val + 1) % n = i.val then 1 else 0)

/-- Barot-Geiss-Zelevinsky quasi-Cartan companion of the oriented n-cycle (one +1 edge). -/
def bgzCartan (n : Nat) : Fin n → Fin n → Int :=
  fun i j =>
    if i = j then 2
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1
    else if (i.val = 0 ∧ j.val + 1 = n) ∨ (j.val = 0 ∧ i.val + 1 = n) then 1
    else 0

/-- Standard symmetric Cartan companion 2I - |B| of an acyclic skew-symmetric matrix B. -/
def cartanOfB {n : Nat} (B : Fin n → Fin n → Int) : Fin n → Fin n → Int :=
  fun i j => if i = j then 2 else -(Int.ofNat (Int.natAbs (B i j)))

/-- Indicator vector of the cyclic arc of length l starting at vertex a (mod n). -/
def cyclicArcVec (n : Nat) (a : Fin n) (l : Nat) : Fin n → Int :=
  fun i => if (i.val + n - a.val) % n < l then 1 else 0

/-- Cyclic Tits quadratic form q_cycle(v) = sum_i v_i^2 - sum_i v_i v_{i+1 mod n}. -/
def cycleQuadForm {n : Nat} (hn : 0 < n) (v : Fin n → Int) : Int :=
  finSum (fun i => v i * v i - v i * v ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩)

theorem main :
    (∀ {n : Nat} (B₀ : Fin n → Fin n → Int) (hskew : IsSkewSymm B₀),
      (∀ (C : Fin n → Fin n → Int) (k : Fin n),
        IsSkewSymm (mutateB B₀ k) ∧
        mutateB (mutateB B₀ k) k = B₀ ∧
        mutateC (mutateB B₀ k) (mutateC B₀ C k) k = C) ∧
      (∀ (ks : List (Fin n)),
        IsSignCoherentSeq B₀ (idMat n) ks →
        let res := mutateSeq B₀ (idMat n) ks
        matMul (matMul (matTranspose res.2) B₀) res.2 = res.1 ∧
        (∃ G : Fin n → Fin n → Int,
          matMul res.2 G = idMat n ∧ matMul G res.2 = idMat n) ∧
        (∀ (j : Fin n) (d : Int), (∀ i : Fin n, d ∣ res.2 i j) → d ∣ 1)) ∧
      (∀ (ks₁ ks₂ : List (Fin n)),
        IsSignCoherentSeq B₀ (idMat n) ks₁ →
        IsSignCoherentSeq B₀ (idMat n) ks₂ →
        let r₁ := mutateSeq B₀ (idMat n) ks₁
        let r₂ := mutateSeq B₀ (idMat n) ks₂
        ∃ T Tinv : Fin n → Fin n → Int,
          matMul T Tinv = idMat n ∧
          matMul Tinv T = idMat n ∧
          matMul r₁.2 T = r₂.2 ∧
          matMul (matMul (matTranspose T) r₁.1) T = r₂.1)) ∧
    (∀ (n : Nat) (hn : 3 ≤ n),
      ∃ ks : List (Fin n),
        IsSignCoherentSeq (cycleB n) (idMat n) ks ∧
        let res := mutateSeq (cycleB n) (idMat n) ks
        IsAcyclic res.1 ∧
        (∀ i j : Fin n, res.2 i j = -1 ∨ res.2 i j = 0 ∨ res.2 i j = 1) ∧
        matMul (matMul (matTranspose res.2) (bgzCartan n)) res.2 = cartanOfB res.1) ∧
    (∀ (n : Nat) (hn : 3 ≤ n) (a : Fin n) (l : Nat),
      1 ≤ l → l < n →
      ∀ (sgn : Int), (sgn = 1 ∨ sgn = -1) →
      ∃ (ks : List (Fin n)) (j : Fin n),
        ks.length ≤ l ∧
        IsSignCoherentSeq (cycleB n) (idMat n) ks ∧
        (∀ i : Fin n, (mutateSeq (cycleB n) (idMat n) ks).2 i j = sgn * cyclicArcVec n a l i)) ∧
    (∀ (n : Nat) (hn : 3 ≤ n),
      cycleQuadForm (Nat.lt_of_lt_of_le (by decide) hn) (fun _ => 1) = 0 ∧
      (∀ (v : Fin n → Int), (∀ i : Fin n, v i = 0 ∨ v i = 1) →
        (cycleQuadForm (Nat.lt_of_lt_of_le (by decide) hn) v = 1 ↔
          ∃ (a : Fin n) (l : Nat), 1 ≤ l ∧ l < n ∧ v = cyclicArcVec n a l)) ∧
      (∀ (v : Fin n → Int), (∀ i : Fin n, v i = 0 ∨ v i = -1) →
        (cycleQuadForm (Nat.lt_of_lt_of_le (by decide) hn) v = 1 ↔
          ∃ (a : Fin n) (l : Nat), 1 ≤ l ∧ l < n ∧
            v = fun i => -(cyclicArcVec n a l i)))) := by
  sorry

end OMA.S_mo_241592
