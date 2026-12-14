import Mathlib.Algebra.Group.Defs

/-!
# Negative and Periodic Cyclic Homology of a Semi-Free CDGA (`mo-111688`)

For a semi-free commutative differential graded algebra `A` in non-negative degrees over a
characteristic-zero field, Loday's de Rham model replaces the Hochschild mixed complex of `A`
by the de Rham mixed complex `(Omega_A, b = L_d, B = d_dR)`.

This file formalizes the computation of negative cyclic (`CC^-`), periodic cyclic (`CC^per`),
and cyclic (`CC`) complexes directly from a graded mixed complex `(M, HM, b, B)`:
1. Well-definedness (`degree -1`, Laurent / finite-support preservation) and `D^2 = 0` for
   `diffNeg`, `diffPer`, and `diffCyc`.
2. Two-periodicity of `CC^per` via the chain isomorphism `shiftPer` / `unshiftPer`.
3. The fundamental short exact sequence of chain complexes
   `0 -> CC^-_n(M) -> CC^per_n(M) -> CC_{n-2}(M) -> 0`.
4. The negative-to-Hochschild short exact sequence
   `0 -> CC^-_{n+2}(M) -> CC^-_n(M) -> M_n -> 0` and Connes's SBI short exact sequence
   `0 -> M_n -> CC_n(M) -> CC_{n-2}(M) -> 0`.
5. Functoriality under mixed-complex morphisms (connecting `C_*(A)` to the de Rham mixed
   complex) and the Cartan-Goodwillie chain homotopy formula showing that any Cartan
   derivation acts null-homotopically on `CC^per(M)`.
-/

namespace OMA.S_mo_111688

/-- A `Int`-graded subgroup of an additive abelian group `M`. -/
def IsGradedSubgroup {M : Type} [AddCommGroup M] (HM : Int → M → Prop) : Prop :=
  (∀ n : Int, HM n 0) ∧
  (∀ n : Int, ∀ x y : M, HM n x → HM n y → HM n (x + y)) ∧
  (∀ n : Int, ∀ x : M, HM n x → HM n (-x))

/-- A graded mixed complex `(M, HM, b, B)` with internal differential `b` of degree `-1`
and Connes / de Rham operator `B` of degree `+1`. -/
def IsMixedComplex {M : Type} [AddCommGroup M] (HM : Int → M → Prop)
    (b B : M → M) : Prop :=
  IsGradedSubgroup HM ∧
  (∀ x y : M, b (x + y) = b x + b y) ∧
  (∀ x y : M, B (x + y) = B x + B y) ∧
  (∀ n : Int, ∀ x : M, HM n x → HM (n - 1) (b x)) ∧
  (∀ n : Int, ∀ x : M, HM n x → HM (n + 1) (B x)) ∧
  (∀ x : M, b (b x) = 0) ∧
  (∀ x : M, B (B x) = 0) ∧
  (∀ x : M, b (B x) + B (b x) = 0)

/-- A morphism of graded mixed complexes. -/
def IsMixedComplexHom {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (HM : Int → M → Prop) (HN : Int → N → Prop)
    (bM BM : M → M) (bN BN : N → N) (f : M → N) : Prop :=
  (∀ x y : M, f (x + y) = f x + f y) ∧
  (∀ n : Int, ∀ x : M, HM n x → HN n (f x)) ∧
  (∀ x : M, f (bM x) = bN (f x)) ∧
  (∀ x : M, f (BM x) = BN (f x))

/-- A Cartan homotopy `(ι, L)` on a graded mixed complex `(M, HM, b, B)`: `ι` has degree `-1`,
anticommutes with `b`, and satisfies Cartan's magic formula `B ∘ ι + ι ∘ B = L`. -/
def IsCartanHomotopy {M : Type} [AddCommGroup M] (HM : Int → M → Prop)
    (b B ι L : M → M) : Prop :=
  (∀ x y : M, ι (x + y) = ι x + ι y) ∧
  (∀ n : Int, ∀ x : M, HM n x → HM (n - 1) (ι x)) ∧
  (∀ x : M, b (ι x) + ι (b x) = 0) ∧
  (∀ x : M, B (ι x) + ι (B x) = L x)

/-- Homogeneous degree-`n` chains in the negative cyclic complex `CC^-(M) = M[[u]]`. -/
def IsNegCyclicChain {M : Type} (HM : Int → M → Prop) (n : Int) (x : Nat → M) : Prop :=
  ∀ k : Nat, HM (n + 2 * Int.ofNat k) (x k)

/-- Differential `D^- = b + uB` on the negative cyclic complex `CC^-(M)`. -/
def diffNeg {M : Type} [AddCommGroup M] (b B : M → M) (x : Nat → M) : Nat → M
  | 0 => b (x 0)
  | k + 1 => b (x (k + 1)) + B (x k)

/-- Homogeneous degree-`n` chains in the periodic cyclic complex `CC^per(M) = M((u))`
(formal Laurent series in `u` of degree `-2`). -/
def IsPerCyclicChain {M : Type} [AddCommGroup M] (HM : Int → M → Prop)
    (n : Int) (x : Int → M) : Prop :=
  (∀ k : Int, HM (n + 2 * k) (x k)) ∧
  (∃ K : Int, ∀ k : Int, k < K → x k = 0)

/-- Differential `D^per = b + uB` on the periodic cyclic complex `CC^per(M)`. -/
def diffPer {M : Type} [AddCommGroup M] (b B : M → M) (x : Int → M) : Int → M :=
  fun k => b (x k) + B (x (k - 1))

/-- Periodicity shift `u : CC^per_n(M) -> CC^per_{n-2}(M)`. -/
def shiftPer {M : Type} (x : Int → M) : Int → M :=
  fun k => x (k - 1)

/-- Inverse periodicity shift `u^{-1} : CC^per_{n-2}(M) -> CC^per_n(M)`. -/
def unshiftPer {M : Type} (x : Int → M) : Int → M :=
  fun k => x (k + 1)

/-- Homogeneous degree-`n` chains in the cyclic complex `CC(M) = M[u^{-1}]`. -/
def IsCyclicChain {M : Type} [AddCommGroup M] (HM : Int → M → Prop)
    (n : Int) (y : Nat → M) : Prop :=
  (∀ j : Nat, HM (n - 2 * Int.ofNat j) (y j)) ∧
  (∃ J : Nat, ∀ j : Nat, J ≤ j → y j = 0)

/-- Differential `D^cyc = b + uB` on the cyclic complex `CC(M)`. -/
def diffCyc {M : Type} [AddCommGroup M] (b B : M → M) (y : Nat → M) : Nat → M :=
  fun j => b (y j) + B (y (j + 1))

/-- Canonical inclusion `CC^-_n(M) -> CC^per_n(M)`. -/
def inclNegToPer {M : Type} [AddCommGroup M] (x : Nat → M) : Int → M :=
  fun k => if 0 ≤ k then x k.toNat else 0

/-- Canonical projection `CC^per_n(M) -> CC_{n-2}(M)`. -/
def projPerToCyc {M : Type} (x : Int → M) : Nat → M :=
  fun j => x (-1 - Int.ofNat j)

/-- Multiplication by `u : CC^-_{n+2}(M) -> CC^-_n(M)`. -/
def uShiftNeg {M : Type} [AddCommGroup M] (x : Nat → M) : Nat → M
  | 0 => 0
  | k + 1 => x k

/-- Connes inclusion `I : M_n -> CC_n(M)`. -/
def inclHochToCyc {M : Type} [AddCommGroup M] (m : M) : Nat → M
  | 0 => m
  | _ + 1 => 0

/-- Connes periodicity map `S : CC_n(M) -> CC_{n-2}(M)`. -/
def shiftCyc {M : Type} (y : Nat → M) : Nat → M :=
  fun j => y (j + 1)

/-- Degree-`+1` Cartan-Goodwillie homotopy `u^{-1} ι` on `CC^per(M)`. -/
def cartanPerHomotopy {M : Type} (ι : M → M) (x : Int → M) : Int → M :=
  fun k => ι (x (k + 1))

/-- Main theorem: for any graded mixed complex `(M, HM, b, B)` (such as the de Rham mixed
complex of a semi-free cdga), the negative, periodic, and cyclic `(b, B)`-complexes are
well-defined chain complexes linked by 2-periodicity, the fundamental exact sequences
`0 -> CC^- -> CC^per -> CC[-2] -> 0`, `0 -> CC^-[2] -> CC^- -> M -> 0`, and Connes's SBI
sequence `0 -> M -> CC -> CC[-2] -> 0`, are functorial under mixed-complex morphisms, and
satisfy Cartan-Goodwillie homotopy invariance on `CC^per`. -/
theorem main :
    ∀ {M : Type} [AddCommGroup M] (HM : Int → M → Prop) (b B : M → M),
    IsMixedComplex HM b B →
    -- (1) Chain complex structure for CC^-, CC^per, and CC
    ((∀ n : Int, ∀ x : Nat → M,
        IsNegCyclicChain HM n x → IsNegCyclicChain HM (n - 1) (diffNeg b B x)) ∧
     (∀ x : Nat → M, ∀ k : Nat, diffNeg b B (diffNeg b B x) k = 0) ∧
     (∀ n : Int, ∀ x : Int → M,
        IsPerCyclicChain HM n x → IsPerCyclicChain HM (n - 1) (diffPer b B x)) ∧
     (∀ x : Int → M, ∀ k : Int, diffPer b B (diffPer b B x) k = 0) ∧
     (∀ n : Int, ∀ y : Nat → M,
        IsCyclicChain HM n y → IsCyclicChain HM (n - 1) (diffCyc b B y)) ∧
     (∀ y : Nat → M, ∀ j : Nat, diffCyc b B (diffCyc b B y) j = 0)) ∧
    -- (2) Two-periodicity isomorphism on CC^per
    ((∀ n : Int, ∀ x : Int → M,
        IsPerCyclicChain HM n x → IsPerCyclicChain HM (n - 2) (shiftPer x)) ∧
     (∀ n : Int, ∀ x : Int → M,
        IsPerCyclicChain HM (n - 2) x → IsPerCyclicChain HM n (unshiftPer x)) ∧
     (∀ x : Int → M, ∀ k : Int,
        shiftPer (diffPer b B x) k = diffPer b B (shiftPer x) k) ∧
     (∀ x : Int → M, ∀ k : Int,
        unshiftPer (shiftPer x) k = x k ∧ shiftPer (unshiftPer x) k = x k)) ∧
    -- (3) Short exact sequence 0 -> CC^-_n(M) -> CC^per_n(M) -> CC_{n-2}(M) -> 0
    ((∀ n : Int, ∀ x : Nat → M,
        IsNegCyclicChain HM n x → IsPerCyclicChain HM n (inclNegToPer x)) ∧
     (∀ x : Nat → M, ∀ k : Int,
        inclNegToPer (diffNeg b B x) k = diffPer b B (inclNegToPer x) k) ∧
     (∀ x₁ x₂ : Nat → M,
        (∀ k : Int, inclNegToPer x₁ k = inclNegToPer x₂ k) → ∀ k : Nat, x₁ k = x₂ k) ∧
     (∀ n : Int, ∀ x : Int → M,
        IsPerCyclicChain HM n x → IsCyclicChain HM (n - 2) (projPerToCyc x)) ∧
     (∀ x : Int → M, ∀ j : Nat,
        projPerToCyc (diffPer b B x) j = diffCyc b B (projPerToCyc x) j) ∧
     (∀ n : Int, ∀ y : Nat → M, IsCyclicChain HM (n - 2) y →
        ∃ x : Int → M, IsPerCyclicChain HM n x ∧ ∀ j : Nat, projPerToCyc x j = y j) ∧
     (∀ n : Int, ∀ x : Int → M, IsPerCyclicChain HM n x →
        ((∀ j : Nat, projPerToCyc x j = 0) ↔
         ∃ z : Nat → M, IsNegCyclicChain HM n z ∧ ∀ k : Int, inclNegToPer z k = x k))) ∧
    -- (4) Exact sequences 0 -> CC^-_{n+2} -> CC^-_n -> M_n -> 0 and Connes SBI
    ((∀ n : Int, ∀ x : Nat → M,
        IsNegCyclicChain HM (n + 2) x → IsNegCyclicChain HM n (uShiftNeg x)) ∧
     (∀ x : Nat → M, ∀ k : Nat,
        uShiftNeg (diffNeg b B x) k = diffNeg b B (uShiftNeg x) k) ∧
     (∀ n : Int, ∀ x : Nat → M, IsNegCyclicChain HM n x →
        (x 0 = 0 ↔
         ∃ z : Nat → M, IsNegCyclicChain HM (n + 2) z ∧ ∀ k : Nat, uShiftNeg z k = x k)) ∧
     (∀ n : Int, ∀ m : M, HM n m →
        IsCyclicChain HM n (inclHochToCyc m) ∧
        ∀ j : Nat, inclHochToCyc (b m) j = diffCyc b B (inclHochToCyc m) j) ∧
     (∀ n : Int, ∀ y : Nat → M, IsCyclicChain HM n y →
        IsCyclicChain HM (n - 2) (shiftCyc y) ∧
        (∀ j : Nat, shiftCyc (diffCyc b B y) j = diffCyc b B (shiftCyc y) j) ∧
        ((∀ j : Nat, shiftCyc y j = 0) ↔
         ∃ m : M, HM n m ∧ ∀ j : Nat, inclHochToCyc m j = y j))) ∧
    -- (5) Mixed-complex functoriality and Cartan-Goodwillie homotopy invariance on CC^per
    ((∀ {N : Type} [AddCommGroup N] (HN : Int → N → Prop) (bN BN : N → N) (f : M → N),
        IsMixedComplexHom HM HN b B bN BN f →
        (∀ n : Int, ∀ x : Nat → M,
          IsNegCyclicChain HM n x → IsNegCyclicChain HN n (fun k => f (x k))) ∧
        (∀ x : Nat → M, ∀ k : Nat,
          f (diffNeg b B x k) = diffNeg bN BN (fun j => f (x j)) k) ∧
        (∀ n : Int, ∀ x : Int → M,
          IsPerCyclicChain HM n x → IsPerCyclicChain HN n (fun k => f (x k))) ∧
        (∀ x : Int → M, ∀ k : Int,
          f (diffPer b B x k) = diffPer bN BN (fun j => f (x j)) k) ∧
        (∀ x : Int → M, ∀ j : Nat,
          f (projPerToCyc x j) = projPerToCyc (fun k => f (x k)) j)) ∧
     (∀ ι L : M → M, IsCartanHomotopy HM b B ι L →
        (∀ n : Int, ∀ x : Int → M,
          IsPerCyclicChain HM n x → IsPerCyclicChain HM (n + 1) (cartanPerHomotopy ι x)) ∧
        (∀ x : Int → M, ∀ k : Int,
          diffPer b B (cartanPerHomotopy ι x) k + cartanPerHomotopy ι (diffPer b B x) k =
            L (x k)))) := by
  sorry

end OMA.S_mo_111688
