import Mathlib.Init

namespace OMA.S_mo_490404

/-- A commutative ring with unity and an inverse of `2` (for instance, `ℝ` or any field of
characteristic `≠ 2`). -/
structure CommRingHalf (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  half : R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_neg_cancel : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  two_mul_half : mul (add one one) half = one

/-- Subtraction `a - b` in `CommRingHalf R`. -/
def sub {R : Type} (cR : CommRingHalf R) (a b : R) : R :=
  cR.add a (cR.neg b)

/-- Embedding of `Nat` into `CommRingHalf R`. -/
def ofNat {R : Type} (cR : CommRingHalf R) : Nat → R
  | 0 => cR.zero
  | n + 1 => cR.add (ofNat cR n) cR.one

/-- Finite sum over `Fin n` in `CommRingHalf R`. -/
def finSum {R : Type} (cR : CommRingHalf R) {n : Nat} (f : Fin n → R) : R :=
  (List.finRange n).foldr (fun i acc => cR.add (f i) acc) cR.zero

/-- Prepend an index `a : Fin d` to a multi-index `μ : Fin k → Fin d`. -/
def consIdx {k d : Nat} (a : Fin d) (μ : Fin k → Fin d) : Fin (k + 1) → Fin d
  | ⟨0, _⟩ => a
  | ⟨m + 1, h⟩ => μ ⟨m, Nat.lt_of_succ_lt_succ h⟩

/-- Order-preserving injection `Fin k → Fin (k + 1)` omitting `r`. -/
def succAboveIdx {k : Nat} (r : Fin (k + 1)) (s : Fin k) : Fin (k + 1) :=
  if s.val < r.val then ⟨s.val, Nat.lt_trans s.isLt (Nat.lt_succ_self k)⟩
  else ⟨s.val + 1, Nat.succ_lt_succ s.isLt⟩

/-- Finite sum over all multi-indices `μ : Fin k → Fin d`. -/
def tupleSum {R : Type} (cR : CommRingHalf R) (d : Nat) :
    ∀ k : Nat, ((Fin k → Fin d) → R) → R
  | 0, f => f Fin.elim0
  | k + 1, f => finSum cR fun i : Fin d => tupleSum cR d k fun μ => f (consIdx i μ)

/-- Sign `(-1)^m` in `CommRingHalf R`. -/
def altSign {R : Type} (cR : CommRingHalf R) (m : Nat) : R :=
  if m % 2 = 0 then cR.one else cR.neg cR.one

/-- Replace entry `r` of a multi-index `μ : Fin k → Fin d` by `x`. -/
def updateIdx {k d : Nat} (μ : Fin k → Fin d) (r : Fin k) (x : Fin d) : Fin k → Fin d :=
  fun s => if s = r then x else μ s

/-- Delete entry `r` from a multi-index `μ : Fin (k + 1) → Fin d`. -/
def omitIdx {k d : Nat} (μ : Fin (k + 1) → Fin d) (r : Fin (k + 1)) : Fin k → Fin d :=
  fun s => μ (succAboveIdx r s)

/-- Swap entries `i` and `j` of a multi-index `μ : Fin k → Fin d`. -/
def swapIdx {k d : Nat} (μ : Fin k → Fin d) (i j : Fin k) : Fin k → Fin d :=
  fun s => if s = i then μ j else if s = j then μ i else μ s

/-- Predicate that a covariant `k`-tensor `T` is totally antisymmetric (a differential `k`-form). -/
def IsAlternating {R : Type} (cR : CommRingHalf R) {k d : Nat}
    (T : (Fin k → Fin d) → R) : Prop :=
  ∀ (μ : Fin k → Fin d) (i j : Fin k), i ≠ j → T (swapIdx μ i j) = cR.neg (T μ)

/-- First-order coordinate jet of a Riemannian metric `g` at a point of a `d`-dimensional
manifold: symmetric metric `g_{ij}`, symmetric inverse `g^{ij}`, and symmetric first partial
derivatives `∂_α g_{ij}`. -/
structure MetricJet {R : Type} (cR : CommRingHalf R) (d : Nat) where
  g : Fin d → Fin d → R
  gInv : Fin d → Fin d → R
  dg : Fin d → Fin d → Fin d → R
  g_symm : ∀ i j, g i j = g j i
  gInv_symm : ∀ i j, gInv i j = gInv j i
  dg_symm : ∀ α i j, dg α i j = dg α j i
  gInv_mul_g : ∀ i j, finSum cR (fun m => cR.mul (gInv i m) (g m j)) =
    if i = j then cR.one else cR.zero

/-- First-order coordinate jet of a smooth `k`-form `ω`: alternating components `ω_{μ}` and
alternating first partial derivatives `∂_α ω_{μ}`. -/
structure FormJet {R : Type} (cR : CommRingHalf R) (d k : Nat) where
  val : (Fin k → Fin d) → R
  dval : Fin d → (Fin k → Fin d) → R
  val_alt : IsAlternating cR val
  dval_alt : ∀ α, IsAlternating cR (dval α)

/-- Levi-Civita Christoffel symbols `Γ^λ_{αβ} = (1/2) g^{λσ} (∂_α g_{βσ} + ∂_β g_{ασ} - ∂_σ g_{αβ})`. -/
def christoffel {R : Type} {cR : CommRingHalf R} {d : Nat} (M : MetricJet cR d)
    (lam α β : Fin d) : R :=
  cR.mul cR.half
    (finSum cR fun σ =>
      cR.mul (M.gInv lam σ)
        (sub cR (cR.add (M.dg α β σ) (M.dg β α σ)) (M.dg σ α β)))

/-- Covariant derivative `(∇_α ω)_{μ_1 ... μ_k}` of a `k`-form `ω` with respect to the
Levi-Civita connection of `M`. -/
def covDerivForm {R : Type} {cR : CommRingHalf R} {d k : Nat}
    (M : MetricJet cR d) (ω : FormJet cR d k) (α : Fin d) (μ : Fin k → Fin d) : R :=
  sub cR (ω.dval α μ)
    (finSum cR fun r : Fin k =>
      finSum cR fun lam : Fin d =>
        cR.mul (christoffel M lam α (μ r)) (ω.val (updateIdx μ r lam)))

/-- True coordinate formula for the codifferential
`(δ_cov ω)_{μ_1 ... μ_{k-1}} = -g^{αβ} ∇_α ω_{β μ_1 ... μ_{k-1}}`. -/
def codiffCov {R : Type} {cR : CommRingHalf R} {d k : Nat}
    (M : MetricJet cR d) (ω : FormJet cR d (k + 1)) (μ : Fin k → Fin d) : R :=
  cR.neg
    (finSum cR fun α : Fin d =>
      finSum cR fun β : Fin d =>
        cR.mul (M.gInv α β) (covDerivForm M ω α (consIdx β μ)))

/-- The putative formula `(*)` from the literature (dropping the remaining Christoffel terms):
`(δ_* ω)_{μ_1 ... μ_{k-1}} = -g^{αβ} (∂_α ω_{β μ_1 ... μ_{k-1}} - Γ^λ_{αβ} ω_{λ μ_1 ... μ_{k-1}})`. -/
def codiffStar {R : Type} {cR : CommRingHalf R} {d k : Nat}
    (M : MetricJet cR d) (ω : FormJet cR d (k + 1)) (μ : Fin k → Fin d) : R :=
  cR.neg
    (finSum cR fun α : Fin d =>
      finSum cR fun β : Fin d =>
        cR.mul (M.gInv α β)
          (sub cR (ω.dval α (consIdx β μ))
            (finSum cR fun lam : Fin d =>
              cR.mul (christoffel M lam α β) (ω.val (consIdx lam μ)))))

/-- Exterior derivative `(dα)_{μ_0 ... μ_k} = ∑_{r=0}^k (-1)^r ∂_{μ_r} α_{μ_0 ... \hat{μ_r} ... μ_k}`. -/
def extDeriv {R : Type} {cR : CommRingHalf R} {d k : Nat}
    (α : FormJet cR d k) (μ : Fin (k + 1) → Fin d) : R :=
  finSum cR fun r : Fin (k + 1) =>
    cR.mul (altSign cR r.val) (α.dval (μ r) (omitIdx μ r))

/-- Raise all `k` covariant indices of a tensor `T` using the inverse metric `gInv`. -/
def raiseTensor {R : Type} (cR : CommRingHalf R) {d : Nat} (gInv : Fin d → Fin d → R) :
    ∀ {k : Nat}, ((Fin k → Fin d) → R) → (Fin k → Fin d) → R
  | 0, T, _ => T Fin.elim0
  | _ + 1, T, μ =>
      finSum cR fun α : Fin d =>
        cR.mul (gInv (μ 0) α) (raiseTensor cR gInv (fun ν => T (consIdx α ν)) (fun r => μ r.succ))

/-- Full contraction `T^{μ_1 ... μ_k} S_{μ_1 ... μ_k}` of two `k`-tensors using `gInv`. -/
def contract {R : Type} {cR : CommRingHalf R} {d k : Nat}
    (M : MetricJet cR d) (T S : (Fin k → Fin d) → R) : R :=
  tupleSum cR d k fun μ => cR.mul (raiseTensor cR M.gInv T μ) (S μ)

/-- First partial derivative of the inverse metric `∂_λ g^{ij} = -g^{ia} (∂_λ g_{ab}) g^{bj}`. -/
def dgInv {R : Type} {cR : CommRingHalf R} {d : Nat}
    (M : MetricJet cR d) (lam i j : Fin d) : R :=
  cR.neg
    (finSum cR fun a : Fin d =>
      finSum cR fun b : Fin d =>
        cR.mul (M.gInv i a) (cR.mul (M.dg lam a b) (M.gInv b j)))

/-- First partial derivative `∂_λ (T^{μ_1 ... μ_k})` of a raised `k`-tensor obtained by the
Leibniz rule from `∂_λ g^{ij}` and `∂_λ T_{ν}`. -/
def dRaiseTensor {R : Type} {cR : CommRingHalf R} {d : Nat} (M : MetricJet cR d) :
    ∀ {k : Nat}, ((Fin k → Fin d) → R) → ((Fin k → Fin d) → R) → Fin d → (Fin k → Fin d) → R
  | 0, _, dT, _, _ => dT Fin.elim0
  | _ + 1, T, dT, lam, μ =>
      finSum cR fun α : Fin d =>
        cR.add
          (cR.mul (dgInv M lam (μ 0) α)
            (raiseTensor cR M.gInv (fun ν => T (consIdx α ν)) (fun r => μ r.succ)))
          (cR.mul (M.gInv (μ 0) α)
            (dRaiseTensor M (fun ν => T (consIdx α ν)) (fun ν => dT (consIdx α ν))
              lam (fun r => μ r.succ)))

/-- Covariant divergence `∇_λ (ω^{λ μ_1 ... μ_{k-1}} α_{μ_1 ... μ_{k-1}})` of the contraction
vector field `X^λ = ω^{λ μ} α_μ` appearing in the adjoint identity for `δ` and `d`. -/
def adjointDiv {R : Type} {cR : CommRingHalf R} {d k : Nat}
    (M : MetricJet cR d) (ω : FormJet cR d (k + 1)) (α : FormJet cR d k) : R :=
  let X (lam : Fin d) : R :=
    tupleSum cR d k fun μ =>
      cR.mul (raiseTensor cR M.gInv ω.val (consIdx lam μ)) (α.val μ)
  let dX (lam : Fin d) : R :=
    tupleSum cR d k fun μ =>
      cR.add
        (cR.mul (dRaiseTensor M ω.val (ω.dval lam) lam (consIdx lam μ)) (α.val μ))
        (cR.mul (raiseTensor cR M.gInv ω.val (consIdx lam μ)) (α.dval lam μ))
  finSum cR fun lam : Fin d =>
    cR.add (dX lam)
      (finSum cR fun σ : Fin d => cR.mul (christoffel M lam lam σ) (X σ))

/-- Main theorem for `mo-490404`:
1. Exact discrepancy between the true covariant codifferential `δ_cov` and formula `(*)` (`δ_*`)
   for every dimension `d`, degree `k + 1`, metric jet `M`, and `(k + 1)`-form `ω`.
2. Positive cases where `δ_cov = δ_*`: always for `1`-forms (`k = 0`), and for all degrees at any
   point where `∂g = 0` (geodesic normal coordinates).
3. Formal adjoint / divergence identity for `δ_cov`: `δ_cov ω` is alternating, and
   `(k + 1) ⟨δ_cov ω, α⟩_k - ⟨ω, dα⟩_{k+1} = -(k + 1) div_∇(ω^{λ μ} α_μ)`.
4. Disproof of `(*)` in general coordinates: for every `d ≥ 2` and every `1 ≤ k < d` (form degree
   `2 ≤ k + 1 ≤ d`) over any nontrivial ring with `1/2`, there exists a metric jet `M` (flat
   metric in polar coordinates) and a parallel `(k + 1)`-form `ω` (`∇ω = 0`, hence `δ_cov ω = 0`)
   for which `δ_* ω ≠ δ_cov ω` (explicitly `(δ_* ω)_{1,...,k} = -2 ≠ 0`). -/
theorem main :
    ∀ (R : Type) (cR : CommRingHalf R),
      -- (1) Exact discrepancy formula
      (∀ (d k : Nat) (M : MetricJet cR d) (ω : FormJet cR d (k + 1)) (μ : Fin k → Fin d),
        sub cR (codiffCov M ω μ) (codiffStar M ω μ) =
          finSum cR fun r : Fin k =>
            finSum cR fun α : Fin d =>
              finSum cR fun β : Fin d =>
                finSum cR fun lam : Fin d =>
                  cR.mul (M.gInv α β)
                    (cR.mul (christoffel M lam α (μ r))
                      (ω.val (consIdx β (updateIdx μ r lam))))) ∧
      -- (2a) Equality for 1-forms (k = 0)
      (∀ (d : Nat) (M : MetricJet cR d) (ω : FormJet cR d 1) (μ : Fin 0 → Fin d),
        codiffCov M ω μ = codiffStar M ω μ) ∧
      -- (2b) Equality in normal coordinates (∂g = 0)
      (∀ (d k : Nat) (M : MetricJet cR d) (_ : ∀ α i j, M.dg α i j = cR.zero)
        (ω : FormJet cR d (k + 1)) (μ : Fin k → Fin d),
        codiffCov M ω μ = codiffStar M ω μ) ∧
      -- (3) True codifferential is alternating and satisfies the formal adjoint divergence identity
      (∀ (d k : Nat) (M : MetricJet cR d) (ω : FormJet cR d (k + 1)) (α : FormJet cR d k),
        IsAlternating cR (codiffCov M ω) ∧
        sub cR
          (cR.mul (ofNat cR (k + 1)) (contract M (codiffCov M ω) α.val))
          (contract M ω.val (extDeriv α)) =
          cR.neg (cR.mul (ofNat cR (k + 1)) (adjointDiv M ω α))) ∧
      -- (4) Counterexample to (*) for every d ≥ 2 and every form degree 2 ≤ k + 1 ≤ d
      (cR.one ≠ cR.zero →
        ∀ (d k : Nat), 2 ≤ d → 1 ≤ k → k < d →
          ∃ (M : MetricJet cR d) (ω : FormJet cR d (k + 1)) (μ : Fin k → Fin d),
            (∀ α ν, covDerivForm M ω α ν = cR.zero) ∧
            (∀ ν, codiffCov M ω ν = cR.zero) ∧
            codiffStar M ω μ ≠ codiffCov M ω μ) := by
  sorry

end OMA.S_mo_490404
