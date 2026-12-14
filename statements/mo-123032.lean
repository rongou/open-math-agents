import Mathlib.Init

namespace OMA.S_mo_123032

/-- Coefficient of `q^d` in the Gaussian `q`-binomial polynomial `[n choose k]_q`,
defined via the `q`-Pascal recurrence `[n+1 choose k+1]_q = [n choose k+1]_q + q^(n-k) [n choose k]_q`. -/
def qBinom : Nat → Nat → Nat → Int
  | _, 0, d => if d = 0 then 1 else 0
  | 0, _ + 1, _ => 0
  | n + 1, k + 1, d =>
      qBinom n (k + 1) d + (if n - k ≤ d then qBinom n k (d - (n - k)) else 0)

/-- Multiplication of a formal Laurent polynomial `f(u, q)` (encoded by `(m, d) ↦ [u^m q^d] f`)
by the fermionic creation factor `(1 - u q^a)`. -/
def mulOneMinusUQ (a : Nat) (f : Int → Nat → Int) (m : Int) (d : Nat) : Int :=
  f m d - (if a ≤ d then f (m - 1) (d - a) else 0)

/-- Multiplication of a formal Laurent polynomial `f(u, q)` by the antiparticle factor `(1 - u^{-1} q^b)`. -/
def mulOneMinusUInvQ (b : Nat) (f : Int → Nat → Int) (m : Int) (d : Nat) : Int :=
  f m d - (if b ≤ d then f (m + 1) (d - b) else 0)

/-- Finite fermionic Fock-space supertrace `∏_{j=0}^{N-1} (1 - u q^j)(1 - u^{-1} q^{j+1})`
in `ℤ[u, u^{-1}, q]`. -/
def fermionProd : Nat → Int → Nat → Int
  | 0, m, d => if m = 0 ∧ d = 0 then 1 else 0
  | N + 1, m, d =>
      mulOneMinusUInvQ (N + 1) (mulOneMinusUQ N (fermionProd N)) m d

/-- Fermionic parity sign `(-1)^m`. -/
def paritySign (m : Int) : Int :=
  if m % 2 = 0 then 1 else -1

/-- Triangular energy `m(m - 1)/2` as a natural number. -/
def triEnergy (m : Int) : Nat :=
  (m * (m - 1) / 2).toNat

/-- Ground-state energy of `k` particles added above the Dirac sea: `0 + 1 + ⋯ + (k - 1)`. -/
def particleEnergySum : Nat → Nat
  | 0 => 0
  | k + 1 => particleEnergySum k + k

/-- Ground-state energy of `k` holes removed below the Dirac sea: `1 + 2 + ⋯ + k`. -/
def holeEnergySum : Nat → Nat
  | 0 => 0
  | k + 1 => holeEnergySum k + (k + 1)

/-- Minimum energy of the charge-`m` sector of the fermionic Dirac sea. -/
def diracVacuumEnergy (m : Int) : Nat :=
  if 0 ≤ m then particleEnergySum m.toNat else holeEnergySum (-m).toNat

/-- Simple reflection generators `s₀, s₁` of the affine Weyl group `W(sl̂₂) ≅ D_∞`. -/
inductive AffineGen
  | s0
  | s1

/-- Action of the simple reflections of `W(sl̂₂)` on shifted weight coordinates `(m, e)`
representing `ρ - w(ρ)` in the `(α₁, δ)` basis:
`s₁(m, e) = (1 - m, e)` and `s₀(m, e) = (-1 - m, e + 2m + 1)`. -/
def applyGen : AffineGen → Int × Int → Int × Int
  | .s0, (m, e) => (-1 - m, e + 2 * m + 1)
  | .s1, (m, e) => (1 - m, e)

/-- Right-to-left group action of a Coxeter word in `W(sl̂₂)`. -/
def applyWord : List AffineGen → Int × Int → Int × Int
  | [], p => p
  | g :: gs, p => applyGen g (applyWord gs p)

/-- Coxeter length sign `(-1)^{ℓ(w)}` of a word `w` in `W(sl̂₂)`. -/
def coxeterSign (w : List AffineGen) : Int :=
  if w.length % 2 = 0 then 1 else -1

/-- Structural equivalence between the two appearances of the Jacobi Triple Product identity
(fermionic Dirac-sea trace vs. affine Weyl-Kac denominator for `sl̂₂`):
1. Exact finite Jacobi Triple Product identity: for all `N, m, d`,
   `[u^m q^d] ∏_{j=0}^{N-1} (1 - u q^j)(1 - u^{-1} q^{j+1})` equals
   `(-1)^m [2N choose N + m]_q` shifted by `q^{m(m-1)/2}` for `|m| ≤ N` and `0` otherwise.
2. Dirac-sea vacuum energy law: for all `m ∈ ℤ`, the minimal charge-`m` energy equals `m(m-1)/2`.
3. Exact `W(sl̂₂)` structural bijection: `s₀, s₁` are involutions; every Coxeter word `w` maps
   `(0, 0)` onto the Dirac-sea vacuum parabola `(m, diracVacuumEnergy m)` with
   `coxeterSign w = paritySign m`; and every charge `m ∈ ℤ` is reached by a word of length `|m|`.
4. Coefficient-wise stabilization: for `|m| ≤ N` and `d + |m| ≤ N`, the `q`-binomial coefficient
   and finite fermionic product stabilize from `N` to `N + 1`, yielding the infinite JTP series. -/
theorem main :
    (∀ (N : Nat) (m : Int) (d : Nat),
      fermionProd N m d =
        if - (N : Int) ≤ m ∧ m ≤ (N : Int) ∧ triEnergy m ≤ d then
          paritySign m * qBinom (2 * N) (N + m).toNat (d - triEnergy m)
        else 0)
    ∧ (∀ (m : Int),
        diracVacuumEnergy m = triEnergy m ∧
        2 * (diracVacuumEnergy m : Int) = m * (m - 1))
    ∧ ((∀ (g : AffineGen) (p : Int × Int), applyGen g (applyGen g p) = p) ∧
       (∀ (w : List AffineGen),
          (applyWord w (0, 0)).2 = (diracVacuumEnergy (applyWord w (0, 0)).1 : Int) ∧
          coxeterSign w = paritySign (applyWord w (0, 0)).1) ∧
       (∀ (m : Int), ∃ (w : List AffineGen),
          w.length = m.natAbs ∧
          applyWord w (0, 0) = (m, (diracVacuumEnergy m : Int)) ∧
          coxeterSign w = paritySign m))
    ∧ (∀ (N : Nat) (m : Int) (d : Nat),
        - (N : Int) ≤ m → m ≤ (N : Int) →
        (d + m.natAbs ≤ N →
          qBinom (2 * (N + 1)) (N + 1 + m).toNat d = qBinom (2 * N) (N + m).toNat d) ∧
        (triEnergy m ≤ d → (d - triEnergy m) + m.natAbs ≤ N →
          fermionProd (N + 1) m d = fermionProd N m d)) := by
  sorry

end OMA.S_mo_123032
