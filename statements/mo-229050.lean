import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Data.Rat.Init
import Mathlib.Algebra.Ring.Rat

/-!
# MathOverflow 229050: Cosemi-simple FRT Hopf Algebras

We formalize the structure of Faddeev–Reshetikhin–Takhtajan (FRT) Hopf algebras constructed
from Yang–Baxter `R`-matrices and exact conditions governing their cosemisimplicity:

1. **Quantum Yang–Baxter Equation**: the Jimbo–Drinfeld `R`-matrix `R(q)` satisfies the QYBE
   `R₁₂ R₁₃ R₂₃ = R₂₃ R₁₃ R₁₂` over any commutative ring `K` with invertible parameter `q`.
2. **FRT RTT relations, quantum determinant, and antipode**: the 16 FRT RTT equations
   `R₁₂ U₁ U₂ = U₂ U₁ R₁₂` are equivalent to the 6 Manin `𝒪_q(M₂)` relations; the quantum
   determinant `D_q = a d - q b c` is central; and on the FRT Hopf quotient `D_q = 1`, the
   matrix `S(U)` satisfies both antipode identities `S(U) U = I = U S(U)`.
3. **General Maschke cosemisimplicity criterion**: for any Hopf algebra admitting a normalized
   right Haar functional `h`, every invariant subspace of any finite-dimensional matrix
   corepresentation `U` admits an intertwining projection `Q` (`U Q = Q U`, `Q² = Q`,
   `Q P = P`, `P Q = Q`), hence an invariant complement `I - Q`.
4. **Concrete cosemisimple FRT Hopf algebra (`q = 1`)**: the coordinate Hopf algebra
   `Fun(C₄, ℚ)` of the rotation subgroup `C₄ ⊂ SL₂(ℚ)` is a genuine FRT Hopf algebra with
   all four generators `a, b, c, d` nonzero and an explicit normalized Haar functional.
5. **Root-of-unity obstruction (`[2]_q = q + q⁻¹ = 0`) & concrete 16-dimensional
   non-cosemisimple FRT Hopf algebra (`q = i`)**: any normalized right Haar functional on an
   FRT Hopf algebra `𝒪_q(SL₂)` with `K`-linearly independent `{1, ba, bc, dc}` must satisfy
   `(q + q⁻¹) * h(bc) = -1`; in particular, the explicit 16-dimensional restricted quantum
   group `H₁₆ = 𝒪_i(SL₂) / (a⁴ - 1, b², c², d⁴ - 1)` over `ℚ[i]` satisfies all FRT RTT and
   antipode axioms yet admits no normalized right Haar functional and is not cosemisimple.
-/

namespace OMA.S_mo_229050

/-- The `4 × 4` Jimbo–Drinfeld `R`-matrix `R(q) ∈ End(K² ⊗ K²)` with parameter `q` (`q * qinv = 1`). -/
def jimboR {K : Type*} [Ring K] (q qinv : K) (i j k l : Fin 2) : K :=
  if i = 0 ∧ j = 0 ∧ k = 0 ∧ l = 0 then qinv
  else if i = 1 ∧ j = 1 ∧ k = 1 ∧ l = 1 then qinv
  else if i = 0 ∧ j = 1 ∧ k = 0 ∧ l = 1 then 1
  else if i = 1 ∧ j = 0 ∧ k = 1 ∧ l = 0 then 1
  else if i = 0 ∧ j = 1 ∧ k = 1 ∧ l = 0 then qinv - q
  else 0

/-- Componentwise Quantum Yang–Baxter Equation `R₁₂ R₁₃ R₂₃ = R₂₃ R₁₃ R₁₂` in `End((Kⁿ)⊗³)`. -/
def satisfiesQYBE {K : Type*} [Ring K] {n : ℕ}
    (R : Fin n → Fin n → Fin n → Fin n → K) : Prop :=
  ∀ i j k r s t : Fin n,
    (Finset.univ.sum fun a => Finset.univ.sum fun b => Finset.univ.sum fun c =>
      R i j a b * R a k r c * R b c s t) =
    (Finset.univ.sum fun a => Finset.univ.sum fun b => Finset.univ.sum fun c =>
      R j k b c * R i c a t * R a b r s)

/-- The FRT `RTT` quadratic relations `R₁₂ U₁ U₂ = U₂ U₁ R₁₂` for a matrix `U ∈ M_n(H)`. -/
def satisfiesRTT {K H : Type*} [CommRing K] [Ring H] [Algebra K H] {n : ℕ}
    (R : Fin n → Fin n → Fin n → Fin n → K) (U : Fin n → Fin n → H) : Prop :=
  ∀ i j r s : Fin n,
    (Finset.univ.sum fun k => Finset.univ.sum fun l =>
      algebraMap K H (R i j k l) * (U k r * U l s)) =
    (Finset.univ.sum fun k => Finset.univ.sum fun l =>
      (U j l * U i k) * algebraMap K H (R k l r s))

/-- The six Manin relations defining the quantum matrix bialgebra `𝒪_q(M₂)`. -/
def satisfiesManinOq {K H : Type*} [CommRing K] [Ring H] [Algebra K H]
    (q qinv : K) (U : Fin 2 → Fin 2 → H) : Prop :=
  U 0 0 * U 0 1 = algebraMap K H q * (U 0 1 * U 0 0) ∧
  U 0 0 * U 1 0 = algebraMap K H q * (U 1 0 * U 0 0) ∧
  U 0 1 * U 1 1 = algebraMap K H q * (U 1 1 * U 0 1) ∧
  U 1 0 * U 1 1 = algebraMap K H q * (U 1 1 * U 1 0) ∧
  U 0 1 * U 1 0 = U 1 0 * U 0 1 ∧
  U 0 0 * U 1 1 - U 1 1 * U 0 0 = algebraMap K H (q - qinv) * (U 0 1 * U 1 0)

/-- The quantum determinant `D_q = a d - q b c` of a `2 × 2` matrix `U`. -/
def qDet {K H : Type*} [CommRing K] [Ring H] [Algebra K H]
    (q : K) (U : Fin 2 → Fin 2 → H) : H :=
  U 0 0 * U 1 1 - algebraMap K H q * (U 0 1 * U 1 0)

/-- A `d × d` matrix corepresentation `U ∈ M_d(H)` with `K`-linear antipode `S : H → H`
satisfying `S(U) U = I` and `U S(U) = I`. -/
def isMatrixCorepWithAntipode {K H : Type*} [CommRing K] [Ring H] [Algebra K H] {d : ℕ}
    (U : Fin d → Fin d → H) (S : H → H) : Prop :=
  (∀ x y, S (x + y) = S x + S y) ∧
  (∀ c x, S (algebraMap K H c * x) = algebraMap K H c * S x) ∧
  (∀ i j, Finset.univ.sum (fun k => S (U i k) * U k j) = if i = j then 1 else 0) ∧
  (∀ i j, Finset.univ.sum (fun k => U i k * S (U k j)) = if i = j then 1 else 0)

/-- A normalized right Haar functional `h : H → K` (`h(1) = 1`, right-invariant on the
matrix-coefficient products `S(U_{ir}) U_{sj}`). -/
def isNormalizedRightHaarOn {K H : Type*} [CommRing K] [Ring H] [Algebra K H] {d : ℕ}
    (U : Fin d → Fin d → H) (S : H → H) (h : H → K) : Prop :=
  (∀ x y, h (x + y) = h x + h y) ∧
  (∀ c x, h (algebraMap K H c * x) = c * h x) ∧
  h 1 = 1 ∧
  (∀ i r s j,
    Finset.univ.sum (fun a => Finset.univ.sum (fun b =>
      algebraMap K H (h (S (U a r) * U s b)) * (S (U i a) * U b j))) =
    algebraMap K H (h (S (U i r) * U s j)))

/-- A projection `P ∈ M_d(K)` (`P² = P`) whose image is a `U`-invariant subcomodule (`U P = P U P`). -/
def isInvariantProj {K H : Type*} [CommRing K] [Ring H] [Algebra K H] {d : ℕ}
    (U : Fin d → Fin d → H) (P : Fin d → Fin d → K) : Prop :=
  (∀ i j, Finset.univ.sum (fun k => P i k * P k j) = P i j) ∧
  (∀ i j, Finset.univ.sum (fun k => U i k * algebraMap K H (P k j)) =
    Finset.univ.sum (fun r => Finset.univ.sum (fun s =>
      algebraMap K H (P i r) * U r s * algebraMap K H (P s j))))

/-- `Q ∈ M_d(K)` is an intertwining projection onto the exact same subspace as `P`
(`Q² = Q`, `Q P = P`, `P Q = Q`, `U Q = Q U`), yielding the invariant complement `I - Q`. -/
def isIntertwinerProj {K H : Type*} [CommRing K] [Ring H] [Algebra K H] {d : ℕ}
    (U : Fin d → Fin d → H) (P Q : Fin d → Fin d → K) : Prop :=
  (∀ i j, Finset.univ.sum (fun k => Q i k * Q k j) = Q i j) ∧
  (∀ i j, Finset.univ.sum (fun k => Q i k * P k j) = P i j) ∧
  (∀ i j, Finset.univ.sum (fun k => P i k * Q k j) = Q i j) ∧
  (∀ i j, Finset.univ.sum (fun k => U i k * algebraMap K H (Q k j)) =
    Finset.univ.sum (fun k => algebraMap K H (Q i k) * U k j))

/-- Coordinate matrix `U` of the 4-element rotation subgroup `C₄ = {I, J, -I, -J} ⊂ SL₂(ℚ)`
in the FRT Hopf algebra `Fun(C₄, ℚ)`. -/
def U_C4 (i j : Fin 2) (g : Fin 4) : ℚ :=
  if i = 0 ∧ j = 0 then (if g = 0 then 1 else if g = 2 then -1 else 0)
  else if i = 0 ∧ j = 1 then (if g = 1 then -1 else if g = 3 then 1 else 0)
  else if i = 1 ∧ j = 0 then (if g = 1 then 1 else if g = 3 then -1 else 0)
  else (if g = 0 then 1 else if g = 2 then -1 else 0)

/-- Antipode `(S f)(g) = f(g⁻¹)` on `Fun(C₄, ℚ)`. -/
def S_C4 (f : Fin 4 → ℚ) (g : Fin 4) : ℚ :=
  f (if g = 0 then 0 else if g = 1 then 3 else if g = 2 then 2 else 1)

/-- Normalized Haar functional `h(f) = (f(0) + f(1) + f(2) + f(3)) / 4` on `Fun(C₄, ℚ)`. -/
def haar_C4 (f : Fin 4 → ℚ) : ℚ :=
  (f 0 + f 1 + f 2 + f 3) / 4

/-- Gaussian rational multiplication on `ℚ × ℚ` representing `ℚ[i]` (`i² = -1`). -/
def qiMul (x y : ℚ × ℚ) : ℚ × ℚ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- Power `(-i)^k` in `ℚ[i] = ℚ × ℚ`. -/
def negIPow (k : ℕ) : ℚ × ℚ :=
  match k % 4 with
  | 0 => (1, 0)
  | 1 => (0, -1)
  | 2 => (-1, 0)
  | _ => (0, 1)

/-- Basis product of `e_u = a^{r₁} b^{s₁} c^{t₁}` and `e_v = a^{r₂} b^{s₂} c^{t₂}`
(`u = r₁ + 4*s₁ + 8*t₁`) in the 16-dimensional restricted quantum group
`H₁₆ = 𝒪_i(SL₂) / (a⁴ - 1, b², c², d⁴ - 1)` over `ℚ[i]`. -/
def mulBasis16 (u v : Fin 16) : Fin 16 × (ℚ × ℚ) :=
  let r1 := u.1 % 4
  let s1 := (u.1 / 4) % 2
  let t1 := u.1 / 8
  let r2 := v.1 % 4
  let s2 := (v.1 / 4) % 2
  let t2 := v.1 / 8
  if h : s1 + s2 ≥ 2 ∨ t1 + t2 ≥ 2 then
    (⟨0, by decide⟩, (0, 0))
  else
    let idx := (r1 + r2) % 4 + 4 * (s1 + s2) + 8 * (t1 + t2)
    (⟨idx, by omega⟩, negIPow (r2 * (s1 + t1)))

/-- Multiplication on `H₁₆ = Fin 16 → ℚ × ℚ`. -/
def mul16 (x y : Fin 16 → ℚ × ℚ) (w : Fin 16) : ℚ × ℚ :=
  Finset.univ.sum fun u : Fin 16 =>
    Finset.univ.sum fun v : Fin 16 =>
      let p := mulBasis16 u v
      if p.1 = w then qiMul (qiMul (x u) (y v)) p.2 else (0, 0)

/-- Scalar multiplication by `ℚ[i]` on `H₁₆`. -/
def smul16 (c : ℚ × ℚ) (x : Fin 16 → ℚ × ℚ) (w : Fin 16) : ℚ × ℚ :=
  qiMul c (x w)

/-- Unit element `1 = e₀` in `H₁₆`. -/
def one16 (w : Fin 16) : ℚ × ℚ :=
  if w.1 = 0 then (1, 0) else (0, 0)

/-- Fundamental `2 × 2` FRT generator matrix `U₁₆ = [[a, b], [c, d]]` in `H₁₆`,
where `a = e₁`, `b = e₄`, `c = e₈`, and `d = e₃ + i e₁₅ = a³ (1 + i b c)`. -/
def U16 (i j : Fin 2) (w : Fin 16) : ℚ × ℚ :=
  if i = 0 ∧ j = 0 then (if w.1 = 1 then (1, 0) else (0, 0))
  else if i = 0 ∧ j = 1 then (if w.1 = 4 then (1, 0) else (0, 0))
  else if i = 1 ∧ j = 0 then (if w.1 = 8 then (1, 0) else (0, 0))
  else (if w.1 = 3 then (1, 0) else if w.1 = 15 then (0, 1) else (0, 0))

/-- Antipode matrix `S(U₁₆) = [[d, i b], [-i c, a]]` in `H₁₆`. -/
def SU16 (i j : Fin 2) : Fin 16 → ℚ × ℚ :=
  if i = 0 ∧ j = 0 then U16 1 1
  else if i = 0 ∧ j = 1 then smul16 (0, 1) (U16 0 1)
  else if i = 1 ∧ j = 0 then smul16 (0, -1) (U16 1 0)
  else U16 0 0

theorem main :
    -- (1) Quantum Yang–Baxter Equation for Jimbo's R-matrix over any commutative ring
    (∀ (K : Type) [CommRing K] (q qinv : K), q * qinv = 1 →
      satisfiesQYBE (jimboR q qinv)) ∧
    -- (2) FRT RTT ⇔ Manin 𝒪_q(M₂), centrality of D_q, and antipode identities on D_q = 1
    (∀ (K H : Type) [CommRing K] [Ring H] [Algebra K H] (q qinv : K),
      q * qinv = 1 → ∀ U : Fin 2 → Fin 2 → H,
      (satisfiesRTT (jimboR q qinv) U ↔ satisfiesManinOq q qinv U) ∧
      (satisfiesRTT (jimboR q qinv) U →
        (∀ i j : Fin 2, qDet q U * U i j = U i j * qDet q U) ∧
        (qDet q U = 1 →
          let SU : Fin 2 → Fin 2 → H := fun i j =>
            if i = 0 ∧ j = 0 then U 1 1
            else if i = 0 ∧ j = 1 then algebraMap K H (-qinv) * U 0 1
            else if i = 1 ∧ j = 0 then algebraMap K H (-q) * U 1 0
            else U 0 0
          (∀ i j, Finset.univ.sum (fun k => SU i k * U k j) = if i = j then 1 else 0) ∧
          (∀ i j, Finset.univ.sum (fun k => U i k * SU k j) = if i = j then 1 else 0)))) ∧
    -- (3) General Maschke cosemisimplicity theorem via normalized right Haar functional
    (∀ (K H : Type) [CommRing K] [Ring H] [Algebra K H] (d : ℕ)
      (U : Fin d → Fin d → H) (S : H → H) (h : H → K),
      isMatrixCorepWithAntipode (K := K) U S →
      isNormalizedRightHaarOn U S h →
      ∀ P : Fin d → Fin d → K, isInvariantProj U P →
        ∃ Q : Fin d → Fin d → K, isIntertwinerProj U P Q) ∧
    -- (4) Concrete cosemisimple FRT Hopf algebra Fun(C₄, ℚ) at q = 1
    ((∀ i j : Fin 2, U_C4 i j ≠ 0) ∧
      satisfiesRTT (jimboR (1 : ℚ) 1) U_C4 ∧
      qDet (1 : ℚ) U_C4 = 1 ∧
      isMatrixCorepWithAntipode (K := ℚ) U_C4 S_C4 ∧
      isNormalizedRightHaarOn U_C4 S_C4 haar_C4) ∧
    -- (5a) General root-of-unity Haar obstruction at [2]_q = q + q⁻¹ = 0
    (∀ (K H : Type) [CommRing K] [Ring H] [Algebra K H] (q qinv : K),
      q * qinv = 1 → ∀ (U : Fin 2 → Fin 2 → H) (h : H → K),
      satisfiesRTT (jimboR q qinv) U →
      qDet q U = 1 →
      (∀ x y, h (x + y) = h x + h y) →
      (∀ c x, h (algebraMap K H c * x) = c * h x) →
      h 1 = 1 →
      -- Right invariance on Δ(bc) = ac⊗ba + ad⊗bc + bc⊗da + bd⊗dc
      (algebraMap K H (h (U 0 0 * U 1 0)) * (U 0 1 * U 0 0) +
        algebraMap K H (h (U 0 0 * U 1 1)) * (U 0 1 * U 1 0) +
        algebraMap K H (h (U 0 1 * U 1 0)) * (U 1 1 * U 0 0) +
        algebraMap K H (h (U 0 1 * U 1 1)) * (U 1 1 * U 1 0) =
        algebraMap K H (h (U 0 1 * U 1 0))) →
      -- Linear independence of {1, ba, bc, dc}
      (∀ c0 c1 c2 c3 : K,
        algebraMap K H c0 + algebraMap K H c1 * (U 0 1 * U 0 0) +
          algebraMap K H c2 * (U 0 1 * U 1 0) +
          algebraMap K H c3 * (U 1 1 * U 1 0) = 0 →
        c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0) →
      (q + qinv) * h (U 0 1 * U 1 0) = -1) ∧
    -- (5b) Concrete 16-dimensional non-cosemisimple FRT Hopf algebra H₁₆ = 𝒪_i(SL₂)/(a⁴-1,b²,c²,d⁴-1)
    ((∀ x y z, mul16 (mul16 x y) z = mul16 x (mul16 y z)) ∧
      (∀ x, mul16 one16 x = x ∧ mul16 x one16 = x) ∧
      -- All 6 Manin RTT relations for q = i, qinv = -i and D_i = 1
      mul16 (U16 0 0) (U16 0 1) = smul16 (0, 1) (mul16 (U16 0 1) (U16 0 0)) ∧
      mul16 (U16 0 0) (U16 1 0) = smul16 (0, 1) (mul16 (U16 1 0) (U16 0 0)) ∧
      mul16 (U16 0 1) (U16 1 1) = smul16 (0, 1) (mul16 (U16 1 1) (U16 0 1)) ∧
      mul16 (U16 1 0) (U16 1 1) = smul16 (0, 1) (mul16 (U16 1 1) (U16 1 0)) ∧
      mul16 (U16 0 1) (U16 1 0) = mul16 (U16 1 0) (U16 0 1) ∧
      mul16 (U16 0 0) (U16 1 1) - mul16 (U16 1 1) (U16 0 0) =
        smul16 (0, 2) (mul16 (U16 0 1) (U16 1 0)) ∧
      mul16 (U16 0 0) (U16 1 1) - smul16 (0, 1) (mul16 (U16 0 1) (U16 1 0)) = one16 ∧
      -- Antipode identities S(U₁₆) U₁₆ = I = U₁₆ S(U₁₆)
      (∀ i j : Fin 2,
        (Finset.univ.sum fun k : Fin 2 => mul16 (SU16 i k) (U16 k j)) =
          if i = j then one16 else 0) ∧
      (∀ i j : Fin 2,
        (Finset.univ.sum fun k : Fin 2 => mul16 (U16 i k) (SU16 k j)) =
          if i = j then one16 else 0) ∧
      -- No normalized right Haar functional exists on H₁₆ (hence H₁₆ is not cosemisimple)
      (¬ ∃ h : (Fin 16 → ℚ × ℚ) → ℚ × ℚ,
        (∀ x y, h (x + y) = h x + h y) ∧
        (∀ c x, h (smul16 c x) = qiMul c (h x)) ∧
        h one16 = (1, 0) ∧
        smul16 (h (mul16 (U16 0 0) (U16 1 0))) (mul16 (U16 0 1) (U16 0 0)) +
          smul16 (h (mul16 (U16 0 0) (U16 1 1))) (mul16 (U16 0 1) (U16 1 0)) +
          smul16 (h (mul16 (U16 0 1) (U16 1 0))) (mul16 (U16 1 1) (U16 0 0)) +
          smul16 (h (mul16 (U16 0 1) (U16 1 1))) (mul16 (U16 1 1) (U16 1 0)) =
          smul16 (h (mul16 (U16 0 1) (U16 1 0))) one16)) := by
  sorry

end OMA.S_mo_229050
