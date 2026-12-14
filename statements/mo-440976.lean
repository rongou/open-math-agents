import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Multiplicative Invariants of Non-Reduced Root Systems (`mo-440976`)

Formalization of the multiplicative invariant theory for the irreducible non-reduced root system
`BC_n` (`n ≥ 1`), answering MathOverflow 440976 (*Multiplicative invariants of non-reduced root
systems*):

1. **Weight lattice characterization (`P(BC_n) = ℤⁿ ⊊ P(B_n)`)**: For every `n ≥ 1`, integrality
   against the non-reduced root system `BC_n = {±e_i, ±e_i ± e_j, ±2e_i}` forces all coordinates
   to be integers (`P(BC_n) = ℤⁿ`), strictly excluding the half-integral spin weight
   `(1/2, …, 1/2) ∈ P(B_n)`.
2. **Bourbaki multiplicative invariant theorem for `BC_n`**: For every commutative ring `R` and
   every `n ≥ 1`, let `W(BC_n) = (ℤ/2ℤ)ⁿ ⋊ S_n` act on the group algebra `R[P(BC_n)] = R[ℤⁿ]`.
   Each fundamental orbit sum `m_{ω_k} = ∑_{μ ∈ W(BC_n)·ω_k} e^μ` (`k : Fin n`, where
   `ω_k = e_0 + ⋯ + e_k`) is `W(BC_n)`-invariant and supported with coefficient `1` on the exact
   `W(BC_n)`-orbit of `ω_k`. Moreover, the evaluation homomorphism
   `evalFund : R[T_0, …, T_{n-1}] → R[ℤⁿ]`, `T_k ↦ m_{ω_k}`, is an injective `R`-algebra
   homomorphism whose image is precisely the invariant subalgebra `R[P(BC_n)]^{W(BC_n)}`.
3. **Sublattice non-polynomiality obstruction (Richardson's `k[A]^{W_0}`)**: Over any field `K`
   for `n = 3`, on the index-2 `W(BC_3)`-invariant sublattice
   `L_even = {λ ∈ ℤ³ | 2 ∣ (λ_0 + λ_1 + λ_2)}`, the invariants `u = m_{ω_0}²`, `v = m_{ω_2}²`,
   and `w = m_{ω_0} m_{ω_2}` lie in `K[L_even]^{W(BC_3)}` and satisfy `w² = u v`, with `w`
   irreducible in `K[L_even]^{W(BC_3)}` yet dividing neither `u` nor `v` — showing that
   `K[L_even]^{W(BC_3)}` is not a UFD and hence not a polynomial algebra.
-/

namespace OMA.S_mo_440976

universe u

/-- Standard integer basis vector `e_i` in `Fin n → ℤ`. -/
def stdIntVec (n : ℕ) (i : Fin n) : Fin n → ℤ :=
  fun j => if j = i then 1 else 0

/-- The reduced root system `B_n` in `ℤⁿ`: short roots `±e_i` and medium roots `±e_i ± e_j`
    (`i ≠ j`). -/
def IsRootB (n : ℕ) (α : Fin n → ℤ) : Prop :=
  (∃ (i : Fin n) (s : Bool),
    α = fun j => if s then -stdIntVec n i j else stdIntVec n i j) ∨
  (∃ (i k : Fin n) (s₁ s₂ : Bool), i ≠ k ∧
    α = fun j =>
      (if s₁ then -stdIntVec n i j else stdIntVec n i j) +
      (if s₂ then -stdIntVec n k j else stdIntVec n k j))

/-- The non-reduced root system `BC_n` in `ℤⁿ`: `B_n` together with the doubled long roots
    `±2e_i`. -/
def IsRootBC (n : ℕ) (α : Fin n → ℤ) : Prop :=
  IsRootB n α ∨
  (∃ (i : Fin n) (s : Bool),
    α = fun j => if s then -(2 * stdIntVec n i j) else 2 * stdIntVec n i j)

/-- A half-integral vector `λ = (1/2) v` (`v : Fin n → ℤ`) lies in the weight lattice of a root
    system `Phi` iff `⟨λ, α^∨⟩ = (v · α) / (α · α) ∈ ℤ` for every `α ∈ Phi`. -/
def IsHalfIntegralWeight (n : ℕ) (Phi : (Fin n → ℤ) → Prop) (v : Fin n → ℤ) : Prop :=
  ∀ α : Fin n → ℤ, Phi α → (∑ i : Fin n, α i * α i) ∣ (∑ i : Fin n, v i * α i)

/-- Elements of the hyperoctahedral Weyl group `W(BC_n) = (ℤ/2ℤ)ⁿ ⋊ S_n`. -/
structure SignedPerm (n : ℕ) where
  sign : Fin n → Bool
  perm : Equiv.Perm (Fin n)

/-- Action of `w ∈ W(BC_n)` on the weight lattice `P(BC_n) = ℤⁿ`. -/
def weylActWeight {n : ℕ} (w : SignedPerm n) (μ : Fin n → ℤ) : Fin n → ℤ :=
  fun i => if w.sign i then -μ (w.perm.symm i) else μ (w.perm.symm i)

/-- Induced action of `w ∈ W(BC_n)` on the group algebra `R[ℤⁿ] = (Fin n → ℤ) →₀ R`. -/
noncomputable def weylAct {R : Type u} [CommRing R] {n : ℕ}
    (w : SignedPerm n) (f : (Fin n → ℤ) →₀ R) : (Fin n → ℤ) →₀ R :=
  f.sum fun μ a => Finsupp.single (weylActWeight w μ) a

/-- An element of `R[ℤⁿ]` is `W(BC_n)`-invariant if it is fixed by every signed permutation. -/
def IsWeylInvariant {R : Type u} [CommRing R] {n : ℕ} (f : (Fin n → ℤ) →₀ R) : Prop :=
  ∀ w : SignedPerm n, weylAct w f = f

/-- Multiplicative identity `e^0` in the group algebra `R[ℤⁿ]`. -/
noncomputable def laurentOne {R : Type u} [CommRing R] {n : ℕ} : (Fin n → ℤ) →₀ R :=
  Finsupp.single 0 1

/-- Convolution multiplication in the group algebra `R[ℤⁿ]`. -/
noncomputable def laurentMul {R : Type u} [CommRing R] {n : ℕ}
    (f g : (Fin n → ℤ) →₀ R) : (Fin n → ℤ) →₀ R :=
  f.sum fun μ a => g.sum fun ν b => Finsupp.single (μ + ν) (a * b)

/-- Nonnegative integer power in `R[ℤⁿ]` with respect to `laurentMul`. -/
noncomputable def laurentPow {R : Type u} [CommRing R] {n : ℕ}
    (f : (Fin n → ℤ) →₀ R) : ℕ → (Fin n → ℤ) →₀ R
  | 0 => laurentOne
  | k + 1 => laurentMul (laurentPow f k) f

/-- Multiplicative identity `1` in the polynomial algebra `R[T_0, …, T_{n-1}] = (Fin n → ℕ) →₀ R`. -/
noncomputable def polyOne {R : Type u} [CommRing R] {n : ℕ} : (Fin n → ℕ) →₀ R :=
  Finsupp.single 0 1

/-- Convolution multiplication in the polynomial algebra `R[T_0, …, T_{n-1}] = (Fin n → ℕ) →₀ R`. -/
noncomputable def polyMul {R : Type u} [CommRing R] {n : ℕ}
    (p q : (Fin n → ℕ) →₀ R) : (Fin n → ℕ) →₀ R :=
  p.sum fun e₁ a => q.sum fun e₂ b => Finsupp.single (e₁ + e₂) (a * b)

/-- The `k`-th fundamental weight `ω_k = e_0 + ⋯ + e_k ∈ ℤⁿ` of `BC_n` (`k : Fin n`). -/
def fundWeight (n : ℕ) (k : Fin n) : Fin n → ℤ :=
  fun i => if i.val ≤ k.val then 1 else 0

/-- Decode a ternary coordinate `Fin 3` into `{-1, 0, 1} ⊂ ℤ`. -/
def decodeSign : Fin 3 → ℤ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => -1

/-- The `k`-th fundamental `W(BC_n)`-orbit sum `m_{ω_k} = ∑_{μ ∈ W(BC_n)·ω_k} e^μ ∈ R[ℤⁿ]`,
    equivalently the `(k+1)`-th elementary symmetric polynomial in `e^{e_i} + e^{-e_i}`. -/
noncomputable def fundOrbitSum (R : Type u) [CommRing R] (n : ℕ) (k : Fin n) :
    (Fin n → ℤ) →₀ R :=
  ∑ c ∈ Finset.univ.filter (fun c : Fin n → Fin 3 =>
      (Finset.univ.filter (fun i : Fin n => c i ≠ 0)).card = k.val + 1),
    Finsupp.single (fun i => decodeSign (c i)) (1 : R)

/-- Evaluation homomorphism `R[T_0, …, T_{n-1}] → R[ℤⁿ]` sending `T_k ↦ m_{ω_k}`. -/
noncomputable def evalFund {R : Type u} [CommRing R] {n : ℕ}
    (p : (Fin n → ℕ) →₀ R) : (Fin n → ℤ) →₀ R :=
  p.sum fun e a =>
    laurentMul (Finsupp.single 0 a)
      ((List.finRange n).foldl
        (fun acc k => laurentMul acc (laurentPow (fundOrbitSum R n k) (e k)))
        laurentOne)

/-- Membership in the index-2 even sublattice algebra `R[L_even] ⊆ R[ℤⁿ]`, where
    `L_even = {μ ∈ ℤⁿ | 2 ∣ ∑ i, μ i}`. -/
def InEvenSublattice {R : Type u} [CommRing R] {n : ℕ} (f : (Fin n → ℤ) →₀ R) : Prop :=
  ∀ μ : Fin n → ℤ, f μ ≠ 0 → 2 ∣ (∑ i : Fin n, μ i)

/-- Main theorem (`mo-440976`):
    1. **Weight lattice of `BC_n`**: For all `n ≥ 1`, `P(BC_n) = ℤⁿ ⊊ P(B_n)`.
    2. **Bourbaki multiplicative invariant theorem for `BC_n`**: For every commutative ring `R` and
       `n ≥ 1`, the fundamental orbit sums `fundOrbitSum R n k` (`k : Fin n`) are `W(BC_n)`-invariant
       indicator sums on `W(BC_n) · ω_k`, and `evalFund : R[T_0, …, T_{n-1}] → R[ℤⁿ]` is an
       injective ring homomorphism whose image is exactly `R[P(BC_n)]^{W(BC_n)}`.
    3. **Richardson sublattice obstruction (`n = 3`)**: Over any field `K`, the even sublattice
       invariant algebra `K[L_even]^{W(BC_3)}` contains `u = m_{ω_0}²`, `v = m_{ω_2}²`,
       `w = m_{ω_0} m_{ω_2}` with `w² = u v`, where `w` is irreducible in `K[L_even]^{W(BC_3)}`
       yet divides neither `u` nor `v` (hence `K[L_even]^{W(BC_3)}` is not a UFD / polynomial ring). -/
theorem main :
    (∀ (n : ℕ), 1 ≤ n →
      (∀ v : Fin n → ℤ, IsHalfIntegralWeight n (IsRootBC n) v ↔ ∀ i, 2 ∣ v i) ∧
      IsHalfIntegralWeight n (IsRootB n) (fun _ => 1) ∧
      ¬ IsHalfIntegralWeight n (IsRootBC n) (fun _ => 1)) ∧
    (∀ (R : Type u) [CommRing R] (n : ℕ), 1 ≤ n →
      (∀ k : Fin n,
        IsWeylInvariant (fundOrbitSum R n k) ∧
        (∀ μ : Fin n → ℤ, (∃ w : SignedPerm n, weylActWeight w (fundWeight n k) = μ) →
          fundOrbitSum R n k μ = 1) ∧
        (∀ μ : Fin n → ℤ, (¬ ∃ w : SignedPerm n, weylActWeight w (fundWeight n k) = μ) →
          fundOrbitSum R n k μ = 0)) ∧
      evalFund (R := R) (n := n) polyOne = laurentOne ∧
      (∀ p q : (Fin n → ℕ) →₀ R,
        evalFund (R := R) (n := n) (p + q) = evalFund p + evalFund q) ∧
      (∀ p q : (Fin n → ℕ) →₀ R,
        evalFund (R := R) (n := n) (polyMul p q) = laurentMul (evalFund p) (evalFund q)) ∧
      (∀ p : (Fin n → ℕ) →₀ R, IsWeylInvariant (evalFund (R := R) (n := n) p)) ∧
      (∀ p q : (Fin n → ℕ) →₀ R,
        evalFund (R := R) (n := n) p = evalFund q → p = q) ∧
      (∀ f : (Fin n → ℤ) →₀ R, IsWeylInvariant f →
        ∃ p : (Fin n → ℕ) →₀ R, evalFund p = f)) ∧
    (∀ (K : Type u) [Field K],
      let u := laurentMul (fundOrbitSum K 3 ⟨0, by omega⟩) (fundOrbitSum K 3 ⟨0, by omega⟩)
      let v := laurentMul (fundOrbitSum K 3 ⟨2, by omega⟩) (fundOrbitSum K 3 ⟨2, by omega⟩)
      let w := laurentMul (fundOrbitSum K 3 ⟨0, by omega⟩) (fundOrbitSum K 3 ⟨2, by omega⟩)
      IsWeylInvariant u ∧ InEvenSublattice u ∧
      IsWeylInvariant v ∧ InEvenSublattice v ∧
      IsWeylInvariant w ∧ InEvenSublattice w ∧
      laurentMul w w = laurentMul u v ∧
      (¬ ∃ g : (Fin 3 → ℤ) →₀ K,
        IsWeylInvariant g ∧ InEvenSublattice g ∧ laurentMul w g = u) ∧
      (¬ ∃ g : (Fin 3 → ℤ) →₀ K,
        IsWeylInvariant g ∧ InEvenSublattice g ∧ laurentMul w g = v) ∧
      (∀ a b : (Fin 3 → ℤ) →₀ K,
        IsWeylInvariant a → InEvenSublattice a →
        IsWeylInvariant b → InEvenSublattice b →
        laurentMul a b = w →
        (∃ c : (Fin 3 → ℤ) →₀ K, laurentMul a c = laurentOne) ∨
        (∃ c : (Fin 3 → ℤ) →₀ K, laurentMul b c = laurentOne))) := by
  sorry

end OMA.S_mo_440976
