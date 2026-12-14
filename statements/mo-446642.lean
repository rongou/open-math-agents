import Mathlib.Algebra.BigOperators.Fin

/-!
# Local cohomology and residues of rational functions at 0 and ∞

Formalization of `mo-446642` (Richard Stanley): for positive integers
`a₁, …, aₛ` and `b₁, …, bₜ` (`s, t > 0`) and `c ∈ ℤ`, let `E_c` be the set of
integer solutions `(α, β) ∈ ℤˢ × ℤᵗ` to `∑ aᵢ αᵢ - ∑ bⱼ βⱼ = c`, and let
`H(z) = z⁻ᶜ / (∏ (1 - z^{aᵢ} xᵢ) ∏ (1 - z^{-bⱼ} yⱼ))`.

We formalize four core results:
1. **Exact rational-function inversion**: under the exact denominator operator
   `D(z) = ∏ (1 - z^{aᵢ} xᵢ) ∏ (1 - z^{-bⱼ} yⱼ)` on formal series, the annulus
   expansion `H_ann`, the Laurent expansion at `0` (`H_0`), and the Laurent
   expansion at `∞` (`H_∞`) all satisfy `D(z) · H(z) = z⁻ᶜ`.
2. **Laurent-series support bounds and uniqueness**: `H_0` is supported in
   `z`-degrees `n ≥ ∑ bⱼ - c` and is the unique formal Laurent series at `z = 0`
   inverting `D(z)` to `z⁻ᶜ`; `H_∞` is supported in `z`-degrees `n ≤ -∑ aᵢ - c`
   and is the unique formal Laurent series at `z = ∞` inverting `D(z)` to `z⁻ᶜ`.
3. **Residue–local-cohomology correspondence and Cohen–Macaulay criterion**:
   the constant term `[z⁰] H_ann` equals the multigraded Hilbert series
   `F(M_c, x, y)`, while the residues of `H(z) dz / z` at `z = 0` and `z = ∞`
   equal `(-1)ᵗ F(Hᵗ(M_c), x, y)` and `(-1)ˢ⁻¹ F(Hˢ(M_c), x, y)` respectively;
   both residues vanish whenever `-∑ aᵢ < c < ∑ bⱼ` (in particular for `c = 0`),
   and globally both residues vanish iff both lower local cohomology series
   `F(Hᵗ(M_c))` and `F(Hˢ(M_c))` vanish.
4. **Multivariate `k`-equation generalization**: for any `k × n` integer system
   `A α = c` and any sign-cone choice `σ : Fin n → Bool`, the signed cone series
   inverts `∏ (1 - z^{A_{·,j}} xⱼ)` to `z⁻ᶜ` and its constant term `[z⁰]`
   equals `(-1)^{|σ⁻¹(true)|}` times the multigraded Hilbert series of the
   corresponding sign cone (recovering `F(M_c, x)` at `σ ≡ false`).
-/

namespace OMA.S_mo_446642

open scoped BigOperators

/-- The linear form `∑ aᵢ αᵢ - ∑ bⱼ βⱼ` defining the grading and the solution set `E_c`. -/
def linForm {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ)
    (α : Fin s → ℤ) (β : Fin t → ℤ) : ℤ :=
  (∑ i : Fin s, (a i : ℤ) * α i) - (∑ j : Fin t, (b j : ℤ) * β j)

/-- Multiplication of a formal series `F(z, x, y)` by the factor `(1 - z^{aᵢ} xᵢ)`. -/
def mulOneSubX {s t : ℕ} (a : Fin s → ℕ) (i : Fin s)
    (F : ℤ → (Fin s → ℤ) → (Fin t → ℤ) → ℤ) :
    ℤ → (Fin s → ℤ) → (Fin t → ℤ) → ℤ :=
  fun n α β => F n α β - F (n - (a i : ℤ)) (Function.update α i (α i - 1)) β

/-- Multiplication of a formal series `F(z, x, y)` by the factor `(1 - z^{-bⱼ} yⱼ)`. -/
def mulOneSubY {s t : ℕ} (b : Fin t → ℕ) (j : Fin t)
    (F : ℤ → (Fin s → ℤ) → (Fin t → ℤ) → ℤ) :
    ℤ → (Fin s → ℤ) → (Fin t → ℤ) → ℤ :=
  fun n α β => F n α β - F (n + (b j : ℤ)) α (Function.update β j (β j - 1))

/-- Multiplication by the full rational denominator
`D(z) = ∏_{i=1}^s (1 - z^{aᵢ} xᵢ) ∏_{j=1}^t (1 - z^{-bⱼ} yⱼ)`. -/
def mulDenom {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ)
    (F : ℤ → (Fin s → ℤ) → (Fin t → ℤ) → ℤ) :
    ℤ → (Fin s → ℤ) → (Fin t → ℤ) → ℤ :=
  (List.finRange t).foldl (fun acc j => mulOneSubY b j acc)
    ((List.finRange s).foldl (fun acc i => mulOneSubX a i acc) F)

/-- The monomial `z^m` as a formal series in `(z, x, y)`. -/
def monomialZ {s t : ℕ} (m : ℤ) : ℤ → (Fin s → ℤ) → (Fin t → ℤ) → ℤ :=
  fun n α β => if n = m ∧ (∀ i, α i = 0) ∧ (∀ j, β j = 0) then 1 else 0

/-- The annulus expansion of `H(z)` (expanding in `xᵢ ≥ 0` and `yⱼ ≥ 0`). -/
def seriesAnn {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ) (c : ℤ) :
    ℤ → (Fin s → ℤ) → (Fin t → ℤ) → ℤ :=
  fun n α β =>
    if n = linForm a b α β - c ∧ (∀ i, 0 ≤ α i) ∧ (∀ j, 0 ≤ β j) then 1 else 0

/-- The formal Laurent expansion of `H(z)` at `z = 0` (expanding in `xᵢ ≥ 0` and `yⱼ < 0`). -/
def seriesZero {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ) (c : ℤ) :
    ℤ → (Fin s → ℤ) → (Fin t → ℤ) → ℤ :=
  fun n α β =>
    if n = linForm a b α β - c ∧ (∀ i, 0 ≤ α i) ∧ (∀ j, β j < 0) then (-1 : ℤ) ^ t else 0

/-- The formal Laurent expansion of `H(z)` at `z = ∞` (expanding in `xᵢ < 0` and `yⱼ ≥ 0`). -/
def seriesInfty {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ) (c : ℤ) :
    ℤ → (Fin s → ℤ) → (Fin t → ℤ) → ℤ :=
  fun n α β =>
    if n = linForm a b α β - c ∧ (∀ i, α i < 0) ∧ (∀ j, 0 ≤ β j) then (-1 : ℤ) ^ s else 0

/-- Multigraded Hilbert series coefficient of `M_c` at multidegree `(α, β)`. -/
def hilbMc {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ) (c : ℤ)
    (α : Fin s → ℤ) (β : Fin t → ℤ) : ℤ :=
  if linForm a b α β = c ∧ (∀ i, 0 ≤ α i) ∧ (∀ j, 0 ≤ β j) then 1 else 0

/-- Multigraded Hilbert series coefficient of `H^t(M_c)` at `(α, β)` (Stanley Theorem 3.3). -/
def hilbHt {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ) (c : ℤ)
    (α : Fin s → ℤ) (β : Fin t → ℤ) : ℤ :=
  if linForm a b α β = c ∧ (∀ i, 0 ≤ α i) ∧ (∀ j, β j < 0) then 1 else 0

/-- Multigraded Hilbert series coefficient of `H^s(M_c)` at `(α, β)` (Stanley Theorem 3.3). -/
def hilbHs {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ) (c : ℤ)
    (α : Fin s → ℤ) (β : Fin t → ℤ) : ℤ :=
  if linForm a b α β = c ∧ (∀ i, α i < 0) ∧ (∀ j, 0 ≤ β j) then 1 else 0

/-- Residue at `z = 0` of `F(z) dz / z`, i.e., `[z⁻¹] (F(z) / z) = [z⁰] F(z)`. -/
def resZero {s t : ℕ} (F : ℤ → (Fin s → ℤ) → (Fin t → ℤ) → ℤ)
    (α : Fin s → ℤ) (β : Fin t → ℤ) : ℤ :=
  F 0 α β

/-- Residue at `z = ∞` of `F(z) dz / z`, i.e., `-[z⁻¹]_{∞} (F(z) / z) = -[z⁰] F(z)`. -/
def resInfty {s t : ℕ} (F : ℤ → (Fin s → ℤ) → (Fin t → ℤ) → ℤ)
    (α : Fin s → ℤ) (β : Fin t → ℤ) : ℤ :=
  -F 0 α β

/-- Multivariate linear system `A α` for `k` equations in `n` variables. -/
def linFormMulti {k n : ℕ} (A : Fin k → Fin n → ℤ) (α : Fin n → ℤ) : Fin k → ℤ :=
  fun r => ∑ j : Fin n, A r j * α j

/-- Multiplication of a multivariate formal series by `(1 - z^{A_{·,j}} xⱼ)`. -/
def mulOneSubMulti {k n : ℕ} (A : Fin k → Fin n → ℤ) (j : Fin n)
    (F : (Fin k → ℤ) → (Fin n → ℤ) → ℤ) : (Fin k → ℤ) → (Fin n → ℤ) → ℤ :=
  fun m α => F m α - F (fun r => m r - A r j) (Function.update α j (α j - 1))

/-- Multiplication by the multivariate denominator `∏_{j=1}^n (1 - z^{A_{·,j}} xⱼ)`. -/
def mulDenomMulti {k n : ℕ} (A : Fin k → Fin n → ℤ)
    (F : (Fin k → ℤ) → (Fin n → ℤ) → ℤ) : (Fin k → ℤ) → (Fin n → ℤ) → ℤ :=
  (List.finRange n).foldl (fun acc j => mulOneSubMulti A j acc) F

/-- The multivariate monomial `z^{m₀}` in `(z₁, …, zₖ, x₁, …, xₙ)`. -/
def monomialZMulti {k n : ℕ} (m₀ : Fin k → ℤ) : (Fin k → ℤ) → (Fin n → ℤ) → ℤ :=
  fun m α => if (∀ r, m r = m₀ r) ∧ (∀ j, α j = 0) then 1 else 0

/-- Signed cone expansion of `z⁻ᶜ / ∏ (1 - z^{A_{·,j}} xⱼ)` for sign choice `σ : Fin n → Bool`
(`false` expands in `αⱼ ≥ 0`, `true` expands in `αⱼ < 0` with factor `-1`). -/
def seriesMulti {k n : ℕ} (A : Fin k → Fin n → ℤ) (c : Fin k → ℤ) (σ : Fin n → Bool) :
    (Fin k → ℤ) → (Fin n → ℤ) → ℤ :=
  fun m α =>
    if (∀ r, m r = linFormMulti A α r - c r) ∧
        (∀ j, if σ j then α j < 0 else 0 ≤ α j)
    then (-1 : ℤ) ^ ((List.finRange n).countP σ)
    else 0

/-- Multigraded Hilbert series coefficient of the sign-cone solution set
`{α ∈ ℤⁿ | A α = c, sign(α) = σ}`. -/
def hilbConeMulti {k n : ℕ} (A : Fin k → Fin n → ℤ) (c : Fin k → ℤ)
    (σ : Fin n → Bool) (α : Fin n → ℤ) : ℤ :=
  if (∀ r, linFormMulti A α r = c r) ∧ (∀ j, if σ j then α j < 0 else 0 ≤ α j)
  then 1 else 0

theorem main :
    (∀ {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ) (c : ℤ),
      mulDenom a b (seriesAnn a b c) = monomialZ (-c) ∧
      mulDenom a b (seriesZero a b c) = monomialZ (-c) ∧
      mulDenom a b (seriesInfty a b c) = monomialZ (-c)) ∧
    (∀ {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ) (c : ℤ),
      (∀ i, 0 < a i) → (∀ j, 0 < b j) →
      (∀ n α β, n < (∑ j : Fin t, (b j : ℤ)) - c → seriesZero a b c n α β = 0) ∧
      (∀ F : ℤ → (Fin s → ℤ) → (Fin t → ℤ) → ℤ,
        (∃ N₀ : ℤ, ∀ n < N₀, ∀ α β, F n α β = 0) →
        mulDenom a b F = monomialZ (-c) →
        F = seriesZero a b c) ∧
      (∀ n α β, -(∑ i : Fin s, (a i : ℤ)) - c < n → seriesInfty a b c n α β = 0) ∧
      (∀ F : ℤ → (Fin s → ℤ) → (Fin t → ℤ) → ℤ,
        (∃ N₁ : ℤ, ∀ n, N₁ < n → ∀ α β, F n α β = 0) →
        mulDenom a b F = monomialZ (-c) →
        F = seriesInfty a b c)) ∧
    (∀ {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ) (c : ℤ),
      0 < s →
      (∀ α β, seriesAnn a b c 0 α β = hilbMc a b c α β) ∧
      (∀ α β, resZero (seriesZero a b c) α β = (-1 : ℤ) ^ t * hilbHt a b c α β) ∧
      (∀ α β, resInfty (seriesInfty a b c) α β = (-1 : ℤ) ^ (s - 1) * hilbHs a b c α β) ∧
      (c < ∑ j : Fin t, (b j : ℤ) →
        ∀ α β, resZero (seriesZero a b c) α β = 0 ∧ hilbHt a b c α β = 0) ∧
      (-(∑ i : Fin s, (a i : ℤ)) < c →
        ∀ α β, resInfty (seriesInfty a b c) α β = 0 ∧ hilbHs a b c α β = 0) ∧
      ((∀ α β, resZero (seriesZero a b c) α β = 0 ∧ resInfty (seriesInfty a b c) α β = 0) ↔
        (∀ α β, hilbHt a b c α β = 0 ∧ hilbHs a b c α β = 0))) ∧
    (∀ {k n : ℕ} (A : Fin k → Fin n → ℤ) (c : Fin k → ℤ) (σ : Fin n → Bool),
      mulDenomMulti A (seriesMulti A c σ) = monomialZMulti (fun r => -c r) ∧
      ∀ α, seriesMulti A c σ (fun _ => 0) α =
        (-1 : ℤ) ^ ((List.finRange n).countP σ) * hilbConeMulti A c σ α) := by
  sorry

end OMA.S_mo_446642
