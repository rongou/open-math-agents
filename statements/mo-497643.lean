/-
MathOverflow 497643: Grassmannians, Schubert symbols and maps on cohomology
https://mathoverflow.net/questions/497643

An elementary Schubert-calculus derivation of the pullback map
`mu* : H*(G_n(C^infty); Z) -> H*((CP^infty)^n; Z) = Z[x_1, ..., x_n]`
along the direct-sum splitting map `mu : (CP^infty)^n -> G_n(C^infty)`, and the
resulting multiplicativity (Whitney sum) formula for Chern classes:

1. Direct geometric intersection numbers over any field `K` between the product
   cycles `Z_alpha = prod_j P(K^{alpha_j + 1})` and the special Chern Schubert
   varieties `Omega_{(1^k)}(ker Phi)` (codimension `k` via a generic map
   `Phi : bigoplus_j K^{alpha_j + 1} -> K^{n - k + 1}`): for `|alpha| = k <= n`,
   generic `Phi` exist, and for every generic `Phi` the intersection is a
   singleton iff `alpha_j <= 1` for all `j`, and empty iff some `alpha_j >= 2`.
   Hence `mu*(c_k) = e_k(x_1, ..., x_n)`.
2. Direct geometric intersection numbers with the dual single-row (Segre)
   Schubert varieties `Omega_{(k)}(ker Psi)` (via a generic map
   `Psi : bigoplus_j K^{alpha_j + 1} -> K^{n + k - 1}`): for `n >= 1` and
   `|alpha| = k`, generic `Psi` exist, and for every generic `Psi` the
   intersection is a singleton for every `alpha`, yielding
   `mu*(s_k) = h_k(x_1, ..., x_n)`, together with the Chern-Segre inversion
   identity `sum_{i=0}^k (-1)^i e_i h_{k-i} = 0` for `k >= 1`.
3. Algebraic independence of `e_1, ..., e_n` (injectivity of
   `mu* : Z[c_1, ..., c_n] -> Z[x_1, ..., x_n]`) and of the product pullback
   `mu_p* otimes mu_q* : Z[c_1, ..., c_p, c'_1, ..., c'_q] -> Z[x_1, ..., x_p, y_1, ..., y_q]`.
4. Elementary symmetric splitting `e_k(x, y) = sum_{i+j=k} e_i(x) e_j(y)` and
   existence and uniqueness of the Whitney sum (multiplicativity) formula
   `oplus*(C_k) = sum_{i+j=k} c_i c'_j` in `H*(G_p x G_q; Z)`.
-/
import Mathlib.Algebra.Field.Defs

namespace OMA.S_mo_497643

/-! ### Finite sums and tuple helpers -/

/-- Sum of a function on `Fin m` for any additive type with `0`. -/
def finSum {α : Type _} [Add α] [Zero α] : ∀ {m : Nat}, (Fin m → α) → α
  | 0, _ => 0
  | _ + 1, f => finSum (fun i => f i.castSucc) + f ⟨_, Nat.lt_succ_self _⟩

/-- Append an element to the end of a `Fin m`-indexed tuple. -/
def snoc {α : Type _} {m : Nat} (f : Fin m → α) (a : α) : Fin (m + 1) → α :=
  fun i => if h : i.val < m then f ⟨i.val, h⟩ else a

/-! ### Projective spaces, product cycles, and Schubert varieties over a field `K` -/

/-- Nonzero vectors in `K^{d+1}`. -/
def NZVec (K : Type _) [Field K] (d : Nat) : Type _ :=
  { v : Fin (d + 1) → K // ∃ r : Fin (d + 1), v r ≠ 0 }

/-- Projective equivalence on nonzero vectors in `K^{d+1}`. -/
def ProjEquiv {K : Type _} [Field K] {d : Nat} (u v : NZVec K d) : Prop :=
  ∃ c : K, c ≠ 0 ∧ ∀ r : Fin (d + 1), u.val r = c * v.val r

/-- Setoid defining projective space `P(K^{d+1})`. -/
def projSetoid (K : Type _) [Field K] (d : Nat) : Setoid (NZVec K d) where
  r := ProjEquiv
  iseqv :=
    { refl := fun u =>
        ⟨1, by
          intro h
          obtain ⟨a, b, hab⟩ := Nontrivial.exists_pair_ne (α := K)
          apply hab
          calc
            a = a * 1 := (mul_one a).symm
            _ = a * 0 := by rw [h]
            _ = 0 := mul_zero a
            _ = b * 0 := (mul_zero b).symm
            _ = b * 1 := by rw [← h]
            _ = b := mul_one b,
         fun r => (one_mul (u.val r)).symm⟩
      symm := fun {u v} ⟨c, hc, hEq⟩ =>
        ⟨c⁻¹, by
          intro hinv
          have h1 : (1 : K) = 0 := by
            calc
              (1 : K) = c * c⁻¹ := (Field.mul_inv_cancel c hc).symm
              _ = c * 0 := by rw [hinv]
              _ = 0 := mul_zero c
          obtain ⟨a, b, hab⟩ := Nontrivial.exists_pair_ne (α := K)
          apply hab
          calc
            a = a * 1 := (mul_one a).symm
            _ = a * 0 := by rw [h1]
            _ = 0 := mul_zero a
            _ = b * 0 := (mul_zero b).symm
            _ = b * 1 := by rw [← h1]
            _ = b := mul_one b,
         fun r => by
          calc
            v.val r = 1 * v.val r := (one_mul _).symm
            _ = (c⁻¹ * c) * v.val r := by rw [mul_comm c⁻¹ c, Field.mul_inv_cancel c hc]
            _ = c⁻¹ * (c * v.val r) := mul_assoc _ _ _
            _ = c⁻¹ * u.val r := by rw [← hEq r]⟩
      trans := fun {u v w} ⟨c1, hc1, hEq1⟩ ⟨c2, hc2, hEq2⟩ =>
        ⟨c1 * c2, by
          intro hmul
          have hc20 : c2 = 0 := by
            calc
              c2 = 1 * c2 := (one_mul c2).symm
              _ = (c1⁻¹ * c1) * c2 := by rw [mul_comm c1⁻¹ c1, Field.mul_inv_cancel c1 hc1]
              _ = c1⁻¹ * (c1 * c2) := mul_assoc _ _ _
              _ = c1⁻¹ * 0 := by rw [hmul]
              _ = 0 := mul_zero _
          exact hc2 hc20,
         fun r => by rw [hEq1 r, hEq2 r, mul_assoc]⟩ }

/-- Projective space `P(K^{d+1})` of lines in `K^{d+1}`. -/
def ProjSpace (K : Type _) [Field K] (d : Nat) : Type _ :=
  Quotient (projSetoid K d)

/-- Multi-index (exponent tuple) in `N^n`. -/
abbrev Monom (n : Nat) := Fin n → Nat

/-- Total degree `|alpha| = sum_j alpha_j`. -/
def monomDeg {n : Nat} (α : Monom n) : Nat :=
  finSum α

/-- Product of projective spaces `Z_alpha = prod_{j : Fin n} P(K^{alpha_j + 1})`. -/
abbrev ProductCycle (K : Type _) [Field K] (n : Nat) (α : Monom n) : Type _ :=
  ∀ j : Fin n, ProjSpace K (α j)

/-- A linear map `Phi : bigoplus_j K^{alpha_j + 1} -> K^{n - k + 1}` defining
the codimension-`(n - k + 1)` subspace `W = ker Phi` for the Chern Schubert
variety `Omega_{(1^k)}(W)`. -/
abbrev ChernMap (K : Type _) [Field K] {n : Nat} (α : Monom n) (k : Nat) : Type _ :=
  (j : Fin n) → Fin (α j + 1) → Fin (n - k + 1) → K

/-- Pairing of a covector `eta : (K^{n-k+1})*` with `Phi(iota_j(v))`. -/
def evalCovector {K : Type _} [Field K] {n k : Nat} {α : Monom n}
    (Φ : ChernMap K α k) (η : Fin (n - k + 1) → K)
    (j : Fin n) (v : Fin (α j + 1) → K) : K :=
  finSum (fun r => v r * finSum (fun s => η s * Φ j r s))

/-- A point `L = ([v_0], ..., [v_{n-1}])` of `Z_alpha` lies in the intersection
`mu(Z_alpha) cap Omega_{(1^k)}(ker Phi)` iff `dim(Phi(mu(L))) <= n - k`, i.e.,
there exists a nonzero covector `eta : (K^{n-k+1})*` annihilating `Phi(L_j)`
for every `j`. -/
def InChernSchubert {K : Type _} [Field K] {n k : Nat} {α : Monom n}
    (Φ : ChernMap K α k) (L : ProductCycle K n α) : Prop :=
  ∃ η : Fin (n - k + 1) → K, (∃ s, η s ≠ 0) ∧
    ∀ j : Fin n, ∃ v : NZVec K (α j),
      Quotient.mk (projSetoid K (α j)) v = L j ∧
      evalCovector Φ η j v.val = 0

/-- Genericity condition on `Phi : bigoplus_j K^{alpha_j + 1} -> K^{n - k + 1}`
for `|alpha| = k <= n`:
- If some `alpha_j >= 2` (so at least `n - k + 1` coordinates have `alpha_j = 0`),
  the fixed vectors `{Phi(j, 0) : alpha_j = 0}` span `K^{n - k + 1}`.
- If all `alpha_j <= 1` (so exactly `n - k` coordinates have `alpha_j = 0`),
  the annihilator of `{Phi(j, 0) : alpha_j = 0}` is 1-dimensional, spanned by
  some nonzero `eta_0`, and for every `j` with `alpha_j = 1` the 2-plane
  `Phi(j, .)` is transverse to `ker eta_0`. -/
def IsGenericChern {K : Type _} [Field K] {n k : Nat} {α : Monom n}
    (Φ : ChernMap K α k) : Prop :=
  ((∃ j : Fin n, α j ≥ 2) →
    ∀ η : Fin (n - k + 1) → K,
      (∀ j : Fin n, α j = 0 → finSum (fun s => η s * Φ j ⟨0, Nat.zero_lt_succ _⟩ s) = 0) →
      ∀ s, η s = 0) ∧
  ((∀ j : Fin n, α j ≤ 1) →
    ∃ η₀ : Fin (n - k + 1) → K, (∃ s, η₀ s ≠ 0) ∧
      (∀ j : Fin n, α j = 0 →
        finSum (fun s => η₀ s * Φ j ⟨0, Nat.zero_lt_succ _⟩ s) = 0) ∧
      (∀ η : Fin (n - k + 1) → K,
        (∀ j : Fin n, α j = 0 →
          finSum (fun s => η s * Φ j ⟨0, Nat.zero_lt_succ _⟩ s) = 0) →
        ∃ c : K, ∀ s, η s = c * η₀ s) ∧
      (∀ (j : Fin n) (h1 : α j = 1),
        finSum (fun s => η₀ s * Φ j ⟨0, Nat.zero_lt_succ _⟩ s) ≠ 0 ∨
        finSum (fun s => η₀ s * Φ j ⟨1, by omega⟩ s) ≠ 0))

/-- A linear map `Psi : bigoplus_j K^{alpha_j + 1} -> K^{n + k - 1}` defining
the subspace `W = ker Psi` for the single-row (Segre) Schubert variety
`Omega_{(k)}(W)`. -/
abbrev SegreMap (K : Type _) [Field K] {n : Nat} (α : Monom n) (k : Nat) : Type _ :=
  (j : Fin n) → Fin (α j + 1) → Fin (n + k - 1) → K

/-- Application of `Psi` to a vector `u` in `bigoplus_j K^{alpha_j + 1}`. -/
def applySegre {K : Type _} [Field K] {n k : Nat} {α : Monom n}
    (Ψ : SegreMap K α k) (u : ∀ j : Fin n, Fin (α j + 1) → K)
    (s : Fin (n + k - 1)) : K :=
  finSum (fun j => finSum (fun r => u j r * Ψ j r s))

/-- A point `L = ([v_0], ..., [v_{n-1}])` of `Z_alpha` lies in the intersection
`mu(Z_alpha) cap Omega_{(k)}(ker Psi)` iff `dim(mu(L) cap ker Psi) >= 1`, i.e.,
there is a nonzero linear combination of the `v_j` in `ker Psi`. -/
def InSegreSchubert {K : Type _} [Field K] {n k : Nat} {α : Monom n}
    (Ψ : SegreMap K α k) (L : ProductCycle K n α) : Prop :=
  ∃ (c : Fin n → K) (v : ∀ j : Fin n, NZVec K (α j)),
    (∃ j, c j ≠ 0) ∧
    (∀ j, Quotient.mk (projSetoid K (α j)) (v j) = L j) ∧
    (∀ s : Fin (n + k - 1), applySegre Ψ (fun j r => c j * (v j).val r) s = 0)

/-- Genericity condition on `Psi : bigoplus_j K^{alpha_j + 1} -> K^{n + k - 1}`:
`ker Psi` is 1-dimensional, spanned by a vector `w` whose `j`-th block `w j`
is nonzero for every `j`. -/
def IsGenericSegre {K : Type _} [Field K] {n k : Nat} {α : Monom n}
    (Ψ : SegreMap K α k) : Prop :=
  ∃ w : ∀ j : Fin n, NZVec K (α j),
    (∀ s : Fin (n + k - 1), applySegre Ψ (fun j => (w j).val) s = 0) ∧
    (∀ u : ∀ j : Fin n, Fin (α j + 1) → K,
      (∀ s : Fin (n + k - 1), applySegre Ψ u s = 0) →
      ∃ c : K, ∀ j r, u j r = c * (w j).val r)

/-! ### Cohomology rings `Z[x_1, ..., x_n]`, symmetric polynomials, and Whitney sum -/

/-- Formal series / cohomology elements in `Z[[x_1, ..., x_n]]`. -/
abbrev Series (n : Nat) := Monom n → Int

/-- Zero series. -/
def seriesZero {n : Nat} : Series n := fun _ => 0

/-- Unit series `1`. -/
def seriesOne {n : Nat} : Series n := fun α => if monomDeg α = 0 then 1 else 0

/-- Exact Cauchy product of series in `n` variables. -/
def seriesMul : ∀ {n : Nat}, Series n → Series n → Series n
  | 0, f, g, α => f α * g α
  | n + 1, f, g, α =>
    let last := α ⟨n, Nat.lt_succ_self n⟩
    finSum (m := last + 1) (fun a =>
      seriesMul
        (fun β => f (snoc β a.val))
        (fun γ => g (snoc γ (last - a.val)))
        (fun i => α i.castSucc))

/-- Power of a series. -/
def seriesPow {n : Nat} (f : Series n) : Nat → Series n
  | 0 => seriesOne
  | k + 1 => seriesMul (seriesPow f k) f

/-- Monomial product `prod_{i : Fin m} (imgs i)^{beta_i}` in `Series n`. -/
def seriesMonomProd : ∀ {m n : Nat}, (Fin m → Series n) → Monom m → Series n
  | 0, _, _, _ => seriesOne
  | _ + 1, _, imgs, β =>
    seriesMul
      (seriesMonomProd (fun i => imgs i.castSucc) (fun i => β i.castSucc))
      (seriesPow (imgs ⟨_, Nat.lt_succ_self _⟩) (β ⟨_, Nat.lt_succ_self _⟩))

/-- Sum over all monomials `beta : Monom m` of total degree `<= d`. -/
def sumBoundedMonoms {α : Type _} [Add α] [Zero α] :
    ∀ {m : Nat}, Nat → (Monom m → α) → α
  | 0, _, F => F Fin.elim0
  | _ + 1, d, F =>
    finSum (m := d + 1) (fun a =>
      sumBoundedMonoms (d - a.val) (fun β => F (snoc β a.val)))

/-- A series `P` is a polynomial of total degree at most `d`. -/
def HasDegBound {m : Nat} (d : Nat) (P : Series m) : Prop :=
  ∀ β : Monom m, monomDeg β > d → P β = 0

/-- Polynomial substitution `P(imgs_0, ..., imgs_{m-1})` in `Series n` for a
polynomial `P` of degree bound `d`. -/
def substPoly {m n : Nat} (d : Nat) (imgs : Fin m → Series n) (P : Series m) : Series n :=
  fun α => sumBoundedMonoms d (fun β => P β * seriesMonomProd imgs β α)

/-- `k`-th elementary symmetric polynomial `e_k(x_1, ..., x_n)`. -/
def elemSym (n k : Nat) : Series n :=
  fun α => if monomDeg α = k ∧ ∀ j : Fin n, α j ≤ 1 then 1 else 0

/-- `k`-th complete homogeneous symmetric polynomial `h_k(x_1, ..., x_n)`. -/
def completeSym (n k : Nat) : Series n :=
  fun α => if monomDeg α = k then 1 else 0

/-- Images of the Chern class generators `c_1, ..., c_n` under `mu*`:
`c_{i+1} |-> e_{i+1}(x_1, ..., x_n)`. -/
def chernImgs (n : Nat) : Fin n → Series n :=
  fun i => elemSym n (i.val + 1)

/-- Embed `Series p` into `Series (p + q)` as polynomials in the first `p` variables. -/
def liftLeft (p q : Nat) (f : Series p) : Series (p + q) :=
  fun α =>
    if ∀ j : Fin q, α ⟨p + j.val, Nat.add_lt_add_left j.isLt p⟩ = 0 then
      f (fun i => α ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right p q)⟩)
    else 0

/-- Embed `Series q` into `Series (p + q)` as polynomials in the last `q` variables. -/
def liftRight (p q : Nat) (g : Series q) : Series (p + q) :=
  fun α =>
    if ∀ i : Fin p, α ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right p q)⟩ = 0 then
      g (fun j => α ⟨p + j.val, Nat.add_lt_add_left j.isLt p⟩)
    else 0

/-- Images of the generators `c_1, ..., c_p, c'_1, ..., c'_q` of
`H*(G_p x G_q; Z)` under `mu_p* otimes mu_q*`. -/
def prodChernImgs (p q : Nat) : Fin (p + q) → Series (p + q) :=
  fun idx =>
    if idx.val < p then
      liftLeft p q (elemSym p (idx.val + 1))
    else
      liftRight p q (elemSym q (idx.val - p + 1))

/-- The Whitney sum polynomial `sum_{i + j = k, i <= p, j <= q} c_i c'_j` in
`Z[c_1, ..., c_p, c'_1, ..., c'_q]` (with `c_0 = c'_0 = 1`). -/
def whitneyPoly (p q k : Nat) : Series (p + q) :=
  fun β =>
    if
      (k = 0 ∧ monomDeg β = 0) ∨
      (∃ i : Fin p, i.val + 1 = k ∧
        ∀ r : Fin (p + q), β r = if r.val = i.val then 1 else 0) ∨
      (∃ j : Fin q, j.val + 1 = k ∧
        ∀ r : Fin (p + q), β r = if r.val = p + j.val then 1 else 0) ∨
      (∃ (i : Fin p) (j : Fin q), (i.val + 1) + (j.val + 1) = k ∧
        ∀ r : Fin (p + q), β r = if r.val = i.val ∨ r.val = p + j.val then 1 else 0)
    then 1 else 0

/-- Alternating sign `(-1)^i` in `Int`. -/
def altSign (i : Nat) : Int :=
  if i % 2 = 0 then 1 else -1

/-- Main theorem for MathOverflow 497643:
1. Existence of generic Chern Schubert maps `Phi` for every field `K`, `n`,
   `k <= n`, and `|alpha| = k`.
2. Exact geometric Chern Schubert intersection numbers: for every generic `Phi`,
   `mu(Z_alpha) cap Omega_{(1^k)}(ker Phi)` is a singleton iff `forall j, alpha_j <= 1`,
   and empty iff `exists j, alpha_j >= 2` (identifying `mu*(c_k) = e_k`).
3. Existence of generic Segre Schubert maps `Psi` and exact geometric Segre
   Schubert intersection numbers: for `n >= 1` and `|alpha| = k`, every generic
   `Psi` meets `mu(Z_alpha)` in a unique point (identifying `mu*(s_k) = h_k`).
4. Chern-Segre inversion identity `sum_{i=0}^k (-1)^i e_i h_{k-i} = 0` for `k >= 1`.
5. Injectivity of `mu* : Z[c_1, ..., c_n] -> Z[x_1, ..., x_n]`.
6. Elementary symmetric splitting `e_k(x, y) = sum_{i=0}^k e_i(x) e_{k-i}(y)`.
7. Injectivity of `mu_p* otimes mu_q* : Z[c_1..c_p, c'_1..c'_q] -> Z[x_1..x_p, y_1..y_q]`.
8. Whitney sum / multiplicativity formula: for `k <= p + q`, `whitneyPoly p q k`
   has degree bound `2`, pulls back under `mu_p* otimes mu_q*` to `e_k(x, y)`,
   and is the unique polynomial with this pullback. -/
theorem main :
    (∀ (K : Type _) [Field K] (n k : Nat) (α : Monom n),
      k ≤ n → monomDeg α = k → ∃ Φ : ChernMap K α k, IsGenericChern Φ) ∧
    (∀ (K : Type _) [Field K] (n k : Nat) (α : Monom n) (Φ : ChernMap K α k),
      k ≤ n → monomDeg α = k → IsGenericChern Φ →
      ((∀ j : Fin n, α j ≤ 1) ↔ ∃ L : ProductCycle K n α, InChernSchubert Φ L ∧ ∀ L', InChernSchubert Φ L' → L' = L) ∧
      ((∃ j : Fin n, α j ≥ 2) ↔ ∀ L : ProductCycle K n α, ¬ InChernSchubert Φ L)) ∧
    (∀ (K : Type _) [Field K] (n k : Nat) (α : Monom n),
      1 ≤ n → monomDeg α = k →
      (∃ Ψ : SegreMap K α k, IsGenericSegre Ψ) ∧
      (∀ Ψ : SegreMap K α k, IsGenericSegre Ψ →
        ∃ L : ProductCycle K n α, InSegreSchubert Ψ L ∧ ∀ L', InSegreSchubert Ψ L' → L' = L)) ∧
    (∀ (n k : Nat), 1 ≤ k →
      ∀ α : Monom n,
        finSum (m := k + 1) (fun i =>
          altSign i.val * seriesMul (elemSym n i.val) (completeSym n (k - i.val)) α) = 0) ∧
    (∀ (n d : Nat) (P : Series n),
      HasDegBound d P →
      substPoly d (chernImgs n) P = seriesZero →
      P = seriesZero) ∧
    (∀ (p q k : Nat) (α : Monom (p + q)),
      elemSym (p + q) k α =
        finSum (m := k + 1) (fun i =>
          seriesMul (liftLeft p q (elemSym p i.val))
            (liftRight p q (elemSym q (k - i.val))) α)) ∧
    (∀ (p q d : Nat) (P : Series (p + q)),
      HasDegBound d P →
      substPoly d (prodChernImgs p q) P = seriesZero →
      P = seriesZero) ∧
    (∀ (p q k : Nat), k ≤ p + q →
      HasDegBound 2 (whitneyPoly p q k) ∧
      substPoly 2 (prodChernImgs p q) (whitneyPoly p q k) = elemSym (p + q) k ∧
      ∀ (d : Nat) (P : Series (p + q)),
        HasDegBound d P →
        substPoly d (prodChernImgs p q) P = elemSym (p + q) k →
        P = whitneyPoly p q k) := by
  sorry

end OMA.S_mo_497643
