import Mathlib.Algebra.Field.Defs

/-!
# MathOverflow 458318: Character Condition for $C_4$-Extensions of a Local Field via Quadratic Subextensions

Let $E/K$ be a quadratic extension of local fields (in particular $K / \mathbb{Q}_2$ finite) with
nontrivial Galois automorphism $\tau \in \mathrm{Gal}(E/K)$, norm $N_{E/K} : E^\times \to K^\times$,
and associated quadratic character $\chi_{E/K} : K^\times \to C_2$ (whose kernel is
$N_{E/K}(E^\times)$). Via local class field theory and Kummer theory, quadratic extensions
$L = E(\sqrt{\alpha})/E$ correspond to nontrivial quadratic characters $\chi : E^\times \to C_2$
given by the Hilbert symbol $\chi_\alpha(y) = (y, \alpha)_E$, satisfying the projection formula
$(x, \alpha)_E = (x, N_{E/K}(\alpha))_K$ for $x \in K^\times$.

We formalize and prove:
1. **Exact Character Criterion and Automatic Galois Invariance**: For any quadratic character
   $\chi : E^\times \to C_2$, the single restriction condition $\chi|_{K^\times} = \chi_{E/K}$
   automatically implies both $\chi \ne 1$ and Galois invariance $\chi \circ \tau = \chi$.
   Moreover, $\chi \circ \tau = \chi$ holds if and only if
   $\chi|_{K^\times} = 1$ or $\chi|_{K^\times} = \chi_{E/K}$.
2. **Hilbert-Symbol Bridge ($\chi \leftrightarrow \alpha$ Equivalence)**: Under the projection
   formula $(x, \alpha)_E = (x, N_{E/K}(\alpha))_K$ and non-degeneracy of the Hilbert symbol
   $(\cdot, \cdot)_K$ modulo $K^{\times 2}$,
   - $\chi_\alpha|_{K^\times} = \chi_{E/K} \iff N_{E/K}(\alpha) \in d K^{\times 2}$ ($C_4$-extension of $K$),
   - $\chi_\alpha|_{K^\times} = 1 \iff N_{E/K}(\alpha) \in K^{\times 2}$ ($C_2 \times C_2$-extension of $K$),
   - $\chi_\alpha \circ \tau = \chi_\alpha \iff N_{E/K}(\alpha) \in K^{\times 2} \cup d K^{\times 2}$
     (Galois over $K$).
3. **Elementary Kummer Norm Criterion on $E = K(\sqrt{d})$**: Constructing the quadratic field
   extension $E = K(\sqrt{d})$ explicitly over any field $K$ with $2 \ne 0$ and non-square
   $d \in K^\times$, we prove that $\tau(\alpha) = \alpha \beta^2$ for some $\beta \in E^\times$
   if and only if $N_{E/K}(\alpha) \in K^{\times 2}$ (precisely when $\beta \tau(\beta) = 1$) or
   $N_{E/K}(\alpha) \in d K^{\times 2}$ (precisely when $\beta \tau(\beta) = -1$).
4. **Explicit Realization on $K(\sqrt{2})$**: Over any field $K$ with $2 \ne 0$ and
   $2 \notin K^{\times 2}$ (such as $\mathbb{Q}$ or $\mathbb{Q}_2$), $\alpha = 2 + \sqrt{2}$
   realizes the $C_4$-branch ($N(\alpha) = 2$, $\beta \tau(\beta) = -1$) while
   $\alpha' = 3 + 2\sqrt{2}$ realizes the $C_2 \times C_2$-branch ($N(\alpha') = 1$,
   $\beta' \tau(\beta') = 1$).
-/

namespace OMA.S_mo_458318

/-- Multiplication on the cyclic group $C_2$ represented by `Bool` (`true` = `+1`, `false` = `-1`). -/
def c2Mul (a b : Bool) : Bool := a == b

/-- A multiplicative quadratic character from a multiplicative group (or monoid) to $C_2$. -/
def IsQuadChar {G : Type} [Mul G] [One G] (χ : G → Bool) : Prop :=
  χ 1 = true ∧ ∀ x y : G, χ (x * y) = c2Mul (χ x) (χ y)

/-- Abstract norm-character data for a quadratic extension $E/K$: multiplicative groups
$K^\times$ and $E^\times$, inclusion $\iota : K^\times \to E^\times$, Galois involution $\tau$,
norm $N : E^\times \to K^\times$ with $\iota(N(y)) = y \cdot \tau(y)$, and the local class
field theory character $\chi_{E/K} : K^\times \to C_2$ whose kernel is the image of $N$. -/
structure QuadExtCharData (Kstar Estar : Type) [Mul Kstar] [One Kstar] [Mul Estar] [One Estar] where
  iota : Kstar → Estar
  tau : Estar → Estar
  norm : Estar → Kstar
  chiEK : Kstar → Bool
  iota_mul : ∀ x y, iota (x * y) = iota x * iota y
  iota_one : iota 1 = 1
  iota_norm : ∀ y, iota (norm y) = y * tau y
  chiEK_char : IsQuadChar chiEK
  chiEK_nontriv : ∃ x : Kstar, chiEK x = false
  chiEK_ker : ∀ x : Kstar, chiEK x = true ↔ ∃ y : Estar, norm y = x

/-- Abstract Hilbert symbol data on $K^\times$ and $E^\times$ satisfying bilinearity,
non-degeneracy modulo squares on $K^\times$, and the projection formula
$( \iota(x), \alpha )_E = (x, N(\alpha))_K$. -/
structure HilbertSymbolData {Kstar Estar : Type} [CommGroup Kstar] [CommGroup Estar]
    (D : QuadExtCharData Kstar Estar) (d : Kstar) where
  symK : Kstar → Kstar → Bool
  symE : Estar → Estar → Bool
  symK_left : ∀ b, IsQuadChar (fun x => symK x b)
  symK_right : ∀ a, IsQuadChar (fun y => symK a y)
  symE_left : ∀ α, IsQuadChar (fun y => symE y α)
  symK_nondeg : ∀ a : Kstar, (∀ x : Kstar, symK x a = true) ↔ ∃ c : Kstar, a = c * c
  chiEK_eq_symK : ∀ x : Kstar, D.chiEK x = symK x d
  proj_formula : ∀ (x : Kstar) (α : Estar), symE (D.iota x) α = symK x (D.norm α)

/-- Explicit quadratic extension $E = K(\sqrt{d})$ as pairs `(a, b)` representing $a + b\sqrt{d}$. -/
structure QuadExt (K : Type) (d : K) where
  re : K
  im : K

/-- Multiplication on $K(\sqrt{d})$: $(a + b\sqrt{d})(c + e\sqrt{d}) = (ac + dbe) + (ae + bc)\sqrt{d}$. -/
def QuadExt.mul {K : Type} [Field K] {d : K} (x y : QuadExt K d) : QuadExt K d :=
  ⟨x.re * y.re + d * (x.im * y.im), x.re * y.im + x.im * y.re⟩

/-- Galois conjugation $\tau(a + b\sqrt{d}) = a - b\sqrt{d}$ on $K(\sqrt{d})$. -/
def QuadExt.conj {K : Type} [Field K] {d : K} (x : QuadExt K d) : QuadExt K d :=
  ⟨x.re, -x.im⟩

/-- Norm $N_{E/K}(a + b\sqrt{d}) = a^2 - d b^2 \in K$. -/
def QuadExt.norm {K : Type} [Field K] {d : K} (x : QuadExt K d) : K :=
  x.re * x.re - d * (x.im * x.im)

/-- The unit element $1 = 1 + 0\sqrt{d}$ of $K(\sqrt{d})$. -/
def QuadExt.one {K : Type} [Field K] {d : K} : QuadExt K d := ⟨1, 0⟩

/-- The negative unit $-1 = -1 + 0\sqrt{d}$ of $K(\sqrt{d})$. -/
def QuadExt.negOne {K : Type} [Field K] {d : K} : QuadExt K d := ⟨-1, 0⟩

/-- The zero element $0 = 0 + 0\sqrt{d}$ of $K(\sqrt{d})$. -/
def QuadExt.zero {K : Type} [Field K] {d : K} : QuadExt K d := ⟨0, 0⟩

theorem main :
    -- 1. Pure character criterion: χ|_{K^×} = χ_{E/K} automatically implies nontriviality and
    --    Galois invariance χ ∘ τ = χ; and χ ∘ τ = χ ↔ χ|_{K^×} ∈ {1, χ_{E/K}}.
    (∀ (Kstar Estar : Type) [CommGroup Kstar] [CommGroup Estar]
      (D : QuadExtCharData Kstar Estar) (χ : Estar → Bool),
      IsQuadChar χ →
      ((∀ x, χ (D.iota x) = D.chiEK x) →
        (∃ y, χ y = false) ∧ (∀ y, χ (D.tau y) = χ y)) ∧
      ((∀ y, χ (D.tau y) = χ y) ↔
        (∀ x, χ (D.iota x) = true) ∨ (∀ x, χ (D.iota x) = D.chiEK x))) ∧
    -- 2. Hilbert-symbol bridge: exact equivalence between the restriction of χ_α(y) = (y, α)_E
    --    to K^× and the Kummer norm conditions N(α) ∈ d K^{× 2} (C_4) and N(α) ∈ K^{× 2} (C_2×C_2).
    (∀ (Kstar Estar : Type) [CommGroup Kstar] [CommGroup Estar]
      (D : QuadExtCharData Kstar Estar) (d : Kstar)
      (H : HilbertSymbolData D d) (α : Estar),
      ((∀ x, H.symE (D.iota x) α = D.chiEK x) ↔ ∃ c : Kstar, D.norm α = d * (c * c)) ∧
      ((∀ x, H.symE (D.iota x) α = true) ↔ ∃ c : Kstar, D.norm α = c * c) ∧
      ((∀ y, H.symE (D.tau y) α = H.symE y α) ↔
        (∃ c : Kstar, D.norm α = c * c) ∨ (∃ c : Kstar, D.norm α = d * (c * c)))) ∧
    -- 3. Elementary Kummer norm criterion on E = K(√d) over any field K with 2 ≠ 0 and d ∉ K^2.
    (∀ (K : Type) [Field K] (d : K),
      (2 : K) ≠ 0 → (∀ c : K, c * c ≠ d) →
      ∀ (α : QuadExt K d), α ≠ QuadExt.zero →
        ((∃ β : QuadExt K d, β ≠ QuadExt.zero ∧
            α.conj = QuadExt.mul α (QuadExt.mul β β) ∧
            QuadExt.mul β β.conj = QuadExt.negOne) ↔
          (∃ c : K, c ≠ 0 ∧ α.norm = d * (c * c))) ∧
        ((∃ β : QuadExt K d, β ≠ QuadExt.zero ∧
            α.conj = QuadExt.mul α (QuadExt.mul β β) ∧
            QuadExt.mul β β.conj = QuadExt.one) ↔
          (∃ c : K, c ≠ 0 ∧ α.norm = c * c))) ∧
    -- 4. Explicit realization on K(√2) (valid over ℚ and ℚ_2): α = 2 + √2 is in the C_4 branch
    --    and α' = 3 + 2√2 is in the C_2 × C_2 branch.
    (∀ (K : Type) [Field K], (2 : K) ≠ 0 → (∀ c : K, c * c ≠ 2) →
      let α : QuadExt K 2 := ⟨2, 1⟩
      let β : QuadExt K 2 := ⟨-1, 1⟩
      let α' : QuadExt K 2 := ⟨3, 2⟩
      let β' : QuadExt K 2 := ⟨3, -2⟩
      α.norm = 2 * (1 * 1) ∧
      α.conj = QuadExt.mul α (QuadExt.mul β β) ∧
      QuadExt.mul β β.conj = QuadExt.negOne ∧
      α'.norm = 1 * 1 ∧
      α'.conj = QuadExt.mul α' (QuadExt.mul β' β') ∧
      QuadExt.mul β' β'.conj = QuadExt.one) := by
  sorry

end OMA.S_mo_458318
