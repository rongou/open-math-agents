import Mathlib.Logic.Function.Basic

/-!
# Problem `mo-85855`: Modular Representation Theory of the Generalized Quaternion Group

Formalizes the core structural theorems of the modular representation theory of the generalized
quaternion group $Q_{2^n}$ ($n \ge 3$) over an arbitrary field $K$ of characteristic $2$:
1. Group structure of $Q_{2^n} = \langle a, b \mid a^{2^{n-1}} = 1,\; b^2 = a^{2^{n-2}},\; bab^{-1} = a^{-1}\rangle$,
   uniqueness of the involution $z = a^{2^{n-2}}$, and center $Z(Q_{2^n}) = \{1, z\}$.
2. Group algebra $K[Q_{2^n}]$ over any characteristic-$2$ field $K$: associative $K$-algebra
   structure, augmentation homomorphism $\varepsilon$, nilpotence of the augmentation ideal
   ($I^{2^n} = 0$), locality ($u$ is invertible iff $\varepsilon(u) \ne 0$), symmetric trace form,
   and $1$-dimensional socle $K \cdot N_Q$.
3. Fixed-point theorem and uniqueness of the simple $K[Q_{2^n}]$-module: every nonzero
   $K[Q_{2^n}]$-module has a nonzero fixed vector, and every simple $K[Q_{2^n}]$-module is
   $1$-dimensional with trivial $Q_{2^n}$-action.
4. Exact $4$-periodic free $K[Q_{2^n}]$-resolution of the trivial module $K$
   ($\Omega^4(K) \cong K$, periodicity $4$ in cohomology).
5. One-parameter family $\{M_\lambda\}_{\lambda \in K}$ of pairwise non-isomorphic
   $2$-dimensional indecomposable $K[Q_{2^n}]$-modules (witnessing infinite / tame
   representation type over infinite fields of characteristic $2$).
-/

namespace OMA.S_mo_85855

/-- A field of characteristic `2` (so `x + x = 0` and `-x = x` for all `x`). -/
structure Char2Field where
  carrier : Type
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  mul : carrier → carrier → carrier
  inv : carrier → carrier
  zero_ne_one : zero ≠ one
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_self : ∀ x, add x x = zero
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  mul_comm : ∀ x y, mul x y = mul y x
  one_mul : ∀ x, mul one x = x
  left_distrib : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  mul_inv_cancel : ∀ x, x ≠ zero → mul x (inv x) = one

/-- Sum of a `K`-valued function over a list. -/
def fieldSum (K : Char2Field) {α : Type} : List α → (α → K.carrier) → K.carrier
  | [], _ => K.zero
  | a :: t, f => K.add (f a) (fieldSum K t f)

/-- Parameter `m = 2 ^ (n - 1)` for the generalized quaternion group `Q_{2^n}`. -/
def qHalfOrder (n : Nat) : Nat := 2 ^ (n - 1)

/-- Parameter `h = 2 ^ (n - 2)` for the central involution `z = a^h` of `Q_{2^n}`. -/
def qQuarterOrder (n : Nat) : Nat := 2 ^ (n - 2)

/-- Elements of the generalized quaternion group `Q_{2^n}` represented as `(i, j)` for `a^i b^j`. -/
structure QElem (n : Nat) where
  idx : Fin (qHalfOrder n)
  hasB : Bool

/-- All elements of `Q_{2^n}` in canonical order (length `2^n`). -/
def qElems (n : Nat) : List (QElem n) :=
  (List.finRange (qHalfOrder n)).map (fun i => ⟨i, false⟩) ++
  (List.finRange (qHalfOrder n)).map (fun i => ⟨i, true⟩)

/-- Identity element `1 = a^0 b^0` of `Q_{2^n}`. -/
def qOne (n : Nat) : QElem n :=
  ⟨⟨0, Nat.two_pow_pos (n - 1)⟩, false⟩

/-- Generator `a = a^1 b^0` of `Q_{2^n}`. -/
def qGenA (n : Nat) : QElem n :=
  ⟨⟨1 % qHalfOrder n, Nat.mod_lt 1 (Nat.two_pow_pos (n - 1))⟩, false⟩

/-- Generator `b = a^0 b^1` of `Q_{2^n}`. -/
def qGenB (n : Nat) : QElem n :=
  ⟨⟨0, Nat.two_pow_pos (n - 1)⟩, true⟩

/-- Central involution `z = a^{2^{n-2}}` of `Q_{2^n}`. -/
def qCentralZ (n : Nat) : QElem n :=
  ⟨⟨qQuarterOrder n % qHalfOrder n, Nat.mod_lt _ (Nat.two_pow_pos (n - 1))⟩, false⟩

/-- Multiplication in `Q_{2^n}`:
`(a^i b^0)(a^j b^s) = a^{i+j} b^s`, `(a^i b^1)(a^j b^0) = a^{i-j} b^1`,
`(a^i b^1)(a^j b^1) = a^{i-j+h} b^0`. -/
def qMul {n : Nat} (x y : QElem n) : QElem n :=
  let m := qHalfOrder n
  let h := qQuarterOrder n
  match x.hasB, y.hasB with
  | false, false => ⟨⟨(x.idx.val + y.idx.val) % m, Nat.mod_lt _ (Nat.two_pow_pos (n - 1))⟩, false⟩
  | false, true  => ⟨⟨(x.idx.val + y.idx.val) % m, Nat.mod_lt _ (Nat.two_pow_pos (n - 1))⟩, true⟩
  | true, false  => ⟨⟨(x.idx.val + (m - y.idx.val)) % m, Nat.mod_lt _ (Nat.two_pow_pos (n - 1))⟩, true⟩
  | true, true   => ⟨⟨(x.idx.val + (m - y.idx.val) + h) % m, Nat.mod_lt _ (Nat.two_pow_pos (n - 1))⟩, false⟩

/-- Inverse in `Q_{2^n}`: `(a^i)^{-1} = a^{-i}`, `(a^i b)^{-1} = a^{i+h} b`. -/
def qInv {n : Nat} (x : QElem n) : QElem n :=
  let m := qHalfOrder n
  let h := qQuarterOrder n
  match x.hasB with
  | false => ⟨⟨(m - x.idx.val) % m, Nat.mod_lt _ (Nat.two_pow_pos (n - 1))⟩, false⟩
  | true  => ⟨⟨(x.idx.val + h) % m, Nat.mod_lt _ (Nat.two_pow_pos (n - 1))⟩, true⟩

/-- Natural-number power in `Q_{2^n}`. -/
def qPow {n : Nat} (x : QElem n) : Nat → QElem n
  | 0 => qOne n
  | k + 1 => qMul x (qPow x k)

/-- Group algebra `K[Q_{2^n}]`, represented as coefficient functions `QElem n → K.carrier`. -/
abbrev QAlg (K : Char2Field) (n : Nat) : Type := QElem n → K.carrier

/-- Zero element of `K[Q_{2^n}]`. -/
def algZero (K : Char2Field) (n : Nat) : QAlg K n := fun _ => K.zero

/-- Basis element `e_g` corresponding to `g ∈ Q_{2^n}`. -/
def algBasis (K : Char2Field) {n : Nat} (g : QElem n) : QAlg K n :=
  fun x => if x.idx.val = g.idx.val ∧ x.hasB = g.hasB then K.one else K.zero

/-- Multiplicative identity `1 = e_{qOne n}` of `K[Q_{2^n}]`. -/
def algOne (K : Char2Field) (n : Nat) : QAlg K n := algBasis K (qOne n)

/-- Addition in `K[Q_{2^n}]`. -/
def algAdd (K : Char2Field) {n : Nat} (r s : QAlg K n) : QAlg K n :=
  fun g => K.add (r g) (s g)

/-- Scalar multiplication in `K[Q_{2^n}]`. -/
def algSmul (K : Char2Field) {n : Nat} (c : K.carrier) (r : QAlg K n) : QAlg K n :=
  fun g => K.mul c (r g)

/-- Convolution multiplication in `K[Q_{2^n}]`:
`(r * s)(g) = ∑_{x ∈ Q_{2^n}} r(x) · s(x⁻¹ g)`. -/
def algMul (K : Char2Field) {n : Nat} (r s : QAlg K n) : QAlg K n :=
  fun g => fieldSum K (qElems n) (fun x => K.mul (r x) (s (qMul (qInv x) g)))

/-- Natural-number power in `K[Q_{2^n}]`. -/
def algPow (K : Char2Field) {n : Nat} (r : QAlg K n) : Nat → QAlg K n
  | 0 => algOne K n
  | k + 1 => algMul K r (algPow K r k)

/-- Augmentation map `ε : K[Q_{2^n}] → K`, `ε(∑ c_g g) = ∑ c_g`. -/
def algAug (K : Char2Field) {n : Nat} (r : QAlg K n) : K.carrier :=
  fieldSum K (qElems n) r

/-- Standard symmetric trace form `τ : K[Q_{2^n}] → K`, `τ(∑ c_g g) = c_1`. -/
def algTrace (K : Char2Field) {n : Nat} (r : QAlg K n) : K.carrier :=
  r (qOne n)

/-- Full norm element `N_Q = ∑_{g ∈ Q_{2^n}} g` spanning the socle of `K[Q_{2^n}]`. -/
def algNormQ (K : Char2Field) (n : Nat) : QAlg K n :=
  fun _ => K.one

/-- Augmentation generator `X = a + 1 ∈ K[Q_{2^n}]`. -/
def algGenX (K : Char2Field) (n : Nat) : QAlg K n :=
  algAdd K (algBasis K (qGenA n)) (algOne K n)

/-- Augmentation generator `Y = b + 1 ∈ K[Q_{2^n}]`. -/
def algGenY (K : Char2Field) (n : Nat) : QAlg K n :=
  algAdd K (algBasis K (qGenB n)) (algOne K n)

/-- Partial norm `T = ∑_{i=0}^{2^{n-2}-1} a^i ∈ K[Q_{2^n}]`. -/
def algHalfNormA (K : Char2Field) (n : Nat) : QAlg K n :=
  fun g => if !g.hasB ∧ g.idx.val < qQuarterOrder n then K.one else K.zero

/-- Differential `d₁ : R² → R`, `d₁(x, y) = x(a+1) + y(b+1)`. -/
def resD1 (K : Char2Field) (n : Nat) (p : QAlg K n × QAlg K n) : QAlg K n :=
  algAdd K (algMul K p.1 (algGenX K n)) (algMul K p.2 (algGenY K n))

/-- Differential `d₂ : R² → R²`, `d₂(u, v) = (u T + v (ab + 1), u (b + 1) + v (a + 1))`. -/
def resD2 (K : Char2Field) (n : Nat) (p : QAlg K n × QAlg K n) : QAlg K n × QAlg K n :=
  let ab1 := algAdd K (algBasis K (qMul (qGenA n) (qGenB n))) (algOne K n)
  (algAdd K (algMul K p.1 (algHalfNormA K n)) (algMul K p.2 ab1),
   algAdd K (algMul K p.1 (algGenY K n)) (algMul K p.2 (algGenX K n)))

/-- Differential `d₃ : R → R²`, `d₃(w) = (w(a + 1), w(ab + 1))`. -/
def resD3 (K : Char2Field) (n : Nat) (w : QAlg K n) : QAlg K n × QAlg K n :=
  let ab1 := algAdd K (algBasis K (qMul (qGenA n) (qGenB n))) (algOne K n)
  (algMul K w (algGenX K n), algMul K w ab1)

/-- Differential `d₄ : R → R`, `d₄(z) = z · N_Q`. -/
def resD4 (K : Char2Field) (n : Nat) (z : QAlg K n) : QAlg K n :=
  algMul K z (algNormQ K n)

/-- A left `K[Q_{2^n}]`-module, given as a `K`-vector space with a `K`-linear action of `Q_{2^n}`. -/
structure QMod (K : Char2Field) (n : Nat) where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  smul : K.carrier → carrier → carrier
  act : QElem n → carrier → carrier
  add_assoc : ∀ u v w, add (add u v) w = add u (add v w)
  add_comm : ∀ u v, add u v = add v u
  zero_add : ∀ u, add zero u = u
  add_self : ∀ u, add u u = zero
  smul_add : ∀ c u v, smul c (add u v) = add (smul c u) (smul c v)
  add_smul : ∀ c d u, smul (K.add c d) u = add (smul c u) (smul d u)
  mul_smul : ∀ c d u, smul (K.mul c d) u = smul c (smul d u)
  one_smul : ∀ u, smul K.one u = u
  act_one : ∀ u, act (qOne n) u = u
  act_mul : ∀ g h u, act (qMul g h) u = act g (act h u)
  act_add : ∀ g u v, act g (add u v) = add (act g u) (act g v)
  act_smul : ∀ g c u, act g (smul c u) = smul c (act g u)

/-- A `K[Q_{2^n}]`-submodule of `M`. -/
def IsSubmodule {K : Char2Field} {n : Nat} (M : QMod K n) (S : M.carrier → Prop) : Prop :=
  S M.zero ∧
  (∀ u v, S u → S v → S (M.add u v)) ∧
  (∀ c u, S u → S (M.smul c u)) ∧
  (∀ g u, S u → S (M.act g u))

/-- Simplicity (irreducibility) of a `K[Q_{2^n}]`-module `M`. -/
def IsSimpleMod {K : Char2Field} {n : Nat} (M : QMod K n) : Prop :=
  (∃ u : M.carrier, u ≠ M.zero) ∧
  ∀ S : M.carrier → Prop, IsSubmodule M S → (∀ u, S u → u = M.zero) ∨ (∀ u, S u)

/-- Indecomposability of a `K[Q_{2^n}]`-module `M`: no nontrivial internal direct sum decomposition. -/
def IsIndecomposableMod {K : Char2Field} {n : Nat} (M : QMod K n) : Prop :=
  (∃ u : M.carrier, u ≠ M.zero) ∧
  ∀ U W : M.carrier → Prop,
    IsSubmodule M U → IsSubmodule M W →
    (∀ x, ∃ u w, U u ∧ W w ∧ x = M.add u w) →
    (∀ x, U x → W x → x = M.zero) →
    (∀ x, U x → x = M.zero) ∨ (∀ x, W x → x = M.zero)

/-- Isomorphism of `K[Q_{2^n}]`-modules. -/
def ModIso {K : Char2Field} {n : Nat} (M N : QMod K n) : Prop :=
  ∃ (f : M.carrier → N.carrier) (g : N.carrier → M.carrier),
    (∀ u, g (f u) = u) ∧
    (∀ v, f (g v) = v) ∧
    (∀ u₁ u₂, f (M.add u₁ u₂) = N.add (f u₁) (f u₂)) ∧
    (∀ c u, f (M.smul c u) = N.smul c (f u)) ∧
    (∀ x u, f (M.act x u) = N.act x (f u))

/--
Main theorem for `mo-85855` (Modular Representation Theory of the Generalized Quaternion Group):
for every `n ≥ 3` and every field `K` of characteristic `2`:
1. **Group structure of `Q_{2^n}`**: group axioms, defining relations
   `a^{2^{n-1}} = 1`, `b² = a^{2^{n-2}}`, `b a b⁻¹ = a⁻¹`, uniqueness of the involution
   `z = a^{2^{n-2}}`, and center `Z(Q_{2^n}) = {1, z}`.
2. **Modular group algebra `K[Q_{2^n}]`**: associative `K`-algebra axioms, augmentation
   homomorphism `ε`, generator relations `X^{2^{n-1}} = 0`, `Y² = X^{2^{n-2}}`, `Y⁴ = 0`,
   nilpotence of the augmentation ideal (`r^{2^n} = 0` for all `r ∈ ker ε`), locality
   (`u` is invertible iff `ε(u) ≠ 0`), nondegenerate symmetric trace form `τ`, and
   `1`-dimensional socle `K · N_Q`.
3. **Unique simple module**: every nonzero `K[Q_{2^n}]`-module has a nonzero fixed point, and
   every simple `K[Q_{2^n}]`-module is `1`-dimensional with trivial `Q_{2^n}`-action.
4. **Exact `4`-periodic free resolution**: `(ε, d₁, d₂, d₃, d₄)` is an exact `4`-periodic
   sequence of left `K[Q_{2^n}]`-module homomorphisms resolving the trivial module `K`.
5. **One-parameter family of indecomposables**: there exists a family `M_λ` (`λ ∈ K`) of
   `2`-dimensional indecomposable `K[Q_{2^n}]`-modules that are pairwise non-isomorphic.
-/
theorem main :
    ∀ (n : Nat), 3 ≤ n →
      -- Part 1: Group structure of Q_{2^n}, unique involution, and center
      ((∀ x y z : QElem n, qMul (qMul x y) z = qMul x (qMul y z)) ∧
       (∀ x : QElem n, qMul (qOne n) x = x ∧ qMul x (qOne n) = x) ∧
       (∀ x : QElem n, qMul (qInv x) x = qOne n ∧ qMul x (qInv x) = qOne n) ∧
       qPow (qGenA n) (qHalfOrder n) = qOne n ∧
       qMul (qGenB n) (qGenB n) = qCentralZ n ∧
       qCentralZ n = qPow (qGenA n) (qQuarterOrder n) ∧
       qMul (qMul (qGenB n) (qGenA n)) (qInv (qGenB n)) = qInv (qGenA n) ∧
       (∀ g : QElem n, (qMul g g = qOne n ∧ g ≠ qOne n) ↔ g = qCentralZ n) ∧
       (∀ g : QElem n, (∀ x : QElem n, qMul g x = qMul x g) ↔ (g = qOne n ∨ g = qCentralZ n))) ∧
      ∀ (K : Char2Field),
        -- Part 2: Group algebra K[Q_{2^n}], nilpotent augmentation ideal, locality, symmetric socle
        ((∀ r s t : QAlg K n, algMul K (algMul K r s) t = algMul K r (algMul K s t)) ∧
         (∀ r : QAlg K n, algMul K (algOne K n) r = r ∧ algMul K r (algOne K n) = r) ∧
         (∀ r s t : QAlg K n,
           algMul K r (algAdd K s t) = algAdd K (algMul K r s) (algMul K r t) ∧
           algMul K (algAdd K r s) t = algAdd K (algMul K r t) (algMul K s t)) ∧
         (algAug K (algOne K n) = K.one ∧
          (∀ r s : QAlg K n, algAug K (algAdd K r s) = K.add (algAug K r) (algAug K s)) ∧
          (∀ r s : QAlg K n, algAug K (algMul K r s) = K.mul (algAug K r) (algAug K s))) ∧
         algPow K (algGenX K n) (qHalfOrder n) = algZero K n ∧
         algPow K (algGenY K n) 2 = algPow K (algGenX K n) (qQuarterOrder n) ∧
         algPow K (algGenY K n) 4 = algZero K n ∧
         (∀ r : QAlg K n, algAug K r = K.zero → algPow K r (2 ^ n) = algZero K n) ∧
         (∀ u : QAlg K n,
           (∃ v : QAlg K n, algMul K u v = algOne K n ∧ algMul K v u = algOne K n) ↔
             algAug K u ≠ K.zero) ∧
         (∀ r s : QAlg K n, algTrace K (algMul K r s) = algTrace K (algMul K s r)) ∧
         (∀ r : QAlg K n, (∀ s : QAlg K n, algTrace K (algMul K r s) = K.zero) → r = algZero K n) ∧
         (∀ r : QAlg K n,
           (∀ g : QElem n, algMul K (algBasis K g) r = r) ↔
             ∃ c : K.carrier, r = algSmul K c (algNormQ K n))) ∧
        -- Part 3: Fixed-point theorem and uniqueness of the simple K[Q_{2^n}]-module
        ((∀ M : QMod K n, (∃ u : M.carrier, u ≠ M.zero) →
            ∃ v : M.carrier, v ≠ M.zero ∧ ∀ g : QElem n, M.act g v = v) ∧
         (∀ M : QMod K n, IsSimpleMod M →
            (∀ g : QElem n, ∀ u : M.carrier, M.act g u = u) ∧
            ∃ v : M.carrier, v ≠ M.zero ∧ ∀ u : M.carrier, ∃ c : K.carrier, u = M.smul c v)) ∧
        -- Part 4: Exact 4-periodic free K[Q_{2^n}]-resolution of K
        ((∀ c : K.carrier, ∃ r : QAlg K n, algAug K r = c) ∧
         (∀ r : QAlg K n, algAug K r = K.zero ↔ ∃ p, resD1 K n p = r) ∧
         (∀ p : QAlg K n × QAlg K n, resD1 K n p = algZero K n ↔ ∃ q, resD2 K n q = p) ∧
         (∀ q : QAlg K n × QAlg K n, resD2 K n q = (algZero K n, algZero K n) ↔ ∃ w, resD3 K n w = q) ∧
         (∀ w : QAlg K n, resD3 K n w = (algZero K n, algZero K n) ↔ ∃ z, resD4 K n z = w) ∧
         (∀ z : QAlg K n, resD4 K n z = algZero K n ↔ ∃ p, resD1 K n p = z)) ∧
        -- Part 5: One-parameter family of pairwise non-isomorphic 2D indecomposable K[Q_{2^n}]-modules
        (∃ M : K.carrier → QMod K n,
          (∀ lam : K.carrier, (M lam).carrier = (K.carrier × K.carrier)) ∧
          (∀ lam : K.carrier, IsIndecomposableMod (M lam)) ∧
          (∀ lam mu : K.carrier, ModIso (M lam) (M mu) → lam = mu)) := by
  sorry

end OMA.S_mo_85855
