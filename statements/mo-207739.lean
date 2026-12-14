import Mathlib.Data.Int.Basic

/-!
# Obstructions to Galois-Invariant Algebraic Cycles (MathOverflow 207739)

This file formalizes the complete answer to MathOverflow 207739 (*Obstruction to get a
galois invariant cycle*):

> Let `X` be a smooth projective variety over a finite field `k`, `G = Gal(k̄/k)`, and
> `Γ ∈ CH^i(X̄)` such that:
>   1. `cl(Γ) ∈ H^{2i}_ét(X̄, ℤ_ℓ(i))^G`, and
>   2. `∃ N ≥ 1` such that `N · Γ ∈ CH^i(X̄)^G`.
> Do we necessarily have `Γ ∈ CH^i(X̄)^G`? What might be the obstructions?

The answer is **NO** in general, and we formalize the complete two-layer obstruction
theory and both independent counterexamples across four pillars:

1. **General Exact Two-Layer Obstruction Theory (Short Exact Sequence of `G`-Modules)**:
   For any group `G` and any `G`-equivariant short exact sequence
   `0 → N_hom → CH →[cl] H_alg → 0` (where `N_hom = ker(cl)` is the group of homologically
   trivial cycles and `H_alg = im(cl)` is the algebraic cohomology):
   - Every quasi-invariant cycle `Γ ∈ Q` (`cl(Γ) ∈ H_alg^G` and `∃ N ≥ 1, N · Γ ∈ CH^G`)
     yields a canonical `N`-torsion 1-cocycle `c_Γ(g) = g · Γ - Γ ∈ Z^1(G, N_hom)` whose
     cohomology class `[c_Γ] ∈ H^1(G, N_hom)` is the **first obstruction** (vanishing iff
     `cl(Γ) ∈ im(CH^G → H_alg^G)`, i.e. iff `Γ` lifts to some `Γ' ∈ CH^G` with
     `Γ - Γ' ∈ N_hom`).
   - Letting `D = { Δ ∈ N_hom | ∃ M ≥ 1, M · Δ ∈ N_hom^G }` (which contains all torsion
     of `N_hom`), whenever the first obstruction vanishes, `Γ` decomposes as `Γ = Γ' + Δ`
     with `Γ' ∈ CH^G` and `Δ ∈ D`, and `Γ ∈ CH^G ↔ Δ ∈ N_hom^G` (**second obstruction**
     in `D / N_hom^G`).
   - Conversely, every `Δ ∈ D \ N_hom^G` lies in `Q \ CH^G` with vanishing first
     obstruction.
   - **Complete characterization**: `Q = CH^G` iff `D = N_hom^G` AND every `Γ ∈ Q` has
     vanishing first obstruction `[c_Γ] = 0 ∈ H^1(G, N_hom)`.
2. **Sufficient Vanishing / Rigidity Criteria**:
   - If `CH` is torsion-free, then `Q = CH^G` automatically (no obstruction can occur).
   - If `N_hom` is torsion-free, then `D = N_hom^G` (the second obstruction vanishes
     identically); if in addition `H^1(G, N_hom)` has no nontrivial torsion (for instance
     `H^1(G, N_hom) = 0`, as in Lang's theorem for `i = 1`), then `Q = CH^G`.
3. **Concrete Geometric Counterexample (Elliptic Curve `E : y² = x³ - x` over `𝔽_3` / `𝔽_9` —
   Pure Second Obstruction, Zero First Obstruction)**:
   - Over `𝔽_9 = 𝔽_3[i]/(i² + 1)` with Frobenius `σ(a + bi) = a - bi`, the elliptic curve
     `E : y² = x³ - x` carries its explicit chord-and-tangent abelian group law `eAdd`
     commuting with `σ`, and the cycle `Γ = [P] - [O]` for `P = (i, 1 - i) ∈ E(𝔽_9)` in
     `Pic(E_{𝔽_9}) = E(𝔽_9) × ℤ` (with `cl = deg = pr₂`) satisfies:
     - `cl : Pic(E_{𝔽_9})^G → ℤ^G` is surjective (first obstruction = 0);
     - `cl(Γ) = 0 ∈ ℤ^G` and `2 · Γ ∈ Pic(E_{𝔽_9})^G` (and `4 · Γ = 0`);
     - `σ(Γ) ≠ Γ`, so `Γ ∉ Pic(E_{𝔽_9})^G`.
4. **Concrete Cohomological Counterexample (`0 → ℤ/2ℤ → ℤ × ℤ/2ℤ → ℤ → 0` —
   Pure First Obstruction, Zero Second Obstruction)**:
   - With `G = ℤ/2ℤ` acting on `CH = ℤ × Bool` by `σ(n, b) = (n, xor b (n % 2 == 1))`,
     `cl = pr₁ : CH → ℤ` (trivial `G`-action), and `N_hom = {0} × Bool ≅ ℤ/2ℤ` (trivial
     `G`-action):
     - `D = N_hom^G` (second obstruction vanishes identically);
     - `Γ = (1, false)` satisfies `cl(Γ) = 1 ∈ ℤ^G` and `2 · Γ ∈ CH^G`;
     - `Γ ∉ CH^G` and its coboundary class `[c_Γ] ∈ H^1(G, N_hom)` is **non-zero**
       (`cl(Γ)` does not lift to `CH^G`).
-/

namespace OMA.S_mo_207739

/-! ### Part 1 Definitions: Groups, `G`-Modules, Short Exact Sequences, and `H^1` -/

/-- Abstract multiplicative group structure on `G`. -/
structure Grp (G : Type) where
  one : G
  mul : G → G → G
  inv : G → G
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

/-- Abstract additive abelian group structure on `M`. -/
structure AddAbGrp (M : Type) where
  zero : M
  add : M → M → M
  neg : M → M
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_neg : ∀ a, add a (neg a) = zero
  add_comm : ∀ a b, add a b = add b a

/-- Natural-number scalar multiplication `n • x` in an additive abelian group. -/
def nsmul {M : Type} (ab : AddAbGrp M) : Nat → M → M
  | 0, _ => ab.zero
  | n + 1, x => ab.add x (nsmul ab n x)

/-- Subtraction `a - b = a + (-b)` in an additive abelian group. -/
def abSub {M : Type} (ab : AddAbGrp M) (a b : M) : M :=
  ab.add a (ab.neg b)

/-- A left `G`-module structure on an additive abelian group `M`. -/
structure GModule {G : Type} (grp : Grp G) (M : Type) where
  ab : AddAbGrp M
  act : G → M → M
  act_one : ∀ x, act grp.one x = x
  act_mul : ∀ g h x, act (grp.mul g h) x = act g (act h x)
  act_zero : ∀ g, act g ab.zero = ab.zero
  act_add : ∀ g x y, act g (ab.add x y) = ab.add (act g x) (act g y)

/-- The `G`-invariant predicate `x ∈ M^G`. -/
def IsGInv {G M : Type} {grp : Grp G} (mod : GModule grp M) (x : M) : Prop :=
  ∀ g : G, mod.act g x = x

/-- A `G`-equivariant homomorphism between `G`-modules. -/
structure GModHom {G M N : Type} {grp : Grp G}
    (modM : GModule grp M) (modN : GModule grp N) where
  toFun : M → N
  map_zero : toFun modM.ab.zero = modN.ab.zero
  map_add : ∀ x y, toFun (modM.ab.add x y) = modN.ab.add (toFun x) (toFun y)
  map_act : ∀ g x, toFun (modM.act g x) = modN.act g (toFun x)

/-- A `G`-equivariant short exact sequence `0 → N →[ι] CH →[cl] H → 0`
    modeling `0 → CH^i_hom(X̄) → CH^i(X̄) →[cl] H^{2i}_alg → 0`. -/
structure CycleSES {G : Type} (grp : Grp G) (N CH H : Type) where
  modN : GModule grp N
  modCH : GModule grp CH
  modH : GModule grp H
  ι : GModHom modN modCH
  cl : GModHom modCH modH
  ι_inj : ∀ a b, ι.toFun a = ι.toFun b → a = b
  cl_surj : ∀ h, ∃ x, cl.toFun x = h
  exact_ker : ∀ x, cl.toFun x = modH.ab.zero ↔ ∃ a, ι.toFun a = x

/-- A 1-cocycle `c : G → M` satisfying `c(gh) = c(g) + g · c(h)`. -/
def IsCocycle {G M : Type} {grp : Grp G} (mod : GModule grp M) (c : G → M) : Prop :=
  ∀ g h : G, c (grp.mul g h) = mod.ab.add (c g) (mod.act g (c h))

/-- A 1-coboundary `c(g) = g · a - a` for some `a ∈ M`. -/
def IsCoboundary {G M : Type} {grp : Grp G} (mod : GModule grp M) (c : G → M) : Prop :=
  ∃ a : M, ∀ g : G, c g = abSub mod.ab (mod.act g a) a

/-- A 1-cocycle `c : G → N` is a coboundary representative of `h ∈ H^G` under the
    connecting homomorphism `δ : H^G → H^1(G, N)`, i.e. `ι(c(g)) = g · x - x` for some
    lift `x ∈ CH` of `h`. -/
def IsConnectingCocycle {G N CH H : Type} {grp : Grp G}
    (ses : CycleSES grp N CH H) (x : CH) (c : G → N) : Prop :=
  ∀ g : G, ses.ι.toFun (c g) = abSub ses.modCH.ab (ses.modCH.act g x) x

/-- A cycle `Γ ∈ CH` satisfies the two hypotheses of MO 207739:
    `cl(Γ) ∈ H^G` and `∃ N ≥ 1, N · Γ ∈ CH^G`. -/
def IsQuasiInvariant {G N CH H : Type} {grp : Grp G}
    (ses : CycleSES grp N CH H) (Γ : CH) : Prop :=
  IsGInv ses.modH (ses.cl.toFun Γ) ∧
  ∃ k : Nat, 1 ≤ k ∧ IsGInv ses.modCH (nsmul ses.modCH.ab k Γ)

/-- The subgroup `D ⊆ N` of homologically trivial cycles admitting a `G`-invariant
    positive multiple: `Δ ∈ D ↔ ∃ M ≥ 1, M · Δ ∈ N^G`. -/
def InDivisibleKernel {G N CH H : Type} {grp : Grp G}
    (ses : CycleSES grp N CH H) (Δ : N) : Prop :=
  ∃ m : Nat, 1 ≤ m ∧ IsGInv ses.modN (nsmul ses.modN.ab m Δ)

/-- An additive abelian group `M` is torsion-free if `k ≥ 1 ∧ k • x = 0 → x = 0`. -/
def IsTorsionFree {M : Type} (ab : AddAbGrp M) : Prop :=
  ∀ (k : Nat) (x : M), 1 ≤ k → nsmul ab k x = ab.zero → x = ab.zero

/-! ### Part 3 Definitions: Finite Field `𝔽_9` and Elliptic Curve `E : y² = x³ - x` -/

/-- Elements of `𝔽_9 = 𝔽_3[i] / (i² + 1)`, represented as pairs `(a, b) : Fin 3 × Fin 3`
    for `a + b · i`. -/
structure F9 where
  re : Fin 3
  im : Fin 3
  deriving DecidableEq

/-- One in `𝔽_9`. -/
def f9One : F9 := ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩

/-- Imaginary unit `i ∈ 𝔽_9` (`i² = -1 = 2`). -/
def f9I : F9 := ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩

/-- Addition in `𝔽_9`. -/
def f9Add (x y : F9) : F9 :=
  ⟨⟨(x.re.val + y.re.val) % 3, Nat.mod_lt _ (by decide)⟩,
   ⟨(x.im.val + y.im.val) % 3, Nat.mod_lt _ (by decide)⟩⟩

/-- Negation in `𝔽_9`. -/
def f9Neg (x : F9) : F9 :=
  ⟨⟨(3 - x.re.val) % 3, Nat.mod_lt _ (by decide)⟩,
   ⟨(3 - x.im.val) % 3, Nat.mod_lt _ (by decide)⟩⟩

/-- Subtraction in `𝔽_9`. -/
def f9Sub (x y : F9) : F9 := f9Add x (f9Neg y)

/-- Multiplication in `𝔽_9` (`(a + bi)(c + di) = (ac - bd) + (ad + bc)i mod 3`). -/
def f9Mul (x y : F9) : F9 :=
  ⟨⟨(x.re.val * y.re.val + 2 * (x.im.val * y.im.val)) % 3, Nat.mod_lt _ (by decide)⟩,
   ⟨(x.re.val * y.im.val + x.im.val * y.re.val) % 3, Nat.mod_lt _ (by decide)⟩⟩

/-- Multiplicative inverse in `𝔽_9` (`(a + bi)⁻¹ = (a² + b²)⁻¹ (a - bi)` in `𝔽_3[i]`,
    noting `n⁻¹ = n` for nonzero `n ∈ 𝔽_3`). -/
def f9Inv (x : F9) : F9 :=
  let norm := (x.re.val * x.re.val + x.im.val * x.im.val) % 3
  ⟨⟨(norm * x.re.val) % 3, Nat.mod_lt _ (by decide)⟩,
   ⟨(norm * ((3 - x.im.val) % 3)) % 3, Nat.mod_lt _ (by decide)⟩⟩

/-- Frobenius automorphism `σ(a + bi) = a - bi` of `Gal(𝔽_9 / 𝔽_3)`. -/
def f9Frob (x : F9) : F9 :=
  ⟨x.re, ⟨(3 - x.im.val) % 3, Nat.mod_lt _ (by decide)⟩⟩

/-- Equation `y² = x³ - x` for the elliptic curve `E` over `𝔽_9`. -/
def onElliptic (x y : F9) : Bool :=
  decide (f9Mul y y = f9Sub (f9Mul (f9Mul x x) x) x)

/-- Points of `E(𝔽_9)` for `E : y² = x³ - x`: either `inf` (`O`) or an affine point `(x, y)`. -/
inductive EPoint : Type
  | inf : EPoint
  | aff : (x y : F9) → onElliptic x y = true → EPoint
  deriving DecidableEq

/-- Exhaustive list of all 9 elements of `𝔽_9`. -/
def allF9 : List F9 :=
  [⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩, ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩, ⟨⟨0, by decide⟩, ⟨2, by decide⟩⟩,
   ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩, ⟨⟨1, by decide⟩, ⟨1, by decide⟩⟩, ⟨⟨1, by decide⟩, ⟨2, by decide⟩⟩,
   ⟨⟨2, by decide⟩, ⟨0, by decide⟩⟩, ⟨⟨2, by decide⟩, ⟨1, by decide⟩⟩, ⟨⟨2, by decide⟩, ⟨2, by decide⟩⟩]

/-- Negation on `E(𝔽_9)`: `-(x, y) = (x, -y)`. -/
def eNeg : EPoint → EPoint
  | EPoint.inf => EPoint.inf
  | EPoint.aff x y h => EPoint.aff x (f9Neg y) (by
      have mem_allF9 : ∀ z : F9, z ∈ allF9 := by
        intro ⟨⟨r, hr⟩, ⟨i, hi⟩⟩
        match r, i, hr, hi with
        | 0, 0, _, _ | 0, 1, _, _ | 0, 2, _, _
        | 1, 0, _, _ | 1, 1, _, _ | 1, 2, _, _
        | 2, 0, _, _ | 2, 1, _, _ | 2, 2, _, _ => simp [allF9]
      have hall : allF9.all (fun a => allF9.all (fun b =>
          !onElliptic a b || onElliptic a (f9Neg b))) = true := by decide
      have hx := (List.all_eq_true.mp hall) x (mem_allF9 x)
      have hy := (List.all_eq_true.mp hx) y (mem_allF9 y)
      rw [h] at hy; exact hy)

/-- Frobenius action `σ` on `E(𝔽_9)`: `σ(x, y) = (σ(x), σ(y))`. -/
def eFrob : EPoint → EPoint
  | EPoint.inf => EPoint.inf
  | EPoint.aff x y h => EPoint.aff (f9Frob x) (f9Frob y) (by
      have mem_allF9 : ∀ z : F9, z ∈ allF9 := by
        intro ⟨⟨r, hr⟩, ⟨i, hi⟩⟩
        match r, i, hr, hi with
        | 0, 0, _, _ | 0, 1, _, _ | 0, 2, _, _
        | 1, 0, _, _ | 1, 1, _, _ | 1, 2, _, _
        | 2, 0, _, _ | 2, 1, _, _ | 2, 2, _, _ => simp [allF9]
      have hall : allF9.all (fun a => allF9.all (fun b =>
          !onElliptic a b || onElliptic (f9Frob a) (f9Frob b))) = true := by decide
      have hx := (List.all_eq_true.mp hall) x (mem_allF9 x)
      have hy := (List.all_eq_true.mp hx) y (mem_allF9 y)
      rw [h] at hy; exact hy)

/-- Chord-and-tangent addition on `E(𝔽_9)` for `E : y² = x³ - x` (in char 3,
    `3x² - 1 = -1` and `2y = -y`, so tangent slope is `λ = (-1)/(-y) = y⁻¹`). -/
def eAdd : EPoint → EPoint → EPoint
  | EPoint.inf, Q => Q
  | P, EPoint.inf => P
  | EPoint.aff x1 y1 h1, EPoint.aff x2 y2 h2 =>
    if hx : x1 = x2 then
      if hy : y1 = f9Neg y2 then EPoint.inf
      else
        let lam := f9Inv y1
        let x3 := f9Sub (f9Mul lam lam) (f9Add x1 x2)
        let y3 := f9Sub (f9Mul lam (f9Sub x1 x3)) y1
        EPoint.aff x3 y3 (by
          subst hx
          have mem_allF9 : ∀ z : F9, z ∈ allF9 := by
            intro ⟨⟨r, hr⟩, ⟨i, hi⟩⟩
            match r, i, hr, hi with
            | 0, 0, _, _ | 0, 1, _, _ | 0, 2, _, _
            | 1, 0, _, _ | 1, 1, _, _ | 1, 2, _, _
            | 2, 0, _, _ | 2, 1, _, _ | 2, 2, _, _ => simp [allF9]
          have hall : allF9.all (fun a => allF9.all (fun b1 => allF9.all (fun b2 =>
              !onElliptic a b1 || !onElliptic a b2 || decide (b1 = f9Neg b2) ||
              let l := f9Inv b1
              let u := f9Sub (f9Mul l l) (f9Add a a)
              let v := f9Sub (f9Mul l (f9Sub a u)) b1
              onElliptic u v))) = true := by decide
          have hA := (List.all_eq_true.mp hall) x1 (mem_allF9 x1)
          have hB1 := (List.all_eq_true.mp hA) y1 (mem_allF9 y1)
          have hB2 := (List.all_eq_true.mp hB1) y2 (mem_allF9 y2)
          rw [h1, h2, decide_eq_false hy] at hB2
          exact hB2)
    else
      let lam := f9Mul (f9Sub y2 y1) (f9Inv (f9Sub x2 x1))
      let x3 := f9Sub (f9Mul lam lam) (f9Add x1 x2)
      let y3 := f9Sub (f9Mul lam (f9Sub x1 x3)) y1
      EPoint.aff x3 y3 (by
        have mem_allF9 : ∀ z : F9, z ∈ allF9 := by
          intro ⟨⟨r, hr⟩, ⟨i, hi⟩⟩
          match r, i, hr, hi with
          | 0, 0, _, _ | 0, 1, _, _ | 0, 2, _, _
          | 1, 0, _, _ | 1, 1, _, _ | 1, 2, _, _
          | 2, 0, _, _ | 2, 1, _, _ | 2, 2, _, _ => simp [allF9]
        have hall : allF9.all (fun a1 => allF9.all (fun b1 =>
            if !onElliptic a1 b1 then true
            else allF9.all (fun a2 => allF9.all (fun b2 =>
              if !onElliptic a2 b2 || decide (a1 = a2) then true
              else
                let l := f9Mul (f9Sub b2 b1) (f9Inv (f9Sub a2 a1))
                let u := f9Sub (f9Mul l l) (f9Add a1 a2)
                let v := f9Sub (f9Mul l (f9Sub a1 u)) b1
                onElliptic u v)))) = true := by decide
        have hA1 := (List.all_eq_true.mp hall) x1 (mem_allF9 x1)
        have hB1 := (List.all_eq_true.mp hA1) y1 (mem_allF9 y1)
        rw [h1] at hB1
        have hA2 := (List.all_eq_true.mp hB1) x2 (mem_allF9 x2)
        have hB2 := (List.all_eq_true.mp hA2) y2 (mem_allF9 y2)
        rw [h2, decide_eq_false hx] at hB2
        exact hB2)

/-- The concrete point `P = (i, 1 - i) ∈ E(𝔽_9)`. -/
def ptP : EPoint :=
  EPoint.aff f9I (f9Sub f9One f9I) (by decide)

/-- The cyclic group `ℤ/2ℤ` (implemented as `Bool` with `xor`, representing `Gal(𝔽_9/𝔽_3)`). -/
def z2Grp : Grp Bool where
  one := false
  mul := xor
  inv := id
  mul_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  one_mul := fun a => by cases a <;> rfl
  mul_one := fun a => by cases a <;> rfl
  inv_mul := fun a => by cases a <;> rfl
  mul_inv := fun a => by cases a <;> rfl

/-- The `ℤ/2ℤ`-action on `ℤ × Bool` given by `σ(n, b) = (n, xor b (n % 2 == 1))`,
    exhibiting pure first (cohomological) obstruction with zero second obstruction. -/
def twistedAct : Bool → Int × Bool → Int × Bool
  | false, p => p
  | true, (n, b) => (n, xor b (decide (n % 2 = 1)))

/-! ### Main Theorem -/

/-- **Main Theorem (MathOverflow 207739: Obstructions to Galois-Invariant Cycles)**:

    1. **General Exact Two-Layer Obstruction Theory**: For any group `G` and any
       `G`-equivariant short exact sequence `0 → N_hom →[ι] CH →[cl] H_alg → 0`:
       - Every `Γ ∈ Q` (`IsQuasiInvariant ses Γ`) defines a unique connecting 1-cocycle
         `c_Γ : G → N_hom` (`IsCocycle` and `IsConnectingCocycle ses Γ c_Γ`) that is
         `k`-torsion in `Z^1(G, N_hom)` (`k` from `k • Γ ∈ CH^G`).
       - The first obstruction `[c_Γ] = 0 ∈ H^1(G, N_hom)` (`IsCoboundary ses.modN c_Γ`)
         holds iff `cl(Γ)` lifts to `CH^G` (`∃ Γ', IsGInv ses.modCH Γ' ∧ cl(Γ') = cl(Γ)`),
         which holds iff `Γ` decomposes as `Γ' + ι(Δ)` with `Γ' ∈ CH^G` and `Δ ∈ D`
         (`InDivisibleKernel ses Δ`), and in that case `Γ ∈ CH^G ↔ Δ ∈ N_hom^G`.
       - Conversely, every `Δ ∈ D` gives `ι(Δ) ∈ Q` with vanishing first obstruction, and
         `ι(Δ) ∈ CH^G ↔ Δ ∈ N_hom^G`.
       - **Exact characterization**: `(∀ Γ, IsQuasiInvariant ses Γ → IsGInv ses.modCH Γ)`
         holds iff `(∀ Δ, InDivisibleKernel ses Δ → IsGInv ses.modN Δ)` AND
         `(∀ Γ c, IsQuasiInvariant ses Γ → IsConnectingCocycle ses Γ c → IsCoboundary ses.modN c)`.
    2. **Sufficient Vanishing / Rigidity Criteria**:
       - If `CH` is torsion-free (`IsTorsionFree ses.modCH.ab`), then every quasi-invariant
         cycle is `G`-invariant.
       - If `N_hom` is torsion-free (`IsTorsionFree ses.modN.ab`), then `D = N_hom^G`
         (second obstruction vanishes identically); if additionally every torsion 1-cocycle
         in `Z^1(G, N_hom)` is a coboundary, then every quasi-invariant cycle is `G`-invariant.
    3. **Concrete Geometric Counterexample (`E : y² = x³ - x` over `𝔽_3` / `𝔽_9` —
       Pure Second Obstruction, Zero First Obstruction)**:
       - `(EPoint, eAdd, eNeg, EPoint.inf)` is an additive abelian group with `ℤ/2ℤ`-action
         induced by Frobenius `eFrob`.
       - For the Picard short exact sequence `0 → E(𝔽_9) → Pic(E_{𝔽_9}) →[deg] ℤ → 0`
         (with `Pic(E_{𝔽_9}) = EPoint × Int`, `deg = Prod.snd`), `deg` is surjective on
         `G`-invariants (first obstruction = 0), yet `Γ = (ptP, 0)` satisfies
         `IsQuasiInvariant` (with `2 • Γ ∈ Pic^G` and `4 • Γ = 0`) while `¬ IsGInv Γ`.
    4. **Concrete Cohomological Counterexample (`0 → ℤ/2ℤ → ℤ × ℤ/2ℤ → ℤ → 0` —
       Pure First Obstruction, Zero Second Obstruction)**:
       - There is a `ℤ/2ℤ`-equivariant short exact sequence `ses` with `N_hom = Bool`
         (trivial action), `CH = Int × Bool` (action `twistedAct`), `H_alg = Int` (trivial
         action), and `cl = Prod.fst`, such that:
         - `∀ Δ, InDivisibleKernel ses Δ → IsGInv ses.modN Δ` (second obstruction = 0);
         - `Γ = (1, false)` satisfies `IsQuasiInvariant ses Γ` (with `2 • Γ ∈ CH^G`) and
           `¬ IsGInv ses.modCH Γ`, and its connecting cocycle is NOT a coboundary
           (non-trivial class in `H^1(ℤ/2ℤ, ℤ/2ℤ)`). -/
theorem main :
    -- Part 1: General Exact Two-Layer Obstruction Theory
    (∀ (G : Type) (grp : Grp G) (N CH H : Type) (ses : CycleSES grp N CH H),
      (∀ Γ : CH, IsQuasiInvariant ses Γ →
        ∃ c : G → N, IsCocycle ses.modN c ∧ IsConnectingCocycle ses Γ c ∧
          (∃ k : Nat, 1 ≤ k ∧ ∀ g, nsmul ses.modN.ab k (c g) = ses.modN.ab.zero) ∧
          (IsCoboundary ses.modN c ↔
            ∃ Γ' : CH, IsGInv ses.modCH Γ' ∧ ses.cl.toFun Γ' = ses.cl.toFun Γ) ∧
          (IsCoboundary ses.modN c →
            ∃ (Γ' : CH) (Δ : N), IsGInv ses.modCH Γ' ∧ InDivisibleKernel ses Δ ∧
              Γ = ses.modCH.ab.add Γ' (ses.ι.toFun Δ) ∧
              (IsGInv ses.modCH Γ ↔ IsGInv ses.modN Δ))) ∧
      (∀ Δ : N, InDivisibleKernel ses Δ →
        IsQuasiInvariant ses (ses.ι.toFun Δ) ∧
        (∀ c, IsConnectingCocycle ses (ses.ι.toFun Δ) c → IsCoboundary ses.modN c) ∧
        (IsGInv ses.modCH (ses.ι.toFun Δ) ↔ IsGInv ses.modN Δ)) ∧
      ((∀ Γ : CH, IsQuasiInvariant ses Γ → IsGInv ses.modCH Γ) ↔
        (∀ Δ : N, InDivisibleKernel ses Δ → IsGInv ses.modN Δ) ∧
        (∀ Γ c, IsQuasiInvariant ses Γ → IsConnectingCocycle ses Γ c →
          IsCoboundary ses.modN c))) ∧
    -- Part 2: Torsion-Free Rigidity & Vanishing Criteria
    (∀ (G : Type) (grp : Grp G) (N CH H : Type) (ses : CycleSES grp N CH H),
      (IsTorsionFree ses.modCH.ab →
        ∀ Γ : CH, IsQuasiInvariant ses Γ → IsGInv ses.modCH Γ) ∧
      (IsTorsionFree ses.modN.ab →
        (∀ Δ : N, InDivisibleKernel ses Δ → IsGInv ses.modN Δ) ∧
        ((∀ c : G → N, IsCocycle ses.modN c →
            (∃ k : Nat, 1 ≤ k ∧ ∀ g, nsmul ses.modN.ab k (c g) = ses.modN.ab.zero) →
            IsCoboundary ses.modN c) →
          ∀ Γ : CH, IsQuasiInvariant ses Γ → IsGInv ses.modCH Γ))) ∧
    -- Part 3: Concrete Elliptic Curve Counterexample E : y² = x³ - x over 𝔽_3 / 𝔽_9
    (∃ ses : CycleSES z2Grp EPoint (EPoint × Int) Int,
      ses.modN.ab.zero = EPoint.inf ∧
      ses.modN.ab.add = eAdd ∧
      ses.modN.ab.neg = eNeg ∧
      ses.modN.act true = eFrob ∧
      ses.ι.toFun = (fun P => (P, 0)) ∧
      ses.cl.toFun = Prod.snd ∧
      (∀ d : Int, IsGInv ses.modH d →
        ∃ Γ' : EPoint × Int, IsGInv ses.modCH Γ' ∧ ses.cl.toFun Γ' = d) ∧
      IsQuasiInvariant ses (ptP, 0) ∧
      IsGInv ses.modCH (nsmul ses.modCH.ab 2 (ptP, 0)) ∧
      nsmul ses.modCH.ab 4 (ptP, 0) = ses.modCH.ab.zero ∧
      ¬ IsGInv ses.modCH (ptP, 0)) ∧
    -- Part 4: Concrete Pure-First-Obstruction Counterexample (0 → ℤ/2ℤ → ℤ × ℤ/2ℤ → ℤ → 0)
    (∃ ses : CycleSES z2Grp Bool (Int × Bool) Int,
      ses.modCH.act = twistedAct ∧
      ses.ι.toFun = (fun b => (0, b)) ∧
      ses.cl.toFun = Prod.fst ∧
      (∀ Δ : Bool, InDivisibleKernel ses Δ → IsGInv ses.modN Δ) ∧
      IsQuasiInvariant ses (1, false) ∧
      IsGInv ses.modCH (nsmul ses.modCH.ab 2 (1, false)) ∧
      ¬ IsGInv ses.modCH (1, false) ∧
      ∃ c : Bool → Bool, IsCocycle ses.modN c ∧
        IsConnectingCocycle ses (1, false) c ∧ ¬ IsCoboundary ses.modN c) := by
  sorry

end OMA.S_mo_207739
