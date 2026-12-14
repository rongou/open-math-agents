import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

namespace OMA.S_mo_335006

/-!
# Dimension of the Prym Variety of a Degree-`q` Curve Cover (MO-335006)

In Lawrence and Venkatesh (Section 8.2.2, p. 35), a degree-`q` cover
`C₁' → C₂` of smooth projective curves (with `g(C₂) = g` and `q` an odd prime)
is constructed as a non-Galois subcover of a Galois `Aff(𝔽_q)`-cover of the
punctured curve `C₂ \ {y₀}` by quotienting by `𝔽_q^× ≤ Aff(𝔽_q)`. The
dimension of the Prym variety `coker(Pic⁰(C₂) → Pic⁰(C₁'))` is `(2g - 1)(q - 1)/2`,
which exceeds the unramified formula `(q - 1)(g - 1)` by `(q - 1)/2`.

This file formalizes the complete mathematical resolution in four parts:

1. **Commutator Subgroup of `Aff(𝔽_q)`**: For every odd prime `q`, the
   commutator subgroup `[Aff(𝔽_q), Aff(𝔽_q)]` equals the translation subgroup
   `T = {(1, b) : b ∈ 𝔽_q}`. Since a loop around the single puncture `y₀` lies
   in `[π₁(C₂ \ {y₀}), π₁(C₂ \ {y₀})]`, its monodromy lies in `T`.
2. **Single `q`-Cycle Monodromy**: Under the degree-`q` action of `Aff(𝔽_q)`
   on `Aff(𝔽_q) / 𝔽_q^× ≅ 𝔽_q`, every nontrivial translation `(1, b)` (`b ≠ 0`)
   acts as a single `q`-cycle (transitive on `𝔽_q` with exact period `q`),
   forcing the ramified fiber over `y₀` to be a singleton of ramification
   index `e = q`.
3. **Riemann–Hurwitz and Prym Dimension**: For a degree-`q` cover (`q` odd)
   branched at one point with fiber size `r` and ramification indices
   `e₁, …, e_r` summing to `q`, Riemann–Hurwitz gives
   `2(g' - g) = 2(q - 1)(g - 1) + (q - r)`. This equals `(2g - 1)(q - 1)` if
   and only if `r = 1`, in which case `g' = qg - (q - 1)/2`,
   `g' - g = (2g - 1) · ((q - 1)/2)`, and the discrepancy from the unramified
   formula `(q - 1)(g - 1)` is exactly `(q - 1)/2`.
4. **Pullback–Pushforward Isogeny and Prym Splitting**: On rational tangent
   spaces (or `H₁(·, ℚ)`), `π_* ∘ π^* = q · id` forces `π^*` to be injective
   and yields the canonical Prym decomposition `W = im(π^*) ⊕ ker(π_*)` (so
   `dim coker(π^*) = dim W - dim V = g' - g`), whereas on torsion abelian
   groups `π_* ∘ π^* = [q]` need not force literal injectivity of `π^*`.
-/

/-- Elements of the affine group `Aff(𝔽_q) = 𝔽_q^× ⋉ 𝔽_q`, acting as
`x ↦ a * x + b (mod q)`. -/
structure AffElem (q : Nat) where
  a : Fin q
  b : Fin q
  ha : a.val ≠ 0

/-- Group multiplication in `Aff(𝔽_q)` for prime `q`. -/
def affMul {q : Nat} (hq : Nat.Prime q) (g h : AffElem q) : AffElem q where
  a := ⟨(g.a.val * h.a.val) % q, Nat.mod_lt _ hq.pos⟩
  b := ⟨(g.a.val * h.b.val + g.b.val) % q, Nat.mod_lt _ hq.pos⟩
  ha := by
    intro h0
    have hdvd : q ∣ g.a.val * h.a.val := Nat.dvd_of_mod_eq_zero h0
    rcases hq.dvd_mul.mp hdvd with hga | hha
    · exact g.ha (Nat.eq_zero_of_dvd_of_lt hga g.a.isLt)
    · exact h.ha (Nat.eq_zero_of_dvd_of_lt hha h.a.isLt)

/-- Identity element `(1, 0)` of `Aff(𝔽_q)` for prime `q`. -/
def affOne {q : Nat} (hq : Nat.Prime q) : AffElem q where
  a := ⟨1, hq.one_lt⟩
  b := ⟨0, hq.pos⟩
  ha := Nat.one_ne_zero

/-- `k` is the commutator `g * h * g⁻¹ * h⁻¹`, written equivalently as
`g * h = k * h * g`. -/
def IsCommutator {q : Nat} (hq : Nat.Prime q) (k : AffElem q) : Prop :=
  ∃ g h : AffElem q, affMul hq g h = affMul hq (affMul hq k h) g

/-- Membership in the commutator subgroup `[Aff(𝔽_q), Aff(𝔽_q)]`, generated
by commutators and closed under multiplication. -/
inductive InCommSubgroup {q : Nat} (hq : Nat.Prime q) : AffElem q → Prop where
  | one : InCommSubgroup hq (affOne hq)
  | of_comm {k : AffElem q} : IsCommutator hq k → InCommSubgroup hq k
  | mul {k₁ k₂ : AffElem q} :
      InCommSubgroup hq k₁ → InCommSubgroup hq k₂ →
      InCommSubgroup hq (affMul hq k₁ k₂)

/-- `g ∈ Aff(𝔽_q)` belongs to the translation subgroup `T = {(1, b)}`. -/
def IsTranslation {q : Nat} (g : AffElem q) : Prop :=
  g.a.val = 1

/-- Natural degree-`q` action of `Aff(𝔽_q)` on `Aff(𝔽_q) / 𝔽_q^× ≅ 𝔽_q`. -/
def affAct {q : Nat} (hq : Nat.Prime q) (g : AffElem q) (x : Fin q) : Fin q :=
  ⟨(g.a.val * x.val + g.b.val) % q, Nat.mod_lt _ hq.pos⟩

/-- `n`-fold iterate of the action of `g ∈ Aff(𝔽_q)` on `x ∈ 𝔽_q`. -/
def affActIter {q : Nat} (hq : Nat.Prime q) (g : AffElem q) : Nat → Fin q → Fin q
  | 0, x => x
  | n + 1, x => affAct hq g (affActIter hq g n x)

/-- Sum of a `Nat`-valued function over `Fin r`. -/
def sumFinNat : {r : Nat} → (Fin r → Nat) → Nat
  | 0, _ => 0
  | r + 1, f => sumFinNat (fun i : Fin r => f i.castSucc) + f (Fin.last r)

/-- Minimal structure of a `ℚ`-vector space (modeling rational tangent spaces
or `H₁(·, ℚ)` of Jacobians). -/
structure QSpace (V : Type*) where
  zero : V
  add : V → V → V
  neg : V → V
  smul : ℚ → V → V
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  add_neg : ∀ x, add x (neg x) = zero
  neg_add : ∀ x, add (neg x) x = zero
  smul_add : ∀ (c : ℚ) x y, smul c (add x y) = add (smul c x) (smul c y)
  smul_smul : ∀ (a b : ℚ) x, smul a (smul b x) = smul (a * b) x
  one_smul : ∀ x, smul 1 x = x

/-- A `ℚ`-linear map between `QSpace`s. -/
structure QLinearMap {V W : Type*} (SV : QSpace V) (SW : QSpace W) where
  toFun : V → W
  map_add : ∀ x y, toFun (SV.add x y) = SW.add (toFun x) (toFun y)
  map_neg : ∀ x, toFun (SV.neg x) = SW.neg (toFun x)
  map_smul : ∀ (c : ℚ) x, toFun (SV.smul c x) = SW.smul c (toFun x)

/-- Part 1: For every odd prime `q`, `[Aff(𝔽_q), Aff(𝔽_q)]` equals the
translation subgroup `T = {(1, b) : b ∈ 𝔽_q}`, and in fact every translation
is a single commutator. -/
def Part1 : Prop :=
  ∀ (q : Nat) (hq : Nat.Prime q), q % 2 = 1 →
    ∀ g : AffElem q,
      (InCommSubgroup hq g ↔ IsTranslation g) ∧
      (IsTranslation g → IsCommutator hq g)

/-- Part 2: Every nontrivial element of `[Aff(𝔽_q), Aff(𝔽_q)]` acts on
`𝔽_q ≅ Aff(𝔽_q)/𝔽_q^×` as a single `q`-cycle: transitive on `𝔽_q` with exact
period `q`. -/
def Part2 : Prop :=
  ∀ (q : Nat) (hq : Nat.Prime q), q % 2 = 1 →
    ∀ g : AffElem q,
      InCommSubgroup hq g → g.b.val ≠ 0 →
      (∀ x y : Fin q, ∃ n : Nat, n < q ∧ affActIter hq g n x = y) ∧
      (∀ x : Fin q, affActIter hq g q x = x) ∧
      (∀ (x : Fin q) (n : Nat), 0 < n → n < q → affActIter hq g n x ≠ x)

/-- Part 3: Riemann–Hurwitz reconciliation of the Prym dimension for a
degree-`q` cover (`q` odd) of a genus-`g` curve (`g ≥ 1`), showing why
single-point `q`-cycle ramification produces `(2g - 1) · ((q - 1) / 2)` and
exceeds the unramified formula `(q - 1)(g - 1)` by `(q - 1) / 2`. -/
def Part3 : Prop :=
  ∀ (q g : Nat), 1 ≤ q → q % 2 = 1 → 1 ≤ g →
    (∀ g_unram : Nat,
      2 * g_unram - 2 = q * (2 * g - 2) → 1 ≤ g_unram →
      g_unram = q * (g - 1) + 1 ∧ g_unram - g = (q - 1) * (g - 1)) ∧
    (∀ (r g' : Nat) (e : Fin r → Nat),
      1 ≤ r → 1 ≤ g' →
      (∀ i : Fin r, 1 ≤ e i) →
      sumFinNat e = q →
      2 * g' - 2 = q * (2 * g - 2) + sumFinNat (fun i => e i - 1) →
      sumFinNat (fun i => e i - 1) = q - r ∧
      2 * (g' - g) = 2 * (q - 1) * (g - 1) + (q - r) ∧
      (2 * (g' - g) = (2 * g - 1) * (q - 1) ↔ r = 1) ∧
      (r = 1 →
        g' = q * g - (q - 1) / 2 ∧
        g' - g = (2 * g - 1) * ((q - 1) / 2) ∧
        (g' - g) - (q - 1) * (g - 1) = (q - 1) / 2))

/-- Part 4: Pullback–pushforward isogeny `π_* ∘ π^* = q · id` forces
injectivity of `π^*` on rational tangent spaces and canonical Prym splitting
`W = im(π^*) ⊕ ker(π_*)`, whereas on torsion groups `[q] = 0` allows
nontrivial kernels. -/
def Part4 : Prop :=
  (∀ {V W : Type*} (SV : QSpace V) (SW : QSpace W)
    (pull : QLinearMap SV SW) (push : QLinearMap SW SV) (q : Nat),
    0 < q →
    (∀ v : V, push.toFun (pull.toFun v) = SV.smul (q : ℚ) v) →
    (∀ v₁ v₂ : V, pull.toFun v₁ = pull.toFun v₂ → v₁ = v₂) ∧
    (∀ w : W, ∃ v : V, ∃ p : W,
      w = SW.add (pull.toFun v) p ∧
      push.toFun p = SV.zero ∧
      ∀ v' : V, ∀ p' : W,
        w = SW.add (pull.toFun v') p' → push.toFun p' = SV.zero →
        v' = v ∧ p' = p)) ∧
  (∀ q : Nat, 2 ≤ q →
    ∃ (f g : Fin q → Fin q),
      (∀ x : Fin q, (g (f x)).val = (q * x.val) % q) ∧
      ∃ x₁ x₂ : Fin q, x₁ ≠ x₂ ∧ f x₁ = f x₂)

/-- Main theorem combining all four parts of the Prym dimension resolution. -/
theorem main : Part1 ∧ Part2 ∧ Part3 ∧ Part4 := by
  sorry

end OMA.S_mo_335006
