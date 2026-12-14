import Mathlib.Logic.Basic

namespace OMA.S_mo_291505

universe u

/-!
# How Commutative Are Čech Cochains of a Sheaf of Commutative Algebras? (`mo-291505`)

Given a presheaf/sheaf `ℱ` of commutative rings on an open cover `𝔘 = {U_i}_{i ∈ I}` with
restriction homomorphisms on finite intersections `U_σ = ⋂_k U_{σ(k)}`, we formalize the
exact commutativity hierarchy of the Čech cochain complex `C^•(𝔘, ℱ)` equipped with the
Alexander–Whitney cup product `⌣` and Steenrod's `⌣₁`-operation:

1. **Strict Differential Graded Associative Algebra**:
   `δ² = 0`, `⌣` is strictly associative and unital, and `δ` obeys the graded Leibniz rule
   `δ(α ⌣ β) = (δ α) ⌣ β + (-1)^p α ⌣ (δ β)`.
2. **Failure of Strict Graded Commutativity**:
   For any nontrivial commutative ring `R`, the constant presheaf on the 2-open cover `Bool`
   admits 1-cochains `α, β` with `(α ⌣ β)(false, true, false) ≠ -(β ⌣ α)(false, true, false)`.
3. **Homotopy Commutativity via Steenrod's `⌣₁`-Product**:
   For all `α ∈ C^{p+1}`, `β ∈ C^{q+1}`,
   `δ(α ⌣₁ β) - (δ α) ⌣₁ β - (-1)^{p+1} α ⌣₁ (δ β) = (-1)^{p+q+1} (α ⌣ β - (-1)^{(p+1)(q+1)} β ⌣ α)`.
   In particular, on Čech cocycles (`δ α = 0`, `δ β = 0`), the graded commutator is an exact
   coboundary, so Čech cohomology is strictly graded-commutative.
4. **Hirsch Formula (First Higher `E_∞` / Brace Compatibility)**:
   For all `α ∈ C^{p+1}`, `β ∈ C^{q+1}`, `γ ∈ C^{r+1}`,
   `(α ⌣ β) ⌣₁ γ = α ⌣ (β ⌣₁ γ) + (-1)^{(q+1)(r+2)} (α ⌣₁ γ) ⌣ β`.
-/

/-- A commutative ring with unit. -/
structure CommRingObj where
  Carrier : Type u
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- Finite sum `∑_{k=0}^{n-1} f k` in a commutative ring `A`. -/
def finSum (A : CommRingObj.{u}) (f : Nat → A.Carrier) : Nat → A.Carrier
  | 0 => A.zero
  | n + 1 => A.add (finSum A f n) (f n)

/-- Alternating sign `(-1)^m · x` in `A`. -/
def altSign (A : CommRingObj.{u}) (m : Nat) (x : A.Carrier) : A.Carrier :=
  if m % 2 = 0 then x else A.neg x

/-- Support of a `p`-simplex `σ : Fin (p + 1) → I` in the nerve of an open cover `𝔘 = {U_i}_{i ∈ I}`. -/
def coverSupp {I : Type u} {p : Nat} (σ : Fin (p + 1) → I) : I → Prop :=
  fun i => ∃ k : Fin (p + 1), σ k = i

/-- A presheaf of commutative rings on the open intersections of a cover `𝔘 = {U_i}_{i ∈ I}`,
    where `S ⊆ T` corresponds to the reverse open inclusion `U_T ⊆ U_S`. -/
structure CoverPresheaf (I : Type u) where
  sec : (I → Prop) → CommRingObj.{u}
  res : ∀ {S T : I → Prop}, (∀ i, S i → T i) → (sec S).Carrier → (sec T).Carrier
  res_id : ∀ {S : I → Prop} (x : (sec S).Carrier), res (fun _ h => h) x = x
  res_comp : ∀ {S T U : I → Prop} (h1 : ∀ i, S i → T i) (h2 : ∀ i, T i → U i) (x : (sec S).Carrier),
    res h2 (res h1 x) = res (fun i hi => h2 i (h1 i hi)) x
  res_zero : ∀ {S T : I → Prop} (h : ∀ i, S i → T i), res h (sec S).zero = (sec T).zero
  res_one : ∀ {S T : I → Prop} (h : ∀ i, S i → T i), res h (sec S).one = (sec T).one
  res_add : ∀ {S T : I → Prop} (h : ∀ i, S i → T i) (x y : (sec S).Carrier),
    res h ((sec S).add x y) = (sec T).add (res h x) (res h y)
  res_neg : ∀ {S T : I → Prop} (h : ∀ i, S i → T i) (x : (sec S).Carrier),
    res h ((sec S).neg x) = (sec T).neg (res h x)
  res_mul : ∀ {S T : I → Prop} (h : ∀ i, S i → T i) (x y : (sec S).Carrier),
    res h ((sec S).mul x y) = (sec T).mul (res h x) (res h y)

/-- Constant presheaf of a commutative ring `R` on a cover `I`. -/
def constPresheaf (I : Type u) (R : CommRingObj.{u}) : CoverPresheaf I where
  sec _ := R
  res _ x := x
  res_id _ := rfl
  res_comp _ _ _ := rfl
  res_zero _ := rfl
  res_one _ := rfl
  res_add _ _ _ := rfl
  res_neg _ _ := rfl
  res_mul _ _ _ := rfl

/-- A Čech `p`-cochain `α ∈ C^p(𝔘, ℱ)`. -/
abbrev CechCochain {I : Type u} (F : CoverPresheaf I) (p : Nat) :=
  ∀ (σ : Fin (p + 1) → I), (F.sec (coverSupp σ)).Carrier

/-- Restrict a section along a simplicial index map `θ : Fin (m + 1) → Fin (n + 1)`. -/
def reindexRes {I : Type u} (F : CoverPresheaf I) {m n : Nat} (σ : Fin (n + 1) → I)
    (θ : Fin (m + 1) → Fin (n + 1))
    (x : (F.sec (coverSupp (fun r => σ (θ r)))).Carrier) :
    (F.sec (coverSupp σ)).Carrier :=
  F.res (fun _ ⟨r, hr⟩ => ⟨θ r, hr⟩) x

/-- Simplicial face map `d_k : Fin (p + 1) → Fin (p + 2)` skipping index `k`. -/
def faceIdx {p : Nat} (k : Fin (p + 2)) (r : Fin (p + 1)) : Fin (p + 2) :=
  if h : r.val < k.val then
    ⟨r.val, Nat.lt_trans h k.isLt⟩
  else
    ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩

/-- Front face `0, …, p` inside `0, …, p + q`. -/
def frontIdx (p q : Nat) (r : Fin (p + 1)) : Fin (p + q + 1) :=
  ⟨r.val, by omega⟩

/-- Back face `p, …, p + q` inside `0, …, p + q`. -/
def backIdx (p q : Nat) (r : Fin (q + 1)) : Fin (p + q + 1) :=
  ⟨p + r.val, by omega⟩

/-- Outer index map for Steenrod `⌣₁` at position `s < p + 1`:
    maps `0..s` to `0..s` and `s+1..p+1` to `s+q+1..p+q+1`. -/
def cup1OuterIdx (p q s : Nat) (r : Fin (p + 2)) : Fin (p + q + 2) :=
  if h : r.val ≤ s then
    ⟨r.val, by omega⟩
  else
    ⟨r.val + q, by omega⟩

/-- Inner index map for Steenrod `⌣₁` at position `s < p + 1`:
    maps `0..q+1` to `s..s+q+1`. -/
def cup1InnerIdx (p q s : Nat) (hs : s < p + 1) (r : Fin (q + 2)) : Fin (p + q + 2) :=
  ⟨s + r.val, by omega⟩

/-- The Čech coboundary `δ : C^p(𝔘, ℱ) → C^{p+1}(𝔘, ℱ)`. -/
def cechDiff {I : Type u} (F : CoverPresheaf I) (p : Nat) (α : CechCochain F p) :
    CechCochain F (p + 1) :=
  fun σ =>
    finSum (F.sec (coverSupp σ)) (fun k =>
      if hk : k < p + 2 then
        altSign (F.sec (coverSupp σ)) k
          (reindexRes F σ (faceIdx ⟨k, hk⟩) (α (fun r => σ (faceIdx ⟨k, hk⟩ r))))
      else (F.sec (coverSupp σ)).zero) (p + 2)

/-- The unit `0`-cochain `1 ∈ C^0(𝔘, ℱ)`. -/
def cechOne {I : Type u} (F : CoverPresheaf I) : CechCochain F 0 :=
  fun σ => (F.sec (coverSupp σ)).one

/-- The Alexander–Whitney cup product `⌣ : C^p(𝔘, ℱ) × C^q(𝔘, ℱ) → C^{p+q}(𝔘, ℱ)`. -/
def cechCup {I : Type u} (F : CoverPresheaf I) (p q : Nat)
    (α : CechCochain F p) (β : CechCochain F q) : CechCochain F (p + q) :=
  fun σ =>
    (F.sec (coverSupp σ)).mul
      (reindexRes F σ (frontIdx p q) (α (fun r => σ (frontIdx p q r))))
      (reindexRes F σ (backIdx p q) (β (fun r => σ (backIdx p q r))))

/-- Steenrod's `⌣₁`-product `⌣₁ : C^{p+1}(𝔘, ℱ) × C^{q+1}(𝔘, ℱ) → C^{p+q+1}(𝔘, ℱ)`. -/
def cechCup1 {I : Type u} (F : CoverPresheaf I) (p q : Nat)
    (α : CechCochain F (p + 1)) (β : CechCochain F (q + 1)) :
    CechCochain F (p + q + 1) :=
  fun σ =>
    finSum (F.sec (coverSupp σ)) (fun s =>
      if hs : s < p + 1 then
        altSign (F.sec (coverSupp σ)) ((p + 1 - s) * (q + 2))
          ((F.sec (coverSupp σ)).mul
            (reindexRes F σ (cup1OuterIdx p q s)
              (α (fun r => σ (cup1OuterIdx p q s r))))
            (reindexRes F σ (cup1InnerIdx p q s hs)
              (β (fun r => σ (cup1InnerIdx p q s hs r)))))
      else (F.sec (coverSupp σ)).zero) (p + 1)

/-- Index cast `Fin (m + 1) → Fin (n + 1)` along `m = n`. -/
def castIdx {m n : Nat} (h : m = n) (r : Fin (m + 1)) : Fin (n + 1) :=
  ⟨r.val, by omega⟩

/-- **Main Theorem (`mo-291505`)**:
    1. `(C^•(𝔘, ℱ), δ, ⌣, 1)` is a strict differential graded associative unital algebra.
    2. `⌣` is not strictly graded-commutative: for any nontrivial commutative ring `R`,
       the constant presheaf on `Bool` has 1-cochains `α, β` failing `α ⌣ β = -(β ⌣ α)`.
    3. `⌣` is homotopy graded-commutative via Steenrod's `⌣₁`:
       `δ(α ⌣₁ β) - (δ α) ⌣₁ β - (-1)^{p+1} α ⌣₁ (δ β) = (-1)^{p+q+1} (α ⌣ β - (-1)^{(p+1)(q+1)} β ⌣ α)`,
       so on cocycles the graded commutator is an exact coboundary.
    4. `⌣₁` satisfies the Hirsch formula `(α ⌣ β) ⌣₁ γ = α ⌣ (β ⌣₁ γ) + (-1)^{(q+1)(r+2)} (α ⌣₁ γ) ⌣ β`. -/
theorem main :
    -- Part 1: Strict DGA structure (δ² = 0, associativity, unit, graded Leibniz)
    (∀ (I : Type u) (F : CoverPresheaf I),
      (∀ p (α : CechCochain F p) σ,
        cechDiff F (p + 1) (cechDiff F p α) σ = (F.sec (coverSupp σ)).zero) ∧
      (∀ p q r (α : CechCochain F p) (β : CechCochain F q) (γ : CechCochain F r)
          (σ : Fin (p + q + r + 1) → I),
        cechCup F (p + q) r (cechCup F p q α β) γ σ =
          reindexRes F σ (castIdx (Nat.add_assoc p q r).symm)
            (cechCup F p (q + r) α (cechCup F q r β γ)
              (fun k => σ (castIdx (Nat.add_assoc p q r).symm k)))) ∧
      (∀ p (α : CechCochain F p) (σ : Fin (0 + p + 1) → I),
        cechCup F 0 p (cechOne F) α σ =
          reindexRes F σ (castIdx (Nat.zero_add p).symm)
            (α (fun k => σ (castIdx (Nat.zero_add p).symm k)))) ∧
      (∀ p (α : CechCochain F p) (σ : Fin (p + 0 + 1) → I),
        cechCup F p 0 α (cechOne F) σ = α σ) ∧
      (∀ p q (α : CechCochain F p) (β : CechCochain F q) (σ : Fin (p + q + 2) → I),
        cechDiff F (p + q) (cechCup F p q α β) σ =
          (F.sec (coverSupp σ)).add
            (reindexRes F σ (castIdx (by omega : p + 1 + q = p + q + 1))
              (cechCup F (p + 1) q (cechDiff F p α) β
                (fun k => σ (castIdx (by omega : p + 1 + q = p + q + 1) k))))
            (altSign (F.sec (coverSupp σ)) p
              (cechCup F p (q + 1) α (cechDiff F q β) σ)))) ∧
    -- Part 2: Strict graded commutativity fails on a 2-open cover
    (∀ (R : CommRingObj.{u}), R.one ≠ R.zero →
      ∃ (α β : CechCochain (constPresheaf (ULift.{u} Bool) R) 1)
        (σ : Fin 3 → ULift.{u} Bool),
        cechCup (constPresheaf (ULift.{u} Bool) R) 1 1 α β σ ≠
          R.neg (cechCup (constPresheaf (ULift.{u} Bool) R) 1 1 β α σ)) ∧
    -- Part 3: Steenrod cup_1 coboundary identity & cocycle commutativity in cohomology
    (∀ (I : Type u) (F : CoverPresheaf I) (p q : Nat)
        (α : CechCochain F (p + 1)) (β : CechCochain F (q + 1))
        (σ : Fin (p + q + 3) → I),
      let A := F.sec (coverSupp σ)
      let d_u1 := cechDiff F (p + q + 1) (cechCup1 F p q α β) σ
      let da_u1 := reindexRes F σ (castIdx (by omega : (p + 1) + q + 1 = p + q + 2))
        (cechCup1 F (p + 1) q (cechDiff F (p + 1) α) β
          (fun k => σ (castIdx (by omega : (p + 1) + q + 1 = p + q + 2) k)))
      let a_u1_db := cechCup1 F p (q + 1) α (cechDiff F (q + 1) β) σ
      let ab := reindexRes F σ (castIdx (by omega : (p + 1) + (q + 1) = p + q + 2))
        (cechCup F (p + 1) (q + 1) α β
          (fun k => σ (castIdx (by omega : (p + 1) + (q + 1) = p + q + 2) k)))
      let ba := reindexRes F σ (castIdx (by omega : (q + 1) + (p + 1) = p + q + 2))
        (cechCup F (q + 1) (p + 1) β α
          (fun k => σ (castIdx (by omega : (q + 1) + (p + 1) = p + q + 2) k)))
      A.add (A.add d_u1 (A.neg da_u1)) (A.neg (altSign A (p + 1) a_u1_db)) =
        altSign A (p + q + 1) (A.add ab (A.neg (altSign A ((p + 1) * (q + 1)) ba)))) ∧
    -- Part 4: Hirsch formula for cup and cup_1
    (∀ (I : Type u) (F : CoverPresheaf I) (p q r : Nat)
        (α : CechCochain F (p + 1)) (β : CechCochain F (q + 1)) (γ : CechCochain F (r + 1))
        (σ : Fin (p + q + r + 3) → I),
      let A := F.sec (coverSupp σ)
      let lhs := reindexRes F σ (castIdx (by omega : (p + q + 1) + r + 1 = p + q + r + 2))
        (cechCup1 F (p + q + 1) r
          (fun τ => reindexRes F τ (castIdx (by omega : (p + 1) + (q + 1) = p + q + 2))
            (cechCup F (p + 1) (q + 1) α β
              (fun k => τ (castIdx (by omega : (p + 1) + (q + 1) = p + q + 2) k))))
          γ
          (fun k => σ (castIdx (by omega : (p + q + 1) + r + 1 = p + q + r + 2) k)))
      let rhs1 := reindexRes F σ (castIdx (by omega : (p + 1) + (q + r + 1) = p + q + r + 2))
        (cechCup F (p + 1) (q + r + 1) α (cechCup1 F q r β γ)
          (fun k => σ (castIdx (by omega : (p + 1) + (q + r + 1) = p + q + r + 2) k)))
      let rhs2 := reindexRes F σ (castIdx (by omega : (p + r + 1) + (q + 1) = p + q + r + 2))
        (cechCup F (p + r + 1) (q + 1) (cechCup1 F p r α γ) β
          (fun k => σ (castIdx (by omega : (p + r + 1) + (q + 1) = p + q + r + 2) k)))
      lhs = A.add rhs1 (altSign A ((q + 1) * (r + 2)) rhs2)) := by
  sorry

end OMA.S_mo_291505
