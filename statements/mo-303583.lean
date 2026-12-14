import Mathlib.Tactic.Ring

/-!
# MathOverflow 303583: Lunatic objects in the 2-category of 2-vector spaces

We formalize Kapranov-Voevodsky's 2-category `2Vect K` of finite-dimensional
2-vector spaces over an arbitrary field `K`:
- 0-cells are natural numbers `n : Nat` (representing `⟨n⟩`);
- 1-cells `φ : OneCell n m` are `m × n` matrices of natural numbers;
- 2-cells `α : TwoCell K φ ψ` are entrywise `K`-linear maps `K^(φ i j) → K^(ψ i j)`
  represented by `ψ i j × φ i j` matrices over `K`.

We equip `2Vect K` with:
- Fact 1: the transposition involution `(op1, op2)` transposing 1-cells and
  entrywise transposing 2-cells;
- Fact 2: the semi-tautological embedding `Vect K ↪ 2Vect K` sending every
  0-cell to `⟨1⟩` (`vectEmbedObj = 1`) and a `d`-dimensional vector space to
  the `1 × 1` 1-cell `vectEmbed1 d`;
- the monoidal closed structure `tensor1` (`⊠`) and `ihomLeft` (`[_, _]`) with
  explicit currying equivalence `(curry1, uncurry1, curry2, uncurry2)`;
- the 2-categorical adjunction `TwoAdj K f g` with strict zigzag identities;
- the lunatic object predicate `IsLunaticObj K Ω` encoding all three axioms
  for `T = [(_)ᵒᵖ, Ω]`.

The main theorem establishes the involution laws, the monoidal closed equivalence,
unconditional left adjoints `φ_! ⊣ φ^*`, and the complete classification of
lunatic objects: `IsLunaticObj K Ω ↔ Ω = 0 ∨ Ω = 1`, showing that `⟨1⟩` (the
image of the ground field `K` under `Vect K ↪ 2Vect K`) is the unique nonzero
lunatic object in `2Vect K`.
-/

namespace OMA.S_mo_303583

/-! ### Finite Sums and Index Encodings -/

def finSum : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f i.castSucc) + f (Fin.last n)

def finSumK {K : Type} [Field K] : (n : Nat) → (Fin n → K) → K
  | 0, _ => 0
  | n + 1, f => finSumK n (fun i => f i.castSucc) + f (Fin.last n)

def finToSigma : {n : Nat} → {a : Fin n → Nat} → Fin (finSum n a) → (r : Fin n) × Fin (a r)
  | 0, _, x => Fin.elim0 x
  | n + 1, a, x =>
    if h : x.val < finSum n (fun i => a i.castSucc) then
      let p := finToSigma (n := n) (a := fun i => a i.castSucc) ⟨x.val, h⟩
      ⟨p.1.castSucc, p.2⟩
    else
      ⟨Fin.last n, ⟨x.val - finSum n (fun i => a i.castSucc), by
        have hx := x.isLt
        change x.val < finSum n (fun i => a i.castSucc) + a (Fin.last n) at hx
        omega⟩⟩

def pairToFin {a b : Nat} (x : Fin a) (y : Fin b) : Fin (a * b) :=
  ⟨x.val * b + y.val, by
    have hx : x.val + 1 ≤ a := x.isLt
    have hy : y.val < b := y.isLt
    have hmul : (x.val + 1) * b ≤ a * b := Nat.mul_le_mul_right b hx
    have hexp : (x.val + 1) * b = x.val * b + b := by ring
    omega⟩

def finToPair {a b : Nat} (z : Fin (a * b)) : Fin a × Fin b :=
  have hb : 0 < b := by
    by_contra h0
    have hb0 : b = 0 := by omega
    subst hb0
    have hz := z.isLt
    simp at hz
  (⟨z.val / b, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq z.isLt (Nat.mul_comm a b))⟩,
   ⟨z.val % b, Nat.mod_lt z.val hb⟩)

/-! ### The 2-Category `2Vect K` -/

abbrev OneCell (n m : Nat) : Type := Fin m → Fin n → Nat

def id1 (n : Nat) : OneCell n n :=
  fun i j => if i = j then 1 else 0

def comp1 {n m p : Nat} (ψ : OneCell m p) (φ : OneCell n m) : OneCell n p :=
  fun i j => finSum m (fun r => ψ i r * φ r j)

abbrev TwoCell (K : Type) {n m : Nat} (φ ψ : OneCell n m) : Type :=
  ∀ (i : Fin m) (j : Fin n), Fin (ψ i j) → Fin (φ i j) → K

def vid {K : Type} [Field K] {n m : Nat} (φ : OneCell n m) : TwoCell K φ φ :=
  fun _ _ a b => if a = b then 1 else 0

def vcomp {K : Type} [Field K] {n m : Nat} {φ ψ χ : OneCell n m}
    (β : TwoCell K ψ χ) (α : TwoCell K φ ψ) : TwoCell K φ χ :=
  fun i j a c => finSumK (ψ i j) (fun b => β i j a b * α i j b c)

def hcomp {K : Type} [Field K] {n m p : Nat}
    {φ₁ φ₂ : OneCell n m} {ψ₁ ψ₂ : OneCell m p}
    (β : TwoCell K ψ₁ ψ₂) (α : TwoCell K φ₁ φ₂) :
    TwoCell K (comp1 ψ₁ φ₁) (comp1 ψ₂ φ₂) :=
  fun i j u v =>
    let pu := finToSigma (a := fun r => ψ₂ i r * φ₂ r j) u
    let pv := finToSigma (a := fun r => ψ₁ i r * φ₁ r j) v
    if h : pv.1 = pu.1 then
      let ab2 := finToPair pu.2
      let ab1 := finToPair (h ▸ pv.2)
      β i pu.1 ab2.1 ab1.1 * α pu.1 j ab2.2 ab1.2
    else
      0

def leftUnitor {K : Type} [Field K] {n m : Nat} (φ : OneCell n m) :
    TwoCell K (comp1 (id1 m) φ) φ :=
  fun i j a v =>
    let pv := finToSigma (a := fun r => id1 m i r * φ r j) v
    if h : pv.1 = i then
      let ab := finToPair (h ▸ pv.2)
      if a = ab.2 then 1 else 0
    else
      0

def leftUnitorInv {K : Type} [Field K] {n m : Nat} (φ : OneCell n m) :
    TwoCell K φ (comp1 (id1 m) φ) :=
  fun i j u b =>
    let pu := finToSigma (a := fun r => id1 m i r * φ r j) u
    if h : pu.1 = i then
      let ab := finToPair (h ▸ pu.2)
      if ab.2 = b then 1 else 0
    else
      0

def rightUnitor {K : Type} [Field K] {n m : Nat} (φ : OneCell n m) :
    TwoCell K (comp1 φ (id1 n)) φ :=
  fun i j a v =>
    let pv := finToSigma (a := fun r => φ i r * id1 n r j) v
    if h : pv.1 = j then
      let ab := finToPair (h ▸ pv.2)
      if a = ab.1 then 1 else 0
    else
      0

def rightUnitorInv {K : Type} [Field K] {n m : Nat} (φ : OneCell n m) :
    TwoCell K φ (comp1 φ (id1 n)) :=
  fun i j u b =>
    let pu := finToSigma (a := fun r => φ i r * id1 n r j) u
    if h : pu.1 = j then
      let ab := finToPair (h ▸ pu.2)
      if ab.1 = b then 1 else 0
    else
      0

def assocCellInv {K : Type} [Field K] {n m p q : Nat}
    (χ : OneCell p q) (ψ : OneCell m p) (φ : OneCell n m) :
    TwoCell K (comp1 χ (comp1 ψ φ)) (comp1 (comp1 χ ψ) φ) :=
  fun i j u v =>
    let pu := finToSigma (a := fun r => comp1 χ ψ i r * φ r j) u
    let p12 := finToPair pu.2
    let pchi := finToSigma (a := fun s => χ i s * ψ s pu.1) p12.1
    let ab := finToPair pchi.2
    let pv := finToSigma (a := fun s => χ i s * comp1 ψ φ s j) v
    if hs : pv.1 = pchi.1 then
      let cd := finToPair (Fin.cast (by rw [hs]; rfl) pv.2)
      let ppsi := finToSigma (a := fun r => ψ pchi.1 r * φ r j) cd.2
      if hr : ppsi.1 = pu.1 then
        let ef := finToPair (Fin.cast (by rw [hr]) ppsi.2)
        if ab.1 = cd.1 ∧ ab.2 = ef.1 ∧ p12.2 = ef.2 then 1 else 0
      else
        0
    else
      0

def assocCell {K : Type} [Field K] {n m p q : Nat}
    (χ : OneCell p q) (ψ : OneCell m p) (φ : OneCell n m) :
    TwoCell K (comp1 (comp1 χ ψ) φ) (comp1 χ (comp1 ψ φ)) :=
  fun i j u v => assocCellInv χ ψ φ i j v u

structure TwoIso (K : Type) [Field K] {n m : Nat} (φ ψ : OneCell n m) where
  toCell : TwoCell K φ ψ
  invCell : TwoCell K ψ φ
  to_inv : vcomp toCell invCell = vid ψ
  inv_to : vcomp invCell toCell = vid φ

structure TwoAdj (K : Type) [Field K] {n m : Nat}
    (f : OneCell n m) (g : OneCell m n) where
  unit : TwoCell K (id1 n) (comp1 g f)
  counit : TwoCell K (comp1 f g) (id1 m)
  left_zig :
    vcomp (leftUnitor f)
      (vcomp (hcomp counit (vid f))
        (vcomp (assocCellInv f g f)
          (vcomp (hcomp (vid f) unit) (rightUnitorInv f)))) = vid f
  right_zig :
    vcomp (rightUnitor g)
      (vcomp (hcomp (vid g) counit)
        (vcomp (assocCell g f g)
          (vcomp (hcomp unit (vid g)) (leftUnitorInv g)))) = vid g

/-! ### Fact 1 (Involution) and Fact 2 (Embedding of `Vect K`) -/

def op1 {n m : Nat} (φ : OneCell n m) : OneCell m n :=
  fun j i => φ i j

def op2 {K : Type} {n m : Nat} {φ ψ : OneCell n m}
    (α : TwoCell K φ ψ) : TwoCell K (op1 ψ) (op1 φ) :=
  fun j i a b => α i j b a

def vectEmbedObj : Nat := 1

def vectEmbed1 (d : Nat) : OneCell vectEmbedObj vectEmbedObj :=
  fun _ _ => d

/-! ### Monoidal Closed Structure (`⊠` and `[_, _]`) -/

def tensor1 {n₁ m₁ n₂ m₂ : Nat} (φ : OneCell n₁ m₁) (ψ : OneCell n₂ m₂) :
    OneCell (n₁ * n₂) (m₁ * m₂) :=
  fun i j =>
    let pi := finToPair i
    let pj := finToPair j
    φ pi.1 pj.1 * ψ pi.2 pj.2

def ihomLeft {n m : Nat} (φ : OneCell n m) (Ω : Nat) :
    OneCell (m * Ω) (n * Ω) :=
  tensor1 (op1 φ) (id1 Ω)

def phiStar {n m : Nat} (φ : OneCell n m) (Ω : Nat) :
    OneCell (n * Ω) (m * Ω) :=
  ihomLeft (op1 φ) Ω

def curry1 {a b c : Nat} (φ : OneCell (a * b) c) : OneCell a (b * c) :=
  fun bc x =>
    let p := finToPair bc
    φ p.2 (pairToFin x p.1)

def uncurry1 {a b c : Nat} (ψ : OneCell a (b * c)) : OneCell (a * b) c :=
  fun y ab =>
    let p := finToPair ab
    ψ (pairToFin p.2 y) p.1

def curry2 {K : Type} {a b c : Nat} {φ₁ φ₂ : OneCell (a * b) c}
    (α : TwoCell K φ₁ φ₂) : TwoCell K (curry1 φ₁) (curry1 φ₂) :=
  fun bc x u v =>
    let p := finToPair bc
    α p.2 (pairToFin x p.1) u v

def uncurry2 {K : Type} {a b c : Nat} {ψ₁ ψ₂ : OneCell a (b * c)}
    (β : TwoCell K ψ₁ ψ₂) : TwoCell K (uncurry1 ψ₁) (uncurry1 ψ₂) :=
  fun y ab u v =>
    let p := finToPair ab
    β (pairToFin p.2 y) p.1 u v

/-! ### Lunatic Objects in `2Vect K` -/

def IsLunaticObj (K : Type) [Field K] (Ω : Nat) : Prop :=
  (∀ (n m : Nat) (φ : OneCell n m),
      ∃ φ_shriek : OneCell (m * Ω) (n * Ω), Nonempty (TwoAdj K φ_shriek (phiStar φ Ω))) ∧
  ∃ (η : ∀ n : Nat, OneCell n (n * Ω))
    (μ : ∀ n : Nat, OneCell ((n * Ω) * Ω) (n * Ω)),
    (∀ (n m : Nat) (φ : OneCell n m),
      Nonempty (TwoIso K (comp1 (η m) φ) (comp1 (phiStar φ Ω) (η n)))) ∧
    (∀ n : Nat,
      Nonempty (TwoIso K (comp1 (μ n) (phiStar (η n) Ω)) (id1 (n * Ω)))) ∧
    (∀ n : Nat,
      Nonempty (TwoIso K (comp1 (μ n) (η (n * Ω))) (id1 (n * Ω)))) ∧
    (∀ n : Nat,
      Nonempty (TwoIso K (comp1 (μ n) (μ (n * Ω))) (comp1 (μ n) (phiStar (μ n) Ω)))) ∧
    (∀ n : Nat,
      Nonempty (TwoIso K (μ n) (ihomLeft (η n) Ω)))

/-! ### Main Theorem -/

theorem main : ∀ (K : Type) [Field K],
    (∀ (n m : Nat) (φ : OneCell n m), op1 (op1 φ) = φ) ∧
    (∀ (n m p : Nat) (ψ : OneCell m p) (φ : OneCell n m),
      op1 (comp1 ψ φ) = comp1 (op1 φ) (op1 ψ)) ∧
    (∀ (n m : Nat) (φ ψ : OneCell n m) (α : TwoCell K φ ψ), op2 (op2 α) = α) ∧
    (∀ (a b c : Nat),
      (∀ φ : OneCell (a * b) c, uncurry1 (curry1 φ) = φ) ∧
      (∀ ψ : OneCell a (b * c), curry1 (uncurry1 ψ) = ψ) ∧
      (∀ (φ : OneCell (a * b) c), curry2 (vid (K := K) φ) = vid (curry1 φ)) ∧
      (∀ (φ₁ φ₂ φ₃ : OneCell (a * b) c) (β : TwoCell K φ₂ φ₃) (α : TwoCell K φ₁ φ₂),
        curry2 (vcomp β α) = vcomp (curry2 β) (curry2 α)) ∧
      (∀ (φ₁ φ₂ : OneCell (a * b) c) (α : TwoCell K φ₁ φ₂),
        ∀ (y : Fin c) (ab : Fin (a * b))
          (u : Fin (uncurry1 (curry1 φ₂) y ab)) (v : Fin (uncurry1 (curry1 φ₁) y ab)),
          ∃ (u' : Fin (φ₂ y ab)) (v' : Fin (φ₁ y ab)),
            u'.val = u.val ∧ v'.val = v.val ∧
            uncurry2 (curry2 α) y ab u v = α y ab u' v')) ∧
    (∀ (n m Ω : Nat) (φ : OneCell n m),
      ∃ φ_shriek : OneCell (m * Ω) (n * Ω), Nonempty (TwoAdj K φ_shriek (phiStar φ Ω))) ∧
    (vectEmbed1 1 = id1 vectEmbedObj) ∧
    (IsLunaticObj K vectEmbedObj) ∧
    (∀ Ω : Nat, IsLunaticObj K Ω ↔ Ω = 0 ∨ Ω = vectEmbedObj) ∧
    (∀ Ω : Nat, Ω ≠ 0 → IsLunaticObj K Ω → Ω = vectEmbedObj) := by
  sorry

end OMA.S_mo_303583
