import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Field.Defs

namespace OMA.S_mo_435262

noncomputable section

/-- Bilinear bracket on `Fin n → K` determined by `ZMod p` structure constants. -/
def chevalleyBracket (p n : ℕ) (sc : Fin n → Fin n → Fin n → ZMod p)
    (K : Type*) [CommRing K] [Algebra (ZMod p) K]
    (x y : Fin n → K) : Fin n → K :=
  fun k => ∑ i : Fin n, ∑ j : Fin n, x i * y j * algebraMap (ZMod p) K (sc i j k)

/-- A bracket on `Fin n → K` satisfies the `K`-Lie algebra axioms (bilinearity,
alternating property `br x x = 0`, and Jacobi identity). -/
def IsLieBracket (K : Type*) [CommRing K] {n : ℕ}
    (br : (Fin n → K) → (Fin n → K) → (Fin n → K)) : Prop :=
  (∀ x₁ x₂ y, br (x₁ + x₂) y = br x₁ y + br x₂ y) ∧
  (∀ c : K, ∀ x y, br (c • x) y = c • br x y) ∧
  (∀ x y₁ y₂, br x (y₁ + y₂) = br x y₁ + br x y₂) ∧
  (∀ c : K, ∀ x y, br x (c • y) = c • br x y) ∧
  (∀ x, br x x = 0) ∧
  (∀ x y z, br x (br y z) + br y (br z x) + br z (br x y) = 0)

/-- A `K`-linear endomorphism of `(Fin n → K, br)` preserving the Lie bracket. -/
def IsLieEndo (K : Type*) [CommRing K] {n : ℕ}
    (br : (Fin n → K) → (Fin n → K) → (Fin n → K))
    (f : (Fin n → K) → (Fin n → K)) : Prop :=
  (∀ x y, f (x + y) = f x + f y) ∧
  (∀ c : K, ∀ x, f (c • x) = c • f x) ∧
  (∀ x y, f (br x y) = br (f x) (f y))

/-- A `K`-Lie algebra automorphism of `(Fin n → K, br)`. -/
def IsLieAut (K : Type*) [CommRing K] {n : ℕ}
    (br : (Fin n → K) → (Fin n → K) → (Fin n → K))
    (f : (Fin n → K) → (Fin n → K)) : Prop :=
  IsLieEndo K br f ∧ Function.Bijective f

/-- An ideal `I` inside a Lie subalgebra `S ⊆ Fin n → K`. -/
def IsSubIdeal (K : Type*) [CommRing K] {n : ℕ}
    (br : (Fin n → K) → (Fin n → K) → (Fin n → K))
    (S I : Set (Fin n → K)) : Prop :=
  I ⊆ S ∧
  (0 : Fin n → K) ∈ I ∧
  (∀ x ∈ I, ∀ y ∈ I, x + y ∈ I) ∧
  (∀ c : K, ∀ x ∈ I, c • x ∈ I) ∧
  (∀ x ∈ S, ∀ y ∈ I, br x y ∈ I)

/-- A Lie ideal of `(Fin n → K, br)`. -/
def IsLieIdeal (K : Type*) [CommRing K] {n : ℕ}
    (br : (Fin n → K) → (Fin n → K) → (Fin n → K))
    (I : Set (Fin n → K)) : Prop :=
  IsSubIdeal K br Set.univ I

/-! ### Type B₂ in characteristic 2 (dim 10 = 5 + 5) -/

/-- The 8 scaled roots of `B₂` in `ℤ²`: indices `0..3` are short (`‖r‖² = 4`),
indices `4..7` are long (`‖r‖² = 8`). -/
def b2Roots (i : Fin 8) (c : Fin 2) : ℤ :=
  match i.1, c.1 with
  | 0, 0 => 2  | 0, 1 => 0
  | 1, 0 => -2 | 1, 1 => 0
  | 2, 0 => 0  | 2, 1 => 2
  | 3, 0 => 0  | 3, 1 => -2
  | 4, 0 => 2  | 4, 1 => -2
  | 5, 0 => -2 | 5, 1 => 2
  | 6, 0 => 2  | 6, 1 => 2
  | 7, 0 => -2 | 7, 1 => -2
  | _, _ => 0

/-- Structure constants of the 10-dimensional Chevalley Lie algebra `b₂` over `ZMod 2`:
basis `0..3` short roots, `4..7` long roots, `8` long simple coroot `h₁`, `9` short simple coroot `h₂`. -/
def b2SC (i j k : Fin 10) : ZMod 2 :=
  if hi : i.1 < 8 then
    if hj : j.1 < 8 then
      if i = j then 0
      else
        let r := b2Roots ⟨i.1, hi⟩
        let s := b2Roots ⟨j.1, hj⟩
        if r + s = 0 then
          if i.1 < 4 then (if k.1 = 9 then 1 else 0)
          else if i.1 < 6 then (if k.1 = 8 then 1 else 0)
          else (if k.1 = 8 ∨ k.1 = 9 then 1 else 0)
        else
          if hk : k.1 < 8 then
            if r + s = b2Roots ⟨k.1, hk⟩ ∧ ¬ (i.1 < 4 ∧ j.1 < 4 ∧ 4 ≤ k.1) then 1 else 0
          else 0
    else
      if j.1 = 8 ∧ i.1 < 4 ∧ k = i then 1 else 0
  else if j.1 < 8 then
    if i.1 = 8 ∧ j.1 < 4 ∧ k = j then 1 else 0
  else 0

/-- Chevalley Lie bracket on `b₂(K)` (dim 10) over any `ZMod 2`-algebra `K`. -/
def bracketB2 (K : Type*) [CommRing K] [Algebra (ZMod 2) K] :
    (Fin 10 → K) → (Fin 10 → K) → (Fin 10 → K) :=
  chevalleyBracket 2 10 b2SC K

/-- Differential `dσ` of the Suzuki very special isogeny on `b₂(K)`:
maps long root vectors to short root vectors, `h₁ ↦ h₂`, and kills the 5-dim short-root ideal. -/
def dSigmaB2 (K : Type*) [CommRing K] (x : Fin 10 → K) : Fin 10 → K
  | ⟨0, _⟩ => x 6
  | ⟨1, _⟩ => x 7
  | ⟨2, _⟩ => x 4
  | ⟨3, _⟩ => x 5
  | ⟨9, _⟩ => x 8
  | _ => 0

/-- The 5-dimensional short-root ideal `I_S(B₂)` (spanned by the 4 short roots and `h₂`). -/
def shortIdealB2 (K : Type*) [CommRing K] : Set (Fin 10 → K) :=
  {x | x 4 = 0 ∧ x 5 = 0 ∧ x 6 = 0 ∧ x 7 = 0 ∧ x 8 = 0}

/-! ### Type G₂ in characteristic 3 (dim 14 = 7 + 7) -/

/-- Oriented structure constants (`i < j`) of the 14-dimensional Chevalley Lie algebra `g₂`
over `ZMod 3`: `0..5` short roots, `6..11` long roots, `12` short coroot `h₁`, `13` long coroot `h₂`. -/
def g2SCOriented (i j k : Fin 14) : ZMod 3 :=
  match i.1, j.1, k.1 with
  | 0, 1, 2 => 2 | 0, 3, 12 => 1 | 0, 5, 4 => 1 | 0, 6, 1 => 1 | 0, 10, 5 => 2
  | 0, 12, 0 => 1 | 0, 13, 0 => 1
  | 1, 4, 12 => 1 | 1, 5, 3 => 2 | 1, 9, 0 => 1 | 1, 11, 5 => 1
  | 1, 12, 1 => 1 | 1, 13, 1 => 2
  | 2, 3, 1 => 1 | 2, 4, 0 => 2 | 2, 5, 12 => 2 | 2, 10, 3 => 1 | 2, 11, 4 => 2
  | 2, 12, 2 => 2
  | 3, 4, 5 => 1 | 3, 7, 2 => 1 | 3, 9, 4 => 2 | 3, 12, 3 => 2 | 3, 13, 3 => 2
  | 4, 6, 3 => 2 | 4, 8, 2 => 2 | 4, 12, 4 => 2 | 4, 13, 4 => 1
  | 5, 7, 0 => 2 | 5, 8, 1 => 1 | 5, 12, 5 => 1
  | 6, 7, 8 => 1 | 6, 9, 13 => 1 | 6, 11, 10 => 2 | 6, 13, 6 => 1
  | 7, 10, 12 => 1 | 7, 10, 13 => 1 | 7, 11, 9 => 1 | 7, 13, 7 => 1
  | 8, 9, 7 => 2 | 8, 10, 6 => 1 | 8, 11, 12 => 1 | 8, 11, 13 => 2 | 8, 13, 8 => 2
  | 9, 10, 11 => 2 | 9, 13, 9 => 2
  | 10, 13, 10 => 2
  | 11, 13, 11 => 1
  | _, _, _ => 0

/-- Full skew-symmetric structure constants of `g₂` over `ZMod 3`. -/
def g2SC (i j k : Fin 14) : ZMod 3 :=
  if i.1 < j.1 then g2SCOriented i j k
  else if j.1 < i.1 then -g2SCOriented j i k
  else 0

/-- Chevalley Lie bracket on `g₂(L)` (dim 14) over any `ZMod 3`-algebra `L`. -/
def bracketG2 (L : Type*) [CommRing L] [Algebra (ZMod 3) L] :
    (Fin 14 → L) → (Fin 14 → L) → (Fin 14 → L) :=
  chevalleyBracket 3 14 g2SC L

/-- Differential `dσ` of the small Ree very special isogeny on `g₂(L)`:
maps long roots to short roots, `h₂ ↦ h₁`, and kills the 7-dim short-root ideal. -/
def dSigmaG2 (L : Type*) [CommRing L] (x : Fin 14 → L) : Fin 14 → L
  | ⟨0, _⟩ => x 6
  | ⟨1, _⟩ => x 7
  | ⟨2, _⟩ => -x 8
  | ⟨3, _⟩ => x 9
  | ⟨4, _⟩ => x 10
  | ⟨5, _⟩ => -x 11
  | ⟨12, _⟩ => x 13
  | _ => 0

/-- The 7-dimensional short-root ideal `I_S(G₂)` (spanned by the 6 short roots and `h₁`). -/
def shortIdealG2 (L : Type*) [CommRing L] : Set (Fin 14 → L) :=
  {x | ∀ i : Fin 14, 6 ≤ i.1 → i.1 ≠ 12 → x i = 0}

/-! ### Type F₄ in characteristic 2 (dim 52 = 26 + 26) -/

/-- Standard Euclidean dot product on `ℤ⁴`. -/
def dot4 (u v : Fin 4 → ℤ) : ℤ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3

/-- The 48 scaled roots of `F₄` in `ℤ⁴`:
indices `0..23` are the 24 short roots (`‖r‖² = 4`),
indices `24..47` are the 24 long roots (`‖r‖² = 8`). -/
def f4Roots (i : Fin 48) (c : Fin 4) : ℤ :=
  if i.1 < 8 then
    let ax := i.1 / 2
    let sg : ℤ := if i.1 % 2 = 0 then 2 else -2
    if c.1 = ax then sg else 0
  else if i.1 < 24 then
    let m := i.1 - 8
    match c.1 with
    | 0 => if m % 2 = 0 then 1 else -1
    | 1 => if (m / 2) % 2 = 0 then 1 else -1
    | 2 => if (m / 4) % 2 = 0 then 1 else -1
    | _ => if (m / 8) % 2 = 0 then 1 else -1
  else
    let m := i.1 - 24
    let pair := m / 4
    let sg := m % 4
    let a : ℕ := if pair < 3 then 0 else if pair < 5 then 1 else 2
    let b : ℕ := if pair = 0 then 1 else if pair = 1 then 2 else if pair = 2 then 3
                 else if pair = 3 then 2 else 3
    let sa : ℤ := if sg % 2 = 0 then 2 else -2
    let sb : ℤ := if sg / 2 = 0 then 2 else -2
    if c.1 = a then sa else if c.1 = b then sb else 0

/-- Simple roots of `F₄` (scaled): `α₀, α₁` long, `α₂, α₃` short. -/
def f4Simple (i c : Fin 4) : ℤ :=
  match i.1, c.1 with
  | 0, 1 => 2  | 0, 2 => -2
  | 1, 2 => 2  | 1, 3 => -2
  | 2, 3 => 2
  | 3, 0 => 1  | 3, 1 => -1 | 3, 2 => -1 | 3, 3 => -1
  | _, _ => 0

/-- Simple-coroot coordinates of `r^∨ = 2r / ‖r‖²` reduced mod 2. -/
def f4CorootMod2 (r : Fin 4 → ℤ) (c : Fin 4) : ZMod 2 :=
  let d := dot4 r r
  let x0 := (4 * r 0) / d
  let x1 := (4 * r 1) / d
  let x2 := (4 * r 2) / d
  let x3 := (4 * r 3) / d
  let c3 := x0
  let c0 := x1 + c3
  let c1 := x2 + c0 + c3
  let c2 := (x3 + c1 + c3) / 2
  match c.1 with
  | 0 => (c0 : ZMod 2)
  | 1 => (c1 : ZMod 2)
  | 2 => (c2 : ZMod 2)
  | _ => (c3 : ZMod 2)

/-- Structure constants of the 52-dimensional Chevalley Lie algebra `f₄` over `ZMod 2`:
basis `0..23` short roots, `24..47` long roots, `48..49` long simple coroots, `50..51` short simple coroots. -/
def f4SC (i j k : Fin 52) : ZMod 2 :=
  if hi : i.1 < 48 then
    if hj : j.1 < 48 then
      if i = j then 0
      else
        let r := f4Roots ⟨i.1, hi⟩
        let s := f4Roots ⟨j.1, hj⟩
        if r + s = 0 then
          if hk : 48 ≤ k.1 then f4CorootMod2 r ⟨k.1 - 48, Nat.sub_lt_left_of_lt_add hk k.2⟩ else 0
        else
          if hk : k.1 < 48 then
            if r + s = f4Roots ⟨k.1, hk⟩ ∧ ¬ (i.1 < 24 ∧ j.1 < 24 ∧ 24 ≤ k.1) then 1 else 0
          else 0
    else
      if k = i then
        let r := f4Roots ⟨i.1, hi⟩
        let ak := f4Simple ⟨j.1 - 48, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj) j.2⟩
        ((2 * dot4 r ak / dot4 ak ak : ℤ) : ZMod 2)
      else 0
  else if hj : j.1 < 48 then
    if k = j then
      let r := f4Roots ⟨j.1, hj⟩
      let ak := f4Simple ⟨i.1 - 48, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) i.2⟩
      ((2 * dot4 r ak / dot4 ak ak : ℤ) : ZMod 2)
    else 0
  else 0

/-- Chevalley Lie bracket on `f₄(K)` (dim 52) over any `ZMod 2`-algebra `K`. -/
def bracketF4 (K : Type*) [CommRing K] [Algebra (ZMod 2) K] :
    (Fin 52 → K) → (Fin 52 → K) → (Fin 52 → K) :=
  chevalleyBracket 2 52 f4SC K

/-- Root-length-reversing Dynkin symmetry `π` on long roots of `F₄` (mapping long roots to short roots). -/
def f4PiLongToShort (r : Fin 4 → ℤ) (c : Fin 4) : ℤ :=
  match c.1 with
  | 0 => (r 0 + r 1) / 2
  | 1 => (r 0 - r 1) / 2
  | 2 => (r 2 + r 3) / 2
  | _ => (r 2 - r 3) / 2

/-- Differential `dσ` of the large Ree very special isogeny on `f₄(K)`:
maps each long root vector `e_r` to `e_{π(r)}`, swaps `h₀ ↦ h₃` and `h₁ ↦ h₂`,
and kills the 26-dim short-root ideal. -/
def dSigmaF4 (K : Type*) [CommRing K] (x : Fin 52 → K) (k : Fin 52) : K :=
  if hk : k.1 < 24 then
    ∑ j : Fin 48, if 24 ≤ j.1 ∧ f4PiLongToShort (f4Roots j) =
        f4Roots ⟨k.1, Nat.lt_trans hk (Nat.lt_add_of_pos_right (Nat.succ_pos 23))⟩ then
      x ⟨j.1, Nat.lt_trans j.2 (Nat.lt_add_of_pos_right (Nat.succ_pos 3))⟩
    else 0
  else if k.1 = 50 then x 49
  else if k.1 = 51 then x 48
  else 0

/-- The 26-dimensional short-root ideal `I_S(F₄)` (spanned by the 24 short roots and `h₂, h₃`). -/
def shortIdealF4 (K : Type*) [CommRing K] : Set (Fin 52 → K) :=
  {x | ∀ i : Fin 52, 24 ≤ i.1 → i.1 < 50 → x i = 0}

/-- Complete Lie-algebraic resolution of the Suzuki–Ree Lie algebra question (`mo-435262`):
Over every field `K` of characteristic 2 (in particular `𝔽_{2^{2m-1}}`) and every field `L`
of characteristic 3 (in particular `𝔽_{3^{2m-1}}`):
1. The differentials `dσ` of the Suzuki–Ree very special isogenies on `b₂(K)` (dim 10),
   `g₂(L)` (dim 14), and `f₄(K)` (dim 52) are nilpotent Lie algebra endomorphisms with `(dσ)² = 0`
   and `ker(dσ) = im(dσ) = I_S`, inducing half-dimensional quotients `g / I_S ≅ I_S` of exact
   dimensions 5, 7, and 26.
2. Unlike ordinary twisted groups of Lie type, any semilinear twist `x ↦ dσ(θ(x))` by a field
   automorphism `θ` has trivial fixed-point Lie subalgebra `{0}`.
3. For `B₂` (dim 5), `I_S(B₂)` is a non-abelian 2-step nilpotent Heisenberg Lie algebra (not simple).
   For `G₂` (dim 7) and `F₄` (dim 26), `I_S` is a non-abelian simple Lie algebra and the unique
   proper nonzero ideal of `g`, so every Lie algebra automorphism of `g` preserves `I_S` (hence no
   Lie algebra automorphism swaps long and short root spaces). -/
theorem main :
    (∀ (K : Type) [Field K] [Algebra (ZMod 2) K],
      IsLieBracket K (bracketB2 K) ∧
      IsLieEndo K (bracketB2 K) (dSigmaB2 K) ∧
      (∀ x, dSigmaB2 K (dSigmaB2 K x) = 0) ∧
      {x | dSigmaB2 K x = 0} = shortIdealB2 K ∧
      Set.range (dSigmaB2 K) = shortIdealB2 K ∧
      (∀ (θ : K ≃+* K) (x : Fin 10 → K), dSigmaB2 K (fun i => θ (x i)) = x → x = 0) ∧
      IsLieIdeal K (bracketB2 K) (shortIdealB2 K) ∧
      (∃ x ∈ shortIdealB2 K, ∃ y ∈ shortIdealB2 K, bracketB2 K x y ≠ 0) ∧
      (∀ x ∈ shortIdealB2 K, ∀ y ∈ shortIdealB2 K, ∀ z ∈ shortIdealB2 K,
        bracketB2 K x (bracketB2 K y z) = 0)) ∧
    (∀ (L : Type) [Field L] [Algebra (ZMod 3) L],
      IsLieBracket L (bracketG2 L) ∧
      IsLieEndo L (bracketG2 L) (dSigmaG2 L) ∧
      (∀ x, dSigmaG2 L (dSigmaG2 L x) = 0) ∧
      {x | dSigmaG2 L x = 0} = shortIdealG2 L ∧
      Set.range (dSigmaG2 L) = shortIdealG2 L ∧
      (∀ (θ : L ≃+* L) (x : Fin 14 → L), dSigmaG2 L (fun i => θ (x i)) = x → x = 0) ∧
      IsLieIdeal L (bracketG2 L) (shortIdealG2 L) ∧
      (∃ x ∈ shortIdealG2 L, ∃ y ∈ shortIdealG2 L, bracketG2 L x y ≠ 0) ∧
      (∀ J, IsSubIdeal L (bracketG2 L) (shortIdealG2 L) J → J = {0} ∨ J = shortIdealG2 L) ∧
      (∀ J, IsLieIdeal L (bracketG2 L) J → J = {0} ∨ J = shortIdealG2 L ∨ J = Set.univ) ∧
      (∀ φ, IsLieAut L (bracketG2 L) φ → ∀ x, x ∈ shortIdealG2 L ↔ φ x ∈ shortIdealG2 L)) ∧
    (∀ (K : Type) [Field K] [Algebra (ZMod 2) K],
      IsLieBracket K (bracketF4 K) ∧
      IsLieEndo K (bracketF4 K) (dSigmaF4 K) ∧
      (∀ x, dSigmaF4 K (dSigmaF4 K x) = 0) ∧
      {x | dSigmaF4 K x = 0} = shortIdealF4 K ∧
      Set.range (dSigmaF4 K) = shortIdealF4 K ∧
      (∀ (θ : K ≃+* K) (x : Fin 52 → K), dSigmaF4 K (fun i => θ (x i)) = x → x = 0) ∧
      IsLieIdeal K (bracketF4 K) (shortIdealF4 K) ∧
      (∃ x ∈ shortIdealF4 K, ∃ y ∈ shortIdealF4 K, bracketF4 K x y ≠ 0) ∧
      (∀ J, IsSubIdeal K (bracketF4 K) (shortIdealF4 K) J → J = {0} ∨ J = shortIdealF4 K) ∧
      (∀ J, IsLieIdeal K (bracketF4 K) J → J = {0} ∨ J = shortIdealF4 K ∨ J = Set.univ) ∧
      (∀ φ, IsLieAut K (bracketF4 K) φ → ∀ x, x ∈ shortIdealF4 K ↔ φ x ∈ shortIdealF4 K)) := by
  sorry

end

end OMA.S_mo_435262
