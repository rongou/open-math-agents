import Mathlib

/-!
# Classification of connected finite affine type A crystals

Source: https://mathoverflow.net/questions/398173
Credit: @yuka30240

The classification assertion is Conjecture 4.5 of Mark Shimozono's *Crystals for Dummies*.
Its Assumption 1.1 uses crystal bases of finite-dimensional integrable modules, not arbitrary
abstract or regular crystals. The color set contains the affine color 0.
-/

namespace OMA.S_mo_398173

open scoped BigOperators

structure CrystalGraph (n : ℕ) where
  Vertex : Type
  e : Fin n → Vertex → Option Vertex
  f : Fin n → Vertex → Option Vertex

/-- Connectedness after forgetting the orientations, but retaining the specified colors. -/
def Connected {n : ℕ} (B : CrystalGraph n) (S : Set (Fin n)) : Prop :=
  Nonempty B.Vertex ∧ ∀ x y : B.Vertex,
    Relation.ReflTransGen (fun u v =>
      ∃ i ∈ S, B.f i u = some v ∨ B.f i v = some u) x y

/-- The affine coroot coordinates of the weight are recovered from the colored
strings, so preserving the two partial operators preserves these coordinates. -/
def Isomorphic {n : ℕ} (B C : CrystalGraph n) : Prop :=
  ∃ g : B.Vertex ≃ C.Vertex, ∀ i b,
    (B.e i b).map g = C.e i (g b) ∧ (B.f i b).map g = C.f i (g b)

noncomputable def stringLength {V : Type} (g : V → Option V) (v : V) : ℕ :=
  sSup {k : ℕ | ((fun t : Option V => t.bind g)^[k]) (some v) ≠ none}

/-- The tensor convention is the one with `e` acting on the left at a tie. -/
noncomputable def tensor {n : ℕ} (B C : CrystalGraph n) : CrystalGraph n where
  Vertex := B.Vertex × C.Vertex
  e i x :=
    if stringLength (C.e i) x.2 ≤ stringLength (B.f i) x.1 then
      (B.e i x.1).map fun y => (y, x.2)
    else (C.e i x.2).map fun y => (x.1, y)
  f i x :=
    if stringLength (C.e i) x.2 < stringLength (B.f i) x.1 then
      (B.f i x.1).map fun y => (y, x.2)
    else (C.f i x.2).map fun y => (x.1, y)

/-- The empty tensor product accounts for the trivial one-vertex crystal. -/
def unitCrystal (n : ℕ) : CrystalGraph n := ⟨Unit, fun _ _ => none, fun _ _ => none⟩

noncomputable def tensorProduct {n : ℕ} (L : List (CrystalGraph n)) : CrystalGraph n :=
  L.foldr tensor (unitCrystal n)

abbrev Qq := RatFunc ℚ

noncomputable def q : Qq := RatFunc.X

/-- Specialization of a rational function regular at `q = 0`; the chosen denominator
must be nonzero at 0. This is the residue map from the crystal lattice's coefficient ring. -/
def Specializes (a : Qq) (r : ℚ) : Prop :=
  ∃ p t : Polynomial ℚ, t.eval 0 ≠ 0 ∧ a = RatFunc.mk p t ∧ p.eval 0 = r * t.eval 0

/-- The affine Cartan matrix: both neighbor contributions coincide for `A₁⁽¹⁾`. -/
def cartan {n : ℕ} (i j : Fin n) : ℤ :=
  if i = j then 2 else
    -((if i.val = (j.val + 1) % n then 1 else 0) +
      (if j.val = (i.val + 1) % n then 1 else 0))

noncomputable def qInt (a : ℤ) : Qq := (q ^ a - q ^ (-a)) / (q - q⁻¹)

noncomputable def dividedPower {d : ℕ} (T : Matrix (Fin d) (Fin d) Qq) (k : ℕ) :
    Matrix (Fin d) (Fin d) Qq :=
  (∏ j ∈ Finset.range k, qInt ((j : ℤ) + 1))⁻¹ • T ^ k

abbrev Operators (n d : ℕ) := Fin n → Matrix (Fin d) (Fin d) Qq
abbrev Weights (n d : ℕ) := Fin d → Fin n → ℤ

/-- The Drinfeld--Jimbo presentation on a basis of weight vectors. The generators `K_i`
act on a basis vector `b` by `q ^ wt b i`; their conjugation relations are encoded by
the weight shifts. The remaining conditions are the mixed commutators and quantum Serre
relations. Every `E_i` and `F_i` is nilpotent. -/
structure IntegrableModule {n d : ℕ} (wt : Weights n d) (E F : Operators n d) : Prop where
  raises : ∀ i a b, E i a b ≠ 0 → ∀ j, wt a j = wt b j + cartan j i
  lowers : ∀ i a b, F i a b ≠ 0 → ∀ j, wt a j = wt b j - cartan j i
  commutator : ∀ i j, E i * F j - F j * E i =
    if i = j then Matrix.diagonal (fun a => qInt (wt a i)) else 0
  serre : ∀ (T : Operators n d), (T = E ∨ T = F) → ∀ i j, i ≠ j →
    let m := (1 - cartan i j).toNat
    (∑ k ∈ Finset.range (m + 1),
      ((-1 : Qq) ^ k) • (dividedPower (T i) k * T j * dividedPower (T i) (m - k))) = 0
  nilpotent : ∀ i, (∃ k : ℕ, (E i) ^ k = 0) ∧ (∃ k : ℕ, (F i) ^ k = 0)

noncomputable def basisVector {d : ℕ} (b : Fin d) : Fin d → Qq :=
  fun a => if a = b then 1 else 0

def optionBasisVector {d : ℕ} (v : Option (Fin d)) : Fin d → ℚ :=
  fun a => if v = some a then 1 else 0

/-- In coordinates given by homogeneous lifts of the crystal basis, the lattice is
`A₀^d`, with `A₀` the rational functions regular at 0. Each basis column has its
`i`-string decomposition into divided powers on highest vectors `u k`. The modified
raising/lowering operators lower/raise the divided-power index. Requiring the
resulting columns to specialize gives both lattice stability and the arrows on
the residue basis. -/
def HasCrystalBasis {n : ℕ} (B : CrystalGraph n) : Prop :=
  ∃ (d : ℕ) (id : B.Vertex ≃ Fin d) (wt : Weights n d) (E F : Operators n d),
    IntegrableModule wt E F ∧
    (∀ i a b, B.e i b = some a ↔ B.f i a = some b) ∧
    ∀ i b, ∃ (N : ℕ) (u : ℕ → Fin d → Qq),
      (∀ k < N, (E i).mulVec (u k) = 0 ∧
        ∀ a, u k a ≠ 0 → (k : ℤ) ≤ wt a i ∧
          ∀ j, wt a j = wt (id b) j + (k : ℤ) * cartan j i) ∧
      (∑ k ∈ Finset.range N, (dividedPower (F i) k).mulVec (u k)) = basisVector (id b) ∧
      ∀ a,
        Specializes ((∑ k ∈ Finset.range N, if k = 0 then 0 else
          ((dividedPower (F i) (k - 1)).mulVec (u k)) a))
          (optionBasisVector ((B.e i b).map id) a) ∧
        Specializes ((∑ k ∈ Finset.range N,
          ((dividedPower (F i) (k + 1)).mulVec (u k)) a))
          (optionBasisVector ((B.f i b).map id) a)

abbrev Cell (r s : ℕ) := Fin r × Fin s
abbrev Filling (n r s : ℕ) := Cell r s → Fin n

def Semistandard {n r s : ℕ} (T : Filling n r s) : Prop :=
  (∀ i j k, j < k → T (i, j) ≤ T (i, k)) ∧
    ∀ i j k, i < j → T (i, k) < T (j, k)

instance {n r s : ℕ} (T : Filling n r s) : Decidable (Semistandard T) := by
  unfold Semistandard
  infer_instance

def packTableau {n r s : ℕ} (T : Filling n r s) :
    Option {U : Filling n r s // Semistandard U} :=
  if h : Semistandard T then some ⟨T, h⟩ else none

/-- Far Eastern reading: columns from right to left, each from top to bottom. -/
def readingCells (r s : ℕ) : List (Cell r s) :=
  (List.finRange s).reverse.flatMap fun j => (List.finRange r).map fun i => (i, j)

def signature {n r s : ℕ} (T : Filling n r s) (low : ℕ) :
    List (Cell r s) × List (Cell r s) :=
  (readingCells r s).foldl (fun (plus, minus) c =>
    if (T c).val = low then (c :: plus, minus)
    else if (T c).val = low + 1 then
      match plus with
      | [] => ([], c :: minus)
      | _ :: rest => (rest, minus)
    else (plus, minus)) ([], [])

def letter {n : ℕ} (j : ℕ) (fallback : Fin n) : Fin n :=
  if h : j < n then ⟨j, h⟩ else fallback

def classicalMove {n r s : ℕ} (raise : Bool) (low : ℕ) (T : Filling n r s) :
    Option (Filling n r s) :=
  let (plus, minus) := signature T low
  (if raise then minus.head? else plus.getLast?).map fun c x =>
    if x = c then letter (if raise then low else low + 1) (T x) else T x

/-- Bender--Knuth involution on the two consecutive letters `low, low+1`: keep
paired entries in a column and swap the counts of unpaired letters in each row. -/
def benderKnuth {n r s : ℕ} (low : ℕ) (T : Filling n r s) : Filling n r s :=
  let free := fun c : Cell r s =>
    let k := (T c).val
    (k = low ∨ k = low + 1) ∧
      ∀ i : Fin r, (T (i, c.2)).val ≠ (if k = low then low + 1 else low)
  fun c =>
    if free c then
      let rank := (List.finRange s).countP fun j => decide (j ≤ c.2 ∧ free (c.1, j))
      let upper := (List.finRange s).countP fun j =>
        decide (free (c.1, j) ∧ (T (c.1, j)).val = low + 1)
      letter (if rank ≤ upper then low else low + 1) (T c)
    else T c

def promote {n r s : ℕ} (inverse : Bool) (T : Filling n r s) : Filling n r s :=
  let lows := List.range (n - 1)
  (if inverse then lows else lows.reverse).foldl (fun U i => benderKnuth i U) T

/-- Rectangular semistandard tableaux with Schützenberger promotion, the type A
KR model of Shimozono (J. Algebraic Combin. 15 (2002), 151–187), also described
in arXiv:0806.3131, §1. Using zero-based letters, color 1 is the move for `0,1`. -/
def rectangle (n r s : ℕ) : CrystalGraph n :=
  let move := fun (raise : Bool) (i : Fin n) (T : Filling n r s) =>
    if i.val = 0 then ((classicalMove raise 0 (promote false T)).map (promote true))
    else classicalMove raise (i.val - 1) T
  ⟨{T : Filling n r s // Semistandard T},
    fun i T => (move true i T.val).bind packTableau,
    fun i T => (move false i T.val).bind packTableau⟩

theorem main :
    ∀ (n : ℕ), 1 < n → ∀ B : CrystalGraph n,
      HasCrystalBasis B → Connected B Set.univ →
      ∃ shapes : List (ℕ × ℕ),
        (∀ p ∈ shapes, 0 < p.1 ∧ p.1 < n ∧ 0 < p.2) ∧
        Isomorphic B (tensorProduct (shapes.map fun p => rectangle n p.1 p.2)) := by
  sorry

end OMA.S_mo_398173
