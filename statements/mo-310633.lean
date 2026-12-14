import Mathlib.Algebra.Group.Defs

namespace OMA.S_mo_310633

/-!
# Cell Structure on B𝔾 and the Bar Resolution of 𝔾

We formalize the precise relationship between the CW-cell structure on the classifying
space `B𝔾 = |N𝔾|` of a group or strict 2-group `𝔾` (via its simplicial / Duskin nerve)
and the bar resolution of `𝔾`:

1. **Formal `ℤ`-chains (`Chain`, `ChainEquiv`)**: Formal `ℤ`-linear combinations
   `List (Int × α)` on any type `α` with `[DecidableEq α]`, compared by coefficient
   equality `ChainEquiv` at every basis element `x : α` (representing `ℤ[α]`).
2. **Unnormalized & normalized bar resolutions (`B_*(G)`, `B̄_*(G)`)**: For any group `G`
   with `[DecidableEq G]`, we define the bar resolution `B_*(G)` and normalized bar
   resolution `B̄_*(G)` in all degrees `n : Nat`, with left `G`-action, augmentation `ε`,
   bar differentials `∂`, and explicit contracting homotopies `s`.
3. **Cellular chain complex of `BG` (`C_*^cell(BG)`)**: Non-degenerate `n`-simplices
   `(G \ {1})^n` form the `n`-cells of `BG` (one `0`-cell, `1`-cells = `G \ {1}`, etc.).
   Taking `G`-coinvariants `ℤ ⊗_{ℤ[G]} B̄_*(G)` yields a canonical chain isomorphism with
   `C_*^cell(BG)` in every degree `n : Nat`.
4. **Strict 2-groups (`Strict2Group`) & Duskin nerve cell complex `C_*^cell(B𝔾)`**:
   Modeling a strict 2-group `𝔾` as a crossed module `(G, H, ∂, ▷)` (covering both
   ordinary groups `H = 1` and 2-group extensions `1 → BG₂ → 𝔾 → G₁ → 1` with fiber
   sequence `B²G₂ → B𝔾 → BG₁`), we construct the Duskin nerve `N𝔾` and cellular chain
   complex `C_*^cell(B𝔾)` through degree `3`, prove all simplicial face identities and
   `∂ ∘ ∂ = 0`, establish the canonical chain isomorphism with the normalized bar complex
   when `H = 1`, and construct the chain maps of the fiber sequence `B²G₂ → B𝔾 → BG₁`.
-/

/-- Constructive decidable equality on `Fin n → α`. -/
def decEqFinFun {α : Type} [DecidableEq α] : ∀ {n : Nat}, DecidableEq (Fin n → α)
  | 0, _, _ => isTrue (funext (fun i => Fin.elim0 i))
  | n + 1, f, g =>
    match decEq (f 0) (g 0),
          decEqFinFun (fun i : Fin n => f i.succ) (fun i : Fin n => g i.succ) with
    | isTrue h0, isTrue htail =>
      isTrue (funext (fun i => Fin.cases h0 (fun j => congrFun htail j) i))
    | isFalse h0, _ => isFalse (fun h => h0 (congrFun h 0))
    | _, isFalse htail => isFalse (fun h => htail (funext (fun j => congrFun h j.succ)))

instance instDecEqFinFun {α : Type} [DecidableEq α] {n : Nat} : DecidableEq (Fin n → α) :=
  decEqFinFun

/-- Formal `ℤ`-linear combination of basis elements of `α` (representing `ℤ[α]`). -/
abbrev Chain (α : Type) : Type := List (Int × α)

/-- Coefficient of a basis element `x : α` in a formal `ℤ`-linear combination. -/
def evalCoeff {α : Type} [DecidableEq α] : Chain α → α → Int
  | [], _ => 0
  | (k, a) :: rest, x => (if x = a then k else 0) + evalCoeff rest x

/-- Equality in `ℤ[α]`: two formal `ℤ`-linear combinations have equal coefficients everywhere. -/
def ChainEquiv {α : Type} [DecidableEq α] (c₁ c₂ : Chain α) : Prop :=
  ∀ x : α, evalCoeff c₁ x = evalCoeff c₂ x

/-- Linear extension `ℤ[α] → ℤ[β]` on formal `ℤ`-linear combinations. -/
def liftChain {α β : Type} (F : α → Chain β) : Chain α → Chain β
  | [] => []
  | (k, a) :: rest => (F a).map (fun p => (k * p.1, p.2)) ++ liftChain F rest

/-- Injectivity modulo `ChainEquiv` (i.e., injectivity on `ℤ[α] → ℤ[β]`). -/
def InjectiveMod {α β : Type} [DecidableEq α] [DecidableEq β] (f : Chain α → Chain β) : Prop :=
  ∀ x₁ x₂ : Chain α, ChainEquiv (f x₁) (f x₂) → ChainEquiv x₁ x₂

/-- Surjectivity modulo `ChainEquiv` (i.e., surjectivity on `ℤ[α] → ℤ[β]`). -/
def SurjectiveMod {α β : Type} [DecidableEq β] (f : Chain α → Chain β) : Prop :=
  ∀ y : Chain β, ∃ x : Chain α, ChainEquiv (f x) y

/-- Sign `(-1)^k : Int`. -/
def signInt (k : Nat) : Int :=
  if k % 2 = 0 then 1 else -1

/-! ### Part 1 & 2: Unnormalized Bar Resolution, Normalized Bar Resolution, and `C_*^cell(BG)` -/

/-- Basis element `g [g_1 | ... | g_n]` of the unnormalized bar resolution `B_n(G)`. -/
abbrev BarElem (G : Type) (n : Nat) : Type := G × (Fin n → G)

/-- Non-degenerate `n`-simplex `[g_1 | ... | g_n]` (`g_i ≠ 1`), i.e., an `n`-cell of `BG`. -/
abbrev CellBG (G : Type) [Group G] (n : Nat) : Type := { f : Fin n → G // ∀ i : Fin n, f i ≠ 1 }

/-- Basis element `g [g_1 | ... | g_n]` (`g_i ≠ 1`) of the normalized bar resolution `B̄_n(G)`. -/
abbrev NBarElem (G : Type) [Group G] (n : Nat) : Type := G × CellBG G n

/-- Merge entries `j` and `j + 1` of `f : Fin (n + 1) → G` by multiplying `f j * f (j + 1)`. -/
def mergeTuple {G : Type} [Group G] {n : Nat} (j : Fin n) (f : Fin (n + 1) → G) : Fin n → G :=
  fun i =>
    if i.val < j.val then f ⟨i.val, by omega⟩
    else if i.val = j.val then f ⟨j.val, by omega⟩ * f ⟨j.val + 1, by omega⟩
    else f ⟨i.val + 1, by omega⟩

/-- Face map `d_k : BarElem G (n + 1) → BarElem G n` for `0 ≤ k ≤ n + 1`. -/
def barFace {G : Type} [Group G] {n : Nat} (k : Fin (n + 2)) (e : BarElem G (n + 1)) : BarElem G n :=
  if _ : k.val = 0 then
    (e.1 * e.2 0, fun i => e.2 i.succ)
  else if _ : k.val = n + 1 then
    (e.1, fun i => e.2 ⟨i.val, by omega⟩)
  else
    (e.1, mergeTuple ⟨k.val - 1, by omega⟩ e.2)

/-- Raw bar differential on a basis element `e : BarElem G (n + 1)`. -/
def barDiffRaw {G : Type} [Group G] {n : Nat} (e : BarElem G (n + 1)) : Chain (BarElem G n) :=
  (List.finRange (n + 2)).map (fun k => (signInt k.val, barFace k e))

/-- Bar differential `∂_{n+1} : B_{n+1}(G) → B_n(G)`. -/
def barDiff {G : Type} [Group G] (n : Nat) :
    Chain (BarElem G (n + 1)) → Chain (BarElem G n) :=
  liftChain barDiffRaw

/-- Augmentation `ε : B_0(G) → ℤ` (represented as `Chain Unit`). -/
def barAug {G : Type} : Chain (BarElem G 0) → Chain Unit :=
  liftChain (fun _ => [(1, ())])

/-- Augmentation section `η : ℤ → B_0(G)` sending `1 ↦ 1[]`. -/
def barAugSec {G : Type} [Group G] : Chain Unit → Chain (BarElem G 0) :=
  liftChain (fun _ => [(1, (1, fun i => Fin.elim0 i))])

/-- Prepend `g : G` to `f : Fin n → G`. -/
def consTuple {G : Type} {n : Nat} (g : G) (f : Fin n → G) : Fin (n + 1) → G :=
  fun i => if _ : i.val = 0 then g else f ⟨i.val - 1, by omega⟩

/-- Contracting homotopy `s_n : B_n(G) → B_{n+1}(G)` sending `g[f] ↦ 1[g | f]`. -/
def barHomotopy {G : Type} [Group G] (n : Nat) :
    Chain (BarElem G n) → Chain (BarElem G (n + 1)) :=
  liftChain (fun e => [(1, (1, consTuple e.1 e.2))])

/-- Constructive decidability of `∀ i : Fin n, f i ≠ 1`. -/
def decAllNeOne {G : Type} [Group G] [DecidableEq G] :
    ∀ {n : Nat} (f : Fin n → G), Decidable (∀ i : Fin n, f i ≠ 1)
  | 0, _ => isTrue (fun i => Fin.elim0 i)
  | n + 1, f =>
    match decEq (f 0) 1, decAllNeOne (fun i : Fin n => f i.succ) with
    | isFalse h0, isTrue htail =>
      isTrue (fun i => Fin.cases h0 htail i)
    | isTrue h0, _ => isFalse (fun h => h 0 h0)
    | _, isFalse htail => isFalse (fun h => htail (fun i => h i.succ))

/-- Raw projection from `BarElem G n` to `NBarElem G n` (killing degenerate simplices). -/
def normProjRaw {G : Type} [Group G] [DecidableEq G] {n : Nat} (e : BarElem G n) :
    Chain (NBarElem G n) :=
  match decAllNeOne e.2 with
  | isTrue h => [(1, (e.1, ⟨e.2, h⟩))]
  | isFalse _ => []

/-- Normalized bar projection `B_n(G) → B̄_n(G)`. -/
def normProj {G : Type} [Group G] [DecidableEq G] (n : Nat) :
    Chain (BarElem G n) → Chain (NBarElem G n) :=
  liftChain normProjRaw

/-- Normalized bar differential `∂̄_{n+1} : B̄_{n+1}(G) → B̄_n(G)`. -/
def nbarDiff {G : Type} [Group G] [DecidableEq G] (n : Nat) :
    Chain (NBarElem G (n + 1)) → Chain (NBarElem G n) :=
  liftChain (fun e => liftChain normProjRaw (barDiffRaw (e.1, e.2.1)))

/-- Normalized augmentation `ε̄ : B̄_0(G) → ℤ`. -/
def nbarAug {G : Type} [Group G] : Chain (NBarElem G 0) → Chain Unit :=
  liftChain (fun _ => [(1, ())])

/-- Normalized augmentation section `η̄ : ℤ → B̄_0(G)`. -/
def nbarAugSec {G : Type} [Group G] : Chain Unit → Chain (NBarElem G 0) :=
  liftChain (fun _ => [(1, (1, ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩))])

/-- Normalized contracting homotopy `s̄_n : B̄_n(G) → B̄_{n+1}(G)`. -/
def nbarHomotopy {G : Type} [Group G] [DecidableEq G] (n : Nat) :
    Chain (NBarElem G n) → Chain (NBarElem G (n + 1)) :=
  liftChain (fun e => normProjRaw (1, consTuple e.1 e.2.1))

/-- Left `G`-action on `B̄_n(G)` by `h · (g, c) = (h * g, c)`. -/
def nbarAct {G : Type} [Group G] (n : Nat) (h : G) :
    Chain (NBarElem G n) → Chain (NBarElem G n) :=
  liftChain (fun e => [(1, (h * e.1, e.2))])

/-- Raw projection from `Fin n → G` to non-degenerate `n`-cells of `BG`. -/
def cellBGProjRaw {G : Type} [Group G] [DecidableEq G] {n : Nat} (f : Fin n → G) :
    Chain (CellBG G n) :=
  match decAllNeOne f with
  | isTrue h => [(1, ⟨f, h⟩)]
  | isFalse _ => []

/-- Face map `d_k : (Fin (n + 1) → G) → (Fin n → G)` on the nerve `NG` of `G`. -/
def nerveFace {G : Type} [Group G] {n : Nat} (k : Fin (n + 2)) (f : Fin (n + 1) → G) : Fin n → G :=
  if _ : k.val = 0 then fun i => f i.succ
  else if _ : k.val = n + 1 then fun i => f ⟨i.val, by omega⟩
  else mergeTuple ⟨k.val - 1, by omega⟩ f

/-- Cellular boundary map `∂^{cell}_{n+1} : C_{n+1}^cell(BG) → C_n^cell(BG)`. -/
def cellBGDiff {G : Type} [Group G] [DecidableEq G] (n : Nat) :
    Chain (CellBG G (n + 1)) → Chain (CellBG G n) :=
  liftChain (fun c =>
    liftChain cellBGProjRaw ((List.finRange (n + 2)).map (fun k => (signInt k.val, nerveFace k c.1))))

/-- `G`-coinvariants map `B̄_n(G) → C_n^cell(BG)` sending `g[c] ↦ [c]`. -/
def coinvMap {G : Type} [Group G] (n : Nat) :
    Chain (NBarElem G n) → Chain (CellBG G n) :=
  liftChain (fun e => [(1, e.2)])

/-- Canonical section `C_n^cell(BG) → B̄_n(G)` sending `[c] ↦ 1[c]`. -/
def coinvSec {G : Type} [Group G] (n : Nat) :
    Chain (CellBG G n) → Chain (NBarElem G n) :=
  liftChain (fun c => [(1, (1, c))])

/-! ### Part 3 & 4: Strict 2-Group `𝔾` (Crossed Module), Duskin Nerve `N𝔾`, and `B²G₂ → B𝔾 → BG₁` -/

/-- A strict 2-group `𝔾`, presented equivalently as a crossed module `(G, H, bdry, act)`. -/
structure Strict2Group where
  G : Type
  H : Type
  [instGroupG : Group G]
  [instGroupH : Group H]
  [instDecG : DecidableEq G]
  [instDecH : DecidableEq H]
  bdry : H → G
  act : G → H → H
  bdry_one : bdry 1 = 1
  bdry_mul : ∀ h₁ h₂ : H, bdry (h₁ * h₂) = bdry h₁ * bdry h₂
  act_one : ∀ h : H, act 1 h = h
  act_mul_left : ∀ g₁ g₂ : G, ∀ h : H, act (g₁ * g₂) h = act g₁ (act g₂ h)
  act_mul_right : ∀ g : G, ∀ h₁ h₂ : H, act g (h₁ * h₂) = act g h₁ * act g h₂
  equivar : ∀ g : G, ∀ h : H, bdry (act g h) = g * bdry h * g⁻¹
  peiffer : ∀ h₁ h₂ : H, act (bdry h₁) h₂ = h₁ * h₂ * h₁⁻¹

instance instStrict2GroupG (𝔾 : Strict2Group) : Group 𝔾.G := 𝔾.instGroupG
instance instStrict2GroupH (𝔾 : Strict2Group) : Group 𝔾.H := 𝔾.instGroupH
instance instStrict2DecG (𝔾 : Strict2Group) : DecidableEq 𝔾.G := 𝔾.instDecG
instance instStrict2DecH (𝔾 : Strict2Group) : DecidableEq 𝔾.H := 𝔾.instDecH

/-- Viewing an ordinary group `G` as a strict 2-group with trivial `2`-morphisms (`H = Unit`). -/
def Strict2Group.ofGroup (G : Type) [Group G] [DecidableEq G] : Strict2Group where
  G := G
  H := Unit
  instGroupG := inferInstance
  instGroupH :=
    { mul := fun _ _ => ()
      one := ()
      inv := fun _ => ()
      mul_assoc := fun _ _ _ => rfl
      one_mul := fun _ => rfl
      mul_one := fun _ => rfl
      inv_mul_cancel := fun _ => rfl }
  instDecG := inferInstance
  instDecH := inferInstance
  bdry := fun _ => 1
  act := fun _ _ => ()
  bdry_one := rfl
  bdry_mul := fun _ _ => (mul_one (1 : G)).symm
  act_one := fun _ => rfl
  act_mul_left := fun _ _ _ => rfl
  act_mul_right := fun _ _ _ => rfl
  equivar := fun g _ => by rw [mul_one, mul_inv_cancel]
  peiffer := fun _ _ => rfl

/-- A 2-group extension `1 → BG₂ → 𝔾 → G₁ → 1` (`∂ = 1`, abelian `G₂` with `G₁`-action). -/
def Strict2Group.ofExtension (G₁ G₂ : Type) [Group G₁] [CommGroup G₂]
    [DecidableEq G₁] [DecidableEq G₂]
    (act : G₁ → G₂ → G₂)
    (act_one : ∀ h, act 1 h = h)
    (act_mul_left : ∀ g₁ g₂ h, act (g₁ * g₂) h = act g₁ (act g₂ h))
    (act_mul_right : ∀ g h₁ h₂, act g (h₁ * h₂) = act g h₁ * act g h₂) : Strict2Group where
  G := G₁
  H := G₂
  instGroupG := inferInstance
  instGroupH := inferInstance
  instDecG := inferInstance
  instDecH := inferInstance
  bdry := fun _ => 1
  act := act
  bdry_one := rfl
  bdry_mul := fun _ _ => (mul_one (1 : G₁)).symm
  act_one := act_one
  act_mul_left := act_mul_left
  act_mul_right := act_mul_right
  equivar := fun g _ => by rw [mul_one, mul_inv_cancel]
  peiffer := fun h₁ h₂ => by rw [act_one, mul_comm h₁ h₂, mul_inv_cancel_right]

/-- `2`-simplices of the Duskin nerve `N𝔾`: triples `(g₁, g₂, h)` with `g₀₂ = ∂(h) g₁ g₂`. -/
abbrev Duskin2 (𝔾 : Strict2Group) : Type := 𝔾.G × 𝔾.G × 𝔾.H

/-- `3`-simplices of the Duskin nerve `N𝔾`: `(g₁, g₂, g₃, h₀₁₂, h₁₂₃, h₀₂₃)`. -/
abbrev Duskin3 (𝔾 : Strict2Group) : Type := 𝔾.G × 𝔾.G × 𝔾.G × 𝔾.H × 𝔾.H × 𝔾.H

/-- Face maps `d_0, d_1, d_2 : (N𝔾)_2 → (N𝔾)_1`. -/
def duskinFace2 (𝔾 : Strict2Group) (k : Fin 3) (t : Duskin2 𝔾) : 𝔾.G :=
  match k.val with
  | 0 => t.2.1
  | 1 => 𝔾.bdry t.2.2 * t.1 * t.2.1
  | _ => t.1

/-- Face maps `d_0, d_1, d_2, d_3 : (N𝔾)_3 → (N𝔾)_2`. -/
def duskinFace3 (𝔾 : Strict2Group) (k : Fin 4) (t : Duskin3 𝔾) : Duskin2 𝔾 :=
  let (g₁, g₂, g₃, h₀₁₂, h₁₂₃, h₀₂₃) := t
  match k.val with
  | 0 => (g₂, g₃, h₁₂₃)
  | 1 => (𝔾.bdry h₀₁₂ * g₁ * g₂, g₃, h₀₂₃)
  | 2 => (g₁, 𝔾.bdry h₁₂₃ * g₂ * g₃, h₀₂₃ * h₀₁₂ * (𝔾.act g₁ h₁₂₃)⁻¹)
  | _ => (g₁, g₂, h₀₁₂)

/-- Non-degenerate `1`-cells of `B𝔾` (`g ≠ 1`). -/
abbrev DuskinCell1 (𝔾 : Strict2Group) : Type := { g : 𝔾.G // g ≠ 1 }

/-- Non-degenerate `2`-cells of `B𝔾` (not in the image of `s_0` or `s_1`). -/
abbrev DuskinCell2 (𝔾 : Strict2Group) : Type :=
  { t : Duskin2 𝔾 // ¬(t.1 = 1 ∧ t.2.2 = 1) ∧ ¬(t.2.1 = 1 ∧ t.2.2 = 1) }

/-- Non-degenerate `3`-cells of `B𝔾` (not in the image of `s_0`, `s_1`, or `s_2`). -/
instance instDecEqDuskin3 (𝔾 : Strict2Group) : DecidableEq (Duskin3 𝔾) :=
  @instDecidableEqProd _ _ 𝔾.instDecG
    (@instDecidableEqProd _ _ 𝔾.instDecG
      (@instDecidableEqProd _ _ 𝔾.instDecG
        (@instDecidableEqProd _ _ 𝔾.instDecH
          (@instDecidableEqProd _ _ 𝔾.instDecH 𝔾.instDecH))))

abbrev DuskinCell3 (𝔾 : Strict2Group) : Type :=
  { t : Duskin3 𝔾 //
      ¬(t.1 = 1 ∧ t.2.2.2.1 = 1 ∧ t.2.2.2.2.1 = t.2.2.2.2.2) ∧
      ¬(t.2.1 = 1 ∧ t.2.2.2.1 = 1 ∧ t.2.2.2.2.1 = 1) ∧
      ¬(t.2.2.1 = 1 ∧ t.2.2.2.2.1 = 1 ∧ t.2.2.2.2.2 = 1) }

/-- Raw projection from `𝔾.G` to `DuskinCell1 𝔾`. -/
def duskinProj1Raw (𝔾 : Strict2Group) (g : 𝔾.G) : Chain (DuskinCell1 𝔾) :=
  if h : g ≠ 1 then [(1, ⟨g, h⟩)] else []

/-- Raw projection from `Duskin2 𝔾` to `DuskinCell2 𝔾`. -/
def duskinProj2Raw (𝔾 : Strict2Group) (t : Duskin2 𝔾) : Chain (DuskinCell2 𝔾) :=
  if h : ¬(t.1 = 1 ∧ t.2.2 = 1) ∧ ¬(t.2.1 = 1 ∧ t.2.2 = 1) then [(1, ⟨t, h⟩)] else []

/-- Cellular boundary `∂_1 : C_1^cell(B𝔾) → C_0^cell(B𝔾)` (always zero since `B𝔾` has one `0`-cell). -/
def duskinDiff1 (𝔾 : Strict2Group) : Chain (DuskinCell1 𝔾) → Chain Unit :=
  liftChain (fun _ => [(1, ()), (-1, ())])

/-- Cellular boundary `∂_2 : C_2^cell(B𝔾) → C_1^cell(B𝔾)`. -/
def duskinDiff2 (𝔾 : Strict2Group) : Chain (DuskinCell2 𝔾) → Chain (DuskinCell1 𝔾) :=
  liftChain (fun c =>
    liftChain (duskinProj1Raw 𝔾)
      ((List.finRange 3).map (fun k => (signInt k.val, duskinFace2 𝔾 k c.1))))

/-- Cellular boundary `∂_3 : C_3^cell(B𝔾) → C_2^cell(B𝔾)`. -/
def duskinDiff3 (𝔾 : Strict2Group) : Chain (DuskinCell3 𝔾) → Chain (DuskinCell2 𝔾) :=
  liftChain (fun c =>
    liftChain (duskinProj2Raw 𝔾)
      ((List.finRange 4).map (fun k => (signInt k.val, duskinFace3 𝔾 k c.1))))

/-- Degree-1 comparison `C_1^cell(B(ofGroup G)) → C_1^cell(BG)`. -/
def groupToBG1 (G : Type) [Group G] [DecidableEq G] :
    Chain (DuskinCell1 (Strict2Group.ofGroup G)) → Chain (CellBG G 1) :=
  liftChain (fun c => [(1, ⟨fun _ => c.1, fun _ => c.2⟩)])

/-- Degree-2 comparison `C_2^cell(B(ofGroup G)) → C_2^cell(BG)`. -/
def groupToBG2 (G : Type) [Group G] [DecidableEq G] :
    Chain (DuskinCell2 (Strict2Group.ofGroup G)) → Chain (CellBG G 2) :=
  liftChain (fun c =>
    [(1, ⟨fun i => if i.val = 0 then c.1.1 else c.1.2.1, fun i => by
      by_cases hi : i.val = 0
      · simp only [hi, ↓reduceIte]; intro h; exact c.2.1 ⟨h, rfl⟩
      · simp only [hi, ↓reduceIte]; intro h; exact c.2.2 ⟨h, rfl⟩⟩)])

/-- Degree-3 comparison `C_3^cell(B(ofGroup G)) → C_3^cell(BG)`. -/
def groupToBG3 (G : Type) [Group G] [DecidableEq G] :
    Chain (DuskinCell3 (Strict2Group.ofGroup G)) → Chain (CellBG G 3) :=
  liftChain (fun c =>
    [(1, ⟨fun i => if i.val = 0 then c.1.1 else if i.val = 1 then c.1.2.1 else c.1.2.2.1,
      fun i => by
        by_cases h0 : i.val = 0
        · simp only [h0, ↓reduceIte]; intro h; exact c.2.1 ⟨h, rfl, rfl⟩
        · by_cases h1 : i.val = 1
          · simp only [h1, ↓reduceIte]; intro h; exact c.2.2.1 ⟨h, rfl, rfl⟩
          · simp only [h0, h1, ↓reduceIte]; intro h; exact c.2.2.2 ⟨h, rfl, rfl⟩⟩)])

/-- `2`-cells of `B²G₂ = K(G₂, 2)`: nontrivial elements `h ∈ G₂ \ {1}`. -/
abbrev K2Cell2 (G₂ : Type) [CommGroup G₂] : Type := { h : G₂ // h ≠ 1 }

/-- `3`-cells of `B²G₂ = K(G₂, 2)`: pairs `(h₁, h₂) ∈ (G₂ \ {1})²`. -/
abbrev K2Cell3 (G₂ : Type) [CommGroup G₂] : Type := { p : G₂ × G₂ // p.1 ≠ 1 ∧ p.2 ≠ 1 }

/-- Cellular boundary `∂_3 : C_3^cell(B²G₂) → C_2^cell(B²G₂)` sending `(h₁, h₂) ↦ [h₁ h₂] - [h₂] - [h₁]`. -/
def k2Diff3 (G₂ : Type) [CommGroup G₂] [DecidableEq G₂] :
    Chain (K2Cell3 G₂) → Chain (K2Cell2 G₂) :=
  liftChain (fun c =>
    (if h : c.1.1 * c.1.2 ≠ 1 then [(1, ⟨c.1.1 * c.1.2, h⟩)] else []) ++
    [(-1, ⟨c.1.2, c.2.2⟩), (-1, ⟨c.1.1, c.2.1⟩)])

/-- Projection `p_2 : C_2^cell(B𝔾) → C_2^cell(BG₁)` for `1 → BG₂ → 𝔾 → G₁ → 1`. -/
def extProj2 (G₁ G₂ : Type) [Group G₁] [CommGroup G₂] [DecidableEq G₁] [DecidableEq G₂]
    (act : G₁ → G₂ → G₂) (h1 h2 h3) :
    Chain (DuskinCell2 (Strict2Group.ofExtension G₁ G₂ act h1 h2 h3)) → Chain (CellBG G₁ 2) :=
  liftChain (fun c => cellBGProjRaw (fun i : Fin 2 => if i.val = 0 then c.1.1 else c.1.2.1))

/-- Projection `p_3 : C_3^cell(B𝔾) → C_3^cell(BG₁)` for `1 → BG₂ → 𝔾 → G₁ → 1`. -/
def extProj3 (G₁ G₂ : Type) [Group G₁] [CommGroup G₂] [DecidableEq G₁] [DecidableEq G₂]
    (act : G₁ → G₂ → G₂) (h1 h2 h3) :
    Chain (DuskinCell3 (Strict2Group.ofExtension G₁ G₂ act h1 h2 h3)) → Chain (CellBG G₁ 3) :=
  liftChain (fun c =>
    cellBGProjRaw (fun i : Fin 3 =>
      if i.val = 0 then c.1.1 else if i.val = 1 then c.1.2.1 else c.1.2.2.1))

/-- Fiber inclusion `ι_2 : C_2^cell(B²G₂) → C_2^cell(B𝔾)` sending `h ↦ (1, 1, h)`. -/
def extIncl2 (G₁ G₂ : Type) [Group G₁] [CommGroup G₂] [DecidableEq G₁] [DecidableEq G₂]
    (act : G₁ → G₂ → G₂) (h1 h2 h3) :
    Chain (K2Cell2 G₂) → Chain (DuskinCell2 (Strict2Group.ofExtension G₁ G₂ act h1 h2 h3)) :=
  liftChain (fun c =>
    [(1, ⟨(1, 1, c.1), fun h => c.2 h.2, fun h => c.2 h.2⟩)])

/-- Fiber inclusion `ι_3 : C_3^cell(B²G₂) → C_3^cell(B𝔾)` sending `(h₁, h₂) ↦ (1, 1, 1, h₁, h₁ h₂, h₂)`. -/
def extIncl3 (G₁ G₂ : Type) [Group G₁] [CommGroup G₂] [DecidableEq G₁] [DecidableEq G₂]
    (act : G₁ → G₂ → G₂) (h1 h2 h3) :
    Chain (K2Cell3 G₂) → Chain (DuskinCell3 (Strict2Group.ofExtension G₁ G₂ act h1 h2 h3)) :=
  liftChain (fun c =>
    [(1, ⟨(1, 1, 1, c.1.1, c.1.1 * c.1.2, c.1.2),
      fun h => c.2.1 h.2.1, fun h => c.2.1 h.2.1, fun h => c.2.2 h.2.2⟩)])

/-- Main theorem characterizing the exact relation between the CW-cell structure on `B𝔾`
and the bar resolution of `𝔾` (both for an ordinary group `G` in all degrees `n : Nat`
and for a strict 2-group `𝔾` / extension `1 → BG₂ → 𝔾 → G₁ → 1` through degree `3`). -/
theorem main :
    -- (1) For any group `G`, the unnormalized and normalized bar resolutions `B_*(G)` and
    -- `B̄_*(G)` are exact chain complexes (with explicit contracting homotopies) resolving `ℤ`,
    -- and the projection `B_*(G) → B̄_*(G)` is a chain map.
    (∀ (G : Type) [Group G] [DecidableEq G],
      (∀ x : Chain (BarElem G 1), ChainEquiv (barAug (barDiff 0 x)) []) ∧
      (∀ n (x : Chain (BarElem G (n + 2))), ChainEquiv (barDiff n (barDiff (n + 1) x)) []) ∧
      (∀ x : Chain (BarElem G 0), ChainEquiv (barDiff 0 (barHomotopy 0 x) ++ barAugSec (barAug x)) x) ∧
      (∀ n (x : Chain (BarElem G (n + 1))), ChainEquiv (barDiff (n + 1) (barHomotopy (n + 1) x) ++
          barHomotopy n (barDiff n x)) x) ∧
      (∀ n (x : Chain (BarElem G (n + 1))), ChainEquiv (nbarDiff n (normProj (n + 1) x)) (normProj n (barDiff n x))) ∧
      (∀ x : Chain (NBarElem G 1), ChainEquiv (nbarAug (nbarDiff 0 x)) []) ∧
      (∀ n (x : Chain (NBarElem G (n + 2))), ChainEquiv (nbarDiff n (nbarDiff (n + 1) x)) []) ∧
      (∀ x : Chain (NBarElem G 0), ChainEquiv (nbarDiff 0 (nbarHomotopy 0 x) ++ nbarAugSec (nbarAug x)) x) ∧
      (∀ n (x : Chain (NBarElem G (n + 1))), ChainEquiv (nbarDiff (n + 1) (nbarHomotopy (n + 1) x) ++
          nbarHomotopy n (nbarDiff n x)) x)) ∧
    -- (2) Taking `G`-coinvariants of the normalized bar resolution `B̄_*(G)` gives a canonical
    -- chain isomorphism `ℤ ⊗_{ℤ[G]} B̄_*(G) ≅ C_*^cell(BG)` in every degree `n : Nat`.
    (∀ (G : Type) [Group G] [DecidableEq G],
      (∀ n (x : Chain (NBarElem G (n + 1))), ChainEquiv (cellBGDiff n (coinvMap (n + 1) x)) (coinvMap n (nbarDiff n x))) ∧
      (∀ n (y : Chain (CellBG G n)), ChainEquiv (coinvMap n (coinvSec n y)) y) ∧
      (∀ n (h : G) (x : Chain (NBarElem G n)), ChainEquiv (coinvMap n (nbarAct n h x)) (coinvMap n x)) ∧
      (∀ n (y : Chain (CellBG G (n + 2))), ChainEquiv (cellBGDiff n (cellBGDiff (n + 1) y)) [])) ∧
    -- (3) For any strict 2-group `𝔾`, the Duskin nerve `N𝔾` satisfies all simplicial face
    -- identities through degree `3` and its cellular chain complex `C_*^cell(B𝔾)` satisfies
    -- `∂_1 = 0`, `∂_1 ∘ ∂_2 = 0`, and `∂_2 ∘ ∂_3 = 0`.
    (∀ (𝔾 : Strict2Group),
      (∀ (t : Duskin3 𝔾),
        duskinFace2 𝔾 0 (duskinFace3 𝔾 1 t) = duskinFace2 𝔾 0 (duskinFace3 𝔾 0 t) ∧
        duskinFace2 𝔾 0 (duskinFace3 𝔾 2 t) = duskinFace2 𝔾 1 (duskinFace3 𝔾 0 t) ∧
        duskinFace2 𝔾 0 (duskinFace3 𝔾 3 t) = duskinFace2 𝔾 2 (duskinFace3 𝔾 0 t) ∧
        duskinFace2 𝔾 1 (duskinFace3 𝔾 2 t) = duskinFace2 𝔾 1 (duskinFace3 𝔾 1 t) ∧
        duskinFace2 𝔾 1 (duskinFace3 𝔾 3 t) = duskinFace2 𝔾 2 (duskinFace3 𝔾 1 t) ∧
        duskinFace2 𝔾 2 (duskinFace3 𝔾 3 t) = duskinFace2 𝔾 2 (duskinFace3 𝔾 2 t)) ∧
      (∀ x, ChainEquiv (duskinDiff1 𝔾 x) []) ∧
      (∀ x, ChainEquiv (duskinDiff1 𝔾 (duskinDiff2 𝔾 x)) []) ∧
      (∀ x, ChainEquiv (duskinDiff2 𝔾 (duskinDiff3 𝔾 x)) [])) ∧
    -- (4) Reduction & fiber sequence: when `H = 1`, `C_*^cell(B(ofGroup G))` is canonically
    -- chain-isomorphic to `C_*^cell(BG) ≅ ℤ ⊗_{ℤ[G]} B̄_*(G)` in degrees `1, 2, 3`; and for
    -- any 2-group extension `1 → BG₂ → 𝔾 → G₁ → 1`, the fiber sequence `B²G₂ → B𝔾 → BG₁`
    -- induces chain maps `ι_*`, `p_*` with `p_* ∘ ι_* = 0` in degrees `2, 3`.
    ((∀ (G : Type) [Group G] [DecidableEq G],
      (∀ x, ChainEquiv (groupToBG1 G (duskinDiff2 (Strict2Group.ofGroup G) x))
        (cellBGDiff 1 (groupToBG2 G x))) ∧
      (∀ x, ChainEquiv (groupToBG2 G (duskinDiff3 (Strict2Group.ofGroup G) x))
        (cellBGDiff 2 (groupToBG3 G x))) ∧
      (InjectiveMod (groupToBG1 G) ∧ SurjectiveMod (groupToBG1 G)) ∧
      (InjectiveMod (groupToBG2 G) ∧ SurjectiveMod (groupToBG2 G)) ∧
      (InjectiveMod (groupToBG3 G) ∧ SurjectiveMod (groupToBG3 G))) ∧
    (∀ (G₁ G₂ : Type) [Group G₁] [CommGroup G₂] [DecidableEq G₁] [DecidableEq G₂]
      (act : G₁ → G₂ → G₂) (h1 : ∀ h, act 1 h = h)
      (h2 : ∀ g₁ g₂ h, act (g₁ * g₂) h = act g₁ (act g₂ h))
      (h3 : ∀ g h₁ h₂, act g (h₁ * h₂) = act g h₁ * act g h₂),
      (∀ x, ChainEquiv (extProj2 G₁ G₂ act h1 h2 h3
          (duskinDiff3 (Strict2Group.ofExtension G₁ G₂ act h1 h2 h3) x))
        (cellBGDiff 2 (extProj3 G₁ G₂ act h1 h2 h3 x))) ∧
      (∀ x, ChainEquiv (duskinDiff2 (Strict2Group.ofExtension G₁ G₂ act h1 h2 h3)
          (extIncl2 G₁ G₂ act h1 h2 h3 x)) []) ∧
      (∀ x, ChainEquiv (duskinDiff3 (Strict2Group.ofExtension G₁ G₂ act h1 h2 h3)
          (extIncl3 G₁ G₂ act h1 h2 h3 x))
        (extIncl2 G₁ G₂ act h1 h2 h3 (k2Diff3 G₂ x))) ∧
      (∀ x, ChainEquiv (extProj2 G₁ G₂ act h1 h2 h3 (extIncl2 G₁ G₂ act h1 h2 h3 x)) []) ∧
      (∀ x, ChainEquiv (extProj3 G₁ G₂ act h1 h2 h3 (extIncl3 G₁ G₂ act h1 h2 h3 x)) []) ∧
      SurjectiveMod (extProj2 G₁ G₂ act h1 h2 h3) ∧
      SurjectiveMod (extProj3 G₁ G₂ act h1 h2 h3) ∧
      InjectiveMod (extIncl2 G₁ G₂ act h1 h2 h3) ∧
      InjectiveMod (extIncl3 G₁ G₂ act h1 h2 h3))) := by
  sorry

end OMA.S_mo_310633
