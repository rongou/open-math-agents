import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Representation Type of Categories of Complexes (`mo-328271`)

Formalization of the concrete representation-theoretic results answering MathOverflow 328271
(*When is the category of complexes of finite type?*):

For a field `K` and integers `m ≥ 1`, `n ≥ 2`, let `C_n(K[t]/(t^m))` be the category of
finite-dimensional complexes of length `n` over the truncated polynomial algebra `R = K[t]/(t^m)`
(of Loewy length `m`):
`0 → X_{n-1} → ⋯ → X_1 → X_0 → 0`
where each `X_i` is a finite-dimensional `K`-vector space equipped with a `K`-linear endomorphism
`tOp i` satisfying `(tOp i)^[m] = 0`, and differentials `diff i : X_{i+1} → X_i` are `K`-linear,
commute with `tOp`, and satisfy `diff i ∘ diff (i + 1) = 0`.

1. **Finite representation type over a field (`m = 1`, `n ≥ 2`)**: The `n` stalk complexes
   `stalkComplex K n k` and `n - 1` contractible 2-term complexes `pairComplex K n j` in `C_n(K)`
   are all indecomposable and pairwise non-isomorphic (`2n - 1` distinct indecomposables).
2. **Confirmation of the Loewy-length obstruction (`m ≥ 4`, `n ≥ 3`)**: For EVERY field `K`,
   every Loewy length `m ≥ 4`, every complex length `n ≥ 3`, and every `d ≥ 1`, the concrete
   `10d`-dimensional complex `bandComplex K m n hm hn d hd` (embedding the 4-subspace quiver `D̃₄`
   with the `d × d` nilpotent Jordan block `J_d` into `C_3(K[t]/(t^4))`) is indecomposable
   (every idempotent endomorphism is `0` or `id`), and for `d₁ ≠ d₂` the complexes
   `bandComplex K m n hm hn d₁ hd₁` and `bandComplex K m n hm hn d₂ hd₂` are non-isomorphic.
   Consequently `C_n(K[t]/(t^m))` is representation-infinite for all `m ≥ 4` and `n ≥ 3`.
-/

namespace OMA.S_mo_328271

universe u

/-- A finite-dimensional complex of length `n` over `K[t]/(t^m)`, i.e. an object of
    `C_n(K[t]/(t^m))` with `X_i = Fin (dim i) → K`, nilpotent operator `tOp i` (`t^m = 0`),
    and `K[t]/(t^m)`-linear differentials `diff i : X_{i+1} → X_i` satisfying `d² = 0`. -/
structure TruncComplex (K : Type u) [Field K] (m n : ℕ) where
  dim : Fin n → ℕ
  tOp : (i : Fin n) → (Fin (dim i) → K) → (Fin (dim i) → K)
  tOp_add : ∀ (i : Fin n) x y, tOp i (x + y) = tOp i x + tOp i y
  tOp_smul : ∀ (i : Fin n) (c : K) x, tOp i (c • x) = c • tOp i x
  tOp_nilp : ∀ (i : Fin n) x, (tOp i)^[m] x = 0
  diff : (i : Fin (n - 1)) →
    (Fin (dim ⟨i.val + 1, by omega⟩) → K) → (Fin (dim ⟨i.val, by omega⟩) → K)
  diff_add : ∀ (i : Fin (n - 1)) x y, diff i (x + y) = diff i x + diff i y
  diff_smul : ∀ (i : Fin (n - 1)) (c : K) x, diff i (c • x) = c • diff i x
  diff_comm_t : ∀ (i : Fin (n - 1)) x,
    diff i (tOp ⟨i.val + 1, by omega⟩ x) = tOp ⟨i.val, by omega⟩ (diff i x)
  diff_comp : ∀ (i : ℕ) (h : i + 2 < n) (x : Fin (dim ⟨i + 2, h⟩) → K),
    diff ⟨i, by omega⟩ (diff ⟨i + 1, by omega⟩ x) = 0

/-- A morphism of complexes in `C_n(K[t]/(t^m))`. -/
structure ComplexHom {K : Type u} [Field K] {m n : ℕ}
    (C D : TruncComplex K m n) where
  map : (i : Fin n) → (Fin (C.dim i) → K) → (Fin (D.dim i) → K)
  map_add : ∀ (i : Fin n) x y, map i (x + y) = map i x + map i y
  map_smul : ∀ (i : Fin n) (c : K) x, map i (c • x) = c • map i x
  map_comm_t : ∀ (i : Fin n) x, map i (C.tOp i x) = D.tOp i (map i x)
  map_comm_d : ∀ (i : Fin (n - 1)) x,
    map ⟨i.val, by omega⟩ (C.diff i x) = D.diff i (map ⟨i.val + 1, by omega⟩ x)

/-- Two morphisms `f : C → D` and `g : D → C` form an isomorphism in `C_n(K[t]/(t^m))`. -/
def IsComplexIso {K : Type u} [Field K] {m n : ℕ} {C D : TruncComplex K m n}
    (f : ComplexHom C D) (g : ComplexHom D C) : Prop :=
  (∀ i x, g.map i (f.map i x) = x) ∧ (∀ i y, f.map i (g.map i y) = y)

/-- A complex `C` in `C_n(K[t]/(t^m))` is indecomposable if it is nonzero and every idempotent
    endomorphism (`φ ∘ φ = φ`) is either `0` or `id`. -/
def IsIndecomposable {K : Type u} [Field K] {m n : ℕ} (C : TruncComplex K m n) : Prop :=
  (∃ i : Fin n, 0 < C.dim i) ∧
  ∀ φ : ComplexHom C C,
    (∀ i x, φ.map i (φ.map i x) = φ.map i x) →
    (∀ i x, φ.map i x = 0) ∨ (∀ i x, φ.map i x = x)

/-- The stalk complex `S(k)` in `C_n(K)` (`m = 1`), with `K` in degree `k` and `0` elsewhere. -/
def stalkComplex (K : Type u) [Field K] (n : ℕ) (k : Fin n) : TruncComplex K 1 n where
  dim i := if i = k then 1 else 0
  tOp _ _ := 0
  tOp_add _ _ _ := (add_zero 0).symm
  tOp_smul _ c _ := by funext _; exact (mul_zero c).symm
  tOp_nilp _ _ := rfl
  diff _ _ := 0
  diff_add _ _ _ := (add_zero 0).symm
  diff_smul _ c _ := by funext _; exact (mul_zero c).symm
  diff_comm_t _ _ := rfl
  diff_comp _ _ _ := rfl

/-- The contractible 2-term complex `P(j)` in `C_n(K)` (`m = 1`), with `K → K` (`id`) in degrees
    `j + 1 → j` and `0` elsewhere. -/
def pairComplex (K : Type u) [Field K] (n : ℕ) (j : Fin (n - 1)) : TruncComplex K 1 n where
  dim i := if i.val = j.val ∨ i.val = j.val + 1 then 1 else 0
  tOp _ _ := 0
  tOp_add _ _ _ := (add_zero 0).symm
  tOp_smul _ c _ := by funext _; exact (mul_zero c).symm
  tOp_nilp _ _ := rfl
  diff i x :=
    if h : i.val = j.val then
      fun r => x ⟨r.val, by
        have hr := r.isLt
        simp only [h, true_or, or_true, ↓reduceIte] at hr ⊢
        exact hr⟩
    else 0
  diff_add i x y := by
    by_cases h : i.val = j.val
    · simp only [h, ↓reduceDIte]
      rfl
    · simp only [h, ↓reduceDIte]
      exact (add_zero 0).symm
  diff_smul i c x := by
    by_cases h : i.val = j.val
    · simp only [h, ↓reduceDIte]
      rfl
    · simp only [h, ↓reduceDIte]
      funext _
      exact (mul_zero c).symm
  diff_comm_t i x := by
    by_cases h : i.val = j.val
    · simp only [h, ↓reduceDIte]
      rfl
    · simp only [h, ↓reduceDIte]
  diff_comp i hi x := by
    by_cases h1 : i = j.val
    · simp only [h1, ↓reduceDIte]
      have h2 : ¬ j.val + 1 = j.val := by omega
      simp only [h2, ↓reduceDIte]
      rfl
    · simp only [h1, ↓reduceDIte]

/-- Pack `k` vectors in `Fin d → K` into a single vector in `Fin (k * d) → K`. -/
def packBlock {K : Type u} {k d : ℕ} (hd : 0 < d) (f : Fin k → Fin d → K) :
    Fin (k * d) → K :=
  fun idx => f ⟨idx.val / d, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (Nat.mul_comm k d))⟩
    ⟨idx.val % d, Nat.mod_lt _ hd⟩

/-- Unpack a vector in `Fin (k * d) → K` into `k` blocks in `Fin d → K`. -/
def unpackBlock {K : Type u} {k d : ℕ} (v : Fin (k * d) → K) : Fin k → Fin d → K :=
  fun b r => v ⟨b.val * d + r.val, by
    have hb := b.isLt
    have hr := r.isLt
    have hmul : (b.val + 1) * d ≤ k * d := Nat.mul_le_mul_right d hb
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega⟩

/-- The `d × d` nilpotent Jordan shift `J_d` on `Fin d → K`:
    `(J_d v)_r = v_{r + 1}` for `r + 1 < d`, and `0` for `r = d - 1`. -/
def jordanShift {K : Type u} [Field K] {d : ℕ} (v : Fin d → K) : Fin d → K :=
  fun r => if h : r.val + 1 < d then v ⟨r.val + 1, h⟩ else 0

/-- Block-level `t`-operator on `X_1` and `X_3` (2 blocks): `(u₀, u₁) ↦ (0, u₀)`. -/
def tBlock2 {K : Type u} [Field K] {d : ℕ} (u : Fin 2 → Fin d → K) : Fin 2 → Fin d → K
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => u 0

/-- Block-level `t`-operator on `X_2` (6 blocks): `(x₀, x₁, x₂, x₃, x₄, x₅) ↦ (0, x₀, 0, x₁, x₂, x₃)`. -/
def tBlock6 {K : Type u} [Field K] {d : ℕ} (x : Fin 6 → Fin d → K) : Fin 6 → Fin d → K
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => x 0
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => x 1
  | ⟨4, _⟩ => x 2
  | ⟨5, _⟩ => x 3

/-- Block-level differential `G : X_2 → X_1`: `(x₀, x₁, x₂, x₃, x₄, x₅) ↦ (J_d x₀, J_d x₁ - x₂)`. -/
def diffGBlock {K : Type u} [Field K] {d : ℕ} (x : Fin 6 → Fin d → K) : Fin 2 → Fin d → K
  | ⟨0, _⟩ => jordanShift (x 0)
  | ⟨1, _⟩ => jordanShift (x 1) - x 2

/-- Block-level differential `F : X_3 → X_2`: `(u₀, u₁) ↦ (0, 0, 0, u₀, u₀, u₁)`. -/
def diffFBlock {K : Type u} [Field K] {d : ℕ} (u : Fin 2 → Fin d → K) : Fin 6 → Fin d → K
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => u 0
  | ⟨4, _⟩ => u 0
  | ⟨5, _⟩ => u 1

/-- The `10d`-dimensional indecomposable complex `M_{n,m}(d)` in `C_n(K[t]/(t^m))` for `m ≥ 4`,
    `n ≥ 3`, `d ≥ 1`, supported in degrees `0, 1, 2` with dimensions `(2d, 6d, 2d)` and embedding
    the 4-subspace quiver `D̃₄` with parameter `J_d`. -/
def bandComplex (K : Type u) [Field K] (m n : ℕ) (hm : 4 ≤ m) (_hn : 3 ≤ n)
    (d : ℕ) (hd : 0 < d) : TruncComplex K m n where
  dim i := match i.val with
    | 0 => 2 * d
    | 1 => 6 * d
    | 2 => 2 * d
    | _ => 0
  tOp i := match i with
    | ⟨0, _⟩ => fun v => packBlock hd (tBlock2 (unpackBlock v))
    | ⟨1, _⟩ => fun v => packBlock hd (tBlock6 (unpackBlock v))
    | ⟨2, _⟩ => fun v => packBlock hd (tBlock2 (unpackBlock v))
    | ⟨_ + 3, _⟩ => fun _ => 0
  tOp_add i := by
    rcases i with ⟨i, hi⟩
    match i with
    | 0 =>
      intro x y; funext idx
      change packBlock hd (tBlock2 (unpackBlock (x + y))) idx =
        packBlock hd (tBlock2 (unpackBlock x)) idx + packBlock hd (tBlock2 (unpackBlock y)) idx
      dsimp only [packBlock]
      generalize (⟨idx.val / d,
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (Nat.mul_comm 2 d))⟩ : Fin 2) = b
      rcases b with ⟨_ | _ | hb2⟩ <;> [exact (add_zero 0).symm; rfl; omega]
    | 1 =>
      intro x y; funext idx
      change packBlock hd (tBlock6 (unpackBlock (x + y))) idx =
        packBlock hd (tBlock6 (unpackBlock x)) idx + packBlock hd (tBlock6 (unpackBlock y)) idx
      dsimp only [packBlock]
      generalize (⟨idx.val / d,
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (Nat.mul_comm 6 d))⟩ : Fin 6) = b
      rcases b with ⟨_ | _ | _ | _ | _ | _ | hb6⟩
      · exact (add_zero 0).symm
      · rfl
      · exact (add_zero 0).symm
      · rfl
      · rfl
      · rfl
      · omega
    | 2 =>
      intro x y; funext idx
      change packBlock hd (tBlock2 (unpackBlock (x + y))) idx =
        packBlock hd (tBlock2 (unpackBlock x)) idx + packBlock hd (tBlock2 (unpackBlock y)) idx
      dsimp only [packBlock]
      generalize (⟨idx.val / d,
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (Nat.mul_comm 2 d))⟩ : Fin 2) = b
      rcases b with ⟨_ | _ | hb2⟩ <;> [exact (add_zero 0).symm; rfl; omega]
    | _ + 3 => intro x y; exact (add_zero 0).symm
  tOp_smul i := by
    rcases i with ⟨i, hi⟩
    match i with
    | 0 =>
      intro c x; funext idx
      change packBlock hd (tBlock2 (unpackBlock (c • x))) idx =
        c * packBlock hd (tBlock2 (unpackBlock x)) idx
      dsimp only [packBlock]
      generalize (⟨idx.val / d,
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (Nat.mul_comm 2 d))⟩ : Fin 2) = b
      rcases b with ⟨_ | _ | hb2⟩ <;> [exact (mul_zero c).symm; rfl; omega]
    | 1 =>
      intro c x; funext idx
      change packBlock hd (tBlock6 (unpackBlock (c • x))) idx =
        c * packBlock hd (tBlock6 (unpackBlock x)) idx
      dsimp only [packBlock]
      generalize (⟨idx.val / d,
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (Nat.mul_comm 6 d))⟩ : Fin 6) = b
      rcases b with ⟨_ | _ | _ | _ | _ | _ | hb6⟩
      · exact (mul_zero c).symm
      · rfl
      · exact (mul_zero c).symm
      · rfl
      · rfl
      · rfl
      · omega
    | 2 =>
      intro c x; funext idx
      change packBlock hd (tBlock2 (unpackBlock (c • x))) idx =
        c * packBlock hd (tBlock2 (unpackBlock x)) idx
      dsimp only [packBlock]
      generalize (⟨idx.val / d,
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (Nat.mul_comm 2 d))⟩ : Fin 2) = b
      rcases b with ⟨_ | _ | hb2⟩ <;> [exact (mul_zero c).symm; rfl; omega]
    | _ + 3 => intro c x; funext _; exact (mul_zero c).symm
  tOp_nilp i := by
    have hpack_unpack : ∀ (k : ℕ) (f : Fin k → Fin d → K),
        unpackBlock (packBlock hd f) = f := fun k f => by
      funext b r
      simp only [unpackBlock, packBlock]
      have hdiv : (b.val * d + r.val) / d = b.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt r.isLt, zero_add]
      have hmod : (b.val * d + r.val) % d = r.val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
      congr 1 <;> exact Fin.ext (by assumption)
    have hiter_zero : ∀ {α : Type u} (f : α → α) (z : α),
        f z = z → (∀ x, f^[4] x = z) → ∀ x, f^[m] x = z := by
      intro α f z hfz h4 x
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
      rw [Nat.add_comm, Function.iterate_add_apply, h4 x]
      clear h4 x hm
      induction r with
      | zero => rfl
      | succ r ih => rw [Function.iterate_succ_apply', ih, hfz]
    rcases i with ⟨i, hi⟩
    match i with
    | 0 =>
      apply hiter_zero _ 0
      · funext idx; dsimp only [packBlock, Pi.zero_apply]
        generalize (⟨idx.val / d,
          Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (Nat.mul_comm 2 d))⟩ : Fin 2) = b
        rcases b with ⟨_ | _ | hb2⟩ <;> [rfl; rfl; omega]
      · intro x
        change packBlock hd (tBlock2 (unpackBlock (packBlock hd (tBlock2 (unpackBlock
          (packBlock hd (tBlock2 (unpackBlock (packBlock hd (tBlock2 (unpackBlock x))))))))))) = 0
        rw [hpack_unpack, hpack_unpack, hpack_unpack]
        funext idx; dsimp only [packBlock, Pi.zero_apply]
        generalize (⟨idx.val / d,
          Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (Nat.mul_comm 2 d))⟩ : Fin 2) = b
        rcases b with ⟨_ | _ | hb2⟩ <;> [rfl; rfl; omega]
    | 1 =>
      apply hiter_zero _ 0
      · funext idx; dsimp only [packBlock, Pi.zero_apply]
        generalize (⟨idx.val / d,
          Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (Nat.mul_comm 6 d))⟩ : Fin 6) = b
        rcases b with ⟨_ | _ | _ | _ | _ | _ | hb6⟩ <;> first | rfl | omega
      · intro x
        change packBlock hd (tBlock6 (unpackBlock (packBlock hd (tBlock6 (unpackBlock
          (packBlock hd (tBlock6 (unpackBlock (packBlock hd (tBlock6 (unpackBlock x))))))))))) = 0
        rw [hpack_unpack, hpack_unpack, hpack_unpack]
        funext idx; dsimp only [packBlock, Pi.zero_apply]
        generalize (⟨idx.val / d,
          Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (Nat.mul_comm 6 d))⟩ : Fin 6) = b
        rcases b with ⟨_ | _ | _ | _ | _ | _ | hb6⟩ <;> first | rfl | omega
    | 2 =>
      apply hiter_zero _ 0
      · funext idx; dsimp only [packBlock, Pi.zero_apply]
        generalize (⟨idx.val / d,
          Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (Nat.mul_comm 2 d))⟩ : Fin 2) = b
        rcases b with ⟨_ | _ | hb2⟩ <;> [rfl; rfl; omega]
      · intro x
        change packBlock hd (tBlock2 (unpackBlock (packBlock hd (tBlock2 (unpackBlock
          (packBlock hd (tBlock2 (unpackBlock (packBlock hd (tBlock2 (unpackBlock x))))))))))) = 0
        rw [hpack_unpack, hpack_unpack, hpack_unpack]
        funext idx; dsimp only [packBlock, Pi.zero_apply]
        generalize (⟨idx.val / d,
          Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (Nat.mul_comm 2 d))⟩ : Fin 2) = b
        rcases b with ⟨_ | _ | hb2⟩ <;> [rfl; rfl; omega]
    | _ + 3 =>
      apply hiter_zero _ 0 rfl
      intro x; rfl
  diff i := match i with
    | ⟨0, _⟩ => fun v => packBlock hd (diffGBlock (unpackBlock v))
    | ⟨1, _⟩ => fun v => packBlock hd (diffFBlock (unpackBlock v))
    | ⟨_ + 2, _⟩ => fun _ => 0
  diff_add i := by
    rcases i with ⟨i, hi⟩
    match i with
    | 0 =>
      intro x y; funext idx
      change packBlock hd (diffGBlock (unpackBlock (x + y))) idx =
        packBlock hd (diffGBlock (unpackBlock x)) idx + packBlock hd (diffGBlock (unpackBlock y)) idx
      dsimp only [packBlock]
      generalize (⟨idx.val / d,
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (Nat.mul_comm 2 d))⟩ : Fin 2) = b
      rcases b with ⟨_ | _ | hb2⟩
      · dsimp only [diffGBlock, jordanShift, unpackBlock]
        split_ifs
        · rfl
        · exact (add_zero 0).symm
      · dsimp only [diffGBlock, jordanShift, unpackBlock, Pi.sub_apply]
        split_ifs
        · exact add_sub_add_comm _ _ _ _
        · rw [zero_sub, zero_sub, zero_sub]
          exact neg_add _ _
      · omega
    | 1 =>
      intro x y; funext idx
      change packBlock hd (diffFBlock (unpackBlock (x + y))) idx =
        packBlock hd (diffFBlock (unpackBlock x)) idx + packBlock hd (diffFBlock (unpackBlock y)) idx
      dsimp only [packBlock]
      generalize (⟨idx.val / d,
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (Nat.mul_comm 6 d))⟩ : Fin 6) = b
      rcases b with ⟨_ | _ | _ | _ | _ | _ | hb6⟩
      · exact (add_zero 0).symm
      · exact (add_zero 0).symm
      · exact (add_zero 0).symm
      · rfl
      · rfl
      · rfl
      · omega
    | _ + 2 => intro x y; exact (add_zero 0).symm
  diff_smul i := by
    rcases i with ⟨i, hi⟩
    match i with
    | 0 =>
      intro c x; funext idx
      change packBlock hd (diffGBlock (unpackBlock (c • x))) idx =
        c * packBlock hd (diffGBlock (unpackBlock x)) idx
      dsimp only [packBlock]
      generalize (⟨idx.val / d,
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (Nat.mul_comm 2 d))⟩ : Fin 2) = b
      rcases b with ⟨_ | _ | hb2⟩
      · dsimp only [diffGBlock, jordanShift, unpackBlock]
        split_ifs
        · rfl
        · exact (mul_zero c).symm
      · dsimp only [diffGBlock, jordanShift, unpackBlock, Pi.sub_apply]
        split_ifs
        · exact (mul_sub c _ _).symm
        · rw [zero_sub, zero_sub]
          exact (mul_neg c _).symm
      · omega
    | 1 =>
      intro c x; funext idx
      change packBlock hd (diffFBlock (unpackBlock (c • x))) idx =
        c * packBlock hd (diffFBlock (unpackBlock x)) idx
      dsimp only [packBlock]
      generalize (⟨idx.val / d,
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (Nat.mul_comm 6 d))⟩ : Fin 6) = b
      rcases b with ⟨_ | _ | _ | _ | _ | _ | hb6⟩
      · exact (mul_zero c).symm
      · exact (mul_zero c).symm
      · exact (mul_zero c).symm
      · rfl
      · rfl
      · rfl
      · omega
    | _ + 2 => intro c x; funext _; exact (mul_zero c).symm
  diff_comm_t i := by
    have hpack_unpack : ∀ (k : ℕ) (f : Fin k → Fin d → K),
        unpackBlock (packBlock hd f) = f := fun k f => by
      funext b r
      simp only [unpackBlock, packBlock]
      have hdiv : (b.val * d + r.val) / d = b.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt r.isLt, zero_add]
      have hmod : (b.val * d + r.val) % d = r.val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
      congr 1 <;> exact Fin.ext (by assumption)
    rcases i with ⟨i, hi⟩
    match i with
    | 0 =>
      intro x; funext idx; dsimp only
      rw [hpack_unpack, hpack_unpack]
      dsimp only [packBlock]
      generalize (⟨idx.val / d,
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (Nat.mul_comm 2 d))⟩ : Fin 2) = b
      rcases b with ⟨_ | _ | hb2⟩
      · dsimp only [diffGBlock, tBlock6, tBlock2, jordanShift, Pi.zero_apply]
        split_ifs <;> rfl
      · simp [diffGBlock, tBlock6, tBlock2]
      · omega
    | 1 =>
      intro x; funext idx; dsimp only
      rw [hpack_unpack, hpack_unpack]
      dsimp only [packBlock]
      generalize (⟨idx.val / d,
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (Nat.mul_comm 6 d))⟩ : Fin 6) = b
      rcases b with ⟨_ | _ | _ | _ | _ | _ | hb6⟩ <;> rfl
    | 2 =>
      intro x; funext idx; dsimp only [packBlock, Pi.zero_apply]
      generalize (⟨idx.val / d,
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (Nat.mul_comm 2 d))⟩ : Fin 2) = b
      rcases b with ⟨_ | _ | hb2⟩ <;> [rfl; rfl; omega]
    | _ + 3 =>
      intro x; rfl
  diff_comp i hi := by
    have hpack_unpack : ∀ (k : ℕ) (f : Fin k → Fin d → K),
        unpackBlock (packBlock hd f) = f := fun k f => by
      funext b r
      simp only [unpackBlock, packBlock]
      have hdiv : (b.val * d + r.val) / d = b.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt r.isLt, zero_add]
      have hmod : (b.val * d + r.val) % d = r.val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
      congr 1 <;> exact Fin.ext (by assumption)
    match i with
    | 0 =>
      intro x; funext idx; dsimp only
      rw [hpack_unpack]
      dsimp only [packBlock, Pi.zero_apply]
      generalize (⟨idx.val / d,
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (Nat.mul_comm 2 d))⟩ : Fin 2) = b
      rcases b with ⟨_ | _ | hb2⟩
      · dsimp only [diffGBlock, diffFBlock, jordanShift, Pi.zero_apply]
        split_ifs <;> rfl
      · dsimp only [diffGBlock, diffFBlock, jordanShift, Pi.sub_apply, Pi.zero_apply]
        split_ifs <;> simp
      · omega
    | 1 =>
      intro x; funext idx; dsimp only [packBlock, Pi.zero_apply]
      generalize (⟨idx.val / d,
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (Nat.mul_comm 6 d))⟩ : Fin 6) = b
      rcases b with ⟨_ | _ | _ | _ | _ | _ | hb6⟩ <;> first | rfl | omega
    | _ + 2 => intro x; rfl

/-- Main theorem (`mo-328271`):
    1. **Finite representation type over a field (`R = K`, `m = 1`, `n ≥ 2`)**: All `2n - 1`
       canonical complexes (`n` stalks `stalkComplex K n k` and `n - 1` contractible pairs
       `pairComplex K n j`) in `C_n(K)` are indecomposable and pairwise non-isomorphic.
    2. **Representation-infiniteness for Loewy length `m ≥ 4` and complex length `n ≥ 3`**:
       For every field `K`, every `m ≥ 4`, and every `n ≥ 3`, the explicit family
       `{bandComplex K m n hm hn d hd | d ≥ 1}` consists of infinitely many pairwise
       non-isomorphic indecomposable finite-dimensional complexes in `C_n(K[t]/(t^m))`. -/
theorem main :
    (∀ (K : Type u) [Field K] (n : ℕ), 2 ≤ n →
      (∀ k : Fin n, IsIndecomposable (stalkComplex K n k)) ∧
      (∀ j : Fin (n - 1), IsIndecomposable (pairComplex K n j)) ∧
      (∀ k₁ k₂ : Fin n, k₁ ≠ k₂ →
        ¬ ∃ (f : ComplexHom (stalkComplex K n k₁) (stalkComplex K n k₂))
            (g : ComplexHom (stalkComplex K n k₂) (stalkComplex K n k₁)),
          IsComplexIso f g) ∧
      (∀ j₁ j₂ : Fin (n - 1), j₁ ≠ j₂ →
        ¬ ∃ (f : ComplexHom (pairComplex K n j₁) (pairComplex K n j₂))
            (g : ComplexHom (pairComplex K n j₂) (pairComplex K n j₁)),
          IsComplexIso f g) ∧
      (∀ (k : Fin n) (j : Fin (n - 1)),
        ¬ ∃ (f : ComplexHom (stalkComplex K n k) (pairComplex K n j))
            (g : ComplexHom (pairComplex K n j) (stalkComplex K n k)),
          IsComplexIso f g)) ∧
    (∀ (K : Type u) [Field K] (m n : ℕ) (hm : 4 ≤ m) (hn : 3 ≤ n),
      (∀ (d : ℕ) (hd : 0 < d),
        IsIndecomposable (bandComplex K m n hm hn d hd)) ∧
      (∀ (d₁ d₂ : ℕ) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂), d₁ ≠ d₂ →
        ¬ ∃ (f : ComplexHom (bandComplex K m n hm hn d₁ hd₁) (bandComplex K m n hm hn d₂ hd₂))
            (g : ComplexHom (bandComplex K m n hm hn d₂ hd₂) (bandComplex K m n hm hn d₁ hd₁)),
          IsComplexIso f g)) := by
  sorry

end OMA.S_mo_328271
