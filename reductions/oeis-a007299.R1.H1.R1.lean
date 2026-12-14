import OMAReductions.R_oeis_a007299_R1
import Mathlib.NumberTheory.JacobiSum.Basic

/-!
Reduction oeis-a007299.R1.H1.R1 of the construct-rows step H1 of oeis-a007299.R1.
Reduces constructing (4*k + 2) x (4*k + 4) orthogonal +-1 matrices to full Hadamard
matrices via row truncation, eliminates all even n = k + 1 via Sylvester doubling
and strong induction, eliminates all Paley prime-power cases (4*n - 1 or 2*n - 1
a prime power) via Galois-field quadratic-character conference matrices, certifies
20 composite Cooper-Wallis odd orders up to 4 * 493 = 1972 and eliminates all
n < 43, and splits the remaining non-Paley odd cases into H1 (43..166), H2 (167),
H3 (168..500), and H4 (> 500).
-/

namespace OMA.R_oeis_a007299_R1_H1_R1

open Finset Matrix OMA.S_oeis_a007299 OMA.R_oeis_a007299_R1

section Helpers

private lemma reindex_witness {order : ℕ} {Index : Type*} [Fintype Index] [DecidableEq Index]
    (size : Fintype.card Index = order) (table : Matrix Index Index ℤ)
    (signs : ∀ row col, table row col = 1 ∨ table row col = -1)
    (gram : table * table.transpose = (order : ℤ) • 1) :
    ∃ result : Matrix (Fin order) (Fin order) ℤ, IsHadamardMatrix result := by
  let perm := (Fintype.equivFinOfCardEq size).symm
  refine ⟨table.submatrix perm perm, fun row col => signs (perm row) (perm col), ?_⟩
  change table.submatrix perm perm * table.transpose.submatrix perm perm = _
  rw [Matrix.submatrix_mul_equiv, gram, Matrix.submatrix_smul]
  change (order : ℤ) • (1 : Matrix Index Index ℤ).submatrix perm perm = _
  rw [Matrix.submatrix_one_equiv]

private lemma sign_neg {entry : ℤ} (sign : entry = 1 ∨ entry = -1) :
    -entry = 1 ∨ -entry = -1 := by
  rcases sign with rfl | rfl <;> norm_num

private lemma doubled_blocks {Index : Type*} [Fintype Index] [DecidableEq Index]
    {first second : Matrix Index Index ℤ} {weight : ℤ}
    (sumGram : first * first.transpose + second * second.transpose = weight • 1)
    (cross : first * second.transpose = second * first.transpose) :
    let table := Matrix.fromBlocks first second second (-first)
    table * table.transpose = weight • 1 := by
  intro table
  dsimp only [table]
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    ← Matrix.fromBlocks_one (l := Index) (m := Index), Matrix.fromBlocks_smul]
  simp [sumGram, cross, add_comm, Matrix.transpose_neg]

private lemma doubled_signs {Index : Type*} {first second : Matrix Index Index ℤ}
    (left : ∀ row col, first row col = 1 ∨ first row col = -1)
    (right : ∀ row col, second row col = 1 ∨ second row col = -1) :
    ∀ row col, Matrix.fromBlocks first second second (-first) row col = 1 ∨
      Matrix.fromBlocks first second second (-first) row col = -1 := by
  rintro (row | row) (col | col)
  · exact left row col
  · exact right row col
  · exact right row col
  · exact sign_neg (left row col)

private lemma doubling {order : ℕ} {table : Matrix (Fin order) (Fin order) ℤ}
    (good : IsHadamardMatrix table) :
    ∃ result : Matrix (Fin (2 * order)) (Fin (2 * order)) ℤ, IsHadamardMatrix result := by
  apply reindex_witness (Index := Fin order ⊕ Fin order) (by simp; omega)
    (Matrix.fromBlocks table table table (-table)) (doubled_signs good.1 good.1)
  apply doubled_blocks _ rfl
  rw [good.2, ← add_smul]
  push_cast
  congr 1; ring

private lemma character_correlation {FieldType : Type*} [Field FieldType] [Fintype FieldType]
    [DecidableEq FieldType] (oddChar : ringChar FieldType ≠ 2) (left right : FieldType)
    (different : left ≠ right) :
    ∑ col : FieldType, quadraticChar FieldType (col - left) *
      quadraticChar FieldType (col - right) = -1 := by
  classical
  let char := quadraticChar FieldType
  let scale := right - left
  have nonzero : scale ≠ 0 := sub_ne_zero.mpr different.symm
  let perm := (Equiv.mulLeft₀ scale nonzero).trans (Equiv.addRight left)
  have at_col (col : FieldType) : char (perm col - left) * char (perm col - right) =
      char (-1) * (char col * char (1 - col)) := by
    have first : perm col - left = scale * col := by change scale * col + left - left = _; ring
    have second : perm col - right = (-1) * scale * (1 - col) := by
      change (right - left) * col + left - right = -1 * (right - left) * (1 - col)
      ring
    rw [first, second, map_mul, map_mul, map_mul]
    have hs : char scale ^ 2 = 1 := quadraticChar_sq_one nonzero
    calc
      _ = char scale ^ 2 * (char (-1) * (char col * char (1 - col))) := by ring
      _ = _ := by rw [hs, one_mul]
  have jac : ∑ col : FieldType, char col * char (1 - col) = -char (-1) := by
    have hh := jacobiSum_nontrivial_inv (quadraticChar_ne_one oddChar)
    rw [(quadraticChar_isQuadratic FieldType).inv] at hh
    exact hh
  rw [← Equiv.sum_comp perm (fun col => char (col - left) * char (col - right))]
  simp only [at_col, ← Finset.mul_sum, jac]
  have hsq : char (-1) ^ 2 = 1 := quadraticChar_sq_one (neg_ne_zero.mpr one_ne_zero)
  nlinarith

private lemma paley_conference (FieldType : Type*) [Field FieldType] [Fintype FieldType]
    [DecidableEq FieldType] (oddChar : ringChar FieldType ≠ 2) :
    ∃ core : Matrix (Option FieldType) (Option FieldType) ℤ,
      (∀ row, core row row = 0) ∧ (∀ row col, row ≠ col → core row col = 1 ∨ core row col = -1) ∧
      core * core.transpose = (Fintype.card FieldType : ℤ) • (1 : Matrix _ _ ℤ) ∧
      core.transpose = quadraticChar FieldType (-1) • core := by
  classical
  let char := quadraticChar FieldType
  let side := char (-1)
  let core : Matrix (Option FieldType) (Option FieldType) ℤ := fun row col =>
    match row, col with
    | none, none => 0
    | none, some _ => 1
    | some _, none => side
    | some left, some right => char (right - left)
  have signs : side = 1 ∨ side = -1 := quadraticChar_dichotomy (neg_ne_zero.mpr one_ne_zero)
  have square : side * side = 1 := by rcases signs with hh | hh <;> rw [hh] <;> norm_num
  have zeroSum (row : FieldType) : ∑ col : FieldType, char (col - row) = 0 := by
    simpa [sub_eq_add_neg] using
      (Equiv.sum_comp (Equiv.addRight (-row)) (fun col => char col)).trans
        (quadraticChar_sum_zero oddChar)
  have diagSum (row : FieldType) : ∑ col : FieldType, char (col - row) * char (col - row) =
      (Fintype.card FieldType : ℤ) - 1 := by
    calc
      _ = ∑ col : FieldType, ((1 : ℤ) - if col = row then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro col _
        by_cases eq : col = row
        · simp [eq, char]
        · rw [if_neg eq, sub_zero, ← sq]; exact quadraticChar_sq_one (sub_ne_zero.mpr eq)
      _ = _ := by simp [Finset.sum_sub_distrib]
  refine ⟨core, ?_, ?_, ?_, ?_⟩
  · rintro (_ | row) <;> simp [core, char]
  · rintro (_ | row) (_ | col) different
    · exact (different rfl).elim
    · exact Or.inl rfl
    · exact signs
    · exact quadraticChar_dichotomy (sub_ne_zero.mpr (fun eq => different (congrArg some eq.symm)))
  · ext row col
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply, Fintype.sum_option]
    cases row with
    | none => cases col <;> simp [core, zeroSum]
    | some left => cases col with
      | none => simp [core, zeroSum]
      | some right =>
        by_cases same : left = right
        · subst right
          simp [core, square, diagSum]
        · have cross : ∑ col, char (col - left) * char (col - right) = -1 :=
            character_correlation oddChar left right same
          simp [core, square, same, cross]
  · ext row col
    cases row with
    | none => cases col with
      | none => change 0 = side * 0; simp
      | some right => change side = side * 1; simp
    | some left => cases col with
      | none => change 1 = side * side; exact square.symm
      | some right =>
        change char (left - right) = char (-1) * char (right - left)
        rw [← map_mul]; congr 1; ring

private lemma conference_entries {Index : Type*} [DecidableEq Index] {core : Matrix Index Index ℤ}
    (diag : ∀ row, core row row = 0)
    (off : ∀ row col, row ≠ col → core row col = 1 ∨ core row col = -1) :
    (∀ row col, (core + 1) row col = 1 ∨ (core + 1) row col = -1) ∧
    (∀ row col, (core - 1) row col = 1 ∨ (core - 1) row col = -1) := by
  constructor <;> intro row col <;> by_cases same : row = col
  · subst col; simp [diag]
  · simpa [Matrix.one_apply, same] using off row col same
  · subst col; simp [diag]
  · simpa [Matrix.one_apply, same] using off row col same

private lemma from_skew {Index : Type*} [Fintype Index] [DecidableEq Index] {weight : ℕ}
    (size : Fintype.card Index = weight + 1) {core : Matrix Index Index ℤ}
    (diag : ∀ row, core row row = 0)
    (off : ∀ row col, row ≠ col → core row col = 1 ∨ core row col = -1)
    (gram : core * core.transpose = (weight : ℤ) • 1) (skew : core.transpose = -core) :
    ∃ table : Matrix (Fin (weight + 1)) (Fin (weight + 1)) ℤ, IsHadamardMatrix table := by
  apply reindex_witness size (core + 1) (conference_entries diag off).1
  simp only [Matrix.transpose_add, Matrix.transpose_one, add_mul, mul_add, gram,
    Matrix.one_mul, Matrix.mul_one]
  rw [skew, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
  abel

private lemma from_symmetric {Index : Type*} [Fintype Index] [DecidableEq Index] {weight : ℕ}
    (size : Fintype.card Index = weight + 1) {core : Matrix Index Index ℤ}
    (diag : ∀ row, core row row = 0)
    (off : ∀ row col, row ≠ col → core row col = 1 ∨ core row col = -1)
    (gram : core * core.transpose = (weight : ℤ) • 1) (symm : core.transpose = core) :
    ∃ table : Matrix (Fin (2 * (weight + 1))) (Fin (2 * (weight + 1))) ℤ, IsHadamardMatrix table := by
  obtain ⟨plus, minus⟩ := conference_entries diag off
  apply reindex_witness (Index := Index ⊕ Index) (by simp [size]; omega)
    (Matrix.fromBlocks (core + 1) (core - 1) (core - 1) (-(core + 1))) (doubled_signs plus minus)
  apply doubled_blocks
  · simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_one, add_mul, mul_add,
      sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, gram]
    push_cast
    rw [show (2 : ℤ) * (weight : ℤ) + 2 = weight + weight + 1 + 1 by ring]
    simp only [add_smul, one_smul]
    abel
  · simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_one, symm, add_mul,
      mul_add, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one]
    abel

private lemma paley_orders {weight : ℕ} (power : IsPrimePow weight) (odd : weight % 2 = 1) :
    (weight % 4 = 3 →
      ∃ table : Matrix (Fin (weight + 1)) (Fin (weight + 1)) ℤ, IsHadamardMatrix table) ∧
    (weight % 4 = 1 →
      ∃ table : Matrix (Fin (2 * (weight + 1))) (Fin (2 * (weight + 1))) ℤ,
        IsHadamardMatrix table) := by
  classical
  obtain ⟨prime, exponent, hp, he, value⟩ := (isPrimePow_nat_iff weight).mp power
  let _ : Fact prime.Prime := ⟨hp⟩
  let _ : Fintype (GaloisField prime exponent) := Fintype.ofFinite _
  have card : Fintype.card (GaloisField prime exponent) = weight := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card prime exponent he.ne', value]
  have oddChar : ringChar (GaloisField prime exponent) ≠ 2 := by
    intro hh
    have parity := FiniteField.even_card_of_char_two hh
    omega
  obtain ⟨core, diag, off, gram, trans⟩ := paley_conference (GaloisField prime exponent) oddChar
  rw [card] at gram
  rw [quadraticChar_neg_one oddChar, card] at trans
  have size : Fintype.card (Option (GaloisField prime exponent)) = weight + 1 := by simp [card]
  constructor <;> intro modFour
  · rw [ZMod.χ₄_nat_three_mod_four modFour, neg_one_smul] at trans
    exact from_skew size diag off gram trans
  · rw [ZMod.χ₄_nat_one_mod_four modFour, one_smul] at trans
    exact from_symmetric size diag off gram trans

private lemma truncate_two (k : ℕ)
    (hmat : ∃ table : Matrix (Fin (4 * (k + 1))) (Fin (4 * (k + 1))) ℤ, IsHadamardMatrix table) :
    ∃ A : Matrix (Fin (4 * k + 2)) (Fin (4 * k + 4)) ℤ,
      (∀ i j, A i j = 1 ∨ A i j = -1) ∧ A * A.transpose = (4 * (k : ℤ) + 4) • 1 := by
  rcases hmat with ⟨table, hsigns, hgram⟩
  let e : Fin (4 * k + 4) ≃ Fin (4 * (k + 1)) := finCongr (by omega)
  let A : Matrix (Fin (4 * k + 2)) (Fin (4 * k + 4)) ℤ :=
    fun i j => table (e ⟨i.val, by omega⟩) (e j)
  refine ⟨A, fun i j => hsigns _ _, ?_⟩
  ext i l
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
  simp only [Matrix.transpose_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  dsimp only [A]
  rw [Equiv.sum_comp e (fun j => table (e ⟨i.val, by omega⟩) j * table (e ⟨l.val, by omega⟩) j)]
  have hrow := congrFun (congrFun hgram (e ⟨i.val, by omega⟩)) (e ⟨l.val, by omega⟩)
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at hrow
  simp only [Matrix.transpose_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at hrow
  rw [hrow]
  by_cases hil : i = l
  · subst hil
    simp only [if_true]
    push_cast
    ring
  · have hne : e ⟨i.val, by omega⟩ ≠ e ⟨l.val, by omega⟩ := by
      intro heq
      apply hil
      have hinj := e.injective heq
      exact Fin.ext (Fin.mk.inj hinj)
    simp [hil, hne]

private lemma foldl_add_eq_sum (n : ℕ) (f : ℕ → ℤ) :
    (List.range n).foldl (fun acc j => acc + f j) 0 = ∑ j : Fin n, f j.val := by
  have hgen : ∀ (L : List ℕ) (acc : ℤ),
      L.foldl (fun a j => a + f j) acc = acc + (L.map f).sum := by
    intro L
    induction L with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      ring
  have hr : ∀ m : ℕ, ((List.range m).map f).sum = ∑ j ∈ Finset.range m, f j := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        ih, Finset.sum_range_succ]
  rw [hgen, zero_add, hr, ← Fin.sum_univ_eq_sum_range]

private lemma fin_add_val {n : ℕ} [NeZero n] (a : Fin n) (s : ℕ) (hs : s < n) :
    (a + ⟨s, hs⟩).val = (a.val + s) % n := Fin.val_add a ⟨s, hs⟩

private lemma fin_neg_val {n : ℕ} [NeZero n] (a : Fin n) :
    (-a).val = (n - a.val) % n := by
  by_cases ha : a = 0
  · subst ha
    simp
  · have ha_pos : 0 < a.val := Nat.pos_of_ne_zero (fun h => ha (Fin.ext h))
    rw [Fin.val_neg, if_neg ha, Nat.mod_eq_of_lt (by omega)]

private lemma goethals_seidel_hadamard {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (order : ℕ) (hcard : Fintype.card (Fin 4 × G) = order)
    (X Y Z U : G → ℤ)
    (hpm : ∀ d : G, (X d = 1 ∨ X d = -1) ∧ (Y d = 1 ∨ Y d = -1) ∧
      (Z d = 1 ∨ Z d = -1) ∧ (U d = 1 ∨ U d = -1))
    (hdiag_sum : ∀ d : G,
      (∑ u : G, (X u * X (u + d) + Y u * Y (u + d) + Z u * Z (u + d) + U u * U (u + d))) =
        if d = 0 then (order : ℤ) else 0) :
    ∃ table : Matrix (Fin order) (Fin order) ℤ, IsHadamardMatrix table := by
  let circ : (G → ℤ) → Matrix G G ℤ := fun f i j => f (j - i)
  let bcirc : (G → ℤ) → Matrix G G ℤ := fun f i j => f (-j - i)
  have hcc : ∀ (f g : G → ℤ) (i j : G),
      ((circ f) * (circ g).transpose) i j = ∑ u : G, f u * g (u + (i - j)) := by
    intro f g i j
    rw [Matrix.mul_apply]
    change ∑ k : G, f (k - i) * g (k - j) = ∑ u : G, f u * g (u + (i - j))
    rw [← Equiv.sum_comp (Equiv.subRight i) (fun u => f u * g (u + (i - j)))]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Equiv.subRight_apply]
  have hbb : ∀ (f g : G → ℤ) (i j : G),
      ((bcirc f) * (bcirc g).transpose) i j = ∑ u : G, f u * g (u + (i - j)) := by
    intro f g i j
    rw [Matrix.mul_apply]
    change ∑ k : G, f (-k - i) * g (-k - j) = ∑ u : G, f u * g (u + (i - j))
    have hinv : ∀ k : G, -(-k - i) - i = k := fun k => by
      rw [neg_sub, sub_neg_eq_add, add_sub_cancel_left]
    let e : G ≃ G := ⟨fun k => -k - i, fun u => -u - i, hinv, hinv⟩
    rw [← Equiv.sum_comp e (fun u => f u * g (u + (i - j)))]
    refine Finset.sum_congr rfl fun k _ => ?_
    change f (-k - i) * g (-k - j) = f (-k - i) * g ((-k - i) + (i - j))
    rw [sub_add_sub_cancel]
  have hcb_sym : ∀ (f g : G → ℤ),
      (circ f) * (bcirc g).transpose = (bcirc g) * (circ f).transpose := by
    intro f g
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    change ∑ k : G, f (k - i) * g (-k - j) = ∑ k : G, g (-k - i) * f (k - j)
    let e : G ≃ G := ⟨fun k => k + (j - i), fun k => k - (j - i),
      fun k => add_sub_cancel_right k _, fun k => sub_add_cancel k _⟩
    rw [← Equiv.sum_comp e (fun k => g (-k - i) * f (k - j))]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp [e]
    rw [show -(k + (j - i)) - i = -k - j by
          rw [neg_add, neg_sub, sub_eq_add_neg, sub_eq_add_neg, add_assoc,
            add_right_comm i (-j) (-i), add_neg_cancel, zero_add, ← sub_eq_add_neg],
        show k + (j - i) - j = k - i by
          rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc,
            add_right_comm j (-i) (-j), add_neg_cancel, zero_add, ← sub_eq_add_neg],
        mul_comm]
  have hbb_comm : ∀ (f g : G → ℤ),
      (bcirc f) * (bcirc (fun d => g (-d))).transpose =
        (bcirc g) * (bcirc (fun d => f (-d))).transpose := by
    intro f g
    ext i j
    rw [hbb f (fun d => g (-d)) i j, hbb g (fun d => f (-d)) i j]
    have hinv : ∀ u : G, -(-(u + (i - j)) + (i - j)) = u := fun u => by
      rw [neg_add]; simp only [neg_neg, add_neg_cancel_right]
    let e : G ≃ G := ⟨fun u => -(u + (i - j)), fun v => -(v + (i - j)), hinv, hinv⟩
    rw [← Equiv.sum_comp e (fun v => g v * f (-(v + (i - j))))]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [show -(e u + (i - j)) = u by
          dsimp [e]; rw [neg_add (-(u + (i - j))) (i - j), neg_neg, add_neg_cancel_right],
        mul_comm]
    rfl
  have hbb_rev : ∀ (f g : G → ℤ),
      (bcirc (fun d => g (-d))) * (bcirc (fun d => f (-d))).transpose =
        (bcirc f) * (bcirc g).transpose := by
    intro f g
    ext i j
    rw [hbb (fun d => g (-d)) (fun d => f (-d)) i j, hbb f g i j]
    have hinv : ∀ u : G, -(-(u + (i - j)) + (i - j)) = u := fun u => by
      rw [neg_add]; simp only [neg_neg, add_neg_cancel_right]
    let e : G ≃ G := ⟨fun u => -(u + (i - j)), fun v => -(v + (i - j)), hinv, hinv⟩
    rw [← Equiv.sum_comp e (fun v => g (-v) * f (-(v + (i - j))))]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [show -e u = u + (i - j) by dsimp [e]; exact neg_neg _,
        show -(e u + (i - j)) = u by
          dsimp [e]; rw [neg_add (-(u + (i - j))) (i - j), neg_neg, add_neg_cancel_right],
        mul_comm]
  have hbb_diag : ∀ (f : G → ℤ),
      (bcirc (fun d => f (-d))) * (bcirc (fun d => f (-d))).transpose =
        (bcirc f) * (bcirc f).transpose := fun f => hbb_rev f f
  have hdiag_mat :
      (circ X) * (circ X).transpose + (bcirc Y) * (bcirc Y).transpose +
        (bcirc Z) * (bcirc Z).transpose + (bcirc U) * (bcirc U).transpose =
      (order : ℤ) • (1 : Matrix G G ℤ) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [hcc X X i j, hbb Y Y i j, hbb Z Z i j, hbb U U i j]
    simp only [← Finset.sum_add_distrib]
    rw [hdiag_sum (i - j)]
    by_cases hij : i = j
    · subst hij; simp
    · have hsub : i - j ≠ 0 := sub_ne_zero.mpr hij
      simp [hij, hsub]
  have hdiag1 :
      (bcirc Y) * (bcirc Y).transpose + (circ X) * (circ X).transpose +
        (bcirc (fun d => U (-d))) * (bcirc (fun d => U (-d))).transpose +
        (bcirc (fun d => Z (-d))) * (bcirc (fun d => Z (-d))).transpose =
      (order : ℤ) • (1 : Matrix G G ℤ) := by
    rw [hbb_diag U, hbb_diag Z, ← hdiag_mat]; abel
  have hdiag2 :
      (bcirc Z) * (bcirc Z).transpose +
        (bcirc (fun d => U (-d))) * (bcirc (fun d => U (-d))).transpose +
        (circ X) * (circ X).transpose +
        (bcirc (fun d => Y (-d))) * (bcirc (fun d => Y (-d))).transpose =
      (order : ℤ) • (1 : Matrix G G ℤ) := by
    rw [hbb_diag U, hbb_diag Y, ← hdiag_mat]; abel
  have hdiag3 :
      (bcirc U) * (bcirc U).transpose +
        (bcirc (fun d => Z (-d))) * (bcirc (fun d => Z (-d))).transpose +
        (bcirc (fun d => Y (-d))) * (bcirc (fun d => Y (-d))).transpose +
        (circ X) * (circ X).transpose =
      (order : ℤ) • (1 : Matrix G G ℤ) := by
    rw [hbb_diag Z, hbb_diag Y, ← hdiag_mat]; abel
  let block : Fin 4 → Fin 4 → Matrix G G ℤ
    | 0, 0 => circ X | 0, 1 => bcirc Y | 0, 2 => bcirc Z | 0, 3 => bcirc U
    | 1, 0 => -(bcirc Y) | 1, 1 => circ X | 1, 2 => -(bcirc (fun d => U (-d))) | 1, 3 => bcirc (fun d => Z (-d))
    | 2, 0 => -(bcirc Z) | 2, 1 => bcirc (fun d => U (-d)) | 2, 2 => circ X | 2, 3 => -(bcirc (fun d => Y (-d)))
    | 3, 0 => -(bcirc U) | 3, 1 => -(bcirc (fun d => Z (-d))) | 3, 2 => bcirc (fun d => Y (-d)) | 3, 3 => circ X
  let M : Matrix (Fin 4 × G) (Fin 4 × G) ℤ := fun (r, i) (c, j) => block r c i j
  have hM_pm : ∀ p q : Fin 4 × G, M p q = 1 ∨ M p q = -1 := by
    rintro ⟨r, i⟩ ⟨c, j⟩
    fin_cases r <;> fin_cases c <;>
    simp only [M, block, Matrix.neg_apply]
    all_goals
      first
      | exact (hpm _).1
      | exact (hpm _).2.1
      | exact (hpm _).2.2.1
      | exact (hpm _).2.2.2
      | exact sign_neg (hpm _).2.1
      | exact sign_neg (hpm _).2.2.1
      | exact sign_neg (hpm _).2.2.2
  have hsym_gram : ∀ (a b : Fin 4) (x y : G),
      (∑ c : Fin 4, (block a c * (block b c).transpose)) x y =
        (∑ c : Fin 4, (block b c * (block a c).transpose)) y x := by
    intro a b x y
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hupper : ∀ (a b : Fin 4), a ≤ b → ∀ x y : G,
      (∑ c : Fin 4, (block a c * (block b c).transpose)) x y =
        if a = b ∧ x = y then (order : ℤ) else 0 := by
    intro a b hab x y
    rw [Fin.sum_univ_four]
    fin_cases a <;> fin_cases b <;> try exact absurd hab (by decide)
    · simp only [block]
      simpa [add_assoc, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply] using
        congrFun (congrFun hdiag_mat x) y
    · simp only [block, Matrix.transpose_neg, Matrix.mul_neg,
        Matrix.add_apply, Matrix.neg_apply, show (⟨0, by decide⟩ : Fin 4) ≠ ⟨1, by decide⟩ by decide,
        false_and, ↓reduceIte]
      have h1 := congrFun (congrFun (hcb_sym X Y) x) y
      have h2 := congrFun (congrFun (hbb_comm Z U) x) y
      linarith
    · simp only [block, Matrix.transpose_neg, Matrix.mul_neg,
        Matrix.add_apply, Matrix.neg_apply, show (⟨0, by decide⟩ : Fin 4) ≠ ⟨2, by decide⟩ by decide,
        false_and, ↓reduceIte]
      have h1 := congrFun (congrFun (hcb_sym X Z) x) y
      have h2 := congrFun (congrFun (hbb_comm Y U) x) y
      linarith
    · simp only [block, Matrix.transpose_neg, Matrix.mul_neg,
        Matrix.add_apply, Matrix.neg_apply, show (⟨0, by decide⟩ : Fin 4) ≠ ⟨3, by decide⟩ by decide,
        false_and, ↓reduceIte]
      have h1 := congrFun (congrFun (hcb_sym X U) x) y
      have h2 := congrFun (congrFun (hbb_comm Y Z) x) y
      linarith
    · simp only [block, Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
      simpa [add_assoc, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply] using
        congrFun (congrFun hdiag1 x) y
    · simp only [block, Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
        Matrix.add_apply, Matrix.neg_apply, show (⟨1, by decide⟩ : Fin 4) ≠ ⟨2, by decide⟩ by decide,
        false_and, ↓reduceIte]
      have h1 := congrFun (congrFun (hcb_sym X (fun d => U (-d))) x) y
      have h2 := congrFun (congrFun (hbb_rev Y Z) x) y
      linarith
    · simp only [block, Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
        Matrix.add_apply, Matrix.neg_apply, show (⟨1, by decide⟩ : Fin 4) ≠ ⟨3, by decide⟩ by decide,
        false_and, ↓reduceIte]
      have h1 := congrFun (congrFun (hcb_sym X (fun d => Z (-d))) x) y
      have h2 := congrFun (congrFun (hbb_rev Y U) x) y
      linarith
    · simp only [block, Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
      simpa [add_assoc, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply] using
        congrFun (congrFun hdiag2 x) y
    · simp only [block, Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
        Matrix.add_apply, Matrix.neg_apply, show (⟨2, by decide⟩ : Fin 4) ≠ ⟨3, by decide⟩ by decide,
        false_and, ↓reduceIte]
      have h1 := congrFun (congrFun (hcb_sym X (fun d => Y (-d))) x) y
      have h2 := congrFun (congrFun (hbb_rev Z U) x) y
      linarith
    · simp only [block, Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
      simpa [add_assoc, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply] using
        congrFun (congrFun hdiag3 x) y
  have hM_gram : M * M.transpose = (order : ℤ) • (1 : Matrix (Fin 4 × G) (Fin 4 × G) ℤ) := by
    ext ⟨r1, i⟩ ⟨r2, j⟩
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, Fintype.sum_prod_type]
    change (∑ c : Fin 4, ∑ k : G, block r1 c i k * block r2 c j k) = _
    have hsum_blk : (∑ c : Fin 4, ∑ k : G, block r1 c i k * block r2 c j k) =
        (∑ c : Fin 4, (block r1 c * (block r2 c).transpose)) i j := by
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply]
    rw [hsum_blk]
    by_cases hle : r1 ≤ r2
    · simpa [Prod.mk.injEq] using hupper r1 r2 hle i j
    · have hle' : r2 ≤ r1 := le_of_not_ge hle
      rw [hsym_gram r1 r2 i j]
      have hu := hupper r2 r1 hle' j i
      have hne : r1 ≠ r2 := fun h => hle (le_of_eq h)
      simpa [hne, hne.symm, Prod.mk.injEq] using hu
  exact reindex_witness hcard M hM_pm hM_gram

private lemma cooper_wallis_witness (t m : ℕ) (ht : 0 < t) (hm : 0 < m)
    (T0 T1 T2 T3 : List ℤ) (W0 W1 W2 W3 : List Bool)
    (hT_part : (List.range t).all (fun j =>
      decide (|T0.getD j 0| + |T1.getD j 0| + |T2.getD j 0| + |T3.getD j 0| = 1)) = true)
    (hT_paf : (List.range t).all (fun s =>
      decide (s = 0 ∨ (List.range t).foldl (fun acc j =>
        acc + T0.getD j 0 * T0.getD ((j + s) % t) 0 +
          T1.getD j 0 * T1.getD ((j + s) % t) 0 +
          T2.getD j 0 * T2.getD ((j + s) % t) 0 +
          T3.getD j 0 * T3.getD ((j + s) % t) 0) 0 = 0)) = true)
    (hW_sym : (List.range m).all (fun j =>
      decide (W0.getD ((m - j) % m) false = W0.getD j false ∧
        W1.getD ((m - j) % m) false = W1.getD j false ∧
        W2.getD ((m - j) % m) false = W2.getD j false ∧
        W3.getD ((m - j) % m) false = W3.getD j false)) = true)
    (hW_paf : (List.range m).all (fun s =>
      decide (s = 0 ∨ (List.range m).foldl (fun acc j =>
        acc + (if W0.getD j false then (1 : ℤ) else -1) * (if W0.getD ((j + s) % m) false then 1 else -1) +
          (if W1.getD j false then (1 : ℤ) else -1) * (if W1.getD ((j + s) % m) false then 1 else -1) +
          (if W2.getD j false then (1 : ℤ) else -1) * (if W2.getD ((j + s) % m) false then 1 else -1) +
          (if W3.getD j false then (1 : ℤ) else -1) * (if W3.getD ((j + s) % m) false then 1 else -1)) 0 = 0)) = true) :
    ∃ table : Matrix (Fin (4 * (t * m))) (Fin (4 * (t * m))) ℤ, IsHadamardMatrix table := by
  have : NeZero t := ⟨ht.ne'⟩
  have : NeZero m := ⟨hm.ne'⟩
  let T : Fin 4 → Fin t → ℤ := fun k j =>
    match k with
    | 0 => T0.getD j.val 0
    | 1 => T1.getD j.val 0
    | 2 => T2.getD j.val 0
    | 3 => T3.getD j.val 0
  let W : Fin 4 → Fin m → ℤ := fun k j =>
    match k with
    | 0 => if W0.getD j.val false then 1 else -1
    | 1 => if W1.getD j.val false then 1 else -1
    | 2 => if W2.getD j.val false then 1 else -1
    | 3 => if W3.getD j.val false then 1 else -1
  have hT_abs : ∀ j : Fin t, |T 0 j| + |T 1 j| + |T 2 j| + |T 3 j| = 1 := by
    intro j
    exact of_decide_eq_true (List.all_eq_true.mp hT_part j.val (List.mem_range.mpr j.isLt))
  have hT_sq_sum : ∀ j : Fin t, ∑ k : Fin 4, T k j * T k j = 1 := by
    intro j
    have h := hT_abs j
    have ha0 := abs_nonneg (T 0 j)
    have ha1 := abs_nonneg (T 1 j)
    have ha2 := abs_nonneg (T 2 j)
    have ha3 := abs_nonneg (T 3 j)
    rw [Fin.sum_univ_four]
    have h0 : |T 0 j| ≤ 1 := by omega
    have h1 : |T 1 j| ≤ 1 := by omega
    have h2 : |T 2 j| ≤ 1 := by omega
    have h3 : |T 3 j| ≤ 1 := by omega
    have hsq : ∀ x : ℤ, |x| ≤ 1 → x * x = |x| := by
      intro x hx
      rcases abs_cases x with ⟨hge, heq⟩ | ⟨hlt, heq⟩ <;> nlinarith
    rw [hsq _ h0, hsq _ h1, hsq _ h2, hsq _ h3, h]
  have hT_paf_sum : ∀ d : Fin t,
      (∑ j : Fin t, ∑ k : Fin 4, T k j * T k (j + d)) = if d = 0 then (t : ℤ) else 0 := by
    intro d
    by_cases hd : d = 0
    · subst hd
      simp only [if_true, add_zero]
      calc (∑ j : Fin t, ∑ k : Fin 4, T k j * T k j)
          = ∑ j : Fin t, (1 : ℤ) := Finset.sum_congr rfl fun j _ => hT_sq_sum j
        _ = t := by simp
    · rw [if_neg hd]
      have hd_ne : d.val ≠ 0 := fun h => hd (Fin.ext h)
      have hrow := of_decide_eq_true (List.all_eq_true.mp hT_paf d.val (List.mem_range.mpr d.isLt))
      have hsum0 := hrow.resolve_left hd_ne
      simp only [add_assoc] at hsum0
      rw [foldl_add_eq_sum] at hsum0
      convert hsum0 using 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fin.sum_univ_four]
      have hadd : (j + d).val = (j.val + d.val) % t := fin_add_val j d.val d.isLt
      simp only [T, hadd]
      ring
  have hW_pm : ∀ k : Fin 4, ∀ j : Fin m, W k j = 1 ∨ W k j = -1 := by
    intro k j
    fin_cases k <;> dsimp [W] <;> split_ifs <;> simp
  have hW_symm : ∀ k : Fin 4, ∀ j : Fin m, W k (-j) = W k j := by
    intro k j
    have hrow := of_decide_eq_true (List.all_eq_true.mp hW_sym j.val (List.mem_range.mpr j.isLt))
    have hneg : (-j).val = (m - j.val) % m := fin_neg_val j
    fin_cases k <;> simp only [W, hneg]
    · rw [hrow.1]
    · rw [hrow.2.1]
    · rw [hrow.2.2.1]
    · rw [hrow.2.2.2]
  have hW_paf_sum : ∀ d : Fin m,
      (∑ j : Fin m, ∑ l : Fin 4, W l j * W l (j + d)) = if d = 0 then (4 * m : ℤ) else 0 := by
    intro d
    by_cases hd : d = 0
    · subst hd
      simp only [if_true, add_zero]
      have hsq : ∀ l : Fin 4, ∀ j : Fin m, W l j * W l j = 1 := by
        intro l j
        rcases hW_pm l j with h | h <;> rw [h] <;> norm_num
      have hinner : ∀ j : Fin m, ∑ l : Fin 4, W l j * W l j = 4 := by
        intro j
        rw [Fin.sum_univ_four, hsq 0 j, hsq 1 j, hsq 2 j, hsq 3 j]
        norm_num
      calc ∑ j : Fin m, ∑ l : Fin 4, W l j * W l j
          = ∑ j : Fin m, (4 : ℤ) := Finset.sum_congr rfl fun j _ => hinner j
        _ = 4 * m := by simp; ring
    · rw [if_neg hd]
      have hd_ne : d.val ≠ 0 := fun h => hd (Fin.ext h)
      have hrow := of_decide_eq_true (List.all_eq_true.mp hW_paf d.val (List.mem_range.mpr d.isLt))
      have hsum0 := hrow.resolve_left hd_ne
      simp only [add_assoc] at hsum0
      rw [foldl_add_eq_sum] at hsum0
      convert hsum0 using 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fin.sum_univ_four]
      have hadd : (j + d).val = (j.val + d.val) % m := fin_add_val j d.val d.isLt
      simp only [W, hadd]
      ring
  let G := Fin t × Fin m
  let X : G → ℤ := fun d => T 0 d.1 * W 0 d.2 + T 1 d.1 * W 1 d.2 + T 2 d.1 * W 2 d.2 + T 3 d.1 * W 3 d.2
  let Y : G → ℤ := fun d => -(T 0 d.1 * W 1 d.2) + T 1 d.1 * W 0 d.2 - T 2 d.1 * W 3 d.2 + T 3 d.1 * W 2 d.2
  let Z : G → ℤ := fun d => -(T 0 d.1 * W 2 d.2) + T 1 d.1 * W 3 d.2 + T 2 d.1 * W 0 d.2 - T 3 d.1 * W 1 d.2
  let U : G → ℤ := fun d => -(T 0 d.1 * W 3 d.2) - T 1 d.1 * W 2 d.2 + T 2 d.1 * W 1 d.2 + T 3 d.1 * W 0 d.2
  have hT_one_nonzero : ∀ d1 : Fin t,
      (T 0 d1 = 1 ∨ T 0 d1 = -1) ∧ T 1 d1 = 0 ∧ T 2 d1 = 0 ∧ T 3 d1 = 0 ∨
      T 0 d1 = 0 ∧ (T 1 d1 = 1 ∨ T 1 d1 = -1) ∧ T 2 d1 = 0 ∧ T 3 d1 = 0 ∨
      T 0 d1 = 0 ∧ T 1 d1 = 0 ∧ (T 2 d1 = 1 ∨ T 2 d1 = -1) ∧ T 3 d1 = 0 ∨
      T 0 d1 = 0 ∧ T 1 d1 = 0 ∧ T 2 d1 = 0 ∧ (T 3 d1 = 1 ∨ T 3 d1 = -1) := by
    intro d1
    have h := hT_abs d1
    rcases abs_cases (T 0 d1) with ⟨_, h0⟩ | ⟨_, h0⟩ <;>
    rcases abs_cases (T 1 d1) with ⟨_, h1⟩ | ⟨_, h1⟩ <;>
    rcases abs_cases (T 2 d1) with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
    rcases abs_cases (T 3 d1) with ⟨_, h3⟩ | ⟨_, h3⟩ <;> omega
  have hpm4 : ∀ d : G,
      (X d = 1 ∨ X d = -1) ∧ (Y d = 1 ∨ Y d = -1) ∧
      (Z d = 1 ∨ Z d = -1) ∧ (U d = 1 ∨ U d = -1) := by
    intro d
    rcases hT_one_nonzero d.1 with
      ⟨ht0, ht1, ht2, ht3⟩ | ⟨ht0, ht1, ht2, ht3⟩ |
      ⟨ht0, ht1, ht2, ht3⟩ | ⟨ht0, ht1, ht2, ht3⟩
    · rcases ht0 with h | h <;>
      simp only [X, Y, Z, U, h, ht1, ht2, ht3, zero_mul, add_zero, sub_zero, one_mul, neg_one_mul, neg_neg]
      · exact ⟨hW_pm 0 d.2, sign_neg (hW_pm 1 d.2), sign_neg (hW_pm 2 d.2), sign_neg (hW_pm 3 d.2)⟩
      · exact ⟨sign_neg (hW_pm 0 d.2), hW_pm 1 d.2, hW_pm 2 d.2, hW_pm 3 d.2⟩
    · rcases ht1 with h | h <;>
      simp only [X, Y, Z, U, h, ht0, ht2, ht3, zero_mul, add_zero, zero_add, sub_zero, zero_sub,
        neg_zero, one_mul, neg_one_mul, neg_neg]
      · exact ⟨hW_pm 1 d.2, hW_pm 0 d.2, hW_pm 3 d.2, sign_neg (hW_pm 2 d.2)⟩
      · exact ⟨sign_neg (hW_pm 1 d.2), sign_neg (hW_pm 0 d.2), sign_neg (hW_pm 3 d.2), hW_pm 2 d.2⟩
    · rcases ht2 with h | h <;>
      simp only [X, Y, Z, U, h, ht0, ht1, ht3, zero_mul, add_zero, zero_add, sub_zero, zero_sub,
        neg_zero, one_mul, neg_one_mul, neg_neg]
      · exact ⟨hW_pm 2 d.2, sign_neg (hW_pm 3 d.2), hW_pm 0 d.2, hW_pm 1 d.2⟩
      · exact ⟨sign_neg (hW_pm 2 d.2), hW_pm 3 d.2, sign_neg (hW_pm 0 d.2), sign_neg (hW_pm 1 d.2)⟩
    · rcases ht3 with h | h <;>
      simp only [X, Y, Z, U, h, ht0, ht1, ht2, zero_mul, add_zero, zero_add, sub_zero, zero_sub,
        neg_zero, one_mul, neg_one_mul, neg_neg]
      · exact ⟨hW_pm 3 d.2, hW_pm 2 d.2, sign_neg (hW_pm 1 d.2), hW_pm 0 d.2⟩
      · exact ⟨sign_neg (hW_pm 3 d.2), sign_neg (hW_pm 2 d.2), hW_pm 1 d.2, sign_neg (hW_pm 0 d.2)⟩
  have hW_cross : ∀ (a b : Fin 4) (d2 : Fin m),
      ∑ u2 : Fin m, W a u2 * W b (u2 + d2) = ∑ u2 : Fin m, W b u2 * W a (u2 + d2) := by
    intro a b d2
    have hinv : ∀ u : Fin m, -(-(u + d2) + d2) = u := fun u => by abel
    let e : Fin m ≃ Fin m := ⟨fun u => -(u + d2), fun v => -(v + d2), hinv, hinv⟩
    rw [← Equiv.sum_comp e (fun v => W b v * W a (v + d2))]
    refine Finset.sum_congr rfl fun u2 _ => ?_
    change W a u2 * W b (u2 + d2) = W b (-(u2 + d2)) * W a (-(u2 + d2) + d2)
    rw [show -(u2 + d2) + d2 = -u2 by abel, hW_symm b (u2 + d2), hW_symm a u2, mul_comm]
  have hdiag_sum : ∀ d : G,
      (∑ u : G, (X u * X (u + d) + Y u * Y (u + d) + Z u * Z (u + d) + U u * U (u + d))) =
        if d = 0 then (4 * (t * m) : ℤ) else 0 := by
    intro d
    rcases d with ⟨d1, d2⟩
    rw [Fintype.sum_prod_type]
    change (∑ u1 : Fin t, ∑ u2 : Fin m, (X (u1, u2) * X (u1 + d1, u2 + d2) +
      Y (u1, u2) * Y (u1 + d1, u2 + d2) + Z (u1, u2) * Z (u1 + d1, u2 + d2) +
      U (u1, u2) * U (u1 + d1, u2 + d2))) = _
    have hcross : ∀ u1 : Fin t,
        (∑ u2 : Fin m, (X (u1, u2) * X (u1 + d1, u2 + d2) + Y (u1, u2) * Y (u1 + d1, u2 + d2) +
          Z (u1, u2) * Z (u1 + d1, u2 + d2) + U (u1, u2) * U (u1 + d1, u2 + d2))) =
        (∑ k : Fin 4, T k u1 * T k (u1 + d1)) * (∑ l : Fin 4, ∑ u2 : Fin m, W l u2 * W l (u2 + d2)) := by
      intro u1
      have hpt : ∀ u2 : Fin m,
          X (u1, u2) * X (u1 + d1, u2 + d2) + Y (u1, u2) * Y (u1 + d1, u2 + d2) +
            Z (u1, u2) * Z (u1 + d1, u2 + d2) + U (u1, u2) * U (u1 + d1, u2 + d2) =
          (T 0 u1 * T 0 (u1 + d1) + T 1 u1 * T 1 (u1 + d1) +
            T 2 u1 * T 2 (u1 + d1) + T 3 u1 * T 3 (u1 + d1)) *
            (W 0 u2 * W 0 (u2 + d2) + W 1 u2 * W 1 (u2 + d2) +
              W 2 u2 * W 2 (u2 + d2) + W 3 u2 * W 3 (u2 + d2)) +
          (T 0 u1 * T 1 (u1 + d1) - T 1 u1 * T 0 (u1 + d1)) *
            ((W 0 u2 * W 1 (u2 + d2) - W 1 u2 * W 0 (u2 + d2)) -
             (W 2 u2 * W 3 (u2 + d2) - W 3 u2 * W 2 (u2 + d2))) +
          (T 2 u1 * T 3 (u1 + d1) - T 3 u1 * T 2 (u1 + d1)) *
            ((W 2 u2 * W 3 (u2 + d2) - W 3 u2 * W 2 (u2 + d2)) -
             (W 0 u2 * W 1 (u2 + d2) - W 1 u2 * W 0 (u2 + d2))) +
          (T 0 u1 * T 2 (u1 + d1) - T 2 u1 * T 0 (u1 + d1)) *
            ((W 0 u2 * W 2 (u2 + d2) - W 2 u2 * W 0 (u2 + d2)) +
             (W 1 u2 * W 3 (u2 + d2) - W 3 u2 * W 1 (u2 + d2))) +
          (T 1 u1 * T 3 (u1 + d1) - T 3 u1 * T 1 (u1 + d1)) *
            ((W 1 u2 * W 3 (u2 + d2) - W 3 u2 * W 1 (u2 + d2)) +
             (W 0 u2 * W 2 (u2 + d2) - W 2 u2 * W 0 (u2 + d2))) +
          (T 0 u1 * T 3 (u1 + d1) - T 3 u1 * T 0 (u1 + d1)) *
            ((W 0 u2 * W 3 (u2 + d2) - W 3 u2 * W 0 (u2 + d2)) -
             (W 1 u2 * W 2 (u2 + d2) - W 2 u2 * W 1 (u2 + d2))) +
          (T 1 u1 * T 2 (u1 + d1) - T 2 u1 * T 1 (u1 + d1)) *
            ((W 1 u2 * W 2 (u2 + d2) - W 2 u2 * W 1 (u2 + d2)) -
             (W 0 u2 * W 3 (u2 + d2) - W 3 u2 * W 0 (u2 + d2))) := by
        intro u2
        dsimp only [X, Y, Z, U]
        ring
      simp_rw [hpt]
      simp only [Finset.sum_add_distrib]
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [hW_cross 0 1 d2, hW_cross 2 3 d2, hW_cross 0 2 d2, hW_cross 1 3 d2,
        hW_cross 0 3 d2, hW_cross 1 2 d2]
      simp only [sub_self, mul_zero, add_zero, Fin.sum_univ_four]
    simp_rw [hcross]
    rw [← Finset.sum_mul, hT_paf_sum d1]
    have hW_comm : (∑ l : Fin 4, ∑ u2 : Fin m, W l u2 * W l (u2 + d2)) =
        ∑ u2 : Fin m, ∑ l : Fin 4, W l u2 * W l (u2 + d2) := Finset.sum_comm
    rw [hW_comm, hW_paf_sum d2]
    change _ = if ((d1, d2) : Fin t × Fin m) = (0, 0) then (4 * (t * m) : ℤ) else 0
    simp only [Prod.mk.injEq]
    by_cases h1 : d1 = 0 <;> by_cases h2 : d2 = 0
    · simp only [h1, h2, and_self, if_true]
      ring
    · simp [h1, h2]
    · simp [h1]
    · simp [h1]
  exact goethals_seidel_hadamard (4 * (t * m)) (by simp [G]) X Y Z U hpm4 hdiag_sum

private lemma W_9_build (t : ℕ) (ht : 0 < t) (T0 T1 T2 T3 : List ℤ)
    (hT_part : (List.range t).all (fun j =>
      decide (|T0.getD j 0| + |T1.getD j 0| + |T2.getD j 0| + |T3.getD j 0| = 1)) = true)
    (hT_paf : (List.range t).all (fun s =>
      decide (s = 0 ∨ (List.range t).foldl (fun acc j =>
        acc + T0.getD j 0 * T0.getD ((j + s) % t) 0 +
          T1.getD j 0 * T1.getD ((j + s) % t) 0 +
          T2.getD j 0 * T2.getD ((j + s) % t) 0 +
          T3.getD j 0 * T3.getD ((j + s) % t) 0) 0 = 0)) = true) :
    ∃ table : Matrix (Fin (4 * (t * 9))) (Fin (4 * (t * 9))) ℤ, IsHadamardMatrix table :=
  cooper_wallis_witness t 9 ht (by decide) T0 T1 T2 T3
    [true, false, true, true, false, false, true, true, false]
    [true, true, false, true, false, false, true, false, true]
    [true, true, false, false, false, false, false, false, true]
    [true, true, false, true, true, true, true, false, true]
    hT_part hT_paf (by decide +kernel) (by decide +kernel)

private lemma W_13_build (t : ℕ) (ht : 0 < t) (T0 T1 T2 T3 : List ℤ)
    (hT_part : (List.range t).all (fun j =>
      decide (|T0.getD j 0| + |T1.getD j 0| + |T2.getD j 0| + |T3.getD j 0| = 1)) = true)
    (hT_paf : (List.range t).all (fun s =>
      decide (s = 0 ∨ (List.range t).foldl (fun acc j =>
        acc + T0.getD j 0 * T0.getD ((j + s) % t) 0 +
          T1.getD j 0 * T1.getD ((j + s) % t) 0 +
          T2.getD j 0 * T2.getD ((j + s) % t) 0 +
          T3.getD j 0 * T3.getD ((j + s) % t) 0) 0 = 0)) = true) :
    ∃ table : Matrix (Fin (4 * (t * 13))) (Fin (4 * (t * 13))) ℤ, IsHadamardMatrix table :=
  cooper_wallis_witness t 13 ht (by decide) T0 T1 T2 T3
    [true, false, true, false, false, true, true, true, true, false, false, true, false]
    [true, false, true, true, false, false, true, true, false, false, true, true, false]
    [true, true, true, false, true, false, false, false, false, true, false, true, true]
    [true, false, false, false, false, false, true, true, false, false, false, false, false]
    hT_part hT_paf (by decide +kernel) (by decide +kernel)

private lemma W_17_build (t : ℕ) (ht : 0 < t) (T0 T1 T2 T3 : List ℤ)
    (hT_part : (List.range t).all (fun j =>
      decide (|T0.getD j 0| + |T1.getD j 0| + |T2.getD j 0| + |T3.getD j 0| = 1)) = true)
    (hT_paf : (List.range t).all (fun s =>
      decide (s = 0 ∨ (List.range t).foldl (fun acc j =>
        acc + T0.getD j 0 * T0.getD ((j + s) % t) 0 +
          T1.getD j 0 * T1.getD ((j + s) % t) 0 +
          T2.getD j 0 * T2.getD ((j + s) % t) 0 +
          T3.getD j 0 * T3.getD ((j + s) % t) 0) 0 = 0)) = true) :
    ∃ table : Matrix (Fin (4 * (t * 17))) (Fin (4 * (t * 17))) ℤ, IsHadamardMatrix table :=
  cooper_wallis_witness t 17 ht (by decide) T0 T1 T2 T3
    [true, false, false, true, false, true, true, true, false, false, true, true, true, false, true, false, false]
    [true, true, false, false, false, true, false, false, true, true, false, false, true, false, false, false, true]
    [true, false, true, true, true, false, false, false, false, false, false, false, false, true, true, true, false]
    [true, false, false, true, false, true, false, false, false, false, false, false, true, false, true, false, false]
    hT_part hT_paf (by decide +kernel) (by decide +kernel)

private lemma W_19_build (t : ℕ) (ht : 0 < t) (T0 T1 T2 T3 : List ℤ)
    (hT_part : (List.range t).all (fun j =>
      decide (|T0.getD j 0| + |T1.getD j 0| + |T2.getD j 0| + |T3.getD j 0| = 1)) = true)
    (hT_paf : (List.range t).all (fun s =>
      decide (s = 0 ∨ (List.range t).foldl (fun acc j =>
        acc + T0.getD j 0 * T0.getD ((j + s) % t) 0 +
          T1.getD j 0 * T1.getD ((j + s) % t) 0 +
          T2.getD j 0 * T2.getD ((j + s) % t) 0 +
          T3.getD j 0 * T3.getD ((j + s) % t) 0) 0 = 0)) = true) :
    ∃ table : Matrix (Fin (4 * (t * 19))) (Fin (4 * (t * 19))) ℤ, IsHadamardMatrix table :=
  cooper_wallis_witness t 19 ht (by decide) T0 T1 T2 T3
    [true, false, false, true, false, false, true, true, true, false, false, true, true, true, false, false, true, false, false]
    [true, false, false, false, true, true, true, true, false, false, false, false, true, true, true, true, false, false, false]
    [true, true, false, true, false, true, false, false, false, false, false, false, false, false, true, false, true, false, true]
    [true, false, true, true, false, true, true, true, false, true, true, false, true, true, true, false, true, true, false]
    hT_part hT_paf (by decide +kernel) (by decide +kernel)

private lemma W_21_build (t : ℕ) (ht : 0 < t) (T0 T1 T2 T3 : List ℤ)
    (hT_part : (List.range t).all (fun j =>
      decide (|T0.getD j 0| + |T1.getD j 0| + |T2.getD j 0| + |T3.getD j 0| = 1)) = true)
    (hT_paf : (List.range t).all (fun s =>
      decide (s = 0 ∨ (List.range t).foldl (fun acc j =>
        acc + T0.getD j 0 * T0.getD ((j + s) % t) 0 +
          T1.getD j 0 * T1.getD ((j + s) % t) 0 +
          T2.getD j 0 * T2.getD ((j + s) % t) 0 +
          T3.getD j 0 * T3.getD ((j + s) % t) 0) 0 = 0)) = true) :
    ∃ table : Matrix (Fin (4 * (t * 21))) (Fin (4 * (t * 21))) ℤ, IsHadamardMatrix table :=
  cooper_wallis_witness t 21 ht (by decide) T0 T1 T2 T3
    [true, false, false, true, true, true, true, false, false, false, true, true, false, false, false, true, true, true, true, false, false]
    [true, true, false, false, true, false, true, false, true, true, false, false, true, true, false, true, false, true, false, false, true]
    [true, true, true, true, false, true, false, false, false, true, false, false, true, false, false, false, true, false, true, true, true]
    [true, true, false, true, true, true, true, true, false, true, false, false, true, false, true, true, true, true, true, false, true]
    hT_part hT_paf (by decide +kernel) (by decide +kernel)

private lemma W_23_build (t : ℕ) (ht : 0 < t) (T0 T1 T2 T3 : List ℤ)
    (hT_part : (List.range t).all (fun j =>
      decide (|T0.getD j 0| + |T1.getD j 0| + |T2.getD j 0| + |T3.getD j 0| = 1)) = true)
    (hT_paf : (List.range t).all (fun s =>
      decide (s = 0 ∨ (List.range t).foldl (fun acc j =>
        acc + T0.getD j 0 * T0.getD ((j + s) % t) 0 +
          T1.getD j 0 * T1.getD ((j + s) % t) 0 +
          T2.getD j 0 * T2.getD ((j + s) % t) 0 +
          T3.getD j 0 * T3.getD ((j + s) % t) 0) 0 = 0)) = true) :
    ∃ table : Matrix (Fin (4 * (t * 23))) (Fin (4 * (t * 23))) ℤ, IsHadamardMatrix table :=
  cooper_wallis_witness t 23 ht (by decide) T0 T1 T2 T3
    [true, false, true, true, true, false, false, true, true, false, true, false, false, true, false, true, true, false, false, true, true, true, false]
    [true, false, true, false, false, true, true, true, true, true, false, false, false, false, true, true, true, true, true, false, false, true, false]
    [true, false, false, true, true, false, true, false, true, false, false, false, false, false, false, true, false, true, false, true, true, false, false]
    [true, true, true, true, true, false, true, true, false, false, false, true, true, false, false, false, true, true, false, true, true, true, true]
    hT_part hT_paf (by decide +kernel) (by decide +kernel)

private lemma W_29_build (t : ℕ) (ht : 0 < t) (T0 T1 T2 T3 : List ℤ)
    (hT_part : (List.range t).all (fun j =>
      decide (|T0.getD j 0| + |T1.getD j 0| + |T2.getD j 0| + |T3.getD j 0| = 1)) = true)
    (hT_paf : (List.range t).all (fun s =>
      decide (s = 0 ∨ (List.range t).foldl (fun acc j =>
        acc + T0.getD j 0 * T0.getD ((j + s) % t) 0 +
          T1.getD j 0 * T1.getD ((j + s) % t) 0 +
          T2.getD j 0 * T2.getD ((j + s) % t) 0 +
          T3.getD j 0 * T3.getD ((j + s) % t) 0) 0 = 0)) = true) :
    ∃ table : Matrix (Fin (4 * (t * 29))) (Fin (4 * (t * 29))) ℤ, IsHadamardMatrix table :=
  cooper_wallis_witness t 29 ht (by decide) T0 T1 T2 T3
    [true, true, false, true, true, true, false, false, true, false, true, true, false, false, false, false, false, false, true, true, false, true, false, false, true, true, true, false, true]
    [true, false, false, true, true, true, false, false, true, true, false, true, false, false, false, false, false, false, true, false, true, true, false, false, true, true, true, false, false]
    [true, true, false, true, false, true, true, true, false, true, true, false, true, false, false, false, false, true, false, true, true, false, true, true, true, false, true, false, true]
    [true, true, true, false, true, false, false, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, false, false, true, false, true, true]
    hT_part hT_paf (by decide +kernel) (by decide +kernel)

private lemma had_23 : ∃ table : Matrix (Fin (4 * 23)) (Fin (4 * 23)) ℤ, IsHadamardMatrix table := by
  simpa using W_23_build 1 (by decide) [1] [0] [0] [0] (by decide +kernel) (by decide +kernel)

private lemma had_29 : ∃ table : Matrix (Fin (4 * 29)) (Fin (4 * 29)) ℤ, IsHadamardMatrix table := by
  simpa using W_29_build 1 (by decide) [1] [0] [0] [0] (by decide +kernel) (by decide +kernel)

private lemma had_39 : ∃ table : Matrix (Fin (4 * 39)) (Fin (4 * 39)) ℤ, IsHadamardMatrix table := by
  simpa using W_13_build 3 (by decide)
    [1, 0, 0] [0, 1, 0] [0, 0, 1] [0, 0, 0] (by decide +kernel) (by decide +kernel)

private lemma had_65 : ∃ table : Matrix (Fin (4 * 65)) (Fin (4 * 65)) ℤ, IsHadamardMatrix table := by
  simpa using W_13_build 5 (by decide)
    [1, 0, 0, 0, 0] [0, 1, -1, 0, 0] [0, 0, 0, 1, 1] [0, 0, 0, 0, 0] (by decide +kernel) (by decide +kernel)

private lemma had_81 : ∃ table : Matrix (Fin (4 * 81)) (Fin (4 * 81)) ℤ, IsHadamardMatrix table := by
  simpa using W_9_build 9 (by decide)
    [-1, 0, 0, 0, 0, 1, 0, 0, -1] [0, 0, 0, 0, 0, 0, 0, 0, 0]
    [0, -1, 1, 0, -1, 0, -1, 0, 0] [0, 0, 0, -1, 0, 0, 0, -1, 0]
    (by decide +kernel) (by decide +kernel)

private lemma had_119 : ∃ table : Matrix (Fin (4 * 119)) (Fin (4 * 119)) ℤ, IsHadamardMatrix table := by
  simpa using W_17_build 7 (by decide)
    [-1, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 1, -1, -1]
    [0, -1, 0, -1, 0, 0, 0] [0, 0, -1, 0, 0, 0, 0]
    (by decide +kernel) (by decide +kernel)

private lemma had_133 : ∃ table : Matrix (Fin (4 * 133)) (Fin (4 * 133)) ℤ, IsHadamardMatrix table := by
  simpa using W_19_build 7 (by decide)
    [-1, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 1, -1, -1]
    [0, -1, 0, -1, 0, 0, 0] [0, 0, -1, 0, 0, 0, 0]
    (by decide +kernel) (by decide +kernel)

private lemma had_153 : ∃ table : Matrix (Fin (4 * 153)) (Fin (4 * 153)) ℤ, IsHadamardMatrix table := by
  simpa using W_17_build 9 (by decide)
    [-1, 0, 0, 0, 0, 1, 0, 0, -1] [0, 0, 0, 0, 0, 0, 0, 0, 0]
    [0, -1, 1, 0, -1, 0, -1, 0, 0] [0, 0, 0, -1, 0, 0, 0, -1, 0]
    (by decide +kernel) (by decide +kernel)

private lemma had_189 : ∃ table : Matrix (Fin (4 * 189)) (Fin (4 * 189)) ℤ, IsHadamardMatrix table := by
  simpa using W_21_build 9 (by decide)
    [-1, 0, 0, 0, 0, 1, 0, 0, -1] [0, 0, 0, 0, 0, 0, 0, 0, 0]
    [0, -1, 1, 0, -1, 0, -1, 0, 0] [0, 0, 0, -1, 0, 0, 0, -1, 0]
    (by decide +kernel) (by decide +kernel)

private lemma had_209 : ∃ table : Matrix (Fin (4 * 209)) (Fin (4 * 209)) ℤ, IsHadamardMatrix table := by
  simpa using W_19_build 11 (by decide)
    [-1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0] [0, -1, 1, 0, 0, 0, -1, 0, 0, 0, 0]
    [0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 1] [0, 0, 0, 0, 0, -1, 0, 0, -1, -1, 0]
    (by decide +kernel) (by decide +kernel)

private lemma had_247 : ∃ table : Matrix (Fin (4 * 247)) (Fin (4 * 247)) ℤ, IsHadamardMatrix table := by
  simpa using W_19_build 13 (by decide)
    [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0] [0, -1, 0, 0, 0, -1, 1, 0, 0, 0, -1, 1, 0]
    [0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0] [-1, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1]
    (by decide +kernel) (by decide +kernel)

private lemma had_253 : ∃ table : Matrix (Fin (4 * 253)) (Fin (4 * 253)) ℤ, IsHadamardMatrix table := by
  simpa using W_23_build 11 (by decide)
    [-1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0] [0, -1, 1, 0, 0, 0, -1, 0, 0, 0, 0]
    [0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 1] [0, 0, 0, 0, 0, -1, 0, 0, -1, -1, 0]
    (by decide +kernel) (by decide +kernel)

private lemma had_299 : ∃ table : Matrix (Fin (4 * 299)) (Fin (4 * 299)) ℤ, IsHadamardMatrix table := by
  simpa using W_23_build 13 (by decide)
    [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0] [0, -1, 0, 0, 0, -1, 1, 0, 0, 0, -1, 1, 0]
    [0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0] [-1, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1]
    (by decide +kernel) (by decide +kernel)

private lemma had_319 : ∃ table : Matrix (Fin (4 * 319)) (Fin (4 * 319)) ℤ, IsHadamardMatrix table := by
  simpa using W_29_build 11 (by decide)
    [-1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0] [0, -1, 1, 0, 0, 0, -1, 0, 0, 0, 0]
    [0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 1] [0, 0, 0, 0, 0, -1, 0, 0, -1, -1, 0]
    (by decide +kernel) (by decide +kernel)

private lemma had_345 : ∃ table : Matrix (Fin (4 * 345)) (Fin (4 * 345)) ℤ, IsHadamardMatrix table := by
  simpa using W_23_build 15 (by decide)
    [1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1, 0]
    [0, -1, 0, 0, 0, 0, 1, 0, 0, -1, 0, -1, -1, 0, 0]
    [0, 0, 0, -1, 1, 0, 0, 0, -1, 0, 1, 0, 0, 0, -1]
    [0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    (by decide +kernel) (by decide +kernel)

private lemma had_361 : ∃ table : Matrix (Fin (4 * 361)) (Fin (4 * 361)) ℤ, IsHadamardMatrix table := by
  simpa using W_19_build 19 (by decide)
    [0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 1]
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0]
    [1, 0, 0, 0, 0, 0, 1, -1, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0]
    [0, 0, -1, -1, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]
    (by decide +kernel) (by decide +kernel)

private lemma had_377 : ∃ table : Matrix (Fin (4 * 377)) (Fin (4 * 377)) ℤ, IsHadamardMatrix table := by
  simpa using W_29_build 13 (by decide)
    [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0] [0, -1, 0, 0, 0, -1, 1, 0, 0, 0, -1, 1, 0]
    [0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0] [-1, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1]
    (by decide +kernel) (by decide +kernel)

private lemma had_391 : ∃ table : Matrix (Fin (4 * 391)) (Fin (4 * 391)) ℤ, IsHadamardMatrix table := by
  simpa using W_23_build 17 (by decide)
    [0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0]
    [0, 1, 0, 0, 0, 1, 0, 1, 0, 1, -1, 0, 1, 0, -1, 0, 0]
    [1, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0, -1, 0, 0, 1]
    [0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]
    (by decide +kernel) (by decide +kernel)

private lemma had_435 : ∃ table : Matrix (Fin (4 * 435)) (Fin (4 * 435)) ℤ, IsHadamardMatrix table := by
  simpa using W_29_build 15 (by decide)
    [1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1, 0]
    [0, -1, 0, 0, 0, 0, 1, 0, 0, -1, 0, -1, -1, 0, 0]
    [0, 0, 0, -1, 1, 0, 0, 0, -1, 0, 1, 0, 0, 0, -1]
    [0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    (by decide +kernel) (by decide +kernel)

private lemma had_493 : ∃ table : Matrix (Fin (4 * 493)) (Fin (4 * 493)) ℤ, IsHadamardMatrix table := by
  simpa using W_29_build 17 (by decide)
    [0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0]
    [0, 1, 0, 0, 0, 1, 0, 1, 0, 1, -1, 0, 1, 0, -1, 0, 0]
    [1, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0, -1, 0, 0, 1]
    [0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]
    (by decide +kernel) (by decide +kernel)

private lemma small_odd_lt43 (n : ℕ) (hlt : n < 43) (hodd : Odd n)
    (hnp4 : ¬ IsPrimePow (4 * n - 1)) (hnp2 : ¬ IsPrimePow (2 * n - 1)) :
    n = 23 ∨ n = 29 ∨ n = 39 := by
  rcases hodd with ⟨k, rfl⟩
  have hk : k < 21 := by omega
  interval_cases k
  all_goals norm_num at hnp4 hnp2 ⊢
  all_goals
    first
    | simp
    | (refine absurd (Nat.Prime.isPrimePow ?_) hnp4; solve | norm_num)
    | (refine absurd (Nat.Prime.isPrimePow ?_) hnp2; solve | norm_num)
    | exact absurd ⟨5, 2, Nat.Prime.prime (by norm_num), by decide, rfl⟩ hnp2
    | exact absurd ⟨7, 2, Nat.Prime.prime (by norm_num), by decide, rfl⟩ hnp2

end Helpers

def H1 : Prop := ∀ index : Fin 167, 42 < index.val → Odd index.val →
  index.val ≠ 65 → index.val ≠ 81 → index.val ≠ 119 → index.val ≠ 133 → index.val ≠ 153 →
  ¬ IsPrimePow (4 * index.val - 1) → ¬ IsPrimePow (2 * index.val - 1) →
  ∃ table : Matrix (Fin (4 * index.val)) (Fin (4 * index.val)) ℤ, IsHadamardMatrix table

def H2 : Prop := ∃ table : Matrix (Fin (4 * 167)) (Fin (4 * 167)) ℤ, IsHadamardMatrix table

def H3 : Prop := ∀ index : Fin 501, 167 < index.val → Odd index.val →
  index.val ≠ 189 → index.val ≠ 209 → index.val ≠ 247 → index.val ≠ 253 →
  index.val ≠ 299 → index.val ≠ 319 → index.val ≠ 345 → index.val ≠ 361 →
  index.val ≠ 377 → index.val ≠ 391 → index.val ≠ 435 → index.val ≠ 493 →
  ¬ IsPrimePow (4 * index.val - 1) → ¬ IsPrimePow (2 * index.val - 1) →
  ∃ table : Matrix (Fin (4 * index.val)) (Fin (4 * index.val)) ℤ, IsHadamardMatrix table

def H4 : Prop := ∀ index : ℕ, 500 < index → Odd index →
  ¬ IsPrimePow (4 * index - 1) → ¬ IsPrimePow (2 * index - 1) →
  ∃ table : Matrix (Fin (4 * index)) (Fin (4 * index)) ℤ, IsHadamardMatrix table

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a007299_R1.H1 := by
  intro h1 h2 h3 h4 k
  apply truncate_two k
  have hrec : ∀ n : ℕ, 0 < n →
      ∃ table : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ, IsHadamardMatrix table := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hpos
      by_cases heven : n % 2 = 0
      · have hm_pos : 0 < n / 2 := by omega
        have hm_lt : n / 2 < n := by omega
        obtain ⟨M, hM⟩ := ih (n / 2) hm_lt hm_pos
        rw [show 4 * n = 2 * (4 * (n / 2)) by omega]
        exact doubling hM
      · have hodd : Odd n := Nat.odd_iff.mpr (by omega)
        by_cases hp4 : IsPrimePow (4 * n - 1)
        · obtain ⟨hsk, _⟩ := paley_orders hp4 (by omega)
          have hmod4 : (4 * n - 1) % 4 = 3 := by omega
          rw [← show 4 * n - 1 + 1 = 4 * n by omega]
          exact hsk hmod4
        by_cases hp2 : IsPrimePow (2 * n - 1)
        · obtain ⟨_, hsym⟩ := paley_orders hp2 (by omega)
          have hmod4 : (2 * n - 1) % 4 = 1 := by
            rcases hodd with ⟨t, rfl⟩
            omega
          rw [← show 2 * (2 * n - 1 + 1) = 4 * n by omega]
          exact hsym hmod4
        by_cases h23 : n = 23
        · subst h23; exact had_23
        by_cases h29 : n = 29
        · subst h29; exact had_29
        by_cases h39 : n = 39
        · subst h39; exact had_39
        by_cases h65 : n = 65
        · subst h65; exact had_65
        by_cases h81 : n = 81
        · subst h81; exact had_81
        by_cases h119 : n = 119
        · subst h119; exact had_119
        by_cases h133 : n = 133
        · subst h133; exact had_133
        by_cases h153 : n = 153
        · subst h153; exact had_153
        by_cases h189 : n = 189
        · subst h189; exact had_189
        by_cases h209 : n = 209
        · subst h209; exact had_209
        by_cases h247 : n = 247
        · subst h247; exact had_247
        by_cases h253 : n = 253
        · subst h253; exact had_253
        by_cases h299 : n = 299
        · subst h299; exact had_299
        by_cases h319 : n = 319
        · subst h319; exact had_319
        by_cases h345 : n = 345
        · subst h345; exact had_345
        by_cases h361 : n = 361
        · subst h361; exact had_361
        by_cases h377 : n = 377
        · subst h377; exact had_377
        by_cases h391 : n = 391
        · subst h391; exact had_391
        by_cases h435 : n = 435
        · subst h435; exact had_435
        by_cases h493 : n = 493
        · subst h493; exact had_493
        by_cases hlt43 : n < 43
        · rcases small_odd_lt43 n hlt43 hodd hp4 hp2 with rfl | rfl | rfl
          · exact absurd rfl h23
          · exact absurd rfl h29
          · exact absurd rfl h39
        by_cases hlt167 : n < 167
        · exact h1 ⟨n, hlt167⟩ (by dsimp only; omega) hodd h65 h81 h119 h133 h153 hp4 hp2
        by_cases heq167 : n = 167
        · subst heq167; exact h2
        by_cases hle500 : n ≤ 500
        · exact h3 ⟨n, by omega⟩ (by dsimp only; omega) hodd h189 h209 h247 h253 h299 h319
            h345 h361 h377 h391 h435 h493 hp4 hp2
        exact h4 n (by omega) hodd hp4 hp2
  exact hrec (k + 1) (by omega)

end OMA.R_oeis_a007299_R1_H1_R1
