import OMAStatements.S_mo_406742

/- Crux:
∀ (m : ℕ) (X Y : Matrix (Fin m) (Fin m) ℚ),
  isSkew X → isSkew Y → soAdTraceForm X Y = ((m : ℚ) - 2) * soTraceForm X Y
-/

import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic

open OMA.S_mo_406742
open scoped BigOperators

private theorem skew_entry {m : ℕ} {A : Matrix (Fin m) (Fin m) ℚ}
    (hA : isSkew A) (i j : Fin m) : A j i = -A i j :=
  congrFun (congrFun hA i) j

private theorem skew_diag {m : ℕ} {A : Matrix (Fin m) (Fin m) ℚ}
    (hA : isSkew A) (i : Fin m) : A i i = 0 := by
  have h := skew_entry hA i i
  linarith

private theorem mul_diag_comm {m : ℕ} {X Y : Matrix (Fin m) (Fin m) ℚ}
    (hX : isSkew X) (hY : isSkew Y) (i : Fin m) :
    (Y * X) i i = (X * Y) i i := by
  simp only [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [skew_entry hX i j, skew_entry hY i j]
  ring

private theorem skew_basis_single {m : ℕ} (a b : Fin m) :
    skewBasis a b = Matrix.single a b 1 - Matrix.single b a 1 := by
  ext i j
  simp only [skewBasis, Matrix.of_apply, Matrix.sub_apply, Matrix.single_apply, eq_comm]

private theorem mul_unit_entry {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ)
    (i j a b : Fin m) :
    (A * Matrix.single i j (1 : ℚ)) a b = if b = j then A a i else 0 := by
  rcases eq_or_ne b j with rfl | h
  · simp [Matrix.mul_single_apply_same]
  · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ h]
    simp [h]

private theorem unit_mul_entry {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ)
    (i j a b : Fin m) :
    (Matrix.single i j (1 : ℚ) * A) a b = if a = i then A j b else 0 := by
  rcases eq_or_ne a i with rfl | h
  · simp [Matrix.single_mul_apply_same]
  · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ h]
    simp [h]

private theorem mul_unit_mul_entry {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℚ)
    (i j a b : Fin m) :
    (A * Matrix.single i j (1 : ℚ) * B) a b = A a i * B j b := by
  rw [Matrix.mul_apply]
  simp only [mul_unit_entry, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

private theorem adjoint_coefficient {m : ℕ} {X Y : Matrix (Fin m) (Fin m) ℚ}
    (hX : isSkew X) (hY : isSkew Y) (a b : Fin m) (hab : a ≠ b) :
    (lieBracket X (lieBracket Y (skewBasis a b))) a b =
      (X * Y) a a + (X * Y) b b + 2 * (X a b * Y a b) := by
  simp only [lieBracket]
  rw [mul_sub, sub_mul, ← mul_assoc X Y, ← mul_assoc X (skewBasis a b),
    mul_assoc (skewBasis a b) Y, skew_basis_single]
  simp only [mul_sub, sub_mul, Matrix.sub_apply, mul_unit_mul_entry, mul_unit_entry,
    unit_mul_entry, if_true, if_false, hab, Ne.symm hab, skew_diag hX, skew_diag hY, zero_mul,
    mul_diag_comm hX hY]
  ring

private theorem sum_upper {m : ℕ} (f : Fin m → Fin m → ℚ)
    (hs : ∀ i j, f i j = f j i) :
    2 * (∑ i, ∑ j, if i < j then f i j else 0) =
      (∑ i, ∑ j, f i j) - ∑ i, f i i := by
  have hflip : (∑ i, ∑ j, if j < i then f i j else 0) =
      ∑ i, ∑ j, if i < j then f i j else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hs j i]
  have hsplit : (∑ i, ∑ j,
      (((if i < j then f i j else 0) + (if j < i then f i j else 0)) +
        (if j = i then f i i else 0))) = ∑ i, ∑ j, f i j := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rcases lt_trichotomy i j with h | heq | h
    · simp [h, not_lt_of_ge h.le, h.ne.symm]
    · subst j
      simp
    · simp [h, not_lt_of_ge h.le, h.ne]
  simp_rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hsplit
  rw [hflip] at hsplit
  linarith only [hsplit]

private theorem sum_entries_mul_of_skew {m : ℕ} (X : Matrix (Fin m) (Fin m) ℚ)
    {Y : Matrix (Fin m) (Fin m) ℚ} (hY : isSkew Y) :
    (∑ a, ∑ b, X a b * Y a b) = -(X * Y).trace := by
  rw [Matrix.trace, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Matrix.diag_apply, Matrix.mul_apply, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro b _
  rw [skew_entry hY a b]
  ring

private theorem adjoint_trace (m : ℕ) (X Y : Matrix (Fin m) (Fin m) ℚ)
    (hX : isSkew X) (hY : isSkew Y) :
    soAdTraceForm X Y = ((m : ℚ) - 2) * soTraceForm X Y := by
  let d : Fin m → ℚ := fun a => (X * Y) a a
  let f : Fin m → Fin m → ℚ := fun a b => d a + d b + 2 * (X a b * Y a b)
  have hs (a b : Fin m) : f a b = f b a := by
    dsimp only [f]
    rw [skew_entry hX a b, skew_entry hY a b]
    ring
  have hdiag : (∑ a, f a a) = 2 * (X * Y).trace := by
    simp only [f, skew_diag hX, zero_mul, mul_zero, add_zero, ← two_mul, ← Finset.mul_sum]
    rfl
  have hleft : (∑ a, ∑ _b : Fin m, d a) = (m : ℚ) * (X * Y).trace := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    rfl
  have hright : (∑ _a : Fin m, ∑ b, d b) = (m : ℚ) * (X * Y).trace := by
    rw [Finset.sum_comm]
    exact hleft
  have hall : (∑ a, ∑ b, f a b) = (2 * (m : ℚ) - 2) * (X * Y).trace := by
    simp only [f, Finset.sum_add_distrib]
    rw [hleft, hright]
    simp_rw [← Finset.mul_sum]
    rw [sum_entries_mul_of_skew X hY]
    ring
  have h := sum_upper f hs
  rw [hall, hdiag] at h
  have hcoeff : (∑ a : Fin m, ∑ b : Fin m,
      if a < b then (lieBracket X (lieBracket Y (skewBasis a b))) a b else 0) =
      ∑ a, ∑ b, if a < b then f a b else 0 := by
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    split_ifs with hab
    · exact adjoint_coefficient hX hY a b hab.ne
    · rfl
  rw [soAdTraceForm, hcoeff, soTraceForm]
  linear_combination -1/4 * h

private theorem so_symm {m : ℕ} (X Y : Matrix (Fin m) (Fin m) ℚ) :
    soTraceForm X Y = soTraceForm Y X := by
  simp only [soTraceForm, Matrix.trace_mul_comm X Y]

private theorem so_invariant {m : ℕ} (X Y Z : Matrix (Fin m) (Fin m) ℚ) :
    soTraceForm (lieBracket Z X) Y + soTraceForm X (lieBracket Z Y) = 0 := by
  simp only [soTraceForm, lieBracket, sub_mul, mul_sub, Matrix.trace_sub, mul_assoc]
  rw [Matrix.trace_mul_comm Z (X * Y), mul_assoc X Y Z]
  ring

private theorem so_positive {m : ℕ} (X : Matrix (Fin m) (Fin m) ℚ)
    (hX : isSkew X) (hne : X ≠ 0) : 0 < soTraceForm X X := by
  have hex : ∃ a b, X a b ≠ 0 := by
    by_contra! h
    apply hne
    ext a b
    exact h a b
  obtain ⟨a, b, hab⟩ := hex
  have hinner : X a b * X a b ≤ ∑ j, X a j * X a j :=
    Finset.single_le_sum (fun j _ => mul_self_nonneg (X a j)) (Finset.mem_univ b)
  have houter : (∑ j, X a j * X a j) ≤ ∑ i, ∑ j, X i j * X i j :=
    Finset.single_le_sum (fun i _ => Finset.sum_nonneg (fun j _ => mul_self_nonneg (X i j)))
      (Finset.mem_univ a)
  have hpos : 0 < ∑ i, ∑ j, X i j * X i j :=
    lt_of_lt_of_le (mul_self_pos.mpr hab) (hinner.trans houter)
  have h := sum_entries_mul_of_skew X hX
  unfold soTraceForm
  linarith only [hpos, h]

private theorem skew_basis_transpose {m : ℕ} (a b : Fin m) :
    (skewBasis a b).transpose = -skewBasis a b := by
  simp only [skew_basis_single, Matrix.transpose_sub, Matrix.transpose_single, neg_sub]

private theorem so_coroot_skew (m : ℕ) (hm : 4 ≤ m) : isSkew (soCoroot m hm) := by
  simp only [isSkew, soCoroot, Matrix.transpose_sub, skew_basis_transpose]
  abel

private theorem so_coroot_norm (m : ℕ) (hm : 4 ≤ m) :
    soTraceForm (soCoroot m hm) (soCoroot m hm) = 2 := by
  let a : Fin m := ⟨0, by omega⟩
  let b : Fin m := ⟨1, by omega⟩
  let c : Fin m := ⟨2, by omega⟩
  let d : Fin m := ⟨3, by omega⟩
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  have hac : a ≠ c := by simp [a, c, Fin.ext_iff]
  have had : a ≠ d := by simp [a, d, Fin.ext_iff]
  have hbc : b ≠ c := by simp [b, c, Fin.ext_iff]
  have hbd : b ≠ d := by simp [b, d, Fin.ext_iff]
  have hcd : c ≠ d := by simp [c, d, Fin.ext_iff]
  change -(1 / 2 : ℚ) * ((skewBasis a b - skewBasis c d) *
    (skewBasis a b - skewBasis c d)).trace = 2
  norm_num [skew_basis_single, mul_sub, sub_mul, Matrix.single_mul_single_same,
    Matrix.single_mul_single_of_ne, hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm,
    had.symm, hbc.symm, hbd.symm, hcd.symm, Matrix.trace_sub, Matrix.trace_single_eq_same]

private theorem so_coroot_min (m : ℕ) (hm : 4 ≤ m) (α : ℚ) (hα : 0 < α)
    (hint : ∃ k : ℤ, α * soTraceForm (soCoroot m hm) (soCoroot m hm) = 2 * k) :
    1 ≤ α := by
  obtain ⟨k, hk⟩ := hint
  rw [so_coroot_norm] at hk
  have heq : α = (k : ℚ) := by linarith
  have hp : 0 < k := by exact_mod_cast (heq ▸ hα)
  rw [heq]
  exact_mod_cast (show 1 ≤ k by omega)

private theorem so_ad_coroot (m : ℕ) (hm : 4 ≤ m) :
    soAdTraceForm (soCoroot m hm) (soCoroot m hm) = 2 * ((m : ℚ) - 2) ∧
      soAdTraceForm (soCoroot m hm) (soCoroot m hm) ≠ 2 := by
  rw [adjoint_trace _ _ _ (so_coroot_skew m hm) (so_coroot_skew m hm), so_coroot_norm]
  constructor
  · ring
  · have hm' : (4 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
    intro h
    linarith

private theorem trace_blocks {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℚ) :
    (Matrix.fromBlocks A 0 0 B).trace = A.trace + B.trace := by
  simp [Matrix.trace, Fintype.sum_sum_type]

private theorem sl_coroot_data (n : ℕ) (hn : 2 ≤ n) :
    (slCoroot n hn).trace = 0 ∧
      slTraceForm (slCoroot n hn) (slCoroot n hn) = 1 ∧
      (1 / 2 : ℚ) *
        (Matrix.fromBlocks (slCoroot n hn) 0 0 (slCoroot n hn) *
          Matrix.fromBlocks (slCoroot n hn) 0 0 (slCoroot n hn)).trace = 2 := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  let A := slCoroot n hn
  have hA : A = Matrix.single a a 1 - Matrix.single b b 1 := by
    ext i j
    simp only [A, slCoroot, Matrix.of_apply, Matrix.sub_apply, Matrix.single_apply, eq_comm]
    rfl
  have ht : A.trace = 0 := by
    simp [hA, Matrix.trace_sub, Matrix.trace_single_eq_same]
  have ht2 : (A * A).trace = 2 := by
    norm_num [hA, mul_sub, sub_mul, Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne, hab, hab.symm, Matrix.trace_sub,
      Matrix.trace_single_eq_same]
  change A.trace = 0 ∧ slTraceForm A A = 1 ∧
    (1 / 2 : ℚ) * (Matrix.fromBlocks A 0 0 A * Matrix.fromBlocks A 0 0 A).trace = 2
  refine ⟨ht, ?_, ?_⟩
  · norm_num [slTraceForm, ht2]
  · norm_num [Matrix.fromBlocks_multiply, trace_blocks, ht2]

private theorem weight_sum (m : ℕ) :
    (∑ j : Fin (m + 1), ((m : ℚ) - 2 * (j : ℚ))) = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_succ]
    have h (j : Fin (m + 1)) :
        (m : ℚ) + 1 - 2 * (j : ℚ) = ((m : ℚ) - 2 * (j : ℚ)) + 1 := by ring
    simp only [h, Finset.sum_add_distrib, ih, zero_add, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ, mul_one]
    ring

private theorem choose_two_cast (m : ℕ) :
    (2 : ℚ) * (m.choose 2 : ℚ) = (m : ℚ) * ((m : ℚ) - 1) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Nat.choose_succ_succ m 1, Nat.choose_one_right, Nat.cast_add, Nat.cast_succ]
    linear_combination ih

private theorem weight_sq (m : ℕ) :
    (1 / 2 : ℚ) * sl2WeightSqSum m = (Nat.choose (m + 2) 3 : ℚ) := by
  induction m with
  | zero => norm_num [sl2WeightSqSum]
  | succ m ih =>
    have hsum :
        (∑ j : Fin (m + 1), ((m : ℚ) + 1 - 2 * (j : ℚ)) ^ 2) =
          sl2WeightSqSum m + ((m : ℚ) + 1) := by
      calc
        _ = ∑ j : Fin (m + 1),
            (((m : ℚ) - 2 * (j : ℚ)) ^ 2 + (2 * ((m : ℚ) - 2 * (j : ℚ)) + 1)) := by
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ = _ := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, weight_sum, mul_zero, zero_add,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_succ, mul_one, sl2WeightSqSum]
    rw [sl2WeightSqSum, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_succ, hsum]
    change (1 / 2 : ℚ) * (sl2WeightSqSum m + ((m : ℚ) + 1) +
      ((m : ℚ) + 1 - 2 * ((m : ℚ) + 1)) ^ 2) = (Nat.choose ((m + 2) + 1) 3 : ℚ)
    rw [Nat.choose_succ_succ' (m + 2) 2, Nat.cast_add]
    have hchoose := choose_two_cast (m + 2)
    push_cast at hchoose
    linear_combination ih - 1/2 * hchoose

private theorem sl2_classification (N : ℕ) (hN : 2 ≤ N) (c : Fin N → ℕ) :
    sl2TraceFormVal c = 2 ↔
      c ⟨1, by omega⟩ = 2 ∧ ∀ m : Fin N, 2 ≤ m.1 → c m = 0 := by
  let one : Fin N := ⟨1, by omega⟩
  let f : Fin N → ℚ := fun i => (c i : ℚ) * (Nat.choose (i.val + 2) 3 : ℚ)
  have hf : sl2TraceFormVal c = ∑ i, f i := by
    rw [sl2TraceFormVal, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [f]
    rw [← weight_sq]
    ring
  have hone : f one = (c one : ℚ) := by norm_num [f, one]
  have hnonneg (i : Fin N) : 0 ≤ f i := by dsimp [f]; positivity
  have hsum (hc : ∀ i : Fin N, 2 ≤ i.val → c i = 0) : (∑ i, f i) = c one := by
    rw [Finset.sum_eq_single one, hone]
    · intro i _ hi
      have hne : i.val ≠ 1 := fun h => hi (Fin.ext h)
      rcases Nat.eq_zero_or_pos i.val with h | h
      · norm_num [f, h]
      · have hz := hc i (by omega)
        simp [f, hz]
    · simp
  change sl2TraceFormVal c = 2 ↔ c one = 2 ∧ _
  rw [hf]
  constructor
  · intro h
    have hc (i : Fin N) (hi : 2 ≤ i.val) : c i = 0 := by
      by_contra hne
      have hci : (1 : ℚ) ≤ (c i : ℚ) := by
        exact_mod_cast (show 1 ≤ c i by omega)
      have hchoose : (4 : ℚ) ≤ (Nat.choose (i.val + 2) 3 : ℚ) := by
        exact_mod_cast (show 4 ≤ Nat.choose (i.val + 2) 3 from
          Nat.choose_le_choose 3 (show 4 ≤ i.val + 2 by omega))
      have hlarge : (4 : ℚ) ≤ f i := by
        simpa [f] using (mul_le_mul hci hchoose (by norm_num) (by positivity))
      have hle : f i ≤ ∑ j, f j :=
        Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ i)
      linarith
    refine ⟨?_, hc⟩
    rw [hsum hc] at h
    exact_mod_cast h
  · rintro ⟨h, hc⟩
    rw [hsum hc, h]
    norm_num

theorem OMA.solution : type_of% @OMA.S_mo_406742.main := by
  refine ⟨weight_sq, sl2_classification, ?_, adjoint_trace, so_ad_coroot, sl_coroot_data⟩
  intro m hm
  exact ⟨so_symm, so_invariant, so_positive, so_coroot_skew m hm, so_coroot_norm m hm,
    so_coroot_min m hm⟩
