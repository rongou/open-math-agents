import OMAStatements.S_oeis_a380645

/- Crux. For every weight function w : ℕ → ℕ, height bound B : ℕ, walk length
t : ℕ, and terminal height h : Fin (B + 1), let T be the matrix whose
entry at heights x,y is 1 if y = x+1, w y if x = y+1, and 0 otherwise.
Then (T^t) h 0 = (T^t) 0 h * (∏ k ∈ Finset.range h.val, w k);
(T^t) 0 h = 0 if t < h.val or h.val % 2 ≠ t % 2; and
(T^t) 0 h = 1 if h.val = t. -/

namespace OMA.S_oeis_a380645

open scoped BigOperators

private def edge (w : ℕ → ℕ) {B : ℕ} (i j : Fin (B + 1)) : ℕ :=
  if j.val = i.val + 1 then 1 else if i.val = j.val + 1 then w j.val else 0

private def transfer (w : ℕ → ℕ) (B : ℕ) : Matrix (Fin (B + 1)) (Fin (B + 1)) ℕ :=
  fun i j => edge w i j

private def depthProduct (w : ℕ → ℕ) (h : ℕ) : ℕ :=
  ∏ k ∈ Finset.range h, w k

private theorem depthProduct_succ (w : ℕ → ℕ) (h : ℕ) :
    depthProduct w (h + 1) = depthProduct w h * w h :=
  Finset.prod_range_succ _ _

private theorem transfer_balance (w : ℕ → ℕ) (B : ℕ) :
    transfer w B * Matrix.diagonal (fun i => depthProduct w i.val) =
      Matrix.diagonal (fun i => depthProduct w i.val) * (transfer w B).transpose := by
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply, transfer, edge]
  by_cases h : j.val = i.val + 1
  · have hn : i.val ≠ j.val + 1 := by omega
    rw [if_pos h, if_neg hn, if_pos h, h, depthProduct_succ, one_mul]
  · by_cases hn : i.val = j.val + 1
    · rw [if_neg h, if_pos hn, if_pos hn, hn, depthProduct_succ, mul_one, mul_comm]
    · simp [h, hn]

private theorem transfer_pow_balance (w : ℕ → ℕ) (B t : ℕ) :
    transfer w B ^ t * Matrix.diagonal (fun i => depthProduct w i.val) =
      Matrix.diagonal (fun i => depthProduct w i.val) * ((transfer w B).transpose ^ t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, mul_assoc, transfer_balance, ← mul_assoc, ih, mul_assoc, ← pow_succ]

private theorem transfer_reverse (w : ℕ → ℕ) (B t : ℕ) (j : Fin (B + 1)) :
    (transfer w B ^ t) j 0 = (transfer w B ^ t) 0 j * depthProduct w j.val := by
  have h := congrArg (fun M : Matrix (Fin (B + 1)) (Fin (B + 1)) ℕ => M 0 j)
    (transfer_pow_balance w B t)
  simpa only [Matrix.mul_diagonal, Matrix.diagonal_mul, ← Matrix.transpose_pow,
    Matrix.transpose_apply, Fin.val_zero, depthProduct, Finset.range_zero,
    Finset.prod_empty, one_mul] using h.symm

private theorem transfer_support (w : ℕ → ℕ) (B t : ℕ) (j : Fin (B + 1))
    (h : t < j.val ∨ j.val % 2 ≠ t % 2) : (transfer w B ^ t) 0 j = 0 := by
  induction t generalizing j with
  | zero =>
    rw [pow_zero, Matrix.one_apply, if_neg]
    intro hj
    subst j
    simp at h
  | succ t ih =>
    rw [pow_succ, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hu : j.val = i.val + 1
    · rw [ih i (by omega), zero_mul]
    · by_cases hd : i.val = j.val + 1
      · rw [ih i (by omega), zero_mul]
      · simp [transfer, edge, hu, hd]

private theorem transfer_top (w : ℕ → ℕ) (B t : ℕ) (j : Fin (B + 1))
    (h : j.val = t) : (transfer w B ^ t) 0 j = 1 := by
  induction t generalizing j with
  | zero =>
    have hj : j = 0 := Fin.ext h
    simp [hj]
  | succ t ih =>
    have ht : t < B + 1 := by have := j.isLt; omega
    let k : Fin (B + 1) := ⟨t, ht⟩
    rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single k]
    · have hu : j.val = k.val + 1 := h
      simp [ih k rfl, transfer, edge, hu]
    · intro i _ hik
      have hu : j.val ≠ i.val + 1 := by
        intro hh
        apply hik
        apply Fin.ext
        change i.val = t
        omega
      by_cases hd : i.val = j.val + 1
      · rw [transfer_support w B t i (Or.inl (by omega)), zero_mul]
      · simp [transfer, edge, hu, hd]
    · simp

private def pathValue (w : ℕ → ℕ) {B m : ℕ} (s t : Fin (B + 1))
    (p : Fin (m + 1) → Fin (B + 1)) : ℕ :=
  if p 0 = s ∧ p (Fin.last m) = t then
    ∏ i : Fin m, edge w (p i.castSucc) (p i.succ)
  else 0

private theorem transfer_paths (w : ℕ → ℕ) (B m : ℕ) (s t : Fin (B + 1)) :
    (transfer w B ^ m) s t = ∑ p : Fin (m + 1) → Fin (B + 1), pathValue w s t p := by
  classical
  induction m generalizing t with
  | zero =>
    rw [pow_zero, Matrix.one_apply, Finset.sum_eq_single (fun _ => s)]
    · simp [pathValue]
    · intro p _ hp
      have hs : p 0 ≠ s := by
        intro h
        apply hp
        funext i
        have hi : i = 0 := by
          apply Fin.ext
          have := i.isLt
          change i.val = 0
          omega
        simpa [hi] using h
      simp [pathValue, hs]
    · simp
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp only [ih, Finset.sum_mul]
    rw [Finset.sum_comm]
    symm
    calc
      _ = ∑ x : Fin (B + 1), ∑ q : Fin (m + 1) → Fin (B + 1),
          if x = t then pathValue w s (q (Fin.last m)) q *
            edge w (q (Fin.last m)) x else 0 := by
        let f (z : Fin (B + 1) × (Fin (m + 1) → Fin (B + 1))) :=
          if z.1 = t then pathValue w s (z.2 (Fin.last m)) z.2 *
            edge w (z.2 (Fin.last m)) z.1 else 0
        rw [← Fintype.sum_prod_type f]
        symm
        apply Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (m + 2) => Fin (B + 1)))
        rintro ⟨x, q⟩
        have hz : (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) := rfl
        have hl : (Fin.last m).succ = Fin.last (m + 1) := rfl
        have hs (i : Fin m) : i.castSucc.succ = i.succ.castSucc := rfl
        change _ = pathValue w s t (Fin.snoc q x)
        simp only [f, pathValue, ← hz, Fin.snoc_castSucc, Fin.snoc_last,
          Fin.prod_univ_castSucc, ← hl, hs]
        by_cases hx : x = t <;> by_cases hq : q 0 = s <;> simp [hx, hq]
      _ = ∑ q : Fin (m + 1) → Fin (B + 1), ∑ j : Fin (B + 1),
          pathValue w s j q * transfer w B j t := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro q _
        rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _),
          Finset.sum_eq_single (q (Fin.last m))]
        · rfl
        · intro j _ hj
          simp [pathValue, Ne.symm hj]
        · simp

private def adjacent {B m : ℕ} (p : Fin (m + 1) → Fin (B + 1)) : Prop :=
  ∀ i : Fin m, (p i.succ).val = (p i.castSucc).val + 1 ∨
    (p i.castSucc).val = (p i.succ).val + 1

private theorem path_edges_zero (w : ℕ → ℕ) {B m : ℕ}
    (p : Fin (m + 1) → Fin (B + 1)) (h : ¬ adjacent p) :
    (∏ i : Fin m, edge w (p i.castSucc) (p i.succ)) = 0 := by
  unfold adjacent at h
  push_neg at h
  obtain ⟨i, hu, hd⟩ := h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [edge, hu, hd])

private theorem path_height_bounds {B m : ℕ} (p : Fin (m + 1) → Fin (B + 1))
    (hs : p 0 = 0) (ht : p (Fin.last m) = 0) (ha : adjacent p)
    (i : Fin (m + 1)) : (p i).val ≤ i.val ∧ (p i).val ≤ m - i.val := by
  have front : ∀ k (hk : k ≤ m), (p ⟨k, Nat.lt_succ_of_le hk⟩).val ≤ k := by
    intro k
    induction k with
    | zero =>
      intro hk
      change (p 0).val ≤ 0
      simp [hs]
    | succ k ih =>
      intro hk
      let j : Fin m := ⟨k, by omega⟩
      have hstep := ha j
      have hprev := ih (by omega)
      change (p j.castSucc).val ≤ k at hprev
      change (p j.succ).val ≤ k + 1
      omega
  have back : ∀ k (hk : k ≤ m), (p ⟨m - k, by omega⟩).val ≤ k := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hz : (⟨m - 0, by omega⟩ : Fin (m + 1)) = Fin.last m := by simp [Fin.ext_iff]
      simp only [hz, ht, Fin.val_zero, le_refl]
    | succ k ih =>
      intro hk
      let j : Fin m := ⟨m - (k + 1), by omega⟩
      have hstep := ha j
      have hprev := ih (by omega)
      have hj : (⟨m - k, by omega⟩ : Fin (m + 1)) = j.succ := by
        apply Fin.ext
        change m - k = m - (k + 1) + 1
        omega
      rw [hj] at hprev
      change (p j.castSucc).val ≤ k + 1
      omega
  refine ⟨front i.val (by have := i.isLt; omega), ?_⟩
  have hh := back (m - i.val) (by omega)
  have hi : (⟨m - (m - i.val), by omega⟩ : Fin (m + 1)) = i := by
    apply Fin.ext
    change m - (m - i.val) = i.val
    have := i.isLt
    omega
  rwa [hi] at hh

private def liftPaths {n B m : ℕ} (h : n ≤ B) :
    (Fin (m + 1) → Fin (n + 1)) ↪ (Fin (m + 1) → Fin (B + 1)) where
  toFun p i := ⟨(p i).val, by have := (p i).isLt; omega⟩
  inj' := by
    intro p q hp
    funext i
    exact Fin.ext (congrArg (fun f : Fin (m + 1) → Fin (B + 1) => (f i).val) hp)

private theorem moment_transfer (a : ℕ → ℕ) (n B : ℕ) (h : n ≤ B) :
    moment a n = (transfer (weight a) B ^ (2 * n)) 0 0 := by
  classical
  rw [transfer_paths]
  let E := liftPaths (m := 2 * n) h
  unfold moment
  calc
    _ = ∑ p : Heights n, pathValue (weight a) 0 0 (E p) := by
      apply Finset.sum_congr rfl
      intro p _
      have hEnds : ((E p) 0 = 0 ∧ (E p) (Fin.last (2 * n)) = 0) ↔
          (p 0 = 0 ∧ p (Fin.last (2 * n)) = 0) := by
        simp only [Fin.ext_iff, Fin.val_zero]
        rfl
      have hDyck : IsDyck p ↔ (p 0 = 0 ∧ p (Fin.last (2 * n)) = 0) ∧ adjacent p := by
        exact and_assoc.symm
      rw [hDyck]
      unfold pathValue
      by_cases hend : p 0 = 0 ∧ p (Fin.last (2 * n)) = 0
      · rw [if_pos (hEnds.mpr hend)]
        simp only [hend, true_and]
        by_cases hs : adjacent p
        · rw [if_pos hs]
          apply Finset.prod_congr rfl
          intro i _
          change (if (p i.succ).val < (p i.castSucc).val then _ else _) =
            edge (weight a) (E p i.castSucc) (E p i.succ)
          change _ = (if (p i.succ).val = (p i.castSucc).val + 1 then 1 else
            if (p i.castSucc).val = (p i.succ).val + 1 then weight a (p i.succ).val else 0)
          rcases hs i with hu | hd
          · have hn : ¬ (p i.succ).val < (p i.castSucc).val := by omega
            rw [if_neg hn, if_pos hu]
          · have hn : (p i.succ).val ≠ (p i.castSucc).val + 1 := by omega
            rw [if_pos (by omega), if_neg hn, if_pos hd]
        · rw [if_neg hs]
          apply (path_edges_zero _ _ _).symm
          exact hs
      · rw [if_neg (fun hh => hend (hEnds.mp hh))]
        simp [hend]
    _ = ∑ p ∈ Finset.univ.map E, pathValue (weight a) 0 0 p := by
      rw [Finset.sum_map]
    _ = _ := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro p _ hp
      unfold pathValue
      split
      · rename_i hend
        by_cases hs : adjacent p
        · exfalso
          have hbound (i : Fin (2 * n + 1)) : (p i).val ≤ n := by
            obtain ⟨hf, hb⟩ := path_height_bounds p hend.1 hend.2 hs i
            omega
          let q : Heights n := fun i => ⟨(p i).val, Nat.lt_succ_of_le (hbound i)⟩
          apply hp
          refine Finset.mem_map.mpr ⟨q, Finset.mem_univ _, ?_⟩
          funext i
          exact Fin.ext rfl
        · exact path_edges_zero _ _ hs
      · rfl

private theorem weight_congr_lt (a b : ℕ → ℕ) (n k : ℕ) (hk : k < n)
    (h : ∀ j < n, a j = b j) : weight a k = weight b k := by
  unfold weight
  split
  · rfl
  · apply h
    have hp : 0 < 2 ^ k.log2 := pow_pos (by decide) _
    omega

private theorem moment_congr_lt (a b : ℕ → ℕ) (n : ℕ) (h : ∀ k < n, a k = b k) :
    moment a n = moment b n := by
  classical
  unfold moment
  apply Finset.sum_congr rfl
  intro p _
  split
  · apply Finset.prod_congr rfl
    intro i _
    split
    · rename_i hi
      apply weight_congr_lt a b n _ _ h
      have := (p i.castSucc).isLt
      omega
    · rfl
  · rfl

private noncomputable def fixedSequence (n : ℕ) : ℕ :=
  Nat.strongRecOn n fun m prev =>
    moment (fun k => if hk : k < m then prev k hk else 0) m

private theorem fixedSequence_eq (n : ℕ) : fixedSequence n = moment fixedSequence n := by
  conv_lhs => rw [fixedSequence, Nat.strongRecOn_eq]
  apply moment_congr_lt
  intro k hk
  simp [hk, fixedSequence]

private theorem fixedSequence_positive (n : ℕ) : 0 < fixedSequence n := by
  classical
  rw [fixedSequence_eq]
  cases n with
  | zero =>
    rw [moment_transfer _ 0 0 (by decide), pow_zero, Matrix.one_apply]
    simp
  | succ n =>
    let p : Heights (n + 1) := fun i => ⟨i.val % 2, by omega⟩
    have hp : IsDyck p := by
      refine ⟨?_, ?_, ?_⟩
      · exact Fin.ext rfl
      · apply Fin.ext
        change (2 * (n + 1)) % 2 = 0
        omega
      · intro i
        change (i.val + 1) % 2 = i.val % 2 + 1 ∨ i.val % 2 = (i.val + 1) % 2 + 1
        omega
    unfold moment
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (a := p) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ _))
    rw [if_pos hp]
    apply Finset.prod_pos
    intro i _
    split
    · rename_i hi
      change (i.val + 1) % 2 < i.val % 2 at hi
      have hz : (p i.succ).val = 0 := by dsimp [p]; omega
      simp [hz, weight]
    · decide

private def sample : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | 3 => 5
  | 4 => 15
  | 5 => 52
  | _ => 0

private theorem sample_moment (n : ℕ) (hn : n ≤ 5) : moment sample n = sample n := by
  rw [moment_transfer _ n 5 hn]
  interval_cases n <;> decide

private theorem fixedSequence_prefix (n : ℕ) (hn : n ≤ 5) : fixedSequence n = sample n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [fixedSequence_eq, ← sample_moment n hn]
    exact moment_congr_lt _ _ _ fun k hk => ih k hk (by omega)

private theorem fixedSequence_initial :
    fixedSequence 0 = 1 ∧ fixedSequence 1 = 1 ∧ fixedSequence 2 = 2 ∧
      fixedSequence 3 = 5 ∧ fixedSequence 4 = 15 ∧ fixedSequence 5 = 52 :=
  ⟨fixedSequence_prefix 0 (by decide), fixedSequence_prefix 1 (by decide),
    fixedSequence_prefix 2 (by decide), fixedSequence_prefix 3 (by decide),
    fixedSequence_prefix 4 (by decide), fixedSequence_prefix 5 (by decide)⟩

private theorem hankel_product (a : ℕ → ℕ) (ha : ∀ n, a n = moment a n)
    (offset n : ℕ) (he : offset ≤ 1) :
    hankel a offset n = ∏ j : Fin n, (depthProduct (weight a) (2 * j.val + offset) : ℤ) := by
  classical
  let w := weight a
  let T := transfer w (2 * n)
  let H : Fin n ↪ Fin (2 * n + 1) :=
    { toFun := fun j => ⟨2 * j.val + offset, by have := j.isLt; omega⟩
      inj' := by
        intro i j hij
        have hh := congrArg Fin.val hij
        change 2 * i.val + offset = 2 * j.val + offset at hh
        exact Fin.ext (by omega) }
  let A : Matrix (Fin n) (Fin n) ℤ := fun i j => ((T ^ (2 * i.val + offset)) 0 (H j) : ℤ)
  let D : Matrix (Fin n) (Fin n) ℤ :=
    Matrix.diagonal fun j : Fin n => (depthProduct w (H j).val : ℤ)
  have hGram : (fun i j : Fin n => (a (offset + i.val + j.val) : ℤ)) = A * D * A.transpose := by
    ext i j
    have hB : offset + i.val + j.val ≤ 2 * n := by have := i.isLt; have := j.isLt; omega
    have ht : 2 * (offset + i.val + j.val) = (2 * i.val + offset) + (2 * j.val + offset) := by omega
    rw [ha, moment_transfer _ _ _ hB, ht, pow_add, Matrix.mul_apply, Nat.cast_sum,
      Matrix.mul_apply]
    simp only [D, Matrix.mul_diagonal, Matrix.transpose_apply]
    let f (k : Fin (2 * n + 1)) : ℤ :=
      (((T ^ (2 * i.val + offset)) 0 k * (T ^ (2 * j.val + offset)) k 0 : ℕ) : ℤ)
    change (∑ k, f k) = _
    calc
      _ = ∑ k ∈ Finset.univ.map H, f k := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro k _ hk
        have hz : (T ^ (2 * i.val + offset)) 0 k = 0 := by
          apply transfer_support
          by_contra hn
          push_neg at hn
          obtain ⟨hle, hpar⟩ := hn
          have hi := i.isLt
          let l : Fin n := ⟨k.val / 2, by omega⟩
          apply hk
          refine Finset.mem_map.mpr ⟨l, Finset.mem_univ _, Fin.ext ?_⟩
          change 2 * (k.val / 2) + offset = k.val
          omega
        simp [f, hz]
      _ = _ := by
        rw [Finset.sum_map]
        apply Finset.sum_congr rfl
        intro k _
        change f (H k) = A i k * (depthProduct w (H k).val : ℤ) * A j k
        have hr : (T ^ (2 * j.val + offset)) (H k) 0 =
            (T ^ (2 * j.val + offset)) 0 (H k) * depthProduct w (H k).val :=
          transfer_reverse w _ _ _
        simp only [f, hr, Nat.cast_mul, A]
        ring
  have hA : A.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular A]
    · apply Finset.prod_eq_one
      intro i _
      have htop : (T ^ (2 * i.val + offset)) 0 (H i) = 1 :=
        transfer_top w _ _ _ rfl
      simp [A, htop]
    · intro i j hij
      have hlt : 2 * i.val + offset < (H j).val := by
        change 2 * i.val + offset < 2 * j.val + offset
        have : i.val < j.val := hij
        omega
      have hz : (T ^ (2 * i.val + offset)) 0 (H j) = 0 :=
        transfer_support w _ _ _ (Or.inl hlt)
      simp [A, hz]
  rw [hankel, hGram, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hA]
  simp only [one_mul, mul_one, D, Matrix.det_diagonal]
  rfl

private theorem triangle_product (f : ℕ → ℤ) (n : ℕ) :
    (∏ j ∈ Finset.range n, ∏ i ∈ Finset.range j, f i) =
      ∏ i ∈ Finset.range (n - 1), f i ^ (n - 1 - i) := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.succ_sub_one]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ (fun j => ∏ i ∈ Finset.range j, f i), ih,
        Finset.prod_range_succ (fun i => f i ^ (n + 1 - i)),
        Finset.prod_range_succ f n, ← mul_assoc, ← Finset.prod_mul_distrib]
      simp only [Nat.add_sub_cancel_left, pow_one]
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      rw [← pow_succ]
      congr 1
      have := Finset.mem_range.mp hi
      omega

private theorem depthProduct_grouped (w : ℕ → ℕ) (offset n : ℕ) (he : offset ≤ 1) :
    (∏ j : Fin n, (depthProduct w (2 * j.val + offset) : ℤ)) =
      (w 0 : ℤ) ^ (offset * n) *
        (∏ i ∈ Finset.range (n - 1),
          (((w (2 * i + offset) * w (2 * i + offset + 1) : ℕ) : ℤ) ^ (n - 1 - i))) := by
  let f (i : ℕ) : ℤ := ((w (2 * i + offset) * w (2 * i + offset + 1) : ℕ) : ℤ)
  have hbase : (depthProduct w offset : ℤ) = (w 0 : ℤ) ^ offset := by
    interval_cases offset <;> simp [depthProduct, Finset.prod_range_succ]
  have hsplit (j : ℕ) : (depthProduct w (2 * j + offset) : ℤ) =
      (w 0 : ℤ) ^ offset * ∏ i ∈ Finset.range j, f i := by
    induction j with
    | zero => simpa using hbase
    | succ j ih =>
      have hj : 2 * (j + 1) + offset = (2 * j + offset + 1) + 1 := by omega
      rw [hj, depthProduct_succ, depthProduct_succ, Nat.cast_mul, Nat.cast_mul, ih,
        Finset.prod_range_succ]
      simp only [f, Nat.cast_mul]
      ring
  rw [Fin.prod_univ_eq_prod_range (fun j => (depthProduct w (2 * j + offset) : ℤ))]
  simp only [hsplit, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
    ← pow_mul, triangle_product]
  rfl

end OMA.S_oeis_a380645

open OMA.S_oeis_a380645 in
theorem OMA.solution : type_of% @OMA.S_oeis_a380645.main := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := fixedSequence_initial
  refine ⟨fixedSequence, fixedSequence_eq, h0, h1, h2, h3, h4, h5, ?_⟩
  intro n
  have hw (k : ℕ) : 0 < weight fixedSequence k := by
    unfold weight
    split <;> simp [fixedSequence_positive]
  have hp (e : ℕ) (he : e ≤ 1) : 0 < hankel fixedSequence e n := by
    rw [hankel_product _ fixedSequence_eq e n he]
    exact Finset.prod_pos fun j _ => by
      exact_mod_cast (Finset.prod_pos fun k _ => hw k :
        0 < depthProduct (weight fixedSequence) (2 * j.val + e))
  refine ⟨?_, ?_, hp 0 (by decide), hp 1 (by decide)⟩
  · rw [hankel_product _ fixedSequence_eq 0 n (by decide),
      depthProduct_grouped _ 0 n (by decide)]
    simp
  · rw [hankel_product _ fixedSequence_eq 1 n (by decide),
      depthProduct_grouped _ 1 n (by decide)]
    simp [Nat.add_assoc]
