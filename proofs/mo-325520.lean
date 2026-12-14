import OMAStatements.S_mo_325520

namespace OMA.S_mo_325520

private theorem fin_castSucc_ne_last {n : Nat} (k : Fin n) : k.castSucc ≠ Fin.last n :=
  fun h => by have := congrArg Fin.val h; simp at this; omega


/-!
# Proof of MathOverflow #325520

We prove that for every algebraically closed field `K` of characteristic zero,
the invariant ring `K[End(K² ⊗ K²)]^{PGL₂(K) × PGL₂(K)}` is not isomorphic
as a `K`-algebra to any polynomial algebra `K[X_i : i ∈ I]`.

Proof architecture:
1. Field, `MvPoly`, evaluation, polynomial identity theorem, and finite-dimensional
   linear dependence (pigeonhole).
2. Pauli basis isomorphism `End(K² ⊗ K²) ≃ K × K³ × K³ × M₃(K)` and adjoint
   representation `Ad : GL₂(K) → SO₃(K)` with explicit signed-permutation elements
   and rational neighborhood parameterization `g(t) = I + t·σ`.
3. Upper bound `|I| ≤ 10`: the 10-variable diagonal slice `M = diag(a, b, c)` is
   injective on invariants (via lowest-degree homogeneous part and invertible
   differential at `diag(1, 2, 3)`), and `MvPoly K 10` contains no 11 algebraically
   independent elements (box degree count + linear dependence).
4. Lower bound `|I| ≥ 11`: 11 explicit multihomogeneous `SO₃ × SO₃`-invariants in
   pairwise distinct multidegrees are linearly independent modulo `m₀²` (using only
   the 4 explicit matrices `σ₁, σ₂, σ₃, g_C ∈ GL₂(K)`).
5. Combine Parts 3 and 4 to obtain a contradiction.
-/

/-! ### 1. Field and `MvPoly` foundations -/

section FieldLemmas

variable (K : AlgClosedCharZeroField)

private abbrev subK (a b : K.Carrier) : K.Carrier := K.add a (K.neg b)
private abbrev divK (a b : K.Carrier) : K.Carrier := K.mul a (K.inv b)

private theorem add_zeroK (a : K.Carrier) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

private theorem neg_addK (a : K.Carrier) : K.add (K.neg a) a = K.zero := by
  rw [K.add_comm, K.add_neg]

private theorem mul_oneK (a : K.Carrier) : K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

private theorem right_distribK (a b c : K.Carrier) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

private theorem add_left_cancelK {a b c : K.Carrier} (h : K.add a b = K.add a c) : b = c := by
  have h1 := congrArg (fun t => K.add (K.neg a) t) h
  rw [← K.add_assoc, ← K.add_assoc, neg_addK, K.zero_add, K.zero_add] at h1
  exact h1

private theorem add_right_cancelK {a b c : K.Carrier} (h : K.add a c = K.add b c) : a = b := by
  rw [K.add_comm a c, K.add_comm b c] at h
  exact add_left_cancelK K h

private theorem mul_zeroK (a : K.Carrier) : K.mul a K.zero = K.zero := by
  have h : K.add (K.mul a K.zero) (K.mul a K.zero) = K.add (K.mul a K.zero) K.zero := by
    rw [← K.left_distrib, K.zero_add, add_zeroK]
  exact add_left_cancelK K h

private theorem zero_mulK (a : K.Carrier) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm]; exact mul_zeroK K a

private theorem neg_eq_of_add_eq_zeroK {a b : K.Carrier} (h : K.add a b = K.zero) :
    b = K.neg a := by
  have h1 : K.add a b = K.add a (K.neg a) := by rw [h, K.add_neg]
  exact add_left_cancelK K h1

private theorem neg_zeroK : K.neg K.zero = K.zero :=
  (neg_eq_of_add_eq_zeroK K (K.zero_add K.zero)).symm

private theorem neg_negK (a : K.Carrier) : K.neg (K.neg a) = a :=
  (neg_eq_of_add_eq_zeroK K (neg_addK K a)).symm

private theorem neg_add_distribK (a b : K.Carrier) :
    K.neg (K.add a b) = K.add (K.neg a) (K.neg b) := by
  symm; apply neg_eq_of_add_eq_zeroK
  rw [K.add_assoc, ← K.add_assoc b (K.neg a), K.add_comm b (K.neg a),
      K.add_assoc (K.neg a) b, K.add_neg, add_zeroK, K.add_neg]

private theorem mul_negK (a b : K.Carrier) : K.mul a (K.neg b) = K.neg (K.mul a b) := by
  apply neg_eq_of_add_eq_zeroK
  rw [← K.left_distrib, K.add_neg, mul_zeroK]

private theorem neg_mulK (a b : K.Carrier) : K.mul (K.neg a) b = K.neg (K.mul a b) := by
  rw [K.mul_comm, mul_negK, K.mul_comm]

private theorem neg_one_mulK (a : K.Carrier) : K.mul (K.neg K.one) a = K.neg a := by
  rw [neg_mulK, K.one_mul]

private theorem inv_mulK {a : K.Carrier} (ha : a ≠ K.zero) : K.mul (K.inv a) a = K.one := by
  rw [K.mul_comm]; exact K.mul_inv a ha

private theorem mul_eq_zeroK {a b : K.Carrier} (h : K.mul a b = K.zero) :
    a = K.zero ∨ b = K.zero := by
  by_cases ha : a = K.zero
  · exact Or.inl ha
  · right
    have h1 := congrArg (fun t => K.mul (K.inv a) t) h
    rw [← K.mul_assoc, inv_mulK K ha, K.one_mul, mul_zeroK] at h1
    exact h1

private theorem mul_ne_zeroK {a b : K.Carrier} (ha : a ≠ K.zero) (hb : b ≠ K.zero) :
    K.mul a b ≠ K.zero := fun h =>
  (mul_eq_zeroK K h).elim ha hb

private theorem inv_ne_zeroK {a : K.Carrier} (ha : a ≠ K.zero) : K.inv a ≠ K.zero := by
  intro h
  have h1 := K.mul_inv a ha
  rw [h, mul_zeroK] at h1
  exact K.zero_ne_one h1

private theorem sub_eq_zero_iffK {a b : K.Carrier} : subK K a b = K.zero ↔ a = b := by
  constructor
  · intro h
    have h1 := neg_eq_of_add_eq_zeroK K h
    have h2 := congrArg K.neg h1
    rw [neg_negK, neg_negK] at h2
    exact h2.symm
  · intro h; subst h; exact K.add_neg a

private theorem natCast_addK (m n : Nat) :
    natCastRing K.zero K.one K.add (m + n) =
      K.add (natCastRing K.zero K.one K.add m) (natCastRing K.zero K.one K.add n) := by
  induction n with
  | zero => simp only [Nat.add_zero, natCastRing, add_zeroK]
  | succ n ih => change natCastRing K.zero K.one K.add ((m + n) + 1) = _; simp only [natCastRing, ih, K.add_assoc]

private theorem natCast_injK {m n : Nat}
    (h : natCastRing K.zero K.one K.add m = natCastRing K.zero K.one K.add n) : m = n := by
  by_cases hlt : m < n
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    have hadd : m + k + 1 = m + (k + 1) := by omega
    rw [hadd, natCast_addK] at h
    have h0 : natCastRing K.zero K.one K.add (k + 1) = K.zero := by
      apply add_left_cancelK K (a := natCastRing K.zero K.one K.add m)
      rw [add_zeroK, ← h]
    exact absurd h0 (K.charZero (k + 1) (Nat.succ_ne_zero k))
  · by_cases hgt : n < m
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hgt
      have hadd : n + k + 1 = n + (k + 1) := by omega
      rw [hadd, natCast_addK] at h
      have h0 : natCastRing K.zero K.one K.add (k + 1) = K.zero := by
        apply add_left_cancelK K (a := natCastRing K.zero K.one K.add n)
        rw [add_zeroK, h]
      exact absurd h0 (K.charZero (k + 1) (Nat.succ_ne_zero k))
    · omega

private theorem two_ne_zeroK : K.add K.one K.one ≠ K.zero := by
  have h := K.charZero 2 (by decide)
  simp only [natCastRing, K.zero_add] at h
  exact h

private theorem exists_sqrt_neg_one : ∃ i : K.Carrier, K.mul i i = K.neg K.one := by
  obtain ⟨r, hr⟩ := K.algClosed [K.one, K.zero] (List.cons_ne_nil _ _)
  simp only [List.cons_append, List.nil_append, evalList, mul_zeroK, add_zeroK, K.zero_add,
    mul_oneK] at hr
  exact ⟨r, neg_eq_of_add_eq_zeroK K hr⟩

end FieldLemmas

/-! ### 1b. `finSum`, `finProd`, `boxSum`, `subBoxSum` lemmas -/

section SumProdLemmas

variable (K : AlgClosedCharZeroField)

private theorem finSum_zero (m : Nat) (f : Fin m → K.Carrier) (hf : ∀ i, f i = K.zero) :
    finSum K.zero K.add m f = K.zero := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => hf i.castSucc), hf (Fin.last m), K.zero_add]

private theorem finSum_congr {m : Nat} {f g : Fin m → K.Carrier} (h : ∀ i, f i = g i) :
    finSum K.zero K.add m f = finSum K.zero K.add m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last m)]

private theorem finSum_add (m : Nat) (f g : Fin m → K.Carrier) :
    finSum K.zero K.add m (fun i => K.add (f i) (g i)) =
      K.add (finSum K.zero K.add m f) (finSum K.zero K.add m g) := by
  induction m with
  | zero => simp only [finSum, K.zero_add]
  | succ m ih =>
    simp only [finSum, ih]
    have h4 : ∀ a b c d : K.Carrier, K.add (K.add a b) (K.add c d) = K.add (K.add a c) (K.add b d) := by
      intro a b c d
      rw [K.add_assoc a b (K.add c d), ← K.add_assoc b c d, K.add_comm b c, K.add_assoc c b d, ← K.add_assoc a c]
    exact h4 _ _ _ _

private theorem finSum_smul (m : Nat) (c : K.Carrier) (f : Fin m → K.Carrier) :
    finSum K.zero K.add m (fun i => K.mul c (f i)) =
      K.mul c (finSum K.zero K.add m f) := by
  induction m with
  | zero => simp only [finSum, mul_zeroK]
  | succ m ih =>
    simp only [finSum, ih, K.left_distrib]

private theorem finSum_mul_right (m : Nat) (f : Fin m → K.Carrier) (c : K.Carrier) :
    finSum K.zero K.add m (fun i => K.mul (f i) c) =
      K.mul (finSum K.zero K.add m f) c := by
  rw [K.mul_comm, ← finSum_smul]
  exact finSum_congr K (fun i => K.mul_comm _ _)

private theorem finSum_comm (m n : Nat) (f : Fin m → Fin n → K.Carrier) :
    finSum K.zero K.add m (fun i => finSum K.zero K.add n (fun j => f i j)) =
      finSum K.zero K.add n (fun j => finSum K.zero K.add m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    symm; exact finSum_zero K n _ (fun _ => rfl)
  | succ m ih =>
    simp only [finSum, ih, finSum_add]

private theorem finSum_single {m : Nat} (j : Fin m) (f : Fin m → K.Carrier)
    (h : ∀ i, i ≠ j → f i = K.zero) :
    finSum K.zero K.add m f = f j := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    simp only [finSum]
    by_cases hj : j = Fin.last m
    · subst hj
      rw [finSum_zero K m _ (fun i => h i.castSucc (Fin.ne_of_lt i.isLt)), K.zero_add]
    · have hjlt : j.val < m := by
        have := j.isLt
        have hne : j.val ≠ m := fun hv => hj (Fin.ext hv)
        omega
      let j' : Fin m := ⟨j.val, hjlt⟩
      have hj' : j'.castSucc = j := Fin.ext rfl
      rw [h (Fin.last m) (Ne.symm hj), add_zeroK]
      have hih := ih j' (fun i => f i.castSucc) (fun i hi => h i.castSucc (fun heq => hi (Fin.ext (by have := congrArg Fin.val heq; simpa using this))))
      rw [hih]
      rw [hj']

private theorem finSum_extend (m1 m2 : Nat) (hle : m1 ≤ m2) (f : Nat → K.Carrier)
    (h0 : ∀ k, m1 ≤ k → k < m2 → f k = K.zero) :
    finSum K.zero K.add m1 (fun i => f i.val) = finSum K.zero K.add m2 (fun i => f i.val) := by
  induction m2 with
  | zero =>
    have : m1 = 0 := by omega
    subst this; rfl
  | succ m2 ih =>
    by_cases hlt : m1 ≤ m2
    · simp only [finSum]
      have hih := ih hlt (fun k hk1 hk2 => h0 k hk1 (Nat.lt_succ_of_lt hk2))
      simp only [Fin.val_last]
      rw [h0 m2 hlt (Nat.lt_succ_self m2), add_zeroK]
      exact hih
    · have : m1 = m2 + 1 := by omega
      subst this; rfl

private theorem finSum_fin0_succ (m : Nat) (f : Fin (m + 1) → K.Carrier) :
    finSum K.zero K.add (m + 1) f = K.add (f 0) (finSum K.zero K.add m (fun i => f i.succ)) := by
  induction m with
  | zero =>
    simp only [finSum, K.zero_add, add_zeroK]
    rfl
  | succ m ih =>
    change K.add (finSum K.zero K.add (m + 1) (fun i => f i.castSucc)) (f (Fin.last (m + 1))) =
      K.add (f 0) (K.add (finSum K.zero K.add m (fun i => f i.succ.castSucc)) (f (Fin.last m).succ))
    rw [ih (fun i => f i.castSucc), K.add_assoc]
    rfl

private theorem finProd_congr {m : Nat} {f g : Fin m → K.Carrier} (h : ∀ i, f i = g i) :
    finProd K.one K.mul m f = finProd K.one K.mul m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [finProd]
    rw [ih (fun i => h i.castSucc), h (Fin.last m)]

private theorem finProd_mul (m : Nat) (f g : Fin m → K.Carrier) :
    finProd K.one K.mul m (fun i => K.mul (f i) (g i)) =
      K.mul (finProd K.one K.mul m f) (finProd K.one K.mul m g) := by
  induction m with
  | zero => simp only [finProd, K.one_mul]
  | succ m ih =>
    simp only [finProd, ih]
    have h4 : ∀ a b c d : K.Carrier, K.mul (K.mul a b) (K.mul c d) = K.mul (K.mul a c) (K.mul b d) := by
      intro a b c d
      rw [K.mul_assoc a b (K.mul c d), ← K.mul_assoc b c d, K.mul_comm b c, K.mul_assoc c b d, ← K.mul_assoc a c]
    exact h4 _ _ _ _

private theorem powRing_add (a : K.Carrier) (m n : Nat) :
    powRing K.one K.mul a (m + n) = K.mul (powRing K.one K.mul a m) (powRing K.one K.mul a n) := by
  induction n with
  | zero => simp only [Nat.add_zero, powRing, mul_oneK]
  | succ n ih => change powRing K.one K.mul a ((m + n) + 1) = _; simp only [powRing, ih, K.mul_assoc]

private theorem powRing_mul (a b : K.Carrier) (m : Nat) :
    powRing K.one K.mul (K.mul a b) m =
      K.mul (powRing K.one K.mul a m) (powRing K.one K.mul b m) := by
  induction m with
  | zero => simp only [powRing, K.one_mul]
  | succ m ih =>
    simp only [powRing, ih]
    rw [K.mul_assoc, ← K.mul_assoc (powRing K.one K.mul b m), K.mul_comm (powRing K.one K.mul b m),
        K.mul_assoc a, ← K.mul_assoc]

private theorem powRing_zero_pos (m : Nat) (hm : 0 < m) :
    powRing K.one K.mul K.zero m = K.zero := by
  cases m with
  | zero => omega
  | succ m => simp only [powRing, mul_zeroK]

private theorem powRing_one (m : Nat) : powRing K.one K.mul K.one m = K.one := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [powRing, ih, K.one_mul]

private theorem totalDeg_finCons {n : Nat} (k : Nat) (e : Fin n → Nat) :
    totalDeg (finCons k e) = k + totalDeg e := by
  induction n with
  | zero =>
    simp only [totalDeg, finSum, finCons, Nat.zero_add, Nat.add_zero]; rfl
  | succ n ih =>
    simp only [totalDeg, finSum]
    have hprev := ih (fun i => e i.castSucc)
    simp only [totalDeg] at hprev
    have h1 : (fun i : Fin (n + 1) => finCons k e i.castSucc) = finCons k (fun i => e i.castSucc) := by
      funext i; cases i using Fin.cases with
      | zero => rfl
      | succ j => rfl
    change finSum 0 (· + ·) (n + 1) (fun i => finCons k e i.castSucc) + finCons k e (Fin.last (n + 1)) = _
    rw [h1, hprev]
    have hlast : finCons k e (Fin.last (n + 1)) = e (Fin.last n) := rfl
    rw [hlast]; omega

private theorem le_totalDeg {n : Nat} (e : Fin n → Nat) (i : Fin n) : e i ≤ totalDeg e := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    simp only [totalDeg, finSum]
    by_cases hi : i = Fin.last n
    · subst hi; omega
    · have hilt : i.val < n := by
        have := i.isLt
        have hne : i.val ≠ n := fun hv => hi (Fin.ext hv)
        omega
      have h := ih (fun j => e j.castSucc) ⟨i.val, hilt⟩
      simp only [totalDeg] at h
      have heq : (⟨i.val, hilt⟩ : Fin n).castSucc = i := Fin.ext rfl
      rw [heq] at h; exact Nat.le_trans h (Nat.le_add_right _ _)

private theorem boxSum_congr {n D : Nat} {f g : (Fin n → Nat) → K.Carrier}
    (h : ∀ e, (∀ i, e i ≤ D) → f e = g e) :
    boxSum K.zero K.add n D f = boxSum K.zero K.add n D g := by
  induction n with
  | zero => exact h (fun i => nomatch i) (fun i => nomatch i)
  | succ n ih =>
    simp only [boxSum]
    apply finSum_congr
    intro k
    apply ih
    intro e he
    apply h
    intro i
    cases i using Fin.cases with
    | zero => exact Nat.le_of_lt_succ k.isLt
    | succ j => exact he j

private theorem boxSum_zero (n D : Nat) (f : (Fin n → Nat) → K.Carrier)
    (h : ∀ e, (∀ i, e i ≤ D) → f e = K.zero) :
    boxSum K.zero K.add n D f = K.zero := by
  induction n with
  | zero => exact h (fun i => nomatch i) (fun i => nomatch i)
  | succ n ih =>
    simp only [boxSum]
    apply finSum_zero
    intro k
    apply ih
    intro e he
    apply h
    intro i
    cases i using Fin.cases with
    | zero => exact Nat.le_of_lt_succ k.isLt
    | succ j => exact he j

private theorem boxSum_add (n D : Nat) (f g : (Fin n → Nat) → K.Carrier) :
    boxSum K.zero K.add n D (fun e => K.add (f e) (g e)) =
      K.add (boxSum K.zero K.add n D f) (boxSum K.zero K.add n D g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [boxSum]
    rw [← finSum_add]
    exact finSum_congr K (fun k => ih _ _)

private theorem boxSum_smul (n D : Nat) (c : K.Carrier) (f : (Fin n → Nat) → K.Carrier) :
    boxSum K.zero K.add n D (fun e => K.mul c (f e)) =
      K.mul c (boxSum K.zero K.add n D f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [boxSum]
    rw [← finSum_smul]
    exact finSum_congr K (fun k => ih _)

private theorem boxSum_eq_of_ge {n D1 D2 : Nat} (hle : D1 ≤ D2)
    (f : (Fin n → Nat) → K.Carrier)
    (h0 : ∀ e, (∃ i, D1 < e i) → f e = K.zero) :
    boxSum K.zero K.add n D1 f = boxSum K.zero K.add n D2 f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [boxSum]
    trans (finSum K.zero K.add (D1 + 1) fun k => boxSum K.zero K.add n D2 fun e => f (finCons k.val e))
    · apply finSum_congr; intro k
      exact ih (fun e => f (finCons k.val e)) (fun e ⟨i, hi⟩ => h0 _ ⟨i.succ, hi⟩)
    · exact finSum_extend K (D1 + 1) (D2 + 1) (Nat.succ_le_succ hle)
        (fun k => boxSum K.zero K.add n D2 fun e => f (finCons k e))
        (fun k hk1 _ => boxSum_zero K n D2 _ (fun e _ => h0 (finCons k e) ⟨0, by simp [finCons]; omega⟩))

private theorem boxSum_single {n D : Nat} (e0 : Fin n → Nat) (he0 : ∀ i, e0 i ≤ D)
    (f : (Fin n → Nat) → K.Carrier) (h0 : ∀ e, (∀ i, e i ≤ D) → e ≠ e0 → f e = K.zero) :
    boxSum K.zero K.add n D f = f e0 := by
  induction n with
  | zero =>
    simp only [boxSum]
    congr 1; funext i; exact Fin.elim0 i
  | succ n ih =>
    simp only [boxSum]
    let k0 : Fin (D + 1) := ⟨e0 0, Nat.lt_succ_of_le (he0 0)⟩
    rw [finSum_single K k0 _ (fun k hk => by
      apply boxSum_zero
      intro e he
      apply h0
      · intro i; cases i using Fin.cases with
        | zero => exact Nat.le_of_lt_succ k.isLt
        | succ j => exact he j
      · intro heq; apply hk; apply Fin.ext
        have := congrFun heq 0
        exact this)]
    rw [ih (fun j => e0 j.succ) (fun j => he0 j.succ) (fun e => f (finCons k0.val e)) (fun e he hne => by
      apply h0
      · intro i; cases i using Fin.cases with
        | zero => exact he0 0
        | succ j => exact he j
      · intro heq; apply hne; funext j
        have := congrFun heq j.succ
        exact this)]
    have : finCons k0.val (fun j => e0 j.succ) = e0 := by
      funext i; cases i using Fin.cases with
      | zero => rfl
      | succ j => rfl
    rw [this]

end SumProdLemmas

/-! ### 1c. `MvPoly` algebraic laws & Polynomial Identity Theorem -/

section MvPolyLemmas

variable (K : AlgClosedCharZeroField)

private theorem MvPoly.ext {n : Nat} {p q : MvPoly K n} (h : ∀ e, p.coeff e = q.coeff e) : p = q := by
  cases p; cases q; congr; funext e; exact h e

private theorem MvPoly.eval_eq_boxSum {n : Nat} (p : MvPoly K n) (x : Fin n → K.Carrier)
    (D : Nat) (hD : ∀ e, D < totalDeg e → p.coeff e = K.zero) :
    MvPoly.eval p x = boxSum K.zero K.add n D fun e => K.mul (p.coeff e) (MvPoly.evalMonomial K x e) := by
  unfold MvPoly.eval
  let D0 := Classical.choose p.hasDegBound
  have hD0 : ∀ e, D0 < totalDeg e → p.coeff e = K.zero := Classical.choose_spec p.hasDegBound
  have h1 := boxSum_eq_of_ge K (Nat.le_max_left D0 D)
    (fun e => K.mul (p.coeff e) (MvPoly.evalMonomial K x e))
    (fun e ⟨i, hi⟩ => by rw [hD0 e (Nat.lt_of_lt_of_le hi (le_totalDeg e i)), zero_mulK])
  have h2 := boxSum_eq_of_ge K (Nat.le_max_right D0 D)
    (fun e => K.mul (p.coeff e) (MvPoly.evalMonomial K x e))
    (fun e ⟨i, hi⟩ => by rw [hD e (Nat.lt_of_lt_of_le hi (le_totalDeg e i)), zero_mulK])
  exact h1.trans h2.symm

private theorem MvPoly.eval_zero {n : Nat} (x : Fin n → K.Carrier) :
    MvPoly.eval (MvPoly.zero K n) x = K.zero := by
  rw [MvPoly.eval_eq_boxSum K _ x 0 (fun _ _ => rfl)]
  exact boxSum_zero K n 0 _ (fun _ _ => zero_mulK K _)

private theorem MvPoly.eval_const {n : Nat} (c : K.Carrier) (x : Fin n → K.Carrier) :
    MvPoly.eval (MvPoly.const K n c) x = c := by
  rw [MvPoly.eval_eq_boxSum K _ x 0 (fun _ h => if_neg (Nat.ne_of_gt h))]
  rw [boxSum_single K (fun _ => 0) (fun _ => Nat.le_refl 0) _ (fun e he hne => by
    exfalso; apply hne; funext i; have := he i; omega)]
  have htd0 : ∀ m, totalDeg (fun _ : Fin m => 0) = 0 := by
    intro m; induction m with
    | zero => rfl
    | succ m ih => change totalDeg (fun _ : Fin m => 0) + 0 = 0; rw [ih]
  have hmon0 : ∀ m (y : Fin m → K.Carrier), MvPoly.evalMonomial K y (fun _ => 0) = K.one := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro y
      change K.mul (MvPoly.evalMonomial K (fun i => y i.castSucc) (fun _ => 0)) K.one = K.one
      rw [ih (fun i => y i.castSucc), K.one_mul]
  simp only [MvPoly.const, htd0 n, ↓reduceIte, hmon0 n x, mul_oneK]

private theorem MvPoly.eval_add {n : Nat} (p q : MvPoly K n) (x : Fin n → K.Carrier) :
    MvPoly.eval (MvPoly.add p q) x = K.add (MvPoly.eval p x) (MvPoly.eval q x) := by
  let ⟨Dp, hDp⟩ := p.hasDegBound
  let ⟨Dq, hDq⟩ := q.hasDegBound
  let D := max Dp Dq
  rw [MvPoly.eval_eq_boxSum K (MvPoly.add p q) x D (fun e he => by
        simp only [MvPoly.add]
        rw [hDp e (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) he),
            hDq e (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) he), K.zero_add]),
      MvPoly.eval_eq_boxSum K p x D (fun e he => hDp e (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) he)),
      MvPoly.eval_eq_boxSum K q x D (fun e he => hDq e (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) he)),
      ← boxSum_add]
  exact boxSum_congr K (fun e _ => right_distribK K _ _ _)

private theorem MvPoly.eval_smul {n : Nat} (c : K.Carrier) (p : MvPoly K n) (x : Fin n → K.Carrier) :
    MvPoly.eval (MvPoly.smul c p) x = K.mul c (MvPoly.eval p x) := by
  let ⟨Dp, hDp⟩ := p.hasDegBound
  rw [MvPoly.eval_eq_boxSum K (MvPoly.smul c p) x Dp (fun e he => by
        simp only [MvPoly.smul]; rw [hDp e he, mul_zeroK]),
      MvPoly.eval_eq_boxSum K p x Dp hDp,
      ← boxSum_smul]
  exact boxSum_congr K (fun e _ => K.mul_assoc _ _ _)

private theorem evalMonomial_add {n : Nat} (x : Fin n → K.Carrier) (e1 e2 : Fin n → Nat) :
    MvPoly.evalMonomial K x (fun i => e1 i + e2 i) =
      K.mul (MvPoly.evalMonomial K x e1) (MvPoly.evalMonomial K x e2) := by
  unfold MvPoly.evalMonomial
  rw [← finProd_mul]
  exact finProd_congr K (fun i => powRing_add K (x i) (e1 i) (e2 i))

private theorem boxSum_mul_cauchy (n D : Nat) (f g : (Fin n → Nat) → K.Carrier)
    (hf : ∀ e, (∃ i, D < e i) → f e = K.zero)
    (hg : ∀ e, (∃ i, D < e i) → g e = K.zero) :
    K.mul (boxSum K.zero K.add n D f) (boxSum K.zero K.add n D g) =
      boxSum K.zero K.add n (2 * D) fun e =>
        subBoxSum K.zero K.add e fun e1 => K.mul (f e1) (g (fun i => e i - e1 i)) := by
  induction n with
  | zero =>
    simp only [boxSum, subBoxSum]
    congr 1; congr 1; funext i; exact Fin.elim0 i
  | succ n ih =>
    simp only [boxSum, subBoxSum]
    -- Expand product of two finSums of length D + 1 into a Cauchy sum of length 2*D + 1
    rw [← finSum_mul_right]
    have hstep : ∀ k1 : Fin (D + 1),
        K.mul (boxSum K.zero K.add n D fun e => f (finCons k1.val e))
          (finSum K.zero K.add (D + 1) fun k2 => boxSum K.zero K.add n D fun e => g (finCons k2.val e)) =
        finSum K.zero K.add (D + 1) fun k2 =>
          boxSum K.zero K.add n (2 * D) fun e =>
            subBoxSum K.zero K.add e fun e1 =>
              K.mul (f (finCons k1.val e1)) (g (finCons k2.val (fun i => e i - e1 i))) := by
      intro k1
      rw [← finSum_smul]
      apply finSum_congr; intro k2
      exact ih (fun e => f (finCons k1.val e)) (fun e => g (finCons k2.val e))
        (fun e ⟨i, hi⟩ => hf _ ⟨i.succ, hi⟩) (fun e ⟨i, hi⟩ => hg _ ⟨i.succ, hi⟩)
    rw [finSum_congr K hstep]
    -- Now prove 1D Cauchy identity for h(k1, k2) = boxSum ...
    let H : Nat → Nat → K.Carrier := fun k1 k2 =>
      boxSum K.zero K.add n (2 * D) fun e =>
        subBoxSum K.zero K.add e fun e1 =>
          K.mul (f (finCons k1 e1)) (g (finCons k2 (fun i => e i - e1 i)))
    have hH0L : ∀ k1 k2, D < k1 → H k1 k2 = K.zero := fun k1 k2 hk => by
      apply boxSum_zero; intro e _
      have hsub0 : ∀ {m : Nat} (ev : Fin m → Nat) (u : (Fin m → Nat) → K.Carrier),
          (∀ e1, u e1 = K.zero) → subBoxSum K.zero K.add ev u = K.zero := by
        intro m; induction m with
        | zero => intro _ u hu; exact hu _
        | succ m ihm => intro ev u hu; simp only [subBoxSum]; exact finSum_zero K _ _ (fun k => ihm _ _ (fun _ => hu _))
      apply hsub0; intro e1; rw [hf _ ⟨0, hk⟩, zero_mulK]
    have hH0R : ∀ k1 k2, D < k2 → H k1 k2 = K.zero := fun k1 k2 hk => by
      apply boxSum_zero; intro e _
      have hsub0 : ∀ {m : Nat} (ev : Fin m → Nat) (u : (Fin m → Nat) → K.Carrier),
          (∀ e1, u e1 = K.zero) → subBoxSum K.zero K.add ev u = K.zero := by
        intro m; induction m with
        | zero => intro _ u hu; exact hu _
        | succ m ihm => intro ev u hu; simp only [subBoxSum]; exact finSum_zero K _ _ (fun k => ihm _ _ (fun _ => hu _))
      apply hsub0; intro e1; rw [hg _ ⟨0, hk⟩, mul_zeroK]
    -- Match RHS to finSum (2*D+1) k => finSum (k+1) k1 => H k1 (k - k1)
    have hRHS : (finSum K.zero K.add (2 * D + 1) fun k =>
        boxSum K.zero K.add n (2 * D) fun e =>
          finSum K.zero K.add (k.val + 1) fun k1 =>
            subBoxSum K.zero K.add e fun e1 =>
              K.mul (f (finCons k1.val e1)) (g (fun i => finCons k.val e i - finCons k1.val e1 i))) =
        finSum K.zero K.add (2 * D + 1) fun k =>
          finSum K.zero K.add (k.val + 1) fun k1 => H k1.val (k.val - k1.val) := by
      apply finSum_congr; intro k
      -- Commute boxSum and finSum
      have hcomm : ∀ (m B L : Nat) (F : Fin L → (Fin m → Nat) → K.Carrier),
          boxSum K.zero K.add m B (fun e => finSum K.zero K.add L (fun j => F j e)) =
            finSum K.zero K.add L (fun j => boxSum K.zero K.add m B (fun e => F j e)) := by
        intro m B L
        induction L with
        | zero => intro F; exact boxSum_zero K m B _ (fun _ _ => rfl)
        | succ L ihL =>
          intro F
          simp only [finSum]
          rw [boxSum_add, ihL]
      rw [hcomm]
      apply finSum_congr; intro k1
      apply boxSum_congr; intro e _
      have hsubEq : ∀ {m : Nat} (ev : Fin m → Nat) (u v : (Fin m → Nat) → K.Carrier),
          (∀ e1, u e1 = v e1) → subBoxSum K.zero K.add ev u = subBoxSum K.zero K.add ev v := by
        intro m; induction m with
        | zero => intro _ _ _ h; exact h _
        | succ m ihm => intro ev _ _ h; simp only [subBoxSum]; exact finSum_congr K (fun _ => ihm _ _ _ (fun _ => h _))
      apply hsubEq; intro e1
      have hfc : (fun i : Fin (n + 1) => finCons k.val e i - finCons k1.val e1 i) =
          finCons (k.val - k1.val) (fun i => e i - e1 i) := by
        funext i; cases i using Fin.cases with
        | zero => rfl
        | succ j => rfl
      rw [hfc]
    -- Now prove 1D Cauchy sum: ∑_{k1 ≤ D} ∑_{k2 ≤ D} H k1 k2 = ∑_{k ≤ 2D} ∑_{k1 ≤ k} H k1 (k - k1)
    have h1D : finSum K.zero K.add (D + 1) (fun k1 => finSum K.zero K.add (D + 1) (fun k2 => H k1.val k2.val)) =
        finSum K.zero K.add (2 * D + 1) (fun k => finSum K.zero K.add (k.val + 1) (fun k1 => H k1.val (k.val - k1.val))) := by
      -- Extend inner sum on RHS to 2D+1 using a delta indicator
      have hR : ∀ k : Fin (2 * D + 1),
          finSum K.zero K.add (k.val + 1) (fun k1 => H k1.val (k.val - k1.val)) =
            finSum K.zero K.add (D + 1) (fun k1 =>
              if k1.val ≤ k.val then H k1.val (k.val - k1.val) else K.zero) := by
        intro k
        by_cases hk : k.val ≤ D
        · have hpre : finSum K.zero K.add (k.val + 1) (fun k1 => H k1.val (k.val - k1.val)) =
              finSum K.zero K.add (k.val + 1) (fun k1 => if k1.val ≤ k.val then H k1.val (k.val - k1.val) else K.zero) :=
            finSum_congr K (fun k1 => (if_pos (Nat.le_of_lt_succ k1.isLt)).symm)
          rw [hpre, finSum_extend K (k.val + 1) (D + 1) (Nat.succ_le_succ hk)
            (fun k1 => if k1 ≤ k.val then H k1 (k.val - k1) else K.zero)
            (fun k1 hk1 _ => if_neg (by omega))]
        · symm
          rw [finSum_extend K (D + 1) (k.val + 1) (by omega)
            (fun k1 => if k1 ≤ k.val then H k1 (k.val - k1) else K.zero)
            (fun k1 hk1 _ => by split; exact hH0L k1 _ (by omega); rfl)]
          exact finSum_congr K (fun k1 => by rw [if_pos (Nat.le_of_lt_succ k1.isLt)])
      rw [finSum_congr K hR, finSum_comm K (2 * D + 1)]
      apply finSum_congr K; intro k1
      -- Prove ∑_{k2 ≤ D} H k1 k2 = ∑_{k ≤ 2D} (if k1 ≤ k then H k1 (k - k1) else 0)
      have hshift : ∀ M : Nat, k1.val ≤ M →
          finSum K.zero K.add (M + 1) (fun k => if k1.val ≤ k.val then H k1.val (k.val - k1.val) else K.zero) =
            finSum K.zero K.add (M - k1.val + 1) (fun k2 => H k1.val k2.val) := by
        have hEqLen : ∀ (a b : Nat) (hab : a = b) (g1 : Fin a → K.Carrier) (g2 : Fin b → K.Carrier),
            (∀ i : Fin a, g1 i = g2 ⟨i.val, by omega⟩) → finSum K.zero K.add a g1 = finSum K.zero K.add b g2 := by
          intro a b hab; subst hab; intro _ _ h; exact finSum_congr K h
        intro M hM
        induction M with
        | zero =>
          have hk10 : k1.val = 0 := by omega
          rw [hEqLen (0 - k1.val + 1) 1 (by omega) _ (fun k2 => H k1.val k2.val) (fun _ => rfl)]
          simp only [finSum, Fin.val_last, hk10, Nat.le_refl, ↓reduceIte, Nat.sub_zero]
        | succ M ihM =>
          have hLstep : finSum K.zero K.add (M + 2) (fun k => if k1.val ≤ k.val then H k1.val (k.val - k1.val) else K.zero) =
              K.add (finSum K.zero K.add (M + 1) (fun k => if k1.val ≤ k.val then H k1.val (k.val - k1.val) else K.zero))
                (H k1.val (M + 1 - k1.val)) := by
            change K.add (finSum K.zero K.add (M + 1) (fun k => if k1.val ≤ k.castSucc.val then H k1.val (k.castSucc.val - k1.val) else K.zero))
              (if k1.val ≤ (Fin.last (M + 1)).val then H k1.val ((Fin.last (M + 1)).val - k1.val) else K.zero) = _
            simp only [Fin.val_castSucc, Fin.val_last, if_pos hM]
          rw [hLstep]
          by_cases hlt : k1.val ≤ M
          · rw [ihM hlt]
            rw [hEqLen (M + 1 - k1.val + 1) ((M - k1.val + 1) + 1) (by omega) _
              (fun k2 => H k1.val k2.val) (fun _ => rfl)]
            change _ = K.add (finSum K.zero K.add (M - k1.val + 1) (fun k2 => H k1.val k2.castSucc.val))
              (H k1.val (Fin.last (M - k1.val + 1)).val)
            simp only [Fin.val_castSucc, Fin.val_last]
            congr 1; congr 1; omega
          · have heq : k1.val = M + 1 := by omega
            rw [finSum_zero K (M + 1) _ (fun k => if_neg (by omega)), K.zero_add]
            rw [hEqLen (M + 1 - k1.val + 1) 1 (by omega) _ (fun k2 => H k1.val k2.val) (fun _ => rfl)]
            simp only [finSum, Fin.val_last, K.zero_add, heq, Nat.sub_self]
      rw [hshift (2 * D) (by omega)]
      exact finSum_extend K (D + 1) (2 * D - k1.val + 1) (by omega)
        (fun k2 => H k1.val k2) (fun k2 hk2 _ => hH0R k1.val k2 (by omega))
    exact h1D.trans hRHS.symm

private theorem MvPoly.eval_mul {n : Nat} (p q : MvPoly K n) (x : Fin n → K.Carrier) :
    MvPoly.eval (MvPoly.mul p q) x = K.mul (MvPoly.eval p x) (MvPoly.eval q x) := by
  let ⟨Dp, hDp⟩ := p.hasDegBound
  let ⟨Dq, hDq⟩ := q.hasDegBound
  let D := max Dp Dq
  have hDp' : ∀ e, D < totalDeg e → p.coeff e = K.zero :=
    fun e he => hDp e (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) he)
  have hDq' : ∀ e, D < totalDeg e → q.coeff e = K.zero :=
    fun e he => hDq e (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) he)
  rw [MvPoly.eval_eq_boxSum K p x D hDp', MvPoly.eval_eq_boxSum K q x D hDq']
  rw [boxSum_mul_cauchy K n D
    (fun e => K.mul (p.coeff e) (MvPoly.evalMonomial K x e))
    (fun e => K.mul (q.coeff e) (MvPoly.evalMonomial K x e))
    (fun e ⟨i, hi⟩ => by rw [hDp' e (Nat.lt_of_lt_of_le hi (le_totalDeg e i)), zero_mulK])
    (fun e ⟨i, hi⟩ => by rw [hDq' e (Nat.lt_of_lt_of_le hi (le_totalDeg e i)), zero_mulK])]
  have hmulD : ∀ e, 2 * D < totalDeg e → (MvPoly.mul p q).coeff e = K.zero := by
    intro e he
    simp only [MvPoly.mul]
    have hsub0 : ∀ {m : Nat} (ev : Fin m → Nat) (u : (Fin m → Nat) → K.Carrier),
        (∀ e1, (∀ i, e1 i ≤ ev i) → u e1 = K.zero) → subBoxSum K.zero K.add ev u = K.zero := by
      intro m; induction m with
      | zero => intro _ u hu; exact hu _ (fun i => Fin.elim0 i)
      | succ m ihm =>
        intro ev u hu; simp only [subBoxSum]
        exact finSum_zero K _ _ (fun k => ihm _ _ (fun e1 he1 => hu _ (fun i => by
          cases i using Fin.cases with
          | zero => exact Nat.le_of_lt_succ k.isLt
          | succ j => exact he1 j)))
    have hsplit : ∀ {m : Nat} (ev e1 : Fin m → Nat), (∀ i, e1 i ≤ ev i) →
        totalDeg e1 + totalDeg (fun i => ev i - e1 i) = totalDeg ev := by
      intro m; induction m with
      | zero => intro _ _ _; rfl
      | succ m ihm =>
        intro ev e1 hle; simp only [totalDeg, finSum]
        have hp := ihm (fun i => ev i.castSucc) (fun i => e1 i.castSucc) (fun i => hle i.castSucc)
        simp only [totalDeg] at hp; have := hle (Fin.last m); omega
    apply hsub0; intro e1 hle
    have := hsplit e e1 hle
    by_cases h1 : D < totalDeg e1
    · rw [hDp' e1 h1, zero_mulK]
    · rw [hDq' _ (by omega), mul_zeroK]
  rw [MvPoly.eval_eq_boxSum K (MvPoly.mul p q) x (2 * D) hmulD]
  apply boxSum_congr; intro e _
  simp only [MvPoly.mul]
  -- Pull evalMonomial K x e into subBoxSum
  have hpull : ∀ {m : Nat} (ev : Fin m → Nat) (u : (Fin m → Nat) → K.Carrier) (c : K.Carrier),
      K.mul (subBoxSum K.zero K.add ev u) c =
        subBoxSum K.zero K.add ev (fun e1 => K.mul (u e1) c) := by
    intro m; induction m with
    | zero => intro _ _ _; rfl
    | succ m ihm =>
      intro ev u c; simp only [subBoxSum]
      rw [← finSum_mul_right]
      exact finSum_congr K (fun k => ihm _ _ c)
  rw [hpull]
  have hsubEq : ∀ {m : Nat} (ev : Fin m → Nat) (u v : (Fin m → Nat) → K.Carrier),
      (∀ e1, (∀ i, e1 i ≤ ev i) → u e1 = v e1) →
        subBoxSum K.zero K.add ev u = subBoxSum K.zero K.add ev v := by
    intro m; induction m with
    | zero => intro _ _ _ h; exact h _ (fun i => Fin.elim0 i)
    | succ m ihm =>
      intro ev _ _ h; simp only [subBoxSum]
      exact finSum_congr K (fun k => ihm _ _ _ (fun e1 he1 => h _ (fun i => by
        cases i using Fin.cases with
        | zero => exact Nat.le_of_lt_succ k.isLt
        | succ j => exact he1 j)))
  apply hsubEq; intro e1 hle
  have hmon : MvPoly.evalMonomial K x e = K.mul (MvPoly.evalMonomial K x e1) (MvPoly.evalMonomial K x (fun i => e i - e1 i)) := by
    have heSplit : e = (fun i => e1 i + (e i - e1 i)) := funext fun i => by have := hle i; omega
    rw [← evalMonomial_add K x e1 (fun i => e i - e1 i), ← heSplit]
  rw [hmon, K.mul_assoc, K.mul_assoc, ← K.mul_assoc (q.coeff _), K.mul_comm (q.coeff _), K.mul_assoc]

private theorem MvPoly.eval_powRing {n : Nat} (p : MvPoly K n) (k : Nat) (x : Fin n → K.Carrier) :
    MvPoly.eval (powRing (MvPoly.const K n K.one) MvPoly.mul p k) x =
      powRing K.one K.mul (MvPoly.eval p x) k := by
  induction k with
  | zero => exact MvPoly.eval_const K K.one x
  | succ k ih => simp only [powRing, MvPoly.eval_mul, ih]

private theorem MvPoly.eval_finProd {m n : Nat} (g : Fin m → MvPoly K n) (x : Fin n → K.Carrier) :
    MvPoly.eval (finProd (MvPoly.const K n K.one) MvPoly.mul m g) x =
      finProd K.one K.mul m (fun j => MvPoly.eval (g j) x) := by
  induction m with
  | zero => exact MvPoly.eval_const K K.one x
  | succ m ih => simp only [finProd, MvPoly.eval_mul, ih (fun j => g j.castSucc)]

private theorem MvPoly.eval_boxSum {m n D : Nat} (F : (Fin m → Nat) → MvPoly K n)
    (x : Fin n → K.Carrier) :
    MvPoly.eval (boxSum (MvPoly.zero K n) MvPoly.add m D F) x =
      boxSum K.zero K.add m D (fun e => MvPoly.eval (F e) x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [boxSum]
    have hfin : ∀ L (G : Fin L → MvPoly K n),
        MvPoly.eval (finSum (MvPoly.zero K n) MvPoly.add L G) x =
          finSum K.zero K.add L (fun k => MvPoly.eval (G k) x) := by
      intro L; induction L with
      | zero => intro _; exact MvPoly.eval_zero K x
      | succ L ihL => intro G; simp only [finSum, MvPoly.eval_add, ihL]
    rw [hfin]
    exact finSum_congr K (fun k => ih _)

private theorem MvPoly.eval_evalSubst {m n : Nat} (P : MvPoly K m) (g : Fin m → MvPoly K n)
    (x : Fin n → K.Carrier) :
    MvPoly.eval (MvPoly.evalSubst P g) x = MvPoly.eval P (fun j => MvPoly.eval (g j) x) := by
  unfold MvPoly.evalSubst
  rw [MvPoly.eval_boxSum]
  let D := Classical.choose P.hasDegBound
  have hD := Classical.choose_spec P.hasDegBound
  rw [MvPoly.eval_eq_boxSum K P (fun j => MvPoly.eval (g j) x) D hD]
  apply boxSum_congr; intro e _
  rw [MvPoly.eval_smul, MvPoly.eval_finProd]
  congr 1
  unfold MvPoly.evalMonomial
  exact finProd_congr K (fun j => MvPoly.eval_powRing K (g j) (e j) x)

/-! ### 1d. Univariate root bound and Multivariate Polynomial Identity Theorem -/

private theorem pow_sub_pow (a b : K.Carrier) (k : Nat) :
    subK K (powRing K.one K.mul a (k + 1)) (powRing K.one K.mul b (k + 1)) =
      K.mul (subK K a b)
        (finSum K.zero K.add (k + 1) fun t =>
          K.mul (powRing K.one K.mul a t.val) (powRing K.one K.mul b (k - t.val))) := by
  induction k with
  | zero =>
    simp only [finSum, Fin.val_last, K.zero_add, Nat.sub_self, powRing, K.one_mul, mul_oneK]
  | succ k ih =>
    -- (a - b) * ∑_{t ≤ k+1} a^t b^{k+1-t}
    -- = (a - b) * (b * ∑_{t ≤ k} a^t b^{k-t} + a^{k+1})
    -- = b * (a^{k+1} - b^{k+1}) + (a - b) * a^{k+1} = a^{k+2} - b^{k+2}
    have hsplit : finSum K.zero K.add (k + 2) (fun t =>
        K.mul (powRing K.one K.mul a t.val) (powRing K.one K.mul b (k + 1 - t.val))) =
        K.add (K.mul (finSum K.zero K.add (k + 1) fun t =>
            K.mul (powRing K.one K.mul a t.val) (powRing K.one K.mul b (k - t.val))) b)
          (powRing K.one K.mul a (k + 1)) := by
      change K.add (finSum K.zero K.add (k + 1) fun t =>
          K.mul (powRing K.one K.mul a t.castSucc.val) (powRing K.one K.mul b (k + 1 - t.castSucc.val)))
        (K.mul (powRing K.one K.mul a (Fin.last (k + 1)).val) (powRing K.one K.mul b (k + 1 - (Fin.last (k + 1)).val))) = _
      simp only [Fin.val_castSucc, Fin.val_last, Nat.sub_self, powRing, mul_oneK]
      congr 1
      symm; rw [← finSum_mul_right]
      apply finSum_congr; intro t
      have hsub : k + 1 - t.val = (k - t.val) + 1 := by omega
      rw [hsub]; simp only [powRing, K.mul_assoc]
    rw [hsplit, K.left_distrib, ← K.mul_assoc, ← ih]
    -- Goal: a^{k+2} - b^{k+2} = (a^{k+1} - b^{k+1})*b + (a - b)*a^{k+1}
    dsimp only [subK]
    rw [right_distribK, right_distribK, neg_mulK, neg_mulK]
    change K.add (K.mul (powRing K.one K.mul a (k + 1)) a) (K.neg (K.mul (powRing K.one K.mul b (k + 1)) b)) =
      K.add (K.add (K.mul (powRing K.one K.mul a (k + 1)) b) (K.neg (K.mul (powRing K.one K.mul b (k + 1)) b)))
        (K.add (K.mul a (powRing K.one K.mul a (k + 1))) (K.neg (K.mul b (powRing K.one K.mul a (k + 1)))))
    rw [K.mul_comm a (powRing K.one K.mul a (k + 1)), K.mul_comm b (powRing K.one K.mul a (k + 1))]
    have hcan : ∀ X Y Z : K.Carrier, K.add Z (K.neg Y) = K.add (K.add X (K.neg Y)) (K.add Z (K.neg X)) := by
      intro X Y Z
      rw [K.add_comm X (K.neg Y), K.add_assoc (K.neg Y) X, K.add_comm Z (K.neg X),
          ← K.add_assoc X (K.neg X) Z, K.add_neg, K.zero_add, K.add_comm]
    exact hcan _ _ _

private theorem uni_poly_zero_of_distinct_roots (D : Nat) :
    ∀ (xs : Fin (D + 1) → K.Carrier), Function.Injective xs → ∀ (c : Nat → K.Carrier),
      (∀ j : Fin (D + 1), finSum K.zero K.add (D + 1)
        (fun k => K.mul (c k.val) (powRing K.one K.mul (xs j) k.val)) = K.zero) →
      ∀ k, k ≤ D → c k = K.zero := by
  induction D with
  | zero =>
    intro xs _ c hvan k hk
    have hk0 : k = 0 := by omega
    subst hk0
    have h0 := hvan 0
    simp only [finSum, K.zero_add] at h0
    have hv : (Fin.last 0).val = 0 := rfl
    rw [hv] at h0; simp only [powRing, mul_oneK] at h0; exact h0
  | succ D ih =>
    intro xs hinj c hvan
    let r := xs (Fin.last (D + 1))
    -- Define quotient coefficients b(t) = ∑_{k=t}^{D} c(k+1) * r^{k - t}
    let b : Nat → K.Carrier := fun t =>
      finSum K.zero K.add (D + 1) fun k =>
        if t ≤ k.val then K.mul (c (k.val + 1)) (powRing K.one K.mul r (k.val - t)) else K.zero
    -- Show b vanishes at xs j.castSucc for all j : Fin (D + 1)
    have hb_van : ∀ j : Fin (D + 1), finSum K.zero K.add (D + 1)
        (fun t => K.mul (b t.val) (powRing K.one K.mul (xs j.castSucc) t.val)) = K.zero := by
      intro j
      have hne : subK K (xs j.castSucc) r ≠ K.zero := by
        intro h0
        have heq := (sub_eq_zero_iffK K).mp h0
        have hidx := hinj heq
        have := congrArg Fin.val hidx
        simp only [Fin.val_castSucc, Fin.val_last] at this
        omega
      have hdiff : subK K
          (finSum K.zero K.add (D + 2) fun k => K.mul (c k.val) (powRing K.one K.mul (xs j.castSucc) k.val))
          (finSum K.zero K.add (D + 2) fun k => K.mul (c k.val) (powRing K.one K.mul r k.val)) = K.zero := by
        rw [hvan j.castSucc, hvan (Fin.last (D + 1))]; exact K.add_neg K.zero
      -- Subtract termwise and drop k = 0
      have hnegSum : ∀ m (f : Fin m → K.Carrier),
          K.neg (finSum K.zero K.add m f) = finSum K.zero K.add m (fun i => K.neg (f i)) := by
        intro m; induction m with
        | zero => intro _; exact neg_zeroK K
        | succ m ihm => intro f; simp only [finSum, neg_add_distribK, ihm]
      dsimp only [subK] at hdiff
      rw [hnegSum, ← finSum_add, finSum_fin0_succ] at hdiff
      simp only [Fin.val_zero, powRing, mul_oneK, K.add_neg, K.zero_add] at hdiff
      -- Rewrite each term c(k+1) * (x^{k+1} - r^{k+1}) using pow_sub_pow
      have hterm : finSum K.zero K.add (D + 1) (fun k =>
          K.add (K.mul (c (k.val + 1)) (powRing K.one K.mul (xs j.castSucc) (k.val + 1)))
            (K.neg (K.mul (c (k.val + 1)) (powRing K.one K.mul r (k.val + 1))))) =
          K.mul (subK K (xs j.castSucc) r)
            (finSum K.zero K.add (D + 1) fun t => K.mul (b t.val) (powRing K.one K.mul (xs j.castSucc) t.val)) := by
        have h1 : ∀ k : Fin (D + 1),
            K.add (K.mul (c (k.val + 1)) (powRing K.one K.mul (xs j.castSucc) (k.val + 1)))
              (K.neg (K.mul (c (k.val + 1)) (powRing K.one K.mul r (k.val + 1)))) =
            K.mul (subK K (xs j.castSucc) r)
              (finSum K.zero K.add (D + 1) fun t =>
                if t.val ≤ k.val then
                  K.mul (K.mul (c (k.val + 1)) (powRing K.one K.mul r (k.val - t.val)))
                    (powRing K.one K.mul (xs j.castSucc) t.val)
                else K.zero) := by
          intro k
          rw [← mul_negK, ← K.left_distrib]
          change K.mul (c (k.val + 1)) (subK K (powRing K.one K.mul (xs j.castSucc) (k.val + 1))
            (powRing K.one K.mul r (k.val + 1))) = _
          rw [pow_sub_pow, ← K.mul_assoc, K.mul_comm (c (k.val + 1)), K.mul_assoc]
          congr 1
          rw [← finSum_smul]
          have hpre : finSum K.zero K.add (k.val + 1) (fun t => K.mul (c (k.val + 1)) (K.mul (powRing K.one K.mul (xs j.castSucc) t.val) (powRing K.one K.mul r (k.val - t.val)))) =
              finSum K.zero K.add (k.val + 1) (fun t => if t.val ≤ k.val then K.mul (c (k.val + 1)) (K.mul (powRing K.one K.mul (xs j.castSucc) t.val) (powRing K.one K.mul r (k.val - t.val))) else K.zero) :=
            finSum_congr K (fun t => (if_pos (Nat.le_of_lt_succ t.isLt)).symm)
          rw [hpre, finSum_extend K (k.val + 1) (D + 1) (Nat.succ_le_succ (Nat.le_of_lt_succ k.isLt))
            (fun t => if t ≤ k.val then K.mul (c (k.val + 1)) (K.mul (powRing K.one K.mul (xs j.castSucc) t) (powRing K.one K.mul r (k.val - t))) else K.zero)
            (fun t ht _ => if_neg (by omega))]
          apply finSum_congr; intro t
          by_cases ht : t.val ≤ k.val
          · rw [if_pos ht, if_pos ht, K.mul_comm (powRing K.one K.mul (xs j.castSucc) t.val), K.mul_assoc]
          · rw [if_neg ht, if_neg ht]
        rw [finSum_congr K h1, finSum_smul]
        congr 1
        rw [finSum_comm]
        apply finSum_congr; intro t
        dsimp only [b]
        rw [← finSum_mul_right]
        apply finSum_congr; intro k
        by_cases ht : t.val ≤ k.val
        · rw [if_pos ht, if_pos ht]
        · rw [if_neg ht, if_neg ht, zero_mulK]
      have hdiff' : finSum K.zero K.add (D + 1) (fun k =>
          K.add (K.mul (c (k.val + 1)) (powRing K.one K.mul (xs j.castSucc) (k.val + 1)))
            (K.neg (K.mul (c (k.val + 1)) (powRing K.one K.mul r (k.val + 1))))) = K.zero := hdiff
      rw [hterm] at hdiff'
      exact (mul_eq_zeroK K hdiff').elim (fun h => absurd h hne) id
    have hb0 : ∀ t, t ≤ D → b t = K.zero :=
      ih (fun j => xs j.castSucc) (fun j1 j2 h => Fin.ext (by have := congrArg Fin.val (hinj h); exact this)) b hb_van
    -- Downward induction: c (D + 1 - d) = 0 for all d ≤ D
    have hc_pos_aux : ∀ B, ∀ d, d ≤ B → d ≤ D → c (D + 1 - d) = K.zero := by
      intro B
      induction B with
      | zero =>
        intro d hd _
        have hd0 : d = 0 := by omega
        subst hd0
        have h := hb0 D (Nat.le_refl D)
        dsimp only [b] at h
        rw [finSum_single K (Fin.last D) _ (fun k hk => if_neg (by
          have := k.isLt; have hne : k.val ≠ D := fun hv => hk (Fin.ext hv); omega))] at h
        simp only [Fin.val_last, Nat.le_refl, ↓reduceIte, Nat.sub_self, powRing, mul_oneK] at h
        exact h
      | succ B ihB =>
        intro d hd hdD
        by_cases hleB : d ≤ B
        · exact ihB d hleB hdD
        · have hdeq : d = B + 1 := by omega
          subst hdeq
          have h := hb0 (D - (B + 1)) (by omega)
          dsimp only [b] at h
          let k0 : Fin (D + 1) := ⟨D - (B + 1), by omega⟩
          rw [finSum_single K k0 _ (fun k hk => by
            by_cases hle : D - (B + 1) ≤ k.val
            · rw [if_pos hle]
              have hgt : D - (B + 1) < k.val := by
                have hne : k.val ≠ D - (B + 1) := fun hv => hk (Fin.ext hv); omega
              have hck := ihB (D - k.val) (by omega) (by omega)
              have hidx : D + 1 - (D - k.val) = k.val + 1 := by omega
              rw [hidx] at hck
              rw [hck, zero_mulK]
            · rw [if_neg hle])] at h
          simp only [k0, Nat.le_refl, ↓reduceIte, Nat.sub_self, powRing, mul_oneK] at h
          have hidx : D - (B + 1) + 1 = D + 1 - (B + 1) := by omega
          rw [hidx] at h
          exact h
    have hc_pos : ∀ d, d ≤ D → c (D + 1 - d) = K.zero := fun d hd => hc_pos_aux d d (Nat.le_refl d) hd
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0
      have h0 := hvan 0
      rw [finSum_fin0_succ] at h0
      simp only [Fin.val_zero, powRing, mul_oneK] at h0
      have hrest0 : finSum K.zero K.add (D + 1) (fun i => K.mul (c (i.val + 1)) (powRing K.one K.mul (xs 0) (i.val + 1))) = K.zero :=
        finSum_zero K (D + 1) _ (fun i => by
          have hck := hc_pos (D - i.val) (by omega)
          have hidx : D + 1 - (D - i.val) = i.val + 1 := by omega
          rw [hidx] at hck; rw [hck, zero_mulK])
      change K.add (c 0) (finSum K.zero K.add (D + 1) (fun i => K.mul (c (i.val + 1)) (powRing K.one K.mul (xs 0) (i.val + 1)))) = K.zero at h0
      rw [hrest0, add_zeroK] at h0
      exact h0
    · have hck := hc_pos (D + 1 - k) (by omega)
      have hidx : D + 1 - (D + 1 - k) = k := by omega
      rw [hidx] at hck; exact hck

private theorem eval_eq_zero_imp_eq_zero {n : Nat} (p : MvPoly K n)
    (hvan : ∀ x : Fin n → K.Carrier, MvPoly.eval p x = K.zero) :
    p = MvPoly.zero K n := by
  let ⟨D, hD⟩ := p.hasDegBound
  have hcoeff : ∀ (m : Nat) (q : MvPoly K m) (B : Nat),
      (∀ e, B < totalDeg e → q.coeff e = K.zero) →
      (∀ x : Fin m → K.Carrier, MvPoly.eval q x = K.zero) →
      ∀ e : Fin m → Nat, q.coeff e = K.zero := by
    intro m
    induction m with
    | zero =>
      intro q B hB hq e
      have h0 := hq (fun i => Fin.elim0 i)
      rw [MvPoly.eval_eq_boxSum K q _ B hB] at h0
      simp only [boxSum, MvPoly.evalMonomial, finProd, mul_oneK] at h0
      have : e = (fun i => nomatch i) := funext fun i => Fin.elim0 i
      rw [this]; exact h0
    | succ m ihm =>
      intro q B hB hq e
      -- For fixed tail `y : Fin m → K`, `x0 ↦ eval q (finCons x0 y)` is a univariate poly of deg ≤ B
      have hslice : ∀ (y : Fin m → K.Carrier) (k : Nat), k ≤ B →
          boxSum K.zero K.add m B (fun e' => K.mul (q.coeff (finCons k e')) (MvPoly.evalMonomial K y e')) = K.zero := by
        intro y
        let c : Nat → K.Carrier := fun k =>
          boxSum K.zero K.add m B (fun e' => K.mul (q.coeff (finCons k e')) (MvPoly.evalMonomial K y e'))
        apply uni_poly_zero_of_distinct_roots K B (fun j => natCastRing K.zero K.one K.add j.val)
          (fun j1 j2 h => Fin.ext (natCast_injK K h)) c
        intro j
        have hval := hq (finCons (natCastRing K.zero K.one K.add j.val) y)
        rw [MvPoly.eval_eq_boxSum K q _ B hB] at hval
        simp only [boxSum] at hval
        have hEq : finSum K.zero K.add (B + 1) (fun k => K.mul (c k.val) (powRing K.one K.mul (natCastRing K.zero K.one K.add j.val) k.val)) =
            finSum K.zero K.add (B + 1) (fun k => boxSum K.zero K.add m B (fun e' =>
              K.mul (q.coeff (finCons k.val e'))
                (MvPoly.evalMonomial K (finCons (natCastRing K.zero K.one K.add j.val) y) (finCons k.val e')))) := by
          apply finSum_congr K; intro k
          dsimp only [c]
          rw [K.mul_comm, ← boxSum_smul]
          apply boxSum_congr; intro e' _
          have hmon : MvPoly.evalMonomial K (finCons (natCastRing K.zero K.one K.add j.val) y) (finCons k.val e') =
              K.mul (powRing K.one K.mul (natCastRing K.zero K.one K.add j.val) k.val)
                (MvPoly.evalMonomial K y e') := by
            unfold MvPoly.evalMonomial
            have hfinProd0 : ∀ (r : Nat) (g : Fin (r + 1) → K.Carrier),
                finProd K.one K.mul (r + 1) g = K.mul (g 0) (finProd K.one K.mul r (fun i => g i.succ)) := by
              intro r; induction r with
              | zero => intro g; simp only [finProd, K.one_mul, mul_oneK]; rfl
              | succ r ihr =>
                intro g
                change K.mul (finProd K.one K.mul (r + 1) (fun i => g i.castSucc)) (g (Fin.last (r + 1))) =
                  K.mul (g 0) (K.mul (finProd K.one K.mul r (fun i => g i.castSucc.succ)) (g (Fin.last r).succ))
                rw [ihr (fun i => g i.castSucc), K.mul_assoc]; rfl
            rw [hfinProd0 m]; rfl
          rw [hmon, ← K.mul_assoc, K.mul_comm (powRing _ _ _ _), K.mul_assoc]
        exact hEq.trans hval
      by_cases hk : e 0 ≤ B
      · let qk : MvPoly K m := ⟨fun e' => q.coeff (finCons (e 0) e'),
          ⟨B, fun e' he' => hB (finCons (e 0) e') (by rw [totalDeg_finCons]; omega)⟩⟩
        have hqk : ∀ y : Fin m → K.Carrier, MvPoly.eval qk y = K.zero := by
          intro y
          rw [MvPoly.eval_eq_boxSum K qk y B (fun e' he' => hB (finCons (e 0) e') (by rw [totalDeg_finCons]; omega))]
          exact hslice y (e 0) hk
        have hres := ihm qk B (fun e' he' => hB (finCons (e 0) e') (by rw [totalDeg_finCons]; omega)) hqk (fun i => e i.succ)
        have heq : finCons (e 0) (fun i => e i.succ) = e := by
          funext i; cases i using Fin.cases with | zero => rfl | succ j => rfl
        simpa only [qk, heq] using hres
      · exact hB e (Nat.lt_of_lt_of_le (by omega) (le_totalDeg e 0))
  exact MvPoly.ext K (hcoeff n p D hD hvan)

private theorem MvPoly.eq_of_eval_eq {n : Nat} {p q : MvPoly K n}
    (h : ∀ x : Fin n → K.Carrier, MvPoly.eval p x = MvPoly.eval q x) : p = q := by
  have hsub : MvPoly.add p (MvPoly.smul (K.neg K.one) q) = MvPoly.zero K n := by
    apply eval_eq_zero_imp_eq_zero K
    intro x
    rw [MvPoly.eval_add, MvPoly.eval_smul, neg_one_mulK, h x, K.add_neg]
  apply MvPoly.ext K; intro e
  have he := congrArg (fun r => r.coeff e) hsub
  simp only [MvPoly.add, MvPoly.smul, MvPoly.zero, neg_one_mulK] at he
  exact (sub_eq_zero_iffK K).mp he

/-! ### 1e. Finite-dimensional linear dependence (pigeonhole over `K`) -/

private theorem exists_nontrivial_lincomb (n m : Nat) (hnm : n < m)
    (v : Fin m → Fin n → K.Carrier) :
    ∃ c : Fin m → K.Carrier,
      (∃ i : Fin m, c i ≠ K.zero) ∧
      ∀ j : Fin n, finSum K.zero K.add m (fun i => K.mul (c i) (v i j)) = K.zero := by
  induction n generalizing m with
  | zero =>
    refine ⟨fun _ => K.one, ⟨⟨0, hnm⟩, Ne.symm K.zero_ne_one⟩, fun j => Fin.elim0 j⟩
  | succ n ih =>
    -- Look at the last coordinate `v i (Fin.last n)`
    by_cases hall : ∀ i : Fin m, v i (Fin.last n) = K.zero
    · -- All last coordinates are 0; drop the last coordinate and apply IH
      obtain ⟨c, hne, hsum⟩ := ih m (by omega) (fun i j => v i j.castSucc)
      refine ⟨c, hne, fun j => ?_⟩
      by_cases hj : j = Fin.last n
      · subst hj; exact finSum_zero K m _ (fun i => by rw [hall i, mul_zeroK])
      · have hjlt : j.val < n := by
          have := j.isLt; have hne' : j.val ≠ n := fun hv => hj (Fin.ext hv); omega
        have heq : (⟨j.val, hjlt⟩ : Fin n).castSucc = j := Fin.ext rfl
        rw [← heq]; exact hsum ⟨j.val, hjlt⟩
    · -- Find a pivot `p : Fin m` with `v p (Fin.last n) ≠ 0`
      have hex : ∃ p : Fin m, v p (Fin.last n) ≠ K.zero := by
        by_contra hno; apply hall; intro i; by_contra hi; exact hno ⟨i, hi⟩
      obtain ⟨p, hp⟩ := hex
      -- Eliminate coordinate `Fin.last n` from the other `m - 1` vectors
      let m' := m - 1
      have hm' : m = m' + 1 := by omega
      -- Bijection `idx : Fin m' → Fin m` skipping `p`
      let skip : Fin m' → Fin m := fun i =>
        if h : i.val < p.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩
      have hskip_ne : ∀ i : Fin m', skip i ≠ p := by
        intro i; dsimp only [skip]
        by_cases hlt : i.val < p.val
        · rw [dif_pos hlt]; intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
        · rw [dif_neg hlt]; intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
      let lam : Fin m' → K.Carrier := fun i => divK K (v (skip i) (Fin.last n)) (v p (Fin.last n))
      let w : Fin m' → Fin n → K.Carrier := fun i j =>
        subK K (v (skip i) j.castSucc) (K.mul (lam i) (v p j.castSucc))
      obtain ⟨d, ⟨i0, hi0⟩, hw⟩ := ih m' (by omega) w
      -- Lift `d` to `c : Fin m → K.Carrier`:
      -- `c (skip i) = d i`, `c p = - ∑_i d i * lam i`
      let c : Fin m → K.Carrier := fun k =>
        if h : k = p then
          K.neg (finSum K.zero K.add m' (fun i => K.mul (d i) (lam i)))
        else
          if hlt : k.val < p.val then d ⟨k.val, by omega⟩ else d ⟨k.val - 1, by omega⟩
      have hc_skip : ∀ i : Fin m', c (skip i) = d i := by
        intro i
        have hne := hskip_ne i
        dsimp only [c]; rw [dif_neg hne]
        dsimp only [skip]
        by_cases hlt : i.val < p.val
        · simp only [dif_pos hlt]
        · have hnot : ¬ (i.val + 1 < p.val) := by omega
          simp only [dif_neg hlt, dif_neg hnot]; congr 1
      have hc_p : c p = K.neg (finSum K.zero K.add m' (fun i => K.mul (d i) (lam i))) := dif_pos rfl
      -- Helper: sum over `Fin m` splits as `f p + sum over Fin m' of f (skip i)`
      have hsumSplit : ∀ f : Fin m → K.Carrier,
          finSum K.zero K.add m f = K.add (f p) (finSum K.zero K.add m' (fun i => f (skip i))) := by
        intro f
        -- Prove by writing both sums using `finSum` over `Fin m` with indicator
        have hstep : ∀ (L : Nat) (hL : L ≤ m),
            finSum K.zero K.add L (fun i => f ⟨i.val, by omega⟩) =
              if hpL : p.val < L then
                K.add (f p) (finSum K.zero K.add (L - 1) (fun i => f (skip ⟨i.val, by omega⟩)))
              else
                finSum K.zero K.add L (fun i => f (skip ⟨i.val, by omega⟩)) := by
          intro L
          induction L with
          | zero => intro _; simp only [finSum, Nat.not_lt_zero, ↓reduceDIte]
          | succ L ihL =>
            intro hL
            simp only [finSum]
            have hprev := ihL (by omega)
            change K.add (finSum K.zero K.add L (fun i => f ⟨i.val, by omega⟩)) (f ⟨L, by omega⟩) = _
            rw [hprev]
            by_cases hpL : p.val < L
            · have hpL1 : p.val < L + 1 := by omega
              rw [dif_pos hpL, dif_pos hpL1]
              have hsub : L + 1 - 1 = (L - 1) + 1 := by omega
              have hskipL : skip ⟨L - 1, by omega⟩ = ⟨L, by omega⟩ := by
                dsimp only [skip]; rw [dif_neg (by omega)]; apply Fin.ext; dsimp only; omega
              rw [K.add_assoc]
              congr 1
              -- Compare finSum (L-1+1) with finSum (L-1) + f ⟨L, _⟩
              have hEqLen : ∀ (a b : Nat) (hab : a = b) (g1 : Fin a → K.Carrier) (g2 : Fin b → K.Carrier),
                  (∀ i : Fin a, g1 i = g2 ⟨i.val, by omega⟩) →
                  finSum K.zero K.add a g1 = finSum K.zero K.add b g2 := by
                intro a b hab; subst hab; intro _ _ h; exact finSum_congr K h
              rw [hEqLen (L + 1 - 1) ((L - 1) + 1) hsub _
                (fun i => f (skip ⟨i.val, by omega⟩)) (fun _ => rfl)]
              simp only [finSum, Fin.val_last, hskipL]
              rfl
            · by_cases hpEq : p.val = L
              · have hpL1 : p.val < L + 1 := by omega
                rw [dif_neg hpL, dif_pos hpL1]
                have hpeq : (⟨L, by omega⟩ : Fin m) = p := Fin.ext hpEq.symm
                rw [hpeq, K.add_comm]; congr 1
              · have hpL1 : ¬ (p.val < L + 1) := by omega
                rw [dif_neg hpL, dif_neg hpL1]
                have hskipL : skip ⟨L, by omega⟩ = ⟨L, by omega⟩ := by
                  dsimp only [skip]; rw [dif_pos (by omega)]
                change K.add (finSum K.zero K.add L (fun i => f (skip ⟨i.val, by omega⟩))) (f ⟨L, by omega⟩) =
                  K.add (finSum K.zero K.add L (fun i => f (skip ⟨i.val, by omega⟩))) (f (skip ⟨L, by omega⟩))
                rw [hskipL]
        have htot := hstep m (Nat.le_refl m)
        rw [dif_pos p.isLt] at htot
        exact htot
      refine ⟨c, ⟨skip i0, by rw [hc_skip]; exact hi0⟩, fun j => ?_⟩
      rw [hsumSplit]
      by_cases hj : j = Fin.last n
      · subst hj
        rw [hc_p]
        have h1 : finSum K.zero K.add m' (fun i => K.mul (c (skip i)) (v (skip i) (Fin.last n))) =
            K.mul (finSum K.zero K.add m' (fun i => K.mul (d i) (lam i))) (v p (Fin.last n)) := by
          rw [← finSum_mul_right]
          apply finSum_congr; intro i
          rw [hc_skip, K.mul_assoc]
          congr 1
          dsimp only [lam, divK]
          rw [K.mul_assoc, inv_mulK K hp, mul_oneK]
        rw [h1, neg_mulK, neg_addK]
      · have hjlt : j.val < n := by
          have := j.isLt; have hne' : j.val ≠ n := fun hv => hj (Fin.ext hv); omega
        let j' : Fin n := ⟨j.val, hjlt⟩
        have hj' : j'.castSucc = j := Fin.ext rfl
        rw [← hj']
        have hwj := hw j'
        have hsub : finSum K.zero K.add m' (fun i => K.mul (d i) (w i j')) =
            K.add (finSum K.zero K.add m' (fun i => K.mul (c (skip i)) (v (skip i) j'.castSucc)))
              (K.mul (c p) (v p j'.castSucc)) := by
          rw [hc_p, neg_mulK, ← finSum_mul_right]
          have hneg : ∀ (r : Nat) (g : Fin r → K.Carrier),
              K.neg (finSum K.zero K.add r g) = finSum K.zero K.add r (fun i => K.neg (g i)) := by
            intro r; induction r with
            | zero => intro _; exact neg_zeroK K
            | succ k ihk => intro g; simp only [finSum, neg_add_distribK, ihk]
          rw [hneg m', ← finSum_add]
          apply finSum_congr; intro i
          rw [hc_skip]; dsimp only [w, subK]
          rw [K.left_distrib, mul_negK, ← K.mul_assoc]
        rw [K.add_comm, ← hsub]
        exact hwj

end MvPolyLemmas


/-! ### 2. Pauli basis isomorphism and `Ad : GL₂(K) → SO₃(K)` -/

section PauliSection

variable (K : AlgClosedCharZeroField)

private abbrev twoK : K.Carrier := K.add K.one K.one
private abbrev halfK : K.Carrier := K.inv (twoK K)

private theorem twoK_mul_halfK : K.mul (twoK K) (halfK K) = K.one :=
  K.mul_inv (twoK K) (two_ne_zeroK K)

private theorem halfK_mul_twoK : K.mul (halfK K) (twoK K) = K.one :=
  inv_mulK K (two_ne_zeroK K)

/-- `2 × 2` matrix multiplication. -/
private def mat2Mul (A B : Mat2 K) : Mat2 K :=
  fun i j => finSum K.zero K.add 2 fun k => K.mul (A i k) (B k j)

/-- `2 × 2` matrix trace. -/
private def tr2 (A : Mat2 K) : K.Carrier :=
  K.add (A 0 0) (A 1 1)

private theorem add_fourK (a b c d : K.Carrier) :
    K.add (K.add a b) (K.add c d) = K.add (K.add a c) (K.add b d) := by
  rw [K.add_assoc a b (K.add c d), ← K.add_assoc b c d, K.add_comm b c, K.add_assoc c b d, ← K.add_assoc a c]

private theorem finSum2 (f : Fin 2 → K.Carrier) :
    finSum K.zero K.add 2 f = K.add (f 0) (f 1) := by
  simp only [finSum, K.zero_add]; rfl

private theorem finSum4 (f : Fin 4 → K.Carrier) :
    finSum K.zero K.add 4 f = K.add (K.add (K.add (f 0) (f 1)) (f 2)) (f 3) := by
  simp only [finSum, K.zero_add]; rfl

private theorem tr2_mul_comm (A B : Mat2 K) : tr2 K (mat2Mul K A B) = tr2 K (mat2Mul K B A) := by
  unfold tr2 mat2Mul
  rw [finSum2, finSum2, finSum2, finSum2]
  rw [add_fourK, K.mul_comm (A 0 0) (B 0 0), K.mul_comm (A 0 1) (B 1 0),
      K.mul_comm (A 1 0) (B 0 1), K.mul_comm (A 1 1) (B 1 1)]

private theorem mat2Mul_assoc (A B C : Mat2 K) :
    mat2Mul K (mat2Mul K A B) C = mat2Mul K A (mat2Mul K B C) := by
  funext i j; unfold mat2Mul
  have h1 : ∀ k : Fin 2, K.mul (finSum K.zero K.add 2 fun l => K.mul (A i l) (B l k)) (C k j) =
      finSum K.zero K.add 2 fun l => K.mul (A i l) (K.mul (B l k) (C k j)) := by
    intro k; rw [← finSum_mul_right]
    exact finSum_congr K (fun l => K.mul_assoc _ _ _)
  rw [finSum_congr K h1, finSum_comm]
  apply finSum_congr K; intro l
  rw [← finSum_smul]

private theorem gl2_mul_inv (g : GL2 K) :
    ∀ i j : Fin 2, mat2Mul K g.mat g.inv i j = if i = j then K.one else K.zero := by
  intro i j
  unfold mat2Mul GL2.inv
  rw [finSum2]
  have hd_inv : K.mul (K.inv (det2 K g.mat)) (det2 K g.mat) = K.one := inv_mulK K g.det_ne_zero
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ =>
    simp only [↓reduceIte]
    change K.add (K.mul (g.mat 0 0) (K.mul (K.inv (det2 K g.mat)) (g.mat 1 1)))
      (K.mul (g.mat 0 1) (K.mul (K.inv (det2 K g.mat)) (K.neg (g.mat 1 0)))) = K.one
    rw [K.mul_comm (g.mat 0 0), K.mul_assoc, K.mul_comm (g.mat 0 1), K.mul_assoc,
        ← K.left_distrib, neg_mulK, K.mul_comm (g.mat 1 1) (g.mat 0 0),
        K.mul_comm (g.mat 1 0) (g.mat 0 1)]
    exact hd_inv
  | ⟨0, _⟩, ⟨1, _⟩ =>
    have hne : (⟨0, by decide⟩ : Fin 2) ≠ ⟨1, by decide⟩ := by decide
    rw [if_neg hne]
    change K.add (K.mul (g.mat 0 0) (K.mul (K.inv (det2 K g.mat)) (K.neg (g.mat 0 1))))
      (K.mul (g.mat 0 1) (K.mul (K.inv (det2 K g.mat)) (g.mat 0 0))) = K.zero
    rw [K.mul_comm (g.mat 0 0), K.mul_assoc, K.mul_comm (g.mat 0 1), K.mul_assoc,
        ← K.left_distrib, neg_mulK, K.mul_comm (g.mat 0 1) (g.mat 0 0), neg_addK, mul_zeroK]
  | ⟨1, _⟩, ⟨0, _⟩ =>
    have hne : (⟨1, by decide⟩ : Fin 2) ≠ ⟨0, by decide⟩ := by decide
    rw [if_neg hne]
    change K.add (K.mul (g.mat 1 0) (K.mul (K.inv (det2 K g.mat)) (g.mat 1 1)))
      (K.mul (g.mat 1 1) (K.mul (K.inv (det2 K g.mat)) (K.neg (g.mat 1 0)))) = K.zero
    rw [K.mul_comm (g.mat 1 0), K.mul_assoc (K.inv (det2 K g.mat)),
        K.mul_comm (g.mat 1 1) (K.mul (K.inv (det2 K g.mat)) (K.neg (g.mat 1 0))),
        K.mul_assoc (K.inv (det2 K g.mat)), ← K.left_distrib, neg_mulK,
        K.mul_comm (g.mat 1 1) (g.mat 1 0), K.add_neg, mul_zeroK]
  | ⟨1, _⟩, ⟨1, _⟩ =>
    simp only [↓reduceIte]
    change K.add (K.mul (g.mat 1 0) (K.mul (K.inv (det2 K g.mat)) (K.neg (g.mat 0 1))))
      (K.mul (g.mat 1 1) (K.mul (K.inv (det2 K g.mat)) (g.mat 0 0))) = K.one
    rw [K.mul_comm (g.mat 1 0), K.mul_assoc (K.inv (det2 K g.mat)),
        K.mul_comm (g.mat 1 1) (K.mul (K.inv (det2 K g.mat)) (g.mat 0 0)),
        K.mul_assoc (K.inv (det2 K g.mat)), ← K.left_distrib, neg_mulK, K.add_comm]
    exact hd_inv

private theorem gl2_inv_mul (g : GL2 K) :
    ∀ i j : Fin 2, mat2Mul K g.inv g.mat i j = if i = j then K.one else K.zero := by
  intro i j
  unfold mat2Mul GL2.inv
  rw [finSum2]
  have hd_inv : K.mul (K.inv (det2 K g.mat)) (det2 K g.mat) = K.one := inv_mulK K g.det_ne_zero
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ =>
    simp only [↓reduceIte]
    change K.add (K.mul (K.mul (K.inv (det2 K g.mat)) (g.mat 1 1)) (g.mat 0 0))
      (K.mul (K.mul (K.inv (det2 K g.mat)) (K.neg (g.mat 0 1))) (g.mat 1 0)) = K.one
    rw [K.mul_assoc, K.mul_assoc, ← K.left_distrib, neg_mulK,
        K.mul_comm (g.mat 1 1) (g.mat 0 0)]
    exact hd_inv
  | ⟨0, _⟩, ⟨1, _⟩ =>
    have hne : (⟨0, by decide⟩ : Fin 2) ≠ ⟨1, by decide⟩ := by decide
    rw [if_neg hne]
    change K.add (K.mul (K.mul (K.inv (det2 K g.mat)) (g.mat 1 1)) (g.mat 0 1))
      (K.mul (K.mul (K.inv (det2 K g.mat)) (K.neg (g.mat 0 1))) (g.mat 1 1)) = K.zero
    rw [K.mul_assoc, K.mul_assoc, ← K.left_distrib, neg_mulK,
        K.mul_comm (g.mat 1 1) (g.mat 0 1), K.add_neg, mul_zeroK]
  | ⟨1, _⟩, ⟨0, _⟩ =>
    have hne : (⟨1, by decide⟩ : Fin 2) ≠ ⟨0, by decide⟩ := by decide
    rw [if_neg hne]
    change K.add (K.mul (K.mul (K.inv (det2 K g.mat)) (K.neg (g.mat 1 0))) (g.mat 0 0))
      (K.mul (K.mul (K.inv (det2 K g.mat)) (g.mat 0 0)) (g.mat 1 0)) = K.zero
    rw [K.mul_assoc, K.mul_assoc, ← K.left_distrib, neg_mulK,
        K.mul_comm (g.mat 1 0) (g.mat 0 0), neg_addK, mul_zeroK]
  | ⟨1, _⟩, ⟨1, _⟩ =>
    simp only [↓reduceIte]
    change K.add (K.mul (K.mul (K.inv (det2 K g.mat)) (K.neg (g.mat 1 0))) (g.mat 0 1))
      (K.mul (K.mul (K.inv (det2 K g.mat)) (g.mat 0 0)) (g.mat 1 1)) = K.one
    rw [K.mul_assoc, K.mul_assoc, ← K.left_distrib, neg_mulK,
        K.mul_comm (g.mat 1 0) (g.mat 0 1), K.add_comm]
    exact hd_inv

private theorem gl2_inv_mul_mat (g : GL2 K) (A : Mat2 K) :
    mat2Mul K (mat2Mul K g.inv g.mat) A = A := by
  funext i j
  change finSum K.zero K.add 2 (fun k => K.mul (mat2Mul K g.inv g.mat i k) (A k j)) = A i j
  rw [finSum_single K i _ (fun k hk => by rw [gl2_inv_mul K g i k, if_neg (Ne.symm hk), zero_mulK])]
  rw [gl2_inv_mul K g i i, if_pos rfl, K.one_mul]

private theorem tr2_conj (g : GL2 K) (A : Mat2 K) :
    tr2 K (mat2Mul K (mat2Mul K g.mat A) g.inv) = tr2 K A := by
  rw [tr2_mul_comm, ← mat2Mul_assoc, gl2_inv_mul_mat]

private theorem mat2Mul_conj_mul (g : GL2 K) (A B : Mat2 K) :
    mat2Mul K (mat2Mul K (mat2Mul K g.mat A) g.inv) (mat2Mul K (mat2Mul K g.mat B) g.inv) =
      mat2Mul K (mat2Mul K g.mat (mat2Mul K A B)) g.inv := by
  rw [mat2Mul_assoc, ← mat2Mul_assoc K g.inv (mat2Mul K g.mat B) g.inv,
      ← mat2Mul_assoc K g.inv g.mat B, gl2_inv_mul_mat,
      ← mat2Mul_assoc K (mat2Mul K g.mat A) B g.inv, mat2Mul_assoc K g.mat A B]

/-- The 4 Pauli matrices `σ₀ = I, σ₁, σ₂, σ₃` parameterized by `im` with `im * im = -1`. -/
private def pauliMat (im : K.Carrier) : Fin 4 → Mat2 K
  | ⟨0, _⟩ => fun i j => match i.val, j.val with | 0, 0 => K.one | 1, 1 => K.one | _, _ => K.zero
  | ⟨1, _⟩ => fun i j => match i.val, j.val with | 0, 1 => K.one | 1, 0 => K.one | _, _ => K.zero
  | ⟨2, _⟩ => fun i j => match i.val, j.val with | 0, 1 => K.neg im | 1, 0 => im | _, _ => K.zero
  | ⟨3, _⟩ => fun i j => match i.val, j.val with | 0, 0 => K.one | 1, 1 => K.neg K.one | _, _ => K.zero

private theorem pauli_ortho (im : K.Carrier) (him : K.mul im im = K.neg K.one) (p q : Fin 4) :
    K.mul (halfK K) (tr2 K (mat2Mul K (pauliMat K im p) (pauliMat K im q))) =
      if p = q then K.one else K.zero := by
  unfold tr2 mat2Mul
  rw [finSum2, finSum2]
  match p, q with
  | ⟨0, _⟩, ⟨0, _⟩ =>
    simp only [pauliMat, Fin.val_zero, Fin.val_one, ↓reduceIte, K.one_mul, mul_zeroK, add_zeroK, K.zero_add]
    exact halfK_mul_twoK K
  | ⟨0, _⟩, ⟨1, _⟩ =>
    have h : (⟨0, by decide⟩ : Fin 4) ≠ ⟨1, by decide⟩ := by decide
    rw [if_neg h]; simp only [pauliMat, Fin.val_zero, Fin.val_one, K.one_mul, mul_oneK, mul_zeroK, K.zero_add]
  | ⟨0, _⟩, ⟨2, _⟩ =>
    have h : (⟨0, by decide⟩ : Fin 4) ≠ ⟨2, by decide⟩ := by decide
    rw [if_neg h]; simp only [pauliMat, Fin.val_zero, Fin.val_one, K.one_mul, mul_zeroK, zero_mulK, K.zero_add]
  | ⟨0, _⟩, ⟨3, _⟩ =>
    have h : (⟨0, by decide⟩ : Fin 4) ≠ ⟨3, by decide⟩ := by decide
    rw [if_neg h]; simp only [pauliMat, Fin.val_zero, Fin.val_one, K.one_mul, mul_zeroK, K.zero_add, add_zeroK, K.add_neg]
  | ⟨1, _⟩, ⟨0, _⟩ =>
    have h : (⟨1, by decide⟩ : Fin 4) ≠ ⟨0, by decide⟩ := by decide
    rw [if_neg h]; simp only [pauliMat, Fin.val_zero, Fin.val_one, K.one_mul, mul_oneK, mul_zeroK, K.zero_add]
  | ⟨1, _⟩, ⟨1, _⟩ =>
    simp only [pauliMat, Fin.val_zero, Fin.val_one, ↓reduceIte, K.one_mul, mul_zeroK, add_zeroK, K.zero_add]
    exact halfK_mul_twoK K
  | ⟨1, _⟩, ⟨2, _⟩ =>
    have h : (⟨1, by decide⟩ : Fin 4) ≠ ⟨2, by decide⟩ := by decide
    rw [if_neg h]; simp only [pauliMat, Fin.val_zero, Fin.val_one, K.one_mul, mul_zeroK, K.zero_add, add_zeroK, K.add_neg]
  | ⟨1, _⟩, ⟨3, _⟩ =>
    have h : (⟨1, by decide⟩ : Fin 4) ≠ ⟨3, by decide⟩ := by decide
    rw [if_neg h]; simp only [pauliMat, Fin.val_zero, Fin.val_one, K.one_mul, mul_oneK, mul_zeroK, zero_mulK, K.zero_add]
  | ⟨2, _⟩, ⟨0, _⟩ =>
    have h : (⟨2, by decide⟩ : Fin 4) ≠ ⟨0, by decide⟩ := by decide
    rw [if_neg h]; simp only [pauliMat, Fin.val_zero, Fin.val_one, mul_oneK, mul_zeroK, K.zero_add]
  | ⟨2, _⟩, ⟨1, _⟩ =>
    have h : (⟨2, by decide⟩ : Fin 4) ≠ ⟨1, by decide⟩ := by decide
    rw [if_neg h]; simp only [pauliMat, Fin.val_zero, Fin.val_one, mul_oneK, mul_zeroK, K.zero_add, add_zeroK, neg_addK]
  | ⟨2, _⟩, ⟨2, _⟩ =>
    simp only [pauliMat, Fin.val_zero, Fin.val_one, ↓reduceIte, mul_zeroK, K.zero_add, add_zeroK,
      neg_mulK, mul_negK, him, neg_negK]
    exact halfK_mul_twoK K
  | ⟨2, _⟩, ⟨3, _⟩ =>
    have h : (⟨2, by decide⟩ : Fin 4) ≠ ⟨3, by decide⟩ := by decide
    rw [if_neg h]; simp only [pauliMat, Fin.val_zero, Fin.val_one, mul_oneK, mul_zeroK, zero_mulK, K.zero_add]
  | ⟨3, _⟩, ⟨0, _⟩ =>
    have h : (⟨3, by decide⟩ : Fin 4) ≠ ⟨0, by decide⟩ := by decide
    rw [if_neg h]; simp only [pauliMat, Fin.val_zero, Fin.val_one, K.one_mul, mul_oneK, mul_zeroK, K.zero_add, add_zeroK, K.add_neg]
  | ⟨3, _⟩, ⟨1, _⟩ =>
    have h : (⟨3, by decide⟩ : Fin 4) ≠ ⟨1, by decide⟩ := by decide
    rw [if_neg h]; simp only [pauliMat, Fin.val_zero, Fin.val_one, K.one_mul, mul_oneK, mul_zeroK, K.zero_add]
  | ⟨3, _⟩, ⟨2, _⟩ =>
    have h : (⟨3, by decide⟩ : Fin 4) ≠ ⟨2, by decide⟩ := by decide
    rw [if_neg h]; simp only [pauliMat, Fin.val_zero, Fin.val_one, K.one_mul, mul_zeroK, zero_mulK, K.zero_add]
  | ⟨3, _⟩, ⟨3, _⟩ =>
    simp only [pauliMat, Fin.val_zero, Fin.val_one, ↓reduceIte, K.one_mul, mul_zeroK, K.zero_add, add_zeroK,
      neg_mulK, mul_negK, neg_negK]
    exact halfK_mul_twoK K

private theorem pauli_complete (im : K.Carrier) (him : K.mul im im = K.neg K.one)
    (a b c d : Fin 2) :
    K.mul (halfK K) (finSum K.zero K.add 4 fun p => K.mul (pauliMat K im p a c) (pauliMat K im p d b)) =
      if a = b ∧ c = d then K.one else K.zero := by
  rw [finSum4]
  match a, b, c, d with
  | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ =>
    simp only [pauliMat, ↓reduceIte, and_self, K.one_mul, mul_zeroK, add_zeroK]
    exact halfK_mul_twoK K
  | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ =>
    have h : ¬ ((⟨0, by decide⟩ : Fin 2) = ⟨0, by decide⟩ ∧ (⟨0, by decide⟩ : Fin 2) = ⟨1, by decide⟩) := by decide
    rw [if_neg h]; simp only [pauliMat, mul_zeroK, zero_mulK, K.zero_add]
  | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ =>
    have h : ¬ ((⟨0, by decide⟩ : Fin 2) = ⟨0, by decide⟩ ∧ (⟨1, by decide⟩ : Fin 2) = ⟨0, by decide⟩) := by decide
    rw [if_neg h]; simp only [pauliMat, mul_zeroK, zero_mulK, K.zero_add]
  | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ =>
    simp only [pauliMat, ↓reduceIte, and_self, K.one_mul, mul_zeroK, add_zeroK, K.zero_add,
      neg_mulK, him, neg_negK]
    exact halfK_mul_twoK K
  | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ =>
    have h : ¬ ((⟨0, by decide⟩ : Fin 2) = ⟨1, by decide⟩ ∧ (⟨0, by decide⟩ : Fin 2) = ⟨0, by decide⟩) := by decide
    rw [if_neg h]; simp only [pauliMat, mul_zeroK, zero_mulK, K.zero_add]
  | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ =>
    have h : ¬ ((⟨0, by decide⟩ : Fin 2) = ⟨1, by decide⟩ ∧ (⟨0, by decide⟩ : Fin 2) = ⟨1, by decide⟩) := by decide
    rw [if_neg h]; simp only [pauliMat, K.one_mul, mul_zeroK, add_zeroK, K.add_neg]
  | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ =>
    have h : ¬ ((⟨0, by decide⟩ : Fin 2) = ⟨1, by decide⟩ ∧ (⟨1, by decide⟩ : Fin 2) = ⟨0, by decide⟩) := by decide
    rw [if_neg h]; simp only [pauliMat, K.one_mul, mul_zeroK, K.zero_add,       neg_mulK, mul_negK, him, neg_negK, K.add_neg]
  | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ =>
    have h : ¬ ((⟨0, by decide⟩ : Fin 2) = ⟨1, by decide⟩ ∧ (⟨1, by decide⟩ : Fin 2) = ⟨1, by decide⟩) := by decide
    rw [if_neg h]; simp only [pauliMat, mul_zeroK, zero_mulK, K.zero_add]
  | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ =>
    have h : ¬ ((⟨1, by decide⟩ : Fin 2) = ⟨0, by decide⟩ ∧ (⟨0, by decide⟩ : Fin 2) = ⟨0, by decide⟩) := by decide
    rw [if_neg h]; simp only [pauliMat, mul_zeroK, zero_mulK, K.zero_add]
  | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ =>
    have h : ¬ ((⟨1, by decide⟩ : Fin 2) = ⟨0, by decide⟩ ∧ (⟨0, by decide⟩ : Fin 2) = ⟨1, by decide⟩) := by decide
    rw [if_neg h]; simp only [pauliMat, K.one_mul, mul_zeroK, K.zero_add, him, K.add_neg]
  | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ =>
    have h : ¬ ((⟨1, by decide⟩ : Fin 2) = ⟨0, by decide⟩ ∧ (⟨1, by decide⟩ : Fin 2) = ⟨0, by decide⟩) := by decide
    rw [if_neg h]; simp only [pauliMat, mul_oneK, mul_zeroK, add_zeroK, K.add_neg]
  | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ =>
    have h : ¬ ((⟨1, by decide⟩ : Fin 2) = ⟨0, by decide⟩ ∧ (⟨1, by decide⟩ : Fin 2) = ⟨1, by decide⟩) := by decide
    rw [if_neg h]; simp only [pauliMat, mul_zeroK, zero_mulK, K.zero_add]
  | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ =>
    simp only [pauliMat, ↓reduceIte, and_self, K.one_mul, mul_zeroK, add_zeroK, K.zero_add,
      mul_negK, him, neg_negK]
    exact halfK_mul_twoK K
  | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ =>
    have h : ¬ ((⟨1, by decide⟩ : Fin 2) = ⟨1, by decide⟩ ∧ (⟨0, by decide⟩ : Fin 2) = ⟨1, by decide⟩) := by decide
    rw [if_neg h]; simp only [pauliMat, mul_zeroK, zero_mulK, K.zero_add]
  | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ =>
    have h : ¬ ((⟨1, by decide⟩ : Fin 2) = ⟨1, by decide⟩ ∧ (⟨1, by decide⟩ : Fin 2) = ⟨0, by decide⟩) := by decide
    rw [if_neg h]; simp only [pauliMat, mul_zeroK, zero_mulK, K.zero_add]
  | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ =>
    simp only [pauliMat, ↓reduceIte, and_self, K.one_mul, mul_zeroK, add_zeroK,       neg_mulK, mul_negK, neg_negK]
    exact halfK_mul_twoK K

/-- `4 × 4` adjoint matrix of `g ∈ GL₂(K)` in the Pauli basis `(σ₀, σ₁, σ₂, σ₃)`. -/
private def Ad4 (im : K.Carrier) (g : GL2 K) (p q : Fin 4) : K.Carrier :=
  K.mul (halfK K) (tr2 K (mat2Mul K (pauliMat K im p) (mat2Mul K (mat2Mul K g.mat (pauliMat K im q)) g.inv)))

private theorem pauli_expand (im : K.Carrier) (him : K.mul im im = K.neg K.one) (A : Mat2 K)
    (i j : Fin 2) :
    finSum K.zero K.add 4 (fun p =>
      K.mul (K.mul (halfK K) (tr2 K (mat2Mul K (pauliMat K im p) A))) (pauliMat K im p i j)) = A i j := by
  have hterm : ∀ p : Fin 4,
      K.mul (K.mul (halfK K) (tr2 K (mat2Mul K (pauliMat K im p) A))) (pauliMat K im p i j) =
      finSum K.zero K.add 2 fun a => finSum K.zero K.add 2 fun b =>
        K.mul (A a b) (K.mul (halfK K) (K.mul (pauliMat K im p i j) (pauliMat K im p b a))) := by
    intro p
    unfold tr2 mat2Mul
    rw [finSum2, finSum2, finSum2, finSum2, finSum2]
    simp only [K.left_distrib, right_distribK]
    have hmul : ∀ u v : K.Carrier,
        K.mul (K.mul (halfK K) (K.mul u v)) (pauliMat K im p i j) =
          K.mul v (K.mul (halfK K) (K.mul (pauliMat K im p i j) u)) := by
      intro u v
      rw [K.mul_comm u v, ← K.mul_assoc (halfK K) v u, K.mul_comm (halfK K) v,
          K.mul_assoc v (halfK K) u, K.mul_assoc v, K.mul_assoc (halfK K) u,
          K.mul_comm u (pauliMat K im p i j)]
    rw [hmul, hmul, hmul, hmul]
    exact add_fourK K _ _ _ _
  rw [finSum_congr K hterm, finSum_comm]
  have hinner : ∀ a : Fin 2,
      finSum K.zero K.add 4 (fun p => finSum K.zero K.add 2 fun b =>
        K.mul (A a b) (K.mul (halfK K) (K.mul (pauliMat K im p i j) (pauliMat K im p b a)))) =
      finSum K.zero K.add 2 (fun b => if i = a ∧ j = b then A a b else K.zero) := by
    intro a
    rw [finSum_comm]
    apply finSum_congr K; intro b
    rw [finSum_smul, finSum_smul, pauli_complete K im him i a j b]
    split <;> simp only [mul_oneK, mul_zeroK]
  rw [finSum_congr K hinner]
  rw [finSum_single K i _ (fun a ha => finSum_zero K 2 _ (fun b => if_neg (fun h => ha h.1.symm)))]
  rw [finSum_single K j _ (fun b hb => if_neg (fun h => hb h.2.symm))]
  rw [if_pos ⟨rfl, rfl⟩]

private theorem ad4_conj_pauli (im : K.Carrier) (him : K.mul im im = K.neg K.one)
    (g : GL2 K) (q : Fin 4) (i j : Fin 2) :
    finSum K.zero K.add 4 (fun p => K.mul (Ad4 K im g p q) (pauliMat K im p i j)) =
      mat2Mul K (mat2Mul K g.mat (pauliMat K im q)) g.inv i j :=
  pauli_expand K im him (mat2Mul K (mat2Mul K g.mat (pauliMat K im q)) g.inv) i j

private theorem tr2_lin_pauli (im : K.Carrier) (c : Fin 4 → K.Carrier) (Y : Mat2 K) :
    tr2 K (mat2Mul K (fun i j => finSum K.zero K.add 4 (fun r => K.mul (c r) (pauliMat K im r i j))) Y) =
      finSum K.zero K.add 4 (fun r => K.mul (c r) (tr2 K (mat2Mul K (pauliMat K im r) Y))) := by
  unfold tr2 mat2Mul
  rw [finSum2, finSum2]
  rw [← finSum_mul_right, ← finSum_mul_right, ← finSum_mul_right, ← finSum_mul_right,
      ← finSum_add, ← finSum_add, ← finSum_add]
  apply finSum_congr K; intro r
  rw [finSum2, finSum2, K.left_distrib, K.left_distrib, K.left_distrib]
  simp only [K.mul_assoc]

private theorem ad4_ortho (im : K.Carrier) (him : K.mul im im = K.neg K.one)
    (g : GL2 K) (p q : Fin 4) :
    finSum K.zero K.add 4 (fun r => K.mul (Ad4 K im g r p) (Ad4 K im g r q)) =
      if p = q then K.one else K.zero := by
  let Xp := mat2Mul K (mat2Mul K g.mat (pauliMat K im p)) g.inv
  let Xq := mat2Mul K (mat2Mul K g.mat (pauliMat K im q)) g.inv
  have h1 : K.mul (halfK K) (tr2 K (mat2Mul K Xp Xq)) =
      finSum K.zero K.add 4 (fun r => K.mul (Ad4 K im g r p) (Ad4 K im g r q)) := by
    have hXp : Xp = fun i j => finSum K.zero K.add 4 (fun r => K.mul (Ad4 K im g r p) (pauliMat K im r i j)) :=
      funext fun i => funext fun j => (ad4_conj_pauli K im him g p i j).symm
    rw [hXp, tr2_lin_pauli, ← finSum_smul]
    apply finSum_congr K; intro r
    unfold Ad4
    rw [K.mul_comm (halfK K), K.mul_assoc, K.mul_comm _ (halfK K)]
  rw [← h1]
  have hmul : mat2Mul K Xp Xq = mat2Mul K (mat2Mul K g.mat (mat2Mul K (pauliMat K im p) (pauliMat K im q))) g.inv :=
    mat2Mul_conj_mul K g (pauliMat K im p) (pauliMat K im q)
  rw [hmul, tr2_conj]
  exact pauli_ortho K im him p q

private theorem ad4_zero_col (im : K.Carrier) (him : K.mul im im = K.neg K.one)
    (g : GL2 K) (p : Fin 4) :
    Ad4 K im g p 0 = if p = 0 then K.one else K.zero := by
  unfold Ad4
  have h0 : mat2Mul K (mat2Mul K g.mat (pauliMat K im 0)) g.inv = pauliMat K im 0 := by
    have hid : mat2Mul K g.mat (pauliMat K im 0) = g.mat := by
      funext i j; unfold mat2Mul; rw [finSum2]
      match j with
      | ⟨0, _⟩ => simp only [pauliMat, Fin.val_zero, Fin.val_one, mul_oneK, mul_zeroK, add_zeroK]; rfl
      | ⟨1, _⟩ => simp only [pauliMat, Fin.val_zero, Fin.val_one, mul_oneK, mul_zeroK, K.zero_add]; rfl
    rw [hid]; funext i j
    rw [gl2_mul_inv K g i j]
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩ => rfl
    | ⟨1, _⟩, ⟨0, _⟩ => rfl
    | ⟨1, _⟩, ⟨1, _⟩ => rfl
  rw [h0]
  exact pauli_ortho K im him p 0

private theorem ad4_zero_row (im : K.Carrier) (him : K.mul im im = K.neg K.one)
    (g : GL2 K) (q : Fin 4) :
    Ad4 K im g 0 q = if q = 0 then K.one else K.zero := by
  unfold Ad4
  have h0 : mat2Mul K (pauliMat K im 0) (mat2Mul K (mat2Mul K g.mat (pauliMat K im q)) g.inv) =
      mat2Mul K (mat2Mul K g.mat (pauliMat K im q)) g.inv := by
    funext i j; unfold mat2Mul; rw [finSum2]
    match i with
    | ⟨0, _⟩ => simp only [pauliMat, Fin.val_zero, Fin.val_one, K.one_mul, zero_mulK, add_zeroK]; rfl
    | ⟨1, _⟩ => simp only [pauliMat, Fin.val_zero, Fin.val_one, K.one_mul, zero_mulK, K.zero_add]; rfl
  rw [h0, tr2_conj]
  have h1 : tr2 K (pauliMat K im q) = tr2 K (mat2Mul K (pauliMat K im q) (pauliMat K im 0)) := by
    congr 1; funext i j; unfold mat2Mul; rw [finSum2]
    match j with
    | ⟨0, _⟩ => simp only [pauliMat, Fin.val_zero, Fin.val_one, mul_oneK, mul_zeroK, add_zeroK]; rfl
    | ⟨1, _⟩ => simp only [pauliMat, Fin.val_zero, Fin.val_one, mul_oneK, mul_zeroK, K.zero_add]; rfl
  rw [h1]
  exact pauli_ortho K im him q 0

/-- `3 × 3` adjoint matrix `AdMat g ∈ SO₃(K)`. -/
private def AdMat (im : K.Carrier) (g : GL2 K) (a b : Fin 3) : K.Carrier :=
  Ad4 K im g a.succ b.succ

private theorem adMat_ortho_cols (im : K.Carrier) (him : K.mul im im = K.neg K.one)
    (g : GL2 K) (a b : Fin 3) :
    finSum K.zero K.add 3 (fun r => K.mul (AdMat K im g r a) (AdMat K im g r b)) =
      if a = b then K.one else K.zero := by
  have h4 := ad4_ortho K im him g a.succ b.succ
  rw [finSum_fin0_succ] at h4
  have ha0 : a.succ ≠ (0 : Fin 4) := Fin.succ_ne_zero a
  rw [ad4_zero_row K im him g a.succ, if_neg ha0, zero_mulK, K.zero_add] at h4
  change finSum K.zero K.add 3 (fun r => K.mul (Ad4 K im g r.succ a.succ) (Ad4 K im g r.succ b.succ)) = _ at h4
  rw [show finSum K.zero K.add 3 (fun r => K.mul (AdMat K im g r a) (AdMat K im g r b)) =
      finSum K.zero K.add 3 (fun r => K.mul (Ad4 K im g r.succ a.succ) (Ad4 K im g r.succ b.succ)) from rfl, h4]
  by_cases hab : a = b
  · subst hab; simp only [↓reduceIte]
  · have hne : a.succ ≠ b.succ := fun h => hab (Fin.succ_inj.mp h)
    rw [if_neg hne, if_neg hab]

/-- Inverse of `g : GL2 K` as an element of `GL2 K`. -/
private def gl2Inv (g : GL2 K) : GL2 K where
  mat := g.inv
  det_ne_zero := by
    unfold det2 GL2.inv
    have hdet : K.add (K.mul (K.mul (K.inv (det2 K g.mat)) (g.mat 1 1)) (K.mul (K.inv (det2 K g.mat)) (g.mat 0 0)))
        (K.neg (K.mul (K.mul (K.inv (det2 K g.mat)) (K.neg (g.mat 0 1))) (K.mul (K.inv (det2 K g.mat)) (K.neg (g.mat 1 0))))) =
        K.inv (det2 K g.mat) := by
      have h1 : K.mul (K.mul (K.inv (det2 K g.mat)) (g.mat 1 1)) (K.mul (K.inv (det2 K g.mat)) (g.mat 0 0)) =
          K.mul (K.mul (K.inv (det2 K g.mat)) (K.inv (det2 K g.mat))) (K.mul (g.mat 0 0) (g.mat 1 1)) := by
        rw [K.mul_assoc (K.inv (det2 K g.mat)), ← K.mul_assoc (g.mat 1 1),
            K.mul_comm (g.mat 1 1) (K.inv (det2 K g.mat)), K.mul_assoc (K.inv (det2 K g.mat)),
            ← K.mul_assoc (K.inv (det2 K g.mat)), K.mul_comm (g.mat 1 1) (g.mat 0 0)]
      have h2 : K.mul (K.mul (K.inv (det2 K g.mat)) (K.neg (g.mat 0 1))) (K.mul (K.inv (det2 K g.mat)) (K.neg (g.mat 1 0))) =
          K.mul (K.mul (K.inv (det2 K g.mat)) (K.inv (det2 K g.mat))) (K.mul (g.mat 0 1) (g.mat 1 0)) := by
        rw [K.mul_assoc (K.inv (det2 K g.mat)), ← K.mul_assoc (K.neg (g.mat 0 1)),
            K.mul_comm (K.neg (g.mat 0 1)) (K.inv (det2 K g.mat)), K.mul_assoc (K.inv (det2 K g.mat)),
            ← K.mul_assoc (K.inv (det2 K g.mat)), neg_mulK, mul_negK, mul_negK, mul_negK, neg_negK]
      rw [h1, h2, ← mul_negK, ← K.left_distrib]
      change K.mul (K.mul (K.inv (det2 K g.mat)) (K.inv (det2 K g.mat))) (det2 K g.mat) = K.inv (det2 K g.mat)
      rw [K.mul_assoc, inv_mulK K g.det_ne_zero, mul_oneK]
    change K.add (K.mul (K.mul (K.inv (det2 K g.mat)) (g.mat 1 1)) (K.mul (K.inv (det2 K g.mat)) (g.mat 0 0)))
        (K.neg (K.mul (K.mul (K.inv (det2 K g.mat)) (K.neg (g.mat 0 1))) (K.mul (K.inv (det2 K g.mat)) (K.neg (g.mat 1 0))))) ≠ K.zero
    rw [hdet]
    exact inv_ne_zeroK K g.det_ne_zero

private theorem gl2Inv_inv (g : GL2 K) : (gl2Inv K g).inv = g.mat := by
  have h1 : mat2Mul K g.mat (mat2Mul K (gl2Inv K g).mat (gl2Inv K g).inv) = g.mat := by
    funext i j
    change finSum K.zero K.add 2 (fun k => K.mul (g.mat i k) (mat2Mul K (gl2Inv K g).mat (gl2Inv K g).inv k j)) = g.mat i j
    rw [finSum_single K j _ (fun k hk => by rw [gl2_mul_inv K (gl2Inv K g) k j, if_neg hk, mul_zeroK])]
    rw [gl2_mul_inv K (gl2Inv K g) j j, if_pos rfl, mul_oneK]
  have h2 : mat2Mul K (mat2Mul K g.mat g.inv) (gl2Inv K g).inv = (gl2Inv K g).inv := by
    funext i j
    change finSum K.zero K.add 2 (fun k => K.mul (mat2Mul K g.mat g.inv i k) ((gl2Inv K g).inv k j)) = (gl2Inv K g).inv i j
    rw [finSum_single K i _ (fun k hk => by rw [gl2_mul_inv K g i k, if_neg (Ne.symm hk), zero_mulK])]
    rw [gl2_mul_inv K g i i, if_pos rfl, K.one_mul]
  rw [← h2, mat2Mul_assoc]; exact h1

private theorem ad4_inv_transpose (im : K.Carrier) (g : GL2 K) (p q : Fin 4) :
    Ad4 K im (gl2Inv K g) p q = Ad4 K im g q p := by
  unfold Ad4
  rw [gl2Inv_inv]
  change K.mul (halfK K) (tr2 K (mat2Mul K (pauliMat K im p) (mat2Mul K (mat2Mul K g.inv (pauliMat K im q)) g.mat))) =
    K.mul (halfK K) (tr2 K (mat2Mul K (pauliMat K im q) (mat2Mul K (mat2Mul K g.mat (pauliMat K im p)) g.inv)))
  congr 1
  rw [← tr2_conj K g (mat2Mul K (pauliMat K im p) (mat2Mul K (mat2Mul K g.inv (pauliMat K im q)) g.mat))]
  have hmulInv : ∀ X : Mat2 K, mat2Mul K X (mat2Mul K g.mat g.inv) = X := by
    intro X; funext i j
    change finSum K.zero K.add 2 (fun k => K.mul (X i k) (mat2Mul K g.mat g.inv k j)) = X i j
    rw [finSum_single K j _ (fun k hk => by rw [gl2_mul_inv K g k j, if_neg hk, mul_zeroK])]
    rw [gl2_mul_inv K g j j, if_pos rfl, mul_oneK]
  have h1 : mat2Mul K (mat2Mul K g.mat (mat2Mul K (pauliMat K im p) (mat2Mul K (mat2Mul K g.inv (pauliMat K im q)) g.mat))) g.inv =
      mat2Mul K (mat2Mul K (mat2Mul K g.mat (pauliMat K im p)) g.inv) (pauliMat K im q) := by
    rw [← mat2Mul_assoc K g.mat (pauliMat K im p),
        ← mat2Mul_assoc K (mat2Mul K g.mat (pauliMat K im p)) (mat2Mul K g.inv (pauliMat K im q)) g.mat,
        mat2Mul_assoc K (mat2Mul K (mat2Mul K g.mat (pauliMat K im p)) (mat2Mul K g.inv (pauliMat K im q))) g.mat g.inv,
        hmulInv, ← mat2Mul_assoc K (mat2Mul K g.mat (pauliMat K im p)) g.inv (pauliMat K im q)]
  rw [h1, tr2_mul_comm]

private theorem adMat_ortho_rows (im : K.Carrier) (him : K.mul im im = K.neg K.one)
    (g : GL2 K) (a b : Fin 3) :
    finSum K.zero K.add 3 (fun r => K.mul (AdMat K im g a r) (AdMat K im g b r)) =
      if a = b then K.one else K.zero := by
  have h := adMat_ortho_cols K im him (gl2Inv K g) a b
  have heq : finSum K.zero K.add 3 (fun r => K.mul (AdMat K im g a r) (AdMat K im g b r)) =
      finSum K.zero K.add 3 (fun r => K.mul (AdMat K im (gl2Inv K g) r a) (AdMat K im (gl2Inv K g) r b)) := by
    apply finSum_congr K; intro r
    unfold AdMat; rw [ad4_inv_transpose, ad4_inv_transpose]
  exact heq.trans h

/-- `3 × 3` determinant over `K`. -/
private def det3 (O : Fin 3 → Fin 3 → K.Carrier) : K.Carrier :=
  K.add
    (K.add
      (K.mul (O 0 0) (subK K (K.mul (O 1 1) (O 2 2)) (K.mul (O 1 2) (O 2 1))))
      (K.neg (K.mul (O 0 1) (subK K (K.mul (O 1 0) (O 2 2)) (K.mul (O 1 2) (O 2 0))))))
    (K.mul (O 0 2) (subK K (K.mul (O 1 0) (O 2 1)) (K.mul (O 1 1) (O 2 0))))

/-- Levi-Civita symbol `ε(a,b,c) ∈ {-1, 0, 1}` in `K`. -/
private def eps3 (a b c : Fin 3) : K.Carrier :=
  match a.val, b.val, c.val with
  | 0, 1, 2 => K.one
  | 1, 2, 0 => K.one
  | 2, 0, 1 => K.one
  | 0, 2, 1 => K.neg K.one
  | 2, 1, 0 => K.neg K.one
  | 1, 0, 2 => K.neg K.one
  | _, _, _ => K.zero

private theorem finSum3 (f : Fin 3 → K.Carrier) :
    finSum K.zero K.add 3 f = K.add (K.add (f 0) (f 1)) (f 2) := by
  simp only [finSum, K.zero_add]; rfl

private theorem det3_eq_eps_sum (O : Fin 3 → Fin 3 → K.Carrier) :
    det3 K O = finSum K.zero K.add 3 fun a => finSum K.zero K.add 3 fun b => finSum K.zero K.add 3 fun c =>
      K.mul (eps3 K a b c) (K.mul (O a 0) (K.mul (O b 1) (O c 2))) := by
  -- Expand both sides and group the 6 signed terms
  rw [finSum3, finSum3, finSum3, finSum3]
  simp only [finSum3, eps3, Fin.val_zero, Fin.val_one, show (2 : Fin 3).val = 2 from rfl,
    zero_mulK, K.one_mul, neg_one_mulK, K.zero_add, add_zeroK]
  unfold det3 subK
  simp only [K.left_distrib, mul_negK, neg_add_distribK, neg_negK]
  -- Both sides are sums of the 6 terms:
  -- t012 = O00*(O11*O22), t021 = -(O00*(O12*O21)), t102 = -(O01*(O10*O22)),
  -- t120 = O01*(O12*O20), t201 = O02*(O10*O21), t210 = -(O02*(O11*O20))
  -- Wait: LHS expands along row 0 (`O 0 j`), RHS expands along columns (`O a 0 * O b 1 * O c 2`)!
  -- Let's match the 6 products by commutativity/associativity!
  have hswap : ∀ x y z : K.Carrier, K.mul x (K.mul y z) = K.mul y (K.mul x z) := by
    intro x y z; rw [← K.mul_assoc, K.mul_comm x y, K.mul_assoc]
  have h23 : ∀ x y z : K.Carrier, K.mul x (K.mul y z) = K.mul x (K.mul z y) := by
    intro x y z; rw [K.mul_comm y z]
  have h312 : ∀ x y z : K.Carrier, K.mul x (K.mul y z) = K.mul z (K.mul x y) := by
    intro x y z; rw [K.mul_comm x (K.mul y z), K.mul_comm y z, K.mul_assoc, K.mul_comm y x]
  have h231 : ∀ x y z : K.Carrier, K.mul x (K.mul y z) = K.mul y (K.mul z x) := by
    intro x y z; rw [K.mul_comm x (K.mul y z), K.mul_assoc]
  -- Normalize all 6 RHS terms to `O 0 _ * (O 1 _ * O 2 _)`:
  -- a=0: O00*(O11*O22) and -(O00*(O21*O12))
  -- a=1: -(O10*(O01*O22)) and O10*(O21*O02)
  -- a=2: O20*(O01*O12) and -(O20*(O11*O02))
  rw [h23 (O 0 0) (O 2 1) (O 1 2),
      hswap (O 1 0) (O 0 1) (O 2 2),
      h312 (O 1 0) (O 2 1) (O 0 2),
      h231 (O 2 0) (O 0 1) (O 1 2),
      h312 (O 2 0) (O 1 1) (O 0 2),
      h23 (O 0 1) (O 1 2) (O 2 0),
      h23 (O 0 2) (O 2 0) (O 1 1)]
  have h6 : ∀ A B C D E F : K.Carrier,
      K.add (K.add (K.add A B) (K.add C D)) (K.add E F) =
        K.add (K.add (K.add A B) (K.add C E)) (K.add D F) := by
    intro A B C D E F
    rw [K.add_assoc (K.add A B), K.add_assoc (K.add A B)]
    congr 1
    rw [K.add_assoc C D, K.add_assoc C E]
    congr 1
    rw [← K.add_assoc D E F, K.add_comm D E, K.add_assoc]
  exact h6 _ _ _ _ _ _

/-- Pauli commutator trace: `Tr((σ_{a+1} σ_{b+1} - σ_{b+1} σ_{a+1}) σ_{c+1}) = 4 i ε(a,b,c)`. -/
private theorem pauli_comm_trace (im : K.Carrier) (him : K.mul im im = K.neg K.one)
    (a b c : Fin 3) :
    subK K
      (tr2 K (mat2Mul K (mat2Mul K (pauliMat K im a.succ) (pauliMat K im b.succ)) (pauliMat K im c.succ)))
      (tr2 K (mat2Mul K (mat2Mul K (pauliMat K im b.succ) (pauliMat K im a.succ)) (pauliMat K im c.succ))) =
    K.mul (K.mul (twoK K) (K.mul (twoK K) im)) (eps3 K a b c) := by
  have h4i : K.add (K.add im im) (K.add im im) = K.mul (twoK K) (K.mul (twoK K) im) := by
    unfold twoK; simp only [right_distribK, K.one_mul]
  have h4i_neg : K.add (K.add (K.neg im) (K.neg im)) (K.add (K.neg im) (K.neg im)) =
      K.neg (K.mul (twoK K) (K.mul (twoK K) im)) := by
    rw [← h4i, neg_add_distribK, neg_add_distribK]
  unfold subK tr2 mat2Mul
  rw [finSum2, finSum2, finSum2, finSum2, finSum2, finSum2, finSum2, finSum2,
      finSum2, finSum2, finSum2, finSum2]
  match a, b, c with
  | ⟨0, _⟩, ⟨1, _⟩, ⟨2, _⟩ =>
    simp only [Fin.succ, pauliMat, eps3, Fin.val_zero, Fin.val_one,       K.one_mul, mul_oneK, mul_zeroK, zero_mulK, K.zero_add, add_zeroK, mul_negK,
      neg_negK, neg_add_distribK]
    exact h4i
  | ⟨1, _⟩, ⟨2, _⟩, ⟨0, _⟩ =>
    simp only [Fin.succ, pauliMat, eps3, Fin.val_zero, Fin.val_one,       K.one_mul, mul_oneK, mul_zeroK, zero_mulK, K.zero_add, add_zeroK, neg_mulK, mul_negK,
      neg_negK, neg_add_distribK]
    exact h4i
  | ⟨2, _⟩, ⟨0, _⟩, ⟨1, _⟩ =>
    simp only [Fin.succ, pauliMat, eps3, Fin.val_zero, Fin.val_one,       K.one_mul, mul_oneK, mul_zeroK, K.zero_add, add_zeroK, neg_mulK, mul_negK,
      neg_negK, neg_add_distribK]
    exact h4i
  | ⟨0, _⟩, ⟨2, _⟩, ⟨1, _⟩ =>
    simp only [Fin.succ, pauliMat, eps3, Fin.val_zero, Fin.val_one,       K.one_mul, mul_oneK, mul_zeroK, K.zero_add, add_zeroK, neg_mulK, mul_negK,
      neg_negK, neg_add_distribK]
    exact h4i_neg
  | ⟨2, _⟩, ⟨1, _⟩, ⟨0, _⟩ =>
    simp only [Fin.succ, pauliMat, eps3, Fin.val_zero, Fin.val_one,       K.one_mul, mul_oneK, mul_zeroK, zero_mulK, K.zero_add, add_zeroK, neg_mulK, mul_negK,
      neg_negK, neg_add_distribK]
    exact h4i_neg
  | ⟨1, _⟩, ⟨0, _⟩, ⟨2, _⟩ =>
    simp only [Fin.succ, pauliMat, eps3, Fin.val_zero, Fin.val_one,       K.one_mul, mul_oneK, mul_zeroK, zero_mulK, K.zero_add, add_zeroK, mul_negK,
      neg_negK, neg_add_distribK]
    exact h4i_neg
  | ⟨0, _⟩, ⟨0, _⟩, _ => simp only [eps3, mul_zeroK, K.add_neg]
  | ⟨1, _⟩, ⟨1, _⟩, _ => simp only [eps3, mul_zeroK, K.add_neg]
  | ⟨2, _⟩, ⟨2, _⟩, _ => simp only [eps3, mul_zeroK, K.add_neg]
  | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ =>
    simp only [Fin.succ, pauliMat, eps3, Fin.val_zero, Fin.val_one, K.one_mul, mul_oneK, mul_zeroK, zero_mulK,
      K.zero_add, add_zeroK, mul_negK, neg_zeroK]
  | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ =>
    simp only [Fin.succ, pauliMat, eps3, Fin.val_zero, Fin.val_one, K.one_mul, mul_oneK, mul_zeroK, zero_mulK,
      K.zero_add, add_zeroK, mul_negK, neg_zeroK]
  | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ =>
    simp only [Fin.succ, pauliMat, eps3, Fin.val_zero, Fin.val_one, K.one_mul, mul_oneK, mul_zeroK, zero_mulK,
      K.zero_add, add_zeroK, mul_negK, neg_zeroK]
  | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ =>
    simp only [Fin.succ, pauliMat, eps3, Fin.val_zero, Fin.val_one, K.one_mul, mul_oneK, mul_zeroK, zero_mulK,
      K.zero_add, add_zeroK, mul_negK, neg_zeroK]
  | ⟨0, _⟩, ⟨2, _⟩, ⟨0, _⟩ =>
    simp only [Fin.succ, pauliMat, eps3, Fin.val_zero, Fin.val_one, K.one_mul, mul_oneK, mul_zeroK,       K.zero_add, add_zeroK, mul_negK, neg_zeroK, K.add_neg, neg_addK]
  | ⟨0, _⟩, ⟨2, _⟩, ⟨2, _⟩ =>
    simp only [Fin.succ, pauliMat, eps3, Fin.val_zero, Fin.val_one, K.one_mul, mul_oneK, mul_zeroK,       K.zero_add, add_zeroK, mul_negK, neg_zeroK]
  | ⟨2, _⟩, ⟨0, _⟩, ⟨0, _⟩ =>
    simp only [Fin.succ, pauliMat, eps3, Fin.val_zero, Fin.val_one, K.one_mul, mul_oneK, mul_zeroK,       K.zero_add, add_zeroK, mul_negK, neg_zeroK, K.add_neg, neg_addK]
  | ⟨2, _⟩, ⟨0, _⟩, ⟨2, _⟩ =>
    simp only [Fin.succ, pauliMat, eps3, Fin.val_zero, Fin.val_one, K.one_mul, mul_oneK, mul_zeroK,       K.zero_add, add_zeroK, mul_negK, neg_zeroK]
  | ⟨1, _⟩, ⟨2, _⟩, ⟨1, _⟩ =>
    simp only [Fin.succ, pauliMat, eps3, Fin.val_zero, Fin.val_one, K.one_mul, mul_oneK, mul_zeroK, zero_mulK,
      K.zero_add, add_zeroK, neg_mulK, mul_negK, neg_negK, him, neg_zeroK, K.add_neg, neg_addK]
  | ⟨1, _⟩, ⟨2, _⟩, ⟨2, _⟩ =>
    simp only [Fin.succ, pauliMat, eps3, Fin.val_zero, Fin.val_one, K.one_mul, mul_oneK, mul_zeroK, zero_mulK,
      K.zero_add, add_zeroK, neg_mulK, mul_negK, neg_negK, neg_zeroK]
  | ⟨2, _⟩, ⟨1, _⟩, ⟨1, _⟩ =>
    simp only [Fin.succ, pauliMat, eps3, Fin.val_zero, Fin.val_one, K.one_mul, mul_oneK, mul_zeroK, zero_mulK,
      K.zero_add, add_zeroK, neg_mulK, mul_negK, neg_negK, him, neg_zeroK, K.add_neg, neg_addK]
  | ⟨2, _⟩, ⟨1, _⟩, ⟨2, _⟩ =>
    simp only [Fin.succ, pauliMat, eps3, Fin.val_zero, Fin.val_one, K.one_mul, mul_oneK, mul_zeroK, zero_mulK,
      K.zero_add, add_zeroK, neg_mulK, mul_negK, neg_negK, neg_zeroK]

private theorem adMat_det3 (im : K.Carrier) (him : K.mul im im = K.neg K.one) (g : GL2 K) :
    det3 K (AdMat K im g) = K.one := by
  let X : Fin 3 → Mat2 K := fun b =>
    mat2Mul K (mat2Mul K g.mat (pauliMat K im b.succ)) g.inv
  have hX : ∀ b : Fin 3, X b = fun i j =>
      finSum K.zero K.add 3 (fun a => K.mul (AdMat K im g a b) (pauliMat K im a.succ i j)) := by
    intro b; funext i j
    have h4 := (ad4_conj_pauli K im him g b.succ i j).symm
    rw [finSum_fin0_succ] at h4
    have hb0 : b.succ ≠ (0 : Fin 4) := Fin.succ_ne_zero b
    rw [ad4_zero_row K im him g b.succ, if_neg hb0, zero_mulK, K.zero_add] at h4
    exact h4
  have htr_lin3_L : ∀ (c : Fin 3 → K.Carrier) (Y : Mat2 K),
      tr2 K (mat2Mul K (fun i j => finSum K.zero K.add 3 (fun a => K.mul (c a) (pauliMat K im a.succ i j))) Y) =
        finSum K.zero K.add 3 (fun a => K.mul (c a) (tr2 K (mat2Mul K (pauliMat K im a.succ) Y))) := by
    intro c Y; unfold tr2 mat2Mul; rw [finSum2, finSum2]
    rw [← finSum_mul_right, ← finSum_mul_right, ← finSum_mul_right, ← finSum_mul_right,
        ← finSum_add, ← finSum_add, ← finSum_add]
    apply finSum_congr K; intro a
    rw [finSum2, finSum2, K.left_distrib, K.left_distrib, K.left_distrib]
    simp only [K.mul_assoc]
  have htr_lin3_R : ∀ (Y : Mat2 K) (c : Fin 3 → K.Carrier),
      tr2 K (mat2Mul K Y (fun i j => finSum K.zero K.add 3 (fun a => K.mul (c a) (pauliMat K im a.succ i j)))) =
        finSum K.zero K.add 3 (fun a => K.mul (c a) (tr2 K (mat2Mul K Y (pauliMat K im a.succ)))) := by
    intro Y c; rw [tr2_mul_comm, htr_lin3_L]
    apply finSum_congr K; intro a; rw [tr2_mul_comm]
  -- Tr(X_0 X_1 X_2) = ∑_{a,b,c} O_{a0} O_{b1} O_{c2} Tr(σ_{a+1} σ_{b+1} σ_{c+1})
  have hexpand : ∀ (u v w : Fin 3),
      tr2 K (mat2Mul K (mat2Mul K (X u) (X v)) (X w)) =
        finSum K.zero K.add 3 fun a => finSum K.zero K.add 3 fun b => finSum K.zero K.add 3 fun c =>
          K.mul (K.mul (AdMat K im g a u) (K.mul (AdMat K im g b v) (AdMat K im g c w)))
            (tr2 K (mat2Mul K (mat2Mul K (pauliMat K im a.succ) (pauliMat K im b.succ)) (pauliMat K im c.succ))) := by
    intro u v w
    rw [hX w, htr_lin3_R]
    have step1 : ∀ c : Fin 3,
        tr2 K (mat2Mul K (mat2Mul K (X u) (X v)) (pauliMat K im c.succ)) =
          finSum K.zero K.add 3 fun a => finSum K.zero K.add 3 fun b =>
            K.mul (AdMat K im g a u) (K.mul (AdMat K im g b v)
              (tr2 K (mat2Mul K (mat2Mul K (pauliMat K im a.succ) (pauliMat K im b.succ)) (pauliMat K im c.succ)))) := by
      intro c
      rw [mat2Mul_assoc, hX u, htr_lin3_L]
      apply finSum_congr K; intro a
      rw [← mat2Mul_assoc, tr2_mul_comm, ← mat2Mul_assoc, hX v, htr_lin3_R, ← finSum_smul]
      apply finSum_congr K; intro b
      congr 1; congr 1
      rw [mat2Mul_assoc, tr2_mul_comm]
    rw [finSum_congr K (fun c => congrArg (K.mul (AdMat K im g c w)) (step1 c))]
    -- Pull `AdMat g c w` inside and reorder sums `(c, a, b) → (a, b, c)`
    have hpull : ∀ c : Fin 3,
        K.mul (AdMat K im g c w)
          (finSum K.zero K.add 3 fun a => finSum K.zero K.add 3 fun b =>
            K.mul (AdMat K im g a u) (K.mul (AdMat K im g b v)
              (tr2 K (mat2Mul K (mat2Mul K (pauliMat K im a.succ) (pauliMat K im b.succ)) (pauliMat K im c.succ))))) =
        finSum K.zero K.add 3 fun a => finSum K.zero K.add 3 fun b =>
          K.mul (K.mul (AdMat K im g a u) (K.mul (AdMat K im g b v) (AdMat K im g c w)))
            (tr2 K (mat2Mul K (mat2Mul K (pauliMat K im a.succ) (pauliMat K im b.succ)) (pauliMat K im c.succ))) := by
      intro c
      rw [← finSum_smul]
      apply finSum_congr K; intro a
      rw [← finSum_smul]
      apply finSum_congr K; intro b
      rw [K.mul_comm (AdMat K im g c w), K.mul_assoc (AdMat K im g a u),
          K.mul_assoc (AdMat K im g b v), K.mul_comm (tr2 _ _) (AdMat K im g c w),
          ← K.mul_assoc (AdMat K im g b v), ← K.mul_assoc (AdMat K im g a u)]
    rw [finSum_congr K hpull, finSum_comm]
    apply finSum_congr K; intro a
    rw [finSum_comm]
  -- LHS: Tr((X_0 X_1 - X_1 X_0) X_2) = Tr((σ_1 σ_2 - σ_2 σ_1) σ_3) = 4 i
  have hLHS : subK K (tr2 K (mat2Mul K (mat2Mul K (X 0) (X 1)) (X 2)))
      (tr2 K (mat2Mul K (mat2Mul K (X 1) (X 0)) (X 2))) =
      K.mul (twoK K) (K.mul (twoK K) im) := by
    have h1 : tr2 K (mat2Mul K (mat2Mul K (X 0) (X 1)) (X 2)) =
        tr2 K (mat2Mul K (mat2Mul K (pauliMat K im (0 : Fin 3).succ) (pauliMat K im (1 : Fin 3).succ)) (pauliMat K im (2 : Fin 3).succ)) := by
      dsimp only [X]; rw [mat2Mul_conj_mul, mat2Mul_conj_mul, tr2_conj]
    have h2 : tr2 K (mat2Mul K (mat2Mul K (X 1) (X 0)) (X 2)) =
        tr2 K (mat2Mul K (mat2Mul K (pauliMat K im (1 : Fin 3).succ) (pauliMat K im (0 : Fin 3).succ)) (pauliMat K im (2 : Fin 3).succ)) := by
      dsimp only [X]; rw [mat2Mul_conj_mul, mat2Mul_conj_mul, tr2_conj]
    rw [h1, h2]
    have hc := pauli_comm_trace K im him 0 1 2
    simp only [eps3, Fin.val_zero, Fin.val_one, show (2 : Fin 3).val = 2 from rfl, mul_oneK] at hc
    exact hc
  -- RHS: using hexpand, equals 4 i * det3 (AdMat g)
  have hRHS : subK K (tr2 K (mat2Mul K (mat2Mul K (X 0) (X 1)) (X 2)))
      (tr2 K (mat2Mul K (mat2Mul K (X 1) (X 0)) (X 2))) =
      K.mul (K.mul (twoK K) (K.mul (twoK K) im)) (det3 K (AdMat K im g)) := by
    rw [hexpand 0 1 2, hexpand 1 0 2]
    -- Swap a and b in the second triple sum so both have O_{a0} O_{b1} O_{c2}
    have hswap2 : (finSum K.zero K.add 3 fun a => finSum K.zero K.add 3 fun b => finSum K.zero K.add 3 fun c =>
          K.mul (K.mul (AdMat K im g a 1) (K.mul (AdMat K im g b 0) (AdMat K im g c 2)))
            (tr2 K (mat2Mul K (mat2Mul K (pauliMat K im a.succ) (pauliMat K im b.succ)) (pauliMat K im c.succ)))) =
        (finSum K.zero K.add 3 fun a => finSum K.zero K.add 3 fun b => finSum K.zero K.add 3 fun c =>
          K.mul (K.mul (AdMat K im g a 0) (K.mul (AdMat K im g b 1) (AdMat K im g c 2)))
            (tr2 K (mat2Mul K (mat2Mul K (pauliMat K im b.succ) (pauliMat K im a.succ)) (pauliMat K im c.succ)))) := by
      rw [finSum_comm]
      apply finSum_congr K; intro a
      apply finSum_congr K; intro b
      apply finSum_congr K; intro c
      congr 1
      rw [← K.mul_assoc (AdMat K im g b 1), K.mul_comm (AdMat K im g b 1) (AdMat K im g a 0), K.mul_assoc]
    rw [hswap2]
    have hnegSum : ∀ (r : Nat) (f : Fin r → K.Carrier),
        K.neg (finSum K.zero K.add r f) = finSum K.zero K.add r (fun i => K.neg (f i)) := by
      intro r; induction r with
      | zero => intro _; exact neg_zeroK K
      | succ r ihr => intro f; simp only [finSum, neg_add_distribK, ihr]
    dsimp only [subK]
    rw [hnegSum, ← finSum_add]
    rw [det3_eq_eps_sum, ← finSum_smul]
    apply finSum_congr K; intro a
    rw [hnegSum, ← finSum_add, ← finSum_smul]
    apply finSum_congr K; intro b
    rw [hnegSum, ← finSum_add, ← finSum_smul]
    apply finSum_congr K; intro c
    rw [← mul_negK, ← K.left_distrib]
    change K.mul (K.mul (AdMat K im g a 0) (K.mul (AdMat K im g b 1) (AdMat K im g c 2)))
      (subK K (tr2 K (mat2Mul K (mat2Mul K (pauliMat K im a.succ) (pauliMat K im b.succ)) (pauliMat K im c.succ)))
        (tr2 K (mat2Mul K (mat2Mul K (pauliMat K im b.succ) (pauliMat K im a.succ)) (pauliMat K im c.succ)))) = _
    rw [pauli_comm_trace K im him a b c, K.mul_comm _ (K.mul _ (eps3 K a b c)),
        K.mul_assoc (K.mul (twoK K) (K.mul (twoK K) im))]
  have heq : K.mul (K.mul (twoK K) (K.mul (twoK K) im)) (det3 K (AdMat K im g)) =
      K.mul (K.mul (twoK K) (K.mul (twoK K) im)) K.one := by
    rw [mul_oneK, ← hRHS, hLHS]
  have him_ne : im ≠ K.zero := by
    intro h0; rw [h0, zero_mulK] at him
    exact K.zero_ne_one (by have := congrArg K.neg him; rw [neg_zeroK, neg_negK] at this; exact this)
  have h4i_ne : K.mul (twoK K) (K.mul (twoK K) im) ≠ K.zero :=
    mul_ne_zeroK K (two_ne_zeroK K) (mul_ne_zeroK K (two_ne_zeroK K) him_ne)
  have hsub0 : K.mul (K.mul (twoK K) (K.mul (twoK K) im)) (subK K (det3 K (AdMat K im g)) K.one) = K.zero := by
    dsimp only [subK]; rw [K.left_distrib, mul_negK, heq, K.add_neg]
  exact (sub_eq_zero_iffK K).mp ((mul_eq_zeroK K hsub0).elim (fun h => absurd h h4i_ne) id)


/-! ### 2c. Pauli ↔ End isomorphism on `MvPoly K 16` -/

/-- Index `(p, q) ∈ Fin 4 × Fin 4` into `Fin 16` via `4*p + q`. -/
private def pidx (p q : Fin 4) : Fin 16 :=
  ⟨4 * p.val + q.val, by omega⟩

/-- Linear map `pauliToEnd`: maps Pauli coordinates `x : Fin 16 → K` to `End(K² ⊗ K²)`. -/
private def pauliToEnd (im : K.Carrier) (x : Fin 16 → K.Carrier) : Fin 16 → K.Carrier :=
  fun idx =>
    let i : Fin 2 := ⟨idx.val / 8, by omega⟩
    let j : Fin 2 := ⟨(idx.val / 4) % 2, by omega⟩
    let k : Fin 2 := ⟨(idx.val / 2) % 2, by omega⟩
    let l : Fin 2 := ⟨idx.val % 2, by omega⟩
    finSum K.zero K.add 4 fun p => finSum K.zero K.add 4 fun q =>
      K.mul (x (pidx p q)) (K.mul (pauliMat K im p i k) (pauliMat K im q j l))

/-- Linear map `endToPauli`: inverse of `pauliToEnd`. -/
private def endToPauli (im : K.Carrier) (A : Fin 16 → K.Carrier) : Fin 16 → K.Carrier :=
  fun idx =>
    let p : Fin 4 := ⟨idx.val / 4, by omega⟩
    let q : Fin 4 := ⟨idx.val % 4, by omega⟩
    K.mul (K.mul (halfK K) (halfK K))
      (finSum K.zero K.add 2 fun i => finSum K.zero K.add 2 fun j =>
        finSum K.zero K.add 2 fun k => finSum K.zero K.add 2 fun l =>
          K.mul (A (idx16 i j k l)) (K.mul (pauliMat K im p k i) (pauliMat K im q l j)))

private theorem idx16_coords (i j k l : Fin 2) :
    ((idx16 i j k l).val / 8 = i.val) ∧
    (((idx16 i j k l).val / 4) % 2 = j.val) ∧
    (((idx16 i j k l).val / 2) % 2 = k.val) ∧
    ((idx16 i j k l).val % 2 = l.val) := by
  have hi := i.isLt; have hj := j.isLt; have hk := k.isLt; have hl := l.isLt
  simp only [idx16]; refine ⟨by omega, by omega, by omega, by omega⟩

private theorem pidx_coords (p q : Fin 4) :
    (pidx p q).val / 4 = p.val ∧ (pidx p q).val % 4 = q.val := by
  have hp := p.isLt; have hq := q.isLt
  simp only [pidx]; exact ⟨by omega, by omega⟩

private theorem endToPauli_pauliToEnd (im : K.Carrier) (him : K.mul im im = K.neg K.one)
    (x : Fin 16 → K.Carrier) :
    endToPauli K im (pauliToEnd K im x) = x := by
  funext idx
  let p : Fin 4 := ⟨idx.val / 4, by omega⟩
  let q : Fin 4 := ⟨idx.val % 4, by omega⟩
  have hidx : idx = pidx p q := Fin.ext (by dsimp only [pidx, p, q]; omega)
  unfold endToPauli
  change K.mul (K.mul (halfK K) (halfK K))
      (finSum K.zero K.add 2 fun i => finSum K.zero K.add 2 fun j =>
        finSum K.zero K.add 2 fun k => finSum K.zero K.add 2 fun l =>
          K.mul (pauliToEnd K im x (idx16 i j k l)) (K.mul (pauliMat K im p k i) (pauliMat K im q l j))) = x idx
  -- Expand `pauliToEnd` at `idx16 i j k l` and pull out `∑_{r, s : Fin 4}`
  have hterm : ∀ i j k l : Fin 2,
      K.mul (pauliToEnd K im x (idx16 i j k l)) (K.mul (pauliMat K im p k i) (pauliMat K im q l j)) =
      finSum K.zero K.add 4 fun r => finSum K.zero K.add 4 fun s =>
        K.mul (x (pidx r s))
          (K.mul (K.mul (pauliMat K im p k i) (pauliMat K im r i k))
                 (K.mul (pauliMat K im q l j) (pauliMat K im s j l))) := by
    intro i j k l
    have hc := idx16_coords i j k l
    have hpe : pauliToEnd K im x (idx16 i j k l) =
        finSum K.zero K.add 4 fun r => finSum K.zero K.add 4 fun s =>
          K.mul (x (pidx r s)) (K.mul (pauliMat K im r i k) (pauliMat K im s j l)) := by
      unfold pauliToEnd
      have hi : (⟨(idx16 i j k l).val / 8, by omega⟩ : Fin 2) = i := Fin.ext hc.1
      have hj : (⟨((idx16 i j k l).val / 4) % 2, by omega⟩ : Fin 2) = j := Fin.ext hc.2.1
      have hk : (⟨((idx16 i j k l).val / 2) % 2, by omega⟩ : Fin 2) = k := Fin.ext hc.2.2.1
      have hl : (⟨(idx16 i j k l).val % 2, by omega⟩ : Fin 2) = l := Fin.ext hc.2.2.2
      simp only [hi, hj, hk, hl]
    rw [hpe, ← finSum_mul_right]
    apply finSum_congr K; intro r
    rw [← finSum_mul_right]
    apply finSum_congr K; intro s
    rw [K.mul_assoc (x (pidx r s))]
    congr 1
    -- (a * b) * (c * d) = (c * a) * (d * b)
    have h4 : ∀ a b c d : K.Carrier, K.mul (K.mul a b) (K.mul c d) = K.mul (K.mul c a) (K.mul d b) := by
      intro a b c d
      rw [K.mul_comm (K.mul a b) (K.mul c d), K.mul_assoc c d, ← K.mul_assoc d a b,
          K.mul_comm d a, K.mul_assoc a d b, ← K.mul_assoc c a]
    exact h4 _ _ _ _
  have hsum4 : ∀ (F : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 4 → Fin 4 → K.Carrier),
      (finSum K.zero K.add 2 fun i => finSum K.zero K.add 2 fun j =>
        finSum K.zero K.add 2 fun k => finSum K.zero K.add 2 fun l =>
          finSum K.zero K.add 4 fun r => finSum K.zero K.add 4 fun s => F i j k l r s) =
      (finSum K.zero K.add 4 fun r => finSum K.zero K.add 4 fun s =>
        finSum K.zero K.add 2 fun i => finSum K.zero K.add 2 fun j =>
          finSum K.zero K.add 2 fun k => finSum K.zero K.add 2 fun l => F i j k l r s) := by
    intro F
    have h1 : ∀ i j k, (finSum K.zero K.add 2 fun l => finSum K.zero K.add 4 fun r => finSum K.zero K.add 4 fun s => F i j k l r s) =
        (finSum K.zero K.add 4 fun r => finSum K.zero K.add 4 fun s => finSum K.zero K.add 2 fun l => F i j k l r s) := by
      intro i j k; rw [finSum_comm]; exact finSum_congr K (fun r => finSum_comm K 2 4 _)
    have h2 : ∀ i j, (finSum K.zero K.add 2 fun k => finSum K.zero K.add 4 fun r => finSum K.zero K.add 4 fun s => finSum K.zero K.add 2 fun l => F i j k l r s) =
        (finSum K.zero K.add 4 fun r => finSum K.zero K.add 4 fun s => finSum K.zero K.add 2 fun k => finSum K.zero K.add 2 fun l => F i j k l r s) := by
      intro i j; rw [finSum_comm]; exact finSum_congr K (fun r => finSum_comm K 2 4 _)
    have h3 : ∀ i, (finSum K.zero K.add 2 fun j => finSum K.zero K.add 4 fun r => finSum K.zero K.add 4 fun s => finSum K.zero K.add 2 fun k => finSum K.zero K.add 2 fun l => F i j k l r s) =
        (finSum K.zero K.add 4 fun r => finSum K.zero K.add 4 fun s => finSum K.zero K.add 2 fun j => finSum K.zero K.add 2 fun k => finSum K.zero K.add 2 fun l => F i j k l r s) := by
      intro i; rw [finSum_comm]; exact finSum_congr K (fun r => finSum_comm K 2 4 _)
    rw [finSum_congr K (fun i => finSum_congr K (fun j => finSum_congr K (fun k => h1 i j k)))]
    rw [finSum_congr K (fun i => finSum_congr K (fun j => h2 i j))]
    rw [finSum_congr K (fun i => h3 i)]
    rw [finSum_comm]; exact finSum_congr K (fun r => finSum_comm K 2 4 _)
  rw [finSum_congr K (fun i => finSum_congr K (fun j => finSum_congr K (fun k => finSum_congr K (fun l => hterm i j k l))))]
  rw [hsum4, ← finSum_smul]
  have hinner : ∀ r : Fin 4,
      K.mul (K.mul (halfK K) (halfK K))
        (finSum K.zero K.add 4 fun s =>
          finSum K.zero K.add 2 fun i => finSum K.zero K.add 2 fun j =>
            finSum K.zero K.add 2 fun k => finSum K.zero K.add 2 fun l =>
              K.mul (x (pidx r s))
                (K.mul (K.mul (pauliMat K im p k i) (pauliMat K im r i k))
                       (K.mul (pauliMat K im q l j) (pauliMat K im s j l)))) =
      finSum K.zero K.add 4 fun s =>
        if p = r ∧ q = s then x (pidx r s) else K.zero := by
    intro r
    rw [← finSum_smul]
    apply finSum_congr K; intro s
    -- Factor out x (pidx r s) and split (i,k) and (j,l) sums
    have hfac : (finSum K.zero K.add 2 fun i => finSum K.zero K.add 2 fun j =>
        finSum K.zero K.add 2 fun k => finSum K.zero K.add 2 fun l =>
          K.mul (x (pidx r s))
            (K.mul (K.mul (pauliMat K im p k i) (pauliMat K im r i k))
                   (K.mul (pauliMat K im q l j) (pauliMat K im s j l)))) =
        K.mul (x (pidx r s))
          (K.mul (tr2 K (mat2Mul K (pauliMat K im p) (pauliMat K im r)))
                 (tr2 K (mat2Mul K (pauliMat K im q) (pauliMat K im s)))) := by
      have hp1 : ∀ i j k,
          (finSum K.zero K.add 2 fun l =>
            K.mul (x (pidx r s))
              (K.mul (K.mul (pauliMat K im p k i) (pauliMat K im r i k))
                     (K.mul (pauliMat K im q l j) (pauliMat K im s j l)))) =
          K.mul (K.mul (x (pidx r s)) (K.mul (pauliMat K im p k i) (pauliMat K im r i k)))
            (finSum K.zero K.add 2 fun l => K.mul (pauliMat K im q l j) (pauliMat K im s j l)) := by
        intro i j k; rw [← finSum_smul]
        exact finSum_congr K (fun l => (K.mul_assoc _ _ _).symm)
      rw [finSum_congr K (fun i => finSum_congr K (fun j => finSum_congr K (fun k => hp1 i j k)))]
      have hp2 : ∀ i j,
          (finSum K.zero K.add 2 fun k =>
            K.mul (K.mul (x (pidx r s)) (K.mul (pauliMat K im p k i) (pauliMat K im r i k)))
              (finSum K.zero K.add 2 fun l => K.mul (pauliMat K im q l j) (pauliMat K im s j l))) =
          K.mul (finSum K.zero K.add 2 fun k => K.mul (x (pidx r s)) (K.mul (pauliMat K im p k i) (pauliMat K im r i k)))
            (finSum K.zero K.add 2 fun l => K.mul (pauliMat K im q l j) (pauliMat K im s j l)) :=
        fun i j => finSum_mul_right K 2 _ _
      rw [finSum_congr K (fun i => finSum_congr K (fun j => hp2 i j))]
      have hp3 : ∀ i,
          (finSum K.zero K.add 2 fun j =>
            K.mul (finSum K.zero K.add 2 fun k => K.mul (x (pidx r s)) (K.mul (pauliMat K im p k i) (pauliMat K im r i k)))
              (finSum K.zero K.add 2 fun l => K.mul (pauliMat K im q l j) (pauliMat K im s j l))) =
          K.mul (finSum K.zero K.add 2 fun k => K.mul (x (pidx r s)) (K.mul (pauliMat K im p k i) (pauliMat K im r i k)))
            (tr2 K (mat2Mul K (pauliMat K im q) (pauliMat K im s))) := by
        intro i; rw [finSum_smul]; congr 1
        unfold tr2 mat2Mul; rw [finSum2, finSum2, finSum2, finSum2, finSum2]
        exact add_fourK K _ _ _ _
      rw [finSum_congr K hp3, finSum_mul_right]
      have htr : (finSum K.zero K.add 2 fun i => finSum K.zero K.add 2 fun k =>
          K.mul (x (pidx r s)) (K.mul (pauliMat K im p k i) (pauliMat K im r i k))) =
          K.mul (x (pidx r s)) (tr2 K (mat2Mul K (pauliMat K im p) (pauliMat K im r))) := by
        rw [finSum_congr K (fun i => finSum_smul K 2 _ _), finSum_smul]; congr 1
        unfold tr2 mat2Mul; rw [finSum2, finSum2, finSum2, finSum2, finSum2]
        exact add_fourK K _ _ _ _
      rw [htr, K.mul_assoc]
    rw [hfac]
    have hre : K.mul (K.mul (halfK K) (halfK K))
        (K.mul (x (pidx r s)) (K.mul (tr2 K (mat2Mul K (pauliMat K im p) (pauliMat K im r)))
          (tr2 K (mat2Mul K (pauliMat K im q) (pauliMat K im s))))) =
        K.mul (x (pidx r s))
          (K.mul (K.mul (halfK K) (tr2 K (mat2Mul K (pauliMat K im p) (pauliMat K im r))))
                 (K.mul (halfK K) (tr2 K (mat2Mul K (pauliMat K im q) (pauliMat K im s))))) := by
      rw [← K.mul_assoc (K.mul (halfK K) (halfK K)), K.mul_comm (K.mul (halfK K) (halfK K)) (x (pidx r s)),
          K.mul_assoc (x (pidx r s))]
      congr 1
      have h4 : ∀ a b c d : K.Carrier, K.mul (K.mul a b) (K.mul c d) = K.mul (K.mul a c) (K.mul b d) := by
        intro a b c d
        rw [K.mul_assoc a b, ← K.mul_assoc b c d, K.mul_comm b c, K.mul_assoc c b d, ← K.mul_assoc a c]
      exact h4 _ _ _ _
    rw [hre, pauli_ortho K im him p r, pauli_ortho K im him q s]
    by_cases hpr : p = r
    · by_cases hqs : q = s
      · rw [if_pos hpr, if_pos hqs, if_pos ⟨hpr, hqs⟩, K.one_mul, mul_oneK]
      · rw [if_pos hpr, if_neg hqs, if_neg (fun h => hqs h.2), K.one_mul, mul_zeroK]
    · rw [if_neg hpr, zero_mulK, mul_zeroK, if_neg (fun h => hpr h.1)]
  rw [finSum_congr K hinner]
  rw [finSum_single K p _ (fun r hr => finSum_zero K 4 _ (fun s => if_neg (fun h => hr h.1.symm)))]
  rw [finSum_single K q _ (fun s hs => if_neg (fun h => hs h.2.symm))]
  rw [if_pos ⟨rfl, rfl⟩, ← hidx]

private theorem pauliToEnd_endToPauli (im : K.Carrier) (him : K.mul im im = K.neg K.one)
    (A : Fin 16 → K.Carrier) :
    pauliToEnd K im (endToPauli K im A) = A := by
  funext idx
  let i : Fin 2 := ⟨idx.val / 8, by omega⟩
  let j : Fin 2 := ⟨(idx.val / 4) % 2, by omega⟩
  let k : Fin 2 := ⟨(idx.val / 2) % 2, by omega⟩
  let l : Fin 2 := ⟨idx.val % 2, by omega⟩
  have hidx : idx = idx16 i j k l := Fin.ext (by dsimp only [idx16, i, j, k, l]; omega)
  unfold pauliToEnd
  change finSum K.zero K.add 4 (fun p => finSum K.zero K.add 4 fun q =>
      K.mul (endToPauli K im A (pidx p q)) (K.mul (pauliMat K im p i k) (pauliMat K im q j l))) = A idx
  have hterm : ∀ p q : Fin 4,
      K.mul (endToPauli K im A (pidx p q)) (K.mul (pauliMat K im p i k) (pauliMat K im q j l)) =
      finSum K.zero K.add 2 fun a => finSum K.zero K.add 2 fun b =>
        finSum K.zero K.add 2 fun c => finSum K.zero K.add 2 fun d =>
          K.mul (A (idx16 a b c d))
            (K.mul (K.mul (halfK K) (K.mul (pauliMat K im p i k) (pauliMat K im p c a)))
                   (K.mul (halfK K) (K.mul (pauliMat K im q j l) (pauliMat K im q d b)))) := by
    intro p q
    have hc := pidx_coords p q
    have hep : endToPauli K im A (pidx p q) =
        K.mul (K.mul (halfK K) (halfK K))
          (finSum K.zero K.add 2 fun a => finSum K.zero K.add 2 fun b =>
            finSum K.zero K.add 2 fun c => finSum K.zero K.add 2 fun d =>
              K.mul (A (idx16 a b c d)) (K.mul (pauliMat K im p c a) (pauliMat K im q d b))) := by
      unfold endToPauli
      have hp' : (⟨(pidx p q).val / 4, by omega⟩ : Fin 4) = p := Fin.ext hc.1
      have hq' : (⟨(pidx p q).val % 4, by omega⟩ : Fin 4) = q := Fin.ext hc.2
      simp only [hp', hq']
    rw [hep, K.mul_comm (K.mul (halfK K) (halfK K)), K.mul_assoc, ← finSum_mul_right]
    apply finSum_congr K; intro a
    rw [← finSum_mul_right]; apply finSum_congr K; intro b
    rw [← finSum_mul_right]; apply finSum_congr K; intro c
    rw [← finSum_mul_right]; apply finSum_congr K; intro d
    rw [K.mul_assoc (A (idx16 a b c d))]
    congr 1
    -- (x1 * x2) * ((h * h) * (y1 * y2)) = (h * (y1 * x1)) * (h * (y2 * x2))
    have h6 : ∀ h x1 x2 y1 y2 : K.Carrier,
        K.mul (K.mul x1 x2) (K.mul (K.mul h h) (K.mul y1 y2)) =
          K.mul (K.mul h (K.mul y1 x1)) (K.mul h (K.mul y2 x2)) := by
      intro h x1 x2 y1 y2
      have h4 : ∀ u1 u2 v1 v2 : K.Carrier, K.mul (K.mul u1 u2) (K.mul v1 v2) = K.mul (K.mul u1 v1) (K.mul u2 v2) := by
        intro u1 u2 v1 v2
        rw [K.mul_assoc u1 u2, ← K.mul_assoc u2 v1 v2, K.mul_comm u2 v1, K.mul_assoc v1 u2 v2, ← K.mul_assoc u1 v1]
      rw [h4 h h y1 y2, K.mul_comm (K.mul x1 x2), h4 (K.mul h y1) (K.mul h y2) x1 x2,
          K.mul_assoc h y1 x1, K.mul_assoc h y2 x2]
    exact h6 _ _ _ _ _
  rw [finSum_congr K (fun p => finSum_congr K (fun q => hterm p q))]
  -- Swap sums `(p, q)` inside `(a, b, c, d)`
  have hswap : ∀ (F : Fin 4 → Fin 4 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → K.Carrier),
      (finSum K.zero K.add 4 fun p => finSum K.zero K.add 4 fun q =>
        finSum K.zero K.add 2 fun a => finSum K.zero K.add 2 fun b =>
          finSum K.zero K.add 2 fun c => finSum K.zero K.add 2 fun d => F p q a b c d) =
      (finSum K.zero K.add 2 fun a => finSum K.zero K.add 2 fun b =>
        finSum K.zero K.add 2 fun c => finSum K.zero K.add 2 fun d =>
          finSum K.zero K.add 4 fun p => finSum K.zero K.add 4 fun q => F p q a b c d) := by
    intro F
    have hq1 : ∀ p, (finSum K.zero K.add 4 fun q => finSum K.zero K.add 2 fun a => finSum K.zero K.add 2 fun b =>
        finSum K.zero K.add 2 fun c => finSum K.zero K.add 2 fun d => F p q a b c d) =
        (finSum K.zero K.add 2 fun a => finSum K.zero K.add 2 fun b => finSum K.zero K.add 2 fun c =>
          finSum K.zero K.add 2 fun d => finSum K.zero K.add 4 fun q => F p q a b c d) := by
      intro p
      rw [finSum_comm]; apply finSum_congr K; intro a
      rw [finSum_comm]; apply finSum_congr K; intro b
      rw [finSum_comm]; apply finSum_congr K; intro c
      rw [finSum_comm]
    rw [finSum_congr K hq1]
    rw [finSum_comm]; apply finSum_congr K; intro a
    rw [finSum_comm]; apply finSum_congr K; intro b
    rw [finSum_comm]; apply finSum_congr K; intro c
    rw [finSum_comm]
  rw [hswap]
  have hinner : ∀ a b c d : Fin 2,
      (finSum K.zero K.add 4 fun p => finSum K.zero K.add 4 fun q =>
        K.mul (A (idx16 a b c d))
          (K.mul (K.mul (halfK K) (K.mul (pauliMat K im p i k) (pauliMat K im p c a)))
                 (K.mul (halfK K) (K.mul (pauliMat K im q j l) (pauliMat K im q d b))))) =
      if (i = a ∧ k = c) ∧ (j = b ∧ l = d) then A (idx16 a b c d) else K.zero := by
    intro a b c d
    rw [finSum_congr K (fun p => by
      rw [finSum_smul, finSum_smul, finSum_smul, pauli_complete K im him j b l d])]
    rw [finSum_smul, finSum_mul_right, finSum_smul, pauli_complete K im him i a k c]
    by_cases h1 : i = a ∧ k = c
    · by_cases h2 : j = b ∧ l = d
      · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩, K.one_mul, mul_oneK]
      · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 h.2), K.one_mul, mul_zeroK]
    · rw [if_neg h1, zero_mulK, mul_zeroK, if_neg (fun h => h1 h.1)]
  rw [finSum_congr K (fun a => finSum_congr K (fun b => finSum_congr K (fun c => finSum_congr K (fun d => hinner a b c d))))]
  rw [finSum_single K i _ (fun a ha => finSum_zero K 2 _ (fun b => finSum_zero K 2 _ (fun c => finSum_zero K 2 _ (fun d => if_neg (fun h => ha h.1.1.symm)))))]
  rw [finSum_single K j _ (fun b hb => finSum_zero K 2 _ (fun c => finSum_zero K 2 _ (fun d => if_neg (fun h => hb h.2.1.symm))))]
  rw [finSum_single K k _ (fun c hc => finSum_zero K 2 _ (fun d => if_neg (fun h => hc h.1.2.symm)))]
  rw [finSum_single K l _ (fun d hd => if_neg (fun h => hd h.2.2.symm))]
  rw [if_pos ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, ← hidx]

/-- Action of `(g, h) ∈ GL₂(K) × GL₂(K)` in Pauli coordinates. -/
private def pauliAction4 (im : K.Carrier) (g h : GL2 K) (x : Fin 16 → K.Carrier) :
    Fin 16 → K.Carrier :=
  fun idx =>
    let p : Fin 4 := ⟨idx.val / 4, by omega⟩
    let q : Fin 4 := ⟨idx.val % 4, by omega⟩
    finSum K.zero K.add 4 fun r => finSum K.zero K.add 4 fun s =>
      K.mul (K.mul (Ad4 K im g p r) (Ad4 K im h q s)) (x (pidx r s))

private theorem conjAction_pauliToEnd (im : K.Carrier) (him : K.mul im im = K.neg K.one)
    (g h : GL2 K) (x : Fin 16 → K.Carrier) :
    conjAction K g h (pauliToEnd K im x) = pauliToEnd K im (pauliAction4 K im g h x) := by
  funext idx
  let i : Fin 2 := ⟨idx.val / 8, by omega⟩
  let j : Fin 2 := ⟨(idx.val / 4) % 2, by omega⟩
  let k : Fin 2 := ⟨(idx.val / 2) % 2, by omega⟩
  let l : Fin 2 := ⟨idx.val % 2, by omega⟩
  unfold conjAction
  change finSum K.zero K.add 2 (fun a => finSum K.zero K.add 2 fun b =>
      finSum K.zero K.add 2 fun c => finSum K.zero K.add 2 fun d =>
        K.mul (K.mul (g.mat i a) (h.mat j b))
          (K.mul (pauliToEnd K im x (idx16 a b c d)) (K.mul (g.inv c k) (h.inv d l)))) =
    pauliToEnd K im (pauliAction4 K im g h x) idx
  have hterm : ∀ a b c d : Fin 2,
      K.mul (K.mul (g.mat i a) (h.mat j b))
        (K.mul (pauliToEnd K im x (idx16 a b c d)) (K.mul (g.inv c k) (h.inv d l))) =
      finSum K.zero K.add 4 fun r => finSum K.zero K.add 4 fun s =>
        K.mul (x (pidx r s))
          (K.mul (K.mul (K.mul (g.mat i a) (pauliMat K im r a c)) (g.inv c k))
                 (K.mul (K.mul (h.mat j b) (pauliMat K im s b d)) (h.inv d l))) := by
    intro a b c d
    have hc := idx16_coords a b c d
    have hpe : pauliToEnd K im x (idx16 a b c d) =
        finSum K.zero K.add 4 fun r => finSum K.zero K.add 4 fun s =>
          K.mul (x (pidx r s)) (K.mul (pauliMat K im r a c) (pauliMat K im s b d)) := by
      unfold pauliToEnd
      have ha : (⟨(idx16 a b c d).val / 8, by omega⟩ : Fin 2) = a := Fin.ext hc.1
      have hb : (⟨((idx16 a b c d).val / 4) % 2, by omega⟩ : Fin 2) = b := Fin.ext hc.2.1
      have hc' : (⟨((idx16 a b c d).val / 2) % 2, by omega⟩ : Fin 2) = c := Fin.ext hc.2.2.1
      have hd : (⟨(idx16 a b c d).val % 2, by omega⟩ : Fin 2) = d := Fin.ext hc.2.2.2
      simp only [ha, hb, hc', hd]
    rw [hpe, ← finSum_mul_right, ← finSum_smul]
    apply finSum_congr K; intro r
    rw [← finSum_mul_right, ← finSum_smul]
    apply finSum_congr K; intro s
    have h7 : ∀ g1 h1 X s1 s2 g2 h2 : K.Carrier,
        K.mul (K.mul g1 h1) (K.mul (K.mul X (K.mul s1 s2)) (K.mul g2 h2)) =
          K.mul X (K.mul (K.mul (K.mul g1 s1) g2) (K.mul (K.mul h1 s2) h2)) := by
      intro g1 h1 X s1 s2 g2 h2
      have h4 : ∀ u1 u2 v1 v2 : K.Carrier, K.mul (K.mul u1 u2) (K.mul v1 v2) = K.mul (K.mul u1 v1) (K.mul u2 v2) := by
        intro u1 u2 v1 v2
        rw [K.mul_assoc u1 u2, ← K.mul_assoc u2 v1 v2, K.mul_comm u2 v1, K.mul_assoc v1 u2 v2, ← K.mul_assoc u1 v1]
      rw [K.mul_assoc X (K.mul s1 s2), ← K.mul_assoc (K.mul g1 h1) X,
          K.mul_comm (K.mul g1 h1) X, K.mul_assoc X]
      congr 1
      rw [h4 s1 s2 g2 h2, h4 g1 h1 (K.mul s1 g2) (K.mul s2 h2),
          ← K.mul_assoc g1 s1 g2, ← K.mul_assoc h1 s2 h2]
    exact h7 _ _ _ _ _ _ _
  rw [finSum_congr K (fun a => finSum_congr K (fun b => finSum_congr K (fun c => finSum_congr K (fun d => hterm a b c d))))]
  -- Swap `(r, s)` outside `(a, b, c, d)`
  have hsum4 : ∀ (F : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 4 → Fin 4 → K.Carrier),
      (finSum K.zero K.add 2 fun a => finSum K.zero K.add 2 fun b =>
        finSum K.zero K.add 2 fun c => finSum K.zero K.add 2 fun d =>
          finSum K.zero K.add 4 fun r => finSum K.zero K.add 4 fun s => F a b c d r s) =
      (finSum K.zero K.add 4 fun r => finSum K.zero K.add 4 fun s =>
        finSum K.zero K.add 2 fun a => finSum K.zero K.add 2 fun b =>
          finSum K.zero K.add 2 fun c => finSum K.zero K.add 2 fun d => F a b c d r s) := by
    intro F
    have h1 : ∀ a b c, (finSum K.zero K.add 2 fun d => finSum K.zero K.add 4 fun r => finSum K.zero K.add 4 fun s => F a b c d r s) =
        (finSum K.zero K.add 4 fun r => finSum K.zero K.add 4 fun s => finSum K.zero K.add 2 fun d => F a b c d r s) := by
      intro a b c; rw [finSum_comm]; exact finSum_congr K (fun r => finSum_comm K 2 4 _)
    have h2 : ∀ a b, (finSum K.zero K.add 2 fun c => finSum K.zero K.add 4 fun r => finSum K.zero K.add 4 fun s => finSum K.zero K.add 2 fun d => F a b c d r s) =
        (finSum K.zero K.add 4 fun r => finSum K.zero K.add 4 fun s => finSum K.zero K.add 2 fun c => finSum K.zero K.add 2 fun d => F a b c d r s) := by
      intro a b; rw [finSum_comm]; exact finSum_congr K (fun r => finSum_comm K 2 4 _)
    have h3 : ∀ a, (finSum K.zero K.add 2 fun b => finSum K.zero K.add 4 fun r => finSum K.zero K.add 4 fun s => finSum K.zero K.add 2 fun c => finSum K.zero K.add 2 fun d => F a b c d r s) =
        (finSum K.zero K.add 4 fun r => finSum K.zero K.add 4 fun s => finSum K.zero K.add 2 fun b => finSum K.zero K.add 2 fun c => finSum K.zero K.add 2 fun d => F a b c d r s) := by
      intro a; rw [finSum_comm]; exact finSum_congr K (fun r => finSum_comm K 2 4 _)
    rw [finSum_congr K (fun a => finSum_congr K (fun b => finSum_congr K (fun c => h1 a b c)))]
    rw [finSum_congr K (fun a => finSum_congr K (fun b => h2 a b))]
    rw [finSum_congr K (fun a => h3 a)]
    rw [finSum_comm]; exact finSum_congr K (fun r => finSum_comm K 2 4 _)
  rw [hsum4]
  -- Evaluate the inner `(a, b, c, d)` sum as `x (pidx r s) * (g σ_r g⁻¹)_{i,k} * (h σ_s h⁻¹)_{j,l}`
  have hinner : ∀ r s : Fin 4,
      (finSum K.zero K.add 2 fun a => finSum K.zero K.add 2 fun b =>
        finSum K.zero K.add 2 fun c => finSum K.zero K.add 2 fun d =>
          K.mul (x (pidx r s))
            (K.mul (K.mul (K.mul (g.mat i a) (pauliMat K im r a c)) (g.inv c k))
                   (K.mul (K.mul (h.mat j b) (pauliMat K im s b d)) (h.inv d l)))) =
      finSum K.zero K.add 4 fun p => finSum K.zero K.add 4 fun q =>
        K.mul (K.mul (K.mul (Ad4 K im g p r) (Ad4 K im h q s)) (x (pidx r s)))
          (K.mul (pauliMat K im p i k) (pauliMat K im q j l)) := by
    intro r s
    have hfac : (finSum K.zero K.add 2 fun a => finSum K.zero K.add 2 fun b =>
        finSum K.zero K.add 2 fun c => finSum K.zero K.add 2 fun d =>
          K.mul (x (pidx r s))
            (K.mul (K.mul (K.mul (g.mat i a) (pauliMat K im r a c)) (g.inv c k))
                   (K.mul (K.mul (h.mat j b) (pauliMat K im s b d)) (h.inv d l)))) =
        K.mul (x (pidx r s))
          (K.mul (mat2Mul K (mat2Mul K g.mat (pauliMat K im r)) g.inv i k)
                 (mat2Mul K (mat2Mul K h.mat (pauliMat K im s)) h.inv j l)) := by
      have hp1 : ∀ a b c,
          (finSum K.zero K.add 2 fun d =>
            K.mul (x (pidx r s))
              (K.mul (K.mul (K.mul (g.mat i a) (pauliMat K im r a c)) (g.inv c k))
                     (K.mul (K.mul (h.mat j b) (pauliMat K im s b d)) (h.inv d l)))) =
          K.mul (K.mul (x (pidx r s)) (K.mul (K.mul (g.mat i a) (pauliMat K im r a c)) (g.inv c k)))
            (finSum K.zero K.add 2 fun d => K.mul (K.mul (h.mat j b) (pauliMat K im s b d)) (h.inv d l)) := by
        intro a b c; rw [← finSum_smul]; exact finSum_congr K (fun d => (K.mul_assoc _ _ _).symm)
      rw [finSum_congr K (fun a => finSum_congr K (fun b => finSum_congr K (fun c => hp1 a b c)))]
      have hp2 : ∀ a b,
          (finSum K.zero K.add 2 fun c =>
            K.mul (K.mul (x (pidx r s)) (K.mul (K.mul (g.mat i a) (pauliMat K im r a c)) (g.inv c k)))
              (finSum K.zero K.add 2 fun d => K.mul (K.mul (h.mat j b) (pauliMat K im s b d)) (h.inv d l))) =
          K.mul (finSum K.zero K.add 2 fun c => K.mul (x (pidx r s)) (K.mul (K.mul (g.mat i a) (pauliMat K im r a c)) (g.inv c k)))
            (finSum K.zero K.add 2 fun d => K.mul (K.mul (h.mat j b) (pauliMat K im s b d)) (h.inv d l)) :=
        fun a b => finSum_mul_right K 2 _ _
      rw [finSum_congr K (fun a => finSum_congr K (fun b => hp2 a b))]
      have hconjMat : ∀ (M : Mat2 K) (Mi : Mat2 K) (P : Mat2 K) (u v : Fin 2),
          (finSum K.zero K.add 2 fun a => finSum K.zero K.add 2 fun c =>
            K.mul (K.mul (M u a) (P a c)) (Mi c v)) =
          mat2Mul K (mat2Mul K M P) Mi u v := by
        intro M Mi P u v; unfold mat2Mul
        rw [finSum_comm]
        exact finSum_congr K (fun c => finSum_mul_right K 2 _ _)
      have hp3 : ∀ a,
          (finSum K.zero K.add 2 fun b =>
            K.mul (finSum K.zero K.add 2 fun c => K.mul (x (pidx r s)) (K.mul (K.mul (g.mat i a) (pauliMat K im r a c)) (g.inv c k)))
              (finSum K.zero K.add 2 fun d => K.mul (K.mul (h.mat j b) (pauliMat K im s b d)) (h.inv d l))) =
          K.mul (finSum K.zero K.add 2 fun c => K.mul (x (pidx r s)) (K.mul (K.mul (g.mat i a) (pauliMat K im r a c)) (g.inv c k)))
            (mat2Mul K (mat2Mul K h.mat (pauliMat K im s)) h.inv j l) := by
        intro a; rw [finSum_smul, hconjMat]
      rw [finSum_congr K hp3, finSum_mul_right]
      rw [finSum_congr K (fun a => finSum_smul K 2 _ _), finSum_smul, hconjMat, K.mul_assoc]
    rw [hfac, ← ad4_conj_pauli K im him g r i k, ← ad4_conj_pauli K im him h s j l]
    rw [← finSum_mul_right, ← finSum_smul]
    apply finSum_congr K; intro p
    rw [← finSum_smul, ← finSum_smul]
    apply finSum_congr K; intro q
    have h5 : ∀ X a1 a2 p1 p2 : K.Carrier,
        K.mul X (K.mul (K.mul a1 p1) (K.mul a2 p2)) =
          K.mul (K.mul (K.mul a1 a2) X) (K.mul p1 p2) := by
      intro X a1 a2 p1 p2
      have h4 : ∀ u1 u2 v1 v2 : K.Carrier, K.mul (K.mul u1 u2) (K.mul v1 v2) = K.mul (K.mul u1 v1) (K.mul u2 v2) := by
        intro u1 u2 v1 v2
        rw [K.mul_assoc u1 u2, ← K.mul_assoc u2 v1 v2, K.mul_comm u2 v1, K.mul_assoc v1 u2 v2, ← K.mul_assoc u1 v1]
      rw [h4 a1 p1 a2 p2, ← K.mul_assoc X, K.mul_comm X (K.mul a1 a2)]
    exact h5 _ _ _ _ _
  rw [finSum_congr K (fun r => finSum_congr K (fun s => hinner r s))]
  -- Swap `(r, s)` and `(p, q)` sums
  have hswap4 : ∀ (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → K.Carrier),
      (finSum K.zero K.add 4 fun r => finSum K.zero K.add 4 fun s =>
        finSum K.zero K.add 4 fun p => finSum K.zero K.add 4 fun q => F r s p q) =
      (finSum K.zero K.add 4 fun p => finSum K.zero K.add 4 fun q =>
        finSum K.zero K.add 4 fun r => finSum K.zero K.add 4 fun s => F r s p q) := by
    intro F
    have h1 : ∀ r, (finSum K.zero K.add 4 fun s => finSum K.zero K.add 4 fun p => finSum K.zero K.add 4 fun q => F r s p q) =
        (finSum K.zero K.add 4 fun p => finSum K.zero K.add 4 fun q => finSum K.zero K.add 4 fun s => F r s p q) := by
      intro r; rw [finSum_comm]; exact finSum_congr K (fun p => finSum_comm K 4 4 _)
    rw [finSum_congr K h1, finSum_comm]
    exact finSum_congr K (fun p => finSum_comm K 4 4 _)
  rw [hswap4]
  unfold pauliToEnd
  change finSum K.zero K.add 4 (fun p => finSum K.zero K.add 4 fun q =>
      finSum K.zero K.add 4 fun r => finSum K.zero K.add 4 fun s =>
        K.mul (K.mul (K.mul (Ad4 K im g p r) (Ad4 K im h q s)) (x (pidx r s)))
          (K.mul (pauliMat K im p i k) (pauliMat K im q j l))) =
    finSum K.zero K.add 4 (fun p => finSum K.zero K.add 4 fun q =>
      K.mul (pauliAction4 K im g h x (pidx p q)) (K.mul (pauliMat K im p i k) (pauliMat K im q j l)))
  apply finSum_congr K; intro p
  apply finSum_congr K; intro q
  have hc := pidx_coords p q
  have hpa : pauliAction4 K im g h x (pidx p q) =
      finSum K.zero K.add 4 fun r => finSum K.zero K.add 4 fun s =>
        K.mul (K.mul (Ad4 K im g p r) (Ad4 K im h q s)) (x (pidx r s)) := by
    unfold pauliAction4
    have hp' : (⟨(pidx p q).val / 4, by omega⟩ : Fin 4) = p := Fin.ext hc.1
    have hq' : (⟨(pidx p q).val % 4, by omega⟩ : Fin 4) = q := Fin.ext hc.2
    simp only [hp', hq']
  rw [hpa, ← finSum_mul_right]
  apply finSum_congr K; intro r
  rw [← finSum_mul_right]

/-- Coordinate variable polynomial `X_j ∈ MvPoly K n`. -/
private def MvPoly.X (K : AlgClosedCharZeroField) (n : Nat) (j : Fin n) : MvPoly K n where
  coeff := fun e => if ∀ i, e i = if i = j then 1 else 0 then K.one else K.zero
  hasDegBound := ⟨1, fun e he => by
    by_cases hEq : ∀ i, e i = if i = j then 1 else 0
    · exfalso
      have hsn : ∀ {r : Nat} (k0 : Fin r) (f : Fin r → Nat), (∀ i, i ≠ k0 → f i = 0) →
          finSum 0 (· + ·) r f = f k0 := by
        intro r; induction r with
        | zero => intro k0; exact Fin.elim0 k0
        | succ r ihr =>
          intro k0 f hf; simp only [finSum]
          by_cases hlast : k0 = Fin.last r
          · subst hlast
            have h0 : ∀ {s : Nat} (g : Fin s → Nat), (∀ i, g i = 0) → finSum 0 (· + ·) s g = 0 := by
              intro s; induction s with
              | zero => intro _ _; rfl
              | succ s ihs => intro g hg; simp only [finSum, ihs _ (fun i => hg i.castSucc), hg (Fin.last s)]
            rw [h0 _ (fun i => hf i.castSucc (fin_castSucc_ne_last i))]; exact Nat.zero_add _
          · have hlt : k0.val < r := by
              have := k0.isLt; have hne : k0.val ≠ r := fun hv => hlast (Fin.ext hv); omega
            let k0' : Fin r := ⟨k0.val, hlt⟩
            have hk0' : k0'.castSucc = k0 := Fin.ext rfl
            rw [hf (Fin.last r) (Ne.symm hlast)]; change finSum 0 (· + ·) r _ + 0 = _; rw [Nat.add_zero]
            rw [ihr k0' (fun i => f i.castSucc) (fun i hi => hf i.castSucc (fun h => hi (Fin.castSucc_inj.mp (h.trans hk0'.symm)))), hk0']
      have htd : totalDeg e = 1 := by
        unfold totalDeg
        rw [hsn j e (fun i hi => by rw [hEq i, if_neg hi]), hEq j]; simp only [↓reduceIte]
      omega
    · rw [if_neg hEq]⟩

private theorem MvPoly.eval_X {n : Nat} (j : Fin n) (y : Fin n → K.Carrier) :
    MvPoly.eval (MvPoly.X K n j) y = y j := by
  have h1 : ∀ e, 1 < totalDeg e → (MvPoly.X K n j).coeff e = K.zero := by
    intro e he; unfold MvPoly.X; dsimp only
    by_cases hEq : ∀ i, e i = if i = j then 1 else 0
    · rw [if_pos hEq]
      have htd : totalDeg e = 1 := by
        have hsn : ∀ {r : Nat} (k0 : Fin r) (f : Fin r → Nat), (∀ i, i ≠ k0 → f i = 0) →
            finSum 0 (· + ·) r f = f k0 := by
          intro r; induction r with
          | zero => intro k0; exact Fin.elim0 k0
          | succ r ihr =>
            intro k0 f hf; simp only [finSum]
            by_cases hlast : k0 = Fin.last r
            · subst hlast
              have h0 : ∀ {s : Nat} (g : Fin s → Nat), (∀ i, g i = 0) → finSum 0 (· + ·) s g = 0 := by
                intro s; induction s with
                | zero => intro _ _; rfl
                | succ s ihs => intro g hg; simp only [finSum, ihs _ (fun i => hg i.castSucc), hg (Fin.last s)]
              rw [h0 _ (fun i => hf i.castSucc (fin_castSucc_ne_last i))]; exact Nat.zero_add _
            · have hlt : k0.val < r := by
                have := k0.isLt; have hne : k0.val ≠ r := fun hv => hlast (Fin.ext hv); omega
              let k0' : Fin r := ⟨k0.val, hlt⟩
              have hk0' : k0'.castSucc = k0 := Fin.ext rfl
              rw [hf (Fin.last r) (Ne.symm hlast)]; change finSum 0 (· + ·) r _ + 0 = _; rw [Nat.add_zero]
              rw [ihr k0' (fun i => f i.castSucc) (fun i hi => hf i.castSucc (fun h => hi (Fin.castSucc_inj.mp (h.trans hk0'.symm)))), hk0']
        unfold totalDeg
        rw [hsn j e (fun i hi => by rw [hEq i, if_neg hi]), hEq j]; simp only [↓reduceIte]
      omega
    · rw [if_neg hEq]
  rw [MvPoly.eval_eq_boxSum K (MvPoly.X K n j) y 1 h1]
  let ej : Fin n → Nat := fun i => if i = j then 1 else 0
  have hej : ∀ i, ej i ≤ 1 := fun i => by dsimp only [ej]; split <;> omega
  have hbox : ∀ {m : Nat} (D : Nat) (e0 : Fin m → Nat) (he0 : ∀ i, e0 i ≤ D) (f : (Fin m → Nat) → K.Carrier),
      (∀ e, (∀ i, e i ≤ D) → e ≠ e0 → f e = K.zero) → boxSum K.zero K.add m D f = f e0 := by
    intro m; induction m with
    | zero =>
      intro D e0 _ f _; simp only [boxSum]
      congr 1; funext i; exact Fin.elim0 i
    | succ m ihm =>
      intro D e0 he0 f hf; simp only [boxSum]
      let k0 : Fin (D + 1) := ⟨e0 0, Nat.lt_succ_of_le (he0 0)⟩
      rw [finSum_single K k0 _ (fun k hk => by
        have hkne : k.val ≠ e0 0 := fun hv => hk (Fin.ext hv)
        exact boxSum_zero K m D _ (fun e' he' => hf (finCons k.val e') (fun i => by
          cases i using Fin.cases with
          | zero => exact Nat.le_of_lt_succ k.isLt
          | succ r => exact he' r) (fun hEq => hkne (congrFun hEq 0))))]
      rw [ihm D (fun r => e0 r.succ) (fun r => he0 r.succ) (fun e' => f (finCons (e0 0) e'))
        (fun e' he' hne => hf (finCons (e0 0) e') (fun i => by
          cases i using Fin.cases with
          | zero => exact he0 0
          | succ r => exact he' r) (fun hEq => hne (funext fun r => congrFun hEq r.succ)))]
      have hfc : finCons (e0 0) (fun r => e0 r.succ) = e0 := by
        funext i; cases i using Fin.cases with | zero => rfl | succ r => rfl
      rw [hfc]
  rw [hbox 1 ej hej _ (fun e _ hne => by
    unfold MvPoly.X; dsimp only
    rw [if_neg (fun h => hne (funext h)), zero_mulK])]
  unfold MvPoly.X; dsimp only [ej]
  rw [if_pos (fun _ => rfl), K.one_mul]
  unfold MvPoly.evalMonomial
  have hprod1 : ∀ {m : Nat} (k0 : Fin m) (g : Fin m → K.Carrier),
      (∀ i, i ≠ k0 → g i = K.one) → finProd K.one K.mul m g = g k0 := by
    intro m; induction m with
    | zero => intro k0; exact Fin.elim0 k0
    | succ m ihm =>
      intro k0 g hg; simp only [finProd]
      by_cases hlast : k0 = Fin.last m
      · subst hlast
        have hpre : finProd K.one K.mul m (fun i => g i.castSucc) = K.one := by
          have : ∀ {r : Nat} (u : Fin r → K.Carrier), (∀ i, u i = K.one) → finProd K.one K.mul r u = K.one := by
            intro r; induction r with
            | zero => intro _ _; rfl
            | succ r ihr => intro u hu; simp only [finProd, ihr _ (fun i => hu i.castSucc), hu (Fin.last r), K.one_mul]
          exact this _ (fun i => hg i.castSucc (fin_castSucc_ne_last i))
        rw [hpre, K.one_mul]
      · have hlt : k0.val < m := by
          have := k0.isLt; have hne : k0.val ≠ m := fun hv => hlast (Fin.ext hv); omega
        let k0' : Fin m := ⟨k0.val, hlt⟩
        have hk0' : k0'.castSucc = k0 := Fin.ext rfl
        rw [hg (Fin.last m) (Ne.symm hlast), mul_oneK]
        rw [ihm k0' (fun i => g i.castSucc) (fun i hi => hg i.castSucc (fun hEq => hi (Fin.castSucc_inj.mp (hEq.trans hk0'.symm)))), hk0']
  rw [hprod1 j _ (fun i hi => by dsimp only [ej]; rw [if_neg hi]; rfl)]
  dsimp only [ej]; rw [if_pos rfl]; simp only [powRing, K.one_mul]

/-- Linear substitution of variables `x_i ↦ ∑_j A_{ij} y_j` into a polynomial. -/
private noncomputable def linSubst {m n : Nat} (A : Fin m → Fin n → K.Carrier)
    (P : MvPoly K m) : MvPoly K n :=
  MvPoly.evalSubst P (fun i =>
    finSum (MvPoly.zero K n) MvPoly.add n (fun j => MvPoly.smul (A i j) (MvPoly.X K n j)))

private theorem MvPoly.eval_linSubst {m n : Nat} (A : Fin m → Fin n → K.Carrier)
    (P : MvPoly K m) (y : Fin n → K.Carrier) :
    MvPoly.eval (linSubst K A P) y =
      MvPoly.eval P (fun i => finSum K.zero K.add n (fun j => K.mul (A i j) (y j))) := by
  unfold linSubst
  rw [MvPoly.eval_evalSubst]
  congr 1; funext i
  have hlin : ∀ (L : Nat) (F : Fin L → MvPoly K n),
      MvPoly.eval (finSum (MvPoly.zero K n) MvPoly.add L F) y =
        finSum K.zero K.add L (fun j => MvPoly.eval (F j) y) := by
    intro L; induction L with
    | zero => intro _; exact MvPoly.eval_zero K y
    | succ L ihL => intro F; simp only [finSum, MvPoly.eval_add, ihL]
  rw [hlin]
  exact finSum_congr K (fun j => by rw [MvPoly.eval_smul, MvPoly.eval_X])

/-- Matrix of `pauliToEnd` as a `16 × 16` linear map. -/
private def pauliToEndMat (im : K.Carrier) (idx1 idx2 : Fin 16) : K.Carrier :=
  let i : Fin 2 := ⟨idx1.val / 8, by omega⟩
  let j : Fin 2 := ⟨(idx1.val / 4) % 2, by omega⟩
  let k : Fin 2 := ⟨(idx1.val / 2) % 2, by omega⟩
  let l : Fin 2 := ⟨idx1.val % 2, by omega⟩
  let p : Fin 4 := ⟨idx2.val / 4, by omega⟩
  let q : Fin 4 := ⟨idx2.val % 4, by omega⟩
  K.mul (pauliMat K im p i k) (pauliMat K im q j l)

/-- Matrix of `endToPauli` as a `16 × 16` linear map. -/
private def endToPauliMat (im : K.Carrier) (idx1 idx2 : Fin 16) : K.Carrier :=
  let p : Fin 4 := ⟨idx1.val / 4, by omega⟩
  let q : Fin 4 := ⟨idx1.val % 4, by omega⟩
  let i : Fin 2 := ⟨idx2.val / 8, by omega⟩
  let j : Fin 2 := ⟨(idx2.val / 4) % 2, by omega⟩
  let k : Fin 2 := ⟨(idx2.val / 2) % 2, by omega⟩
  let l : Fin 2 := ⟨idx2.val % 2, by omega⟩
  K.mul (K.mul (halfK K) (halfK K)) (K.mul (pauliMat K im p k i) (pauliMat K im q l j))

private theorem finSum16_eq_4x4 (f : Fin 16 → K.Carrier) :
    finSum K.zero K.add 16 f =
      finSum K.zero K.add 4 fun p => finSum K.zero K.add 4 fun q => f (pidx p q) := by
  have h16 : ∀ (F : Fin 16 → K.Carrier),
      finSum K.zero K.add 16 F =
        K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add
          (F 0) (F 1)) (F 2)) (F 3)) (F 4)) (F 5)) (F 6)) (F 7)) (F 8)) (F 9)) (F 10)) (F 11)) (F 12)) (F 13)) (F 14)) (F 15) := by
    intro F; simp only [finSum, K.zero_add]; rfl
  rw [h16, finSum4, finSum4, finSum4, finSum4, finSum4]
  simp only [pidx, Fin.val_zero, Fin.val_one, show (2 : Fin 4).val = 2 from rfl,
    show (3 : Fin 4).val = 3 from rfl, K.add_assoc]
  rfl

private theorem finSum16_eq_2x2x2x2 (f : Fin 16 → K.Carrier) :
    finSum K.zero K.add 16 f =
      finSum K.zero K.add 2 fun i => finSum K.zero K.add 2 fun j =>
        finSum K.zero K.add 2 fun k => finSum K.zero K.add 2 fun l => f (idx16 i j k l) := by
  have h16 : ∀ (F : Fin 16 → K.Carrier),
      finSum K.zero K.add 16 F =
        K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add
          (F 0) (F 1)) (F 2)) (F 3)) (F 4)) (F 5)) (F 6)) (F 7)) (F 8)) (F 9)) (F 10)) (F 11)) (F 12)) (F 13)) (F 14)) (F 15) := by
    intro F; simp only [finSum, K.zero_add]; rfl
  rw [h16]
  simp only [finSum2, idx16, Fin.val_zero, Fin.val_one, K.add_assoc]
  rfl

private theorem toPauliPoly_eval (im : K.Carrier) (f : MvPoly K 16) (x : Fin 16 → K.Carrier) :
    MvPoly.eval (linSubst K (pauliToEndMat K im) f) x = MvPoly.eval f (pauliToEnd K im x) := by
  rw [MvPoly.eval_linSubst]
  congr 1; funext idx1
  rw [finSum16_eq_4x4]
  unfold pauliToEnd
  apply finSum_congr K; intro p
  apply finSum_congr K; intro q
  have hc := pidx_coords p q
  unfold pauliToEndMat
  have hp' : (⟨(pidx p q).val / 4, by omega⟩ : Fin 4) = p := Fin.ext hc.1
  have hq' : (⟨(pidx p q).val % 4, by omega⟩ : Fin 4) = q := Fin.ext hc.2
  simp only [hp', hq']
  exact K.mul_comm _ _

private theorem fromPauliPoly_eval (im : K.Carrier) (f : MvPoly K 16) (A : Fin 16 → K.Carrier) :
    MvPoly.eval (linSubst K (endToPauliMat K im) f) A = MvPoly.eval f (endToPauli K im A) := by
  rw [MvPoly.eval_linSubst]
  congr 1; funext idx1
  rw [finSum16_eq_2x2x2x2]
  unfold endToPauli
  rw [← finSum_smul]
  apply finSum_congr K; intro i
  rw [← finSum_smul]
  apply finSum_congr K; intro j
  rw [← finSum_smul]
  apply finSum_congr K; intro k
  rw [← finSum_smul]
  apply finSum_congr K; intro l
  have hc := idx16_coords i j k l
  unfold endToPauliMat
  have hi' : (⟨(idx16 i j k l).val / 8, by omega⟩ : Fin 2) = i := Fin.ext hc.1
  have hj' : (⟨((idx16 i j k l).val / 4) % 2, by omega⟩ : Fin 2) = j := Fin.ext hc.2.1
  have hk' : (⟨((idx16 i j k l).val / 2) % 2, by omega⟩ : Fin 2) = k := Fin.ext hc.2.2.1
  have hl' : (⟨(idx16 i j k l).val % 2, by omega⟩ : Fin 2) = l := Fin.ext hc.2.2.2
  simp only [hi', hj', hk', hl']
  rw [K.mul_assoc (K.mul (halfK K) (halfK K)), K.mul_comm _ (A (idx16 i j k l))]

/-- Invariant polynomials in Pauli coordinates. -/
private def PauliInv (im : K.Carrier) (f : MvPoly K 16) : Prop :=
  ∀ (g h : GL2 K) (x : Fin 16 → K.Carrier),
    MvPoly.eval f (pauliAction4 K im g h x) = MvPoly.eval f x

/-- Polynomial-algebra property transported to Pauli invariants. -/
private def IsPauliPolyAlg (im : K.Carrier) : Prop :=
  ∃ (I : Type) (gen : I → { f : MvPoly K 16 // PauliInv K im f }),
    (∀ f : { f : MvPoly K 16 // PauliInv K im f },
      ∃ (m : Nat) (idx : Fin m → I) (P : MvPoly K m),
        f.val = MvPoly.evalSubst P (fun j => (gen (idx j)).val)) ∧
    (∀ (m : Nat) (idx : Fin m → I),
      Function.Injective idx →
      ∀ P : MvPoly K m,
        MvPoly.evalSubst P (fun j => (gen (idx j)).val) = MvPoly.zero K 16 →
        P = MvPoly.zero K m)

private theorem isPolyAlg_imp_pauli (im : K.Carrier) (him : K.mul im im = K.neg K.one) :
    IsPolynomialAlgebra K → IsPauliPolyAlg K im := by
  rintro ⟨I, gen, hgen, hind⟩
  let toP : MvPoly K 16 → MvPoly K 16 := linSubst K (pauliToEndMat K im)
  let fromP : MvPoly K 16 → MvPoly K 16 := linSubst K (endToPauliMat K im)
  have htoP_inv : ∀ f, IsInvariant K f → PauliInv K im (toP f) := by
    intro f hf g h x
    rw [toPauliPoly_eval, ← conjAction_pauliToEnd K im him, hf, toPauliPoly_eval]
  have hfromP_inv : ∀ f, PauliInv K im f → IsInvariant K (fromP f) := by
    intro f hf g h A
    rw [fromPauliPoly_eval, fromPauliPoly_eval]
    have hc : endToPauli K im (conjAction K g h A) = pauliAction4 K im g h (endToPauli K im A) := by
      have h1 := congrArg (conjAction K g h) (pauliToEnd_endToPauli K im him A).symm
      rw [h1, conjAction_pauliToEnd K im him, endToPauli_pauliToEnd K im him]
    rw [hc, hf]
  refine ⟨I, fun i => ⟨toP (gen i).val, htoP_inv _ (gen i).property⟩, ?_, ?_⟩
  · intro f
    obtain ⟨m, idx, P, hP⟩ := hgen ⟨fromP f.val, hfromP_inv f.val f.property⟩
    refine ⟨m, idx, P, ?_⟩
    apply MvPoly.eq_of_eval_eq K; intro x
    have h1 := congrArg (fun q => MvPoly.eval q (pauliToEnd K im x)) hP
    dsimp only at h1
    rw [fromPauliPoly_eval, endToPauli_pauliToEnd K im him, MvPoly.eval_evalSubst] at h1
    rw [MvPoly.eval_evalSubst]
    refine h1.trans ?_
    congr 1; funext j; exact (toPauliPoly_eval K im (gen (idx j)).val x).symm
  · intro m idx hinj P hP0
    apply hind m idx hinj P
    apply MvPoly.eq_of_eval_eq K; intro A
    rw [MvPoly.eval_zero, MvPoly.eval_evalSubst]
    have h1 := congrArg (fun q => MvPoly.eval q (endToPauli K im A)) hP0
    rw [MvPoly.eval_zero, MvPoly.eval_evalSubst] at h1
    refine (Eq.trans ?_ h1)
    congr 1; funext j
    rw [toPauliPoly_eval, pauliToEnd_endToPauli K im him]

end PauliSection

/-! ### 3a. Box pigeonhole: no 11 algebraically independent polynomials in `MvPoly K 10` -/

section UpperBoundA

variable (K : AlgClosedCharZeroField)

private theorem degBound_mul {n : Nat} (p q : MvPoly K n) (Dp Dq : Nat)
    (hp : ∀ e, Dp < totalDeg e → p.coeff e = K.zero)
    (hq : ∀ e, Dq < totalDeg e → q.coeff e = K.zero) :
    ∀ e, Dp + Dq < totalDeg e → (MvPoly.mul p q).coeff e = K.zero := by
  intro e he
  simp only [MvPoly.mul]
  have hsub0 : ∀ {m : Nat} (ev : Fin m → Nat) (u : (Fin m → Nat) → K.Carrier),
      (∀ e1, (∀ i, e1 i ≤ ev i) → u e1 = K.zero) → subBoxSum K.zero K.add ev u = K.zero := by
    intro m; induction m with
    | zero => intro _ u hu; exact hu _ (fun i => Fin.elim0 i)
    | succ m ihm =>
      intro ev u hu; simp only [subBoxSum]
      exact finSum_zero K _ _ (fun k => ihm _ _ (fun e1 he1 => hu _ (fun i => by
        cases i using Fin.cases with
        | zero => exact Nat.le_of_lt_succ k.isLt
        | succ j => exact he1 j)))
  have hsplit : ∀ {m : Nat} (ev e1 : Fin m → Nat), (∀ i, e1 i ≤ ev i) →
      totalDeg e1 + totalDeg (fun i => ev i - e1 i) = totalDeg ev := by
    intro m; induction m with
    | zero => intro _ _ _; rfl
    | succ m ihm =>
      intro ev e1 hle; simp only [totalDeg, finSum]
      have hp' := ihm (fun i => ev i.castSucc) (fun i => e1 i.castSucc) (fun i => hle i.castSucc)
      simp only [totalDeg] at hp'; have := hle (Fin.last m); omega
  apply hsub0; intro e1 hle
  have := hsplit e e1 hle
  by_cases h1 : Dp < totalDeg e1
  · rw [hp e1 h1, zero_mulK]
  · rw [hq _ (by omega), mul_zeroK]

private theorem degBound_powRing {n : Nat} (p : MvPoly K n) (D k : Nat)
    (hp : ∀ e, D < totalDeg e → p.coeff e = K.zero) :
    ∀ e, k * D < totalDeg e → (powRing (MvPoly.const K n K.one) MvPoly.mul p k).coeff e = K.zero := by
  induction k with
  | zero =>
    intro e he; simp only [powRing, MvPoly.const]
    rw [if_neg (fun h => by omega)]
  | succ k ih =>
    intro e he; simp only [powRing]
    exact degBound_mul K _ _ (k * D) D ih hp e (by rw [Nat.succ_mul] at he; exact he)

/-- Base-`B` encoding of `e : Fin r → Nat` (`B ≥ 1`, `∀ i, e i < B`). -/
private def baseEnc (B : Nat) : (r : Nat) → (Fin r → Nat) → Nat
  | 0, _ => 0
  | r + 1, e => e 0 + B * baseEnc B r (fun i => e i.succ)

/-- Base-`B` decoding of `x : Nat` into `Fin r → Nat`. -/
private def baseDec (B : Nat) : (r : Nat) → Nat → (Fin r → Nat)
  | 0, _ => fun i => Fin.elim0 i
  | r + 1, x => finCons (x % B) (baseDec B r (x / B))

private theorem baseEnc_lt (B : Nat) (_hB : 0 < B) : ∀ (r : Nat) (e : Fin r → Nat),
    (∀ i, e i < B) → baseEnc B r e < B ^ r := by
  intro r; induction r with
  | zero => intro _ _; simp only [baseEnc, Nat.pow_zero]; omega
  | succ r ihr =>
    intro e he; simp only [baseEnc]
    have hrec := ihr (fun i => e i.succ) (fun i => he i.succ)
    have h0 := he 0
    have hmul : B * baseEnc B r (fun i => e i.succ) + B ≤ B * (B ^ r) := by
      have : baseEnc B r (fun i => e i.succ) + 1 ≤ B ^ r := hrec
      calc B * baseEnc B r (fun i => e i.succ) + B
          = B * (baseEnc B r (fun i => e i.succ) + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ B * (B ^ r) := Nat.mul_le_mul_left B this
    have hpow : B ^ (r + 1) = B * B ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
    omega

private theorem baseDec_lt (B : Nat) (hB : 0 < B) : ∀ (r x : Nat) (i : Fin r),
    baseDec B r x i < B := by
  intro r; induction r with
  | zero => intro _ i; exact Fin.elim0 i
  | succ r ihr =>
    intro x i; simp only [baseDec]
    cases i using Fin.cases with
    | zero => exact Nat.mod_lt x hB
    | succ j => exact ihr (x / B) j

private theorem baseDec_baseEnc (B : Nat) (hB : 0 < B) : ∀ (r : Nat) (e : Fin r → Nat),
    (∀ i, e i < B) → baseDec B r (baseEnc B r e) = e := by
  intro r; induction r with
  | zero => intro e _; funext i; exact Fin.elim0 i
  | succ r ihr =>
    intro e he; simp only [baseEnc, baseDec]
    have h0 := he 0
    have hmod : (e 0 + B * baseEnc B r (fun i => e i.succ)) % B = e 0 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    have hdiv : (e 0 + B * baseEnc B r (fun i => e i.succ)) / B = baseEnc B r (fun i => e i.succ) := by
      rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt h0, Nat.zero_add]
    rw [hmod, hdiv, ihr (fun i => e i.succ) (fun i => he i.succ)]
    funext i; cases i using Fin.cases with | zero => rfl | succ j => rfl

private theorem baseEnc_baseDec (B : Nat) (_hB : 0 < B) : ∀ (r x : Nat),
    x < B ^ r → baseEnc B r (baseDec B r x) = x := by
  intro r; induction r with
  | zero => intro x hx; simp only [Nat.pow_zero] at hx; simp only [baseEnc]; omega
  | succ r ihr =>
    intro x hx; simp only [baseDec, baseEnc]
    have hpow : B ^ (r + 1) = B * B ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow] at hx
    have hdiv : x / B < B ^ r := Nat.div_lt_of_lt_mul hx
    have hfc0 : finCons (x % B) (baseDec B r (x / B)) 0 = x % B := rfl
    have hfcs : (fun i : Fin r => finCons (x % B) (baseDec B r (x / B)) i.succ) = baseDec B r (x / B) := rfl
    rw [hfc0, hfcs, ihr (x / B) hdiv, Nat.add_comm, Nat.div_add_mod]

private theorem boxSum_eq_baseSum {r B : Nat} (hB : 0 < B) (F : (Fin r → Nat) → K.Carrier) :
    boxSum K.zero K.add r (B - 1) F =
      finSum K.zero K.add (B ^ r) (fun a => F (baseDec B r a.val)) := by
  -- Prove by induction on r: ∑_{e_0 < B} ∑_{e' < B} F(e_0 :: e') = ∑_{a < B^{r+1}} F(baseDec a)
  induction r with
  | zero =>
    simp only [boxSum, Nat.pow_zero, finSum, K.zero_add]
    congr 1; funext i; exact Fin.elim0 i
  | succ r ihr =>
    simp only [boxSum]
    have hB1 : B - 1 + 1 = B := by omega
    -- Match finSum (B - 1 + 1) with finSum B
    have hEqLen : ∀ (a b : Nat) (hab : a = b) (g1 : Fin a → K.Carrier) (g2 : Fin b → K.Carrier),
        (∀ i : Fin a, g1 i = g2 ⟨i.val, by omega⟩) → finSum K.zero K.add a g1 = finSum K.zero K.add b g2 := by
      intro a b hab; subst hab; intro _ _ h; exact finSum_congr K h
    rw [hEqLen (B - 1 + 1) B hB1 _ (fun k => boxSum K.zero K.add r (B - 1) (fun e' => F (finCons k.val e'))) (fun _ => rfl)]
    rw [finSum_congr K (fun k => ihr (fun e' => F (finCons k.val e')))]
    -- Now prove: ∑_{k < B} ∑_{q < B^r} F(k :: baseDec q) = ∑_{a < B^{r+1}} F(baseDec a)
    -- Swap sums to ∑_{q < B^r} ∑_{k < B} F(baseDec (k + B*q)) and glue blocks of size B!
    rw [finSum_comm]
    have hglue : ∀ (Q : Nat) (G : Nat → K.Carrier),
        finSum K.zero K.add Q (fun q => finSum K.zero K.add B (fun k => G (k.val + B * q.val))) =
          finSum K.zero K.add (Q * B) (fun a => G a.val) := by
      intro Q; induction Q with
      | zero => intro G; have h0 : 0 * B = 0 := Nat.zero_mul B; exact (hEqLen (0 * B) 0 h0 _ (fun a => G a.val) (fun _ => rfl)).symm
      | succ Q ihQ =>
        intro G
        have hstep : (Q + 1) * B = Q * B + B := by rw [Nat.add_mul, Nat.one_mul]
        rw [hEqLen ((Q + 1) * B) (Q * B + B) hstep _ (fun a => G a.val) (fun _ => rfl)]
        -- Split finSum (Q * B + B) into finSum (Q * B) + finSum B
        have hsplit : ∀ (m n : Nat) (H : Nat → K.Carrier),
            finSum K.zero K.add (m + n) (fun a => H a.val) =
              K.add (finSum K.zero K.add m (fun a => H a.val))
                    (finSum K.zero K.add n (fun k => H (m + k.val))) := by
          intro m n; induction n with
          | zero => intro H; simp only [Nat.add_zero, finSum, add_zeroK]
          | succ n ihn =>
            intro H
            change K.add (finSum K.zero K.add (m + n) (fun a => H a.val)) (H (m + n)) =
              K.add (finSum K.zero K.add m (fun a => H a.val))
                (K.add (finSum K.zero K.add n (fun k => H (m + k.val))) (H (m + n)))
            rw [ihn H, K.add_assoc]
        rw [hsplit (Q * B) B G, ← ihQ G]
        change K.add (finSum K.zero K.add Q (fun q => finSum K.zero K.add B (fun k => G (k.val + B * q.val))))
          (finSum K.zero K.add B (fun k => G (k.val + B * Q))) = _
        congr 1; apply finSum_congr K; intro k
        congr 1; rw [Nat.mul_comm B Q, Nat.add_comm]
    have hpow : B ^ (r + 1) = (B ^ r) * B := Nat.pow_succ B r
    rw [hEqLen (B ^ (r + 1)) ((B ^ r) * B) hpow _ (fun a => F (baseDec B (r + 1) a.val)) (fun _ => rfl)]
    rw [← hglue (B ^ r) (fun a => F (baseDec B (r + 1) a))]
    apply finSum_congr K; intro q
    apply finSum_congr K; intro k
    congr 1
    simp only [baseDec]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.isLt,
        Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt k.isLt, Nat.zero_add]

private theorem boxSum_extend (m D1 D2 : Nat) (hle : D1 ≤ D2) (F : (Fin m → Nat) → K.Carrier)
    (h0 : ∀ e, (∃ j, D1 < e j) → F e = K.zero) :
    boxSum K.zero K.add m D1 F = boxSum K.zero K.add m D2 F := by
  induction m generalizing D1 D2 with
  | zero => rfl
  | succ m ihm =>
    simp only [boxSum]
    have hfin : ∀ (a b : Nat) (hab : a ≤ b) (g : Nat → K.Carrier),
        (∀ k, a ≤ k → g k = K.zero) →
        finSum K.zero K.add a (fun k => g k.val) = finSum K.zero K.add b (fun k => g k.val) := by
      intro a b hab g hg
      induction b with
      | zero => have ha : a = 0 := (by omega); subst ha; rfl
      | succ b ihb =>
        by_cases h : a ≤ b
        · simp only [finSum, Fin.val_castSucc, Fin.val_last]; rw [← ihb h, hg b h, add_zeroK]
        · have ha : a = b + 1 := (by omega); subst ha; rfl
    rw [← hfin (D1 + 1) (D2 + 1) (by omega)
      (fun k => boxSum K.zero K.add m D2 (fun e => F (finCons k e)))
      (fun k hk => boxSum_zero K m D2 _ (fun e _ => h0 (finCons k e) ⟨0, by change D1 < k; omega⟩))]
    apply finSum_congr K; intro k
    exact ihm D1 D2 hle (fun e => F (finCons k.val e))
      (fun e ⟨j, hj⟩ => h0 (finCons k.val e) ⟨j.succ, hj⟩)

/-- Any 11 polynomials in `MvPoly K 10` are algebraically dependent over `K`. -/
private theorem no_11_alg_indep_in_10 (f : Fin 11 → MvPoly K 10) :
    ∃ P : MvPoly K 11, P ≠ MvPoly.zero K 11 ∧ MvPoly.evalSubst P f = MvPoly.zero K 10 := by
  -- Find a uniform degree bound `D` for all `f j` (`j : Fin 11`)
  let degOf : Fin 11 → Nat := fun j => Classical.choose (f j).hasDegBound
  let D : Nat := finSum 0 (· + ·) 11 degOf
  have hD : ∀ (j : Fin 11) (e : Fin 10 → Nat), D < totalDeg e → (f j).coeff e = K.zero := by
    intro j e he
    have hle : degOf j ≤ D := by
      have hge : ∀ {r : Nat} (u : Fin r → Nat) (i : Fin r), u i ≤ finSum 0 (· + ·) r u := by
        intro r; induction r with
        | zero => intro _ i; exact Fin.elim0 i
        | succ r ihr =>
          intro u i; simp only [finSum]
          by_cases hlast : i = Fin.last r
          · subst hlast; exact Nat.le_add_left _ _
          · have hlt : i.val < r := by
              have := i.isLt; have hne : i.val ≠ r := fun hv => hlast (Fin.ext hv); omega
            have h := ihr (fun k => u k.castSucc) ⟨i.val, hlt⟩
            have heq : (⟨i.val, hlt⟩ : Fin r).castSucc = i := Fin.ext rfl
            rw [heq] at h; omega
      exact hge degOf j
    exact Classical.choose_spec (f j).hasDegBound e (Nat.lt_of_le_of_lt hle he)
  -- Box parameters: M = (11*D + 1)^10, m = (M + 1)^11, n = (11*M*D + 1)^10
  let M : Nat := (11 * D + 1) ^ 10
  have hMpos : 1 ≤ M := Nat.one_le_pow 10 (11 * D + 1) (by omega)
  let B11 : Nat := M + 1
  let B10 : Nat := 11 * M * D + 1
  let m : Nat := B11 ^ 11
  let n : Nat := B10 ^ 10
  have hnm : n < m := by
    have h1 : B10 ≤ (11 * D + 1) * M := by
      dsimp only [B10]
      have hcomm : 11 * M * D = (11 * D) * M := by
        rw [Nat.mul_assoc 11 M D, Nat.mul_comm M D, ← Nat.mul_assoc]
      rw [hcomm, Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add_left hMpos _
    have h2 : B10 ^ 10 ≤ ((11 * D + 1) * M) ^ 10 := Nat.pow_le_pow_left h1 10
    have h3 : ((11 * D + 1) * M) ^ 10 = M ^ 11 := by
      have hMdef : (11 * D + 1) ^ 10 = M := rfl
      rw [Nat.mul_pow, hMdef, Nat.mul_comm, ← Nat.pow_succ]
    have h4 : M ^ 11 < B11 ^ 11 := Nat.pow_lt_pow_left (by dsimp only [B11]; omega) (by omega)
    exact Nat.lt_of_le_of_lt (Nat.le_trans h2 (Nat.le_of_eq h3)) h4
  -- Define the `m` monomial products `Q a = ∏_{j < 11} (f j)^(baseDec B11 11 a j)`
  let Q : Fin m → MvPoly K 10 := fun a =>
    finProd (MvPoly.const K 10 K.one) MvPoly.mul 11 fun j =>
      powRing (MvPoly.const K 10 K.one) MvPoly.mul (f j) (baseDec B11 11 a.val j)
  -- Every `Q a` has degree ≤ `11 * M * D`
  have hQdeg : ∀ (a : Fin m) (α : Fin 10 → Nat), 11 * M * D < totalDeg α → (Q a).coeff α = K.zero := by
    intro a
    have hfp : ∀ (r : Nat) (g : Fin r → MvPoly K 10) (B : Nat),
        (∀ j α, B < totalDeg α → (g j).coeff α = K.zero) →
        ∀ α, r * B < totalDeg α → (finProd (MvPoly.const K 10 K.one) MvPoly.mul r g).coeff α = K.zero := by
      intro r; induction r with
      | zero =>
        intro _ _ _ α hα; simp only [finProd, MvPoly.const]
        rw [if_neg (fun h => by omega)]
      | succ r ihr =>
        intro g B hg α hα; simp only [finProd]
        exact degBound_mul K _ _ (r * B) B (ihr (fun j => g j.castSucc) B (fun j => hg j.castSucc))
          (hg (Fin.last r)) α (by rw [Nat.succ_mul] at hα; exact hα)
    have hfac : ∀ (j : Fin 11) (α : Fin 10 → Nat), M * D < totalDeg α →
        (powRing (MvPoly.const K 10 K.one) MvPoly.mul (f j) (baseDec B11 11 a.val j)).coeff α = K.zero := by
      intro j α hα
      have hB11pos : 0 < B11 := Nat.succ_pos M
      have hle : baseDec B11 11 a.val j ≤ M := Nat.le_of_lt_succ (baseDec_lt B11 hB11pos 11 a.val j)
      have hmul : baseDec B11 11 a.val j * D ≤ M * D := Nat.mul_le_mul_right D hle
      exact degBound_powRing K (f j) D (baseDec B11 11 a.val j) (hD j) α (Nat.lt_of_le_of_lt hmul hα)
    intro α hα
    exact hfp 11 _ (M * D) hfac α (by rw [← Nat.mul_assoc]; exact hα)
  -- Apply linear dependence to the `m` coefficient vectors in `K^n`
  obtain ⟨c, ⟨a0, ha0⟩, hlin⟩ := exists_nontrivial_lincomb K n m hnm
    (fun a b => (Q a).coeff (baseDec B10 10 b.val))
  -- Assemble `P : MvPoly K 11` from `c`
  let P : MvPoly K 11 :=
    ⟨fun e => if h : ∀ j, e j < B11 then c ⟨baseEnc B11 11 e, baseEnc_lt B11 (Nat.succ_pos M) 11 e h⟩ else K.zero,
     ⟨11 * M, fun e he => by
       by_cases h : ∀ j, e j < B11
       · exfalso
         have hsum : totalDeg e ≤ 11 * M := by
           have hbd : ∀ {r : Nat} (u : Fin r → Nat), (∀ i, u i ≤ M) → finSum 0 (· + ·) r u ≤ r * M := by
             intro r; induction r with
             | zero => intro _ _; simp only [finSum, Nat.zero_mul]; omega
             | succ r ihr =>
               intro u hu; simp only [finSum]
               have h1 := ihr (fun i => u i.castSucc) (fun i => hu i.castSucc)
               have h2 := hu (Fin.last r)
               rw [Nat.succ_mul]; exact Nat.add_le_add h1 h2
           exact hbd e (fun j => Nat.le_of_lt_succ (h j))
         omega
       · rw [dif_neg h]⟩⟩
  refine ⟨P, ?_, ?_⟩
  · intro hP0
    have hc0 := congrArg (fun r => r.coeff (baseDec B11 11 a0.val)) hP0
    simp only [P, MvPoly.zero] at hc0
    have hlt : ∀ j, baseDec B11 11 a0.val j < B11 := baseDec_lt B11 (Nat.succ_pos M) 11 a0.val
    rw [dif_pos hlt] at hc0
    have hidx : (⟨baseEnc B11 11 (baseDec B11 11 a0.val), baseEnc_lt B11 (Nat.succ_pos M) 11 _ hlt⟩ : Fin m) = a0 :=
      Fin.ext (baseEnc_baseDec B11 (Nat.succ_pos M) 11 a0.val a0.isLt)
    rw [hidx] at hc0
    exact ha0 hc0
  · apply MvPoly.eq_of_eval_eq K; intro x
    rw [MvPoly.eval_zero, MvPoly.eval_evalSubst]
    have hPM : ∀ e, 11 * M < totalDeg e → P.coeff e = K.zero := by
      intro e he; dsimp only [P]
      by_cases h : ∀ j, e j < B11
      · exfalso
        have hbd : ∀ {r : Nat} (u : Fin r → Nat), (∀ i, u i ≤ M) → finSum 0 (· + ·) r u ≤ r * M := by
          intro r; induction r with
          | zero => intro _ _; simp only [finSum, Nat.zero_mul]; omega
          | succ r ihr =>
            intro u hu; simp only [finSum]
            have h1 := ihr (fun i => u i.castSucc) (fun i => hu i.castSucc)
            have h2 := hu (Fin.last r)
            rw [Nat.succ_mul]; exact Nat.add_le_add h1 h2
        have hsum : totalDeg e ≤ 11 * M := hbd e (fun j => Nat.le_of_lt_succ (h j))
        omega
      · rw [dif_neg h]
    -- Show `eval P (fun j => eval (f j) x) = ∑_{a < m} c a * eval (Q a) x`
    have hEvalP : MvPoly.eval P (fun j => MvPoly.eval (f j) x) =
        finSum K.zero K.add m (fun a => K.mul (c a) (MvPoly.eval (Q a) x)) := by
      have hboxM : MvPoly.eval P (fun j => MvPoly.eval (f j) x) =
          boxSum K.zero K.add 11 M (fun e => K.mul (P.coeff e) (MvPoly.evalMonomial K (fun j => MvPoly.eval (f j) x) e)) := by
        rw [MvPoly.eval_eq_boxSum K P _ (11 * M) hPM]
        exact (boxSum_extend K 11 M (11 * M) (Nat.le_mul_of_pos_left M (by omega)) _ (fun e ⟨j, hj⟩ => by
          dsimp only [P]; rw [dif_neg (fun hall => by have := hall j; dsimp only [B11] at this; omega), zero_mulK])).symm
      rw [hboxM]
      have hMeq : B11 - 1 = M := by dsimp only [B11]; omega
      rw [← hMeq, boxSum_eq_baseSum K (Nat.succ_pos M)]
      apply finSum_congr K; intro a
      dsimp only [P]
      have hlt : ∀ j, baseDec B11 11 a.val j < B11 := baseDec_lt B11 (Nat.succ_pos M) 11 a.val
      rw [dif_pos hlt]
      have hidx : (⟨baseEnc B11 11 (baseDec B11 11 a.val), baseEnc_lt B11 (Nat.succ_pos M) 11 _ hlt⟩ : Fin m) = a :=
        Fin.ext (baseEnc_baseDec B11 (Nat.succ_pos M) 11 a.val a.isLt)
      rw [hidx]; congr 1
      dsimp only [Q]
      rw [MvPoly.eval_finProd]
      unfold MvPoly.evalMonomial
      exact finProd_congr K (fun j => (MvPoly.eval_powRing K (f j) (baseDec B11 11 a.val j) x).symm)
    rw [hEvalP]
    -- Expand each `eval (Q a) x` as a `finSum` over `b : Fin n`
    have hEvalQ : ∀ a : Fin m,
        MvPoly.eval (Q a) x =
          finSum K.zero K.add n (fun b => K.mul ((Q a).coeff (baseDec B10 10 b.val)) (MvPoly.evalMonomial K x (baseDec B10 10 b.val))) := by
      intro a
      rw [MvPoly.eval_eq_boxSum K (Q a) x (11 * M * D) (hQdeg a)]
      have hB10eq : B10 - 1 = 11 * M * D := by dsimp only [B10]; omega
      rw [← hB10eq, boxSum_eq_baseSum K (Nat.succ_pos (11 * M * D))]
    rw [finSum_congr K (fun a => congrArg (K.mul (c a)) (hEvalQ a))]
    rw [finSum_congr K (fun a => (finSum_smul K n (c a) _).symm), finSum_comm]
    apply finSum_zero K n; intro b
    rw [finSum_congr K (fun a => (K.mul_assoc (c a) _ _).symm), finSum_mul_right, hlin b, zero_mulK]

end UpperBoundA

/-! ### 3b. Cayley parameterization `gl2_cayley` and 10-variable diagonal slice injectivity -/

section UpperBoundB

variable (K : AlgClosedCharZeroField)

private def dot3 (u v : Fin 3 → K.Carrier) : K.Carrier :=
  finSum K.zero K.add 3 (fun a => K.mul (u a) (v a))

private theorem pauli_anticomm (im : K.Carrier) (him : K.mul im im = K.neg K.one)
    (a b : Fin 3) (i j : Fin 2) :
    K.add (mat2Mul K (pauliMat K im a.succ) (pauliMat K im b.succ) i j)
          (mat2Mul K (pauliMat K im b.succ) (pauliMat K im a.succ) i j) =
      if a = b then K.mul (twoK K) (pauliMat K im 0 i j) else K.zero := by
  unfold mat2Mul; rw [finSum2, finSum2]
  match a, b, i, j with
  | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => simp only [Fin.succ, pauliMat, Fin.val_zero, Fin.val_one, ↓reduceIte, K.one_mul, mul_oneK, mul_zeroK, K.zero_add]
  | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ => simp only [Fin.succ, pauliMat, Fin.val_zero, Fin.val_one, ↓reduceIte, mul_zeroK, zero_mulK, K.zero_add]
  | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ => simp only [Fin.succ, pauliMat, Fin.val_zero, Fin.val_one, ↓reduceIte, mul_zeroK, zero_mulK, K.zero_add]
  | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => simp only [Fin.succ, pauliMat, Fin.val_zero, Fin.val_one, ↓reduceIte, K.one_mul, mul_oneK, mul_zeroK, add_zeroK]
  | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ => simp only [Fin.succ, pauliMat, Fin.val_zero, Fin.val_one, ↓reduceIte, mul_oneK, mul_zeroK, K.zero_add, neg_mulK, him, neg_negK]
  | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ => simp only [Fin.succ, pauliMat, Fin.val_zero, Fin.val_one, ↓reduceIte, mul_zeroK, zero_mulK, K.zero_add]
  | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ => simp only [Fin.succ, pauliMat, Fin.val_zero, Fin.val_one, ↓reduceIte, mul_zeroK, zero_mulK, K.zero_add]
  | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ => simp only [Fin.succ, pauliMat, Fin.val_zero, Fin.val_one, ↓reduceIte, mul_oneK, mul_zeroK, add_zeroK, mul_negK, him, neg_negK]
  | ⟨2, _⟩, ⟨2, _⟩, ⟨0, _⟩, ⟨0, _⟩ => simp only [Fin.succ, pauliMat, Fin.val_zero, Fin.val_one, ↓reduceIte, K.one_mul, mul_oneK, mul_zeroK, add_zeroK]
  | ⟨2, _⟩, ⟨2, _⟩, ⟨0, _⟩, ⟨1, _⟩ => simp only [Fin.succ, pauliMat, Fin.val_zero, Fin.val_one, ↓reduceIte, mul_zeroK, zero_mulK, K.zero_add]
  | ⟨2, _⟩, ⟨2, _⟩, ⟨1, _⟩, ⟨0, _⟩ => simp only [Fin.succ, pauliMat, Fin.val_zero, Fin.val_one, ↓reduceIte, mul_zeroK, zero_mulK, K.zero_add]
  | ⟨2, _⟩, ⟨2, _⟩, ⟨1, _⟩, ⟨1, _⟩ => simp only [Fin.succ, pauliMat, Fin.val_zero, Fin.val_one, ↓reduceIte, mul_oneK, mul_zeroK, K.zero_add, mul_negK, neg_negK]
  | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ => rw [if_neg (fun h => by cases h)]; simp only [Fin.succ, pauliMat, Fin.val_zero, Fin.val_one, K.one_mul, mul_oneK, mul_zeroK, K.zero_add, K.add_neg]
  | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ => rw [if_neg (fun h => by cases h)]; simp only [Fin.succ, pauliMat, Fin.val_zero, Fin.val_one, mul_zeroK, zero_mulK, K.zero_add]
  | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ => rw [if_neg (fun h => by cases h)]; simp only [Fin.succ, pauliMat, Fin.val_zero, Fin.val_one, mul_zeroK, zero_mulK, K.zero_add]
  | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ => rw [if_neg (fun h => by cases h)]; simp only [Fin.succ, pauliMat, Fin.val_zero, Fin.val_one, K.one_mul, mul_oneK, mul_zeroK, add_zeroK, neg_addK]
  | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => rw [if_neg (fun h => by cases h)]; simp only [Fin.succ, pauliMat, Fin.val_zero, Fin.val_one, K.one_mul, mul_oneK, mul_zeroK, K.zero_add, neg_addK]
  | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ => rw [if_neg (fun h => by cases h)]; simp only [Fin.succ, pauliMat, Fin.val_zero, Fin.val_one, mul_zeroK, zero_mulK, K.zero_add]
  | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ => rw [if_neg (fun h => by cases h)]; simp only [Fin.succ, pauliMat, Fin.val_zero, Fin.val_one, mul_zeroK, zero_mulK, K.zero_add]
  | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => rw [if_neg (fun h => by cases h)]; simp only [Fin.succ, pauliMat, Fin.val_zero, Fin.val_one, K.one_mul, mul_oneK, mul_zeroK, add_zeroK, K.add_neg]
  | ⟨0, _⟩, ⟨2, _⟩, ⟨0, _⟩, ⟨0, _⟩ => rw [if_neg (fun h => by cases h)]; simp only [Fin.succ, pauliMat, Fin.val_zero, Fin.val_one, mul_zeroK, zero_mulK, K.zero_add]
  | ⟨0, _⟩, ⟨2, _⟩, ⟨0, _⟩, ⟨1, _⟩ => rw [if_neg (fun h => by cases h)]; simp only [Fin.succ, pauliMat, Fin.val_zero, Fin.val_one, K.one_mul, mul_zeroK, K.zero_add, add_zeroK, neg_addK]
  | ⟨0, _⟩, ⟨2, _⟩, ⟨1, _⟩, ⟨0, _⟩ => rw [if_neg (fun h => by cases h)]; simp only [Fin.succ, pauliMat, Fin.val_zero, Fin.val_one, K.one_mul, mul_oneK, mul_zeroK, K.zero_add, add_zeroK, K.add_neg]
  | ⟨0, _⟩, ⟨2, _⟩, ⟨1, _⟩, ⟨1, _⟩ => rw [if_neg (fun h => by cases h)]; simp only [Fin.succ, pauliMat, Fin.val_zero, Fin.val_one, mul_zeroK, zero_mulK, K.zero_add]
  | ⟨2, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => rw [if_neg (fun h => by cases h)]; simp only [Fin.succ, pauliMat, Fin.val_zero, Fin.val_one, mul_zeroK, zero_mulK, K.zero_add]
  | ⟨2, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ => rw [if_neg (fun h => by cases h)]; simp only [Fin.succ, pauliMat, Fin.val_zero, Fin.val_one, K.one_mul, mul_zeroK, K.zero_add, add_zeroK, K.add_neg]
  | ⟨2, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ => rw [if_neg (fun h => by cases h)]; simp only [Fin.succ, pauliMat, Fin.val_zero, Fin.val_one, K.one_mul, mul_oneK, mul_zeroK, K.zero_add, add_zeroK, neg_addK]
  | ⟨2, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => rw [if_neg (fun h => by cases h)]; simp only [Fin.succ, pauliMat, Fin.val_zero, Fin.val_one, mul_zeroK, zero_mulK, K.zero_add]
  | ⟨1, _⟩, ⟨2, _⟩, ⟨0, _⟩, ⟨0, _⟩ => rw [if_neg (fun h => by cases h)]; simp only [Fin.succ, pauliMat, Fin.val_zero, Fin.val_one, mul_zeroK, zero_mulK, K.zero_add]
  | ⟨1, _⟩, ⟨2, _⟩, ⟨0, _⟩, ⟨1, _⟩ => rw [if_neg (fun h => by cases h)]; simp only [Fin.succ, pauliMat, Fin.val_zero, Fin.val_one, K.one_mul, mul_oneK, mul_zeroK, K.zero_add, add_zeroK, mul_negK, neg_negK, K.add_neg]
  | ⟨1, _⟩, ⟨2, _⟩, ⟨1, _⟩, ⟨0, _⟩ => rw [if_neg (fun h => by cases h)]; simp only [Fin.succ, pauliMat, Fin.val_zero, Fin.val_one, K.one_mul, mul_oneK, mul_zeroK, K.zero_add, add_zeroK, neg_mulK, K.add_neg]
  | ⟨1, _⟩, ⟨2, _⟩, ⟨1, _⟩, ⟨1, _⟩ => rw [if_neg (fun h => by cases h)]; simp only [Fin.succ, pauliMat, Fin.val_zero, Fin.val_one, mul_zeroK, zero_mulK, K.zero_add]
  | ⟨2, _⟩, ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ => rw [if_neg (fun h => by cases h)]; simp only [Fin.succ, pauliMat, Fin.val_zero, Fin.val_one, mul_zeroK, zero_mulK, K.zero_add]
  | ⟨2, _⟩, ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ => rw [if_neg (fun h => by cases h)]; simp only [Fin.succ, pauliMat, Fin.val_zero, Fin.val_one, K.one_mul, mul_oneK, mul_zeroK, K.zero_add, add_zeroK, mul_negK, neg_negK, neg_addK]
  | ⟨2, _⟩, ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ => rw [if_neg (fun h => by cases h)]; simp only [Fin.succ, pauliMat, Fin.val_zero, Fin.val_one, K.one_mul, mul_oneK, mul_zeroK, K.zero_add, add_zeroK, neg_mulK, neg_addK]
  | ⟨2, _⟩, ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ => rw [if_neg (fun h => by cases h)]; simp only [Fin.succ, pauliMat, Fin.val_zero, Fin.val_one, mul_zeroK, zero_mulK, K.zero_add]

private theorem tr2_pauli4_symm (im : K.Carrier) (him : K.mul im im = K.neg K.one)
    (r a b c : Fin 3) :
    K.mul (halfK K)
      (K.add (tr2 K (mat2Mul K (pauliMat K im r.succ) (mat2Mul K (mat2Mul K (pauliMat K im a.succ) (pauliMat K im b.succ)) (pauliMat K im c.succ))))
             (tr2 K (mat2Mul K (pauliMat K im r.succ) (mat2Mul K (mat2Mul K (pauliMat K im c.succ) (pauliMat K im b.succ)) (pauliMat K im a.succ))))) =
    K.mul (twoK K)
      (K.add (K.add (if a = b ∧ r = c then K.one else K.zero)
                    (if b = c ∧ r = a then K.one else K.zero))
             (K.neg (if a = c ∧ r = b then K.one else K.zero))) := by
  -- Use `pauli_anticomm` three times:
  -- σ_a σ_b σ_c + σ_c σ_b σ_a = 2 δ_{ab} σ_c + 2 δ_{bc} σ_a - 2 δ_{ac} σ_b
  let S : Fin 3 → Mat2 K := fun k => pauliMat K im k.succ
  have hI_L : ∀ X : Mat2 K, mat2Mul K (pauliMat K im 0) X = X := by
    intro X; funext i j; unfold mat2Mul; rw [finSum2]; match i with
    | ⟨0, _⟩ => simp only [pauliMat, Fin.val_zero, Fin.val_one, K.one_mul, zero_mulK, add_zeroK]; rfl
    | ⟨1, _⟩ => simp only [pauliMat, Fin.val_zero, Fin.val_one, K.one_mul, zero_mulK, K.zero_add]; rfl
  have hI_R : ∀ X : Mat2 K, mat2Mul K X (pauliMat K im 0) = X := by
    intro X; funext i j; unfold mat2Mul; rw [finSum2]; match j with
    | ⟨0, _⟩ => simp only [pauliMat, Fin.val_zero, Fin.val_one, mul_oneK, mul_zeroK, add_zeroK]; rfl
    | ⟨1, _⟩ => simp only [pauliMat, Fin.val_zero, Fin.val_one, mul_oneK, mul_zeroK, K.zero_add]; rfl
  have hAnti : ∀ (u v : Fin 3) (i j : Fin 2),
      mat2Mul K (S u) (S v) i j =
        K.add (if u = v then K.mul (twoK K) (pauliMat K im 0 i j) else K.zero)
              (K.neg (mat2Mul K (S v) (S u) i j)) := by
    intro u v i j
    have h := pauli_anticomm K im him u v i j
    have h1 := congrArg (fun z => K.add z (K.neg (mat2Mul K (S v) (S u) i j))) h
    dsimp only [S] at h1 ⊢
    rw [K.add_assoc, K.add_neg, add_zeroK] at h1
    exact h1
  -- Matrix-level identity: (S a * S b * S c + S c * S b * S a)_{ij} = 2 δ_{ab} S c + 2 δ_{bc} S a - 2 δ_{ac} S b
  have hmatAdd : ∀ (A B C : Mat2 K) (i j : Fin 2),
      mat2Mul K (fun u v => K.add (A u v) (B u v)) C i j =
        K.add (mat2Mul K A C i j) (mat2Mul K B C i j) := by
    intro A B C i j; unfold mat2Mul; rw [← finSum_add]
    exact finSum_congr K (fun k => right_distribK K _ _ _)
  have hmatAddR : ∀ (A B C : Mat2 K) (i j : Fin 2),
      mat2Mul K A (fun u v => K.add (B u v) (C u v)) i j =
        K.add (mat2Mul K A B i j) (mat2Mul K A C i j) := by
    intro A B C i j; unfold mat2Mul; rw [← finSum_add]
    exact finSum_congr K (fun k => K.left_distrib _ _ _)
  have hmatNegL : ∀ (A B : Mat2 K) (i j : Fin 2),
      mat2Mul K (fun u v => K.neg (A u v)) B i j = K.neg (mat2Mul K A B i j) := by
    intro A B i j; unfold mat2Mul; rw [finSum2, finSum2, neg_mulK, neg_mulK, neg_add_distribK]
  have hmatNegR : ∀ (A B : Mat2 K) (i j : Fin 2),
      mat2Mul K A (fun u v => K.neg (B u v)) i j = K.neg (mat2Mul K A B i j) := by
    intro A B i j; unfold mat2Mul; rw [finSum2, finSum2, mul_negK, mul_negK, neg_add_distribK]
  have hmatSmulL : ∀ (c0 : K.Carrier) (A B : Mat2 K) (i j : Fin 2),
      mat2Mul K (fun u v => K.mul c0 (A u v)) B i j = K.mul c0 (mat2Mul K A B i j) := by
    intro c0 A B i j; unfold mat2Mul; rw [finSum2, finSum2, K.left_distrib, K.mul_assoc, K.mul_assoc]
  have hmatSmulR : ∀ (c0 : K.Carrier) (A B : Mat2 K) (i j : Fin 2),
      mat2Mul K A (fun u v => K.mul c0 (B u v)) i j = K.mul c0 (mat2Mul K A B i j) := by
    intro c0 A B i j; unfold mat2Mul; rw [finSum2, finSum2, K.left_distrib,
      ← K.mul_assoc, K.mul_comm _ c0, K.mul_assoc, ← K.mul_assoc (A i 1), K.mul_comm (A i 1) c0, K.mul_assoc]
  have hmatZeroL : ∀ (B : Mat2 K) (i j : Fin 2), mat2Mul K (fun _ _ => K.zero) B i j = K.zero := by
    intro B i j; unfold mat2Mul; rw [finSum2, zero_mulK, zero_mulK, K.zero_add]
  have hmatZeroR : ∀ (A : Mat2 K) (i j : Fin 2), mat2Mul K A (fun _ _ => K.zero) i j = K.zero := by
    intro A i j; unfold mat2Mul; rw [finSum2, mul_zeroK, mul_zeroK, K.zero_add]
  -- Step 1: S a * S b * S c = 2 δ_{ab} S c - S b * (S a * S c)
  have hs1 : ∀ i j : Fin 2,
      mat2Mul K (mat2Mul K (S a) (S b)) (S c) i j =
        K.add (if a = b then K.mul (twoK K) (S c i j) else K.zero)
              (K.neg (mat2Mul K (S b) (mat2Mul K (S a) (S c)) i j)) := by
    intro i j
    have hEq : mat2Mul K (S a) (S b) = fun u v =>
        K.add (if a = b then K.mul (twoK K) (pauliMat K im 0 u v) else K.zero)
              (K.neg (mat2Mul K (S b) (S a) u v)) := funext fun u => funext fun v => hAnti a b u v
    rw [hEq, hmatAdd, hmatNegL, mat2Mul_assoc]
    congr 1
    by_cases hab : a = b
    · simp only [if_pos hab, hmatSmulL, hI_L]
    · simp only [if_neg hab, hmatZeroL]
  -- Step 2: S b * (S a * S c) = 2 δ_{ac} S b - (S b * S c) * S a
  have hs2 : ∀ i j : Fin 2,
      mat2Mul K (S b) (mat2Mul K (S a) (S c)) i j =
        K.add (if a = c then K.mul (twoK K) (S b i j) else K.zero)
              (K.neg (mat2Mul K (mat2Mul K (S b) (S c)) (S a) i j)) := by
    intro i j
    have hEq : mat2Mul K (S a) (S c) = fun u v =>
        K.add (if a = c then K.mul (twoK K) (pauliMat K im 0 u v) else K.zero)
              (K.neg (mat2Mul K (S c) (S a) u v)) := funext fun u => funext fun v => hAnti a c u v
    rw [hEq, hmatAddR, hmatNegR, ← mat2Mul_assoc]
    congr 1
    by_cases hac : a = c
    · simp only [if_pos hac, hmatSmulR, hI_R]
    · simp only [if_neg hac, hmatZeroR]
  -- Step 3: (S b * S c) * S a = 2 δ_{bc} S a - S c * S b * S a
  have hs3 : ∀ i j : Fin 2,
      mat2Mul K (mat2Mul K (S b) (S c)) (S a) i j =
        K.add (if b = c then K.mul (twoK K) (S a i j) else K.zero)
              (K.neg (mat2Mul K (mat2Mul K (S c) (S b)) (S a) i j)) := by
    intro i j
    have hEq : mat2Mul K (S b) (S c) = fun u v =>
        K.add (if b = c then K.mul (twoK K) (pauliMat K im 0 u v) else K.zero)
              (K.neg (mat2Mul K (S c) (S b) u v)) := funext fun u => funext fun v => hAnti b c u v
    rw [hEq, hmatAdd, hmatNegL]
    congr 1
    by_cases hbc : b = c
    · simp only [if_pos hbc, hmatSmulL, hI_L]
    · simp only [if_neg hbc, hmatZeroL]
  -- Combine Steps 1, 2, 3!
  have htriple : ∀ i j : Fin 2,
      K.add (mat2Mul K (mat2Mul K (S a) (S b)) (S c) i j)
            (mat2Mul K (mat2Mul K (S c) (S b)) (S a) i j) =
      K.add (K.add (if a = b then K.mul (twoK K) (S c i j) else K.zero)
                   (if b = c then K.mul (twoK K) (S a i j) else K.zero))
            (K.neg (if a = c then K.mul (twoK K) (S b i j) else K.zero)) := by
    intro i j
    rw [hs1 i j, hs2 i j, hs3 i j, neg_add_distribK, neg_negK]
    -- Goal: (A + (-B + (C + -D))) + D = (A + C) + -B
    have hcan : ∀ A B C D : K.Carrier,
        K.add (K.add A (K.add (K.neg B) (K.add C (K.neg D)))) D = K.add (K.add A C) (K.neg B) := by
      intro A B C D
      rw [K.add_assoc A, K.add_assoc (K.neg B), K.add_assoc C (K.neg D) D, neg_addK, add_zeroK,
          K.add_comm (K.neg B) C, ← K.add_assoc]
    exact hcan _ _ _ _
  -- Multiply on the left by `S r` and take `(1/2) Tr`
  have htrAdd : ∀ X Y : Mat2 K,
      K.add (tr2 K (mat2Mul K (S r) X)) (tr2 K (mat2Mul K (S r) Y)) =
        tr2 K (mat2Mul K (S r) (fun u v => K.add (X u v) (Y u v))) := by
    intro X Y; unfold tr2; rw [hmatAddR, hmatAddR, add_fourK]
  rw [htrAdd]
  have hEqT : (fun u v => K.add (mat2Mul K (mat2Mul K (S a) (S b)) (S c) u v)
      (mat2Mul K (mat2Mul K (S c) (S b)) (S a) u v)) =
      fun u v => K.add (K.add (if a = b then K.mul (twoK K) (S c u v) else K.zero)
                              (if b = c then K.mul (twoK K) (S a u v) else K.zero))
                       (K.neg (if a = c then K.mul (twoK K) (S b u v) else K.zero)) :=
    funext fun u => funext fun v => htriple u v
  rw [hEqT, ← htrAdd, ← htrAdd]
  have htrNeg : ∀ X : Mat2 K, tr2 K (mat2Mul K (S r) (fun u v => K.neg (X u v))) =
      K.neg (tr2 K (mat2Mul K (S r) X)) := by
    intro X; unfold tr2; rw [hmatNegR, hmatNegR, neg_add_distribK]
  rw [htrNeg, K.left_distrib, K.left_distrib, mul_negK]
  have hterm : ∀ (p q : Fin 3) (s : Fin 3),
      K.mul (halfK K) (tr2 K (mat2Mul K (S r) (fun u v => if p = q then K.mul (twoK K) (S s u v) else K.zero))) =
        K.mul (twoK K) (if p = q ∧ r = s then K.one else K.zero) := by
    intro p q s
    by_cases hpq : p = q
    · simp only [if_pos hpq]
      have hsm : tr2 K (mat2Mul K (S r) (fun u v => K.mul (twoK K) (S s u v))) =
          K.mul (twoK K) (tr2 K (mat2Mul K (S r) (S s))) := by
        unfold tr2; rw [hmatSmulR, hmatSmulR, ← K.left_distrib]
      rw [hsm, ← K.mul_assoc, K.mul_comm (halfK K) (twoK K), K.mul_assoc, pauli_ortho K im him r.succ s.succ]
      by_cases hrs : r = s
      · rw [if_pos (congrArg Fin.succ hrs), if_pos ⟨hpq, hrs⟩]
      · have hne : r.succ ≠ s.succ := fun h => hrs (Fin.succ_inj.mp h)
        rw [if_neg hne, if_neg (fun h => hrs h.2)]
    · simp only [if_neg hpq]; rw [if_neg (fun h => hpq h.1), mul_zeroK]
      have hz : tr2 K (mat2Mul K (S r) (fun _ _ => K.zero)) = K.zero := by
        unfold tr2; rw [hmatZeroR, hmatZeroR, K.zero_add]
      rw [hz, mul_zeroK]
  rw [hterm a b c, hterm b c a, hterm a c b, ← mul_negK, ← K.left_distrib, ← K.left_distrib]

/-- Cayley numerator `N(t)_{r, b} = (1 + t·t) δ_{r, b} - 2 t_r t_b + 2 i ∑_l ε_{l, b, r} t_l`. -/
private def cayleyNum (im : K.Carrier) (t : Fin 3 → K.Carrier) (r b : Fin 3) : K.Carrier :=
  K.add
    (K.add
      (if r = b then K.add K.one (dot3 K t t) else K.zero)
      (K.neg (K.mul (twoK K) (K.mul (t r) (t b)))))
    (K.mul (K.mul (twoK K) im) (finSum K.zero K.add 3 (fun l => K.mul (eps3 K l b r) (t l))))

/-- Cayley element `g(t) = I + ∑_a t_a σ_{a+1} ∈ GL₂(K)` when `1 - t·t ≠ 0`. -/
private def gl2_cayley (im : K.Carrier) (him : K.mul im im = K.neg K.one)
    (t : Fin 3 → K.Carrier) (ht : subK K K.one (dot3 K t t) ≠ K.zero) : GL2 K where
  mat := fun i j => K.add (pauliMat K im 0 i j)
    (finSum K.zero K.add 3 (fun a => K.mul (t a) (pauliMat K im a.succ i j)))
  det_ne_zero := by
    have hdet : det2 K (fun i j => K.add (pauliMat K im 0 i j)
        (finSum K.zero K.add 3 (fun a => K.mul (t a) (pauliMat K im a.succ i j)))) =
        subK K K.one (dot3 K t t) := by
      unfold det2 dot3 subK; dsimp only
      rw [finSum3, finSum3, finSum3, finSum3, finSum3]
      simp only [Fin.succ, pauliMat, Fin.val_zero, Fin.val_one,         mul_oneK, mul_zeroK, K.zero_add, add_zeroK, mul_negK]
      -- LHS = (1 + t2)*(1 - t2) - (t0 - t1*im)*(t0 + t1*im)
      -- RHS = 1 - ((t0*t0 + t1*t1) + t2*t2)
      have h1 : K.mul (K.add K.one (t 2)) (K.add K.one (K.neg (t 2))) =
          K.add K.one (K.neg (K.mul (t 2) (t 2))) := by
        rw [K.left_distrib, right_distribK, right_distribK, K.one_mul, mul_oneK, mul_negK, K.one_mul, mul_negK,
            K.add_assoc K.one (t 2), ← K.add_assoc (t 2) (K.neg (t 2)), K.add_neg, K.zero_add]
      have h2 : K.mul (K.add (t 0) (K.neg (K.mul (t 1) im))) (K.add (t 0) (K.mul (t 1) im)) =
          K.add (K.mul (t 0) (t 0)) (K.mul (t 1) (t 1)) := by
        rw [K.left_distrib, right_distribK, right_distribK, neg_mulK, neg_mulK,
            K.mul_comm (K.mul (t 1) im) (t 0)]
        have him2 : K.mul (K.mul (t 1) im) (K.mul (t 1) im) = K.neg (K.mul (t 1) (t 1)) := by
          rw [K.mul_assoc (t 1) im, ← K.mul_assoc im (t 1) im, K.mul_comm im (t 1),
              K.mul_assoc (t 1) im im, him, mul_negK, mul_oneK, ← mul_negK]
        rw [him2, neg_negK]
        rw [K.add_assoc (K.mul (t 0) (t 0)), ← K.add_assoc (K.neg (K.mul (t 0) (K.mul (t 1) im))),
            neg_addK, K.zero_add]
      rw [h1, h2, K.add_assoc K.one, K.add_comm (K.neg (K.mul (t 2) (t 2))), ← neg_add_distribK]
    rw [hdet]; exact ht

private theorem gl2_cayley_inv (im : K.Carrier) (him : K.mul im im = K.neg K.one)
    (t : Fin 3 → K.Carrier) (ht : subK K K.one (dot3 K t t) ≠ K.zero) (i j : Fin 2) :
    (gl2_cayley K im him t ht).inv i j =
      K.mul (K.inv (subK K K.one (dot3 K t t)))
        (K.add (pauliMat K im 0 i j)
          (K.neg (finSum K.zero K.add 3 (fun a => K.mul (t a) (pauliMat K im a.succ i j))))) := by
  have hdet : det2 K (gl2_cayley K im him t ht).mat = subK K K.one (dot3 K t t) := by
    -- Same det2 computation as in gl2_cayley
    unfold gl2_cayley det2 dot3 subK; dsimp only
    rw [finSum3, finSum3, finSum3, finSum3, finSum3]
    simp only [Fin.succ, pauliMat, Fin.val_zero, Fin.val_one,       mul_oneK, mul_zeroK, K.zero_add, add_zeroK, mul_negK]
    have h1 : K.mul (K.add K.one (t 2)) (K.add K.one (K.neg (t 2))) =
        K.add K.one (K.neg (K.mul (t 2) (t 2))) := by
      rw [K.left_distrib, right_distribK, right_distribK, K.one_mul, mul_oneK, mul_negK, K.one_mul, mul_negK,
          K.add_assoc K.one (t 2), ← K.add_assoc (t 2) (K.neg (t 2)), K.add_neg, K.zero_add]
    have h2 : K.mul (K.add (t 0) (K.neg (K.mul (t 1) im))) (K.add (t 0) (K.mul (t 1) im)) =
        K.add (K.mul (t 0) (t 0)) (K.mul (t 1) (t 1)) := by
      rw [K.left_distrib, right_distribK, right_distribK, neg_mulK, neg_mulK,
          K.mul_comm (K.mul (t 1) im) (t 0)]
      have him2 : K.mul (K.mul (t 1) im) (K.mul (t 1) im) = K.neg (K.mul (t 1) (t 1)) := by
        rw [K.mul_assoc (t 1) im, ← K.mul_assoc im (t 1) im, K.mul_comm im (t 1),
            K.mul_assoc (t 1) im im, him, mul_negK, mul_oneK, ← mul_negK]
      rw [him2, neg_negK]
      rw [K.add_assoc (K.mul (t 0) (t 0)), ← K.add_assoc (K.neg (K.mul (t 0) (K.mul (t 1) im))),
          neg_addK, K.zero_add]
    rw [h1, h2, K.add_assoc K.one, K.add_comm (K.neg (K.mul (t 2) (t 2))), ← neg_add_distribK]
  unfold GL2.inv
  rw [hdet]
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ =>
    change K.mul _ ((gl2_cayley K im him t ht).mat 1 1) = _
    congr 1; unfold gl2_cayley; dsimp only; rw [finSum3, finSum3]
    simp only [Fin.succ, pauliMat, Fin.val_one, mul_oneK, mul_zeroK, K.zero_add, mul_negK]
  | ⟨0, _⟩, ⟨1, _⟩ =>
    change K.mul _ (K.neg ((gl2_cayley K im him t ht).mat 0 1)) = _
    congr 1; unfold gl2_cayley; dsimp only; rw [finSum3, finSum3]
    simp only [Fin.succ, pauliMat, Fin.val_zero, Fin.val_one, mul_oneK, mul_zeroK, K.zero_add, add_zeroK, mul_negK]
  | ⟨1, _⟩, ⟨0, _⟩ =>
    change K.mul _ (K.neg ((gl2_cayley K im him t ht).mat 1 0)) = _
    congr 1; unfold gl2_cayley; dsimp only; rw [finSum3, finSum3]
    simp only [Fin.succ, pauliMat, Fin.val_zero, Fin.val_one, mul_oneK, mul_zeroK, K.zero_add, add_zeroK]
  | ⟨1, _⟩, ⟨1, _⟩ =>
    change K.mul _ ((gl2_cayley K im him t ht).mat 0 0) = _
    congr 1; unfold gl2_cayley; dsimp only; rw [finSum3, finSum3]
    simp only [Fin.succ, pauliMat, Fin.val_zero, mul_oneK, mul_zeroK, K.zero_add, mul_negK, neg_negK]

private theorem adMat_cayley (im : K.Carrier) (him : K.mul im im = K.neg K.one)
    (t : Fin 3 → K.Carrier) (ht : subK K K.one (dot3 K t t) ≠ K.zero) (r b : Fin 3) :
    AdMat K im (gl2_cayley K im him t ht) r b =
      divK K (cayleyNum K im t r b) (subK K K.one (dot3 K t t)) := by
  -- Use `gl2_cayley_inv` and expand `(I + ∑ t_a σ_a) σ_b (I - ∑ t_c σ_c)`
  unfold AdMat Ad4 divK
  rw [K.mul_comm (cayleyNum K im t r b)]
  let D := subK K K.one (dot3 K t t)
  let S : Fin 3 → Mat2 K := fun k => pauliMat K im k.succ
  let T : Mat2 K := fun i j => finSum K.zero K.add 3 (fun a => K.mul (t a) (S a i j))
  have hinvEq : (gl2_cayley K im him t ht).inv =
      fun i j => K.mul (K.inv D) (K.add (pauliMat K im 0 i j) (K.neg (T i j))) :=
    funext fun i => funext fun j => gl2_cayley_inv K im him t ht i j
  rw [hinvEq]
  have hmatSmulR : ∀ (c0 : K.Carrier) (A B : Mat2 K),
      mat2Mul K A (fun u v => K.mul c0 (B u v)) = fun u v => K.mul c0 (mat2Mul K A B u v) := by
    intro c0 A B; funext u v; unfold mat2Mul; rw [finSum2, finSum2, K.left_distrib,
      ← K.mul_assoc, K.mul_comm _ c0, K.mul_assoc, ← K.mul_assoc (A u 1), K.mul_comm (A u 1) c0, K.mul_assoc]
  have htrSmul : ∀ (c0 : K.Carrier) (A : Mat2 K),
      tr2 K (fun u v => K.mul c0 (A u v)) = K.mul c0 (tr2 K A) := by
    intro c0 A; unfold tr2; rw [← K.left_distrib]
  rw [hmatSmulR, hmatSmulR, htrSmul, ← K.mul_assoc, K.mul_comm (halfK K) (K.inv D), K.mul_assoc]
  congr 1
  -- Now prove: (1/2) Tr(S r * ((I + T) * S b * (I - T))) = cayleyNum t r b
  have hI_L : ∀ X : Mat2 K, mat2Mul K (pauliMat K im 0) X = X := by
    intro X; funext i j; unfold mat2Mul; rw [finSum2]; match i with
    | ⟨0, _⟩ => simp only [pauliMat, Fin.val_zero, Fin.val_one, K.one_mul, zero_mulK, add_zeroK]; rfl
    | ⟨1, _⟩ => simp only [pauliMat, Fin.val_zero, Fin.val_one, K.one_mul, zero_mulK, K.zero_add]; rfl
  have hI_R : ∀ X : Mat2 K, mat2Mul K X (pauliMat K im 0) = X := by
    intro X; funext i j; unfold mat2Mul; rw [finSum2]; match j with
    | ⟨0, _⟩ => simp only [pauliMat, Fin.val_zero, Fin.val_one, mul_oneK, mul_zeroK, add_zeroK]; rfl
    | ⟨1, _⟩ => simp only [pauliMat, Fin.val_zero, Fin.val_one, mul_oneK, mul_zeroK, K.zero_add]; rfl
  have hmatAddL : ∀ A B C : Mat2 K,
      mat2Mul K (fun u v => K.add (A u v) (B u v)) C = fun u v => K.add (mat2Mul K A C u v) (mat2Mul K B C u v) := by
    intro A B C; funext u v; unfold mat2Mul; rw [← finSum_add]; exact finSum_congr K (fun k => right_distribK K _ _ _)
  have hmatAddR : ∀ A B C : Mat2 K,
      mat2Mul K A (fun u v => K.add (B u v) (C u v)) = fun u v => K.add (mat2Mul K A B u v) (mat2Mul K A C u v) := by
    intro A B C; funext u v; unfold mat2Mul; rw [← finSum_add]; exact finSum_congr K (fun k => K.left_distrib _ _ _)
  have hmatNegR : ∀ A B : Mat2 K,
      mat2Mul K A (fun u v => K.neg (B u v)) = fun u v => K.neg (mat2Mul K A B u v) := by
    intro A B; funext u v; unfold mat2Mul; rw [finSum2, finSum2, mul_negK, mul_negK, neg_add_distribK]
  have htrAdd : ∀ A B : Mat2 K, tr2 K (fun u v => K.add (A u v) (B u v)) = K.add (tr2 K A) (tr2 K B) := by
    intro A B; unfold tr2; exact add_fourK K _ _ _ _
  have htrNeg : ∀ A : Mat2 K, tr2 K (fun u v => K.neg (A u v)) = K.neg (tr2 K A) := by
    intro A; unfold tr2; exact (neg_add_distribK K _ _).symm
  -- Expand `(I + T) * S b * (I - T) = S b + (T * S b - S b * T) - T * S b * T`
  change K.mul (halfK K) (tr2 K (mat2Mul K (S r) (mat2Mul K (mat2Mul K (fun i j => K.add (pauliMat K im 0 i j) (T i j)) (S b)) (fun i j => K.add (pauliMat K im 0 i j) (K.neg (T i j)))))) = cayleyNum K im t r b
  rw [hmatAddL, hI_L, hmatAddR, hmatAddL, hI_R, hI_R, hmatNegR, hmatAddL, hmatAddR, hmatAddR, hmatNegR, hmatAddR, htrAdd, htrAdd, htrNeg, htrAdd, K.left_distrib, K.left_distrib, mul_negK, K.left_distrib]
  -- Term 1: (1/2) Tr(S r * S b) = δ_{rb}
  have hT1 : K.mul (halfK K) (tr2 K (mat2Mul K (S r) (S b))) = if r = b then K.one else K.zero := by
    rw [pauli_ortho K im him r.succ b.succ]
    by_cases hrb : r = b
    · rw [if_pos (congrArg Fin.succ hrb), if_pos hrb]
    · rw [if_neg (fun h => hrb (Fin.succ_inj.mp h)), if_neg hrb]
  -- Helper: linearity of tr2 in T on left/right
  have htr_linT_L : ∀ Y : Mat2 K,
      tr2 K (mat2Mul K T Y) = finSum K.zero K.add 3 (fun a => K.mul (t a) (tr2 K (mat2Mul K (S a) Y))) := by
    intro Y; unfold tr2 mat2Mul T; rw [finSum2, finSum2]
    rw [← finSum_mul_right, ← finSum_mul_right, ← finSum_mul_right, ← finSum_mul_right,
        ← finSum_add, ← finSum_add, ← finSum_add]
    apply finSum_congr K; intro a
    rw [finSum2, finSum2, K.left_distrib, K.left_distrib, K.left_distrib]
    simp only [K.mul_assoc]
  -- Term 2: (1/2) (Tr(S r * (T * S b)) - Tr(S r * (S b * T))) = 2 i ∑_l ε_{l b r} t_l
  have hT2 : K.add (K.mul (halfK K) (tr2 K (mat2Mul K (S r) (mat2Mul K T (S b)))))
      (K.neg (K.mul (halfK K) (tr2 K (mat2Mul K (S r) (mat2Mul K (S b) T))))) =
      K.mul (K.mul (twoK K) im) (finSum K.zero K.add 3 (fun l => K.mul (eps3 K l b r) (t l))) := by
    have hL : tr2 K (mat2Mul K (S r) (mat2Mul K T (S b))) =
        finSum K.zero K.add 3 (fun l => K.mul (t l) (tr2 K (mat2Mul K (mat2Mul K (S l) (S b)) (S r)))) := by
      rw [tr2_mul_comm, mat2Mul_assoc, htr_linT_L]
      apply finSum_congr K; intro l; congr 1; rw [← mat2Mul_assoc]
    have hR : tr2 K (mat2Mul K (S r) (mat2Mul K (S b) T)) =
        finSum K.zero K.add 3 (fun l => K.mul (t l) (tr2 K (mat2Mul K (mat2Mul K (S b) (S l)) (S r)))) := by
      rw [← mat2Mul_assoc, tr2_mul_comm, htr_linT_L]
      apply finSum_congr K; intro l; congr 1; rw [tr2_mul_comm, mat2Mul_assoc, tr2_mul_comm]
    rw [hL, hR, ← mul_negK, ← K.left_distrib]
    have hnegSum : ∀ (m : Nat) (f : Fin m → K.Carrier),
        K.neg (finSum K.zero K.add m f) = finSum K.zero K.add m (fun i => K.neg (f i)) := by
      intro m; induction m with
      | zero => intro _; exact neg_zeroK K
      | succ m ihm => intro f; simp only [finSum, neg_add_distribK, ihm]
    rw [hnegSum, ← finSum_add, ← finSum_smul, ← finSum_smul]
    apply finSum_congr K; intro l
    rw [← mul_negK, ← K.left_distrib]
    change K.mul (halfK K) (K.mul (t l) (subK K
      (tr2 K (mat2Mul K (mat2Mul K (pauliMat K im l.succ) (pauliMat K im b.succ)) (pauliMat K im r.succ)))
      (tr2 K (mat2Mul K (mat2Mul K (pauliMat K im b.succ) (pauliMat K im l.succ)) (pauliMat K im r.succ))))) = _
    rw [pauli_comm_trace K im him l b r]
    rw [← K.mul_assoc (halfK K) (t l), K.mul_comm (halfK K) (t l), K.mul_assoc (t l) (halfK K),
        ← K.mul_assoc (halfK K), ← K.mul_assoc (halfK K), halfK_mul_twoK, K.one_mul,
        K.mul_comm (t l), K.mul_assoc (K.mul (twoK K) im), K.mul_comm (eps3 K l b r)]
  have hT3 : K.neg (K.mul (halfK K) (tr2 K (mat2Mul K (S r) (mat2Mul K (mat2Mul K T (S b)) T)))) =
      K.add (if r = b then dot3 K t t else K.zero) (K.neg (K.mul (twoK K) (K.mul (t r) (t b)))) := by
    have hTT : tr2 K (mat2Mul K (S r) (mat2Mul K (mat2Mul K T (S b)) T)) =
        finSum K.zero K.add 3 fun a => finSum K.zero K.add 3 fun c =>
          K.mul (K.mul (t a) (t c))
            (tr2 K (mat2Mul K (S r) (mat2Mul K (mat2Mul K (S a) (S b)) (S c)))) := by
      have h1 : tr2 K (mat2Mul K (S r) (mat2Mul K (mat2Mul K T (S b)) T)) =
          tr2 K (mat2Mul K T (mat2Mul K (S r) (mat2Mul K T (S b)))) := by
        rw [← mat2Mul_assoc, tr2_mul_comm]
      rw [h1, htr_linT_L]
      have hinner : ∀ c : Fin 3,
          tr2 K (mat2Mul K (S c) (mat2Mul K (S r) (mat2Mul K T (S b)))) =
          finSum K.zero K.add 3 fun a => K.mul (t a)
            (tr2 K (mat2Mul K (S r) (mat2Mul K (mat2Mul K (S a) (S b)) (S c)))) := by
        intro c
        rw [← mat2Mul_assoc, tr2_mul_comm, mat2Mul_assoc, htr_linT_L]
        apply finSum_congr K; intro a; congr 1
        rw [← mat2Mul_assoc, ← mat2Mul_assoc, tr2_mul_comm, ← mat2Mul_assoc, tr2_mul_comm]
      have hpull : ∀ c : Fin 3,
          K.mul (t c) (tr2 K (mat2Mul K (S c) (mat2Mul K (S r) (mat2Mul K T (S b))))) =
          finSum K.zero K.add 3 fun a => K.mul (K.mul (t a) (t c))
            (tr2 K (mat2Mul K (S r) (mat2Mul K (mat2Mul K (S a) (S b)) (S c)))) := by
        intro c; rw [hinner c, ← finSum_smul]
        apply finSum_congr K; intro a
        rw [← K.mul_assoc, K.mul_comm (t c) (t a)]
      rw [finSum_congr K hpull, finSum_comm]
    let V := K.mul (halfK K) (tr2 K (mat2Mul K (S r) (mat2Mul K (mat2Mul K T (S b)) T)))
    have hVswap : tr2 K (mat2Mul K (S r) (mat2Mul K (mat2Mul K T (S b)) T)) =
        finSum K.zero K.add 3 fun a => finSum K.zero K.add 3 fun c =>
          K.mul (K.mul (t a) (t c))
            (tr2 K (mat2Mul K (S r) (mat2Mul K (mat2Mul K (S c) (S b)) (S a)))) := by
      rw [hTT, finSum_comm]
      apply finSum_congr K; intro a; apply finSum_congr K; intro c
      rw [K.mul_comm (t c) (t a)]
    have h2V : K.mul (twoK K) V =
        K.mul (twoK K) (K.add (K.mul (twoK K) (K.mul (t r) (t b))) (K.neg (if r = b then dot3 K t t else K.zero))) := by
      have hdup : K.mul (twoK K) V = K.add V V := by unfold twoK; rw [right_distribK, K.one_mul]
      rw [hdup]
      change K.add (K.mul (halfK K) (tr2 K (mat2Mul K (S r) (mat2Mul K (mat2Mul K T (S b)) T))))
                   (K.mul (halfK K) (tr2 K (mat2Mul K (S r) (mat2Mul K (mat2Mul K T (S b)) T)))) = _
      rw [← K.left_distrib]
      have haddTT : K.add (tr2 K (mat2Mul K (S r) (mat2Mul K (mat2Mul K T (S b)) T)))
                          (tr2 K (mat2Mul K (S r) (mat2Mul K (mat2Mul K T (S b)) T))) =
          finSum K.zero K.add 3 fun a => finSum K.zero K.add 3 fun c =>
            K.mul (K.mul (t a) (t c))
              (K.add (tr2 K (mat2Mul K (S r) (mat2Mul K (mat2Mul K (S a) (S b)) (S c))))
                     (tr2 K (mat2Mul K (S r) (mat2Mul K (mat2Mul K (S c) (S b)) (S a))))) := by
        have hEq1 := congrArg (fun z => K.add z (tr2 K (mat2Mul K (S r) (mat2Mul K (mat2Mul K T (S b)) T)))) hTT
        rw [hVswap] at hEq1
        -- Wait: hVswap rewrote both! Just use `Eq.trans`:
        exact (congrArg₂ K.add hTT hVswap).trans (by
          rw [← finSum_add]; apply finSum_congr K; intro a
          rw [← finSum_add]; apply finSum_congr K; intro c
          rw [← K.left_distrib])
      rw [haddTT, ← finSum_smul]
      have hstep : ∀ a : Fin 3,
          K.mul (halfK K) (finSum K.zero K.add 3 fun c =>
            K.mul (K.mul (t a) (t c))
              (K.add (tr2 K (mat2Mul K (S r) (mat2Mul K (mat2Mul K (S a) (S b)) (S c))))
                     (tr2 K (mat2Mul K (S r) (mat2Mul K (mat2Mul K (S c) (S b)) (S a)))))) =
          K.mul (twoK K) (finSum K.zero K.add 3 fun c =>
            K.mul (K.mul (t a) (t c))
              (K.add (K.add (if a = b ∧ r = c then K.one else K.zero)
                            (if b = c ∧ r = a then K.one else K.zero))
                     (K.neg (if a = c ∧ r = b then K.one else K.zero)))) := by
        intro a
        rw [← finSum_smul, ← finSum_smul]
        apply finSum_congr K; intro c
        rw [← K.mul_assoc (halfK K), K.mul_comm (halfK K) (K.mul (t a) (t c)), K.mul_assoc (K.mul (t a) (t c)),
            tr2_pauli4_symm K im him r a b c, ← K.mul_assoc, K.mul_comm (K.mul (t a) (t c)) (twoK K), K.mul_assoc]
      rw [finSum_congr K hstep, finSum_smul]
      congr 1
      -- Evaluate the 3 sums over `(a, c)`:
      -- ∑_{a, c} t_a t_c (δ_{ab} δ_{rc} + δ_{bc} δ_{ra} - δ_{ac} δ_{rb}) = 2 t_r t_b - (t·t) δ_{rb}
      have hsplit : ∀ a : Fin 3,
          (finSum K.zero K.add 3 fun c =>
            K.mul (K.mul (t a) (t c))
              (K.add (K.add (if a = b ∧ r = c then K.one else K.zero)
                            (if b = c ∧ r = a then K.one else K.zero))
                     (K.neg (if a = c ∧ r = b then K.one else K.zero)))) =
          K.add (K.add (if a = b then K.mul (t a) (t r) else K.zero)
                       (if r = a then K.mul (t a) (t b) else K.zero))
                (K.neg (if r = b then K.mul (t a) (t a) else K.zero)) := by
        intro a
        have hterm3 : ∀ c : Fin 3,
            K.mul (K.mul (t a) (t c))
              (K.add (K.add (if a = b ∧ r = c then K.one else K.zero)
                            (if b = c ∧ r = a then K.one else K.zero))
                     (K.neg (if a = c ∧ r = b then K.one else K.zero))) =
            K.add (K.add (if a = b ∧ r = c then K.mul (t a) (t c) else K.zero)
                         (if b = c ∧ r = a then K.mul (t a) (t c) else K.zero))
                  (K.neg (if a = c ∧ r = b then K.mul (t a) (t c) else K.zero)) := by
          intro c; rw [K.left_distrib, K.left_distrib, mul_negK]
          congr 1; congr 1
          · split <;> simp only [mul_oneK, mul_zeroK]
          · split <;> simp only [mul_oneK, mul_zeroK]
          · congr 1; split <;> simp only [mul_oneK, mul_zeroK]
        rw [finSum_congr K hterm3, finSum_add, finSum_add]
        have hnegSum : ∀ (m : Nat) (f : Fin m → K.Carrier),
            finSum K.zero K.add m (fun i => K.neg (f i)) = K.neg (finSum K.zero K.add m f) := by
          intro m; induction m with
          | zero => intro _; exact (neg_zeroK K).symm
          | succ m ihm => intro f; simp only [finSum, ihm, neg_add_distribK]
        rw [hnegSum]
        congr 1; congr 1
        · rw [finSum_single K r _ (fun c hc => if_neg (fun h => hc h.2.symm))]
          by_cases hab : a = b
          · rw [if_pos ⟨hab, rfl⟩, if_pos hab]
          · rw [if_neg (fun h => hab h.1), if_neg hab]
        · rw [finSum_single K b _ (fun c hc => if_neg (fun h => hc h.1.symm))]
          by_cases hra : r = a
          · rw [if_pos ⟨rfl, hra⟩, if_pos hra]
          · rw [if_neg (fun h => hra h.2), if_neg hra]
        · congr 1
          rw [finSum_single K a _ (fun c hc => if_neg (fun h => hc h.1.symm))]
          by_cases hrb : r = b
          · rw [if_pos ⟨rfl, hrb⟩, if_pos hrb]
          · rw [if_neg (fun h => hrb h.2), if_neg hrb]
      rw [finSum_congr K hsplit, finSum_add, finSum_add]
      have hnegSum : ∀ (m : Nat) (f : Fin m → K.Carrier),
          finSum K.zero K.add m (fun i => K.neg (f i)) = K.neg (finSum K.zero K.add m f) := by
        intro m; induction m with
        | zero => intro _; exact (neg_zeroK K).symm
        | succ m ihm => intro f; simp only [finSum, ihm, neg_add_distribK]
      rw [hnegSum]
      have hS1 : finSum K.zero K.add 3 (fun a => if a = b then K.mul (t a) (t r) else K.zero) = K.mul (t r) (t b) := by
        rw [finSum_single K b _ (fun a ha => if_neg ha), if_pos rfl, K.mul_comm]
      have hS2 : finSum K.zero K.add 3 (fun a => if r = a then K.mul (t a) (t b) else K.zero) = K.mul (t r) (t b) := by
        rw [finSum_single K r _ (fun a ha => if_neg (Ne.symm ha)), if_pos rfl]
      have hS3 : finSum K.zero K.add 3 (fun a => if r = b then K.mul (t a) (t a) else K.zero) =
          if r = b then dot3 K t t else K.zero := by
        by_cases hrb : r = b
        · rw [if_pos hrb]; exact finSum_congr K (fun a => if_pos hrb)
        · rw [if_neg hrb]; exact finSum_zero K 3 _ (fun a => if_neg hrb)
      rw [hS1, hS2, hS3]
      congr 1; unfold twoK; rw [right_distribK, K.one_mul]
    have hVeq : V = K.add (K.mul (twoK K) (K.mul (t r) (t b))) (K.neg (if r = b then dot3 K t t else K.zero)) := by
      have h1 := congrArg (K.mul (halfK K)) h2V
      rw [← K.mul_assoc (halfK K), halfK_mul_twoK, K.one_mul, ← K.mul_assoc (halfK K), halfK_mul_twoK, K.one_mul] at h1
      exact h1
    change K.neg V = _
    rw [hVeq, neg_add_distribK, neg_negK, K.add_comm]
  -- Combine hT1, hT2, hT3!
  rw [hT1]
  -- Goal: (δ_{rb} + T_2L) + (-T_2R + -T_3) = cayleyNum t r b
  have hre : ∀ A B C D : K.Carrier,
      K.add (K.add A B) (K.add C D) = K.add (K.add A D) (K.add B C) := by
    intro A B C D
    rw [K.add_assoc A B (K.add C D), K.add_comm C D, ← K.add_assoc B D C, K.add_comm B D,
        K.add_assoc D B C, ← K.add_assoc A D]
  rw [neg_add_distribK, hre, hT2, hT3]
  unfold cayleyNum
  congr 1
  by_cases hrb : r = b
  · rw [if_pos hrb, if_pos hrb, if_pos hrb, ← K.add_assoc]
  · rw [if_neg hrb, if_neg hrb, if_neg hrb, K.zero_add, K.zero_add]

/-! ### 3c. Univariate curve, diagonal slice injectivity, and `|I| ≤ 10` -/

/-- Index map embedding 10 slice coordinates into `Fin 16` (`s, v₁..v₃, w₁..w₃, M₁₁, M₂₂, M₃₃`). -/
private def sliceIdx : Fin 10 → Fin 16
  | ⟨0, _⟩ => pidx 0 0
  | ⟨1, _⟩ => pidx 1 0
  | ⟨2, _⟩ => pidx 2 0
  | ⟨3, _⟩ => pidx 3 0
  | ⟨4, _⟩ => pidx 0 1
  | ⟨5, _⟩ => pidx 0 2
  | ⟨6, _⟩ => pidx 0 3
  | ⟨7, _⟩ => pidx 1 1
  | ⟨8, _⟩ => pidx 2 2
  | ⟨9, _⟩ => pidx 3 3

/-- Diagonal slice vector `sliceVec y : Fin 16 → K` setting off-diagonal `M_{ab} = 0`. -/
private def sliceVec (y : Fin 10 → K.Carrier) : Fin 16 → K.Carrier :=
  fun idx =>
    match idx.val with
    | 0  => y 0
    | 4  => y 1
    | 8  => y 2
    | 12 => y 3
    | 1  => y 4
    | 2  => y 5
    | 3  => y 6
    | 5  => y 7
    | 10 => y 8
    | 15 => y 9
    | _  => K.zero

/-- Diagonal slice polynomial homomorphism `slicePoly : MvPoly K 16 → MvPoly K 10`. -/
private noncomputable def slicePoly (f : MvPoly K 16) : MvPoly K 10 :=
  MvPoly.evalSubst f fun idx =>
    match idx.val with
    | 0  => MvPoly.X K 10 0
    | 4  => MvPoly.X K 10 1
    | 8  => MvPoly.X K 10 2
    | 12 => MvPoly.X K 10 3
    | 1  => MvPoly.X K 10 4
    | 2  => MvPoly.X K 10 5
    | 3  => MvPoly.X K 10 6
    | 5  => MvPoly.X K 10 7
    | 10 => MvPoly.X K 10 8
    | 15 => MvPoly.X K 10 9
    | _  => MvPoly.zero K 10

private theorem MvPoly.eval_slicePoly (f : MvPoly K 16) (y : Fin 10 → K.Carrier) :
    MvPoly.eval (slicePoly K f) y = MvPoly.eval f (sliceVec K y) := by
  unfold slicePoly
  rw [MvPoly.eval_evalSubst]
  congr 1; funext idx
  unfold sliceVec
  match idx with
  | ⟨0, _⟩  => exact MvPoly.eval_X K 0 y
  | ⟨1, _⟩  => exact MvPoly.eval_X K 4 y
  | ⟨2, _⟩  => exact MvPoly.eval_X K 5 y
  | ⟨3, _⟩  => exact MvPoly.eval_X K 6 y
  | ⟨4, _⟩  => exact MvPoly.eval_X K 1 y
  | ⟨5, _⟩  => exact MvPoly.eval_X K 7 y
  | ⟨6, _⟩  => exact MvPoly.eval_zero K y
  | ⟨7, _⟩  => exact MvPoly.eval_zero K y
  | ⟨8, _⟩  => exact MvPoly.eval_X K 2 y
  | ⟨9, _⟩  => exact MvPoly.eval_zero K y
  | ⟨10, _⟩ => exact MvPoly.eval_X K 8 y
  | ⟨11, _⟩ => exact MvPoly.eval_zero K y
  | ⟨12, _⟩ => exact MvPoly.eval_X K 3 y
  | ⟨13, _⟩ => exact MvPoly.eval_zero K y
  | ⟨14, _⟩ => exact MvPoly.eval_zero K y
  | ⟨15, _⟩ => exact MvPoly.eval_X K 9 y
  | ⟨_ + 16, h⟩ => omega

/-- Base point `p0 = (0, 0, 0, diag(1, 2, 3))` in `Fin 10` slice coordinates. -/
private def p0_10 : Fin 10 → K.Carrier
  | ⟨7, _⟩ => K.one
  | ⟨8, _⟩ => twoK K
  | ⟨9, _⟩ => K.add (twoK K) K.one
  | _      => K.zero

/-- Univariate polynomial in `MvPoly K 1` from a coefficient sequence with degree bound `D`. -/
private def mkUni (c : Nat → K.Carrier) (D : Nat) (hD : ∀ k, D < k → c k = K.zero) : MvPoly K 1 where
  coeff := fun e => c (e 0)
  hasDegBound := ⟨D, fun e he => hD (e 0) (by
    have htd : totalDeg e = e 0 := by unfold totalDeg; simp only [finSum, Nat.zero_add]; rfl
    omega)⟩

private theorem mkUni_eval (c : Nat → K.Carrier) (D : Nat) (hD : ∀ k, D < k → c k = K.zero)
    (lam : K.Carrier) :
    MvPoly.eval (mkUni K c D hD) (fun _ => lam) =
      finSum K.zero K.add (D + 1) (fun k => K.mul (c k.val) (powRing K.one K.mul lam k.val)) := by
  rw [MvPoly.eval_eq_boxSum K (mkUni K c D hD) (fun _ => lam) D (fun e he => hD (e 0) (by
    have htd : totalDeg e = e 0 := by unfold totalDeg; simp only [finSum, Nat.zero_add]; rfl
    omega))]
  simp only [boxSum]
  apply finSum_congr K; intro k
  congr 1
  unfold MvPoly.evalMonomial
  simp only [finProd, K.one_mul]; rfl

/-- Constant + linear + quadratic + cubic univariate polynomial `c0 + c1*λ + c2*λ² + c3*λ³ + c4*λ⁴`. -/
private def uniDeg4 (c0 c1 c2 c3 c4 : K.Carrier) : MvPoly K 1 :=
  mkUni K (fun k => match k with | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4 | _ => K.zero) 4
    (fun k hk => by match k with | 0 | 1 | 2 | 3 | 4 => omega | _ + 5 => rfl)

private theorem uniDeg4_eval (c0 c1 c2 c3 c4 lam : K.Carrier) :
    MvPoly.eval (uniDeg4 K c0 c1 c2 c3 c4) (fun _ => lam) =
      K.add (K.add (K.add (K.add c0 (K.mul c1 lam)) (K.mul c2 (powRing K.one K.mul lam 2)))
                   (K.mul c3 (powRing K.one K.mul lam 3)))
            (K.mul c4 (powRing K.one K.mul lam 4)) := by
  unfold uniDeg4
  rw [mkUni_eval]
  simp only [finSum, K.zero_add, Fin.val_castSucc, Fin.val_last, powRing, mul_oneK, K.one_mul]

/-- Lower-order vanishing of product in `MvPoly K 1`. -/
private theorem uni_mul_coeff_vanish (p q : MvPoly K 1) (a b : Nat)
    (hp : ∀ k, k < a → p.coeff (fun _ => k) = K.zero)
    (hq : ∀ k, k < b → q.coeff (fun _ => k) = K.zero) :
    (∀ k, k < a + b → (MvPoly.mul p q).coeff (fun _ => k) = K.zero) ∧
    (MvPoly.mul p q).coeff (fun _ => a + b) = K.mul (p.coeff (fun _ => a)) (q.coeff (fun _ => b)) := by
  have hmul : ∀ m : Nat, (MvPoly.mul p q).coeff (fun _ => m) =
      finSum K.zero K.add (m + 1) (fun j => K.mul (p.coeff (fun _ => j.val)) (q.coeff (fun _ => m - j.val))) := by
    intro m; simp only [MvPoly.mul, subBoxSum]
    apply finSum_congr K; intro j
    congr 1
    · congr 1; funext i; cases i using Fin.cases with | zero => rfl | succ r => exact Fin.elim0 r
    · congr 1; funext i; cases i using Fin.cases with | zero => rfl | succ r => exact Fin.elim0 r
  constructor
  · intro k hk
    rw [hmul k]
    apply finSum_zero K (k + 1); intro j
    by_cases hj : j.val < a
    · rw [hp j.val hj, zero_mulK]
    · rw [hq (k - j.val) (by omega), mul_zeroK]
  · rw [hmul (a + b)]
    let ja : Fin (a + b + 1) := ⟨a, by omega⟩
    rw [finSum_single K ja _ (fun j hj => by
      have hne : j.val ≠ a := fun hv => hj (Fin.ext hv)
      by_cases hlt : j.val < a
      · rw [hp j.val hlt, zero_mulK]
      · rw [hq (a + b - j.val) (by omega), mul_zeroK])]
    have hsub : a + b - a = b := by omega
    simp only [ja, hsub]

/-- Leading coefficient of `p^r` when `p.coeff 0 = 0` (at degree `r`) and `0` below `r`. -/
private theorem uni_pow_vanish (p : MvPoly K 1) (hp0 : p.coeff (fun _ => 0) = K.zero) (r : Nat) :
    (∀ k, k < r → (powRing (MvPoly.const K 1 K.one) MvPoly.mul p r).coeff (fun _ => k) = K.zero) ∧
    (powRing (MvPoly.const K 1 K.one) MvPoly.mul p r).coeff (fun _ => r) =
      powRing K.one K.mul (p.coeff (fun _ => 1)) r := by
  induction r with
  | zero =>
    constructor
    · intro k hk; omega
    · simp only [powRing, MvPoly.const]; rw [if_pos (by unfold totalDeg; rfl)]
  | succ r ih =>
    simp only [powRing]
    have hp0' : ∀ k, k < 1 → p.coeff (fun _ => k) = K.zero := fun k hk => by
      have hk0 : k = 0 := by omega
      subst hk0; exact hp0
    have h1 := uni_mul_coeff_vanish K (powRing (MvPoly.const K 1 K.one) MvPoly.mul p r) p r 1 ih.1 hp0'
    exact ⟨h1.1, by simpa only [ih.2] using h1.2⟩

/-- Constant term of `Q^r` is `1` when `Q.coeff 0 = 1`. -/
private theorem uni_pow_const1 (Q : MvPoly K 1) (hQ0 : Q.coeff (fun _ => 0) = K.one) (r : Nat) :
    (powRing (MvPoly.const K 1 K.one) MvPoly.mul Q r).coeff (fun _ => 0) = K.one := by
  induction r with
  | zero => simp only [powRing, MvPoly.const]; rw [if_pos (by unfold totalDeg; rfl)]
  | succ r ih =>
    simp only [powRing]
    have h1 := (uni_mul_coeff_vanish K (powRing (MvPoly.const K 1 K.one) MvPoly.mul Q r) Q 0 0 (fun k hk => by omega) (fun k hk => by omega)).2
    rw [h1, ih, hQ0, K.one_mul]

/-- Leading term of `∏_{i < m} (Z i)^(e i)` when every `(Z i).coeff 0 = 0`. -/
private theorem uni_finProd_vanish {m : Nat} (Z : Fin m → MvPoly K 1)
    (hZ0 : ∀ i, (Z i).coeff (fun _ => 0) = K.zero) (e : Fin m → Nat) :
    (∀ k, k < totalDeg e →
      (finProd (MvPoly.const K 1 K.one) MvPoly.mul m
        (fun i => powRing (MvPoly.const K 1 K.one) MvPoly.mul (Z i) (e i))).coeff (fun _ => k) = K.zero) ∧
    (finProd (MvPoly.const K 1 K.one) MvPoly.mul m
      (fun i => powRing (MvPoly.const K 1 K.one) MvPoly.mul (Z i) (e i))).coeff (fun _ => totalDeg e) =
      MvPoly.evalMonomial K (fun i => (Z i).coeff (fun _ => 1)) e := by
  induction m with
  | zero =>
    constructor
    · intro k hk; have : totalDeg e = 0 := rfl; omega
    · simp only [finProd, MvPoly.const, MvPoly.evalMonomial]; rw [if_pos (by unfold totalDeg; rfl)]
  | succ m ihm =>
    simp only [finProd]
    have ih := ihm (fun i => Z i.castSucc) (fun i => hZ0 i.castSucc) (fun i => e i.castSucc)
    have hlast := uni_pow_vanish K (Z (Fin.last m)) (hZ0 (Fin.last m)) (e (Fin.last m))
    have hmul := uni_mul_coeff_vanish K _ _ (totalDeg (fun i => e i.castSucc)) (e (Fin.last m)) ih.1 hlast.1
    exact ⟨hmul.1, by rw [show totalDeg e = totalDeg (fun i => e i.castSucc) + e (Fin.last m) from rfl, hmul.2, ih.2, hlast.2]; rfl⟩

/-- For any `a, b : K`, `1 - (natCast m)^2 * a ≠ 0` and `1 - (natCast m)^2 * b ≠ 0` for all sufficiently large `m : Nat`. -/
private theorem exists_large_nonzero_quad (a b : K.Carrier) :
    ∃ M0 : Nat, ∀ m : Nat, M0 ≤ m →
      subK K K.one (K.mul (powRing K.one K.mul (natCastRing K.zero K.one K.add m) 2) a) ≠ K.zero ∧
      subK K K.one (K.mul (powRing K.one K.mul (natCastRing K.zero K.one K.add m) 2) b) ≠ K.zero := by
  have hone : ∀ c : K.Carrier, ∃ M1 : Nat, ∀ m : Nat, M1 ≤ m →
      subK K K.one (K.mul (powRing K.one K.mul (natCastRing K.zero K.one K.add m) 2) c) ≠ K.zero := by
    intro c
    by_cases hex : ∃ m1 : Nat, subK K K.one (K.mul (powRing K.one K.mul (natCastRing K.zero K.one K.add m1) 2) c) = K.zero
    · obtain ⟨m1, hm1⟩ := hex
      refine ⟨m1 + 1, fun m hm h0 => ?_⟩
      have heq1 := (sub_eq_zero_iffK K).mp hm1
      have heq2 := (sub_eq_zero_iffK K).mp h0
      have hsq : K.mul (powRing K.one K.mul (natCastRing K.zero K.one K.add m1) 2) c =
          K.mul (powRing K.one K.mul (natCastRing K.zero K.one K.add m) 2) c := heq1.symm.trans heq2
      have hcne : c ≠ K.zero := by
        intro hc0; rw [hc0, mul_zeroK] at heq1; exact K.zero_ne_one heq1.symm
      have hsq' : powRing K.one K.mul (natCastRing K.zero K.one K.add m1) 2 =
          powRing K.one K.mul (natCastRing K.zero K.one K.add m) 2 := by
        have hdiff : K.mul (subK K (powRing K.one K.mul (natCastRing K.zero K.one K.add m1) 2)
          (powRing K.one K.mul (natCastRing K.zero K.one K.add m) 2)) c = K.zero := by
          dsimp only [subK]; rw [right_distribK, neg_mulK, hsq, K.add_neg]
        exact (sub_eq_zero_iffK K).mp ((mul_eq_zeroK K hdiff).elim id (fun h => absurd h hcne))
      -- `natCast (m1 * m1) = natCast (m * m)` ⇒ `m1 * m1 = m * m`, contradicting `m1 < m`
      have hnatMul : ∀ x y : Nat,
          K.mul (natCastRing K.zero K.one K.add x) (natCastRing K.zero K.one K.add y) =
            natCastRing K.zero K.one K.add (x * y) := by
        intro x y; induction x with
        | zero => simp only [natCastRing, Nat.zero_mul, zero_mulK]
        | succ x ihx =>
          simp only [natCastRing, Nat.succ_mul]
          rw [right_distribK, K.one_mul, ihx]
          have hadd : ∀ u v : Nat, K.add (natCastRing K.zero K.one K.add u) (natCastRing K.zero K.one K.add v) =
              natCastRing K.zero K.one K.add (u + v) := by
            intro u v; induction v with
            | zero => simp only [natCastRing, Nat.add_zero, add_zeroK]
            | succ v ihv => change K.add (natCastRing K.zero K.one K.add u) (K.add (natCastRing K.zero K.one K.add v) K.one) = K.add (natCastRing K.zero K.one K.add (u + v)) K.one; rw [← K.add_assoc, ihv]
          exact hadd _ _
      simp only [powRing, K.one_mul, hnatMul] at hsq'
      have hnatEq : m1 * m1 = m * m := natCast_injK K hsq'
      have hlt : m1 * m1 < m * m := by
        have h1 : m1 * m1 ≤ m1 * m := Nat.mul_le_mul_left m1 (by omega)
        have h2 : m1 * m < m * m := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
        omega
      omega
    · refine ⟨0, fun m _ h0 => hex ⟨m, h0⟩⟩
  obtain ⟨Ma, hMa⟩ := hone a
  obtain ⟨Mb, hMb⟩ := hone b
  exact ⟨max Ma Mb, fun m hm => ⟨hMa m (Nat.le_trans (Nat.le_max_left _ _) hm),
    hMb m (Nat.le_trans (Nat.le_max_right _ _) hm)⟩⟩

/-- Linearization `L(y, t, u) : Fin 16 → K` of `(y, t, u) ↦ pauliAction4 (g(t)) (h(u)) (p0 + sliceVec y) - p0`. -/
private def linMapL (im : K.Carrier) (y : Fin 10 → K.Carrier) (t u : Fin 3 → K.Carrier) : Fin 16 → K.Carrier :=
  let twoI := K.mul (twoK K) im
  let fourI := K.mul (twoK K) twoI
  let sixI := K.add fourI twoI
  fun idx =>
    match idx.val with
    | 0  => y 0
    | 4  => y 1
    | 8  => y 2
    | 12 => y 3
    | 1  => y 4
    | 2  => y 5
    | 3  => y 6
    | 5  => y 7
    | 10 => y 8
    | 15 => y 9
    | 6  => K.add (K.neg (K.mul fourI (t 2))) (K.mul twoI (u 2))       -- M_{01}: -4i t2 + 2i u2
    | 9  => K.add (K.mul twoI (t 2)) (K.neg (K.mul fourI (u 2)))       -- M_{10}:  2i t2 - 4i u2
    | 7  => K.add (K.mul sixI (t 1)) (K.neg (K.mul twoI (u 1)))        -- M_{02}:  6i t1 - 2i u1
    | 13 => K.add (K.neg (K.mul twoI (t 1))) (K.mul sixI (u 1))        -- M_{20}: -2i t1 + 6i u1
    | 11 => K.add (K.neg (K.mul sixI (t 0))) (K.mul fourI (u 0))       -- M_{12}: -6i t0 + 4i u0
    | 14 => K.add (K.mul fourI (t 0)) (K.neg (K.mul sixI (u 0)))       -- M_{21}:  4i t0 - 6i u0
    | _  => K.zero

/-- Surjectivity of `linMapL`: every `x : Fin 16 → K` has an explicit preimage `(y, t, u)`. -/
private theorem linMapL_surj (im : K.Carrier) (him : K.mul im im = K.neg K.one)
    (x : Fin 16 → K.Carrier) :
    ∃ (y : Fin 10 → K.Carrier) (t u : Fin 3 → K.Carrier), linMapL K im y t u = x := by
  -- Helper: solve `a*t + b*u = x1, b*t + a*u = x2` when `(a - b) * (a + b) ≠ 0`!
  have h2x2 : ∀ (a b x1 x2 : K.Carrier),
      subK K (K.mul a a) (K.mul b b) ≠ K.zero →
      ∃ t0 u0 : K.Carrier,
        K.add (K.mul a t0) (K.mul b u0) = x1 ∧ K.add (K.mul b t0) (K.mul a u0) = x2 := by
    intro a b x1 x2 hdet
    let dInv := K.inv (subK K (K.mul a a) (K.mul b b))
    let t0 := K.mul dInv (subK K (K.mul a x1) (K.mul b x2))
    let u0 := K.mul dInv (subK K (K.mul a x2) (K.mul b x1))
    refine ⟨t0, u0, ?_, ?_⟩
    · dsimp only [t0, u0, subK]
      rw [K.mul_comm a (K.mul dInv _), K.mul_assoc dInv, K.mul_comm b (K.mul dInv _), K.mul_assoc dInv, ← K.left_distrib]
      have hnum : K.add (K.mul (K.add (K.mul a x1) (K.neg (K.mul b x2))) a)
          (K.mul (K.add (K.mul a x2) (K.neg (K.mul b x1))) b) =
          K.mul (subK K (K.mul a a) (K.mul b b)) x1 := by
        dsimp only [subK]
        rw [right_distribK, right_distribK, right_distribK, neg_mulK, neg_mulK,
            K.mul_assoc a x1 a, K.mul_comm x1 a, ← K.mul_assoc a a x1,
            K.mul_assoc b x2 a, K.mul_comm x2 a, ← K.mul_assoc b a x2, K.mul_comm b a,
            K.mul_assoc a x2 b, K.mul_comm x2 b, ← K.mul_assoc a b x2,
            K.mul_assoc b x1 b, K.mul_comm x1 b, ← K.mul_assoc b b x1]
        rw [neg_mulK]
        have hcan : ∀ A B C : K.Carrier, K.add (K.add A (K.neg B)) (K.add B C) = K.add A C := by
          intro A B C; rw [K.add_assoc A, ← K.add_assoc (K.neg B) B C, neg_addK, K.zero_add]
        exact hcan _ _ _
      rw [hnum, ← K.mul_assoc, inv_mulK K hdet, K.one_mul]
    · dsimp only [t0, u0, subK]
      rw [K.mul_comm b (K.mul dInv _), K.mul_assoc dInv, K.mul_comm a (K.mul dInv _), K.mul_assoc dInv, ← K.left_distrib]
      have hnum : K.add (K.mul (K.add (K.mul a x1) (K.neg (K.mul b x2))) b)
          (K.mul (K.add (K.mul a x2) (K.neg (K.mul b x1))) a) =
          K.mul (subK K (K.mul a a) (K.mul b b)) x2 := by
        dsimp only [subK]
        rw [right_distribK, right_distribK, right_distribK, neg_mulK, neg_mulK,
            K.mul_assoc a x1 b, K.mul_comm x1 b, ← K.mul_assoc a b x1,
            K.mul_assoc b x2 b, K.mul_comm x2 b, ← K.mul_assoc b b x2,
            K.mul_assoc a x2 a, K.mul_comm x2 a, ← K.mul_assoc a a x2,
            K.mul_assoc b x1 a, K.mul_comm x1 a, ← K.mul_assoc b a x1, K.mul_comm b a]
        rw [neg_mulK]
        have hcan : ∀ A B C : K.Carrier, K.add (K.add B A) (K.add C (K.neg B)) = K.add C A := by
          intro A B C; rw [K.add_comm B A, K.add_assoc A B, K.add_comm C (K.neg B), ← K.add_assoc B (K.neg B) C, K.add_neg, K.zero_add, K.add_comm]
        exact hcan _ _ _
      rw [hnum, ← K.mul_assoc, inv_mulK K hdet, K.one_mul]
  let twoI := K.mul (twoK K) im
  let fourI := K.mul (twoK K) twoI
  let sixI := K.add fourI twoI
  have him_ne : im ≠ K.zero := by
    intro h0; rw [h0, zero_mulK] at him
    exact K.zero_ne_one (by have := congrArg K.neg him; rw [neg_zeroK, neg_negK] at this; exact this)
  have h2i_ne : twoI ≠ K.zero := mul_ne_zeroK K (two_ne_zeroK K) him_ne
  -- Compute determinants: (-4i)^2 - (2i)^2 = -12, (6i)^2 - (-2i)^2 = -32, (-6i)^2 - (4i)^2 = -20

  have hsq : ∀ (k1 k2 : Nat), k1 ≠ k2 →
      subK K (K.mul (K.mul (natCastRing K.zero K.one K.add k1) im) (K.mul (natCastRing K.zero K.one K.add k1) im))
             (K.mul (K.mul (natCastRing K.zero K.one K.add k2) im) (K.mul (natCastRing K.zero K.one K.add k2) im)) ≠ K.zero := by
    intro k1 k2 hne h0
    have heq := (sub_eq_zero_iffK K).mp h0
    have hmul : ∀ k : Nat, K.mul (K.mul (natCastRing K.zero K.one K.add k) im) (K.mul (natCastRing K.zero K.one K.add k) im) =
        K.neg (K.mul (natCastRing K.zero K.one K.add k) (natCastRing K.zero K.one K.add k)) := by
      intro k
      rw [K.mul_assoc (natCastRing K.zero K.one K.add k) im, ← K.mul_assoc im, K.mul_comm im,
          K.mul_assoc _ im im, him, mul_negK, mul_oneK, mul_negK]
    rw [hmul k1, hmul k2] at heq
    have hpos := congrArg K.neg heq
    rw [neg_negK, neg_negK] at hpos
    -- (n1 - n2)(n1 + n2) = 0
    have hnatMul : ∀ a b : Nat,
        K.mul (natCastRing K.zero K.one K.add a) (natCastRing K.zero K.one K.add b) =
          natCastRing K.zero K.one K.add (a * b) := by
      intro a b; induction a with
      | zero => simp only [natCastRing, Nat.zero_mul, zero_mulK]
      | succ a iha =>
        simp only [natCastRing, Nat.succ_mul]; rw [right_distribK, K.one_mul, iha]
        have hadd : ∀ u v : Nat, K.add (natCastRing K.zero K.one K.add u) (natCastRing K.zero K.one K.add v) =
            natCastRing K.zero K.one K.add (u + v) := by
          intro u v; induction v with
          | zero => simp only [natCastRing, Nat.add_zero, add_zeroK]
          | succ v ihv => change K.add (natCastRing K.zero K.one K.add u) (K.add (natCastRing K.zero K.one K.add v) K.one) = K.add (natCastRing K.zero K.one K.add (u + v)) K.one; rw [← K.add_assoc, ihv]
        exact hadd _ _
    rw [hnatMul, hnatMul] at hpos
    have hEq := natCast_injK K hpos
    have hlt_or : k1 < k2 ∨ k2 < k1 := by omega
    rcases hlt_or with h | h
    · have h1 : k1 * k1 ≤ k1 * k2 := Nat.mul_le_mul_left k1 (by omega)
      have h2 : k1 * k2 < k2 * k2 := Nat.mul_lt_mul_of_pos_right h (by omega)
      omega
    · have h1 : k2 * k2 ≤ k2 * k1 := Nat.mul_le_mul_left k2 (by omega)
      have h2 : k2 * k1 < k1 * k1 := Nat.mul_lt_mul_of_pos_right h (by omega)
      omega
  have h2eq : twoI = K.mul (natCastRing K.zero K.one K.add 2) im := by
    simp only [twoI, twoK, natCastRing, K.zero_add]
  have h4eq : fourI = K.mul (natCastRing K.zero K.one K.add 4) im := by
    dsimp only [fourI, twoI]
    rw [← K.mul_assoc]; congr 1
    simp only [twoK, natCastRing, K.zero_add]
    simp only [K.left_distrib, right_distribK, K.one_mul, K.add_assoc]
  have h6eq : sixI = K.mul (natCastRing K.zero K.one K.add 6) im := by
    dsimp only [sixI]; rw [h4eq, h2eq, ← right_distribK]; congr 1
    simp only [natCastRing, K.zero_add, K.add_assoc]
  have hdet2 : subK K (K.mul (K.neg fourI) (K.neg fourI)) (K.mul twoI twoI) ≠ K.zero := by
    rw [neg_mulK, mul_negK, neg_negK, h4eq, h2eq]; exact hsq 4 2 (by decide)
  have hdet1 : subK K (K.mul sixI sixI) (K.mul (K.neg twoI) (K.neg twoI)) ≠ K.zero := by
    rw [neg_mulK, mul_negK, neg_negK, h6eq, h2eq]; exact hsq 6 2 (by decide)
  have hdet0 : subK K (K.mul (K.neg sixI) (K.neg sixI)) (K.mul fourI fourI) ≠ K.zero := by
    rw [neg_mulK, mul_negK, neg_negK, h6eq, h4eq]; exact hsq 6 4 (by decide)
  obtain ⟨t2, u2, h6, h9⟩ := h2x2 (K.neg fourI) twoI (x 6) (x 9) hdet2
  obtain ⟨t1, u1, h7, h13⟩ := h2x2 sixI (K.neg twoI) (x 7) (x 13) hdet1
  obtain ⟨t0, u0, h11, h14⟩ := h2x2 (K.neg sixI) fourI (x 11) (x 14) hdet0
  let y : Fin 10 → K.Carrier := fun j =>
    match j.val with
    | 0 => x 0 | 1 => x 4 | 2 => x 8 | 3 => x 12
    | 4 => x 1 | 5 => x 2 | 6 => x 3
    | 7 => x 5 | 8 => x 10 | _ => x 15
  let t : Fin 3 → K.Carrier := fun j => match j.val with | 0 => t0 | 1 => t1 | _ => t2
  let u : Fin 3 → K.Carrier := fun j => match j.val with | 0 => u0 | 1 => u1 | _ => u2
  refine ⟨y, t, u, ?_⟩
  funext idx
  match idx with
  | ⟨0, _⟩  => rfl
  | ⟨1, _⟩  => rfl
  | ⟨2, _⟩  => rfl
  | ⟨3, _⟩  => rfl
  | ⟨4, _⟩  => rfl
  | ⟨5, _⟩  => rfl
  | ⟨6, _⟩ => change K.add (K.neg (K.mul fourI t2)) (K.mul twoI u2) = x 6; rw [← neg_mulK]; exact h6
  | ⟨7, _⟩ => change K.add (K.mul sixI t1) (K.neg (K.mul twoI u1)) = x 7; rw [← neg_mulK]; exact h7
  | ⟨8, _⟩  => rfl
  | ⟨9, _⟩ => change K.add (K.mul twoI t2) (K.neg (K.mul fourI u2)) = x 9; rw [← neg_mulK]; exact h9
  | ⟨10, _⟩ => rfl
  | ⟨11, _⟩ => change K.add (K.neg (K.mul sixI t0)) (K.mul fourI u0) = x 11; rw [← neg_mulK]; exact h11
  | ⟨12, _⟩ => rfl
  | ⟨13, _⟩ => change K.add (K.neg (K.mul twoI t1)) (K.mul sixI u1) = x 13; rw [← neg_mulK]; exact h13
  | ⟨14, _⟩ => change K.add (K.mul fourI t0) (K.neg (K.mul sixI u0)) = x 14; rw [← neg_mulK]; exact h14
  | ⟨15, _⟩ => rfl
  | ⟨_ + 16, h⟩ => omega

private theorem pauliAction4_at_slice (im : K.Carrier) (him : K.mul im im = K.neg K.one)
    (g h : GL2 K) (y : Fin 10 → K.Carrier) :
    (pauliAction4 K im g h (sliceVec K y) 0 = y 0) ∧
    (∀ a : Fin 3, pauliAction4 K im g h (sliceVec K y) (pidx a.succ 0) =
      finSum K.zero K.add 3 (fun r => K.mul (AdMat K im g a r) (y ⟨r.val + 1, by omega⟩))) ∧
    (∀ b : Fin 3, pauliAction4 K im g h (sliceVec K y) (pidx 0 b.succ) =
      finSum K.zero K.add 3 (fun s => K.mul (AdMat K im h b s) (y ⟨s.val + 4, by omega⟩))) ∧
    (∀ a b : Fin 3, pauliAction4 K im g h (sliceVec K y) (pidx a.succ b.succ) =
      finSum K.zero K.add 3 (fun r =>
        K.mul (K.mul (AdMat K im g a r) (AdMat K im h b r)) (y ⟨r.val + 7, by omega⟩))) := by
  have hp : ∀ (p q : Fin 4), pauliAction4 K im g h (sliceVec K y) (pidx p q) =
      finSum K.zero K.add 4 fun r => finSum K.zero K.add 4 fun s =>
        K.mul (K.mul (Ad4 K im g p r) (Ad4 K im h q s)) (sliceVec K y (pidx r s)) := by
    intro p q; unfold pauliAction4
    have hc := pidx_coords p q
    have hp' : (⟨(pidx p q).val / 4, by omega⟩ : Fin 4) = p := Fin.ext hc.1
    have hq' : (⟨(pidx p q).val % 4, by omega⟩ : Fin 4) = q := Fin.ext hc.2
    simp only [hp', hq']
  refine ⟨?_, ?_, ?_, ?_⟩
  · change pauliAction4 K im g h (sliceVec K y) (pidx 0 0) = y 0
    rw [hp 0 0]
    rw [finSum_single K 0 _ (fun r hr => finSum_zero K 4 _ (fun s => by
      rw [ad4_zero_row K im him g r, if_neg hr, zero_mulK, zero_mulK]))]
    rw [finSum_single K 0 _ (fun s hs => by
      rw [ad4_zero_row K im him h s, if_neg hs, mul_zeroK, zero_mulK])]
    rw [ad4_zero_row K im him g 0, ad4_zero_row K im him h 0, if_pos rfl, K.one_mul, K.one_mul]; rfl
  · intro a
    rw [hp a.succ 0, finSum_fin0_succ]
    rw [ad4_zero_col K im him g a.succ, if_neg (Fin.succ_ne_zero a)]
    rw [finSum_zero K 4 _ (fun s => by rw [zero_mulK, zero_mulK]), K.zero_add]
    apply finSum_congr K; intro r
    rw [finSum_single K 0 _ (fun s hs => by
      rw [ad4_zero_row K im him h s, if_neg hs, mul_zeroK, zero_mulK])]
    rw [ad4_zero_row K im him h 0, if_pos rfl, mul_oneK]
    congr 1; match r with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
  · intro b
    rw [hp 0 b.succ]
    rw [finSum_single K 0 _ (fun r hr => finSum_zero K 4 _ (fun s => by
      rw [ad4_zero_row K im him g r, if_neg hr, zero_mulK, zero_mulK]))]
    rw [ad4_zero_row K im him g 0, if_pos rfl, finSum_fin0_succ]
    rw [ad4_zero_col K im him h b.succ, if_neg (Fin.succ_ne_zero b), mul_zeroK, zero_mulK, K.zero_add]
    apply finSum_congr K; intro s
    rw [K.one_mul]; congr 1
    match s with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
  · intro a b
    rw [hp a.succ b.succ, finSum_fin0_succ]
    rw [ad4_zero_col K im him g a.succ, if_neg (Fin.succ_ne_zero a)]
    rw [finSum_zero K 4 _ (fun s => by rw [zero_mulK, zero_mulK]), K.zero_add]
    apply finSum_congr K; intro r
    rw [finSum_fin0_succ]
    rw [ad4_zero_col K im him h b.succ, if_neg (Fin.succ_ne_zero b), mul_zeroK, zero_mulK, K.zero_add]
    rw [finSum_single K r _ (fun s hs => by
      have hsv : sliceVec K y (pidx r.succ s.succ) = K.zero := by
        unfold sliceVec pidx
        match r, s with
        | ⟨0, _⟩, ⟨0, _⟩ => exact absurd (Fin.ext rfl) hs
        | ⟨1, _⟩, ⟨1, _⟩ => exact absurd (Fin.ext rfl) hs
        | ⟨2, _⟩, ⟨2, _⟩ => exact absurd (Fin.ext rfl) hs
        | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨0, _⟩
        | ⟨1, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ => rfl
      rw [hsv, mul_zeroK])]
    congr 1; match r with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl

/-- Helper: `MvPoly.eval` of a `finSum` of polynomials in `MvPoly K 1`. -/
private theorem eval_finSum_poly {n L : Nat} (F : Fin L → MvPoly K n) (x : Fin n → K.Carrier) :
    MvPoly.eval (finSum (MvPoly.zero K n) MvPoly.add L F) x =
      finSum K.zero K.add L (fun j => MvPoly.eval (F j) x) := by
  induction L with
  | zero => exact MvPoly.eval_zero K x
  | succ L ihL => simp only [finSum, MvPoly.eval_add, ihL]

private theorem coeff_finSum_poly {n L : Nat} (F : Fin L → MvPoly K n) (e : Fin n → Nat) :
    (finSum (MvPoly.zero K n) MvPoly.add L F).coeff e =
      finSum K.zero K.add L (fun j => (F j).coeff e) := by
  induction L with
  | zero => rfl
  | succ L ihL => simp only [finSum, MvPoly.add, ihL]

private theorem coeff_boxSum_poly {m n D : Nat} (F : (Fin m → Nat) → MvPoly K n) (α : Fin n → Nat) :
    (boxSum (MvPoly.zero K n) MvPoly.add m D F).coeff α =
      boxSum K.zero K.add m D (fun e => (F e).coeff α) := by
  induction m with
  | zero => rfl
  | succ m ihm =>
    simp only [boxSum]
    rw [coeff_finSum_poly]
    exact finSum_congr K (fun k => ihm _)

/-- **Theorem (Diagonal Slice Injectivity)**:
    Any `PGL₂ × PGL₂`-invariant polynomial in Pauli coordinates that vanishes on the
    10-dimensional diagonal slice `(s, v, w, diag(M))` is identically zero. -/
private theorem sliceMap_inj_on_pauliInv (im : K.Carrier) (him : K.mul im im = K.neg K.one)
    (f : MvPoly K 16) (hf : PauliInv K im f) (hslice : slicePoly K f = MvPoly.zero K 10) :
    f = MvPoly.zero K 16 := by
  by_contra hne
  -- Shift `f` to base point `p0 = sliceVec p0_10`: `F(z) = f(p0 + z)`
  let p0 : Fin 16 → K.Carrier := sliceVec K (p0_10 K)
  let F : MvPoly K 16 := MvPoly.evalSubst f fun i =>
    MvPoly.add (MvPoly.const K 16 (p0 i)) (MvPoly.X K 16 i)
  have hFeval : ∀ z : Fin 16 → K.Carrier, MvPoly.eval F z = MvPoly.eval f (fun i => K.add (p0 i) (z i)) := by
    intro z; dsimp only [F]; rw [MvPoly.eval_evalSubst]
    congr 1; funext i; rw [MvPoly.eval_add, MvPoly.eval_const, MvPoly.eval_X]
  have hFne : F ≠ MvPoly.zero K 16 := by
    intro hF0; apply hne
    apply MvPoly.eq_of_eval_eq K; intro x
    rw [MvPoly.eval_zero]
    have h1 := congrArg (fun q => MvPoly.eval q (fun i => subK K (x i) (p0 i))) hF0
    rw [hFeval, MvPoly.eval_zero] at h1
    have hback : (fun i => K.add (p0 i) (subK K (x i) (p0 i))) = x := funext fun i => by
      dsimp only [subK]; rw [K.add_comm (x i), ← K.add_assoc, K.add_neg, K.zero_add]
    rw [hback] at h1; exact h1
  -- Find minimum degree `k` where `F` has a nonzero coefficient
  have hex_nz : ∃ d : Nat, ∃ e : Fin 16 → Nat, totalDeg e = d ∧ F.coeff e ≠ K.zero := by
    by_contra hno; apply hFne; apply MvPoly.ext K; intro e
    by_contra hc; exact hno ⟨totalDeg e, e, rfl, hc⟩
  -- Well-ordering on `Nat` gives minimum `k`
  have hmin : ∃ k : Nat, (∃ e : Fin 16 → Nat, totalDeg e = k ∧ F.coeff e ≠ K.zero) ∧
      (∀ e : Fin 16 → Nat, totalDeg e < k → F.coeff e = K.zero) := by
    have hwo : ∀ n : Nat, (∃ e : Fin 16 → Nat, totalDeg e = n ∧ F.coeff e ≠ K.zero) →
        ∃ k : Nat, (∃ e : Fin 16 → Nat, totalDeg e = k ∧ F.coeff e ≠ K.zero) ∧
          (∀ e : Fin 16 → Nat, totalDeg e < k → F.coeff e = K.zero) := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro hn
        by_cases hlt : ∃ m : Nat, m < n ∧ ∃ e : Fin 16 → Nat, totalDeg e = m ∧ F.coeff e ≠ K.zero
        · obtain ⟨m, hmn, hm⟩ := hlt; exact ih m hmn hm
        · refine ⟨n, hn, fun e he => ?_⟩
          by_contra hc; exact hlt ⟨totalDeg e, he, e, rfl, hc⟩
    obtain ⟨d, hd⟩ := hex_nz; exact hwo d hd
  obtain ⟨k, ⟨e0, he0_deg, he0_nz⟩, hF_low⟩ := hmin
  let D : Nat := Classical.choose F.hasDegBound
  have hFD : ∀ e, D < totalDeg e → F.coeff e = K.zero := Classical.choose_spec F.hasDegBound
  have hkD : k ≤ D := by
    by_contra hgt; exact he0_nz (hFD e0 (by omega))
  -- Define homogeneous degree-`k` part `gk` of `F`
  let gk : MvPoly K 16 :=
    ⟨fun e => if totalDeg e = k then F.coeff e else K.zero,
     ⟨D, fun e he => by rw [if_neg (by omega)]⟩⟩
  have hgk_ne : gk ≠ MvPoly.zero K 16 := by
    intro h0
    have hc := congrArg (fun q => q.coeff e0) h0
    simp only [gk, MvPoly.zero, if_pos he0_deg] at hc
    exact he0_nz hc
  -- Prove `eval gk x = 0` for all `x : Fin 16 → K`, using `linMapL_surj` and the univariate curve!
  have hgk_zero : ∀ x : Fin 16 → K.Carrier, MvPoly.eval gk x = K.zero := by
    intro x
    obtain ⟨y, t, u, hLxy⟩ := linMapL_surj K im him x
    rw [← hLxy]
    -- Build the univariate curve polynomials in `MvPoly K 1`
    let Q1 : MvPoly K 1 := uniDeg4 K K.one K.zero (K.neg (dot3 K t t)) K.zero K.zero
    let Q2 : MvPoly K 1 := uniDeg4 K K.one K.zero (K.neg (dot3 K u u)) K.zero K.zero
    let Q : MvPoly K 1 := MvPoly.mul Q1 Q2
    have hQ1_eval : ∀ lam, MvPoly.eval Q1 (fun _ => lam) =
        subK K K.one (dot3 K (fun a => K.mul lam (t a)) (fun a => K.mul lam (t a))) := by
      intro lam; dsimp only [Q1]; rw [uniDeg4_eval]
      simp only [zero_mulK, add_zeroK]
      unfold subK dot3
      congr 1
      have hdot : finSum K.zero K.add 3 (fun a => K.mul (K.mul lam (t a)) (K.mul lam (t a))) =
          K.mul (powRing K.one K.mul lam 2) (finSum K.zero K.add 3 (fun a => K.mul (t a) (t a))) := by
        rw [← finSum_smul]; apply finSum_congr K; intro a
        simp only [powRing, K.one_mul]
        rw [K.mul_assoc lam (t a), ← K.mul_assoc (t a) lam (t a), K.mul_comm (t a) lam,
            K.mul_assoc lam (t a) (t a), ← K.mul_assoc lam lam]
      rw [hdot, K.mul_comm (powRing K.one K.mul lam 2), neg_mulK]
    have hQ2_eval : ∀ lam, MvPoly.eval Q2 (fun _ => lam) =
        subK K K.one (dot3 K (fun a => K.mul lam (u a)) (fun a => K.mul lam (u a))) := by
      intro lam; dsimp only [Q2]; rw [uniDeg4_eval]
      simp only [zero_mulK, add_zeroK]
      unfold subK dot3
      congr 1
      have hdot : finSum K.zero K.add 3 (fun a => K.mul (K.mul lam (u a)) (K.mul lam (u a))) =
          K.mul (powRing K.one K.mul lam 2) (finSum K.zero K.add 3 (fun a => K.mul (u a) (u a))) := by
        rw [← finSum_smul]; apply finSum_congr K; intro a
        simp only [powRing, K.one_mul]
        rw [K.mul_assoc lam (u a), ← K.mul_assoc (u a) lam (u a), K.mul_comm (u a) lam,
            K.mul_assoc lam (u a) (u a), ← K.mul_assoc lam lam]
      rw [hdot, K.mul_comm (powRing K.one K.mul lam 2), neg_mulK]
    have hQ_c0 : Q.coeff (fun _ => 0) = K.one := by
      have h := (uni_mul_coeff_vanish K Q1 Q2 0 0 (fun _ hk => by omega) (fun _ hk => by omega)).2
      simpa only [Q, Q1, Q2, uniDeg4, mkUni, K.one_mul] using h
    have hQ_c1 : Q.coeff (fun _ => 1) = K.zero := by
      have hc1 : Q.coeff (fun _ => 1) =
          K.add (K.mul (Q1.coeff (fun _ => 0)) (Q2.coeff (fun _ => 1)))
                (K.mul (Q1.coeff (fun _ => 1)) (Q2.coeff (fun _ => 0))) := by
        dsimp only [Q, MvPoly.mul, subBoxSum]; rw [finSum2]; rfl
      rw [hc1]
      have h1 : Q1.coeff (fun _ => 1) = K.zero := rfl
      have h2 : Q2.coeff (fun _ => 1) = K.zero := rfl
      rw [h1, h2, mul_zeroK, zero_mulK, K.zero_add]
    let N1 : Fin 3 → Fin 3 → MvPoly K 1 := fun r b =>
      uniDeg4 K (if r = b then K.one else K.zero)
        (K.mul (K.mul (twoK K) im) (finSum K.zero K.add 3 (fun l => K.mul (eps3 K l b r) (t l))))
        (K.add (if r = b then dot3 K t t else K.zero) (K.neg (K.mul (twoK K) (K.mul (t r) (t b)))))
        K.zero K.zero
    let N2 : Fin 3 → Fin 3 → MvPoly K 1 := fun r b =>
      uniDeg4 K (if r = b then K.one else K.zero)
        (K.mul (K.mul (twoK K) im) (finSum K.zero K.add 3 (fun l => K.mul (eps3 K l b r) (u l))))
        (K.add (if r = b then dot3 K u u else K.zero) (K.neg (K.mul (twoK K) (K.mul (u r) (u b)))))
        K.zero K.zero
    have hN_eval : ∀ (v : Fin 3 → K.Carrier) (r b : Fin 3) (lam : K.Carrier),
        MvPoly.eval (uniDeg4 K (if r = b then K.one else K.zero)
          (K.mul (K.mul (twoK K) im) (finSum K.zero K.add 3 (fun l => K.mul (eps3 K l b r) (v l))))
          (K.add (if r = b then dot3 K v v else K.zero) (K.neg (K.mul (twoK K) (K.mul (v r) (v b)))))
          K.zero K.zero) (fun _ => lam) =
        cayleyNum K im (fun a => K.mul lam (v a)) r b := by
      intro v r b lam; rw [uniDeg4_eval]; simp only [zero_mulK, add_zeroK]
      unfold cayleyNum
      have hdot : dot3 K (fun a => K.mul lam (v a)) (fun a => K.mul lam (v a)) =
          K.mul (dot3 K v v) (powRing K.one K.mul lam 2) := by
        unfold dot3; rw [← finSum_mul_right]; apply finSum_congr K; intro a
        simp only [powRing, K.one_mul]
        rw [K.mul_assoc lam (v a), ← K.mul_assoc (v a) lam (v a), K.mul_comm (v a) lam,
            K.mul_assoc lam (v a) (v a), ← K.mul_assoc lam lam, K.mul_comm (K.mul lam lam)]
      have hprod : K.mul (twoK K) (K.mul (K.mul lam (v r)) (K.mul lam (v b))) =
          K.mul (K.mul (twoK K) (K.mul (v r) (v b))) (powRing K.one K.mul lam 2) := by
        simp only [powRing, K.one_mul]
        rw [K.mul_assoc lam (v r), ← K.mul_assoc (v r) lam (v b), K.mul_comm (v r) lam,
            K.mul_assoc lam (v r) (v b), ← K.mul_assoc lam lam, K.mul_comm (K.mul lam lam), ← K.mul_assoc]
      have hlin : K.mul (K.mul (twoK K) im) (finSum K.zero K.add 3 (fun l => K.mul (eps3 K l b r) (K.mul lam (v l)))) =
          K.mul (K.mul (K.mul (twoK K) im) (finSum K.zero K.add 3 (fun l => K.mul (eps3 K l b r) (v l)))) lam := by
        rw [K.mul_assoc (K.mul (twoK K) im), ← finSum_mul_right]; congr 1; apply finSum_congr K; intro l
        rw [K.mul_assoc, K.mul_comm lam (v l)]
      rw [hdot, hprod, hlin]
      have hdist : K.mul (K.add (if r = b then dot3 K v v else K.zero)
          (K.neg (K.mul (twoK K) (K.mul (v r) (v b))))) (powRing K.one K.mul lam 2) =
        K.add (K.mul (if r = b then dot3 K v v else K.zero) (powRing K.one K.mul lam 2))
          (K.neg (K.mul (K.mul (twoK K) (K.mul (v r) (v b))) (powRing K.one K.mul lam 2))) := by
        rw [right_distribK, neg_mulK]
      rw [hdist]
      -- Rearrange `(δ + L) + (δ*dot*λ² - 2*v_r*v_b*λ²) = ((δ + δ*dot*λ²) - 2*v_r*v_b*λ²) + L`
      have hre : ∀ A B C D : K.Carrier, K.add (K.add A B) (K.add C D) = K.add (K.add (K.add A C) D) B := by
        intro A B C D
        rw [K.add_assoc A B, K.add_comm B (K.add C D), ← K.add_assoc A (K.add C D), ← K.add_assoc A C D]
      rw [hre]; congr 1; congr 1
      by_cases hrb : r = b
      · rw [if_pos hrb, if_pos hrb, if_pos hrb]
      · rw [if_neg hrb, if_neg hrb, if_neg hrb, zero_mulK, K.zero_add]
    -- Define the 16 coordinate polynomials `Z : Fin 16 → MvPoly K 1`
    let Yp : Fin 10 → MvPoly K 1 := fun j => uniDeg4 K (p0_10 K j) (y j) K.zero K.zero K.zero
    let Zv : Fin 3 → MvPoly K 1 := fun a =>
      MvPoly.mul Q2 (finSum (MvPoly.zero K 1) MvPoly.add 3 (fun r =>
        MvPoly.mul (N1 a r) (uniDeg4 K K.zero (y ⟨r.val + 1, by omega⟩) K.zero K.zero K.zero)))
    let Zw : Fin 3 → MvPoly K 1 := fun b =>
      MvPoly.mul Q1 (finSum (MvPoly.zero K 1) MvPoly.add 3 (fun s =>
        MvPoly.mul (N2 b s) (uniDeg4 K K.zero (y ⟨s.val + 4, by omega⟩) K.zero K.zero K.zero)))
    let ZM : Fin 3 → Fin 3 → MvPoly K 1 := fun a b =>
      MvPoly.add
        (finSum (MvPoly.zero K 1) MvPoly.add 3 (fun r =>
          MvPoly.mul (MvPoly.mul (N1 a r) (N2 b r)) (Yp ⟨r.val + 7, by omega⟩)))
        (MvPoly.smul (K.neg (p0 (pidx a.succ b.succ))) Q)
    let Z : Fin 16 → MvPoly K 1 := fun idx =>
      match idx.val with
      | 0 => MvPoly.mul Q (uniDeg4 K K.zero (y 0) K.zero K.zero K.zero)
      | 1 => Zw 0 | 2 => Zw 1 | 3 => Zw 2
      | 4 => Zv 0 | 8 => Zv 1 | 12 => Zv 2
      | 5 => ZM 0 0 | 6 => ZM 0 1 | 7 => ZM 0 2
      | 9 => ZM 1 0 | 10 => ZM 1 1 | 11 => ZM 1 2
      | 13 => ZM 2 0 | 14 => ZM 2 1 | 15 => ZM 2 2
      | _ => MvPoly.zero K 1
    -- Property 1: `(Z idx).coeff 0 = 0` for all `idx : Fin 16`
    have hZ0 : ∀ idx : Fin 16, (Z idx).coeff (fun _ => 0) = K.zero := by
      have hc0_mul : ∀ A B : MvPoly K 1, (MvPoly.mul A B).coeff (fun _ => 0) =
          K.mul (A.coeff (fun _ => 0)) (B.coeff (fun _ => 0)) := fun A B =>
        (uni_mul_coeff_vanish K A B 0 0 (fun _ hk => by omega) (fun _ hk => by omega)).2
      have hZ0_s : (MvPoly.mul Q (uniDeg4 K K.zero (y 0) K.zero K.zero K.zero)).coeff (fun _ => 0) = K.zero := by
        rw [hc0_mul]; exact mul_zeroK K _
      have hZ0_v : ∀ a : Fin 3, (Zv a).coeff (fun _ => 0) = K.zero := by
        intro a; dsimp only [Zv]; rw [hc0_mul, coeff_finSum_poly]
        rw [finSum_zero K 3 _ (fun r => by rw [hc0_mul]; exact mul_zeroK K _), mul_zeroK]
      have hZ0_w : ∀ b : Fin 3, (Zw b).coeff (fun _ => 0) = K.zero := by
        intro b; dsimp only [Zw]; rw [hc0_mul, coeff_finSum_poly]
        rw [finSum_zero K 3 _ (fun s => by rw [hc0_mul]; exact mul_zeroK K _), mul_zeroK]
      have hZ0_M : ∀ a b : Fin 3, (ZM a b).coeff (fun _ => 0) = K.zero := by
        intro a b; dsimp only [ZM, MvPoly.add, MvPoly.smul]
        rw [coeff_finSum_poly, hQ_c0, mul_oneK, finSum3]
        simp only [hc0_mul]
        match a, b with
        | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
        | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
        | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ =>
          dsimp [N1, N2, Yp, uniDeg4, mkUni, p0, sliceVec, p0_10, pidx]
          simp only [K.one_mul, mul_zeroK, zero_mulK, K.zero_add, add_zeroK, neg_zeroK]
          try exact K.add_neg _
      intro idx
      match idx with
      | ⟨0, _⟩ => exact hZ0_s
      | ⟨1, _⟩ => exact hZ0_w 0 | ⟨2, _⟩ => exact hZ0_w 1 | ⟨3, _⟩ => exact hZ0_w 2
      | ⟨4, _⟩ => exact hZ0_v 0 | ⟨8, _⟩ => exact hZ0_v 1 | ⟨12, _⟩ => exact hZ0_v 2
      | ⟨5, _⟩ => exact hZ0_M 0 0 | ⟨6, _⟩ => exact hZ0_M 0 1 | ⟨7, _⟩ => exact hZ0_M 0 2
      | ⟨9, _⟩ => exact hZ0_M 1 0 | ⟨10, _⟩ => exact hZ0_M 1 1 | ⟨11, _⟩ => exact hZ0_M 1 2
      | ⟨13, _⟩ => exact hZ0_M 2 0 | ⟨14, _⟩ => exact hZ0_M 2 1 | ⟨15, _⟩ => exact hZ0_M 2 2
      | ⟨_ + 16, h⟩ => omega
    -- Property 2: `(Z idx).coeff 1 = linMapL K im y t u idx` for all `idx : Fin 16`
    have hZ1 : ∀ idx : Fin 16, (Z idx).coeff (fun _ => 1) = linMapL K im y t u idx := by
      have hc1_mul : ∀ A B : MvPoly K 1, (MvPoly.mul A B).coeff (fun _ => 1) =
          K.add (K.mul (A.coeff (fun _ => 0)) (B.coeff (fun _ => 1)))
                (K.mul (A.coeff (fun _ => 1)) (B.coeff (fun _ => 0))) := by
        intro A B; dsimp only [MvPoly.mul, subBoxSum]; rw [finSum2]
        simp only [Fin.val_zero, Fin.val_one]
        congr 1
        · congr 1
          · congr 1; funext i; cases i using Fin.cases with | zero => rfl | succ s => exact Fin.elim0 s
          · congr 1; funext i; cases i using Fin.cases with | zero => rfl | succ s => exact Fin.elim0 s
        · congr 1
          · congr 1; funext i; cases i using Fin.cases with | zero => rfl | succ s => exact Fin.elim0 s
          · congr 1; funext i; cases i using Fin.cases with | zero => rfl | succ s => exact Fin.elim0 s
      have hc0_mul : ∀ A B : MvPoly K 1, (MvPoly.mul A B).coeff (fun _ => 0) =
          K.mul (A.coeff (fun _ => 0)) (B.coeff (fun _ => 0)) := fun A B =>
        (uni_mul_coeff_vanish K A B 0 0 (fun _ hk => by omega) (fun _ hk => by omega)).2
      have hZ1_s : (MvPoly.mul Q (uniDeg4 K K.zero (y 0) K.zero K.zero K.zero)).coeff (fun _ => 1) = y 0 := by
        rw [hc1_mul, hQ_c0, hQ_c1]
        have h0 : (uniDeg4 K K.zero (y 0) K.zero K.zero K.zero).coeff (fun _ => 0) = K.zero := rfl
        have h1 : (uniDeg4 K K.zero (y 0) K.zero K.zero K.zero).coeff (fun _ => 1) = y 0 := rfl
        rw [h0, h1, K.one_mul, zero_mulK, add_zeroK]
      have hZ1_v : ∀ a : Fin 3, (Zv a).coeff (fun _ => 1) = y ⟨a.val + 1, by omega⟩ := by
        intro a; dsimp only [Zv]
        rw [hc1_mul, coeff_finSum_poly, coeff_finSum_poly, finSum3, finSum3]
        simp only [hc0_mul, hc1_mul]
        match a with
        | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ =>
          dsimp [Q2, N1, uniDeg4, mkUni]
          simp only [K.one_mul, mul_zeroK, zero_mulK, K.zero_add, add_zeroK]
      have hZ1_w : ∀ b : Fin 3, (Zw b).coeff (fun _ => 1) = y ⟨b.val + 4, by omega⟩ := by
        intro b; dsimp only [Zw]
        rw [hc1_mul, coeff_finSum_poly, coeff_finSum_poly, finSum3, finSum3]
        simp only [hc0_mul, hc1_mul]
        match b with
        | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ =>
          dsimp [Q1, N2, uniDeg4, mkUni]
          simp only [K.one_mul, mul_zeroK, zero_mulK, K.zero_add, add_zeroK]
      have hZ1_M_diag : ∀ a : Fin 3, (ZM a a).coeff (fun _ => 1) = y ⟨a.val + 7, by omega⟩ := by
        intro a; dsimp only [ZM, MvPoly.add, MvPoly.smul]
        rw [coeff_finSum_poly, hQ_c1, mul_zeroK, add_zeroK, finSum3]
        simp only [hc0_mul, hc1_mul]
        match a with
        | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ =>
          dsimp [N1, N2, Yp, uniDeg4, mkUni]
          rw [finSum3, finSum3, finSum3, finSum3, finSum3, finSum3]
          dsimp [eps3]
          simp only [K.one_mul, mul_oneK, mul_zeroK, zero_mulK, K.zero_add, add_zeroK]
      have hZ1_M_off : ∀ a b : Fin 3, a ≠ b →
          (ZM a b).coeff (fun _ => 1) = linMapL K im y t u (pidx a.succ b.succ) := by
        have hp7 : p0_10 K 7 = K.one := rfl
        have hp8 : p0_10 K 8 = twoK K := rfl
        have hp9 : p0_10 K 9 = K.add (twoK K) K.one := rfl
        have h2 : ∀ c : K.Carrier, K.mul (K.mul (K.mul (twoK K) im) c) (twoK K) =
            K.mul (K.mul (twoK K) (K.mul (twoK K) im)) c := fun c => by
          rw [K.mul_comm _ (twoK K), ← K.mul_assoc]
        have h3 : ∀ c : K.Carrier, K.mul (K.mul (K.mul (twoK K) im) c) (K.add (twoK K) K.one) =
            K.mul (K.add (K.mul (twoK K) (K.mul (twoK K) im)) (K.mul (twoK K) im)) c := fun c => by
          rw [K.left_distrib (K.mul (K.mul (twoK K) im) c), mul_oneK, h2, ← right_distribK]
        intro a b hab; dsimp only [ZM, MvPoly.add, MvPoly.smul]
        rw [coeff_finSum_poly, hQ_c1, mul_zeroK, add_zeroK, finSum3]
        simp only [hc0_mul, hc1_mul]
        match a, b with
        | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => exact absurd rfl hab
        | ⟨0, _⟩, ⟨1, _⟩ =>
          have hL : linMapL K im y t u (pidx (0 : Fin 3).succ (1 : Fin 3).succ) =
            K.add (K.neg (K.mul (K.mul (twoK K) (K.mul (twoK K) im)) (t 2))) (K.mul (K.mul (twoK K) im) (u 2)) := rfl
          refine Eq.trans ?_ hL.symm; dsimp [N1, N2, Yp, uniDeg4, mkUni]
          rw [finSum3, finSum3, finSum3, finSum3, finSum3, finSum3]; dsimp [eps3]
          simp only [hp7, hp8, hp9, K.one_mul, mul_oneK, mul_zeroK, zero_mulK, K.zero_add, add_zeroK,
            mul_negK, neg_mulK, neg_zeroK, h2]
          exact K.add_comm _ _
        | ⟨1, _⟩, ⟨0, _⟩ =>
          have hL : linMapL K im y t u (pidx (1 : Fin 3).succ (0 : Fin 3).succ) =
            K.add (K.mul (K.mul (twoK K) im) (t 2)) (K.neg (K.mul (K.mul (twoK K) (K.mul (twoK K) im)) (u 2))) := rfl
          refine Eq.trans ?_ hL.symm; dsimp [N1, N2, Yp, uniDeg4, mkUni]
          rw [finSum3, finSum3, finSum3, finSum3, finSum3, finSum3]; dsimp [eps3]
          simp only [hp7, hp8, hp9, K.one_mul, mul_oneK, mul_zeroK, zero_mulK, K.zero_add, add_zeroK,
            mul_negK, neg_mulK, h2]
        | ⟨0, _⟩, ⟨2, _⟩ =>
          have hL : linMapL K im y t u (pidx (0 : Fin 3).succ (2 : Fin 3).succ) =
            K.add (K.mul (K.add (K.mul (twoK K) (K.mul (twoK K) im)) (K.mul (twoK K) im)) (t 1))
                  (K.neg (K.mul (K.mul (twoK K) im) (u 1))) := rfl
          refine Eq.trans ?_ hL.symm; dsimp [N1, N2, Yp, uniDeg4, mkUni]
          rw [finSum3, finSum3, finSum3, finSum3, finSum3, finSum3]; dsimp [eps3]
          simp only [hp7, hp8, hp9, K.one_mul, mul_oneK, mul_zeroK, zero_mulK, K.zero_add, add_zeroK,
            mul_negK, neg_mulK, h3]
          exact K.add_comm _ _
        | ⟨2, _⟩, ⟨0, _⟩ =>
          have hL : linMapL K im y t u (pidx (2 : Fin 3).succ (0 : Fin 3).succ) =
            K.add (K.neg (K.mul (K.mul (twoK K) im) (t 1)))
                  (K.mul (K.add (K.mul (twoK K) (K.mul (twoK K) im)) (K.mul (twoK K) im)) (u 1)) := rfl
          refine Eq.trans ?_ hL.symm; dsimp [N1, N2, Yp, uniDeg4, mkUni]
          rw [finSum3, finSum3, finSum3, finSum3, finSum3, finSum3]; dsimp [eps3]
          simp only [hp7, hp8, hp9, K.one_mul, mul_oneK, mul_zeroK, zero_mulK, K.zero_add, add_zeroK,
            mul_negK, neg_mulK, neg_zeroK, h3]
        | ⟨1, _⟩, ⟨2, _⟩ =>
          have hL : linMapL K im y t u (pidx (1 : Fin 3).succ (2 : Fin 3).succ) =
            K.add (K.neg (K.mul (K.add (K.mul (twoK K) (K.mul (twoK K) im)) (K.mul (twoK K) im)) (t 0)))
                  (K.mul (K.mul (twoK K) (K.mul (twoK K) im)) (u 0)) := rfl
          refine Eq.trans ?_ hL.symm; dsimp [N1, N2, Yp, uniDeg4, mkUni]
          rw [finSum3, finSum3, finSum3, finSum3, finSum3, finSum3]; dsimp [eps3]
          simp only [hp7, hp8, hp9, K.one_mul, mul_oneK, mul_zeroK, zero_mulK, K.zero_add, add_zeroK,
            mul_negK, neg_mulK, neg_zeroK, h2, h3]
          exact K.add_comm _ _
        | ⟨2, _⟩, ⟨1, _⟩ =>
          have hL : linMapL K im y t u (pidx (2 : Fin 3).succ (1 : Fin 3).succ) =
            K.add (K.mul (K.mul (twoK K) (K.mul (twoK K) im)) (t 0))
                  (K.neg (K.mul (K.add (K.mul (twoK K) (K.mul (twoK K) im)) (K.mul (twoK K) im)) (u 0))) := rfl
          refine Eq.trans ?_ hL.symm; dsimp [N1, N2, Yp, uniDeg4, mkUni]
          rw [finSum3, finSum3, finSum3, finSum3, finSum3, finSum3]; dsimp [eps3]
          simp only [hp7, hp8, hp9, K.one_mul, mul_oneK, mul_zeroK, zero_mulK, K.zero_add, add_zeroK,
            mul_negK, neg_mulK, h2, h3]
      intro idx
      match idx with
      | ⟨0, _⟩ => exact hZ1_s
      | ⟨1, _⟩ => exact hZ1_w 0 | ⟨2, _⟩ => exact hZ1_w 1 | ⟨3, _⟩ => exact hZ1_w 2
      | ⟨4, _⟩ => exact hZ1_v 0 | ⟨8, _⟩ => exact hZ1_v 1 | ⟨12, _⟩ => exact hZ1_v 2
      | ⟨5, _⟩ => exact hZ1_M_diag 0 | ⟨10, _⟩ => exact hZ1_M_diag 1 | ⟨15, _⟩ => exact hZ1_M_diag 2
      | ⟨6, _⟩ => exact hZ1_M_off 0 1 (by decide) | ⟨7, _⟩ => exact hZ1_M_off 0 2 (by decide)
      | ⟨9, _⟩ => exact hZ1_M_off 1 0 (by decide) | ⟨11, _⟩ => exact hZ1_M_off 1 2 (by decide)
      | ⟨13, _⟩ => exact hZ1_M_off 2 0 (by decide) | ⟨14, _⟩ => exact hZ1_M_off 2 1 (by decide)
      | ⟨_ + 16, h⟩ => omega
    -- Property 3: Evaluation of `Z idx` at `lam` when `Q1(lam) ≠ 0, Q2(lam) ≠ 0`
    have hZ_eval : ∀ (lam : K.Carrier) (h1 : MvPoly.eval Q1 (fun _ => lam) ≠ K.zero)
        (h2 : MvPoly.eval Q2 (fun _ => lam) ≠ K.zero) (idx : Fin 16),
        MvPoly.eval (Z idx) (fun _ => lam) =
          K.mul (MvPoly.eval Q (fun _ => lam))
            (subK K (pauliAction4 K im
              (gl2_cayley K im him (fun a => K.mul lam (t a)) (by rw [← hQ1_eval]; exact h1))
              (gl2_cayley K im him (fun a => K.mul lam (u a)) (by rw [← hQ2_eval]; exact h2))
              (sliceVec K (fun j => K.add (p0_10 K j) (K.mul lam (y j)))) idx) (p0 idx)) := by
      intro lam h1 h2 idx
      let gt := gl2_cayley K im him (fun a => K.mul lam (t a)) (by rw [← hQ1_eval]; exact h1)
      let hu := gl2_cayley K im him (fun a => K.mul lam (u a)) (by rw [← hQ2_eval]; exact h2)
      let ylam : Fin 10 → K.Carrier := fun j => K.add (p0_10 K j) (K.mul lam (y j))
      have hpa := pauliAction4_at_slice K im him gt hu ylam
      have hQev : MvPoly.eval Q (fun _ => lam) = K.mul (MvPoly.eval Q1 (fun _ => lam)) (MvPoly.eval Q2 (fun _ => lam)) :=
        MvPoly.eval_mul K Q1 Q2 (fun _ => lam)
      have hN1g : ∀ a r : Fin 3, MvPoly.eval (N1 a r) (fun _ => lam) =
          K.mul (MvPoly.eval Q1 (fun _ => lam)) (AdMat K im gt a r) := by
        intro a r
        rw [hN_eval t a r lam, adMat_cayley K im him (fun c => K.mul lam (t c)) _ a r]
        unfold divK; rw [hQ1_eval, K.mul_comm (cayleyNum _ _ _ _ _), ← K.mul_assoc,
          K.mul_inv _ (by rw [← hQ1_eval]; exact h1), K.one_mul]
      have hN2h : ∀ b s : Fin 3, MvPoly.eval (N2 b s) (fun _ => lam) =
          K.mul (MvPoly.eval Q2 (fun _ => lam)) (AdMat K im hu b s) := by
        intro b s
        rw [hN_eval u b s lam, adMat_cayley K im him (fun c => K.mul lam (u c)) _ b s]
        unfold divK; rw [hQ2_eval, K.mul_comm (cayleyNum _ _ _ _ _), ← K.mul_assoc,
          K.mul_inv _ (by rw [← hQ2_eval]; exact h2), K.one_mul]
      have hYev : ∀ j : Fin 10, MvPoly.eval (Yp j) (fun _ => lam) = ylam j := by
        intro j; dsimp only [Yp, ylam]; rw [uniDeg4_eval]
        simp only [zero_mulK, add_zeroK, K.mul_comm (y j) lam]
      have hv_case : ∀ a : Fin 3, MvPoly.eval (Zv a) (fun _ => lam) =
          K.mul (MvPoly.eval Q (fun _ => lam)) (subK K (pauliAction4 K im gt hu (sliceVec K ylam) (pidx a.succ 0)) (p0 (pidx a.succ 0))) := by
        intro a
        have hp0z : p0 (pidx a.succ 0) = K.zero := by match a with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl
        rw [hp0z]; dsimp only [subK]; rw [neg_zeroK, add_zeroK, hpa.2.1 a, hQev]
        dsimp only [Zv]; rw [MvPoly.eval_mul, eval_finSum_poly]
        rw [K.mul_comm (MvPoly.eval Q1 _) (MvPoly.eval Q2 _), K.mul_assoc (MvPoly.eval Q2 _)]
        congr 1
        rw [← finSum_smul]; apply finSum_congr K; intro r
        rw [MvPoly.eval_mul, hN1g a r, uniDeg4_eval K K.zero]
        simp only [zero_mulK, add_zeroK, K.zero_add]
        have hp0r : p0_10 K ⟨r.val + 1, by omega⟩ = K.zero := by
          match r with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl
        dsimp only [ylam]; rw [hp0r, K.zero_add, K.mul_assoc]; congr 1; congr 1; exact K.mul_comm _ _
      have hw_case : ∀ b : Fin 3, MvPoly.eval (Zw b) (fun _ => lam) =
          K.mul (MvPoly.eval Q (fun _ => lam)) (subK K (pauliAction4 K im gt hu (sliceVec K ylam) (pidx 0 b.succ)) (p0 (pidx 0 b.succ))) := by
        intro b
        have hp0z : p0 (pidx 0 b.succ) = K.zero := by match b with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl
        rw [hp0z]; dsimp only [subK]; rw [neg_zeroK, add_zeroK, hpa.2.2.1 b, hQev]
        dsimp only [Zw]; rw [MvPoly.eval_mul, eval_finSum_poly]
        rw [K.mul_assoc (MvPoly.eval Q1 _)]
        congr 1
        rw [← finSum_smul]; apply finSum_congr K; intro s
        rw [MvPoly.eval_mul, hN2h b s, uniDeg4_eval K K.zero]
        simp only [zero_mulK, add_zeroK, K.zero_add]
        have hp0s : p0_10 K ⟨s.val + 4, by omega⟩ = K.zero := by
          match s with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl
        dsimp only [ylam]; rw [hp0s, K.zero_add, K.mul_assoc]; congr 1; congr 1; exact K.mul_comm _ _
      have hM_case : ∀ a b : Fin 3, MvPoly.eval (ZM a b) (fun _ => lam) =
          K.mul (MvPoly.eval Q (fun _ => lam)) (subK K (pauliAction4 K im gt hu (sliceVec K ylam) (pidx a.succ b.succ)) (p0 (pidx a.succ b.succ))) := by
        intro a b
        dsimp only [ZM]; rw [MvPoly.eval_add, eval_finSum_poly, MvPoly.eval_smul]
        dsimp only [subK]; rw [K.left_distrib, mul_negK, K.mul_comm (K.neg (p0 (pidx a.succ b.succ))), mul_negK]
        congr 1
        rw [hpa.2.2.2 a b, hQev, ← finSum_smul]
        apply finSum_congr K; intro r
        rw [MvPoly.eval_mul, MvPoly.eval_mul, hN1g a r, hN2h b r, hYev]
        rw [← K.mul_assoc (K.mul (MvPoly.eval Q1 _) (MvPoly.eval Q2 _))]
        congr 1
        have h4 : ∀ a1 a2 b1 b2 : K.Carrier, K.mul (K.mul a1 a2) (K.mul b1 b2) = K.mul (K.mul a1 b1) (K.mul a2 b2) := by
          intro a1 a2 b1 b2
          rw [K.mul_assoc a1 a2, ← K.mul_assoc a2 b1 b2, K.mul_comm a2 b1, K.mul_assoc b1 a2 b2, ← K.mul_assoc a1 b1]
        exact h4 _ _ _ _
      have hs_case : MvPoly.eval (MvPoly.mul Q (uniDeg4 K K.zero (y 0) K.zero K.zero K.zero)) (fun _ => lam) =
          K.mul (MvPoly.eval Q (fun _ => lam)) (subK K (pauliAction4 K im gt hu (sliceVec K ylam) 0) (p0 0)) := by
        rw [MvPoly.eval_mul, uniDeg4_eval]
        simp only [zero_mulK, add_zeroK, K.zero_add]
        have hp0 : p0_10 K 0 = K.zero := rfl
        have hp00 : p0 0 = K.zero := rfl
        rw [hpa.1, hp00]; dsimp only [ylam, subK]
        rw [hp0, K.zero_add, neg_zeroK, add_zeroK]
        congr 1; exact K.mul_comm _ _
      match idx with
      | ⟨0, _⟩ => exact hs_case
      | ⟨1, _⟩ => exact hw_case 0 | ⟨2, _⟩ => exact hw_case 1 | ⟨3, _⟩ => exact hw_case 2
      | ⟨4, _⟩ => exact hv_case 0 | ⟨8, _⟩ => exact hv_case 1 | ⟨12, _⟩ => exact hv_case 2
      | ⟨5, _⟩ => exact hM_case 0 0 | ⟨6, _⟩ => exact hM_case 0 1 | ⟨7, _⟩ => exact hM_case 0 2
      | ⟨9, _⟩ => exact hM_case 1 0 | ⟨10, _⟩ => exact hM_case 1 1 | ⟨11, _⟩ => exact hM_case 1 2
      | ⟨13, _⟩ => exact hM_case 2 0 | ⟨14, _⟩ => exact hM_case 2 1 | ⟨15, _⟩ => exact hM_case 2 2
      | ⟨_ + 16, h⟩ => omega
    -- Assemble the cleared-denominator univariate polynomial `H : MvPoly K 1`
    let H : MvPoly K 1 :=
      boxSum (MvPoly.zero K 1) MvPoly.add 16 D fun e =>
        MvPoly.smul (F.coeff e)
          (MvPoly.mul (powRing (MvPoly.const K 1 K.one) MvPoly.mul Q (D - totalDeg e))
            (finProd (MvPoly.const K 1 K.one) MvPoly.mul 16 fun i =>
              powRing (MvPoly.const K 1 K.one) MvPoly.mul (Z i) (e i)))
    -- Step A: For all `lam` with `Q1(lam) ≠ 0` and `Q2(lam) ≠ 0`, `eval H (fun _ => lam) = 0`
    have hH_van : ∀ lam : K.Carrier,
        MvPoly.eval Q1 (fun _ => lam) ≠ K.zero → MvPoly.eval Q2 (fun _ => lam) ≠ K.zero →
        MvPoly.eval H (fun _ => lam) = K.zero := by
      intro lam h1 h2
      let gt := gl2_cayley K im him (fun a => K.mul lam (t a)) (by rw [← hQ1_eval]; exact h1)
      let hu := gl2_cayley K im him (fun a => K.mul lam (u a)) (by rw [← hQ2_eval]; exact h2)
      let ylam : Fin 10 → K.Carrier := fun j => K.add (p0_10 K j) (K.mul lam (y j))
      let zlam : Fin 16 → K.Carrier := fun idx =>
        subK K (pauliAction4 K im gt hu (sliceVec K ylam) idx) (p0 idx)
      let qval : K.Carrier := MvPoly.eval Q (fun _ => lam)
      dsimp only [H]
      rw [MvPoly.eval_boxSum]
      have hterm : ∀ e : Fin 16 → Nat, (∀ i, e i ≤ D) →
          MvPoly.eval (MvPoly.smul (F.coeff e)
            (MvPoly.mul (powRing (MvPoly.const K 1 K.one) MvPoly.mul Q (D - totalDeg e))
              (finProd (MvPoly.const K 1 K.one) MvPoly.mul 16 fun i =>
                powRing (MvPoly.const K 1 K.one) MvPoly.mul (Z i) (e i)))) (fun _ => lam) =
          K.mul (powRing K.one K.mul qval D) (K.mul (F.coeff e) (MvPoly.evalMonomial K zlam e)) := by
        intro e _
        by_cases hle : totalDeg e ≤ D
        · rw [MvPoly.eval_smul, MvPoly.eval_mul, MvPoly.eval_powRing, MvPoly.eval_finProd]
          have hfp : finProd K.one K.mul 16 (fun i => MvPoly.eval (powRing (MvPoly.const K 1 K.one) MvPoly.mul (Z i) (e i)) (fun _ => lam)) =
              K.mul (powRing K.one K.mul qval (totalDeg e)) (MvPoly.evalMonomial K zlam e) := by
            have h16 : ∀ (m : Nat) (ev : Fin m → Nat) (zv : Fin m → K.Carrier),
                finProd K.one K.mul m (fun i => powRing K.one K.mul (K.mul qval (zv i)) (ev i)) =
                  K.mul (powRing K.one K.mul qval (totalDeg ev)) (MvPoly.evalMonomial K zv ev) := by
              intro m; induction m with
              | zero => intro _ _; simp only [finProd, totalDeg, finSum, powRing, MvPoly.evalMonomial, K.one_mul]
              | succ m ihm =>
                intro ev zv; simp only [finProd, MvPoly.evalMonomial]
                rw [ihm (fun i => ev i.castSucc) (fun i => zv i.castSucc)]
                have hpow_mul : ∀ (a b : K.Carrier) (r : Nat),
                    powRing K.one K.mul (K.mul a b) r = K.mul (powRing K.one K.mul a r) (powRing K.one K.mul b r) := by
                  intro a b r; induction r with
                  | zero => simp only [powRing, K.one_mul]
                  | succ r ihr =>
                    simp only [powRing, ihr]
                    rw [K.mul_assoc (powRing K.one K.mul a r), ← K.mul_assoc (powRing K.one K.mul b r) a b,
                        K.mul_comm (powRing K.one K.mul b r) a, K.mul_assoc a (powRing K.one K.mul b r) b, ← K.mul_assoc]
                have hpow_add : ∀ (a : K.Carrier) (r s : Nat),
                    K.mul (powRing K.one K.mul a r) (powRing K.one K.mul a s) = powRing K.one K.mul a (r + s) := by
                  intro a r s; induction s with
                  | zero => simp only [powRing, Nat.add_zero, mul_oneK]
                  | succ s ihs => simp only [powRing]; rw [← K.mul_assoc]; exact congrArg (fun z => K.mul z a) ihs
                rw [hpow_mul]
                have h4 : ∀ a1 a2 b1 b2 : K.Carrier, K.mul (K.mul a1 a2) (K.mul b1 b2) = K.mul (K.mul a1 b1) (K.mul a2 b2) := by
                  intro a1 a2 b1 b2
                  rw [K.mul_assoc a1 a2, ← K.mul_assoc a2 b1 b2, K.mul_comm a2 b1, K.mul_assoc b1 a2 b2, ← K.mul_assoc a1 b1]
                rw [h4, hpow_add]; rfl
            have hconv : finProd K.one K.mul 16 (fun i => MvPoly.eval (powRing (MvPoly.const K 1 K.one) MvPoly.mul (Z i) (e i)) (fun _ => lam)) =
                finProd K.one K.mul 16 (fun i => powRing K.one K.mul (K.mul qval (zlam i)) (e i)) := by
              apply finProd_congr K; intro i
              rw [MvPoly.eval_powRing, hZ_eval lam h1 h2 i]
            rw [hconv]; exact h16 16 e zlam
          rw [hfp, ← K.mul_assoc (powRing K.one K.mul qval (D - totalDeg e))]
          have hpow_add : ∀ (a : K.Carrier) (r s : Nat),
              K.mul (powRing K.one K.mul a r) (powRing K.one K.mul a s) = powRing K.one K.mul a (r + s) := by
            intro a r s; induction s with
            | zero => simp only [powRing, Nat.add_zero, mul_oneK]
            | succ s ihs => simp only [powRing]; rw [← K.mul_assoc]; exact congrArg (fun z => K.mul z a) ihs
          rw [hpow_add, Nat.sub_add_cancel hle, ← K.mul_assoc, K.mul_comm (F.coeff e), K.mul_assoc]
        · rw [hFD e (by omega), MvPoly.eval_smul, zero_mulK, zero_mulK, mul_zeroK]
      rw [boxSum_congr K hterm, boxSum_smul, ← MvPoly.eval_eq_boxSum K F zlam D hFD, hFeval]
      have hpz : (fun i => K.add (p0 i) (zlam i)) = pauliAction4 K im gt hu (sliceVec K ylam) :=
        funext fun i => by dsimp only [zlam, subK]; rw [K.add_comm _ (K.neg (p0 i)), ← K.add_assoc, K.add_neg, K.zero_add]
      rw [hpz, hf gt hu (sliceVec K ylam), ← MvPoly.eval_slicePoly, hslice, MvPoly.eval_zero, mul_zeroK]
    -- Step B: Since `H : MvPoly K 1` vanishes at infinitely many `natCast m`, `H = MvPoly.zero K 1`
    have hH0 : H = MvPoly.zero K 1 := by
      let DH := Classical.choose H.hasDegBound
      have hDH := Classical.choose_spec H.hasDegBound
      obtain ⟨M0, hM0⟩ := exists_large_nonzero_quad K (dot3 K t t) (dot3 K u u)
      have hc0 : ∀ r, r ≤ DH → H.coeff (fun _ => r) = K.zero := by
        apply uni_poly_zero_of_distinct_roots K DH
          (fun j => natCastRing K.zero K.one K.add (M0 + j.val))
          (fun j1 j2 h => Fin.ext (by have := natCast_injK K h; omega))
          (fun r => H.coeff (fun _ => r))
        intro j
        have hnz := hM0 (M0 + j.val) (Nat.le_add_right M0 j.val)
        have hq1 : MvPoly.eval Q1 (fun _ => natCastRing K.zero K.one K.add (M0 + j.val)) ≠ K.zero := by
          rw [hQ1_eval]
          have hdot : dot3 K (fun a => K.mul (natCastRing K.zero K.one K.add (M0 + j.val)) (t a))
              (fun a => K.mul (natCastRing K.zero K.one K.add (M0 + j.val)) (t a)) =
              K.mul (powRing K.one K.mul (natCastRing K.zero K.one K.add (M0 + j.val)) 2) (dot3 K t t) := by
            unfold dot3; rw [← finSum_smul]; apply finSum_congr K; intro a
            simp only [powRing, K.one_mul]
            rw [K.mul_assoc (natCastRing _ _ _ _) (t a), ← K.mul_assoc (t a), K.mul_comm (t a),
                K.mul_assoc (natCastRing _ _ _ _) (t a), ← K.mul_assoc]
          rw [hdot]; exact hnz.1
        have hq2 : MvPoly.eval Q2 (fun _ => natCastRing K.zero K.one K.add (M0 + j.val)) ≠ K.zero := by
          rw [hQ2_eval]
          have hdot : dot3 K (fun a => K.mul (natCastRing K.zero K.one K.add (M0 + j.val)) (u a))
              (fun a => K.mul (natCastRing K.zero K.one K.add (M0 + j.val)) (u a)) =
              K.mul (powRing K.one K.mul (natCastRing K.zero K.one K.add (M0 + j.val)) 2) (dot3 K u u) := by
            unfold dot3; rw [← finSum_smul]; apply finSum_congr K; intro a
            simp only [powRing, K.one_mul]
            rw [K.mul_assoc (natCastRing _ _ _ _) (u a), ← K.mul_assoc (u a), K.mul_comm (u a),
                K.mul_assoc (natCastRing _ _ _ _) (u a), ← K.mul_assoc]
          rw [hdot]; exact hnz.2
        have hv := hH_van (natCastRing K.zero K.one K.add (M0 + j.val)) hq1 hq2
        rw [MvPoly.eval_eq_boxSum K H _ DH hDH] at hv
        simp only [boxSum] at hv
        refine Eq.trans ?_ hv
        apply finSum_congr K; intro r
        have hfce : (fun _ : Fin 1 => r.val) = finCons r.val (fun i => Fin.elim0 i) :=
          funext fun i => by cases i using Fin.cases with | zero => rfl | succ s => exact Fin.elim0 s
        have hfn0 : (fun i : Fin 0 => (Fin.elim0 i : Nat)) = (fun i : Fin 0 => nomatch i) := funext fun i => Fin.elim0 i
        rw [hfce, hfn0]; congr 1
        unfold MvPoly.evalMonomial; simp only [finProd, K.one_mul]; rfl
      apply MvPoly.ext K; intro e
      have heq : e = (fun _ => e 0) := funext fun i => by cases i using Fin.cases with | zero => rfl | succ s => exact Fin.elim0 s
      rw [heq]
      by_cases hle : e 0 ≤ DH
      · exact hc0 (e 0) hle
      · exact hDH (fun _ => e 0) (by change DH < 0 + e 0; omega)
    -- Step C: Extract coefficient at `k` of `H = 0` to obtain `eval gk (linMapL y t u) = 0`!
    have hHk : H.coeff (fun _ => k) = K.zero := congrArg (fun q => q.coeff (fun _ => k)) hH0
    dsimp only [H] at hHk
    rw [coeff_boxSum_poly] at hHk
    rw [MvPoly.eval_eq_boxSum K gk (linMapL K im y t u) D (fun e he => by dsimp only [gk]; rw [if_neg (by omega)])]
    refine Eq.trans ?_ hHk
    apply boxSum_congr K; intro e _
    dsimp only [gk, MvPoly.smul]
    by_cases hek : totalDeg e = k
    · rw [if_pos hek]
      congr 1
      have hfp := uni_finProd_vanish K Z hZ0 e
      have hQp := uni_pow_const1 K Q hQ_c0 (D - totalDeg e)
      have hmul := (uni_mul_coeff_vanish K
        (powRing (MvPoly.const K 1 K.one) MvPoly.mul Q (D - totalDeg e))
        (finProd (MvPoly.const K 1 K.one) MvPoly.mul 16 fun i => powRing (MvPoly.const K 1 K.one) MvPoly.mul (Z i) (e i))
        0 (totalDeg e) (fun _ hlt => by omega) hfp.1).2
      rw [Nat.zero_add] at hmul
      rw [← hek, hmul, hQp, K.one_mul, hfp.2]
      congr 1; funext i; exact (hZ1 i).symm
    · rw [if_neg hek, zero_mulK]
      by_cases hlt : totalDeg e < k
      · rw [hF_low e hlt, zero_mulK]
      · have hfp := uni_finProd_vanish K Z hZ0 e
        have hmul := (uni_mul_coeff_vanish K
          (powRing (MvPoly.const K 1 K.one) MvPoly.mul Q (D - totalDeg e))
          (finProd (MvPoly.const K 1 K.one) MvPoly.mul 16 fun i => powRing (MvPoly.const K 1 K.one) MvPoly.mul (Z i) (e i))
          0 (totalDeg e) (fun _ hlt' => by omega) hfp.1).1 k (by omega)
        rw [hmul, mul_zeroK]
  exact hgk_ne (eval_eq_zero_imp_eq_zero K gk hgk_zero)

/-- **Upper Bound (`|I| ≤ 10`)**:
    In any polynomial-algebra presentation `(I, gen)` of `PauliInv K im`, there is NO injective map `Fin 11 → I`. -/
private theorem pauliPolyAlg_no_11_gens (im : K.Carrier) (him : K.mul im im = K.neg K.one)
    {I : Type} (gen : I → { f : MvPoly K 16 // PauliInv K im f })
    (hind : ∀ (m : Nat) (idx : Fin m → I), Function.Injective idx →
      ∀ P : MvPoly K m, MvPoly.evalSubst P (fun j => (gen (idx j)).val) = MvPoly.zero K 16 →
        P = MvPoly.zero K m) :
    ¬ ∃ idx : Fin 11 → I, Function.Injective idx := by
  rintro ⟨idx, hinj⟩
  obtain ⟨P, hPne, hPslice⟩ := no_11_alg_indep_in_10 K (fun j => slicePoly K (gen (idx j)).val)
  let F : MvPoly K 16 := MvPoly.evalSubst P (fun j => (gen (idx j)).val)
  have hFinv : PauliInv K im F := by
    intro g h x
    dsimp only [F]; rw [MvPoly.eval_evalSubst, MvPoly.eval_evalSubst]
    have harg : (fun j => MvPoly.eval (gen (idx j)).val (pauliAction4 K im g h x)) =
        (fun j => MvPoly.eval (gen (idx j)).val x) := funext fun j => (gen (idx j)).property g h x
    rw [harg]
  have hFslice : slicePoly K F = MvPoly.zero K 10 := by
    apply MvPoly.eq_of_eval_eq K; intro y
    rw [MvPoly.eval_slicePoly, MvPoly.eval_zero]
    dsimp only [F]; rw [MvPoly.eval_evalSubst]
    have h1 := congrArg (fun q => MvPoly.eval q y) hPslice
    rw [MvPoly.eval_evalSubst, MvPoly.eval_zero] at h1
    refine Eq.trans ?_ h1
    congr 1; funext j; exact (MvPoly.eval_slicePoly K (gen (idx j)).val y).symm
  have hF0 : F = MvPoly.zero K 16 := sliceMap_inj_on_pauliInv K im him F hFinv hFslice
  exact hPne (hind 11 idx hinj P hF0)

end UpperBoundB


/-! ## Section 4a: Finite Symmetries, Multidegree Projection & Low-Degree Classification -/

section LowerBoundA

variable (K : AlgClosedCharZeroField)

private theorem twoK_ne_zero4 : twoK K ≠ K.zero := by
  have h := K.charZero 2 (by omega)
  have h2 : natCastRing K.zero K.one K.add 2 = twoK K := by
    change K.add (K.add K.zero K.one) K.one = K.add K.one K.one; rw [K.zero_add]
  rw [← h2]; exact h

private theorem mul_left_cancelK {a b c : K.Carrier} (ha : a ≠ K.zero)
    (h : K.mul a b = K.mul a c) : b = c := by
  have h1 := congrArg (K.mul (K.inv a)) h
  rw [← K.mul_assoc, ← K.mul_assoc, K.mul_comm (K.inv a) a, K.mul_inv a ha, K.one_mul, K.one_mul] at h1
  exact h1

/-- Identity element `I ∈ GL₂(K)`. -/
private def gl2_id : GL2 K where
  mat := fun i j => if i = j then K.one else K.zero
  det_ne_zero := by
    have h01 : (0 : Fin 2) ≠ (1 : Fin 2) := by decide
    have h10 : (1 : Fin 2) ≠ (0 : Fin 2) := by decide
    unfold det2; dsimp only
    rw [if_pos rfl, if_pos rfl, if_neg h01, if_neg h10]
    rw [K.one_mul, mul_zeroK, neg_zeroK, add_zeroK]
    exact Ne.symm K.zero_ne_one

private theorem ad4_gl2_id (im : K.Carrier) (him : K.mul im im = K.neg K.one) (p q : Fin 4) :
    Ad4 K im (gl2_id K) p q = if p = q then K.one else K.zero := by
  have h01 : (0 : Fin 2) ≠ (1 : Fin 2) := by decide
  have h10 : (1 : Fin 2) ≠ (0 : Fin 2) := by decide
  have hinv : (gl2_id K).inv = (gl2_id K).mat := by
    funext i j; unfold GL2.inv gl2_id det2; dsimp only
    rw [if_pos rfl, if_pos rfl, if_neg h01, if_neg h10]
    rw [K.one_mul, mul_zeroK, neg_zeroK, add_zeroK]
    have hinv1 : K.inv K.one = K.one := by
      have h := K.mul_inv K.one (Ne.symm K.zero_ne_one)
      rwa [K.one_mul] at h
    rw [hinv1, K.one_mul]
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => change K.one = if (0 : Fin 2) = 0 then K.one else K.zero; rw [if_pos rfl]
    | ⟨0, _⟩, ⟨1, _⟩ =>
      have e0 : (⟨0, by omega⟩ : Fin 2) = 0 := Fin.ext rfl
      have e1 : (⟨1, by omega⟩ : Fin 2) = 1 := Fin.ext rfl
      dsimp only; rw [e0, e1, if_neg h01]; simp only [K.one_mul]
    | ⟨1, _⟩, ⟨0, _⟩ =>
      have e0 : (⟨0, by omega⟩ : Fin 2) = 0 := Fin.ext rfl
      have e1 : (⟨1, by omega⟩ : Fin 2) = 1 := Fin.ext rfl
      dsimp only; rw [e0, e1, if_neg h10]; simp only [K.one_mul]
    | ⟨1, _⟩, ⟨1, _⟩ => change K.one = if (1 : Fin 2) = 1 then K.one else K.zero; rw [if_pos rfl]
  have hidL : ∀ M : Fin 2 → Fin 2 → K.Carrier, mat2Mul K (gl2_id K).mat M = M := by
    intro M; funext i j; unfold mat2Mul gl2_id; rw [finSum2]; dsimp only
    match i with
    | ⟨0, _⟩ =>
      have e0 : (⟨0, by omega⟩ : Fin 2) = 0 := Fin.ext rfl
      rw [e0, if_pos rfl, if_neg h01, K.one_mul, zero_mulK, add_zeroK]
    | ⟨1, _⟩ =>
      have e1 : (⟨1, by omega⟩ : Fin 2) = 1 := Fin.ext rfl
      rw [e1, if_neg h10, if_pos rfl, K.one_mul, zero_mulK, K.zero_add]
  have hidR : ∀ M : Fin 2 → Fin 2 → K.Carrier, mat2Mul K M (gl2_id K).mat = M := by
    intro M; funext i j; unfold mat2Mul gl2_id; rw [finSum2]; dsimp only
    match j with
    | ⟨0, _⟩ =>
      have e0 : (⟨0, by omega⟩ : Fin 2) = 0 := Fin.ext rfl
      rw [e0, if_pos rfl, if_neg h10, mul_oneK, mul_zeroK, add_zeroK]
    | ⟨1, _⟩ =>
      have e1 : (⟨1, by omega⟩ : Fin 2) = 1 := Fin.ext rfl
      rw [e1, if_neg h01, if_pos rfl, mul_oneK, mul_zeroK, K.zero_add]
  unfold Ad4
  rw [hinv, hidL, hidR]
  exact pauli_ortho K im him p q

private theorem adMat_gl2_id (im : K.Carrier) (him : K.mul im im = K.neg K.one) (a b : Fin 3) :
    AdMat K im (gl2_id K) a b = if a = b then K.one else K.zero := by
  unfold AdMat; rw [ad4_gl2_id K im him]
  by_cases hab : a = b
  · rw [if_pos hab, if_pos (congrArg Fin.succ hab)]
  · rw [if_neg hab, if_neg (fun h => hab (Fin.succ_inj.mp h))]

/-- Pauli matrix `σ_{c+1} ∈ GL₂(K)` for `c : Fin 3`. -/
private def gl2_pauli (im : K.Carrier) (him : K.mul im im = K.neg K.one) (c : Fin 3) : GL2 K where
  mat := pauliMat K im c.succ
  det_ne_zero := by
    have hneg1 : K.neg K.one ≠ K.zero := fun h => by
      have h1 : K.one = K.zero := by
        have := K.add_neg K.one; rw [h, add_zeroK] at this; exact this
      exact K.zero_ne_one h1.symm
    match c with
    | ⟨0, _⟩ =>
      unfold det2 pauliMat
      simp only [Fin.succ, Fin.val_zero, Fin.val_one, mul_zeroK, K.one_mul, K.zero_add]
      exact hneg1
    | ⟨1, _⟩ =>
      unfold det2 pauliMat
      simp only [Fin.succ, Fin.val_zero, Fin.val_one, mul_zeroK, neg_mulK, him, neg_negK, K.zero_add]
      exact hneg1
    | ⟨2, _⟩ =>
      unfold det2 pauliMat
      simp only [Fin.succ, Fin.val_zero, Fin.val_one, mul_zeroK, K.one_mul, neg_zeroK, add_zeroK]
      exact hneg1

private theorem pauli_sq_eq_id (im : K.Carrier) (him : K.mul im im = K.neg K.one) (c : Fin 3) :
    mat2Mul K (pauliMat K im c.succ) (pauliMat K im c.succ) = pauliMat K im 0 := by
  funext r s
  have h := pauli_anticomm K im him c c r s
  rw [if_pos rfl] at h
  have h2 : K.mul (twoK K) (mat2Mul K (pauliMat K im c.succ) (pauliMat K im c.succ) r s) =
      K.mul (twoK K) (pauliMat K im 0 r s) := by
    unfold twoK; rw [right_distribK, K.one_mul, h]
  exact mul_left_cancelK K (twoK_ne_zero4 K) h2

private theorem adMat_gl2_pauli (im : K.Carrier) (him : K.mul im im = K.neg K.one) (c a b : Fin 3) :
    AdMat K im (gl2_pauli K im him c) a b =
      if a = b then (if a = c then K.one else K.neg K.one) else K.zero := by
  have hinv : (gl2_pauli K im him c).inv = pauliMat K im c.succ := by
    funext i j; unfold GL2.inv gl2_pauli
    have hdet : det2 K (pauliMat K im c.succ) = K.neg K.one := by
      match c with
      | ⟨0, _⟩ => unfold det2 pauliMat; simp only [Fin.succ, Fin.val_zero, Fin.val_one, mul_zeroK, K.one_mul, K.zero_add]
      | ⟨1, _⟩ => unfold det2 pauliMat; simp only [Fin.succ, Fin.val_zero, Fin.val_one, mul_zeroK, neg_mulK, him, neg_negK, K.zero_add]
      | ⟨2, _⟩ => unfold det2 pauliMat; simp only [Fin.succ, Fin.val_zero, Fin.val_one, mul_zeroK, K.one_mul, neg_zeroK, add_zeroK]
    have hinv_neg1 : K.inv (K.neg K.one) = K.neg K.one := by
      have hne : K.neg K.one ≠ K.zero := fun h => by
        have h1 := K.add_neg K.one; rw [h, add_zeroK] at h1; exact K.zero_ne_one h1.symm
      have h1 := K.mul_inv (K.neg K.one) hne
      have h2 := congrArg (K.mul (K.neg K.one)) h1
      rw [← K.mul_assoc, neg_mulK, K.one_mul, neg_negK, K.one_mul, mul_oneK] at h2
      exact h2
    rw [hdet, hinv_neg1]
    match c, i, j with
    | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩
    | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩
    | ⟨2, _⟩, ⟨0, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨0, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨1, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩, ⟨1, _⟩ =>
      dsimp [pauliMat]; simp only [neg_one_mulK, neg_negK, neg_zeroK]
  unfold AdMat Ad4
  rw [hinv]
  have hconj : mat2Mul K (mat2Mul K (pauliMat K im c.succ) (pauliMat K im b.succ)) (pauliMat K im c.succ) =
      fun i j => K.mul (if b = c then K.one else K.neg K.one) (pauliMat K im b.succ i j) := by
    by_cases hbc : b = c
    · subst hbc; rw [if_pos rfl]
      funext i j
      rw [pauli_sq_eq_id K im him b]
      have hid : mat2Mul K (pauliMat K im 0) (pauliMat K im b.succ) i j = pauliMat K im b.succ i j := by
        unfold mat2Mul; rw [finSum2]
        match i with
        | ⟨0, _⟩ =>
          have h00 : pauliMat K im 0 ⟨0, by omega⟩ 0 = K.one := rfl
          have h01 : pauliMat K im 0 ⟨0, by omega⟩ 1 = K.zero := rfl
          rw [h00, h01, K.one_mul, zero_mulK, add_zeroK]; rfl
        | ⟨1, _⟩ =>
          have h10 : pauliMat K im 0 ⟨1, by omega⟩ 0 = K.zero := rfl
          have h11 : pauliMat K im 0 ⟨1, by omega⟩ 1 = K.one := rfl
          rw [h10, h11, K.one_mul, zero_mulK, K.zero_add]; rfl
      rw [hid, K.one_mul]
    · rw [if_neg hbc]
      funext i j
      have hanti : mat2Mul K (pauliMat K im c.succ) (pauliMat K im b.succ) =
          fun r s => K.neg (mat2Mul K (pauliMat K im b.succ) (pauliMat K im c.succ) r s) := by
        funext r s
        have h := pauli_anticomm K im him c b r s
        rw [if_neg (Ne.symm hbc)] at h
        have h1 := congrArg (fun z => K.add z (K.neg (mat2Mul K (pauliMat K im b.succ) (pauliMat K im c.succ) r s))) h
        rw [K.add_assoc, K.add_neg, add_zeroK, K.zero_add] at h1
        exact h1
      rw [hanti]
      have hnegM : mat2Mul K (fun r s => K.neg (mat2Mul K (pauliMat K im b.succ) (pauliMat K im c.succ) r s))
          (pauliMat K im c.succ) i j =
          K.neg (mat2Mul K (mat2Mul K (pauliMat K im b.succ) (pauliMat K im c.succ)) (pauliMat K im c.succ) i j) := by
        unfold mat2Mul; rw [finSum2, finSum2, neg_mulK, neg_mulK, ← neg_add_distribK]
      rw [hnegM]
      have hassoc : mat2Mul K (mat2Mul K (pauliMat K im b.succ) (pauliMat K im c.succ)) (pauliMat K im c.succ) i j =
          mat2Mul K (pauliMat K im b.succ) (mat2Mul K (pauliMat K im c.succ) (pauliMat K im c.succ)) i j := by
        unfold mat2Mul; rw [finSum2, finSum2, finSum2, finSum2, finSum2, finSum2]
        simp only [K.left_distrib, right_distribK, K.mul_assoc, K.add_assoc]
        have hswap : ∀ x1 x2 x3 x4 : K.Carrier,
            K.add x1 (K.add x2 (K.add x3 x4)) = K.add x1 (K.add x3 (K.add x2 x4)) := fun x1 x2 x3 x4 => by
          congr 1; rw [← K.add_assoc x2 x3, K.add_comm x2 x3, K.add_assoc]
        exact hswap _ _ _ _
      rw [hassoc, pauli_sq_eq_id K im him c]
      have hid : mat2Mul K (pauliMat K im b.succ) (pauliMat K im 0) i j = pauliMat K im b.succ i j := by
        unfold mat2Mul; rw [finSum2]
        match j with
        | ⟨0, _⟩ =>
          have h00 : pauliMat K im 0 0 ⟨0, by omega⟩ = K.one := rfl
          have h10 : pauliMat K im 0 1 ⟨0, by omega⟩ = K.zero := rfl
          rw [h00, h10, mul_oneK, mul_zeroK, add_zeroK]; rfl
        | ⟨1, _⟩ =>
          have h01 : pauliMat K im 0 0 ⟨1, by omega⟩ = K.zero := rfl
          have h11 : pauliMat K im 0 1 ⟨1, by omega⟩ = K.one := rfl
          rw [h01, h11, mul_oneK, mul_zeroK, K.zero_add]; rfl
      rw [hid, neg_one_mulK]
  change K.mul (K.inv (twoK K)) (tr2 K (mat2Mul K (pauliMat K im a.succ)
    (mat2Mul K (mat2Mul K (pauliMat K im c.succ) (pauliMat K im b.succ)) (pauliMat K im c.succ)))) = _
  rw [hconj]
  have htr : tr2 K (mat2Mul K (pauliMat K im a.succ)
      (fun i j => K.mul (if b = c then K.one else K.neg K.one) (pauliMat K im b.succ i j))) =
      K.mul (if b = c then K.one else K.neg K.one) (tr2 K (mat2Mul K (pauliMat K im a.succ) (pauliMat K im b.succ))) := by
    unfold tr2 mat2Mul; rw [finSum2, finSum2, finSum2, finSum2]
    simp only [K.left_distrib]
    congr 1 <;> congr 1 <;> rw [← K.mul_assoc, K.mul_comm _ (if b = c then K.one else K.neg K.one), K.mul_assoc]
  rw [htr, ← K.mul_assoc, K.mul_comm (K.inv (twoK K)), K.mul_assoc]
  have horth : K.mul (K.inv (twoK K)) (tr2 K (mat2Mul K (pauliMat K im a.succ) (pauliMat K im b.succ))) =
      if a.succ = b.succ then K.one else K.zero := pauli_ortho K im him a.succ b.succ
  rw [horth]
  by_cases hab : a = b
  · subst hab; rw [if_pos rfl, if_pos rfl, mul_oneK]
  · rw [if_neg hab, if_neg (fun h => hab (Fin.succ_inj.mp h)), mul_zeroK]

/-- Cyclic-permutation element `g_C = [[1, -i], [1, i]] ∈ GL₂(K)` whose `AdMat` cycles `0 → 1 → 2 → 0`. -/
private def gl2_cyclic (im : K.Carrier) (him : K.mul im im = K.neg K.one) : GL2 K where
  mat := fun i j =>
    match i.val, j.val with
    | 0, 0 => K.one
    | 0, 1 => K.neg im
    | 1, 0 => K.one
    | 1, 1 => im
    | _, _ => K.zero
  det_ne_zero := by
    change K.add (K.mul K.one im) (K.neg (K.mul (K.neg im) K.one)) ≠ K.zero
    rw [K.one_mul, neg_mulK, mul_oneK, neg_negK]
    have h2i : K.add im im = K.mul (twoK K) im := by unfold twoK; rw [right_distribK, K.one_mul]
    rw [h2i]
    intro h0
    have him_ne : im ≠ K.zero := fun hz => by
      rw [hz, mul_zeroK] at him
      have h1 := K.add_neg K.one; rw [← him, add_zeroK] at h1; exact K.zero_ne_one h1.symm
    have h1 := congrArg (K.mul (K.inv (twoK K))) h0
    rw [← K.mul_assoc, K.mul_comm (K.inv (twoK K)), K.mul_inv (twoK K) (twoK_ne_zero4 K), K.one_mul, mul_zeroK] at h1
    exact him_ne h1

private theorem adMat_gl2_cyclic (im : K.Carrier) (him : K.mul im im = K.neg K.one) (a b : Fin 3) :
    AdMat K im (gl2_cyclic K im him) a b = if a.val = (b.val + 1) % 3 then K.one else K.zero := by
  let nextB : Fin 3 := ⟨(b.val + 1) % 3, Nat.mod_lt _ (by omega)⟩
  have hinter : mat2Mul K (gl2_cyclic K im him).mat (pauliMat K im b.succ) =
      mat2Mul K (pauliMat K im nextB.succ) (gl2_cyclic K im him).mat := by
    funext i j
    unfold mat2Mul; rw [finSum2, finSum2]
    dsimp only [gl2_cyclic, nextB]
    match b, i, j with
    | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩
    | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩
    | ⟨2, _⟩, ⟨0, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨0, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨1, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩, ⟨1, _⟩ =>
      simp only [Fin.succ, pauliMat, Fin.val_zero, Fin.val_one, K.one_mul, mul_oneK, mul_zeroK, zero_mulK,
        K.zero_add, add_zeroK, neg_mulK, mul_negK, him, neg_negK, neg_zeroK]
  have hconj : mat2Mul K (mat2Mul K (gl2_cyclic K im him).mat (pauliMat K im b.succ)) (gl2_cyclic K im him).inv =
      pauliMat K im nextB.succ := by
    rw [hinter]
    funext i j
    have hassoc : mat2Mul K (mat2Mul K (pauliMat K im nextB.succ) (gl2_cyclic K im him).mat) (gl2_cyclic K im him).inv i j =
        mat2Mul K (pauliMat K im nextB.succ) (mat2Mul K (gl2_cyclic K im him).mat (gl2_cyclic K im him).inv) i j := by
      unfold mat2Mul; rw [finSum2, finSum2, finSum2, finSum2, finSum2, finSum2]
      simp only [K.left_distrib, right_distribK, K.mul_assoc, K.add_assoc]
      have hswap : ∀ x1 x2 x3 x4 : K.Carrier,
          K.add x1 (K.add x2 (K.add x3 x4)) = K.add x1 (K.add x3 (K.add x2 x4)) := fun x1 x2 x3 x4 => by
        congr 1; rw [← K.add_assoc x2 x3, K.add_comm x2 x3, K.add_assoc]
      exact hswap _ _ _ _
    rw [hassoc]
    have hggi : mat2Mul K (gl2_cyclic K im him).mat (gl2_cyclic K im him).inv = fun r s => if r = s then K.one else K.zero := by
      funext r s; exact gl2_mul_inv K (gl2_cyclic K im him) r s
    rw [hggi]
    unfold mat2Mul; rw [finSum2]; dsimp only
    have h01 : (0 : Fin 2) ≠ (1 : Fin 2) := by decide
    have h10 : (1 : Fin 2) ≠ (0 : Fin 2) := by decide
    match j with
    | ⟨0, _⟩ =>
      have e0 : (⟨0, by omega⟩ : Fin 2) = 0 := Fin.ext rfl
      rw [e0, if_pos rfl, if_neg h10, mul_oneK, mul_zeroK, add_zeroK]
    | ⟨1, _⟩ =>
      have e1 : (⟨1, by omega⟩ : Fin 2) = 1 := Fin.ext rfl
      rw [e1, if_neg h01, if_pos rfl, mul_oneK, mul_zeroK, K.zero_add]
  unfold AdMat Ad4
  rw [hconj]
  have horth : K.mul (K.inv (twoK K)) (tr2 K (mat2Mul K (pauliMat K im a.succ) (pauliMat K im nextB.succ))) =
      if a.succ = nextB.succ then K.one else K.zero := pauli_ortho K im him a.succ nextB.succ
  rw [horth]
  by_cases ha : a.val = (b.val + 1) % 3
  · have hEq : a.succ = nextB.succ := Fin.ext (by simp [Fin.succ, nextB, ha])
    rw [if_pos hEq, if_pos ha]
  · have hNe : a.succ ≠ nextB.succ := fun h => ha (by have := congrArg Fin.val h; simp [Fin.succ, nextB] at this; exact this)
    rw [if_neg hNe, if_neg ha]

/-! ### Multidegree `(d0, d1, d2, d3)` and Multihomogeneous Projection -/

private def mdeg0 (e : Fin 16 → Nat) : Nat := e 0
private def mdeg1 (e : Fin 16 → Nat) : Nat := e 4 + e 8 + e 12
private def mdeg2 (e : Fin 16 → Nat) : Nat := e 1 + e 2 + e 3
private def mdeg3 (e : Fin 16 → Nat) : Nat :=
  e 5 + e 6 + e 7 + e 9 + e 10 + e 11 + e 13 + e 14 + e 15

private theorem mdeg_sum_eq_totalDeg (e : Fin 16 → Nat) :
    mdeg0 e + mdeg1 e + mdeg2 e + mdeg3 e = totalDeg e := by
  change e 0 + (e 4 + e 8 + e 12) + (e 1 + e 2 + e 3) +
    (e 5 + e 6 + e 7 + e 9 + e 10 + e 11 + e 13 + e 14 + e 15) =
    0 + e 0 + e 1 + e 2 + e 3 + e 4 + e 5 + e 6 + e 7 + e 8 + e 9 + e 10 + e 11 + e 12 + e 13 + e 14 + e 15
  omega

private def IsMHom (d0 d1 d2 d3 : Nat) (f : MvPoly K 16) : Prop :=
  ∀ e : Fin 16 → Nat, ¬ (mdeg0 e = d0 ∧ mdeg1 e = d1 ∧ mdeg2 e = d2 ∧ mdeg3 e = d3) →
    f.coeff e = K.zero

private def projMDeg (d0 d1 d2 d3 : Nat) (f : MvPoly K 16) : MvPoly K 16 where
  coeff e := if mdeg0 e = d0 ∧ mdeg1 e = d1 ∧ mdeg2 e = d2 ∧ mdeg3 e = d3 then f.coeff e else K.zero
  hasDegBound := by
    obtain ⟨D, hD⟩ := f.hasDegBound
    refine ⟨D, fun e he => ?_⟩
    by_cases hm : mdeg0 e = d0 ∧ mdeg1 e = d1 ∧ mdeg2 e = d2 ∧ mdeg3 e = d3
    · rw [if_pos hm]; exact hD e he
    · rw [if_neg hm]

private theorem projMDeg_isMHom (d0 d1 d2 d3 : Nat) (f : MvPoly K 16) :
    IsMHom K d0 d1 d2 d3 (projMDeg K d0 d1 d2 d3 f) := by
  intro e hne; dsimp only [projMDeg]; rw [if_neg hne]

private theorem projMDeg_of_isMHom (d0 d1 d2 d3 : Nat) (f : MvPoly K 16)
    (hf : IsMHom K d0 d1 d2 d3 f) : projMDeg K d0 d1 d2 d3 f = f := by
  apply MvPoly.ext K; intro e; dsimp only [projMDeg]
  by_cases h : mdeg0 e = d0 ∧ mdeg1 e = d1 ∧ mdeg2 e = d2 ∧ mdeg3 e = d3
  · rw [if_pos h]
  · rw [if_neg h, hf e h]

private theorem projMDeg_zero_of_ne (d0 d1 d2 d3 c0 c1 c2 c3 : Nat) (f : MvPoly K 16)
    (hf : IsMHom K c0 c1 c2 c3 f) (hne : ¬ (d0 = c0 ∧ d1 = c1 ∧ d2 = c2 ∧ d3 = c3)) :
    projMDeg K d0 d1 d2 d3 f = MvPoly.zero K 16 := by
  apply MvPoly.ext K; intro e; dsimp only [projMDeg, MvPoly.zero]
  by_cases h : mdeg0 e = d0 ∧ mdeg1 e = d1 ∧ mdeg2 e = d2 ∧ mdeg3 e = d3
  · rw [if_pos h]; exact hf e (fun hc => hne ⟨h.1.symm.trans hc.1, h.2.1.symm.trans hc.2.1, h.2.2.1.symm.trans hc.2.2.1, h.2.2.2.symm.trans hc.2.2.2⟩)
  · rw [if_neg h]

private theorem projMDeg_add (d0 d1 d2 d3 : Nat) (f g : MvPoly K 16) :
    projMDeg K d0 d1 d2 d3 (MvPoly.add f g) =
      MvPoly.add (projMDeg K d0 d1 d2 d3 f) (projMDeg K d0 d1 d2 d3 g) := by
  apply MvPoly.ext K; intro e; dsimp only [projMDeg, MvPoly.add]
  split
  · rfl
  · exact (K.zero_add K.zero).symm

private theorem projMDeg_smul (d0 d1 d2 d3 : Nat) (c : K.Carrier) (f : MvPoly K 16) :
    projMDeg K d0 d1 d2 d3 (MvPoly.smul c f) =
      MvPoly.smul c (projMDeg K d0 d1 d2 d3 f) := by
  apply MvPoly.ext K; intro e; dsimp only [projMDeg, MvPoly.smul]
  split
  · rfl
  · exact (mul_zeroK K c).symm

private theorem projMDeg_finSum {L : Nat} (d0 d1 d2 d3 : Nat) (F : Fin L → MvPoly K 16) :
    projMDeg K d0 d1 d2 d3 (finSum (MvPoly.zero K 16) MvPoly.add L F) =
      finSum (MvPoly.zero K 16) MvPoly.add L (fun j => projMDeg K d0 d1 d2 d3 (F j)) := by
  induction L with
  | zero =>
    apply MvPoly.ext K; intro e; dsimp only [finSum, projMDeg, MvPoly.zero]; split <;> rfl
  | succ L ih =>
    simp only [finSum, projMDeg_add, ih]

/-- 4-block scaling of `x : Fin 16 → K` by `lam : Fin 4 → K`. -/
private def scale4 (lam : Fin 4 → K.Carrier) (x : Fin 16 → K.Carrier) : Fin 16 → K.Carrier :=
  fun idx =>
    match idx.val with
    | 0 => K.mul (lam 0) (x idx)
    | 4 | 8 | 12 => K.mul (lam 1) (x idx)
    | 1 | 2 | 3 => K.mul (lam 2) (x idx)
    | _ => K.mul (lam 3) (x idx)

private theorem pauliAction4_scale4 (im : K.Carrier) (him : K.mul im im = K.neg K.one)
    (g h : GL2 K) (lam : Fin 4 → K.Carrier) (x : Fin 16 → K.Carrier) :
    pauliAction4 K im g h (scale4 K lam x) = scale4 K lam (pauliAction4 K im g h x) := by
  have hp : ∀ (p q : Fin 4) (y : Fin 16 → K.Carrier),
      pauliAction4 K im g h y (pidx p q) =
        finSum K.zero K.add 4 fun r => finSum K.zero K.add 4 fun s =>
          K.mul (K.mul (Ad4 K im g p r) (Ad4 K im h q s)) (y (pidx r s)) := by
    intro p q y; unfold pauliAction4
    have hc := pidx_coords p q
    have hp' : (⟨(pidx p q).val / 4, by omega⟩ : Fin 4) = p := Fin.ext hc.1
    have hq' : (⟨(pidx p q).val % 4, by omega⟩ : Fin 4) = q := Fin.ext hc.2
    simp only [hp', hq']
  funext idx
  have h00 : ∀ y, pauliAction4 K im g h y (pidx 0 0) = y (pidx 0 0) := by
    intro y; rw [hp 0 0 y]
    rw [finSum_single K 0 _ (fun r hr => finSum_zero K 4 _ (fun s => by
      rw [ad4_zero_row K im him g r, if_neg hr, zero_mulK, zero_mulK]))]
    rw [finSum_single K 0 _ (fun s hs => by
      rw [ad4_zero_row K im him h s, if_neg hs, mul_zeroK, zero_mulK])]
    rw [ad4_zero_row K im him g 0, ad4_zero_row K im him h 0, if_pos rfl, K.one_mul, K.one_mul]
  have hv : ∀ (a : Fin 3) (y : Fin 16 → K.Carrier),
      pauliAction4 K im g h y (pidx a.succ 0) =
        finSum K.zero K.add 3 (fun r => K.mul (AdMat K im g a r) (y (pidx r.succ 0))) := by
    intro a y; rw [hp a.succ 0 y, finSum_fin0_succ]
    rw [ad4_zero_col K im him g a.succ, if_neg (Fin.succ_ne_zero a)]
    rw [finSum_zero K 4 _ (fun s => by rw [zero_mulK, zero_mulK]), K.zero_add]
    apply finSum_congr K; intro r
    rw [finSum_single K 0 _ (fun s hs => by
      rw [ad4_zero_row K im him h s, if_neg hs, mul_zeroK, zero_mulK])]
    rw [ad4_zero_row K im him h 0, if_pos rfl, mul_oneK]; rfl
  have hw : ∀ (b : Fin 3) (y : Fin 16 → K.Carrier),
      pauliAction4 K im g h y (pidx 0 b.succ) =
        finSum K.zero K.add 3 (fun s => K.mul (AdMat K im h b s) (y (pidx 0 s.succ))) := by
    intro b y; rw [hp 0 b.succ y]
    rw [finSum_single K 0 _ (fun r hr => finSum_zero K 4 _ (fun s => by
      rw [ad4_zero_row K im him g r, if_neg hr, zero_mulK, zero_mulK]))]
    rw [ad4_zero_row K im him g 0, if_pos rfl, finSum_fin0_succ]
    rw [ad4_zero_col K im him h b.succ, if_neg (Fin.succ_ne_zero b), mul_zeroK, zero_mulK, K.zero_add]
    apply finSum_congr K; intro s; rw [K.one_mul]; rfl
  have hM : ∀ (a b : Fin 3) (y : Fin 16 → K.Carrier),
      pauliAction4 K im g h y (pidx a.succ b.succ) =
        finSum K.zero K.add 3 (fun r => finSum K.zero K.add 3 (fun s =>
          K.mul (K.mul (AdMat K im g a r) (AdMat K im h b s)) (y (pidx r.succ s.succ)))) := by
    intro a b y; rw [hp a.succ b.succ y, finSum_fin0_succ]
    rw [ad4_zero_col K im him g a.succ, if_neg (Fin.succ_ne_zero a)]
    rw [finSum_zero K 4 _ (fun s => by rw [zero_mulK, zero_mulK]), K.zero_add]
    apply finSum_congr K; intro r; rw [finSum_fin0_succ]
    rw [ad4_zero_col K im him h b.succ, if_neg (Fin.succ_ne_zero b), mul_zeroK, zero_mulK, K.zero_add]; rfl
  have hv_sc : ∀ a : Fin 3,
      pauliAction4 K im g h (scale4 K lam x) (pidx a.succ 0) =
        K.mul (lam 1) (pauliAction4 K im g h x (pidx a.succ 0)) := by
    intro a; rw [hv a, hv a, ← finSum_smul]; apply finSum_congr K; intro r
    have hsc : scale4 K lam x (pidx r.succ 0) = K.mul (lam 1) (x (pidx r.succ 0)) := by
      match r with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl
    rw [hsc, ← K.mul_assoc, K.mul_comm _ (lam 1), K.mul_assoc]
  have hw_sc : ∀ b : Fin 3,
      pauliAction4 K im g h (scale4 K lam x) (pidx 0 b.succ) =
        K.mul (lam 2) (pauliAction4 K im g h x (pidx 0 b.succ)) := by
    intro b; rw [hw b, hw b, ← finSum_smul]; apply finSum_congr K; intro s
    have hsc : scale4 K lam x (pidx 0 s.succ) = K.mul (lam 2) (x (pidx 0 s.succ)) := by
      match s with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl
    rw [hsc, ← K.mul_assoc, K.mul_comm _ (lam 2), K.mul_assoc]
  have hM_sc : ∀ a b : Fin 3,
      pauliAction4 K im g h (scale4 K lam x) (pidx a.succ b.succ) =
        K.mul (lam 3) (pauliAction4 K im g h x (pidx a.succ b.succ)) := by
    intro a b; rw [hM a b, hM a b, ← finSum_smul]; apply finSum_congr K; intro r
    rw [← finSum_smul]; apply finSum_congr K; intro s
    have hsc : scale4 K lam x (pidx r.succ s.succ) = K.mul (lam 3) (x (pidx r.succ s.succ)) := by
      match r, s with
      | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
      | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
      | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => rfl
    rw [hsc, ← K.mul_assoc, K.mul_comm _ (lam 3), K.mul_assoc]
  match idx with
  | ⟨0, _⟩ => exact (h00 (scale4 K lam x)).trans (congrArg (K.mul (lam 0)) (h00 x).symm)
  | ⟨1, _⟩ => exact hw_sc 0 | ⟨2, _⟩ => exact hw_sc 1 | ⟨3, _⟩ => exact hw_sc 2
  | ⟨4, _⟩ => exact hv_sc 0 | ⟨8, _⟩ => exact hv_sc 1 | ⟨12, _⟩ => exact hv_sc 2
  | ⟨5, _⟩ => exact hM_sc 0 0 | ⟨6, _⟩ => exact hM_sc 0 1 | ⟨7, _⟩ => exact hM_sc 0 2
  | ⟨9, _⟩ => exact hM_sc 1 0 | ⟨10, _⟩ => exact hM_sc 1 1 | ⟨11, _⟩ => exact hM_sc 1 2
  | ⟨13, _⟩ => exact hM_sc 2 0 | ⟨14, _⟩ => exact hM_sc 2 1 | ⟨15, _⟩ => exact hM_sc 2 2
  | ⟨_ + 16, h⟩ => omega

private theorem evalMonomial_scale4 (lam : Fin 4 → K.Carrier) (x : Fin 16 → K.Carrier) (e : Fin 16 → Nat) :
    MvPoly.evalMonomial K (scale4 K lam x) e =
      K.mul (MvPoly.evalMonomial K lam (fun j =>
        match j.val with | 0 => mdeg0 e | 1 => mdeg1 e | 2 => mdeg2 e | _ => mdeg3 e))
        (MvPoly.evalMonomial K x e) := by
  have hpow_mul : ∀ (a b : K.Carrier) (r : Nat),
      powRing K.one K.mul (K.mul a b) r = K.mul (powRing K.one K.mul a r) (powRing K.one K.mul b r) := by
    intro a b r; induction r with
    | zero => simp only [powRing, K.one_mul]
    | succ r ihr =>
      simp only [powRing, ihr]
      rw [K.mul_assoc (powRing K.one K.mul a r), ← K.mul_assoc (powRing K.one K.mul b r) a b,
          K.mul_comm (powRing K.one K.mul b r) a, K.mul_assoc a (powRing K.one K.mul b r) b, ← K.mul_assoc]
  have hpow_add : ∀ (a : K.Carrier) (r s : Nat),
      K.mul (powRing K.one K.mul a r) (powRing K.one K.mul a s) = powRing K.one K.mul a (r + s) := by
    intro a r s; induction s with
    | zero => simp only [powRing, Nat.add_zero, mul_oneK]
    | succ s ihs => simp only [powRing]; rw [← K.mul_assoc]; exact congrArg (fun z => K.mul z a) ihs
  have hfp_mul : ∀ (m : Nat) (A B : Fin m → K.Carrier),
      finProd K.one K.mul m (fun i => K.mul (A i) (B i)) =
        K.mul (finProd K.one K.mul m A) (finProd K.one K.mul m B) := by
    intro m; induction m with
    | zero => intro _ _; simp only [finProd, K.one_mul]
    | succ m ihm =>
      intro A B; simp only [finProd, ihm]
      rw [K.mul_assoc (finProd K.one K.mul m _), ← K.mul_assoc (finProd K.one K.mul m _) (A _) (B _),
          K.mul_comm (finProd K.one K.mul m _) (A _), K.mul_assoc (A _), ← K.mul_assoc]
  let sc : Fin 16 → K.Carrier := fun idx =>
    match idx.val with
    | 0 => lam 0
    | 4 | 8 | 12 => lam 1
    | 1 | 2 | 3 => lam 2
    | _ => lam 3
  have hsc : ∀ idx : Fin 16, scale4 K lam x idx = K.mul (sc idx) (x idx) := fun idx => by
    match idx with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩
    | ⟨8, _⟩ | ⟨9, _⟩ | ⟨10, _⟩ | ⟨11, _⟩ | ⟨12, _⟩ | ⟨13, _⟩ | ⟨14, _⟩ | ⟨15, _⟩ => rfl
    | ⟨_ + 16, h⟩ => omega
  unfold MvPoly.evalMonomial
  have hlhs : finProd K.one K.mul 16 (fun i => powRing K.one K.mul (scale4 K lam x i) (e i)) =
      K.mul (finProd K.one K.mul 16 (fun i => powRing K.one K.mul (sc i) (e i)))
            (finProd K.one K.mul 16 (fun i => powRing K.one K.mul (x i) (e i))) := by
    rw [← hfp_mul]; apply finProd_congr K; intro i; rw [hsc i, hpow_mul]
  rw [hlhs]; congr 1
  simp only [finProd, K.one_mul, sc, mdeg0, mdeg1, mdeg2, mdeg3]
  let p := fun (k : Fin 4) (n : Nat) => powRing K.one K.mul (lam k) n
  change K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul
    (p 0 (e 0)) (p 2 (e 1))) (p 2 (e 2))) (p 2 (e 3))) (p 1 (e 4))) (p 3 (e 5))) (p 3 (e 6))) (p 3 (e 7)))
    (p 1 (e 8))) (p 3 (e 9))) (p 3 (e 10))) (p 3 (e 11))) (p 1 (e 12))) (p 3 (e 13))) (p 3 (e 14))) (p 3 (e 15)) =
    K.mul (K.mul (K.mul (p 0 (e 0)) (p 1 (e 4 + e 8 + e 12))) (p 2 (e 1 + e 2 + e 3)))
      (p 3 (e 5 + e 6 + e 7 + e 9 + e 10 + e 11 + e 13 + e 14 + e 15))
  have ha : ∀ k r s, K.mul (p k r) (p k s) = p k (r + s) := fun k r s => hpow_add (lam k) r s
  rw [← ha 1 (e 4 + e 8) (e 12), ← ha 1 (e 4) (e 8)]
  rw [← ha 2 (e 1 + e 2) (e 3), ← ha 2 (e 1) (e 2)]
  rw [← ha 3 _ (e 15), ← ha 3 _ (e 14), ← ha 3 _ (e 13), ← ha 3 _ (e 11),
      ← ha 3 _ (e 10), ← ha 3 _ (e 9), ← ha 3 _ (e 7), ← ha 3 (e 5) (e 6)]
  simp only [K.mul_assoc]
  have hsw : ∀ x y z : K.Carrier, K.mul x (K.mul y z) = K.mul y (K.mul x z) := fun x y z => by
    rw [← K.mul_assoc, K.mul_comm x y, K.mul_assoc]
  congr 1
  rw [hsw (p 2 (e 3)) (p 1 (e 4)), hsw (p 2 (e 2)) (p 1 (e 4)), hsw (p 2 (e 1)) (p 1 (e 4))]
  congr 1
  rw [hsw (p 3 (e 7)) (p 1 (e 8)), hsw (p 3 (e 6)) (p 1 (e 8)), hsw (p 3 (e 5)) (p 1 (e 8)),
      hsw (p 2 (e 3)) (p 1 (e 8)), hsw (p 2 (e 2)) (p 1 (e 8)), hsw (p 2 (e 1)) (p 1 (e 8))]
  congr 1
  rw [hsw (p 3 (e 11)) (p 1 (e 12)), hsw (p 3 (e 10)) (p 1 (e 12)), hsw (p 3 (e 9)) (p 1 (e 12)),
      hsw (p 3 (e 7)) (p 1 (e 12)), hsw (p 3 (e 6)) (p 1 (e 12)), hsw (p 3 (e 5)) (p 1 (e 12)),
      hsw (p 2 (e 3)) (p 1 (e 12)), hsw (p 2 (e 2)) (p 1 (e 12)), hsw (p 2 (e 1)) (p 1 (e 12))]

/-- Multihomogeneous projection preserves `PauliInv K im`! -/
private theorem boxSum_mul_right {m D : Nat} (F : (Fin m → Nat) → K.Carrier) (c : K.Carrier) :
    K.mul (boxSum K.zero K.add m D F) c = boxSum K.zero K.add m D (fun e => K.mul (F e) c) := by
  induction m with
  | zero => rfl
  | succ m ihm =>
    simp only [boxSum]; rw [← finSum_mul_right K]
    apply finSum_congr K; intro k; exact ihm _

private theorem boxSum_neg {m D : Nat} (F : (Fin m → Nat) → K.Carrier) :
    boxSum K.zero K.add m D (fun e => K.neg (F e)) = K.neg (boxSum K.zero K.add m D F) := by
  induction m with
  | zero => rfl
  | succ m ihm =>
    simp only [boxSum]
    have hfn : ∀ (n : Nat) (g : Fin n → K.Carrier),
        finSum K.zero K.add n (fun i => K.neg (g i)) = K.neg (finSum K.zero K.add n g) := by
      intro n; induction n with
      | zero => intro _; simp only [finSum, neg_zeroK]
      | succ n ihn => intro g; simp only [finSum, ihn, neg_add_distribK]
    rw [finSum_congr K (fun k => ihm _), hfn]

private theorem boxSum_swap {m n D : Nat} (F : (Fin m → Nat) → (Fin n → Nat) → K.Carrier) :
    boxSum K.zero K.add m D (fun e1 => boxSum K.zero K.add n D (fun e2 => F e1 e2)) =
      boxSum K.zero K.add n D (fun e2 => boxSum K.zero K.add m D (fun e1 => F e1 e2)) := by
  induction m with
  | zero => rfl
  | succ m ihm =>
    simp only [boxSum]
    rw [finSum_congr K (fun k => ihm (fun e1 e2 => F (finCons k.val e1) e2))]
    have hfb : ∀ (L : Nat) (H : Fin L → (Fin n → Nat) → K.Carrier),
        finSum K.zero K.add L (fun k => boxSum K.zero K.add n D (H k)) =
          boxSum K.zero K.add n D (fun e2 => finSum K.zero K.add L (fun k => H k e2)) := by
      intro L; induction L with
      | zero => intro H; simp only [finSum]; exact (boxSum_zero K n D _ (fun _ _ => rfl)).symm
      | succ L ihL => intro H; simp only [finSum]; rw [ihL, ← boxSum_add K]
    exact hfb (D + 1) _

private theorem projMDeg_pauliInv (im : K.Carrier) (him : K.mul im im = K.neg K.one)
    (d0 d1 d2 d3 : Nat) (f : MvPoly K 16) (hf : PauliInv K im f) :
    PauliInv K im (projMDeg K d0 d1 d2 d3 f) := by
  intro g h x
  obtain ⟨D, hD⟩ := f.hasDegBound
  let P : MvPoly K 4 :=
    ⟨fun c => subK K
        (MvPoly.eval (projMDeg K (c 0) (c 1) (c 2) (c 3) f) (pauliAction4 K im g h x))
        (MvPoly.eval (projMDeg K (c 0) (c 1) (c 2) (c 3) f) x),
     ⟨D, fun c hc => by
        have hzero : projMDeg K (c 0) (c 1) (c 2) (c 3) f = MvPoly.zero K 16 := by
          apply MvPoly.ext K; intro e; dsimp only [projMDeg, MvPoly.zero]
          by_cases hm : mdeg0 e = c 0 ∧ mdeg1 e = c 1 ∧ mdeg2 e = c 2 ∧ mdeg3 e = c 3
          · rw [if_pos hm]
            apply hD e
            have htot := mdeg_sum_eq_totalDeg e
            have hct : totalDeg c = c 0 + c 1 + c 2 + c 3 := by change 0 + c 0 + c 1 + c 2 + c 3 = _; omega
            omega
          · rw [if_neg hm]
        rw [hzero, MvPoly.eval_zero, MvPoly.eval_zero, subK, neg_zeroK, add_zeroK]⟩⟩
  have hPeval : ∀ lam : Fin 4 → K.Carrier, MvPoly.eval P lam = K.zero := by
    intro lam
    have hsplit : ∀ y : Fin 16 → K.Carrier,
        MvPoly.eval f (scale4 K lam y) =
          boxSum K.zero K.add 4 D (fun c =>
            K.mul (MvPoly.eval (projMDeg K (c 0) (c 1) (c 2) (c 3) f) y) (MvPoly.evalMonomial K lam c)) := by
      intro y
      rw [MvPoly.eval_eq_boxSum K f (scale4 K lam y) D hD]
      have hinner : ∀ c : Fin 4 → Nat,
          K.mul (MvPoly.eval (projMDeg K (c 0) (c 1) (c 2) (c 3) f) y) (MvPoly.evalMonomial K lam c) =
            boxSum K.zero K.add 16 D (fun e =>
              if mdeg0 e = c 0 ∧ mdeg1 e = c 1 ∧ mdeg2 e = c 2 ∧ mdeg3 e = c 3 then
                K.mul (f.coeff e) (MvPoly.evalMonomial K (scale4 K lam y) e)
              else K.zero) := by
        intro c
        have hprojD : ∀ e : Fin 16 → Nat, D < totalDeg e →
            (projMDeg K (c 0) (c 1) (c 2) (c 3) f).coeff e = K.zero := by
          intro e he; dsimp only [projMDeg]
          by_cases hm : mdeg0 e = c 0 ∧ mdeg1 e = c 1 ∧ mdeg2 e = c 2 ∧ mdeg3 e = c 3
          · rw [if_pos hm]; exact hD e he
          · rw [if_neg hm]
        rw [MvPoly.eval_eq_boxSum K (projMDeg K (c 0) (c 1) (c 2) (c 3) f) y D hprojD]
        rw [boxSum_mul_right K]
        apply boxSum_congr K; intro e _
        dsimp only [projMDeg]
        by_cases hm : mdeg0 e = c 0 ∧ mdeg1 e = c 1 ∧ mdeg2 e = c 2 ∧ mdeg3 e = c 3
        · rw [if_pos hm, if_pos hm, evalMonomial_scale4 K lam y e]
          have hcm : (fun j : Fin 4 => match j.val with | 0 => mdeg0 e | 1 => mdeg1 e | 2 => mdeg2 e | _ => mdeg3 e) = c := by
            funext j; match j with
            | ⟨0, _⟩ => exact hm.1
            | ⟨1, _⟩ => exact hm.2.1
            | ⟨2, _⟩ => exact hm.2.2.1
            | ⟨3, _⟩ => exact hm.2.2.2
            | ⟨_ + 4, h⟩ => omega
          rw [hcm, K.mul_assoc, K.mul_comm (MvPoly.evalMonomial K y e)]
        · rw [if_neg hm, if_neg hm, zero_mulK, zero_mulK]
      rw [boxSum_congr K (fun c _ => hinner c), boxSum_swap K]
      apply boxSum_congr K; intro e _
      by_cases hle : totalDeg e ≤ D
      · let ce : Fin 4 → Nat := fun j =>
          match j.val with | 0 => mdeg0 e | 1 => mdeg1 e | 2 => mdeg2 e | _ => mdeg3 e
        have hce_le : ∀ j : Fin 4, ce j ≤ D := by
          have htot := mdeg_sum_eq_totalDeg e
          intro j; match j with
          | ⟨0, _⟩ => change mdeg0 e ≤ D; omega
          | ⟨1, _⟩ => change mdeg1 e ≤ D; omega
          | ⟨2, _⟩ => change mdeg2 e ≤ D; omega
          | ⟨3, _⟩ => change mdeg3 e ≤ D; omega
          | ⟨_ + 4, h⟩ => omega
        rw [boxSum_single K ce hce_le _ (fun c _ hne => by
          rw [if_neg]; intro hm; apply hne; funext j
          match j with
          | ⟨0, _⟩ => exact hm.1.symm
          | ⟨1, _⟩ => exact hm.2.1.symm
          | ⟨2, _⟩ => exact hm.2.2.1.symm
          | ⟨3, _⟩ => exact hm.2.2.2.symm
          | ⟨_ + 4, h⟩ => omega)]
        rw [if_pos ⟨rfl, rfl, rfl, rfl⟩]
      · rw [hD e (by omega), zero_mulK]
        symm; apply boxSum_zero K; intro c _
        by_cases hm : mdeg0 e = c 0 ∧ mdeg1 e = c 1 ∧ mdeg2 e = c 2 ∧ mdeg3 e = c 3
        · simp only [if_pos hm]
        · simp only [if_neg hm]
    rw [MvPoly.eval_eq_boxSum K P lam D (fun c hc => by
      dsimp only [P]
      have hzero : projMDeg K (c 0) (c 1) (c 2) (c 3) f = MvPoly.zero K 16 := by
        apply MvPoly.ext K; intro e; dsimp only [projMDeg, MvPoly.zero]
        by_cases hm : mdeg0 e = c 0 ∧ mdeg1 e = c 1 ∧ mdeg2 e = c 2 ∧ mdeg3 e = c 3
        · rw [if_pos hm]; apply hD e
          have htot := mdeg_sum_eq_totalDeg e
          have hct : totalDeg c = c 0 + c 1 + c 2 + c 3 := by change 0 + c 0 + c 1 + c 2 + c 3 = _; omega
          omega
        · rw [if_neg hm]
      rw [hzero, MvPoly.eval_zero, MvPoly.eval_zero, subK, neg_zeroK, add_zeroK])]
    have hsub : boxSum K.zero K.add 4 D (fun c => K.mul (P.coeff c) (MvPoly.evalMonomial K lam c)) =
        subK K (MvPoly.eval f (scale4 K lam (pauliAction4 K im g h x))) (MvPoly.eval f (scale4 K lam x)) := by
      rw [hsplit (pauliAction4 K im g h x), hsplit x, subK, ← boxSum_neg K, ← boxSum_add K]
      apply boxSum_congr K; intro c _
      dsimp only [P, subK]; rw [right_distribK, neg_mulK]
    rw [hsub, ← pauliAction4_scale4 K im him g h lam x, hf g h (scale4 K lam x), subK, K.add_neg]
  have hP0 := eval_eq_zero_imp_eq_zero K P hPeval
  have hc := congrArg (fun q => q.coeff (fun j => match j.val with | 0 => d0 | 1 => d1 | 2 => d2 | _ => d3)) hP0
  dsimp only [P, MvPoly.zero] at hc
  exact (sub_eq_zero_iffK K).mp hc

/-! ### Row/Column Parity & Low-Degree Classification via `gl2_pauli` and `gl2_cyclic` -/

private def rowSum (a : Fin 3) (e : Fin 16 → Nat) : Nat :=
  e (pidx a.succ 0) + e (pidx a.succ 1) + e (pidx a.succ 2) + e (pidx a.succ 3)

private def colSum (b : Fin 3) (e : Fin 16 → Nat) : Nat :=
  e (pidx 0 b.succ) + e (pidx 1 b.succ) + e (pidx 2 b.succ) + e (pidx 3 b.succ)

private def signRow (c : Fin 3) (idx : Fin 16) : K.Carrier :=
  if idx.val / 4 = 0 ∨ idx.val / 4 = c.val + 1 then K.one else K.neg K.one

private def signCol (c : Fin 3) (idx : Fin 16) : K.Carrier :=
  if idx.val % 4 = 0 ∨ idx.val % 4 = c.val + 1 then K.one else K.neg K.one

private theorem pauliAction4_gl2_pauli_left (im : K.Carrier) (him : K.mul im im = K.neg K.one)
    (c : Fin 3) (x : Fin 16 → K.Carrier) :
    pauliAction4 K im (gl2_pauli K im him c) (gl2_id K) x =
      fun idx => K.mul (signRow K c idx) (x idx) := by
  funext idx; unfold pauliAction4
  let p : Fin 4 := ⟨idx.val / 4, by omega⟩
  let q : Fin 4 := ⟨idx.val % 4, by omega⟩
  have hq_diag : ∀ s : Fin 4, Ad4 K im (gl2_id K) q s = if q = s then K.one else K.zero :=
    ad4_gl2_id K im him q
  have hp_diag : ∀ r : Fin 4, Ad4 K im (gl2_pauli K im him c) p r =
      if p = r then (if p.val = 0 ∨ p.val = c.val + 1 then K.one else K.neg K.one) else K.zero := by
    intro r
    cases p using Fin.cases with
    | zero =>
      rw [ad4_zero_row K im him (gl2_pauli K im him c) r]
      by_cases hr : r = 0
      · subst hr; rw [if_pos rfl, if_pos rfl, if_pos (Or.inl (Fin.val_zero 4))]
      · rw [if_neg hr, if_neg (Ne.symm hr)]
    | succ a =>
      cases r using Fin.cases with
      | zero =>
        rw [ad4_zero_col K im him (gl2_pauli K im him c) a.succ, if_neg (Fin.succ_ne_zero a),
            if_neg (Fin.succ_ne_zero a)]
      | succ r' =>
        change AdMat K im (gl2_pauli K im him c) a r' = _
        rw [adMat_gl2_pauli K im him c a r']
        by_cases har : a = r'
        · subst har; rw [if_pos rfl, if_pos rfl]
          by_cases hac : a = c
          · subst hac; rw [if_pos rfl, if_pos (Or.inr (Fin.val_succ a))]
          · rw [if_neg hac, if_neg]; intro h; rcases h with h0 | h1
            · simp [Fin.succ] at h0
            · exact hac (Fin.ext (by simp [Fin.succ] at h1; omega))
        · rw [if_neg har, if_neg (fun h => har (Fin.succ_inj.mp h))]
  rw [finSum_single K p _ (fun r hr => finSum_zero K 4 _ (fun s => by
    rw [hp_diag r, if_neg (Ne.symm hr), zero_mulK, zero_mulK]))]
  rw [finSum_single K q _ (fun s hs => by
    rw [hq_diag s, if_neg (Ne.symm hs), mul_zeroK, zero_mulK])]
  rw [hp_diag p, hq_diag q, if_pos rfl, if_pos rfl, mul_oneK]
  have hidx : pidx p q = idx := Fin.ext (by simp [pidx, p, q]; omega)
  rw [hidx]; rfl

private theorem pauliAction4_gl2_pauli_right (im : K.Carrier) (him : K.mul im im = K.neg K.one)
    (c : Fin 3) (x : Fin 16 → K.Carrier) :
    pauliAction4 K im (gl2_id K) (gl2_pauli K im him c) x =
      fun idx => K.mul (signCol K c idx) (x idx) := by
  funext idx; unfold pauliAction4
  let p : Fin 4 := ⟨idx.val / 4, by omega⟩
  let q : Fin 4 := ⟨idx.val % 4, by omega⟩
  have hp_diag : ∀ r : Fin 4, Ad4 K im (gl2_id K) p r = if p = r then K.one else K.zero :=
    ad4_gl2_id K im him p
  have hq_diag : ∀ s : Fin 4, Ad4 K im (gl2_pauli K im him c) q s =
      if q = s then (if q.val = 0 ∨ q.val = c.val + 1 then K.one else K.neg K.one) else K.zero := by
    intro s
    cases q using Fin.cases with
    | zero =>
      rw [ad4_zero_row K im him (gl2_pauli K im him c) s]
      by_cases hs : s = 0
      · subst hs; rw [if_pos rfl, if_pos rfl, if_pos (Or.inl (Fin.val_zero 4))]
      · rw [if_neg hs, if_neg (Ne.symm hs)]
    | succ b =>
      cases s using Fin.cases with
      | zero =>
        rw [ad4_zero_col K im him (gl2_pauli K im him c) b.succ, if_neg (Fin.succ_ne_zero b),
            if_neg (Fin.succ_ne_zero b)]
      | succ s' =>
        change AdMat K im (gl2_pauli K im him c) b s' = _
        rw [adMat_gl2_pauli K im him c b s']
        by_cases hbs : b = s'
        · subst hbs; rw [if_pos rfl, if_pos rfl]
          by_cases hbc : b = c
          · subst hbc; rw [if_pos rfl, if_pos (Or.inr (Fin.val_succ b))]
          · rw [if_neg hbc, if_neg]; intro h; rcases h with h0 | h1
            · simp [Fin.succ] at h0
            · exact hbc (Fin.ext (by simp [Fin.succ] at h1; omega))
        · rw [if_neg hbs, if_neg (fun h => hbs (Fin.succ_inj.mp h))]
  rw [finSum_single K p _ (fun r hr => finSum_zero K 4 _ (fun s => by
    rw [hp_diag r, if_neg (Ne.symm hr), zero_mulK, zero_mulK]))]
  rw [finSum_single K q _ (fun s hs => by
    rw [hq_diag s, if_neg (Ne.symm hs), mul_zeroK, zero_mulK])]
  rw [hp_diag p, hq_diag q, if_pos rfl, if_pos rfl, K.one_mul]
  have hidx : pidx p q = idx := Fin.ext (by simp [pidx, p, q]; omega)
  rw [hidx]; rfl

private theorem coeff_eq_of_diag_inv {n : Nat} (f : MvPoly K n) (s : Fin n → K.Carrier)
    (hinv : ∀ x : Fin n → K.Carrier, MvPoly.eval f (fun i => K.mul (s i) (x i)) = MvPoly.eval f x)
    (e : Fin n → Nat) :
    K.mul (f.coeff e) (MvPoly.evalMonomial K s e) = f.coeff e := by
  let g : MvPoly K n :=
    ⟨fun α => K.mul (f.coeff α) (MvPoly.evalMonomial K s α),
     by obtain ⟨D, hD⟩ := f.hasDegBound; exact ⟨D, fun α hα => by rw [hD α hα, zero_mulK]⟩⟩
  have hg : g = f := by
    apply MvPoly.eq_of_eval_eq K; intro x
    obtain ⟨D, hD⟩ := f.hasDegBound
    rw [MvPoly.eval_eq_boxSum K g x D (fun α hα => by dsimp only [g]; rw [hD α hα, zero_mulK])]
    rw [← hinv x, MvPoly.eval_eq_boxSum K f _ D hD]
    apply boxSum_congr K; intro α _
    dsimp only [g]; rw [K.mul_assoc]; congr 1
    have hpow_mul : ∀ (a b : K.Carrier) (r : Nat),
        K.mul (powRing K.one K.mul a r) (powRing K.one K.mul b r) = powRing K.one K.mul (K.mul a b) r := by
      intro a b r; induction r with
      | zero => simp only [powRing, K.one_mul]
      | succ r ihr =>
        simp only [powRing, ← ihr]
        rw [K.mul_assoc (powRing K.one K.mul a r), ← K.mul_assoc a (powRing K.one K.mul b r) b,
            K.mul_comm a (powRing K.one K.mul b r), K.mul_assoc (powRing K.one K.mul b r) a b, ← K.mul_assoc]
    have hfp : ∀ (m : Nat) (A B : Fin m → K.Carrier),
        K.mul (finProd K.one K.mul m A) (finProd K.one K.mul m B) =
          finProd K.one K.mul m (fun i => K.mul (A i) (B i)) := by
      intro m; induction m with
      | zero => intro _ _; simp only [finProd, K.one_mul]
      | succ m ihm =>
        intro A B; simp only [finProd]
        rw [← ihm (fun i => A i.castSucc) (fun i => B i.castSucc)]
        rw [K.mul_assoc (finProd K.one K.mul m (fun i => A i.castSucc)),
            ← K.mul_assoc (A (Fin.last m)) (finProd K.one K.mul m (fun i => B i.castSucc)) (B (Fin.last m)),
            K.mul_comm (A (Fin.last m)) (finProd K.one K.mul m (fun i => B i.castSucc)),
            K.mul_assoc (finProd K.one K.mul m (fun i => B i.castSucc)), ← K.mul_assoc]
    unfold MvPoly.evalMonomial; rw [hfp]; apply finProd_congr K; intro i; exact hpow_mul _ _ _
  exact congrArg (fun q => q.coeff e) hg

private theorem pow_neg_one_eq (n : Nat) :
    powRing K.one K.mul (K.neg K.one) n = if n % 2 = 0 then K.one else K.neg K.one := by
  induction n with
  | zero => simp only [powRing, Nat.zero_mod, ↓reduceIte]
  | succ n ih =>
    simp only [powRing, ih]
    by_cases h : n % 2 = 0
    · rw [if_pos h, if_neg (by omega), K.one_mul]
    · rw [if_neg h, if_pos (by omega), neg_one_mulK, neg_negK]

/-- For every `f ∈ PauliInv K im` and every multi-index `e` with `f.coeff e ≠ 0`,
    `rowSum 0 e % 2 = rowSum 1 e % 2 = rowSum 2 e % 2` and
    `colSum 0 e % 2 = colSum 1 e % 2 = colSum 2 e % 2`. -/
private theorem pauliInv_row_col_parity (im : K.Carrier) (him : K.mul im im = K.neg K.one)
    (f : MvPoly K 16) (hf : PauliInv K im f) (e : Fin 16 → Nat) (hne : f.coeff e ≠ K.zero) :
    (rowSum 0 e % 2 = rowSum 1 e % 2 ∧ rowSum 1 e % 2 = rowSum 2 e % 2) ∧
    (colSum 0 e % 2 = colSum 1 e % 2 ∧ colSum 1 e % 2 = colSum 2 e % 2) := by
  have hneg1_ne_1 : K.neg K.one ≠ K.one := fun h => by
    have h2 : twoK K = K.zero := by
      unfold twoK
      have := K.add_neg K.one; rw [h] at this; exact this
    exact twoK_ne_zero4 K h2
  have hpow1 : ∀ n : Nat, powRing K.one K.mul K.one n = K.one := fun n => by
    induction n with | zero => rfl | succ n ih => simp only [powRing, ih, K.one_mul]
  have hpow_add : ∀ r s : Nat,
      K.mul (powRing K.one K.mul (K.neg K.one) r) (powRing K.one K.mul (K.neg K.one) s) =
        powRing K.one K.mul (K.neg K.one) (r + s) := by
    intro r s; induction s with
    | zero => simp only [powRing, Nat.add_zero, mul_oneK]
    | succ s ihs => simp only [powRing]; rw [← K.mul_assoc]; exact congrArg (fun z => K.mul z _) ihs
  have hrow : ∀ c : Fin 3, MvPoly.evalMonomial K (signRow K c) e = K.one := by
    intro c
    have h1 := coeff_eq_of_diag_inv K f (signRow K c) (fun x => by
      rw [← pauliAction4_gl2_pauli_left K im him c x]; exact hf _ _ x) e
    have h2 : K.mul (f.coeff e) (MvPoly.evalMonomial K (signRow K c) e) = K.mul (f.coeff e) K.one := by
      rw [h1, mul_oneK]
    exact mul_left_cancelK K hne h2
  have hcol : ∀ c : Fin 3, MvPoly.evalMonomial K (signCol K c) e = K.one := by
    intro c
    have h1 := coeff_eq_of_diag_inv K f (signCol K c) (fun x => by
      rw [← pauliAction4_gl2_pauli_right K im him c x]; exact hf _ _ x) e
    have h2 : K.mul (f.coeff e) (MvPoly.evalMonomial K (signCol K c) e) = K.mul (f.coeff e) K.one := by
      rw [h1, mul_oneK]
    exact mul_left_cancelK K hne h2
  have hrow_ev : ∀ c : Fin 3, MvPoly.evalMonomial K (signRow K c) e =
      powRing K.one K.mul (K.neg K.one)
        ((if c.val = 0 then 0 else rowSum 0 e) + (if c.val = 1 then 0 else rowSum 1 e) + (if c.val = 2 then 0 else rowSum 2 e)) := by
    intro c; unfold MvPoly.evalMonomial
    let p1 := fun n => powRing K.one K.mul K.one n
    let pm := fun n => powRing K.one K.mul (K.neg K.one) n
    match c with
    | ⟨0, _⟩ =>
      change K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one
        (p1 (e 0))) (p1 (e 1))) (p1 (e 2))) (p1 (e 3))) (p1 (e 4))) (p1 (e 5))) (p1 (e 6))) (p1 (e 7)))
        (pm (e 8))) (pm (e 9))) (pm (e 10))) (pm (e 11))) (pm (e 12))) (pm (e 13))) (pm (e 14))) (pm (e 15)) =
        pm (0 + (e 8 + e 9 + e 10 + e 11) + (e 12 + e 13 + e 14 + e 15))
      simp only [p1, pm, hpow1, K.one_mul, hpow_add]; congr 1; omega
    | ⟨1, _⟩ =>
      change K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one
        (p1 (e 0))) (p1 (e 1))) (p1 (e 2))) (p1 (e 3))) (pm (e 4))) (pm (e 5))) (pm (e 6))) (pm (e 7)))
        (p1 (e 8))) (p1 (e 9))) (p1 (e 10))) (p1 (e 11))) (pm (e 12))) (pm (e 13))) (pm (e 14))) (pm (e 15)) =
        pm ((e 4 + e 5 + e 6 + e 7) + 0 + (e 12 + e 13 + e 14 + e 15))
      simp only [p1, pm, hpow1, K.one_mul, mul_oneK, hpow_add]; congr 1; omega
    | ⟨2, _⟩ =>
      change K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one
        (p1 (e 0))) (p1 (e 1))) (p1 (e 2))) (p1 (e 3))) (pm (e 4))) (pm (e 5))) (pm (e 6))) (pm (e 7)))
        (pm (e 8))) (pm (e 9))) (pm (e 10))) (pm (e 11))) (p1 (e 12))) (p1 (e 13))) (p1 (e 14))) (p1 (e 15)) =
        pm ((e 4 + e 5 + e 6 + e 7) + (e 8 + e 9 + e 10 + e 11) + 0)
      simp only [p1, pm, hpow1, K.one_mul, mul_oneK, hpow_add]; congr 1; omega
  have hcol_ev : ∀ c : Fin 3, MvPoly.evalMonomial K (signCol K c) e =
      powRing K.one K.mul (K.neg K.one)
        ((if c.val = 0 then 0 else colSum 0 e) + (if c.val = 1 then 0 else colSum 1 e) + (if c.val = 2 then 0 else colSum 2 e)) := by
    intro c; unfold MvPoly.evalMonomial
    let p1 := fun n => powRing K.one K.mul K.one n
    let pm := fun n => powRing K.one K.mul (K.neg K.one) n
    match c with
    | ⟨0, _⟩ =>
      change K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one
        (p1 (e 0))) (p1 (e 1))) (pm (e 2))) (pm (e 3))) (p1 (e 4))) (p1 (e 5))) (pm (e 6))) (pm (e 7)))
        (p1 (e 8))) (p1 (e 9))) (pm (e 10))) (pm (e 11))) (p1 (e 12))) (p1 (e 13))) (pm (e 14))) (pm (e 15)) =
        pm (0 + (e 2 + e 6 + e 10 + e 14) + (e 3 + e 7 + e 11 + e 15))
      simp only [p1, pm, hpow1, K.one_mul, mul_oneK, hpow_add]; congr 1; omega
    | ⟨1, _⟩ =>
      change K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one
        (p1 (e 0))) (pm (e 1))) (p1 (e 2))) (pm (e 3))) (p1 (e 4))) (pm (e 5))) (p1 (e 6))) (pm (e 7)))
        (p1 (e 8))) (pm (e 9))) (p1 (e 10))) (pm (e 11))) (p1 (e 12))) (pm (e 13))) (p1 (e 14))) (pm (e 15)) =
        pm ((e 1 + e 5 + e 9 + e 13) + 0 + (e 3 + e 7 + e 11 + e 15))
      simp only [p1, pm, hpow1, K.one_mul, mul_oneK, hpow_add]; congr 1; omega
    | ⟨2, _⟩ =>
      change K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one
        (p1 (e 0))) (pm (e 1))) (pm (e 2))) (p1 (e 3))) (p1 (e 4))) (pm (e 5))) (pm (e 6))) (p1 (e 7)))
        (p1 (e 8))) (pm (e 9))) (pm (e 10))) (p1 (e 11))) (p1 (e 12))) (pm (e 13))) (pm (e 14))) (p1 (e 15)) =
        pm ((e 1 + e 5 + e 9 + e 13) + (e 2 + e 6 + e 10 + e 14) + 0)
      simp only [p1, pm, hpow1, K.one_mul, mul_oneK, hpow_add]; congr 1; omega
  have heven : ∀ n : Nat, powRing K.one K.mul (K.neg K.one) n = K.one → n % 2 = 0 := by
    intro n hn; rw [pow_neg_one_eq K n] at hn
    by_cases h : n % 2 = 0
    · exact h
    · rw [if_neg h] at hn; exact absurd hn hneg1_ne_1
  have hr0 := heven _ ((hrow_ev 0).symm.trans (hrow 0))
  have hr1 := heven _ ((hrow_ev 1).symm.trans (hrow 1))
  have hr2 := heven _ ((hrow_ev 2).symm.trans (hrow 2))
  have hc0 := heven _ ((hcol_ev 0).symm.trans (hcol 0))
  have hc1 := heven _ ((hcol_ev 1).symm.trans (hcol 1))
  have hc2 := heven _ ((hcol_ev 2).symm.trans (hcol 2))
  dsimp at hr0 hr1 hr2 hc0 hc1 hc2
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

private theorem pauliInv_mdeg_constraint (im : K.Carrier) (him : K.mul im im = K.neg K.one)
    (f : MvPoly K 16) (hf : PauliInv K im f) (e : Fin 16 → Nat) (hne : f.coeff e ≠ K.zero) :
    ((mdeg1 e + mdeg3 e) % 2 = 0 ∨ 3 ≤ mdeg1 e + mdeg3 e) ∧
    ((mdeg2 e + mdeg3 e) % 2 = 0 ∨ 3 ≤ mdeg2 e + mdeg3 e) := by
  have hp := pauliInv_row_col_parity K im him f hf e hne
  have hrtot : rowSum 0 e + rowSum 1 e + rowSum 2 e = mdeg1 e + mdeg3 e := by
    change (e 4 + e 5 + e 6 + e 7) + (e 8 + e 9 + e 10 + e 11) + (e 12 + e 13 + e 14 + e 15) =
      (e 4 + e 8 + e 12) + (e 5 + e 6 + e 7 + e 9 + e 10 + e 11 + e 13 + e 14 + e 15); omega
  have hctot : colSum 0 e + colSum 1 e + colSum 2 e = mdeg2 e + mdeg3 e := by
    change (e 1 + e 5 + e 9 + e 13) + (e 2 + e 6 + e 10 + e 14) + (e 3 + e 7 + e 11 + e 15) =
      (e 1 + e 2 + e 3) + (e 5 + e 6 + e 7 + e 9 + e 10 + e 11 + e 13 + e 14 + e 15); omega
  omega

private theorem pauliInv_zero_of_mdeg_one (im : K.Carrier) (him : K.mul im im = K.neg K.one)
    (d0 d1 d2 d3 : Nat) (h1 : d1 + d3 = 1 ∨ d2 + d3 = 1)
    (f : MvPoly K 16) (hf : PauliInv K im f) (hm : IsMHom K d0 d1 d2 d3 f) :
    f = MvPoly.zero K 16 := by
  apply MvPoly.ext K; intro e; dsimp only [MvPoly.zero]
  by_contra hne
  have hmc := pauliInv_mdeg_constraint K im him f hf e hne
  have hd : mdeg0 e = d0 ∧ mdeg1 e = d1 ∧ mdeg2 e = d2 ∧ mdeg3 e = d3 := by
    by_contra hnot; exact hne (hm e hnot)
  omega

private def permRow (idx : Fin 16) : Fin 16 :=
  match idx.val with
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3
  | 4 => 12 | 8 => 4 | 12 => 8
  | 5 => 13 | 9 => 5 | 13 => 9
  | 6 => 14 | 10 => 6 | 14 => 10
  | 7 => 15 | 11 => 7 | 15 => 11
  | _ => 0

private def permCol (idx : Fin 16) : Fin 16 :=
  match idx.val with
  | 0 => 0 | 4 => 4 | 8 => 8 | 12 => 12
  | 1 => 3 | 2 => 1 | 3 => 2
  | 5 => 7 | 6 => 5 | 7 => 6
  | 9 => 11 | 10 => 9 | 11 => 10
  | 13 => 15 | 14 => 13 | 15 => 14
  | _ => 0

private theorem ad4_cyclic_val (im : K.Carrier) (him : K.mul im im = K.neg K.one) (p r : Fin 4) :
    Ad4 K im (gl2_cyclic K im him) p r =
      match p.val, r.val with
      | 0, 0 => K.one | 1, 3 => K.one | 2, 1 => K.one | 3, 2 => K.one | _, _ => K.zero := by
  cases p using Fin.cases with
  | zero =>
    rw [ad4_zero_row K im him _ r]
    match r with
    | ⟨0, _⟩ =>
      have h0 : (⟨0, by omega⟩ : Fin 4) = 0 := Fin.ext rfl
      rw [if_pos h0]; rfl
    | ⟨1, _⟩ => rw [if_neg (fun h => by have := congrArg Fin.val h; simp at this)]; rfl
    | ⟨2, _⟩ => rw [if_neg (fun h => by have := congrArg Fin.val h; simp at this)]; rfl
    | ⟨3, _⟩ => rw [if_neg (fun h => by have := congrArg Fin.val h; simp at this)]; rfl
  | succ a =>
    cases r using Fin.cases with
    | zero =>
      rw [ad4_zero_col K im him _ a.succ, if_neg (Fin.succ_ne_zero a)]
      match a with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl
    | succ r' =>
      change AdMat K im (gl2_cyclic K im him) a r' = _
      rw [adMat_gl2_cyclic K im him a r']
      match a, r' with
      | ⟨0, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ => dsimp only; rw [if_pos (by omega)]; rfl
      | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨2, _⟩ =>
        dsimp only; rw [if_neg (by omega)]; rfl

private theorem pauliAction4_cyclic_left (im : K.Carrier) (him : K.mul im im = K.neg K.one)
    (x : Fin 16 → K.Carrier) :
    pauliAction4 K im (gl2_cyclic K im him) (gl2_id K) x = fun idx => x (permRow idx) := by
  funext idx; unfold pauliAction4
  let p : Fin 4 := ⟨idx.val / 4, by omega⟩
  let q : Fin 4 := ⟨idx.val % 4, by omega⟩
  rw [finSum_congr K (fun r => finSum_single K q _ (fun s hs => by
    rw [ad4_gl2_id K im him q s, if_neg (Ne.symm hs), mul_zeroK, zero_mulK]))]
  have h1 : finSum K.zero K.add 4 (fun r =>
      K.mul (K.mul (Ad4 K im (gl2_cyclic K im him) p r) (Ad4 K im (gl2_id K) q q)) (x (pidx r q))) =
      finSum K.zero K.add 4 (fun r => K.mul (Ad4 K im (gl2_cyclic K im him) p r) (x (pidx r q))) := by
    apply finSum_congr K; intro r; rw [ad4_gl2_id K im him q q, if_pos rfl, mul_oneK]
  rw [h1]
  let r0 : Fin 4 := match p.val with | 0 => 0 | 1 => 3 | 2 => 1 | _ => 2
  rw [finSum_single K r0 _ (fun r hr => by
    rw [ad4_cyclic_val K im him p r]
    dsimp only [r0] at hr
    match p, r with
    | ⟨0, _⟩, ⟨0, _⟩ => exact absurd (Fin.ext rfl) hr
    | ⟨1, _⟩, ⟨3, _⟩ => exact absurd (Fin.ext rfl) hr
    | ⟨2, _⟩, ⟨1, _⟩ => exact absurd (Fin.ext rfl) hr
    | ⟨3, _⟩, ⟨2, _⟩ => exact absurd (Fin.ext rfl) hr
    | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
    | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨3, _⟩
    | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨3, _⟩ => exact zero_mulK K _)]
  have h1c : Ad4 K im (gl2_cyclic K im him) p r0 = K.one := by
    rw [ad4_cyclic_val K im him p r0]
    dsimp only [r0]
    match p with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
  rw [h1c, K.one_mul]
  congr 1; dsimp only [r0, p, q]
  match idx with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩
  | ⟨8, _⟩ | ⟨9, _⟩ | ⟨10, _⟩ | ⟨11, _⟩ | ⟨12, _⟩ | ⟨13, _⟩ | ⟨14, _⟩ | ⟨15, _⟩ => apply Fin.ext; dsimp only [pidx, permRow]; rfl
  | ⟨_ + 16, h⟩ => omega

private theorem pauliAction4_cyclic_right (im : K.Carrier) (him : K.mul im im = K.neg K.one)
    (x : Fin 16 → K.Carrier) :
    pauliAction4 K im (gl2_id K) (gl2_cyclic K im him) x = fun idx => x (permCol idx) := by
  funext idx; unfold pauliAction4
  let p : Fin 4 := ⟨idx.val / 4, by omega⟩
  let q : Fin 4 := ⟨idx.val % 4, by omega⟩
  rw [finSum_single K p _ (fun r hr => finSum_zero K 4 _ (fun s => by
    rw [ad4_gl2_id K im him p r, if_neg (Ne.symm hr), zero_mulK, zero_mulK]))]
  have h1 : finSum K.zero K.add 4 (fun s =>
      K.mul (K.mul (Ad4 K im (gl2_id K) p p) (Ad4 K im (gl2_cyclic K im him) q s)) (x (pidx p s))) =
      finSum K.zero K.add 4 (fun s => K.mul (Ad4 K im (gl2_cyclic K im him) q s) (x (pidx p s))) := by
    apply finSum_congr K; intro s; rw [ad4_gl2_id K im him p p, if_pos rfl, K.one_mul]
  rw [h1]
  let s0 : Fin 4 := match q.val with | 0 => 0 | 1 => 3 | 2 => 1 | _ => 2
  rw [finSum_single K s0 _ (fun s hs => by
    rw [ad4_cyclic_val K im him q s]
    dsimp only [s0] at hs
    match q, s with
    | ⟨0, _⟩, ⟨0, _⟩ => exact absurd (Fin.ext rfl) hs
    | ⟨1, _⟩, ⟨3, _⟩ => exact absurd (Fin.ext rfl) hs
    | ⟨2, _⟩, ⟨1, _⟩ => exact absurd (Fin.ext rfl) hs
    | ⟨3, _⟩, ⟨2, _⟩ => exact absurd (Fin.ext rfl) hs
    | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
    | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨3, _⟩
    | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨3, _⟩ => exact zero_mulK K _)]
  have h1c : Ad4 K im (gl2_cyclic K im him) q s0 = K.one := by
    rw [ad4_cyclic_val K im him q s0]
    dsimp only [s0]
    match q with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
  rw [h1c, K.one_mul]
  congr 1; dsimp only [s0, p, q]
  match idx with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩
  | ⟨8, _⟩ | ⟨9, _⟩ | ⟨10, _⟩ | ⟨11, _⟩ | ⟨12, _⟩ | ⟨13, _⟩ | ⟨14, _⟩ | ⟨15, _⟩ => apply Fin.ext; dsimp only [pidx, permCol]; rfl
  | ⟨_ + 16, h⟩ => omega

open Classical in
private theorem coeff_eq_of_perm_inv (f : MvPoly K 16) (σ σinv : Fin 16 → Fin 16)
    (h1 : ∀ i, σ (σinv i) = i) (h2 : ∀ i, σinv (σ i) = i)
    (htot : ∀ α : Fin 16 → Nat, totalDeg (fun i => α (σ i)) = totalDeg α)
    (hmon : ∀ (x : Fin 16 → K.Carrier) (α : Fin 16 → Nat),
      MvPoly.evalMonomial K (fun i => x (σ i)) α = MvPoly.evalMonomial K x (fun i => α (σinv i)))
    (hinv : ∀ x : Fin 16 → K.Carrier, MvPoly.eval f (fun i => x (σ i)) = MvPoly.eval f x)
    (e : Fin 16 → Nat) : f.coeff (fun i => e (σ i)) = f.coeff e := by
  obtain ⟨D, hD⟩ := f.hasDegBound
  let g : MvPoly K 16 :=
    ⟨fun α => f.coeff (fun i => α (σ i)),
     ⟨D, fun α hα => hD (fun i => α (σ i)) (by rw [htot]; exact hα)⟩⟩
  have hge : g = f := by
    apply MvPoly.eq_of_eval_eq K; intro x
    rw [← hinv x]
    rw [MvPoly.eval_eq_boxSum K f (fun i => x (σ i)) D hD]
    let mon : (Fin 16 → Nat) → MvPoly K 16 := fun β =>
      ⟨fun γ => if γ = β then K.one else K.zero, ⟨totalDeg β, fun γ hγ => by rw [if_neg (fun h => by subst h; omega)]⟩⟩
    have hmon_eval : ∀ β : Fin 16 → Nat, MvPoly.eval (mon β) x = MvPoly.evalMonomial K x β := by
      intro β
      rw [MvPoly.eval_eq_boxSum K (mon β) x (totalDeg β) (fun γ hγ => by dsimp only [mon]; rw [if_neg (fun h => by subst h; omega)])]
      have hβ_le : ∀ i : Fin 16, β i ≤ totalDeg β := by
        intro i
        have hgen : ∀ (m : Nat) (γ : Fin m → Nat) (j : Fin m), γ j ≤ finSum 0 (· + ·) m γ := by
          intro m; induction m with
          | zero => intro _ j; exact Fin.elim0 j
          | succ m ihm =>
            intro γ j; simp only [finSum]
            cases j using Fin.lastCases with
            | last => omega
            | cast j' => have := ihm (fun k => γ k.castSucc) j'; omega
        exact hgen 16 β i
      rw [boxSum_single K β hβ_le _ (fun γ _ hne => by dsimp only [mon]; rw [if_neg hne, zero_mulK])]
      dsimp only [mon]; rw [if_pos rfl, K.one_mul]
    let g' : MvPoly K 16 :=
      boxSum (MvPoly.zero K 16) MvPoly.add 16 D (fun β => MvPoly.smul (f.coeff β) (mon (fun i => β (σinv i))))
    have hg'_eq : g' = g := by
      apply MvPoly.ext K; intro α
      dsimp only [g', g]; rw [coeff_boxSum_poly]
      by_cases hle : ∀ i : Fin 16, α (σ i) ≤ D
      · rw [boxSum_single K (fun i => α (σ i)) hle _ (fun β _ hne => by
          dsimp only [MvPoly.smul, mon]
          rw [if_neg (fun h => hne (funext fun i => by have := congrFun h (σ i); rw [h2 i] at this; exact this.symm)), mul_zeroK])]
        dsimp only [MvPoly.smul, mon]
        have heq : α = fun i => α (σ (σinv i)) := funext fun i => by rw [h1 i]
        rw [if_pos heq, mul_oneK]
      · have hgt : D < totalDeg (fun i => α (σ i)) := by
          have hgen : ∀ (m : Nat) (γ : Fin m → Nat) (j : Fin m), γ j ≤ finSum 0 (· + ·) m γ := by
            intro m; induction m with
            | zero => intro _ j; exact Fin.elim0 j
            | succ m ihm =>
              intro γ j; simp only [finSum]
              cases j using Fin.lastCases with
              | last => omega
              | cast j' => have := ihm (fun k => γ k.castSucc) j'; omega
          by_contra hnot; unfold totalDeg at hnot; apply hle; intro i
          have := hgen 16 (fun j => α (σ j)) i; omega
        rw [hD _ hgt]
        exact boxSum_zero K 16 D _ (fun β hβ => by
          dsimp only [MvPoly.smul, mon]
          rw [if_neg (fun h => hle (fun i => by have := congrFun h (σ i); rw [h2 i] at this; rw [this]; exact hβ i)), mul_zeroK])
    rw [← hg'_eq]; dsimp only [g']; rw [MvPoly.eval_boxSum]
    apply boxSum_congr K; intro β _
    rw [MvPoly.eval_smul, hmon_eval, ← hmon x β]
  exact congrArg (fun q => q.coeff e) hge

private def permRowInv (idx : Fin 16) : Fin 16 :=
  match idx.val with
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3
  | 4 => 8 | 8 => 12 | 12 => 4
  | 5 => 9 | 9 => 13 | 13 => 5
  | 6 => 10 | 10 => 14 | 14 => 6
  | 7 => 11 | 11 => 15 | 15 => 7
  | _ => 0

private def permColInv (idx : Fin 16) : Fin 16 :=
  match idx.val with
  | 0 => 0 | 4 => 4 | 8 => 8 | 12 => 12
  | 1 => 2 | 2 => 3 | 3 => 1
  | 5 => 6 | 6 => 7 | 7 => 5
  | 9 => 10 | 10 => 11 | 11 => 9
  | 13 => 14 | 14 => 15 | 15 => 13
  | _ => 0

private theorem pauliInv_permRow_coeff (im : K.Carrier) (him : K.mul im im = K.neg K.one)
    (f : MvPoly K 16) (hf : PauliInv K im f) (e : Fin 16 → Nat) :
    f.coeff (fun i => e (permRow i)) = f.coeff e := by
  apply coeff_eq_of_perm_inv K f permRow permRowInv
  · intro i; match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩
    | ⟨8, _⟩ | ⟨9, _⟩ | ⟨10, _⟩ | ⟨11, _⟩ | ⟨12, _⟩ | ⟨13, _⟩ | ⟨14, _⟩ | ⟨15, _⟩ => rfl
    | ⟨_ + 16, h⟩ => omega
  · intro i; match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩
    | ⟨8, _⟩ | ⟨9, _⟩ | ⟨10, _⟩ | ⟨11, _⟩ | ⟨12, _⟩ | ⟨13, _⟩ | ⟨14, _⟩ | ⟨15, _⟩ => rfl
    | ⟨_ + 16, h⟩ => omega
  · intro α; unfold totalDeg; simp only [finSum]; change (0 + α 0 + α 1 + α 2 + α 3 + α 12 + α 13 + α 14 + α 15 + α 4 + α 5 + α 6 + α 7 + α 8 + α 9 + α 10 + α 11) = (0 + α 0 + α 1 + α 2 + α 3 + α 4 + α 5 + α 6 + α 7 + α 8 + α 9 + α 10 + α 11 + α 12 + α 13 + α 14 + α 15); omega
  · intro x α; unfold MvPoly.evalMonomial; simp only [finProd, K.one_mul]; dsimp [permRow, permRowInv]
    let p : Fin 16 → K.Carrier := fun i => powRing K.one K.mul (x i) (α (permRowInv i))
    change K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul
      (p 0) (p 1)) (p 2)) (p 3)) (p 12)) (p 13)) (p 14)) (p 15)) (p 4)) (p 5)) (p 6)) (p 7)) (p 8)) (p 9)) (p 10)) (p 11) =
      K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul
      (p 0) (p 1)) (p 2)) (p 3)) (p 4)) (p 5)) (p 6)) (p 7)) (p 8)) (p 9)) (p 10)) (p 11)) (p 12)) (p 13)) (p 14)) (p 15)
    simp only [K.mul_assoc]
    congr 1; congr 1; congr 1; congr 1
    have hblk : ∀ x1 x2 x3 x4 y : K.Carrier,
        K.mul x1 (K.mul x2 (K.mul x3 (K.mul x4 y))) = K.mul (K.mul x1 (K.mul x2 (K.mul x3 x4))) y :=
      fun _ _ _ _ _ => by simp only [K.mul_assoc]
    rw [hblk (p 12) (p 13) (p 14) (p 15), K.mul_comm (K.mul (p 12) _)]
    simp only [K.mul_assoc]
  · intro x; rw [← pauliAction4_cyclic_left K im him x]; exact hf _ _ x

private theorem pauliInv_permCol_coeff (im : K.Carrier) (him : K.mul im im = K.neg K.one)
    (f : MvPoly K 16) (hf : PauliInv K im f) (e : Fin 16 → Nat) :
    f.coeff (fun i => e (permCol i)) = f.coeff e := by
  apply coeff_eq_of_perm_inv K f permCol permColInv
  · intro i; match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩
    | ⟨8, _⟩ | ⟨9, _⟩ | ⟨10, _⟩ | ⟨11, _⟩ | ⟨12, _⟩ | ⟨13, _⟩ | ⟨14, _⟩ | ⟨15, _⟩ => rfl
    | ⟨_ + 16, h⟩ => omega
  · intro i; match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩
    | ⟨8, _⟩ | ⟨9, _⟩ | ⟨10, _⟩ | ⟨11, _⟩ | ⟨12, _⟩ | ⟨13, _⟩ | ⟨14, _⟩ | ⟨15, _⟩ => rfl
    | ⟨_ + 16, h⟩ => omega
  · intro α; unfold totalDeg; simp only [finSum]; change (0 + α 0 + α 3 + α 1 + α 2 + α 4 + α 7 + α 5 + α 6 + α 8 + α 11 + α 9 + α 10 + α 12 + α 15 + α 13 + α 14) = (0 + α 0 + α 1 + α 2 + α 3 + α 4 + α 5 + α 6 + α 7 + α 8 + α 9 + α 10 + α 11 + α 12 + α 13 + α 14 + α 15); omega
  · intro x α; unfold MvPoly.evalMonomial; simp only [finProd, K.one_mul]; dsimp [permCol, permColInv]
    let p : Fin 16 → K.Carrier := fun i => powRing K.one K.mul (x i) (α (permColInv i))
    change K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul
      (p 0) (p 3)) (p 1)) (p 2)) (p 4)) (p 7)) (p 5)) (p 6)) (p 8)) (p 11)) (p 9)) (p 10)) (p 12)) (p 15)) (p 13)) (p 14) =
      K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul
      (p 0) (p 1)) (p 2)) (p 3)) (p 4)) (p 5)) (p 6)) (p 7)) (p 8)) (p 9)) (p 10)) (p 11)) (p 12)) (p 13)) (p 14)) (p 15)
    have hcyc3 : ∀ a b c d : K.Carrier,
        K.mul c (K.mul a (K.mul b d)) = K.mul a (K.mul b (K.mul c d)) := fun a b c d => by
      rw [← K.mul_assoc c a, K.mul_comm c a, K.mul_assoc, ← K.mul_assoc c b, K.mul_comm c b, K.mul_assoc]
    have hcyc3_end : ∀ a b c : K.Carrier, K.mul c (K.mul a b) = K.mul a (K.mul b c) := fun a b c => by
      rw [K.mul_comm c, K.mul_assoc]
    simp only [K.mul_assoc]
    congr 1; rw [hcyc3 (p 1) (p 2) (p 3)]; congr 1; congr 1; congr 1
    congr 1; rw [hcyc3 (p 5) (p 6) (p 7)]; congr 1; congr 1; congr 1
    congr 1; rw [hcyc3 (p 9) (p 10) (p 11)]; congr 1; congr 1; congr 1
    congr 1; exact hcyc3_end (p 13) (p 14) (p 15)
  · intro x; rw [← pauliAction4_cyclic_right K im him x]; exact hf _ _ x

end LowerBoundA

/-! ### Section 4b: Lower bound `|I| ≥ 11` via 11 multihomogeneous invariants -/

section LowerBoundB

variable (K : AlgClosedCharZeroField)

/-! #### 4b.1 `subBoxSum` helpers and `projMDeg_mul` -/

private theorem subBoxSum_zero {n : Nat} (e : Fin n → Nat) (f : (Fin n → Nat) → K.Carrier)
    (h : ∀ u, (∀ i, u i ≤ e i) → f u = K.zero) :
    subBoxSum K.zero K.add e f = K.zero := by
  induction n with
  | zero => exact h (fun i => nomatch i) (fun i => nomatch i)
  | succ m ihm =>
    simp only [subBoxSum]
    apply finSum_zero K (e 0 + 1); intro k
    apply ihm (fun i => e i.succ)
    intro u hu
    apply h (finCons k.val u)
    intro i; cases i using Fin.cases with
    | zero => change k.val ≤ e 0; have := k.isLt; omega
    | succ j => dsimp only [finCons]; exact hu j

private theorem subBoxSum_congr {n : Nat} (e : Fin n → Nat) (f g : (Fin n → Nat) → K.Carrier)
    (h : ∀ u, (∀ i, u i ≤ e i) → f u = g u) :
    subBoxSum K.zero K.add e f = subBoxSum K.zero K.add e g := by
  induction n with
  | zero => exact h (fun i => nomatch i) (fun i => nomatch i)
  | succ m ihm =>
    simp only [subBoxSum]
    apply finSum_congr K; intro k
    apply ihm (fun i => e i.succ)
    intro u hu
    apply h (finCons k.val u)
    intro i; cases i using Fin.cases with
    | zero => change k.val ≤ e 0; have := k.isLt; omega
    | succ j => dsimp only [finCons]; exact hu j

private theorem subBoxSum_add {n : Nat} (e : Fin n → Nat) (f g : (Fin n → Nat) → K.Carrier) :
    subBoxSum K.zero K.add e (fun u => K.add (f u) (g u)) =
      K.add (subBoxSum K.zero K.add e f) (subBoxSum K.zero K.add e g) := by
  induction n with
  | zero => rfl
  | succ m ihm =>
    simp only [subBoxSum]
    rw [← finSum_add K]
    apply finSum_congr K; intro k
    exact ihm (fun i => e i.succ) _ _

private theorem subBoxSum_finSum {n L : Nat} (e : Fin n → Nat) (F : Fin L → (Fin n → Nat) → K.Carrier) :
    finSum K.zero K.add L (fun j => subBoxSum K.zero K.add e (F j)) =
      subBoxSum K.zero K.add e (fun u => finSum K.zero K.add L (fun j => F j u)) := by
  induction L with
  | zero =>
    simp only [finSum]
    exact (subBoxSum_zero K e _ (fun _ _ => rfl)).symm
  | succ L ihL =>
    simp only [finSum]
    rw [ihL, ← subBoxSum_add K]

private theorem MvPoly.eval_finSum {L n : Nat} (F : Fin L → MvPoly K n) (x : Fin n → K.Carrier) :
    MvPoly.eval (finSum (MvPoly.zero K n) MvPoly.add L F) x =
      finSum K.zero K.add L (fun j => MvPoly.eval (F j) x) := by
  induction L with
  | zero => simp only [finSum]; exact MvPoly.eval_zero K x
  | succ L ihL => simp only [finSum]; rw [MvPoly.eval_add, ihL]

private theorem mdeg_split (e u : Fin 16 → Nat) (hle : ∀ i, u i ≤ e i) :
    mdeg0 u + mdeg0 (fun i => e i - u i) = mdeg0 e ∧
    mdeg1 u + mdeg1 (fun i => e i - u i) = mdeg1 e ∧
    mdeg2 u + mdeg2 (fun i => e i - u i) = mdeg2 e ∧
    mdeg3 u + mdeg3 (fun i => e i - u i) = mdeg3 e := by
  unfold mdeg0 mdeg1 mdeg2 mdeg3
  have h0 := hle 0; have h1 := hle 1; have h2 := hle 2; have h3 := hle 3
  have h4 := hle 4; have h5 := hle 5; have h6 := hle 6; have h7 := hle 7
  have h8 := hle 8; have h9 := hle 9; have h10 := hle 10; have h11 := hle 11
  have h12 := hle 12; have h13 := hle 13; have h14 := hle 14; have h15 := hle 15
  dsimp only
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem projMDeg_mul (d0 d1 d2 d3 : Nat) (a b : MvPoly K 16) :
    projMDeg K d0 d1 d2 d3 (MvPoly.mul a b) =
      finSum (MvPoly.zero K 16) MvPoly.add (d0 + 1) fun c0 =>
      finSum (MvPoly.zero K 16) MvPoly.add (d1 + 1) fun c1 =>
      finSum (MvPoly.zero K 16) MvPoly.add (d2 + 1) fun c2 =>
      finSum (MvPoly.zero K 16) MvPoly.add (d3 + 1) fun c3 =>
        MvPoly.mul (projMDeg K c0.val c1.val c2.val c3.val a)
                   (projMDeg K (d0 - c0.val) (d1 - c1.val) (d2 - c2.val) (d3 - c3.val) b) := by
  apply MvPoly.ext K; intro e
  simp only [coeff_finSum_poly]
  have hswap :
      finSum K.zero K.add (d0 + 1) (fun c0 =>
      finSum K.zero K.add (d1 + 1) (fun c1 =>
      finSum K.zero K.add (d2 + 1) (fun c2 =>
      finSum K.zero K.add (d3 + 1) (fun c3 =>
        (MvPoly.mul (projMDeg K c0.val c1.val c2.val c3.val a)
                    (projMDeg K (d0 - c0.val) (d1 - c1.val) (d2 - c2.val) (d3 - c3.val) b)).coeff e)))) =
      subBoxSum K.zero K.add e (fun u =>
        finSum K.zero K.add (d0 + 1) fun c0 =>
        finSum K.zero K.add (d1 + 1) fun c1 =>
        finSum K.zero K.add (d2 + 1) fun c2 =>
        finSum K.zero K.add (d3 + 1) fun c3 =>
          K.mul ((projMDeg K c0.val c1.val c2.val c3.val a).coeff u)
                ((projMDeg K (d0 - c0.val) (d1 - c1.val) (d2 - c2.val) (d3 - c3.val) b).coeff (fun i => e i - u i))) := by
    simp only [MvPoly.mul]
    rw [finSum_congr K (fun c0 => finSum_congr K (fun c1 => finSum_congr K (fun c2 => subBoxSum_finSum K e _)))]
    rw [finSum_congr K (fun c0 => finSum_congr K (fun c1 => subBoxSum_finSum K e _))]
    rw [finSum_congr K (fun c0 => subBoxSum_finSum K e _)]
    rw [subBoxSum_finSum K e]
  rw [hswap]
  dsimp only [projMDeg, MvPoly.mul]
  by_cases hde : mdeg0 e = d0 ∧ mdeg1 e = d1 ∧ mdeg2 e = d2 ∧ mdeg3 e = d3
  · rw [if_pos hde]
    apply subBoxSum_congr K; intro u hu
    have ⟨s0, s1, s2, s3⟩ := mdeg_split e u hu
    have ⟨h0, h1, h2, h3⟩ := hde
    let u0 : Fin (d0 + 1) := ⟨mdeg0 u, by omega⟩
    let u1 : Fin (d1 + 1) := ⟨mdeg1 u, by omega⟩
    let u2 : Fin (d2 + 1) := ⟨mdeg2 u, by omega⟩
    let u3 : Fin (d3 + 1) := ⟨mdeg3 u, by omega⟩
    rw [finSum_single K u0 _ (fun c0 hc0 => finSum_zero K _ _ (fun c1 => finSum_zero K _ _ (fun c2 => finSum_zero K _ _ (fun c3 => by
      rw [if_neg (fun h => hc0 (Fin.ext h.1.symm)), zero_mulK]))))]
    rw [finSum_single K u1 _ (fun c1 hc1 => finSum_zero K _ _ (fun c2 => finSum_zero K _ _ (fun c3 => by
      rw [if_neg (fun h => hc1 (Fin.ext h.2.1.symm)), zero_mulK])))]
    rw [finSum_single K u2 _ (fun c2 hc2 => finSum_zero K _ _ (fun c3 => by
      rw [if_neg (fun h => hc2 (Fin.ext h.2.2.1.symm)), zero_mulK]))]
    rw [finSum_single K u3 _ (fun c3 hc3 => by
      rw [if_neg (fun h => hc3 (Fin.ext h.2.2.2.symm)), zero_mulK])]
    dsimp only [u0, u1, u2, u3]
    rw [if_pos ⟨rfl, rfl, rfl, rfl⟩, if_pos ⟨by omega, by omega, by omega, by omega⟩]
  · rw [if_neg hde]
    symm
    apply subBoxSum_zero K; intro u hu
    have ⟨s0, s1, s2, s3⟩ := mdeg_split e u hu
    apply finSum_zero K; intro c0
    apply finSum_zero K; intro c1
    apply finSum_zero K; intro c2
    apply finSum_zero K; intro c3
    by_cases hA : mdeg0 u = c0.val ∧ mdeg1 u = c1.val ∧ mdeg2 u = c2.val ∧ mdeg3 u = c3.val
    · rw [if_pos hA, if_neg (fun hB => hde ⟨by omega, by omega, by omega, by omega⟩), mul_zeroK]
    · rw [if_neg hA, zero_mulK]

/-! #### 4b.2 `InM0`, `InM0Sq`, and `IsMHom` combinators -/

private def InM0 (im : K.Carrier) (f : MvPoly K 16) : Prop :=
  PauliInv K im f ∧ f.coeff (fun _ => 0) = K.zero

private def InM0Sq (im : K.Carrier) (f : MvPoly K 16) : Prop :=
  ∃ (r : Nat) (a b : Fin r → MvPoly K 16),
    (∀ i, InM0 K im (a i) ∧ InM0 K im (b i)) ∧
    f = finSum (MvPoly.zero K 16) MvPoly.add r (fun i => MvPoly.mul (a i) (b i))

private theorem projMDeg_zero_of_inM0 (im : K.Carrier) (f : MvPoly K 16) (hf : InM0 K im f) :
    projMDeg K 0 0 0 0 f = MvPoly.zero K 16 := by
  apply MvPoly.ext K; intro e; dsimp only [projMDeg, MvPoly.zero]
  by_cases h : mdeg0 e = 0 ∧ mdeg1 e = 0 ∧ mdeg2 e = 0 ∧ mdeg3 e = 0
  · rw [if_pos h]
    have he0 : e = fun _ => 0 := by
      funext i
      have htot := mdeg_sum_eq_totalDeg e
      have hsum : e 0 + (e 4 + e 8 + e 12) + (e 1 + e 2 + e 3) +
          (e 5 + e 6 + e 7 + e 9 + e 10 + e 11 + e 13 + e 14 + e 15) = 0 := by
        unfold mdeg0 mdeg1 mdeg2 mdeg3 at h; omega
      match i with
      | ⟨0, _⟩ => change e 0 = 0; omega | ⟨1, _⟩ => change e 1 = 0; omega
      | ⟨2, _⟩ => change e 2 = 0; omega | ⟨3, _⟩ => change e 3 = 0; omega
      | ⟨4, _⟩ => change e 4 = 0; omega | ⟨5, _⟩ => change e 5 = 0; omega
      | ⟨6, _⟩ => change e 6 = 0; omega | ⟨7, _⟩ => change e 7 = 0; omega
      | ⟨8, _⟩ => change e 8 = 0; omega | ⟨9, _⟩ => change e 9 = 0; omega
      | ⟨10, _⟩ => change e 10 = 0; omega | ⟨11, _⟩ => change e 11 = 0; omega
      | ⟨12, _⟩ => change e 12 = 0; omega | ⟨13, _⟩ => change e 13 = 0; omega
      | ⟨14, _⟩ => change e 14 = 0; omega | ⟨15, _⟩ => change e 15 = 0; omega
      | ⟨_ + 16, hi⟩ => omega
    rw [he0]; exact hf.2
  · rw [if_neg h]

private theorem isMHom_zero (d0 d1 d2 d3 : Nat) : IsMHom K d0 d1 d2 d3 (MvPoly.zero K 16) :=
  fun _ _ => rfl

private theorem isMHom_add (d0 d1 d2 d3 : Nat) {f g : MvPoly K 16}
    (hf : IsMHom K d0 d1 d2 d3 f) (hg : IsMHom K d0 d1 d2 d3 g) :
    IsMHom K d0 d1 d2 d3 (MvPoly.add f g) := by
  intro e hne; dsimp only [MvPoly.add]; rw [hf e hne, hg e hne, add_zeroK]

private theorem isMHom_smul (d0 d1 d2 d3 : Nat) (c : K.Carrier) {f : MvPoly K 16}
    (hf : IsMHom K d0 d1 d2 d3 f) : IsMHom K d0 d1 d2 d3 (MvPoly.smul c f) := by
  intro e hne; dsimp only [MvPoly.smul]; rw [hf e hne, mul_zeroK]

private theorem isMHom_finSum {L : Nat} (d0 d1 d2 d3 : Nat) (F : Fin L → MvPoly K 16)
    (hF : ∀ j, IsMHom K d0 d1 d2 d3 (F j)) :
    IsMHom K d0 d1 d2 d3 (finSum (MvPoly.zero K 16) MvPoly.add L F) := by
  induction L with
  | zero => exact isMHom_zero K d0 d1 d2 d3
  | succ L ihL =>
    simp only [finSum]
    exact isMHom_add K d0 d1 d2 d3 (ihL _ (fun j => hF j.castSucc)) (hF (Fin.last L))

private theorem isMHom_mul {a0 a1 a2 a3 b0 b1 b2 b3 : Nat} {f g : MvPoly K 16}
    (hf : IsMHom K a0 a1 a2 a3 f) (hg : IsMHom K b0 b1 b2 b3 g) :
    IsMHom K (a0 + b0) (a1 + b1) (a2 + b2) (a3 + b3) (MvPoly.mul f g) := by
  intro e hne; dsimp only [MvPoly.mul]
  apply subBoxSum_zero K; intro u hu
  have ⟨s0, s1, s2, s3⟩ := mdeg_split e u hu
  by_cases ha : mdeg0 u = a0 ∧ mdeg1 u = a1 ∧ mdeg2 u = a2 ∧ mdeg3 u = a3
  · rw [hg _ (fun hb => hne ⟨by omega, by omega, by omega, by omega⟩), mul_zeroK]
  · rw [hf u ha, zero_mulK]

private theorem isMHom_X (idx : Fin 16) (d0 d1 d2 d3 : Nat)
    (h : mdeg0 (fun i => if i = idx then 1 else 0) = d0 ∧
         mdeg1 (fun i => if i = idx then 1 else 0) = d1 ∧
         mdeg2 (fun i => if i = idx then 1 else 0) = d2 ∧
         mdeg3 (fun i => if i = idx then 1 else 0) = d3) :
    IsMHom K d0 d1 d2 d3 (MvPoly.X K 16 idx) := by
  intro e hne; dsimp only [MvPoly.X]; rw [if_neg]
  intro he; apply hne
  have he' : e = fun i => if i = idx then 1 else 0 := funext he
  subst he'; exact h

private theorem isMHom_X_s : IsMHom K 1 0 0 0 (MvPoly.X K 16 0) :=
  isMHom_X K 0 1 0 0 0 (by decide)

private theorem isMHom_X_v (a : Fin 3) : IsMHom K 0 1 0 0 (MvPoly.X K 16 (pidx a.succ 0)) := by
  match a with
  | ⟨0, _⟩ => exact isMHom_X K 4 0 1 0 0 (by decide)
  | ⟨1, _⟩ => exact isMHom_X K 8 0 1 0 0 (by decide)
  | ⟨2, _⟩ => exact isMHom_X K 12 0 1 0 0 (by decide)

private theorem isMHom_X_w (b : Fin 3) : IsMHom K 0 0 1 0 (MvPoly.X K 16 (pidx 0 b.succ)) := by
  match b with
  | ⟨0, _⟩ => exact isMHom_X K 1 0 0 1 0 (by decide)
  | ⟨1, _⟩ => exact isMHom_X K 2 0 0 1 0 (by decide)
  | ⟨2, _⟩ => exact isMHom_X K 3 0 0 1 0 (by decide)

private theorem isMHom_X_M (a b : Fin 3) : IsMHom K 0 0 0 1 (MvPoly.X K 16 (pidx a.succ b.succ)) := by
  match a, b with
  | ⟨0, _⟩, ⟨0, _⟩ => exact isMHom_X K 5 0 0 0 1 (by decide)
  | ⟨0, _⟩, ⟨1, _⟩ => exact isMHom_X K 6 0 0 0 1 (by decide)
  | ⟨0, _⟩, ⟨2, _⟩ => exact isMHom_X K 7 0 0 0 1 (by decide)
  | ⟨1, _⟩, ⟨0, _⟩ => exact isMHom_X K 9 0 0 0 1 (by decide)
  | ⟨1, _⟩, ⟨1, _⟩ => exact isMHom_X K 10 0 0 0 1 (by decide)
  | ⟨1, _⟩, ⟨2, _⟩ => exact isMHom_X K 11 0 0 0 1 (by decide)
  | ⟨2, _⟩, ⟨0, _⟩ => exact isMHom_X K 13 0 0 0 1 (by decide)
  | ⟨2, _⟩, ⟨1, _⟩ => exact isMHom_X K 14 0 0 0 1 (by decide)
  | ⟨2, _⟩, ⟨2, _⟩ => exact isMHom_X K 15 0 0 0 1 (by decide)

/-! #### 4b.3 Action formulas on `(s, v_a, w_b, M_{ab})` and `adMat_eps3` -/

private theorem pauliAction4_s (im : K.Carrier) (him : K.mul im im = K.neg K.one)
    (g h : GL2 K) (x : Fin 16 → K.Carrier) :
    pauliAction4 K im g h x 0 = x 0 := by
  unfold pauliAction4
  have hp : (⟨(0 : Fin 16).val / 4, by omega⟩ : Fin 4) = 0 := Fin.ext rfl
  have hq : (⟨(0 : Fin 16).val % 4, by omega⟩ : Fin 4) = 0 := Fin.ext rfl
  simp only [hp, hq]
  rw [finSum_single K 0 _ (fun r hr => finSum_zero K 4 _ (fun s => by
    rw [ad4_zero_row K im him g r, if_neg hr, zero_mulK, zero_mulK]))]
  rw [finSum_single K 0 _ (fun s hs => by
    rw [ad4_zero_row K im him h s, if_neg hs, mul_zeroK, zero_mulK])]
  rw [ad4_zero_row K im him g 0, ad4_zero_row K im him h 0, if_pos rfl, K.one_mul, K.one_mul]
  rfl

private theorem pauliAction4_v (im : K.Carrier) (him : K.mul im im = K.neg K.one)
    (g h : GL2 K) (x : Fin 16 → K.Carrier) (a : Fin 3) :
    pauliAction4 K im g h x (pidx a.succ 0) =
      finSum K.zero K.add 3 (fun r => K.mul (AdMat K im g a r) (x (pidx r.succ 0))) := by
  unfold pauliAction4
  have hc := pidx_coords a.succ 0
  have hp : (⟨(pidx a.succ 0).val / 4, by omega⟩ : Fin 4) = a.succ := Fin.ext hc.1
  have hq : (⟨(pidx a.succ 0).val % 4, by omega⟩ : Fin 4) = 0 := Fin.ext hc.2
  simp only [hp, hq]
  have hinner : ∀ r : Fin 4,
      finSum K.zero K.add 4 (fun s => K.mul (K.mul (Ad4 K im g a.succ r) (Ad4 K im h 0 s)) (x (pidx r s))) =
      K.mul (Ad4 K im g a.succ r) (x (pidx r 0)) := fun r => by
    rw [finSum_single K 0 _ (fun s hs => by
      rw [ad4_zero_row K im him h s, if_neg hs, mul_zeroK, zero_mulK])]
    rw [ad4_zero_row K im him h 0, if_pos rfl, mul_oneK]
  rw [finSum_congr K hinner]
  have h4 : ∀ F : Fin 4 → K.Carrier,
      finSum K.zero K.add 4 F = K.add (F 0) (finSum K.zero K.add 3 (fun r => F r.succ)) := fun F => by
    change K.add (K.add (K.add (K.add K.zero (F 0)) (F 1)) (F 2)) (F 3) =
      K.add (F 0) (K.add (K.add (K.add K.zero (F 1)) (F 2)) (F 3))
    simp only [K.zero_add, K.add_assoc]
  rw [h4, ad4_zero_col K im him g a.succ, if_neg (Fin.succ_ne_zero a), zero_mulK, K.zero_add]
  rfl

private theorem pauliAction4_w (im : K.Carrier) (him : K.mul im im = K.neg K.one)
    (g h : GL2 K) (x : Fin 16 → K.Carrier) (b : Fin 3) :
    pauliAction4 K im g h x (pidx 0 b.succ) =
      finSum K.zero K.add 3 (fun s => K.mul (AdMat K im h b s) (x (pidx 0 s.succ))) := by
  unfold pauliAction4
  have hc := pidx_coords 0 b.succ
  have hp : (⟨(pidx 0 b.succ).val / 4, by omega⟩ : Fin 4) = 0 := Fin.ext hc.1
  have hq : (⟨(pidx 0 b.succ).val % 4, by omega⟩ : Fin 4) = b.succ := Fin.ext hc.2
  simp only [hp, hq]
  rw [finSum_single K 0 _ (fun r hr => finSum_zero K 4 _ (fun s => by
    rw [ad4_zero_row K im him g r, if_neg hr, zero_mulK, zero_mulK]))]
  rw [finSum_congr K (fun s => by rw [ad4_zero_row K im him g 0, if_pos rfl, K.one_mul])]
  have h4 : ∀ F : Fin 4 → K.Carrier,
      finSum K.zero K.add 4 F = K.add (F 0) (finSum K.zero K.add 3 (fun s => F s.succ)) := fun F => by
    change K.add (K.add (K.add (K.add K.zero (F 0)) (F 1)) (F 2)) (F 3) =
      K.add (F 0) (K.add (K.add (K.add K.zero (F 1)) (F 2)) (F 3))
    simp only [K.zero_add, K.add_assoc]
  rw [h4, ad4_zero_col K im him h b.succ, if_neg (Fin.succ_ne_zero b), zero_mulK, K.zero_add]
  rfl

private theorem pauliAction4_M (im : K.Carrier) (him : K.mul im im = K.neg K.one)
    (g h : GL2 K) (x : Fin 16 → K.Carrier) (a b : Fin 3) :
    pauliAction4 K im g h x (pidx a.succ b.succ) =
      finSum K.zero K.add 3 (fun r => finSum K.zero K.add 3 (fun s =>
        K.mul (K.mul (AdMat K im g a r) (AdMat K im h b s)) (x (pidx r.succ s.succ)))) := by
  unfold pauliAction4
  have hc := pidx_coords a.succ b.succ
  have hp : (⟨(pidx a.succ b.succ).val / 4, by omega⟩ : Fin 4) = a.succ := Fin.ext hc.1
  have hq : (⟨(pidx a.succ b.succ).val % 4, by omega⟩ : Fin 4) = b.succ := Fin.ext hc.2
  simp only [hp, hq]
  have h4 : ∀ F : Fin 4 → K.Carrier,
      finSum K.zero K.add 4 F = K.add (F 0) (finSum K.zero K.add 3 (fun r => F r.succ)) := fun F => by
    change K.add (K.add (K.add (K.add K.zero (F 0)) (F 1)) (F 2)) (F 3) =
      K.add (F 0) (K.add (K.add (K.add K.zero (F 1)) (F 2)) (F 3))
    simp only [K.zero_add, K.add_assoc]
  rw [h4]
  have h0r : finSum K.zero K.add 4 (fun s => K.mul (K.mul (Ad4 K im g a.succ 0) (Ad4 K im h b.succ s)) (x (pidx 0 s))) = K.zero :=
    finSum_zero K 4 _ (fun s => by rw [ad4_zero_col K im him g a.succ, if_neg (Fin.succ_ne_zero a), zero_mulK, zero_mulK])
  rw [h0r, K.zero_add]
  apply finSum_congr K; intro r
  rw [h4, ad4_zero_col K im him h b.succ, if_neg (Fin.succ_ne_zero b), mul_zeroK, zero_mulK, K.zero_add]
  rfl

private theorem finSum_commB {m n : Nat} (F : Fin m → Fin n → K.Carrier) :
    finSum K.zero K.add m (fun i => finSum K.zero K.add n (fun j => F i j)) =
      finSum K.zero K.add n (fun j => finSum K.zero K.add m (fun i => F i j)) := by
  induction m with
  | zero => simp only [finSum]; exact (finSum_zero K n _ (fun _ => rfl)).symm
  | succ m ihm =>
    simp only [finSum]
    rw [ihm, ← finSum_add K]

private theorem finSum_mul_left {n : Nat} (c : K.Carrier) (F : Fin n → K.Carrier) :
    K.mul c (finSum K.zero K.add n F) = finSum K.zero K.add n (fun i => K.mul c (F i)) := by
  induction n with
  | zero => simp only [finSum, mul_zeroK]
  | succ n ihn => simp only [finSum, K.left_distrib, ihn]

private theorem finSum_mul_rightB {n : Nat} (F : Fin n → K.Carrier) (c : K.Carrier) :
    K.mul (finSum K.zero K.add n F) c = finSum K.zero K.add n (fun i => K.mul (F i) c) := by
  rw [K.mul_comm, finSum_mul_left K]
  apply finSum_congr K; intro i; exact K.mul_comm c (F i)

private theorem eps3_swap12 (a b c : Fin 3) : eps3 K b a c = K.neg (eps3 K a b c) := by
  match a, b, c with
  | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨0, _⟩, ⟨2, _⟩
  | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨1, _⟩, ⟨2, _⟩
  | ⟨0, _⟩, ⟨2, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨2, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩, ⟨2, _⟩
  | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩, ⟨2, _⟩
  | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨1, _⟩, ⟨2, _⟩
  | ⟨1, _⟩, ⟨2, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨2, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩, ⟨2, _⟩
  | ⟨2, _⟩, ⟨0, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨0, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨0, _⟩, ⟨2, _⟩
  | ⟨2, _⟩, ⟨1, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨1, _⟩, ⟨2, _⟩
  | ⟨2, _⟩, ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩, ⟨2, _⟩ =>
    dsimp only [eps3]; simp only [neg_zeroK, neg_negK]

private theorem eps3_swap23 (a b c : Fin 3) : eps3 K a c b = K.neg (eps3 K a b c) := by
  match a, b, c with
  | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨0, _⟩, ⟨2, _⟩
  | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨1, _⟩, ⟨2, _⟩
  | ⟨0, _⟩, ⟨2, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨2, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩, ⟨2, _⟩
  | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩, ⟨2, _⟩
  | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨1, _⟩, ⟨2, _⟩
  | ⟨1, _⟩, ⟨2, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨2, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩, ⟨2, _⟩
  | ⟨2, _⟩, ⟨0, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨0, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨0, _⟩, ⟨2, _⟩
  | ⟨2, _⟩, ⟨1, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨1, _⟩, ⟨2, _⟩
  | ⟨2, _⟩, ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩, ⟨2, _⟩ =>
    dsimp only [eps3]; simp only [neg_zeroK, neg_negK]

private theorem finSum_neg {n : Nat} (F : Fin n → K.Carrier) :
    finSum K.zero K.add n (fun i => K.neg (F i)) = K.neg (finSum K.zero K.add n F) := by
  induction n with
  | zero => simp only [finSum, neg_zeroK]
  | succ n ihn => simp only [finSum, ihn, neg_add_distribK]

private theorem eps3_transform (O : Fin 3 → Fin 3 → K.Carrier) (r s t : Fin 3) :
    finSum K.zero K.add 3 (fun a => finSum K.zero K.add 3 (fun b => finSum K.zero K.add 3 (fun c =>
      K.mul (eps3 K a b c) (K.mul (O a r) (K.mul (O b s) (O c t)))))) =
    K.mul (det3 K O) (eps3 K r s t) := by
  let S : Fin 3 → Fin 3 → Fin 3 → K.Carrier := fun u v w =>
    finSum K.zero K.add 3 (fun a => finSum K.zero K.add 3 (fun b => finSum K.zero K.add 3 (fun c =>
      K.mul (eps3 K a b c) (K.mul (O a u) (K.mul (O b v) (O c w))))))
  have hS12 : ∀ u v w, S v u w = K.neg (S u v w) := fun u v w => by
    dsimp only [S]
    rw [finSum_commB K]
    have hstep : ∀ b a,
        finSum K.zero K.add 3 (fun c => K.mul (eps3 K a b c) (K.mul (O a v) (K.mul (O b u) (O c w)))) =
        K.neg (finSum K.zero K.add 3 (fun c => K.mul (eps3 K b a c) (K.mul (O b u) (K.mul (O a v) (O c w))))) := by
      intro b a; rw [← finSum_neg K]; apply finSum_congr K; intro c
      rw [eps3_swap12 K b a c, neg_mulK, ← K.mul_assoc (O a v), K.mul_comm (O a v) (O b u), K.mul_assoc]
    rw [finSum_congr K (fun b => finSum_congr K (fun a => hstep b a))]
    rw [finSum_congr K (fun b => finSum_neg K _), finSum_neg K]
  have hS23 : ∀ u v w, S u w v = K.neg (S u v w) := fun u v w => by
    dsimp only [S]
    have hstep : ∀ a,
        finSum K.zero K.add 3 (fun b => finSum K.zero K.add 3 (fun c =>
          K.mul (eps3 K a b c) (K.mul (O a u) (K.mul (O b w) (O c v))))) =
        K.neg (finSum K.zero K.add 3 (fun c => finSum K.zero K.add 3 (fun b =>
          K.mul (eps3 K a c b) (K.mul (O a u) (K.mul (O c v) (O b w)))))) := by
      intro a; rw [finSum_commB K]
      rw [← finSum_neg K]; apply finSum_congr K; intro c
      rw [← finSum_neg K]; apply finSum_congr K; intro b
      rw [eps3_swap23 K a c b, neg_mulK, K.mul_comm (O b w) (O c v)]
    rw [finSum_congr K hstep, finSum_neg K]
  have hself : ∀ x : K.Carrier, x = K.neg x → x = K.zero := fun x hx => by
    have h2 : K.mul (twoK K) x = K.zero := by
      unfold twoK; rw [right_distribK, K.one_mul]
      have h0 := K.add_neg x; rw [← h0]; congr 1
    exact mul_left_cancelK K (twoK_ne_zero4 K) (by rw [h2, mul_zeroK])
  have h012 : S 0 1 2 = det3 K O := (det3_eq_eps_sum K O).symm
  change S r s t = K.mul (det3 K O) (eps3 K r s t)
  match r, s, t with
  | ⟨0, _⟩, ⟨1, _⟩, ⟨2, _⟩ => change S 0 1 2 = K.mul (det3 K O) K.one; rw [h012, mul_oneK]
  | ⟨1, _⟩, ⟨0, _⟩, ⟨2, _⟩ => change S 1 0 2 = K.mul (det3 K O) (K.neg K.one); rw [hS12 0 1 2, h012, mul_negK, mul_oneK]
  | ⟨0, _⟩, ⟨2, _⟩, ⟨1, _⟩ => change S 0 2 1 = K.mul (det3 K O) (K.neg K.one); rw [hS23 0 1 2, h012, mul_negK, mul_oneK]
  | ⟨1, _⟩, ⟨2, _⟩, ⟨0, _⟩ => change S 1 2 0 = K.mul (det3 K O) K.one; rw [hS23 1 0 2, hS12 0 1 2, neg_negK, h012, mul_oneK]
  | ⟨2, _⟩, ⟨1, _⟩, ⟨0, _⟩ => change S 2 1 0 = K.mul (det3 K O) (K.neg K.one); rw [hS12 1 2 0, hS23 1 0 2, hS12 0 1 2, neg_negK, h012, mul_negK, mul_oneK]
  | ⟨2, _⟩, ⟨0, _⟩, ⟨1, _⟩ => change S 2 0 1 = K.mul (det3 K O) K.one; rw [hS12 0 2 1, hS23 0 1 2, neg_negK, h012, mul_oneK]
  | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨0, _⟩, ⟨2, _⟩
  | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨1, _⟩, ⟨2, _⟩
  | ⟨2, _⟩, ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩, ⟨2, _⟩ =>
    simp only [eps3, mul_zeroK]; exact hself _ (hS12 _ _ _)
  | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩, ⟨2, _⟩
  | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨2, _⟩, ⟨2, _⟩
  | ⟨2, _⟩, ⟨0, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩, ⟨1, _⟩ =>
    simp only [eps3, mul_zeroK]; exact hself _ (hS23 _ _ _)
  | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨2, _⟩, ⟨0, _⟩
  | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩, ⟨1, _⟩
  | ⟨2, _⟩, ⟨0, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨1, _⟩, ⟨2, _⟩ =>
    simp only [eps3, mul_zeroK]
    rw [hS12, hself _ (hS23 _ _ _), neg_zeroK]

private theorem adMat_eps3 (im : K.Carrier) (him : K.mul im im = K.neg K.one)
    (g : GL2 K) (r s t : Fin 3) :
    finSum K.zero K.add 3 (fun a => finSum K.zero K.add 3 (fun b => finSum K.zero K.add 3 (fun c =>
      K.mul (eps3 K a b c) (K.mul (AdMat K im g a r) (K.mul (AdMat K im g b s) (AdMat K im g c t)))))) =
    eps3 K r s t := by
  rw [eps3_transform K (AdMat K im g) r s t, adMat_det3 K im him g, K.one_mul]

/-! #### 4b.4 The 11 explicit multihomogeneous invariants -/

private def pX_s : MvPoly K 16 := MvPoly.X K 16 0
private def pX_v (a : Fin 3) : MvPoly K 16 := MvPoly.X K 16 (pidx a.succ 0)
private def pX_w (b : Fin 3) : MvPoly K 16 := MvPoly.X K 16 (pidx 0 b.succ)
private def pX_M (a b : Fin 3) : MvPoly K 16 := MvPoly.X K 16 (pidx a.succ b.succ)

/-- 1. `(1,0,0,0)`: `s` -/
private def inv_s : MvPoly K 16 := pX_s K

/-- 2. `(0,2,0,0)`: `v·v = ∑_a v_a²` -/
private def inv_vv : MvPoly K 16 :=
  finSum (MvPoly.zero K 16) MvPoly.add 3 fun a => MvPoly.mul (pX_v K a) (pX_v K a)

/-- 3. `(0,0,2,0)`: `w·w = ∑_b w_b²` -/
private def inv_ww : MvPoly K 16 :=
  finSum (MvPoly.zero K 16) MvPoly.add 3 fun b => MvPoly.mul (pX_w K b) (pX_w K b)

/-- 4. `(0,0,0,2)`: `Tr(MMᵀ) = ∑_{a,b} M_{ab}²` -/
private def inv_trMM : MvPoly K 16 :=
  finSum (MvPoly.zero K 16) MvPoly.add 3 fun a =>
  finSum (MvPoly.zero K 16) MvPoly.add 3 fun b =>
    MvPoly.mul (pX_M K a b) (pX_M K a b)

/-- 5. `(0,1,1,1)`: `vᵀMw = ∑_{a,b} v_a M_{ab} w_b` -/
private def inv_vMw : MvPoly K 16 :=
  finSum (MvPoly.zero K 16) MvPoly.add 3 fun a =>
  finSum (MvPoly.zero K 16) MvPoly.add 3 fun b =>
    MvPoly.mul (pX_v K a) (MvPoly.mul (pX_M K a b) (pX_w K b))

/-- 6. `(0,0,0,3)`: `6 det(M) = ∑_{p,q,r,a,b,c} ε_{pqr} ε_{abc} M_{pa} M_{qb} M_{rc}` -/
private def inv_det6 : MvPoly K 16 :=
  finSum (MvPoly.zero K 16) MvPoly.add 3 fun p =>
  finSum (MvPoly.zero K 16) MvPoly.add 3 fun q =>
  finSum (MvPoly.zero K 16) MvPoly.add 3 fun r =>
  finSum (MvPoly.zero K 16) MvPoly.add 3 fun a =>
  finSum (MvPoly.zero K 16) MvPoly.add 3 fun b =>
  finSum (MvPoly.zero K 16) MvPoly.add 3 fun c =>
    MvPoly.smul (K.mul (eps3 K p q r) (eps3 K a b c))
      (MvPoly.mul (pX_M K p a) (MvPoly.mul (pX_M K q b) (pX_M K r c)))

/-- 7. `(0,2,0,2)`: `vᵀMMᵀv = ∑_{a,b,c} v_a M_{ab} M_{cb} v_c` -/
private def inv_vMMv : MvPoly K 16 :=
  finSum (MvPoly.zero K 16) MvPoly.add 3 fun a =>
  finSum (MvPoly.zero K 16) MvPoly.add 3 fun b =>
  finSum (MvPoly.zero K 16) MvPoly.add 3 fun c =>
    MvPoly.mul (MvPoly.mul (pX_v K a) (pX_M K a b)) (MvPoly.mul (pX_M K c b) (pX_v K c))

/-- 8. `(0,0,2,2)`: `wᵀMᵀMw = ∑_{a,b,c} w_b M_{ab} M_{ac} w_c` -/
private def inv_wMMw : MvPoly K 16 :=
  finSum (MvPoly.zero K 16) MvPoly.add 3 fun a =>
  finSum (MvPoly.zero K 16) MvPoly.add 3 fun b =>
  finSum (MvPoly.zero K 16) MvPoly.add 3 fun c =>
    MvPoly.mul (MvPoly.mul (pX_w K b) (pX_M K a b)) (MvPoly.mul (pX_M K a c) (pX_w K c))

/-- 9. `(0,1,1,2)`: `2 vᵀ cof(M) w = ∑_{a,p,q,b,r,s} ε_{apq} ε_{brs} v_a w_b M_{pr} M_{qs}` -/
private def inv_vcofw : MvPoly K 16 :=
  finSum (MvPoly.zero K 16) MvPoly.add 3 fun a =>
  finSum (MvPoly.zero K 16) MvPoly.add 3 fun p =>
  finSum (MvPoly.zero K 16) MvPoly.add 3 fun q =>
  finSum (MvPoly.zero K 16) MvPoly.add 3 fun b =>
  finSum (MvPoly.zero K 16) MvPoly.add 3 fun r =>
  finSum (MvPoly.zero K 16) MvPoly.add 3 fun s =>
    MvPoly.smul (K.mul (eps3 K a p q) (eps3 K b r s))
      (MvPoly.mul (MvPoly.mul (pX_v K a) (pX_w K b)) (MvPoly.mul (pX_M K p r) (pX_M K q s)))

/-- 10. `(0,0,0,4)`: `Tr((MMᵀ)²) = ∑_{a,b,c,d} M_{ab} M_{cb} M_{cd} M_{ad}` -/
private def inv_trMM2 : MvPoly K 16 :=
  finSum (MvPoly.zero K 16) MvPoly.add 3 fun a =>
  finSum (MvPoly.zero K 16) MvPoly.add 3 fun b =>
  finSum (MvPoly.zero K 16) MvPoly.add 3 fun c =>
  finSum (MvPoly.zero K 16) MvPoly.add 3 fun d =>
    MvPoly.mul (MvPoly.mul (pX_M K a b) (pX_M K c b)) (MvPoly.mul (pX_M K c d) (pX_M K a d))

/-- 11. `(0,1,1,3)`: `vᵀMMᵀMw = ∑_{a,b,c,d} v_a M_{ab} M_{cb} M_{cd} w_d` -/
private def inv_vMMMw : MvPoly K 16 :=
  finSum (MvPoly.zero K 16) MvPoly.add 3 fun a =>
  finSum (MvPoly.zero K 16) MvPoly.add 3 fun b =>
  finSum (MvPoly.zero K 16) MvPoly.add 3 fun c =>
  finSum (MvPoly.zero K 16) MvPoly.add 3 fun d =>
    MvPoly.mul (MvPoly.mul (pX_v K a) (pX_M K a b))
               (MvPoly.mul (pX_M K c b) (MvPoly.mul (pX_M K c d) (pX_w K d)))

private def inv11 (k : Fin 11) : MvPoly K 16 :=
  match k.val with
  | 0 => inv_s K
  | 1 => inv_vv K
  | 2 => inv_ww K
  | 3 => inv_trMM K
  | 4 => inv_vMw K
  | 5 => inv_det6 K
  | 6 => inv_vMMv K
  | 7 => inv_wMMw K
  | 8 => inv_vcofw K
  | 9 => inv_trMM2 K
  | _ => inv_vMMMw K

private def invDeg11 (k : Fin 11) : Nat × Nat × Nat × Nat :=
  match k.val with
  | 0 => (1, 0, 0, 0)
  | 1 => (0, 2, 0, 0)
  | 2 => (0, 0, 2, 0)
  | 3 => (0, 0, 0, 2)
  | 4 => (0, 1, 1, 1)
  | 5 => (0, 0, 0, 3)
  | 6 => (0, 2, 0, 2)
  | 7 => (0, 0, 2, 2)
  | 8 => (0, 1, 1, 2)
  | 9 => (0, 0, 0, 4)
  | _ => (0, 1, 1, 3)

private theorem inv11_isMHom (k : Fin 11) :
    IsMHom K (invDeg11 k).1 (invDeg11 k).2.1 (invDeg11 k).2.2.1 (invDeg11 k).2.2.2 (inv11 K k) := by
  match k with
  | ⟨0, _⟩ => exact isMHom_X_s K
  | ⟨1, _⟩ => exact isMHom_finSum K _ _ _ _ _ (fun a => isMHom_mul K (isMHom_X_v K a) (isMHom_X_v K a))
  | ⟨2, _⟩ => exact isMHom_finSum K _ _ _ _ _ (fun b => isMHom_mul K (isMHom_X_w K b) (isMHom_X_w K b))
  | ⟨3, _⟩ => exact isMHom_finSum K _ _ _ _ _ (fun a => isMHom_finSum K _ _ _ _ _ (fun b =>
      isMHom_mul K (isMHom_X_M K a b) (isMHom_X_M K a b)))
  | ⟨4, _⟩ => exact isMHom_finSum K _ _ _ _ _ (fun a => isMHom_finSum K _ _ _ _ _ (fun b =>
      isMHom_mul K (isMHom_X_v K a) (isMHom_mul K (isMHom_X_M K a b) (isMHom_X_w K b))))
  | ⟨5, _⟩ => exact isMHom_finSum K _ _ _ _ _ (fun p => isMHom_finSum K _ _ _ _ _ (fun q =>
      isMHom_finSum K _ _ _ _ _ (fun r => isMHom_finSum K _ _ _ _ _ (fun a =>
      isMHom_finSum K _ _ _ _ _ (fun b => isMHom_finSum K _ _ _ _ _ (fun c =>
        isMHom_smul K _ _ _ _ _ (isMHom_mul K (isMHom_X_M K p a)
          (isMHom_mul K (isMHom_X_M K q b) (isMHom_X_M K r c)))))))))
  | ⟨6, _⟩ => exact isMHom_finSum K _ _ _ _ _ (fun a => isMHom_finSum K _ _ _ _ _ (fun b =>
      isMHom_finSum K _ _ _ _ _ (fun c =>
        isMHom_mul K (isMHom_mul K (isMHom_X_v K a) (isMHom_X_M K a b))
                     (isMHom_mul K (isMHom_X_M K c b) (isMHom_X_v K c)))))
  | ⟨7, _⟩ => exact isMHom_finSum K _ _ _ _ _ (fun a => isMHom_finSum K _ _ _ _ _ (fun b =>
      isMHom_finSum K _ _ _ _ _ (fun c =>
        isMHom_mul K (isMHom_mul K (isMHom_X_w K b) (isMHom_X_M K a b))
                     (isMHom_mul K (isMHom_X_M K a c) (isMHom_X_w K c)))))
  | ⟨8, _⟩ => exact isMHom_finSum K _ _ _ _ _ (fun a => isMHom_finSum K _ _ _ _ _ (fun p =>
      isMHom_finSum K _ _ _ _ _ (fun q => isMHom_finSum K _ _ _ _ _ (fun b =>
      isMHom_finSum K _ _ _ _ _ (fun r => isMHom_finSum K _ _ _ _ _ (fun s =>
        isMHom_smul K _ _ _ _ _ (isMHom_mul K (isMHom_mul K (isMHom_X_v K a) (isMHom_X_w K b))
          (isMHom_mul K (isMHom_X_M K p r) (isMHom_X_M K q s)))))))))
  | ⟨9, _⟩ => exact isMHom_finSum K _ _ _ _ _ (fun a => isMHom_finSum K _ _ _ _ _ (fun b =>
      isMHom_finSum K _ _ _ _ _ (fun c => isMHom_finSum K _ _ _ _ _ (fun d =>
        isMHom_mul K (isMHom_mul K (isMHom_X_M K a b) (isMHom_X_M K c b))
                     (isMHom_mul K (isMHom_X_M K c d) (isMHom_X_M K a d))))))
  | ⟨10, _⟩ => exact isMHom_finSum K _ _ _ _ _ (fun a => isMHom_finSum K _ _ _ _ _ (fun b =>
      isMHom_finSum K _ _ _ _ _ (fun c => isMHom_finSum K _ _ _ _ _ (fun d =>
        isMHom_mul K (isMHom_mul K (isMHom_X_v K a) (isMHom_X_M K a b))
                     (isMHom_mul K (isMHom_X_M K c b) (isMHom_mul K (isMHom_X_M K c d) (isMHom_X_w K d)))))))

/-- Bilinear contraction lemma: `∑_a (∑_r O_{ar} u_r) (∑_s O_{as} w_s) = ∑_r u_r w_r`. -/
private theorem ortho_dot (im : K.Carrier) (him : K.mul im im = K.neg K.one)
    (g : GL2 K) (u w : Fin 3 → K.Carrier) :
    finSum K.zero K.add 3 (fun a =>
      K.mul (finSum K.zero K.add 3 (fun r => K.mul (AdMat K im g a r) (u r)))
            (finSum K.zero K.add 3 (fun s => K.mul (AdMat K im g a s) (w s)))) =
    finSum K.zero K.add 3 (fun r => K.mul (u r) (w r)) := by
  have h1 : ∀ a,
      K.mul (finSum K.zero K.add 3 (fun r => K.mul (AdMat K im g a r) (u r)))
            (finSum K.zero K.add 3 (fun s => K.mul (AdMat K im g a s) (w s))) =
      finSum K.zero K.add 3 (fun r => finSum K.zero K.add 3 (fun s =>
        K.mul (K.mul (AdMat K im g a r) (AdMat K im g a s)) (K.mul (u r) (w s)))) := by
    intro a; rw [finSum_mul_rightB K]; apply finSum_congr K; intro r
    rw [finSum_mul_left K]; apply finSum_congr K; intro s
    rw [K.mul_assoc, ← K.mul_assoc (u r), K.mul_comm (u r) (AdMat K im g a s), K.mul_assoc, ← K.mul_assoc]
  rw [finSum_congr K h1, finSum_commB K]
  apply finSum_congr K; intro r
  rw [finSum_commB K]
  rw [finSum_congr K (fun s => by rw [← finSum_mul_rightB K, adMat_ortho_cols K im him g r s])]
  rw [finSum_single K r _ (fun s hs => by rw [if_neg (Ne.symm hs), zero_mulK])]
  rw [if_pos rfl, K.one_mul]

/-- Triple `eps3` contraction: `∑_{a,b,c} ε_{abc} (Ou)_a (Ov)_b (Ow)_c = ∑_{r,s,t} ε_{rst} u_r v_s w_t`. -/
private theorem ortho_eps3 (im : K.Carrier) (him : K.mul im im = K.neg K.one)
    (g : GL2 K) (u v w : Fin 3 → K.Carrier) :
    finSum K.zero K.add 3 (fun a => finSum K.zero K.add 3 (fun b => finSum K.zero K.add 3 (fun c =>
      K.mul (eps3 K a b c)
        (K.mul (finSum K.zero K.add 3 (fun r => K.mul (AdMat K im g a r) (u r)))
               (K.mul (finSum K.zero K.add 3 (fun s => K.mul (AdMat K im g b s) (v s)))
                      (finSum K.zero K.add 3 (fun t => K.mul (AdMat K im g c t) (w t)))))))) =
    finSum K.zero K.add 3 (fun r => finSum K.zero K.add 3 (fun s => finSum K.zero K.add 3 (fun t =>
      K.mul (eps3 K r s t) (K.mul (u r) (K.mul (v s) (w t)))))) := by
  have hexp : ∀ a b c,
      K.mul (eps3 K a b c)
        (K.mul (finSum K.zero K.add 3 (fun r => K.mul (AdMat K im g a r) (u r)))
               (K.mul (finSum K.zero K.add 3 (fun s => K.mul (AdMat K im g b s) (v s)))
                      (finSum K.zero K.add 3 (fun t => K.mul (AdMat K im g c t) (w t))))) =
      finSum K.zero K.add 3 (fun r => finSum K.zero K.add 3 (fun s => finSum K.zero K.add 3 (fun t =>
        K.mul (K.mul (eps3 K a b c) (K.mul (AdMat K im g a r) (K.mul (AdMat K im g b s) (AdMat K im g c t))))
              (K.mul (u r) (K.mul (v s) (w t)))))) := by
    intro a b c
    rw [finSum_mul_rightB K, finSum_mul_left K]; apply finSum_congr K; intro r
    rw [finSum_mul_rightB K, finSum_mul_left K, finSum_mul_left K]; apply finSum_congr K; intro s
    rw [finSum_mul_left K, finSum_mul_left K, finSum_mul_left K]; apply finSum_congr K; intro t
    simp only [K.mul_assoc]
    congr 1; congr 1
    rw [← K.mul_assoc (u r), K.mul_comm (u r) (AdMat K im g b s), K.mul_assoc]
    congr 1
    rw [← K.mul_assoc (u r), K.mul_comm (u r) (v s), K.mul_assoc,
        ← K.mul_assoc (u r), K.mul_comm (u r) (AdMat K im g c t), K.mul_assoc,
        ← K.mul_assoc (v s), K.mul_comm (v s) (AdMat K im g c t), K.mul_assoc]
    congr 1
    rw [← K.mul_assoc (v s), K.mul_comm (v s) (u r), K.mul_assoc]
  rw [finSum_congr K (fun a => finSum_congr K (fun b => finSum_congr K (fun c => hexp a b c)))]
  -- Commute (a, b, c) inside (r, s, t)
  rw [finSum_congr K (fun a => finSum_congr K (fun b => finSum_commB K _))]
  rw [finSum_congr K (fun a => finSum_commB K _)]
  rw [finSum_commB K]
  apply finSum_congr K; intro r
  rw [finSum_congr K (fun a => finSum_congr K (fun b => finSum_commB K _))]
  rw [finSum_congr K (fun a => finSum_commB K _)]
  rw [finSum_commB K]
  apply finSum_congr K; intro s
  rw [finSum_congr K (fun a => finSum_congr K (fun b => finSum_commB K _))]
  rw [finSum_congr K (fun a => finSum_commB K _)]
  rw [finSum_commB K]
  apply finSum_congr K; intro t
  have hpullA : ∀ a b,
      finSum K.zero K.add 3 (fun c =>
        K.mul (K.mul (eps3 K a b c) (K.mul (AdMat K im g a r) (K.mul (AdMat K im g b s) (AdMat K im g c t))))
              (K.mul (u r) (K.mul (v s) (w t)))) =
      K.mul (finSum K.zero K.add 3 (fun c =>
        K.mul (eps3 K a b c) (K.mul (AdMat K im g a r) (K.mul (AdMat K im g b s) (AdMat K im g c t)))))
        (K.mul (u r) (K.mul (v s) (w t))) :=
    fun a b => (finSum_mul_rightB K _ _).symm
  rw [finSum_congr K (fun a => finSum_congr K (fun b => hpullA a b))]
  rw [finSum_congr K (fun a => (finSum_mul_rightB K _ _).symm), ← finSum_mul_rightB K]
  rw [adMat_eps3 K im him g r s t]

private theorem inv11_pauliInv (im : K.Carrier) (him : K.mul im im = K.neg K.one) (k : Fin 11) :
    PauliInv K im (inv11 K k) := by
  intro g h x
  let v : Fin 3 → K.Carrier := fun a => x (pidx a.succ 0)
  let w : Fin 3 → K.Carrier := fun b => x (pidx 0 b.succ)
  let M : Fin 3 → Fin 3 → K.Carrier := fun a b => x (pidx a.succ b.succ)
  let v' : Fin 3 → K.Carrier := fun a => finSum K.zero K.add 3 (fun r => K.mul (AdMat K im g a r) (v r))
  let w' : Fin 3 → K.Carrier := fun b => finSum K.zero K.add 3 (fun s => K.mul (AdMat K im h b s) (w s))
  let M' : Fin 3 → Fin 3 → K.Carrier := fun a b =>
    finSum K.zero K.add 3 (fun r => K.mul (AdMat K im g a r)
      (finSum K.zero K.add 3 (fun s => K.mul (AdMat K im h b s) (M r s))))
  have hM' : ∀ a b, pauliAction4 K im g h x (pidx a.succ b.succ) = M' a b := by
    intro a b; rw [pauliAction4_M K im him g h x a b]
    apply finSum_congr K; intro r; rw [finSum_mul_left K]
    apply finSum_congr K; intro s; exact K.mul_assoc _ _ _
  have hM'row : ∀ a b, M' a b =
      finSum K.zero K.add 3 (fun s => K.mul (AdMat K im h b s)
        (finSum K.zero K.add 3 (fun r => K.mul (AdMat K im g a r) (M r s)))) := by
    intro a b; dsimp only [M']
    rw [finSum_congr K (fun r => finSum_mul_left K _ _), finSum_commB K]
    apply finSum_congr K; intro s; rw [finSum_mul_left K]
    apply finSum_congr K; intro r
    rw [← K.mul_assoc, K.mul_comm (AdMat K im g a r), K.mul_assoc]
  -- Helper: `(M'ᵀ v')_b = ∑_s Q_{bs} (Mᵀ v)_s`
  have hMtv : ∀ b, finSum K.zero K.add 3 (fun a => K.mul (v' a) (M' a b)) =
      finSum K.zero K.add 3 (fun s => K.mul (AdMat K im h b s)
        (finSum K.zero K.add 3 (fun r => K.mul (v r) (M r s)))) := by
    intro b
    rw [ortho_dot K im him g v (fun r => finSum K.zero K.add 3 (fun s => K.mul (AdMat K im h b s) (M r s)))]
    rw [finSum_congr K (fun r => finSum_mul_left K _ _), finSum_commB K]
    apply finSum_congr K; intro s; rw [finSum_mul_left K]
    apply finSum_congr K; intro r
    rw [← K.mul_assoc, K.mul_comm (v r), K.mul_assoc]
  -- Helper: `(M' w')_a = ∑_r O_{ar} (M w)_r`
  have hMw : ∀ a, finSum K.zero K.add 3 (fun b => K.mul (w' b) (M' a b)) =
      finSum K.zero K.add 3 (fun r => K.mul (AdMat K im g a r)
        (finSum K.zero K.add 3 (fun s => K.mul (w s) (M r s)))) := by
    intro a
    rw [finSum_congr K (fun b => by rw [hM'row a b])]
    rw [ortho_dot K im him h w (fun s => finSum K.zero K.add 3 (fun r => K.mul (AdMat K im g a r) (M r s)))]
    rw [finSum_congr K (fun s => finSum_mul_left K _ _), finSum_commB K]
    apply finSum_congr K; intro r; rw [finSum_mul_left K]
    apply finSum_congr K; intro s
    rw [← K.mul_assoc, K.mul_comm (w s), K.mul_assoc]
  -- Helper: `(M' M'ᵀ)_{ac} = ∑_{r,r'} O_{ar} O_{cr'} (M Mᵀ)_{r r'}`
  have hMMt : ∀ a c, finSum K.zero K.add 3 (fun b => K.mul (M' a b) (M' c b)) =
      finSum K.zero K.add 3 (fun r => K.mul (AdMat K im g a r)
        (finSum K.zero K.add 3 (fun r' => K.mul (AdMat K im g c r')
          (finSum K.zero K.add 3 (fun s => K.mul (M r s) (M r' s)))))) := by
    intro a c
    rw [finSum_congr K (fun b => by rw [hM'row a b, hM'row c b])]
    rw [ortho_dot K im him h
      (fun s => finSum K.zero K.add 3 (fun r => K.mul (AdMat K im g a r) (M r s)))
      (fun s => finSum K.zero K.add 3 (fun r' => K.mul (AdMat K im g c r') (M r' s)))]
    have hstep : ∀ s,
        K.mul (finSum K.zero K.add 3 (fun r => K.mul (AdMat K im g a r) (M r s)))
              (finSum K.zero K.add 3 (fun r' => K.mul (AdMat K im g c r') (M r' s))) =
        finSum K.zero K.add 3 (fun r => finSum K.zero K.add 3 (fun r' =>
          K.mul (AdMat K im g a r) (K.mul (AdMat K im g c r') (K.mul (M r s) (M r' s))))) := by
      intro s; rw [finSum_mul_rightB K]; apply finSum_congr K; intro r
      rw [finSum_mul_left K]; apply finSum_congr K; intro r'
      rw [K.mul_assoc, ← K.mul_assoc (M r s), K.mul_comm (M r s) (AdMat K im g c r'), K.mul_assoc]
    rw [finSum_congr K hstep, finSum_commB K]
    apply finSum_congr K; intro r
    rw [finSum_commB K, finSum_mul_left K]
    apply finSum_congr K; intro r'
    rw [finSum_mul_left K, finSum_mul_left K]
  match k with
  | ⟨0, _⟩ =>
    simp only [inv11, inv_s, pX_s, MvPoly.eval_X]
    exact pauliAction4_s K im him g h x
  | ⟨1, _⟩ =>
    simp only [inv11, inv_vv, pX_v, MvPoly.eval_finSum, MvPoly.eval_mul, MvPoly.eval_X,
      pauliAction4_v K im him g h x]
    exact ortho_dot K im him g v v
  | ⟨2, _⟩ =>
    simp only [inv11, inv_ww, pX_w, MvPoly.eval_finSum, MvPoly.eval_mul, MvPoly.eval_X,
      pauliAction4_w K im him g h x]
    exact ortho_dot K im him h w w
  | ⟨3, _⟩ =>
    simp only [inv11, inv_trMM, pX_M, MvPoly.eval_finSum, MvPoly.eval_mul, MvPoly.eval_X, hM']
    rw [finSum_commB K]
    rw [finSum_congr K (fun b => ortho_dot K im him g
      (fun r => finSum K.zero K.add 3 (fun s => K.mul (AdMat K im h b s) (M r s)))
      (fun r => finSum K.zero K.add 3 (fun s => K.mul (AdMat K im h b s) (M r s))))]
    rw [finSum_commB K]
    exact finSum_congr K (fun r => ortho_dot K im him h (M r) (M r))
  | ⟨4, _⟩ =>
    simp only [inv11, inv_vMw, pX_v, pX_w, pX_M, MvPoly.eval_finSum, MvPoly.eval_mul, MvPoly.eval_X,
      pauliAction4_v K im him g h x, pauliAction4_w K im him g h x, hM']
    rw [finSum_commB K]
    have hl : ∀ b,
        finSum K.zero K.add 3 (fun a => K.mul (v' a) (K.mul (M' a b) (w' b))) =
        K.mul (finSum K.zero K.add 3 (fun a => K.mul (v' a) (M' a b))) (w' b) := fun b => by
      rw [finSum_mul_rightB K]; apply finSum_congr K; intro a; exact (K.mul_assoc _ _ _).symm
    have hr : ∀ b,
        finSum K.zero K.add 3 (fun a => K.mul (v a) (K.mul (M a b) (w b))) =
        K.mul (finSum K.zero K.add 3 (fun a => K.mul (v a) (M a b))) (w b) := fun b => by
      rw [finSum_mul_rightB K]; apply finSum_congr K; intro a; exact (K.mul_assoc _ _ _).symm
    rw [finSum_congr K hl, finSum_congr K (fun b => by rw [hMtv b])]
    rw [ortho_dot K im him h (fun s => finSum K.zero K.add 3 (fun r => K.mul (v r) (M r s))) w]
    rw [finSum_commB K]
    exact (finSum_congr K hr).symm
  | ⟨5, _⟩ =>
    simp only [inv11, inv_det6, pX_M, MvPoly.eval_finSum, MvPoly.eval_smul, MvPoly.eval_mul, MvPoly.eval_X, hM']
    -- First contract `(p,q,r)` using `ortho_eps3 g` for each fixed `(a,b,c)`
    have hpull : ∀ (F : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → K.Carrier),
        (finSum K.zero K.add 3 fun p => finSum K.zero K.add 3 fun q => finSum K.zero K.add 3 fun r =>
         finSum K.zero K.add 3 fun a => finSum K.zero K.add 3 fun b => finSum K.zero K.add 3 fun c =>
           K.mul (K.mul (eps3 K p q r) (eps3 K a b c)) (F p q r a b c)) =
        (finSum K.zero K.add 3 fun a => finSum K.zero K.add 3 fun b => finSum K.zero K.add 3 fun c =>
          K.mul (eps3 K a b c)
            (finSum K.zero K.add 3 fun p => finSum K.zero K.add 3 fun q => finSum K.zero K.add 3 fun r =>
              K.mul (eps3 K p q r) (F p q r a b c))) := by
      intro F
      -- Commute (p,q,r) inside (a,b,c)
      rw [finSum_congr K (fun p => finSum_congr K (fun q => finSum_commB K _))]
      rw [finSum_congr K (fun p => finSum_commB K _)]
      rw [finSum_commB K]
      apply finSum_congr K; intro a
      rw [finSum_congr K (fun p => finSum_congr K (fun q => finSum_commB K _))]
      rw [finSum_congr K (fun p => finSum_commB K _)]
      rw [finSum_commB K]
      apply finSum_congr K; intro b
      rw [finSum_congr K (fun p => finSum_congr K (fun q => finSum_commB K _))]
      rw [finSum_congr K (fun p => finSum_commB K _)]
      rw [finSum_commB K]
      apply finSum_congr K; intro c
      rw [finSum_mul_left K]; apply finSum_congr K; intro p
      rw [finSum_mul_left K]; apply finSum_congr K; intro q
      rw [finSum_mul_left K]; apply finSum_congr K; intro r
      rw [K.mul_comm (eps3 K p q r) (eps3 K a b c), K.mul_assoc]
    rw [hpull, hpull]
    -- Now contract `(p,q,r)` with `ortho_eps3 g`
    rw [finSum_congr K (fun a => finSum_congr K (fun b => finSum_congr K (fun c =>
      congrArg (K.mul (eps3 K a b c)) (ortho_eps3 K im him g
        (fun p' => finSum K.zero K.add 3 (fun s => K.mul (AdMat K im h a s) (M p' s)))
        (fun q' => finSum K.zero K.add 3 (fun s => K.mul (AdMat K im h b s) (M q' s)))
        (fun r' => finSum K.zero K.add 3 (fun s => K.mul (AdMat K im h c s) (M r' s)))))))]
    -- Now swap `(a,b,c)` inside `(p',q',r')` and contract `(a,b,c)` with `ortho_eps3 h`
    have hswap2 : ∀ (G : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → K.Carrier),
        (finSum K.zero K.add 3 fun a => finSum K.zero K.add 3 fun b => finSum K.zero K.add 3 fun c =>
          K.mul (eps3 K a b c)
            (finSum K.zero K.add 3 fun p => finSum K.zero K.add 3 fun q => finSum K.zero K.add 3 fun r =>
              K.mul (eps3 K p q r) (G p q r a b c))) =
        (finSum K.zero K.add 3 fun p => finSum K.zero K.add 3 fun q => finSum K.zero K.add 3 fun r =>
          K.mul (eps3 K p q r)
            (finSum K.zero K.add 3 fun a => finSum K.zero K.add 3 fun b => finSum K.zero K.add 3 fun c =>
              K.mul (eps3 K a b c) (G p q r a b c))) := by
      intro G
      have h1 : ∀ a b c,
          K.mul (eps3 K a b c) (finSum K.zero K.add 3 fun p => finSum K.zero K.add 3 fun q => finSum K.zero K.add 3 fun r =>
            K.mul (eps3 K p q r) (G p q r a b c)) =
          finSum K.zero K.add 3 fun p => finSum K.zero K.add 3 fun q => finSum K.zero K.add 3 fun r =>
            K.mul (eps3 K p q r) (K.mul (eps3 K a b c) (G p q r a b c)) := by
        intro a b c
        rw [finSum_mul_left K]; apply finSum_congr K; intro p
        rw [finSum_mul_left K]; apply finSum_congr K; intro q
        rw [finSum_mul_left K]; apply finSum_congr K; intro r
        rw [← K.mul_assoc, K.mul_comm (eps3 K a b c), K.mul_assoc]
      rw [finSum_congr K (fun a => finSum_congr K (fun b => finSum_congr K (fun c => h1 a b c)))]
      rw [finSum_congr K (fun a => finSum_congr K (fun b => finSum_commB K _))]
      rw [finSum_congr K (fun a => finSum_commB K _)]
      rw [finSum_commB K]
      apply finSum_congr K; intro p
      rw [finSum_congr K (fun a => finSum_congr K (fun b => finSum_commB K _))]
      rw [finSum_congr K (fun a => finSum_commB K _)]
      rw [finSum_commB K]
      apply finSum_congr K; intro q
      rw [finSum_congr K (fun a => finSum_congr K (fun b => finSum_commB K _))]
      rw [finSum_congr K (fun a => finSum_commB K _)]
      rw [finSum_commB K]
      apply finSum_congr K; intro r
      rw [finSum_mul_left K]; apply finSum_congr K; intro a
      rw [finSum_mul_left K]; apply finSum_congr K; intro b
      rw [finSum_mul_left K]
    rw [hswap2 (fun p q r a b c =>
          K.mul (finSum K.zero K.add 3 fun s => K.mul (AdMat K im h a s) (M p s))
                (K.mul (finSum K.zero K.add 3 fun s => K.mul (AdMat K im h b s) (M q s))
                       (finSum K.zero K.add 3 fun s => K.mul (AdMat K im h c s) (M r s)))),
        hswap2 (fun p q r a b c => K.mul (M p a) (K.mul (M q b) (M r c)))]
    apply finSum_congr K; intro p
    apply finSum_congr K; intro q
    apply finSum_congr K; intro r
    congr 1
    exact ortho_eps3 K im him h (M p) (M q) (M r)
  | ⟨6, _⟩ =>
    simp only [inv11, inv_vMMv, pX_v, pX_M, MvPoly.eval_finSum, MvPoly.eval_mul, MvPoly.eval_X,
      pauliAction4_v K im him g h x, hM']
    have hfactor : ∀ (u : Fin 3 → K.Carrier) (A : Fin 3 → Fin 3 → K.Carrier),
        (finSum K.zero K.add 3 fun a => finSum K.zero K.add 3 fun b => finSum K.zero K.add 3 fun c =>
          K.mul (K.mul (u a) (A a b)) (K.mul (A c b) (u c))) =
        finSum K.zero K.add 3 fun b =>
          K.mul (finSum K.zero K.add 3 fun a => K.mul (u a) (A a b))
                (finSum K.zero K.add 3 fun c => K.mul (u c) (A c b)) := by
      intro u A
      rw [finSum_commB K]; apply finSum_congr K; intro b
      rw [finSum_mul_rightB K]; apply finSum_congr K; intro a
      rw [finSum_mul_left K]; apply finSum_congr K; intro c
      rw [K.mul_comm (A c b) (u c)]
    rw [hfactor v' M', hfactor v M]
    rw [finSum_congr K (fun b => by rw [hMtv b])]
    exact ortho_dot K im him h
      (fun s => finSum K.zero K.add 3 (fun r => K.mul (v r) (M r s)))
      (fun s => finSum K.zero K.add 3 (fun r => K.mul (v r) (M r s)))
  | ⟨7, _⟩ =>
    simp only [inv11, inv_wMMw, pX_w, pX_M, MvPoly.eval_finSum, MvPoly.eval_mul, MvPoly.eval_X,
      pauliAction4_w K im him g h x, hM']
    have hfactor : ∀ (u : Fin 3 → K.Carrier) (A : Fin 3 → Fin 3 → K.Carrier),
        (finSum K.zero K.add 3 fun a => finSum K.zero K.add 3 fun b => finSum K.zero K.add 3 fun c =>
          K.mul (K.mul (u b) (A a b)) (K.mul (A a c) (u c))) =
        finSum K.zero K.add 3 fun a =>
          K.mul (finSum K.zero K.add 3 fun b => K.mul (u b) (A a b))
                (finSum K.zero K.add 3 fun c => K.mul (u c) (A a c)) := by
      intro u A; apply finSum_congr K; intro a
      rw [finSum_mul_rightB K]; apply finSum_congr K; intro b
      rw [finSum_mul_left K]; apply finSum_congr K; intro c
      rw [K.mul_comm (A a c) (u c)]
    rw [hfactor w' M', hfactor w M]
    rw [finSum_congr K (fun a => by rw [hMw a])]
    exact ortho_dot K im him g
      (fun r => finSum K.zero K.add 3 (fun s => K.mul (w s) (M r s)))
      (fun r => finSum K.zero K.add 3 (fun s => K.mul (w s) (M r s)))
  | ⟨8, _⟩ =>
    simp only [inv11, inv_vcofw, pX_v, pX_w, pX_M, MvPoly.eval_finSum, MvPoly.eval_smul,
      MvPoly.eval_mul, MvPoly.eval_X, pauliAction4_v K im him g h x, pauliAction4_w K im him g h x, hM']
    have hpull : ∀ (uv : Fin 3 → K.Carrier) (uw : Fin 3 → K.Carrier) (A : Fin 3 → Fin 3 → K.Carrier),
        (finSum K.zero K.add 3 fun a => finSum K.zero K.add 3 fun p => finSum K.zero K.add 3 fun q =>
         finSum K.zero K.add 3 fun b => finSum K.zero K.add 3 fun r => finSum K.zero K.add 3 fun s =>
           K.mul (K.mul (eps3 K a p q) (eps3 K b r s))
             (K.mul (K.mul (uv a) (uw b)) (K.mul (A p r) (A q s)))) =
        (finSum K.zero K.add 3 fun b => finSum K.zero K.add 3 fun r => finSum K.zero K.add 3 fun s =>
          K.mul (K.mul (eps3 K b r s) (uw b))
            (finSum K.zero K.add 3 fun a => finSum K.zero K.add 3 fun p => finSum K.zero K.add 3 fun q =>
              K.mul (eps3 K a p q) (K.mul (uv a) (K.mul (A p r) (A q s))))) := by
      intro uv uw A
      rw [finSum_congr K (fun a => finSum_congr K (fun p => finSum_commB K _))]
      rw [finSum_congr K (fun a => finSum_commB K _)]
      rw [finSum_commB K]
      apply finSum_congr K; intro b
      rw [finSum_congr K (fun a => finSum_congr K (fun p => finSum_commB K _))]
      rw [finSum_congr K (fun a => finSum_commB K _)]
      rw [finSum_commB K]
      apply finSum_congr K; intro r
      rw [finSum_congr K (fun a => finSum_congr K (fun p => finSum_commB K _))]
      rw [finSum_congr K (fun a => finSum_commB K _)]
      rw [finSum_commB K]
      apply finSum_congr K; intro s
      rw [finSum_mul_left K]; apply finSum_congr K; intro a
      rw [finSum_mul_left K]; apply finSum_congr K; intro p
      rw [finSum_mul_left K]; apply finSum_congr K; intro q
      simp only [K.mul_assoc]
      rw [← K.mul_assoc (eps3 K a p q), K.mul_comm (eps3 K a p q) (eps3 K b r s), K.mul_assoc]
      congr 1
      rw [← K.mul_assoc (uv a), K.mul_comm (uv a) (uw b), K.mul_assoc,
          ← K.mul_assoc (eps3 K a p q), K.mul_comm (eps3 K a p q) (uw b), K.mul_assoc]
    rw [hpull v' w' M', hpull v w M]
    rw [finSum_congr K (fun b => finSum_congr K (fun r => finSum_congr K (fun s =>
      congrArg (K.mul (K.mul (eps3 K b r s) (w' b))) (ortho_eps3 K im him g v
        (fun p' => finSum K.zero K.add 3 (fun r' => K.mul (AdMat K im h r r') (M p' r')))
        (fun q' => finSum K.zero K.add 3 (fun s' => K.mul (AdMat K im h s s') (M q' s')))))))]
    have hswap2 : ∀ (uw : Fin 3 → K.Carrier) (A : Fin 3 → Fin 3 → K.Carrier),
        (finSum K.zero K.add 3 fun b => finSum K.zero K.add 3 fun r => finSum K.zero K.add 3 fun s =>
          K.mul (K.mul (eps3 K b r s) (uw b))
            (finSum K.zero K.add 3 fun a => finSum K.zero K.add 3 fun p => finSum K.zero K.add 3 fun q =>
              K.mul (eps3 K a p q) (K.mul (v a) (K.mul (A p r) (A q s))))) =
        (finSum K.zero K.add 3 fun a => finSum K.zero K.add 3 fun p => finSum K.zero K.add 3 fun q =>
          K.mul (K.mul (eps3 K a p q) (v a))
            (finSum K.zero K.add 3 fun b => finSum K.zero K.add 3 fun r => finSum K.zero K.add 3 fun s =>
              K.mul (eps3 K b r s) (K.mul (uw b) (K.mul (A p r) (A q s))))) := by
      intro uw A
      have h1 : ∀ b r s,
          K.mul (K.mul (eps3 K b r s) (uw b))
            (finSum K.zero K.add 3 fun a => finSum K.zero K.add 3 fun p => finSum K.zero K.add 3 fun q =>
              K.mul (eps3 K a p q) (K.mul (v a) (K.mul (A p r) (A q s)))) =
          finSum K.zero K.add 3 fun a => finSum K.zero K.add 3 fun p => finSum K.zero K.add 3 fun q =>
            K.mul (K.mul (eps3 K a p q) (v a)) (K.mul (eps3 K b r s) (K.mul (uw b) (K.mul (A p r) (A q s)))) := by
        intro b r s
        rw [finSum_mul_left K]; apply finSum_congr K; intro a
        rw [finSum_mul_left K]; apply finSum_congr K; intro p
        rw [finSum_mul_left K]; apply finSum_congr K; intro q
        simp only [K.mul_assoc]
        rw [← K.mul_assoc (uw b), K.mul_comm (uw b) (eps3 K a p q), K.mul_assoc]
        rw [← K.mul_assoc (eps3 K b r s), K.mul_comm (eps3 K b r s) (eps3 K a p q), K.mul_assoc]
        congr 1
        rw [← K.mul_assoc (uw b), K.mul_comm (uw b) (v a), K.mul_assoc]
        rw [← K.mul_assoc (eps3 K b r s), K.mul_comm (eps3 K b r s) (v a), K.mul_assoc]
      rw [finSum_congr K (fun b => finSum_congr K (fun r => finSum_congr K (fun s => h1 b r s)))]
      rw [finSum_congr K (fun b => finSum_congr K (fun r => finSum_commB K _))]
      rw [finSum_congr K (fun b => finSum_commB K _)]
      rw [finSum_commB K]
      apply finSum_congr K; intro a
      rw [finSum_congr K (fun b => finSum_congr K (fun r => finSum_commB K _))]
      rw [finSum_congr K (fun b => finSum_commB K _)]
      rw [finSum_commB K]
      apply finSum_congr K; intro p
      rw [finSum_congr K (fun b => finSum_congr K (fun r => finSum_commB K _))]
      rw [finSum_congr K (fun b => finSum_commB K _)]
      rw [finSum_commB K]
      apply finSum_congr K; intro q
      rw [finSum_mul_left K]; apply finSum_congr K; intro b
      rw [finSum_mul_left K]; apply finSum_congr K; intro r
      rw [finSum_mul_left K]
    rw [hswap2 w' (fun p' r => finSum K.zero K.add 3 (fun r' => K.mul (AdMat K im h r r') (M p' r'))), hswap2 w M]
    apply finSum_congr K; intro a
    apply finSum_congr K; intro p
    apply finSum_congr K; intro q
    congr 1
    exact ortho_eps3 K im him h w (M p) (M q)
  | ⟨9, _⟩ =>
    simp only [inv11, inv_trMM2, pX_M, MvPoly.eval_finSum, MvPoly.eval_mul, MvPoly.eval_X, hM']
    have hfactor : ∀ (A : Fin 3 → Fin 3 → K.Carrier),
        (finSum K.zero K.add 3 fun a => finSum K.zero K.add 3 fun b =>
         finSum K.zero K.add 3 fun c => finSum K.zero K.add 3 fun d =>
           K.mul (K.mul (A a b) (A c b)) (K.mul (A c d) (A a d))) =
        finSum K.zero K.add 3 fun a => finSum K.zero K.add 3 fun c =>
          K.mul (finSum K.zero K.add 3 fun b => K.mul (A a b) (A c b))
                (finSum K.zero K.add 3 fun d => K.mul (A a d) (A c d)) := by
      intro A; apply finSum_congr K; intro a
      rw [finSum_commB K]; apply finSum_congr K; intro c
      rw [finSum_mul_rightB K]; apply finSum_congr K; intro b
      rw [finSum_mul_left K]; apply finSum_congr K; intro d
      rw [K.mul_comm (A c d) (A a d)]
    rw [hfactor M', hfactor M]
    let B : Fin 3 → Fin 3 → K.Carrier := fun r r' => finSum K.zero K.add 3 (fun s => K.mul (M r s) (M r' s))
    rw [finSum_congr K (fun a => finSum_congr K (fun c => by rw [hMMt a c]))]
    rw [finSum_commB K]
    rw [finSum_congr K (fun c => ortho_dot K im him g
      (fun r => finSum K.zero K.add 3 (fun r' => K.mul (AdMat K im g c r') (B r r')))
      (fun r => finSum K.zero K.add 3 (fun r' => K.mul (AdMat K im g c r') (B r r'))))]
    rw [finSum_commB K]
    exact finSum_congr K (fun r => ortho_dot K im him g (B r) (B r))
  | ⟨10, _⟩ =>
    simp only [inv11, inv_vMMMw, pX_v, pX_w, pX_M, MvPoly.eval_finSum, MvPoly.eval_mul, MvPoly.eval_X,
      pauliAction4_v K im him g h x, pauliAction4_w K im him g h x, hM']
    have hfactor : ∀ (uv uw : Fin 3 → K.Carrier) (A : Fin 3 → Fin 3 → K.Carrier),
        (finSum K.zero K.add 3 fun a => finSum K.zero K.add 3 fun b =>
         finSum K.zero K.add 3 fun c => finSum K.zero K.add 3 fun d =>
           K.mul (K.mul (uv a) (A a b)) (K.mul (A c b) (K.mul (A c d) (uw d)))) =
        finSum K.zero K.add 3 fun b => finSum K.zero K.add 3 fun c =>
          K.mul (finSum K.zero K.add 3 fun a => K.mul (uv a) (A a b))
                (K.mul (A c b) (finSum K.zero K.add 3 fun d => K.mul (uw d) (A c d))) := by
      intro uv uw A
      rw [finSum_commB K]; apply finSum_congr K; intro b
      rw [finSum_commB K]; apply finSum_congr K; intro c
      rw [finSum_mul_rightB K]; apply finSum_congr K; intro a
      rw [finSum_mul_left K, finSum_mul_left K]; apply finSum_congr K; intro d
      rw [K.mul_comm (A c d) (uw d)]
    rw [hfactor v' w' M', hfactor v w M]
    rw [finSum_congr K (fun b => finSum_congr K (fun c => by rw [hMtv b, hMw c]))]
    -- Contract `c` with `ortho_dot g` first, then `b` with `ortho_dot h`
    have hstep1 : ∀ b,
        (finSum K.zero K.add 3 fun c =>
          K.mul (finSum K.zero K.add 3 fun s => K.mul (AdMat K im h b s) (finSum K.zero K.add 3 fun r => K.mul (v r) (M r s)))
                (K.mul (M' c b) (finSum K.zero K.add 3 fun r => K.mul (AdMat K im g c r) (finSum K.zero K.add 3 fun s => K.mul (w s) (M r s))))) =
        K.mul (finSum K.zero K.add 3 fun s => K.mul (AdMat K im h b s) (finSum K.zero K.add 3 fun r => K.mul (v r) (M r s)))
              (finSum K.zero K.add 3 fun s => K.mul (AdMat K im h b s)
                (finSum K.zero K.add 3 fun r => K.mul (M r s) (finSum K.zero K.add 3 fun d => K.mul (w d) (M r d)))) := by
      intro b
      rw [← finSum_mul_left K]; congr 1
      rw [ortho_dot K im him g
        (fun r => finSum K.zero K.add 3 (fun s => K.mul (AdMat K im h b s) (M r s)))
        (fun r => finSum K.zero K.add 3 (fun d => K.mul (w d) (M r d)))]
      rw [finSum_congr K (fun r => finSum_mul_rightB K _ _), finSum_commB K]
      apply finSum_congr K; intro s; rw [finSum_mul_left K]
      apply finSum_congr K; intro r; exact K.mul_assoc _ _ _
    rw [finSum_congr K hstep1]
    rw [ortho_dot K im him h
      (fun s => finSum K.zero K.add 3 (fun r => K.mul (v r) (M r s)))
      (fun s => finSum K.zero K.add 3 (fun r => K.mul (M r s) (finSum K.zero K.add 3 (fun d => K.mul (w d) (M r d)))))]
    apply finSum_congr K; intro b
    rw [finSum_mul_left K]

/-! #### 4b.5 Low-degree 1D classification (`(0,2,0,0)`, `(0,0,2,0)`, `(0,0,0,2)`, `(0,1,1,1)`) -/

open Classical in
private noncomputable def monPoly (β : Fin 16 → Nat) : MvPoly K 16 where
  coeff e := if e = β then K.one else K.zero
  hasDegBound := ⟨totalDeg β, fun e he => by rw [if_neg (fun h => by subst h; omega)]⟩

private theorem eval_monPoly (β : Fin 16 → Nat) (x : Fin 16 → K.Carrier) :
    MvPoly.eval (monPoly K β) x = MvPoly.evalMonomial K x β := by
  rw [MvPoly.eval_eq_boxSum K (monPoly K β) x (totalDeg β)
    (fun γ hγ => by dsimp only [monPoly]; rw [if_neg (fun h => by subst h; omega)])]
  have hβ_le : ∀ i : Fin 16, β i ≤ totalDeg β := by
    intro i
    have hgen : ∀ (m : Nat) (γ : Fin m → Nat) (j : Fin m), γ j ≤ finSum 0 (· + ·) m γ := by
      intro m; induction m with
      | zero => intro _ j; exact Fin.elim0 j
      | succ m ihm =>
        intro γ j; simp only [finSum]
        cases j using Fin.lastCases with
        | last => omega
        | cast j' => have := ihm (fun k => γ k.castSucc) j'; omega
    exact hgen 16 β i
  rw [boxSum_single K β hβ_le _ (fun γ _ hne => by dsimp only [monPoly]; rw [if_neg hne, zero_mulK])]
  dsimp only [monPoly]; rw [if_pos rfl, K.one_mul]

private def exp2 (i : Fin 16) : Fin 16 → Nat := fun k => if k = i then 2 else 0

private def exp3 (i j l : Fin 16) : Fin 16 → Nat :=
  fun k => (if k = i then 1 else 0) + (if k = j then 1 else 0) + (if k = l then 1 else 0)

private theorem X_mul_X_eq_monPoly (i : Fin 16) :
    MvPoly.mul (MvPoly.X K 16 i) (MvPoly.X K 16 i) = monPoly K (exp2 i) := by
  apply MvPoly.eq_of_eval_eq K; intro x
  rw [MvPoly.eval_mul, MvPoly.eval_X, eval_monPoly]
  unfold MvPoly.evalMonomial exp2
  have h1 : ∀ (m : Nat) (f : Fin m → K.Carrier) (j : Fin m),
      (∀ k, k ≠ j → f k = K.one) → finProd K.one K.mul m f = f j := by
    intro m; induction m with
    | zero => intro _ j; exact Fin.elim0 j
    | succ m ihm =>
      intro f j hf; simp only [finProd]
      cases j using Fin.lastCases with
      | last =>
        have hprev : finProd K.one K.mul m (fun k => f k.castSucc) = K.one := by
          have hgen : ∀ (n : Nat) (g : Fin n → K.Carrier), (∀ k, g k = K.one) → finProd K.one K.mul n g = K.one := by
            intro n; induction n with
            | zero => intro _ _; rfl
            | succ n ihn => intro g hg; simp only [finProd, ihn _ (fun k => hg k.castSucc), hg (Fin.last n), K.one_mul]
          exact hgen m _ (fun k => hf k.castSucc (fin_castSucc_ne_last k))
        rw [hprev, K.one_mul]
      | cast j' =>
        rw [ihm _ j' (fun k hk => hf k.castSucc (fun h => hk (Fin.castSucc_inj.mp h)))]
        rw [hf (Fin.last m) (Ne.symm (fin_castSucc_ne_last j')), mul_oneK]
  rw [h1 16 _ i (fun k hk => by rw [if_neg hk]; rfl)]
  rw [if_pos rfl]
  simp only [powRing, K.one_mul]

private theorem X_mul_X_mul_X_eq_monPoly (i j l : Fin 16) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    MvPoly.mul (MvPoly.X K 16 i) (MvPoly.mul (MvPoly.X K 16 j) (MvPoly.X K 16 l)) = monPoly K (exp3 i j l) := by
  apply MvPoly.eq_of_eval_eq K; intro x
  rw [MvPoly.eval_mul, MvPoly.eval_mul, MvPoly.eval_X, MvPoly.eval_X, MvPoly.eval_X, eval_monPoly]
  unfold MvPoly.evalMonomial exp3
  have hprod : ∀ (m : Nat) (f : Fin m → K.Carrier) (a b c : Fin m),
      a ≠ b → a ≠ c → b ≠ c → (∀ k, k ≠ a → k ≠ b → k ≠ c → f k = K.one) →
      finProd K.one K.mul m f = K.mul (f a) (K.mul (f b) (f c)) := by
    intro m f a b c hab hac hbc hf
    have hsplit : ∀ (S : Fin m → K.Carrier) (u : Fin m),
        finProd K.one K.mul m S = K.mul (S u) (finProd K.one K.mul m (fun k => if k = u then K.one else S k)) := by
      intro S u
      have hgen : ∀ (n : Nat) (g : Fin n → K.Carrier) (v : Fin n),
          finProd K.one K.mul n g = K.mul (g v) (finProd K.one K.mul n (fun k => if k = v then K.one else g k)) := by
        intro n; induction n with
        | zero => intro _ v; exact Fin.elim0 v
        | succ n ihn =>
          intro g v; simp only [finProd]
          cases v using Fin.lastCases with
          | last =>
            rw [if_pos rfl, mul_oneK, K.mul_comm]
            congr 1
            have hcongr : ∀ (n' : Nat) (f1 f2 : Fin n' → K.Carrier), (∀ k, f1 k = f2 k) →
                finProd K.one K.mul n' f1 = finProd K.one K.mul n' f2 := by
              intro n'; induction n' with
              | zero => intro _ _ _; rfl
              | succ n' ihn' => intro f1 f2 hf12; simp only [finProd, ihn' _ _ (fun k => hf12 k.castSucc), hf12 (Fin.last n')]
            exact hcongr n _ _ (fun k => by rw [if_neg (fin_castSucc_ne_last k)])
          | cast v' =>
            rw [if_neg (Ne.symm (fin_castSucc_ne_last v'))]
            have hih := ihn (fun k => g k.castSucc) v'
            have hcongr : ∀ (n' : Nat) (f1 f2 : Fin n' → K.Carrier), (∀ k, f1 k = f2 k) →
                finProd K.one K.mul n' f1 = finProd K.one K.mul n' f2 := by
              intro n'; induction n' with
              | zero => intro _ _ _; rfl
              | succ n' ihn' => intro f1 f2 hf12; simp only [finProd, ihn' _ _ (fun k => hf12 k.castSucc), hf12 (Fin.last n')]
            rw [hih, K.mul_assoc]
            congr 1; congr 1
            exact hcongr n _ _ (fun k => by
              by_cases hkv : k = v'
              · rw [if_pos hkv, if_pos (congrArg Fin.castSucc hkv)]
              · rw [if_neg hkv, if_neg (fun h => hkv (Fin.castSucc_inj.mp h))])
      exact hgen m S u
    rw [hsplit f a, hsplit _ b, if_neg (Ne.symm hab), hsplit _ c, if_neg (Ne.symm hbc), if_neg (Ne.symm hac)]
    have hrest : finProd K.one K.mul m (fun k => if k = c then K.one else if k = b then K.one else if k = a then K.one else f k) = K.one := by
      have hgen : ∀ (n : Nat) (g : Fin n → K.Carrier), (∀ k, g k = K.one) → finProd K.one K.mul n g = K.one := by
        intro n; induction n with
        | zero => intro _ _; rfl
        | succ n ihn => intro g hg; simp only [finProd, ihn _ (fun k => hg k.castSucc), hg (Fin.last n), K.one_mul]
      exact hgen m _ (fun k => by
        by_cases hkc : k = c
        · rw [if_pos hkc]
        · rw [if_neg hkc]
          by_cases hkb : k = b
          · rw [if_pos hkb]
          · rw [if_neg hkb]
            by_cases hka : k = a
            · rw [if_pos hka]
            · rw [if_neg hka]; exact hf k hka hkb hkc)
    rw [hrest, mul_oneK]
  rw [hprod 16 _ i j l hij hil hjl (fun k hki hkj hkl => by rw [if_neg hki, if_neg hkj, if_neg hkl]; rfl)]
  rw [if_pos rfl, if_neg hij, if_neg hil, if_neg (Ne.symm hij), if_pos rfl, if_neg hjl,
      if_neg (Ne.symm hil), if_neg (Ne.symm hjl), if_pos rfl]
  simp only [powRing, K.one_mul]

open Classical in
private theorem pauliInv_mdeg_0200 (im : K.Carrier) (him : K.mul im im = K.neg K.one)
    (f : MvPoly K 16) (hf : PauliInv K im f) (hm : IsMHom K 0 2 0 0 f) :
    ∃ c : K.Carrier, f = MvPoly.smul c (inv_vv K) := by
  refine ⟨f.coeff (exp2 4), ?_⟩
  apply MvPoly.ext K; intro e
  have hinv_coeff : (inv_vv K).coeff e =
      K.add (K.add (K.add K.zero (if e = exp2 4 then K.one else K.zero))
                   (if e = exp2 8 then K.one else K.zero))
            (if e = exp2 12 then K.one else K.zero) := by
    unfold inv_vv pX_v
    simp only [finSum, MvPoly.add, MvPoly.zero]
    have h4 : MvPoly.mul (MvPoly.X K 16 (pidx (0 : Fin 3).succ 0)) (MvPoly.X K 16 (pidx (0 : Fin 3).succ 0)) = monPoly K (exp2 4) :=
      X_mul_X_eq_monPoly K 4
    have h8 : MvPoly.mul (MvPoly.X K 16 (pidx (1 : Fin 3).succ 0)) (MvPoly.X K 16 (pidx (1 : Fin 3).succ 0)) = monPoly K (exp2 8) :=
      X_mul_X_eq_monPoly K 8
    have h12 : MvPoly.mul (MvPoly.X K 16 (pidx (2 : Fin 3).succ 0)) (MvPoly.X K 16 (pidx (2 : Fin 3).succ 0)) = monPoly K (exp2 12) :=
      X_mul_X_eq_monPoly K 12
    change K.add (K.add (K.add K.zero ((MvPoly.mul (MvPoly.X K 16 (pidx (0 : Fin 3).succ 0)) (MvPoly.X K 16 (pidx (0 : Fin 3).succ 0))).coeff e))
      ((MvPoly.mul (MvPoly.X K 16 (pidx (1 : Fin 3).succ 0)) (MvPoly.X K 16 (pidx (1 : Fin 3).succ 0))).coeff e))
      ((MvPoly.mul (MvPoly.X K 16 (pidx (2 : Fin 3).succ 0)) (MvPoly.X K 16 (pidx (2 : Fin 3).succ 0))).coeff e) = _
    rw [h4, h8, h12]; rfl
  dsimp only [MvPoly.smul]; rw [hinv_coeff]
  have hperm48 : f.coeff (exp2 8) = f.coeff (exp2 4) := by
    have h := pauliInv_permRow_coeff K im him f hf (exp2 4)
    have heq : (fun i => exp2 4 (permRow i)) = exp2 8 := by
      funext i; match i with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩
      | ⟨8, _⟩ | ⟨9, _⟩ | ⟨10, _⟩ | ⟨11, _⟩ | ⟨12, _⟩ | ⟨13, _⟩ | ⟨14, _⟩ | ⟨15, _⟩ => rfl
      | ⟨_ + 16, hi⟩ => omega
    rw [heq] at h; exact h
  have hperm412 : f.coeff (exp2 12) = f.coeff (exp2 4) := by
    have h := pauliInv_permRow_coeff K im him f hf (exp2 8)
    have heq : (fun i => exp2 8 (permRow i)) = exp2 12 := by
      funext i; match i with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩
      | ⟨8, _⟩ | ⟨9, _⟩ | ⟨10, _⟩ | ⟨11, _⟩ | ⟨12, _⟩ | ⟨13, _⟩ | ⟨14, _⟩ | ⟨15, _⟩ => rfl
      | ⟨_ + 16, hi⟩ => omega
    rw [heq] at h; rw [h, hperm48]
  by_cases he4 : e = exp2 4
  · subst he4
    have h48 : exp2 4 ≠ exp2 8 := fun h => by have := congrFun h 4; simp [exp2] at this
    have h412 : exp2 4 ≠ exp2 12 := fun h => by have := congrFun h 4; simp [exp2] at this
    rw [if_pos rfl, if_neg h48, if_neg h412, K.zero_add, add_zeroK, add_zeroK, mul_oneK]
  · by_cases he8 : e = exp2 8
    · subst he8
      have h812 : exp2 8 ≠ exp2 12 := fun h => by have := congrFun h 8; simp [exp2] at this
      rw [if_neg he4, if_pos rfl, if_neg h812, K.zero_add, K.zero_add, add_zeroK, mul_oneK, hperm48]
    · by_cases he12 : e = exp2 12
      · subst he12
        rw [if_neg he4, if_neg he8, if_pos rfl, K.zero_add, K.zero_add, K.zero_add, mul_oneK, hperm412]
      · rw [if_neg he4, if_neg he8, if_neg he12, K.zero_add, K.zero_add, K.zero_add, mul_zeroK]
        by_cases hdeg : mdeg0 e = 0 ∧ mdeg1 e = 2 ∧ mdeg2 e = 0 ∧ mdeg3 e = 0
        · by_contra hne
          have ⟨hp1, hp2⟩ := (pauliInv_row_col_parity K im him f hf e hne).1
          unfold mdeg0 mdeg1 mdeg2 mdeg3 at hdeg
          change (e 4 + e 5 + e 6 + e 7) % 2 = (e 8 + e 9 + e 10 + e 11) % 2 at hp1
          change (e 8 + e 9 + e 10 + e 11) % 2 = (e 12 + e 13 + e 14 + e 15) % 2 at hp2
          have h0 := hdeg.1; have h1 := hdeg.2.1; have h2 := hdeg.2.2.1; have h3 := hdeg.2.2.2
          have hz : e 5 = 0 ∧ e 6 = 0 ∧ e 7 = 0 ∧ e 9 = 0 ∧ e 10 = 0 ∧ e 11 = 0 ∧ e 13 = 0 ∧ e 14 = 0 ∧ e 15 = 0 := by
            clear hp1 hp2; omega
          rcases hz with ⟨z5, z6, z7, z9, z10, z11, z13, z14, z15⟩
          rw [z5, z6, z7, z9, z10, z11] at hp1
          rw [z9, z10, z11, z13, z14, z15] at hp2
          have hvals : (e 4 = 2 ∧ e 8 = 0 ∧ e 12 = 0) ∨ (e 4 = 0 ∧ e 8 = 2 ∧ e 12 = 0) ∨ (e 4 = 0 ∧ e 8 = 0 ∧ e 12 = 2) := by
            clear h0 h2 h3 z5 z6 z7 z9 z10 z11 z13 z14 z15; omega
          rcases hvals with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
          · apply he4; funext i; match i with
            | ⟨0, _⟩ => change e 0 = 0; omega | ⟨1, _⟩ => change e 1 = 0; omega
            | ⟨2, _⟩ => change e 2 = 0; omega | ⟨3, _⟩ => change e 3 = 0; omega
            | ⟨4, _⟩ => change e 4 = 2; omega | ⟨5, _⟩ => change e 5 = 0; omega
            | ⟨6, _⟩ => change e 6 = 0; omega | ⟨7, _⟩ => change e 7 = 0; omega
            | ⟨8, _⟩ => change e 8 = 0; omega | ⟨9, _⟩ => change e 9 = 0; omega
            | ⟨10, _⟩ => change e 10 = 0; omega | ⟨11, _⟩ => change e 11 = 0; omega
            | ⟨12, _⟩ => change e 12 = 0; omega | ⟨13, _⟩ => change e 13 = 0; omega
            | ⟨14, _⟩ => change e 14 = 0; omega | ⟨15, _⟩ => change e 15 = 0; omega
            | ⟨_ + 16, hi⟩ => omega
          · apply he8; funext i; match i with
            | ⟨0, _⟩ => change e 0 = 0; omega | ⟨1, _⟩ => change e 1 = 0; omega
            | ⟨2, _⟩ => change e 2 = 0; omega | ⟨3, _⟩ => change e 3 = 0; omega
            | ⟨4, _⟩ => change e 4 = 0; omega | ⟨5, _⟩ => change e 5 = 0; omega
            | ⟨6, _⟩ => change e 6 = 0; omega | ⟨7, _⟩ => change e 7 = 0; omega
            | ⟨8, _⟩ => change e 8 = 2; omega | ⟨9, _⟩ => change e 9 = 0; omega
            | ⟨10, _⟩ => change e 10 = 0; omega | ⟨11, _⟩ => change e 11 = 0; omega
            | ⟨12, _⟩ => change e 12 = 0; omega | ⟨13, _⟩ => change e 13 = 0; omega
            | ⟨14, _⟩ => change e 14 = 0; omega | ⟨15, _⟩ => change e 15 = 0; omega
            | ⟨_ + 16, hi⟩ => omega
          · apply he12; funext i; match i with
            | ⟨0, _⟩ => change e 0 = 0; omega | ⟨1, _⟩ => change e 1 = 0; omega
            | ⟨2, _⟩ => change e 2 = 0; omega | ⟨3, _⟩ => change e 3 = 0; omega
            | ⟨4, _⟩ => change e 4 = 0; omega | ⟨5, _⟩ => change e 5 = 0; omega
            | ⟨6, _⟩ => change e 6 = 0; omega | ⟨7, _⟩ => change e 7 = 0; omega
            | ⟨8, _⟩ => change e 8 = 0; omega | ⟨9, _⟩ => change e 9 = 0; omega
            | ⟨10, _⟩ => change e 10 = 0; omega | ⟨11, _⟩ => change e 11 = 0; omega
            | ⟨12, _⟩ => change e 12 = 2; omega | ⟨13, _⟩ => change e 13 = 0; omega
            | ⟨14, _⟩ => change e 14 = 0; omega | ⟨15, _⟩ => change e 15 = 0; omega
            | ⟨_ + 16, hi⟩ => omega
        · exact hm e hdeg

open Classical in
private theorem pauliInv_mdeg_0020 (im : K.Carrier) (him : K.mul im im = K.neg K.one)
    (f : MvPoly K 16) (hf : PauliInv K im f) (hm : IsMHom K 0 0 2 0 f) :
    ∃ c : K.Carrier, f = MvPoly.smul c (inv_ww K) := by
  refine ⟨f.coeff (exp2 1), ?_⟩
  apply MvPoly.ext K; intro e
  have hinv_coeff : (inv_ww K).coeff e =
      K.add (K.add (K.add K.zero (if e = exp2 1 then K.one else K.zero))
                   (if e = exp2 2 then K.one else K.zero))
            (if e = exp2 3 then K.one else K.zero) := by
    unfold inv_ww pX_w
    simp only [finSum, MvPoly.add, MvPoly.zero]
    have h1 : MvPoly.mul (MvPoly.X K 16 (pidx 0 (0 : Fin 3).succ)) (MvPoly.X K 16 (pidx 0 (0 : Fin 3).succ)) = monPoly K (exp2 1) :=
      X_mul_X_eq_monPoly K 1
    have h2 : MvPoly.mul (MvPoly.X K 16 (pidx 0 (1 : Fin 3).succ)) (MvPoly.X K 16 (pidx 0 (1 : Fin 3).succ)) = monPoly K (exp2 2) :=
      X_mul_X_eq_monPoly K 2
    have h3 : MvPoly.mul (MvPoly.X K 16 (pidx 0 (2 : Fin 3).succ)) (MvPoly.X K 16 (pidx 0 (2 : Fin 3).succ)) = monPoly K (exp2 3) :=
      X_mul_X_eq_monPoly K 3
    change K.add (K.add (K.add K.zero ((MvPoly.mul (MvPoly.X K 16 (pidx 0 (0 : Fin 3).succ)) (MvPoly.X K 16 (pidx 0 (0 : Fin 3).succ))).coeff e))
      ((MvPoly.mul (MvPoly.X K 16 (pidx 0 (1 : Fin 3).succ)) (MvPoly.X K 16 (pidx 0 (1 : Fin 3).succ))).coeff e))
      ((MvPoly.mul (MvPoly.X K 16 (pidx 0 (2 : Fin 3).succ)) (MvPoly.X K 16 (pidx 0 (2 : Fin 3).succ))).coeff e) = _
    rw [h1, h2, h3]; rfl
  dsimp only [MvPoly.smul]; rw [hinv_coeff]
  have hperm12 : f.coeff (exp2 2) = f.coeff (exp2 1) := by
    have h := pauliInv_permCol_coeff K im him f hf (exp2 1)
    have heq : (fun i => exp2 1 (permCol i)) = exp2 2 := by
      funext i; match i with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩
      | ⟨8, _⟩ | ⟨9, _⟩ | ⟨10, _⟩ | ⟨11, _⟩ | ⟨12, _⟩ | ⟨13, _⟩ | ⟨14, _⟩ | ⟨15, _⟩ => rfl
      | ⟨_ + 16, hi⟩ => omega
    rw [heq] at h; exact h
  have hperm13 : f.coeff (exp2 3) = f.coeff (exp2 1) := by
    have h := pauliInv_permCol_coeff K im him f hf (exp2 2)
    have heq : (fun i => exp2 2 (permCol i)) = exp2 3 := by
      funext i; match i with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩
      | ⟨8, _⟩ | ⟨9, _⟩ | ⟨10, _⟩ | ⟨11, _⟩ | ⟨12, _⟩ | ⟨13, _⟩ | ⟨14, _⟩ | ⟨15, _⟩ => rfl
      | ⟨_ + 16, hi⟩ => omega
    rw [heq] at h; rw [h, hperm12]
  by_cases he1 : e = exp2 1
  · subst he1
    have h12 : exp2 1 ≠ exp2 2 := fun h => by have := congrFun h 1; simp [exp2] at this
    have h13 : exp2 1 ≠ exp2 3 := fun h => by have := congrFun h 1; simp [exp2] at this
    rw [if_pos rfl, if_neg h12, if_neg h13, K.zero_add, add_zeroK, add_zeroK, mul_oneK]
  · by_cases he2 : e = exp2 2
    · subst he2
      have h23 : exp2 2 ≠ exp2 3 := fun h => by have := congrFun h 2; simp [exp2] at this
      rw [if_neg he1, if_pos rfl, if_neg h23, K.zero_add, K.zero_add, add_zeroK, mul_oneK, hperm12]
    · by_cases he3 : e = exp2 3
      · subst he3
        rw [if_neg he1, if_neg he2, if_pos rfl, K.zero_add, K.zero_add, K.zero_add, mul_oneK, hperm13]
      · rw [if_neg he1, if_neg he2, if_neg he3, K.zero_add, K.zero_add, K.zero_add, mul_zeroK]
        by_cases hdeg : mdeg0 e = 0 ∧ mdeg1 e = 0 ∧ mdeg2 e = 2 ∧ mdeg3 e = 0
        · by_contra hne
          have ⟨hp1, hp2⟩ := (pauliInv_row_col_parity K im him f hf e hne).2
          unfold mdeg0 mdeg1 mdeg2 mdeg3 at hdeg
          change (e 1 + e 5 + e 9 + e 13) % 2 = (e 2 + e 6 + e 10 + e 14) % 2 at hp1
          change (e 2 + e 6 + e 10 + e 14) % 2 = (e 3 + e 7 + e 11 + e 15) % 2 at hp2
          have h0 := hdeg.1; have h1 := hdeg.2.1; have h2 := hdeg.2.2.1; have h3 := hdeg.2.2.2
          have hz : e 5 = 0 ∧ e 6 = 0 ∧ e 7 = 0 ∧ e 9 = 0 ∧ e 10 = 0 ∧ e 11 = 0 ∧ e 13 = 0 ∧ e 14 = 0 ∧ e 15 = 0 := by
            clear hp1 hp2; omega
          rcases hz with ⟨z5, z6, z7, z9, z10, z11, z13, z14, z15⟩
          rw [z5, z9, z13, z6, z10, z14] at hp1
          rw [z6, z10, z14, z7, z11, z15] at hp2
          have hvals : (e 1 = 2 ∧ e 2 = 0 ∧ e 3 = 0) ∨ (e 1 = 0 ∧ e 2 = 2 ∧ e 3 = 0) ∨ (e 1 = 0 ∧ e 2 = 0 ∧ e 3 = 2) := by
            clear h0 h1 h3 z5 z6 z7 z9 z10 z11 z13 z14 z15; omega
          rcases hvals with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
          · apply he1; funext i; match i with
            | ⟨0, _⟩ => change e 0 = 0; omega | ⟨1, _⟩ => change e 1 = 2; omega
            | ⟨2, _⟩ => change e 2 = 0; omega | ⟨3, _⟩ => change e 3 = 0; omega
            | ⟨4, _⟩ => change e 4 = 0; omega | ⟨5, _⟩ => change e 5 = 0; omega
            | ⟨6, _⟩ => change e 6 = 0; omega | ⟨7, _⟩ => change e 7 = 0; omega
            | ⟨8, _⟩ => change e 8 = 0; omega | ⟨9, _⟩ => change e 9 = 0; omega
            | ⟨10, _⟩ => change e 10 = 0; omega | ⟨11, _⟩ => change e 11 = 0; omega
            | ⟨12, _⟩ => change e 12 = 0; omega | ⟨13, _⟩ => change e 13 = 0; omega
            | ⟨14, _⟩ => change e 14 = 0; omega | ⟨15, _⟩ => change e 15 = 0; omega
            | ⟨_ + 16, hi⟩ => omega
          · apply he2; funext i; match i with
            | ⟨0, _⟩ => change e 0 = 0; omega | ⟨1, _⟩ => change e 1 = 0; omega
            | ⟨2, _⟩ => change e 2 = 2; omega | ⟨3, _⟩ => change e 3 = 0; omega
            | ⟨4, _⟩ => change e 4 = 0; omega | ⟨5, _⟩ => change e 5 = 0; omega
            | ⟨6, _⟩ => change e 6 = 0; omega | ⟨7, _⟩ => change e 7 = 0; omega
            | ⟨8, _⟩ => change e 8 = 0; omega | ⟨9, _⟩ => change e 9 = 0; omega
            | ⟨10, _⟩ => change e 10 = 0; omega | ⟨11, _⟩ => change e 11 = 0; omega
            | ⟨12, _⟩ => change e 12 = 0; omega | ⟨13, _⟩ => change e 13 = 0; omega
            | ⟨14, _⟩ => change e 14 = 0; omega | ⟨15, _⟩ => change e 15 = 0; omega
            | ⟨_ + 16, hi⟩ => omega
          · apply he3; funext i; match i with
            | ⟨0, _⟩ => change e 0 = 0; omega | ⟨1, _⟩ => change e 1 = 0; omega
            | ⟨2, _⟩ => change e 2 = 0; omega | ⟨3, _⟩ => change e 3 = 2; omega
            | ⟨4, _⟩ => change e 4 = 0; omega | ⟨5, _⟩ => change e 5 = 0; omega
            | ⟨6, _⟩ => change e 6 = 0; omega | ⟨7, _⟩ => change e 7 = 0; omega
            | ⟨8, _⟩ => change e 8 = 0; omega | ⟨9, _⟩ => change e 9 = 0; omega
            | ⟨10, _⟩ => change e 10 = 0; omega | ⟨11, _⟩ => change e 11 = 0; omega
            | ⟨12, _⟩ => change e 12 = 0; omega | ⟨13, _⟩ => change e 13 = 0; omega
            | ⟨14, _⟩ => change e 14 = 0; omega | ⟨15, _⟩ => change e 15 = 0; omega
            | ⟨_ + 16, hi⟩ => omega
        · exact hm e hdeg

private theorem nat_parity_3way_eq2 (a b c : Nat) (hs : a + b + c = 2)
    (h1 : a % 2 = b % 2) (h2 : b % 2 = c % 2) :
    (a = 2 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 2 ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 2) := by
  omega

private theorem nat_grid_0111 (a b c d : Nat) (h1 : a + b + c = 1) (h2 : a + d = 1) (h3 : b = 0) (h4 : c = 0) : a = 1 := by
  omega

private theorem nat_parity_6way_eq1 (v0 v1 v2 r0 r1 r2 : Nat)
    (hv : v0 + v1 + v2 = 1) (hr : r0 + r1 + r2 = 1)
    (h1 : (v0 + r0) % 2 = (v1 + r1) % 2) (h2 : (v1 + r1) % 2 = (v2 + r2) % 2) :
    (v0 = 1 ∧ r0 = 1 ∧ r1 = 0 ∧ r2 = 0) ∨
    (v1 = 1 ∧ r0 = 0 ∧ r1 = 1 ∧ r2 = 0) ∨
    (v2 = 1 ∧ r0 = 0 ∧ r1 = 0 ∧ r2 = 1) := by
  omega

open Classical in
private theorem pauliInv_mdeg_0002 (im : K.Carrier) (him : K.mul im im = K.neg K.one)
    (f : MvPoly K 16) (hf : PauliInv K im f) (hm : IsMHom K 0 0 0 2 f) :
    ∃ c : K.Carrier, f = MvPoly.smul c (inv_trMM K) := by
  refine ⟨f.coeff (exp2 5), ?_⟩
  have htr_coeff : ∀ e : Fin 16 → Nat, (inv_trMM K).coeff e =
      finSum K.zero K.add 3 (fun a => finSum K.zero K.add 3 (fun b =>
        if e = exp2 (pidx a.succ b.succ) then K.one else K.zero)) := by
    intro e; unfold inv_trMM pX_M
    simp only [coeff_finSum_poly]
    apply finSum_congr K; intro a; apply finSum_congr K; intro b
    rw [X_mul_X_eq_monPoly K (pidx a.succ b.succ)]; rfl
  -- Transitivity of `permRow` and `permCol` on `{5,6,7,9,10,11,13,14,15}`
  have hrow_step : ∀ (u v : Fin 16), (fun i => exp2 u (permRow i)) = exp2 v → f.coeff (exp2 v) = f.coeff (exp2 u) := by
    intro u v heq; have h := pauliInv_permRow_coeff K im him f hf (exp2 u); rwa [heq] at h
  have hcol_step : ∀ (u v : Fin 16), (fun i => exp2 u (permCol i)) = exp2 v → f.coeff (exp2 v) = f.coeff (exp2 u) := by
    intro u v heq; have h := pauliInv_permCol_coeff K im him f hf (exp2 u); rwa [heq] at h
  have h56 : f.coeff (exp2 6) = f.coeff (exp2 5) := hcol_step 5 6 (funext fun i => by
    match i with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ | ⟨8,_⟩ | ⟨9,_⟩ | ⟨10,_⟩ | ⟨11,_⟩ | ⟨12,_⟩ | ⟨13,_⟩ | ⟨14,_⟩ | ⟨15,_⟩ => rfl | ⟨_+16,hi⟩ => omega)
  have h57 : f.coeff (exp2 7) = f.coeff (exp2 5) := by
    rw [← h56]; exact hcol_step 6 7 (funext fun i => by
      match i with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ | ⟨8,_⟩ | ⟨9,_⟩ | ⟨10,_⟩ | ⟨11,_⟩ | ⟨12,_⟩ | ⟨13,_⟩ | ⟨14,_⟩ | ⟨15,_⟩ => rfl | ⟨_+16,hi⟩ => omega)
  have h59 : f.coeff (exp2 9) = f.coeff (exp2 5) := hrow_step 5 9 (funext fun i => by
    match i with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ | ⟨8,_⟩ | ⟨9,_⟩ | ⟨10,_⟩ | ⟨11,_⟩ | ⟨12,_⟩ | ⟨13,_⟩ | ⟨14,_⟩ | ⟨15,_⟩ => rfl | ⟨_+16,hi⟩ => omega)
  have h510 : f.coeff (exp2 10) = f.coeff (exp2 5) := by
    rw [← h59]; exact hcol_step 9 10 (funext fun i => by
      match i with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ | ⟨8,_⟩ | ⟨9,_⟩ | ⟨10,_⟩ | ⟨11,_⟩ | ⟨12,_⟩ | ⟨13,_⟩ | ⟨14,_⟩ | ⟨15,_⟩ => rfl | ⟨_+16,hi⟩ => omega)
  have h511 : f.coeff (exp2 11) = f.coeff (exp2 5) := by
    rw [← h510]; exact hcol_step 10 11 (funext fun i => by
      match i with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ | ⟨8,_⟩ | ⟨9,_⟩ | ⟨10,_⟩ | ⟨11,_⟩ | ⟨12,_⟩ | ⟨13,_⟩ | ⟨14,_⟩ | ⟨15,_⟩ => rfl | ⟨_+16,hi⟩ => omega)
  have h513 : f.coeff (exp2 13) = f.coeff (exp2 5) := by
    rw [← h59]; exact hrow_step 9 13 (funext fun i => by
      match i with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ | ⟨8,_⟩ | ⟨9,_⟩ | ⟨10,_⟩ | ⟨11,_⟩ | ⟨12,_⟩ | ⟨13,_⟩ | ⟨14,_⟩ | ⟨15,_⟩ => rfl | ⟨_+16,hi⟩ => omega)
  have h514 : f.coeff (exp2 14) = f.coeff (exp2 5) := by
    rw [← h513]; exact hcol_step 13 14 (funext fun i => by
      match i with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ | ⟨8,_⟩ | ⟨9,_⟩ | ⟨10,_⟩ | ⟨11,_⟩ | ⟨12,_⟩ | ⟨13,_⟩ | ⟨14,_⟩ | ⟨15,_⟩ => rfl | ⟨_+16,hi⟩ => omega)
  have h515 : f.coeff (exp2 15) = f.coeff (exp2 5) := by
    rw [← h514]; exact hcol_step 14 15 (funext fun i => by
      match i with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ | ⟨8,_⟩ | ⟨9,_⟩ | ⟨10,_⟩ | ⟨11,_⟩ | ⟨12,_⟩ | ⟨13,_⟩ | ⟨14,_⟩ | ⟨15,_⟩ => rfl | ⟨_+16,hi⟩ => omega)
  have hall : ∀ a b : Fin 3, f.coeff (exp2 (pidx a.succ b.succ)) = f.coeff (exp2 5) := by
    intro a b; match a, b with
    | ⟨0,_⟩, ⟨0,_⟩ => rfl | ⟨0,_⟩, ⟨1,_⟩ => exact h56 | ⟨0,_⟩, ⟨2,_⟩ => exact h57
    | ⟨1,_⟩, ⟨0,_⟩ => exact h59 | ⟨1,_⟩, ⟨1,_⟩ => exact h510 | ⟨1,_⟩, ⟨2,_⟩ => exact h511
    | ⟨2,_⟩, ⟨0,_⟩ => exact h513 | ⟨2,_⟩, ⟨1,_⟩ => exact h514 | ⟨2,_⟩, ⟨2,_⟩ => exact h515
  apply MvPoly.ext K; intro e; dsimp only [MvPoly.smul]; rw [htr_coeff e]
  by_cases hex : ∃ a b : Fin 3, e = exp2 (pidx a.succ b.succ)
  · rcases hex with ⟨a0, b0, rfl⟩
    rw [finSum_single K a0 _ (fun a ha => finSum_zero K 3 _ (fun b => by
      rw [if_neg (fun h => ha (by
        have h1 := congrFun h (pidx a0.succ b0.succ)
        dsimp only [exp2] at h1; rw [if_pos rfl] at h1
        by_cases heq : pidx a0.succ b0.succ = pidx a.succ b.succ
        · have hc1 := (pidx_coords a0.succ b0.succ).1; have hc2 := (pidx_coords a.succ b.succ).1
          rw [heq] at hc1; dsimp only [Fin.succ] at hc1 hc2; exact Fin.ext (by omega)
        · rw [if_neg heq] at h1; omega))]))]
    rw [finSum_single K b0 _ (fun b hb => by
      rw [if_neg (fun h => hb (by
        have h1 := congrFun h (pidx a0.succ b0.succ)
        dsimp only [exp2] at h1; rw [if_pos rfl] at h1
        by_cases heq : pidx a0.succ b0.succ = pidx a0.succ b.succ
        · have hc1 := (pidx_coords a0.succ b0.succ).2; have hc2 := (pidx_coords a0.succ b.succ).2
          rw [heq] at hc1; dsimp only [Fin.succ] at hc1 hc2; exact Fin.ext (by omega)
        · rw [if_neg heq] at h1; omega))])]
    rw [if_pos rfl, mul_oneK, hall a0 b0]
  · rw [finSum_zero K 3 _ (fun a => finSum_zero K 3 _ (fun b => by
      rw [if_neg (fun h => hex ⟨a, b, h⟩)])), mul_zeroK]
    by_cases hdeg : mdeg0 e = 0 ∧ mdeg1 e = 0 ∧ mdeg2 e = 0 ∧ mdeg3 e = 2
    · by_contra hne
      have ⟨⟨hr1, hr2⟩, ⟨hc1, hc2⟩⟩ := pauliInv_row_col_parity K im him f hf e hne
      unfold mdeg0 mdeg1 mdeg2 mdeg3 at hdeg
      change (e 4 + e 5 + e 6 + e 7) % 2 = (e 8 + e 9 + e 10 + e 11) % 2 at hr1
      change (e 8 + e 9 + e 10 + e 11) % 2 = (e 12 + e 13 + e 14 + e 15) % 2 at hr2
      change (e 1 + e 5 + e 9 + e 13) % 2 = (e 2 + e 6 + e 10 + e 14) % 2 at hc1
      change (e 2 + e 6 + e 10 + e 14) % 2 = (e 3 + e 7 + e 11 + e 15) % 2 at hc2
      have h0 := hdeg.1; have h1 := hdeg.2.1; have h2 := hdeg.2.2.1; have h3 := hdeg.2.2.2
      have htot : e 0 + e 1 + e 2 + e 3 + e 4 + e 5 + e 6 + e 7 + e 8 + e 9 + e 10 + e 11 + e 12 + e 13 + e 14 + e 15 = 2 := by omega
      have hmk : ∀ (k : Fin 16), e k = 2 → e = exp2 k := by
        intro k hk; funext i; dsimp only [exp2]
        by_cases hi : i = k
        · subst hi; rw [if_pos rfl]; exact hk
        · rw [if_neg hi]
          have hpair : e i + e k ≤ e 0 + e 1 + e 2 + e 3 + e 4 + e 5 + e 6 + e 7 + e 8 + e 9 + e 10 + e 11 + e 12 + e 13 + e 14 + e 15 := by
            have hle_sum : ∀ (m : Nat) (u : Fin m → Nat) (a b : Fin m), a ≠ b → u a + u b ≤ finSum 0 (· + ·) m u := by
              intro m; induction m with
              | zero => intro _ a; exact Fin.elim0 a
              | succ m ihm =>
                intro u a b hab; simp only [finSum]
                have hsingle : ∀ (n : Nat) (v : Fin n → Nat) (j : Fin n), v j ≤ finSum 0 (· + ·) n v := by
                  intro n; induction n with
                  | zero => intro _ j; exact Fin.elim0 j
                  | succ n ihn =>
                    intro v j; simp only [finSum]
                    cases j using Fin.lastCases with
                    | last => omega
                    | cast j' => have := ihn (fun t => v t.castSucc) j'; omega
                cases a using Fin.lastCases with
                | last =>
                  cases b using Fin.lastCases with
                  | last => exact absurd rfl hab
                  | cast b' => have := hsingle m (fun t => u t.castSucc) b'; omega
                | cast a' =>
                  cases b using Fin.lastCases with
                  | last => have := hsingle m (fun t => u t.castSucc) a'; omega
                  | cast b' => have := ihm (fun t => u t.castSucc) a' b' (fun h => hab (congrArg Fin.castSucc h)); omega
            have := hle_sum 16 e i k hi
            have h16 : finSum 0 (· + ·) 16 e = e 0 + e 1 + e 2 + e 3 + e 4 + e 5 + e 6 + e 7 + e 8 + e 9 + e 10 + e 11 + e 12 + e 13 + e 14 + e 15 := by
              change 0 + e 0 + e 1 + e 2 + e 3 + e 4 + e 5 + e 6 + e 7 + e 8 + e 9 + e 10 + e 11 + e 12 + e 13 + e 14 + e 15 = _; omega
            omega
          omega
      have hrows : (e 5 + e 6 + e 7 = 2 ∧ e 9 + e 10 + e 11 = 0 ∧ e 13 + e 14 + e 15 = 0) ∨
          (e 5 + e 6 + e 7 = 0 ∧ e 9 + e 10 + e 11 = 2 ∧ e 13 + e 14 + e 15 = 0) ∨
          (e 5 + e 6 + e 7 = 0 ∧ e 9 + e 10 + e 11 = 0 ∧ e 13 + e 14 + e 15 = 2) := by
        have hv : e 4 = 0 ∧ e 8 = 0 ∧ e 12 = 0 := by clear hr1 hr2 hc1 hc2; omega
        rw [hv.1, hv.2.1, Nat.zero_add, Nat.zero_add] at hr1
        rw [hv.2.1, hv.2.2, Nat.zero_add, Nat.zero_add] at hr2
        exact nat_parity_3way_eq2 _ _ _ (by clear hr1 hr2 hc1 hc2; omega) hr1 hr2
      have hcols : (e 5 + e 9 + e 13 = 2 ∧ e 6 + e 10 + e 14 = 0 ∧ e 7 + e 11 + e 15 = 0) ∨
          (e 5 + e 9 + e 13 = 0 ∧ e 6 + e 10 + e 14 = 2 ∧ e 7 + e 11 + e 15 = 0) ∨
          (e 5 + e 9 + e 13 = 0 ∧ e 6 + e 10 + e 14 = 0 ∧ e 7 + e 11 + e 15 = 2) := by
        have hw : e 1 = 0 ∧ e 2 = 0 ∧ e 3 = 0 := by clear hr1 hr2 hc1 hc2 hrows; omega
        rw [hw.1, hw.2.1, Nat.zero_add, Nat.zero_add] at hc1
        rw [hw.2.1, hw.2.2, Nat.zero_add, Nat.zero_add] at hc2
        exact nat_parity_3way_eq2 _ _ _ (by clear hr1 hr2 hc1 hc2 hrows; omega) hc1 hc2
      have hcases : e 5 = 2 ∨ e 6 = 2 ∨ e 7 = 2 ∨ e 9 = 2 ∨ e 10 = 2 ∨ e 11 = 2 ∨ e 13 = 2 ∨ e 14 = 2 ∨ e 15 = 2 := by
        clear hr1 hr2 hc1 hc2 h0 h1 h2 h3
        rcases hrows with ⟨ra, rb, rc⟩ | ⟨ra, rb, rc⟩ | ⟨ra, rb, rc⟩ <;>
        rcases hcols with ⟨ca, cb, cc⟩ | ⟨ca, cb, cc⟩ | ⟨ca, cb, cc⟩ <;> omega
      rcases hcases with h | h | h | h | h | h | h | h | h
      · exact hex ⟨0, 0, hmk 5 h⟩
      · exact hex ⟨0, 1, hmk 6 h⟩
      · exact hex ⟨0, 2, hmk 7 h⟩
      · exact hex ⟨1, 0, hmk 9 h⟩
      · exact hex ⟨1, 1, hmk 10 h⟩
      · exact hex ⟨1, 2, hmk 11 h⟩
      · exact hex ⟨2, 0, hmk 13 h⟩
      · exact hex ⟨2, 1, hmk 14 h⟩
      · exact hex ⟨2, 2, hmk 15 h⟩
    · exact hm e hdeg

open Classical in
private theorem pauliInv_mdeg_0111 (im : K.Carrier) (him : K.mul im im = K.neg K.one)
    (f : MvPoly K 16) (hf : PauliInv K im f) (hm : IsMHom K 0 1 1 1 f) :
    ∃ c : K.Carrier, f = MvPoly.smul c (inv_vMw K) := by
  let e3 : Fin 3 → Fin 3 → Fin 16 → Nat := fun a b =>
    exp3 (pidx a.succ 0) (pidx a.succ b.succ) (pidx 0 b.succ)
  refine ⟨f.coeff (e3 0 0), ?_⟩
  have hvMw_coeff : ∀ e : Fin 16 → Nat, (inv_vMw K).coeff e =
      finSum K.zero K.add 3 (fun a => finSum K.zero K.add 3 (fun b =>
        if e = e3 a b then K.one else K.zero)) := by
    intro e; unfold inv_vMw pX_v pX_w pX_M
    simp only [coeff_finSum_poly]
    apply finSum_congr K; intro a; apply finSum_congr K; intro b
    have h1 : pidx a.succ 0 ≠ pidx a.succ b.succ := fun h => by
      have hc := (pidx_coords a.succ 0).2; rw [h, (pidx_coords a.succ b.succ).2] at hc; dsimp only [Fin.succ] at hc; omega
    have h2 : pidx a.succ 0 ≠ pidx 0 b.succ := fun h => by
      have hc := (pidx_coords a.succ 0).1; rw [h, (pidx_coords 0 b.succ).1] at hc; dsimp only [Fin.succ] at hc; omega
    have h3 : pidx a.succ b.succ ≠ pidx 0 b.succ := fun h => by
      have hc := (pidx_coords a.succ b.succ).1; rw [h, (pidx_coords 0 b.succ).1] at hc; dsimp only [Fin.succ] at hc; omega
    rw [X_mul_X_mul_X_eq_monPoly K _ _ _ h1 h2 h3]; rfl
  have hrow_step : ∀ (a1 b1 a2 b2 : Fin 3), (fun i => e3 a1 b1 (permRow i)) = e3 a2 b2 → f.coeff (e3 a2 b2) = f.coeff (e3 a1 b1) := by
    intro a1 b1 a2 b2 heq; have h := pauliInv_permRow_coeff K im him f hf (e3 a1 b1); rwa [heq] at h
  have hcol_step : ∀ (a1 b1 a2 b2 : Fin 3), (fun i => e3 a1 b1 (permCol i)) = e3 a2 b2 → f.coeff (e3 a2 b2) = f.coeff (e3 a1 b1) := by
    intro a1 b1 a2 b2 heq; have h := pauliInv_permCol_coeff K im him f hf (e3 a1 b1); rwa [heq] at h
  have h01 : f.coeff (e3 0 1) = f.coeff (e3 0 0) := hcol_step 0 0 0 1 (funext fun i => by
    match i with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ | ⟨8,_⟩ | ⟨9,_⟩ | ⟨10,_⟩ | ⟨11,_⟩ | ⟨12,_⟩ | ⟨13,_⟩ | ⟨14,_⟩ | ⟨15,_⟩ => rfl | ⟨_+16,hi⟩ => omega)
  have h02 : f.coeff (e3 0 2) = f.coeff (e3 0 0) := by
    rw [← h01]; exact hcol_step 0 1 0 2 (funext fun i => by
      match i with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ | ⟨8,_⟩ | ⟨9,_⟩ | ⟨10,_⟩ | ⟨11,_⟩ | ⟨12,_⟩ | ⟨13,_⟩ | ⟨14,_⟩ | ⟨15,_⟩ => rfl | ⟨_+16,hi⟩ => omega)
  have h10 : f.coeff (e3 1 0) = f.coeff (e3 0 0) := hrow_step 0 0 1 0 (funext fun i => by
    match i with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ | ⟨8,_⟩ | ⟨9,_⟩ | ⟨10,_⟩ | ⟨11,_⟩ | ⟨12,_⟩ | ⟨13,_⟩ | ⟨14,_⟩ | ⟨15,_⟩ => rfl | ⟨_+16,hi⟩ => omega)
  have h11 : f.coeff (e3 1 1) = f.coeff (e3 0 0) := by
    rw [← h10]; exact hcol_step 1 0 1 1 (funext fun i => by
      match i with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ | ⟨8,_⟩ | ⟨9,_⟩ | ⟨10,_⟩ | ⟨11,_⟩ | ⟨12,_⟩ | ⟨13,_⟩ | ⟨14,_⟩ | ⟨15,_⟩ => rfl | ⟨_+16,hi⟩ => omega)
  have h12 : f.coeff (e3 1 2) = f.coeff (e3 0 0) := by
    rw [← h11]; exact hcol_step 1 1 1 2 (funext fun i => by
      match i with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ | ⟨8,_⟩ | ⟨9,_⟩ | ⟨10,_⟩ | ⟨11,_⟩ | ⟨12,_⟩ | ⟨13,_⟩ | ⟨14,_⟩ | ⟨15,_⟩ => rfl | ⟨_+16,hi⟩ => omega)
  have h20 : f.coeff (e3 2 0) = f.coeff (e3 0 0) := by
    rw [← h10]; exact hrow_step 1 0 2 0 (funext fun i => by
      match i with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ | ⟨8,_⟩ | ⟨9,_⟩ | ⟨10,_⟩ | ⟨11,_⟩ | ⟨12,_⟩ | ⟨13,_⟩ | ⟨14,_⟩ | ⟨15,_⟩ => rfl | ⟨_+16,hi⟩ => omega)
  have h21 : f.coeff (e3 2 1) = f.coeff (e3 0 0) := by
    rw [← h20]; exact hcol_step 2 0 2 1 (funext fun i => by
      match i with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ | ⟨8,_⟩ | ⟨9,_⟩ | ⟨10,_⟩ | ⟨11,_⟩ | ⟨12,_⟩ | ⟨13,_⟩ | ⟨14,_⟩ | ⟨15,_⟩ => rfl | ⟨_+16,hi⟩ => omega)
  have h22 : f.coeff (e3 2 2) = f.coeff (e3 0 0) := by
    rw [← h21]; exact hcol_step 2 1 2 2 (funext fun i => by
      match i with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ | ⟨8,_⟩ | ⟨9,_⟩ | ⟨10,_⟩ | ⟨11,_⟩ | ⟨12,_⟩ | ⟨13,_⟩ | ⟨14,_⟩ | ⟨15,_⟩ => rfl | ⟨_+16,hi⟩ => omega)
  have hall : ∀ a b : Fin 3, f.coeff (e3 a b) = f.coeff (e3 0 0) := by
    intro a b; match a, b with
    | ⟨0,_⟩, ⟨0,_⟩ => rfl | ⟨0,_⟩, ⟨1,_⟩ => exact h01 | ⟨0,_⟩, ⟨2,_⟩ => exact h02
    | ⟨1,_⟩, ⟨0,_⟩ => exact h10 | ⟨1,_⟩, ⟨1,_⟩ => exact h11 | ⟨1,_⟩, ⟨2,_⟩ => exact h12
    | ⟨2,_⟩, ⟨0,_⟩ => exact h20 | ⟨2,_⟩, ⟨1,_⟩ => exact h21 | ⟨2,_⟩, ⟨2,_⟩ => exact h22
  apply MvPoly.ext K; intro e; dsimp only [MvPoly.smul]; rw [hvMw_coeff e]
  by_cases hex : ∃ a b : Fin 3, e = e3 a b
  · rcases hex with ⟨a0, b0, rfl⟩
    rw [finSum_single K a0 _ (fun a ha => finSum_zero K 3 _ (fun b => by
      rw [if_neg (fun h => ha (by
        have h1 := congrFun h (pidx a0.succ 0)
        dsimp only [e3, exp3] at h1
        have hne1 : pidx a0.succ 0 ≠ pidx a.succ 0 := fun heq => ha (by
          have hc1 := (pidx_coords a0.succ 0).1; rw [heq, (pidx_coords a.succ 0).1] at hc1; dsimp only [Fin.succ] at hc1; exact Fin.ext (by omega))
        have hne2 : pidx a0.succ 0 ≠ pidx a.succ b.succ := fun heq => by
          have hc1 := (pidx_coords a0.succ 0).2; rw [heq, (pidx_coords a.succ b.succ).2] at hc1; dsimp only [Fin.succ] at hc1; omega
        have hne3 : pidx a0.succ 0 ≠ pidx 0 b.succ := fun heq => by
          have hc1 := (pidx_coords a0.succ 0).1; rw [heq, (pidx_coords 0 b.succ).1] at hc1; dsimp only [Fin.succ] at hc1; omega
        rw [if_pos rfl, if_neg hne1, if_neg hne2, if_neg hne3] at h1; omega))]))]
    rw [finSum_single K b0 _ (fun b hb => by
      rw [if_neg (fun h => hb (by
        have h1 := congrFun h (pidx 0 b0.succ)
        dsimp only [e3, exp3] at h1
        have hne1 : pidx 0 b0.succ ≠ pidx a0.succ 0 := fun heq => by
          have hc1 := (pidx_coords 0 b0.succ).1; rw [heq, (pidx_coords a0.succ 0).1] at hc1; dsimp only [Fin.succ] at hc1; omega
        have hne2 : pidx 0 b0.succ ≠ pidx a0.succ b.succ := fun heq => by
          have hc1 := (pidx_coords 0 b0.succ).1; rw [heq, (pidx_coords a0.succ b.succ).1] at hc1; dsimp only [Fin.succ] at hc1; omega
        have hne3 : pidx 0 b0.succ ≠ pidx 0 b.succ := fun heq => hb (by
          have hc1 := (pidx_coords 0 b0.succ).2; rw [heq, (pidx_coords 0 b.succ).2] at hc1; dsimp only [Fin.succ] at hc1; exact Fin.ext (by omega))
        rw [if_pos rfl, if_neg hne1, if_neg hne2, if_neg hne3] at h1; omega))])]
    rw [if_pos rfl, mul_oneK, hall a0 b0]
  · rw [finSum_zero K 3 _ (fun a => finSum_zero K 3 _ (fun b => by
      rw [if_neg (fun h => hex ⟨a, b, h⟩)])), mul_zeroK]
    by_cases hdeg : mdeg0 e = 0 ∧ mdeg1 e = 1 ∧ mdeg2 e = 1 ∧ mdeg3 e = 1
    · by_contra hne
      have ⟨⟨hr1, hr2⟩, ⟨hc1, hc2⟩⟩ := pauliInv_row_col_parity K im him f hf e hne
      unfold mdeg0 mdeg1 mdeg2 mdeg3 at hdeg
      change (e 4 + e 5 + e 6 + e 7) % 2 = (e 8 + e 9 + e 10 + e 11) % 2 at hr1
      change (e 8 + e 9 + e 10 + e 11) % 2 = (e 12 + e 13 + e 14 + e 15) % 2 at hr2
      change (e 1 + e 5 + e 9 + e 13) % 2 = (e 2 + e 6 + e 10 + e 14) % 2 at hc1
      change (e 2 + e 6 + e 10 + e 14) % 2 = (e 3 + e 7 + e 11 + e 15) % 2 at hc2
      have h0 := hdeg.1; have h1 := hdeg.2.1; have h2 := hdeg.2.2.1; have h3 := hdeg.2.2.2
      have hmk : ∀ (a b : Fin 3),
          e (pidx a.succ 0) = 1 → e (pidx 0 b.succ) = 1 → e (pidx a.succ b.succ) = 1 → e = e3 a b := by
        intro a b hva hwb hmab
        have hne1 : pidx a.succ 0 ≠ pidx a.succ b.succ := fun h => by
          have hc := (pidx_coords a.succ 0).2; rw [h, (pidx_coords a.succ b.succ).2] at hc; dsimp only [Fin.succ] at hc; omega
        have hne2 : pidx a.succ 0 ≠ pidx 0 b.succ := fun h => by
          have hc := (pidx_coords a.succ 0).1; rw [h, (pidx_coords 0 b.succ).1] at hc; dsimp only [Fin.succ] at hc; omega
        have hne3 : pidx a.succ b.succ ≠ pidx 0 b.succ := fun h => by
          have hc := (pidx_coords a.succ b.succ).1; rw [h, (pidx_coords 0 b.succ).1] at hc; dsimp only [Fin.succ] at hc; omega
        funext i; dsimp only [e3, exp3]
        by_cases hi1 : i = pidx a.succ 0
        · subst hi1; rw [if_pos rfl, if_neg hne1, if_neg hne2]; exact hva
        · by_cases hi2 : i = pidx a.succ b.succ
          · subst hi2; rw [if_neg hi1, if_pos rfl, if_neg hne3]; exact hmab
          · by_cases hi3 : i = pidx 0 b.succ
            · subst hi3; rw [if_neg hi1, if_neg hi2, if_pos rfl]; exact hwb
            · rw [if_neg hi1, if_neg hi2, if_neg hi3]
              have h4sum : ∀ (m : Nat) (u : Fin m → Nat) (p1 p2 p3 p4 : Fin m),
                  p1 ≠ p2 → p1 ≠ p3 → p1 ≠ p4 → p2 ≠ p3 → p2 ≠ p4 → p3 ≠ p4 →
                  u p1 + u p2 + u p3 + u p4 ≤ finSum 0 (· + ·) m u := by
                intro m u p1 p2 p3 p4 h12 h13 h14 h23 h24 h34
                have hgen : ∀ (n : Nat) (v : Fin n → Nat) (S : Fin n → Bool),
                    finSum 0 (· + ·) n (fun j => if S j then v j else 0) ≤ finSum 0 (· + ·) n v := by
                  intro n; induction n with
                  | zero => intro _ _; exact Nat.le_refl 0
                  | succ n ihn =>
                    intro v S; simp only [finSum]
                    have := ihn (fun j => v j.castSucc) (fun j => S j.castSucc)
                    cases S (Fin.last n) <;> simp <;> omega
                have hpick : ∀ (n : Nat) (v : Fin n → Nat) (j0 : Fin n),
                    finSum 0 (· + ·) n (fun j => if j = j0 then v j else 0) = v j0 := by
                  intro n; induction n with
                  | zero => intro _ j0; exact Fin.elim0 j0
                  | succ n ihn =>
                    intro v j0; simp only [finSum]
                    cases j0 using Fin.lastCases with
                    | last =>
                      rw [if_pos rfl]
                      have hz : ∀ (r : Nat) (f : Fin r → Nat), (∀ k, f k = 0) → finSum 0 (· + ·) r f = 0 := by
                        intro r; induction r with
                        | zero => intro _ _; rfl
                        | succ r ihr => intro f hf; simp only [finSum, ihr _ (fun k => hf k.castSucc), hf (Fin.last r)]
                      rw [hz n _ (fun k => by rw [if_neg (fin_castSucc_ne_last k)])]; omega
                    | cast j0' =>
                      rw [if_neg (Ne.symm (fin_castSucc_ne_last j0'))]
                      have hcast : (fun k : Fin n => if k.castSucc = j0'.castSucc then v k.castSucc else 0) =
                          fun k => if k = j0' then v k.castSucc else 0 :=
                        funext fun k => by
                          by_cases hk : k = j0'
                          · subst hk; simp
                          · have hne : k.castSucc ≠ j0'.castSucc := fun h => hk (Fin.ext (by simpa using congrArg Fin.val h))
                            rw [if_neg hne, if_neg hk]
                      rw [hcast, ihn (fun k => v k.castSucc) j0']; omega
                have hadd : ∀ (n : Nat) (f1 f2 : Fin n → Nat),
                    finSum 0 (· + ·) n (fun j => f1 j + f2 j) = finSum 0 (· + ·) n f1 + finSum 0 (· + ·) n f2 := by
                  intro n; induction n with
                  | zero => intro _ _; rfl
                  | succ n ihn => intro f1 f2; simp only [finSum, ihn]; omega
                have hS := hgen m u (fun j => decide (j = p1 ∨ j = p2 ∨ j = p3 ∨ j = p4))
                have hEq : finSum 0 (· + ·) m (fun j => if decide (j = p1 ∨ j = p2 ∨ j = p3 ∨ j = p4) then u j else 0) =
                    u p1 + u p2 + u p3 + u p4 := by
                  have hpw : (fun j : Fin m => if decide (j = p1 ∨ j = p2 ∨ j = p3 ∨ j = p4) then u j else 0) =
                      fun j => ((if j = p1 then u j else 0) + (if j = p2 then u j else 0)) +
                               ((if j = p3 then u j else 0) + (if j = p4 then u j else 0)) := by
                    funext j
                    by_cases c1 : j = p1
                    · subst c1; simp [h12, h13, h14]
                    · by_cases c2 : j = p2
                      · subst c2; simp [Ne.symm h12, h23, h24]
                      · by_cases c3 : j = p3
                        · subst c3; simp [Ne.symm h13, Ne.symm h23, h34]
                        · by_cases c4 : j = p4
                          · subst c4; simp [Ne.symm h14, Ne.symm h24, Ne.symm h34]
                          · simp [c1, c2, c3, c4]
                  rw [hpw, hadd, hadd, hadd, hpick, hpick, hpick, hpick]; omega
                omega
              have hle4 := h4sum 16 e i (pidx a.succ 0) (pidx a.succ b.succ) (pidx 0 b.succ) hi1 hi2 hi3 hne1 hne2 hne3
              have htot : finSum 0 (· + ·) 16 e = 3 := by
                have := mdeg_sum_eq_totalDeg e; unfold totalDeg at this; unfold mdeg0 mdeg1 mdeg2 mdeg3 at this; omega
              omega
      have hrows : (e 4 = 1 ∧ e 5 + e 6 + e 7 = 1 ∧ e 9 + e 10 + e 11 = 0 ∧ e 13 + e 14 + e 15 = 0) ∨
          (e 8 = 1 ∧ e 5 + e 6 + e 7 = 0 ∧ e 9 + e 10 + e 11 = 1 ∧ e 13 + e 14 + e 15 = 0) ∨
          (e 12 = 1 ∧ e 5 + e 6 + e 7 = 0 ∧ e 9 + e 10 + e 11 = 0 ∧ e 13 + e 14 + e 15 = 1) :=
        nat_parity_6way_eq1 (e 4) (e 8) (e 12) (e 5 + e 6 + e 7) (e 9 + e 10 + e 11) (e 13 + e 14 + e 15)
          h1 (by clear hr1 hr2 hc1 hc2; omega)
          (by rw [← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc]; exact hr1)
          (by rw [← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc]; exact hr2)
      have hcols : (e 1 = 1 ∧ e 5 + e 9 + e 13 = 1 ∧ e 6 + e 10 + e 14 = 0 ∧ e 7 + e 11 + e 15 = 0) ∨
          (e 2 = 1 ∧ e 5 + e 9 + e 13 = 0 ∧ e 6 + e 10 + e 14 = 1 ∧ e 7 + e 11 + e 15 = 0) ∨
          (e 3 = 1 ∧ e 5 + e 9 + e 13 = 0 ∧ e 6 + e 10 + e 14 = 0 ∧ e 7 + e 11 + e 15 = 1) :=
        nat_parity_6way_eq1 (e 1) (e 2) (e 3) (e 5 + e 9 + e 13) (e 6 + e 10 + e 14) (e 7 + e 11 + e 15)
          h2 (by clear hr1 hr2 hc1 hc2 hrows; omega)
          (by rw [← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc]; exact hc1)
          (by rw [← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc]; exact hc2)
      have hpick1 : ∀ x y z u v : Nat, x + y + z = 1 → x + u + v = 1 → y + z + u + v = 0 → x = 1 := by
        intro x y z u v _ _ _; omega
      have hcases :
          (e 4 = 1 ∧ e 1 = 1 ∧ e 5 = 1) ∨ (e 4 = 1 ∧ e 2 = 1 ∧ e 6 = 1) ∨ (e 4 = 1 ∧ e 3 = 1 ∧ e 7 = 1) ∨
          (e 8 = 1 ∧ e 1 = 1 ∧ e 9 = 1) ∨ (e 8 = 1 ∧ e 2 = 1 ∧ e 10 = 1) ∨ (e 8 = 1 ∧ e 3 = 1 ∧ e 11 = 1) ∨
          (e 12 = 1 ∧ e 1 = 1 ∧ e 13 = 1) ∨ (e 12 = 1 ∧ e 2 = 1 ∧ e 14 = 1) ∨ (e 12 = 1 ∧ e 3 = 1 ∧ e 15 = 1) := by
        rcases hrows with ⟨hv, ra, rb, rc⟩ | ⟨hv, ra, rb, rc⟩ | ⟨hv, ra, rb, rc⟩ <;>
        rcases hcols with ⟨hw, ca, cb, cc⟩ | ⟨hw, ca, cb, cc⟩ | ⟨hw, ca, cb, cc⟩
        · exact Or.inl ⟨hv, hw, by clear hr1 hr2 hc1 hc2 h0 h1 h2 h3 hpick1; omega⟩
        · exact Or.inr (Or.inl ⟨hv, hw, by clear hr1 hr2 hc1 hc2 h0 h1 h2 h3 hpick1; omega⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨hv, hw, by clear hr1 hr2 hc1 hc2 h0 h1 h2 h3 hpick1; omega⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hv, hw, by clear hr1 hr2 hc1 hc2 h0 h1 h2 h3 hpick1; omega⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hv, hw, by clear hr1 hr2 hc1 hc2 h0 h1 h2 h3 hpick1; omega⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hv, hw, by clear hr1 hr2 hc1 hc2 h0 h1 h2 h3 hpick1; omega⟩)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hv, hw, by clear hr1 hr2 hc1 hc2 h0 h1 h2 h3 hpick1; omega⟩))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hv, hw, by clear hr1 hr2 hc1 hc2 h0 h1 h2 h3 hpick1; omega⟩)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hv, hw, by clear hr1 hr2 hc1 hc2 h0 h1 h2 h3 hpick1; omega⟩)))))))
      rcases hcases with ⟨h1',h2',h3'⟩ | ⟨h1',h2',h3'⟩ | ⟨h1',h2',h3'⟩ | ⟨h1',h2',h3'⟩ | ⟨h1',h2',h3'⟩ | ⟨h1',h2',h3'⟩ | ⟨h1',h2',h3'⟩ | ⟨h1',h2',h3'⟩ | ⟨h1',h2',h3'⟩
      · exact hex ⟨0, 0, hmk 0 0 h1' h2' h3'⟩
      · exact hex ⟨0, 1, hmk 0 1 h1' h2' h3'⟩
      · exact hex ⟨0, 2, hmk 0 2 h1' h2' h3'⟩
      · exact hex ⟨1, 0, hmk 1 0 h1' h2' h3'⟩
      · exact hex ⟨1, 1, hmk 1 1 h1' h2' h3'⟩
      · exact hex ⟨1, 2, hmk 1 2 h1' h2' h3'⟩
      · exact hex ⟨2, 0, hmk 2 0 h1' h2' h3'⟩
      · exact hex ⟨2, 1, hmk 2 1 h1' h2' h3'⟩
      · exact hex ⟨2, 2, hmk 2 2 h1' h2' h3'⟩
    · exact hm e hdeg

/-! #### 4b.6 None of the 11 invariants lies in `projMDeg (invDeg11 k) (m₀²)` -/

private theorem mvPoly_mul_zero_left (p : MvPoly K 16) : MvPoly.mul (MvPoly.zero K 16) p = MvPoly.zero K 16 := by
  apply MvPoly.eq_of_eval_eq K; intro x; rw [MvPoly.eval_mul, MvPoly.eval_zero, zero_mulK]

private theorem mvPoly_mul_zero_right (p : MvPoly K 16) : MvPoly.mul p (MvPoly.zero K 16) = MvPoly.zero K 16 := by
  apply MvPoly.eq_of_eval_eq K; intro x; rw [MvPoly.eval_mul, MvPoly.eval_zero, mul_zeroK]

private theorem mvPoly_mul_comm (p q : MvPoly K 16) : MvPoly.mul p q = MvPoly.mul q p := by
  apply MvPoly.eq_of_eval_eq K; intro x; rw [MvPoly.eval_mul, MvPoly.eval_mul, K.mul_comm]

private theorem mvPoly_smul_mul (c : K.Carrier) (p q : MvPoly K 16) :
    MvPoly.mul (MvPoly.smul c p) q = MvPoly.smul c (MvPoly.mul p q) := by
  apply MvPoly.eq_of_eval_eq K; intro x; rw [MvPoly.eval_mul, MvPoly.eval_smul, MvPoly.eval_smul, MvPoly.eval_mul, K.mul_assoc]

private theorem mvPoly_mul_smul (c : K.Carrier) (p q : MvPoly K 16) :
    MvPoly.mul p (MvPoly.smul c q) = MvPoly.smul c (MvPoly.mul p q) := by
  rw [mvPoly_mul_comm K, mvPoly_smul_mul K, mvPoly_mul_comm K]

private theorem mvPoly_smul_add (c1 c2 : K.Carrier) (p : MvPoly K 16) :
    MvPoly.add (MvPoly.smul c1 p) (MvPoly.smul c2 p) = MvPoly.smul (K.add c1 c2) p := by
  apply MvPoly.eq_of_eval_eq K; intro x; rw [MvPoly.eval_add, MvPoly.eval_smul, MvPoly.eval_smul, MvPoly.eval_smul, right_distribK]

private theorem mvPoly_finSum_zero {L : Nat} (F : Fin L → MvPoly K 16) (h : ∀ j, F j = MvPoly.zero K 16) :
    finSum (MvPoly.zero K 16) MvPoly.add L F = MvPoly.zero K 16 := by
  apply MvPoly.eq_of_eval_eq K; intro x
  rw [MvPoly.eval_finSum, MvPoly.eval_zero]
  exact finSum_zero K L _ (fun j => by rw [h j, MvPoly.eval_zero])

private theorem mvPoly_finSum_smul {L : Nat} (c : Fin L → K.Carrier) (p : MvPoly K 16) :
    finSum (MvPoly.zero K 16) MvPoly.add L (fun j => MvPoly.smul (c j) p) =
      MvPoly.smul (finSum K.zero K.add L c) p := by
  apply MvPoly.eq_of_eval_eq K; intro x
  rw [MvPoly.eval_finSum, MvPoly.eval_smul, finSum_mul_rightB K]
  apply finSum_congr K; intro j; exact MvPoly.eval_smul K (c j) p x

private theorem projMDeg_inM0Sq_zero (im : K.Carrier) (him : K.mul im im = K.neg K.one)
    (d0 d1 d2 d3 : Nat)
    (hkill : ∀ c0 c1 c2 c3 : Nat, c0 ≤ d0 → c1 ≤ d1 → c2 ≤ d2 → c3 ≤ d3 →
      (c0 + c1 + c2 + c3 = 0) ∨ (d0 - c0 + (d1 - c1) + (d2 - c2) + (d3 - c3) = 0) ∨
      (c1 + c3 = 1 ∨ c2 + c3 = 1) ∨ ((d1 - c1) + (d3 - c3) = 1 ∨ (d2 - c2) + (d3 - c3) = 1))
    (F : MvPoly K 16) (hF : InM0Sq K im F) :
    projMDeg K d0 d1 d2 d3 F = MvPoly.zero K 16 := by
  rcases hF with ⟨r, a, b, hab, rfl⟩
  rw [projMDeg_finSum K]
  apply mvPoly_finSum_zero K; intro i
  rw [projMDeg_mul K]
  apply mvPoly_finSum_zero K; intro c0
  apply mvPoly_finSum_zero K; intro c1
  apply mvPoly_finSum_zero K; intro c2
  apply mvPoly_finSum_zero K; intro c3
  have hc0 : c0.val ≤ d0 := by have := c0.isLt; omega
  have hc1 : c1.val ≤ d1 := by have := c1.isLt; omega
  have hc2 : c2.val ≤ d2 := by have := c2.isLt; omega
  have hc3 : c3.val ≤ d3 := by have := c3.isLt; omega
  rcases hkill c0.val c1.val c2.val c3.val hc0 hc1 hc2 hc3 with hA0 | hB0 | hA1 | hB1
  · have h0 : c0.val = 0 ∧ c1.val = 0 ∧ c2.val = 0 ∧ c3.val = 0 := by omega
    rw [h0.1, h0.2.1, h0.2.2.1, h0.2.2.2, projMDeg_zero_of_inM0 K im (a i) (hab i).1, mvPoly_mul_zero_left K]
  · have h0 : d0 - c0.val = 0 ∧ d1 - c1.val = 0 ∧ d2 - c2.val = 0 ∧ d3 - c3.val = 0 := by omega
    rw [h0.1, h0.2.1, h0.2.2.1, h0.2.2.2, projMDeg_zero_of_inM0 K im (b i) (hab i).2, mvPoly_mul_zero_right K]
  · rw [pauliInv_zero_of_mdeg_one K im him _ _ _ _ hA1 _ (projMDeg_pauliInv K im him _ _ _ _ _ (hab i).1.1) (projMDeg_isMHom K _ _ _ _ _),
        mvPoly_mul_zero_left K]
  · rw [pauliInv_zero_of_mdeg_one K im him _ _ _ _ hB1 _ (projMDeg_pauliInv K im him _ _ _ _ _ (hab i).2.1) (projMDeg_isMHom K _ _ _ _ _),
        mvPoly_mul_zero_right K]

private theorem projMDeg_inM0Sq_span (im : K.Carrier)
    (d0 d1 d2 d3 : Nat) (P : MvPoly K 16)
    (hstep : ∀ a b : MvPoly K 16, InM0 K im a → InM0 K im b →
      ∀ (c0 : Fin (d0 + 1)) (c1 : Fin (d1 + 1)) (c2 : Fin (d2 + 1)) (c3 : Fin (d3 + 1)),
        ∃ lam : K.Carrier,
          MvPoly.mul (projMDeg K c0.val c1.val c2.val c3.val a)
                     (projMDeg K (d0 - c0.val) (d1 - c1.val) (d2 - c2.val) (d3 - c3.val) b) =
          MvPoly.smul lam P)
    (F : MvPoly K 16) (hF : InM0Sq K im F) :
    ∃ lam : K.Carrier, projMDeg K d0 d1 d2 d3 F = MvPoly.smul lam P := by
  have hsum_span : ∀ {L : Nat} (G : Fin L → MvPoly K 16), (∀ j, ∃ c, G j = MvPoly.smul c P) →
      ∃ c, finSum (MvPoly.zero K 16) MvPoly.add L G = MvPoly.smul c P := by
    intro L G hG
    let c : Fin L → K.Carrier := fun j => Classical.choose (hG j)
    refine ⟨finSum K.zero K.add L c, ?_⟩
    rw [← mvPoly_finSum_smul K c P]
    apply MvPoly.eq_of_eval_eq K; intro x
    rw [MvPoly.eval_finSum, MvPoly.eval_finSum]
    apply finSum_congr K; intro j
    rw [Classical.choose_spec (hG j)]
  rcases hF with ⟨r, a, b, hab, rfl⟩
  rw [projMDeg_finSum K]
  apply hsum_span; intro i
  rw [projMDeg_mul K]
  apply hsum_span; intro c0
  apply hsum_span; intro c1
  apply hsum_span; intro c2
  apply hsum_span; intro c3
  exact hstep (a i) (b i) (hab i).1 (hab i).2 c0 c1 c2 c3

private theorem natCastRing_ne_zero (n : Nat) (hn : n ≠ 0) : natCastRing K.zero K.one K.add n ≠ K.zero :=
  K.charZero n hn

private theorem inv11_not_proj_inM0Sq (im : K.Carrier) (him : K.mul im im = K.neg K.one) (k : Fin 11) :
    ∀ F : MvPoly K 16, InM0Sq K im F →
      projMDeg K (invDeg11 k).1 (invDeg11 k).2.1 (invDeg11 k).2.2.1 (invDeg11 k).2.2.2 F ≠ inv11 K k := by
  intro F hF heq
  match k with
  | ⟨0, _⟩ =>
    simp only [invDeg11] at heq
    have hz := projMDeg_inM0Sq_zero K im him 1 0 0 0 (fun _ _ _ _ _ _ _ _ => by omega) F hF
    rw [hz] at heq
    have hval := congrArg (fun p => MvPoly.eval p (fun i => if i.val = 0 then K.one else K.zero)) heq
    simp only [inv11, inv_s, pX_s, MvPoly.eval_zero, MvPoly.eval_X] at hval
    exact K.zero_ne_one hval
  | ⟨1, _⟩ =>
    simp only [invDeg11] at heq
    have hz := projMDeg_inM0Sq_zero K im him 0 2 0 0 (fun _ _ _ _ _ _ _ _ => by omega) F hF
    rw [hz] at heq
    have hval := congrArg (fun p => MvPoly.eval p (fun i => if i.val = 4 then K.one else K.zero)) heq
    simp only [inv11, inv_vv, pX_v, MvPoly.eval_zero, MvPoly.eval_add, MvPoly.eval_mul, MvPoly.eval_X,
      finSum, pidx, Fin.val_succ, Fin.val_castSucc, Fin.val_last, Fin.val_zero, K.zero_add] at hval
    simp [add_zeroK, mul_zeroK, K.one_mul] at hval
    exact K.zero_ne_one hval
  | ⟨2, _⟩ =>
    simp only [invDeg11] at heq
    have hz := projMDeg_inM0Sq_zero K im him 0 0 2 0 (fun _ _ _ _ _ _ _ _ => by omega) F hF
    rw [hz] at heq
    have hval := congrArg (fun p => MvPoly.eval p (fun i => if i.val = 1 then K.one else K.zero)) heq
    simp only [inv11, inv_ww, pX_w, MvPoly.eval_zero, MvPoly.eval_add, MvPoly.eval_mul, MvPoly.eval_X,
      finSum, pidx, Fin.val_succ, Fin.val_castSucc, Fin.val_last, Fin.val_zero, K.zero_add] at hval
    simp [add_zeroK, mul_zeroK, K.one_mul] at hval
    exact K.zero_ne_one hval
  | ⟨3, _⟩ =>
    simp only [invDeg11] at heq
    have hz := projMDeg_inM0Sq_zero K im him 0 0 0 2 (fun _ _ _ _ _ _ _ _ => by omega) F hF
    rw [hz] at heq
    have hval := congrArg (fun p => MvPoly.eval p (fun i => if i.val = 5 then K.one else K.zero)) heq
    simp only [inv11, inv_trMM, pX_M, MvPoly.eval_zero, MvPoly.eval_add, MvPoly.eval_mul, MvPoly.eval_X,
      finSum, pidx, Fin.val_succ, Fin.val_castSucc, Fin.val_last, K.zero_add] at hval
    simp [K.zero_add, add_zeroK, mul_zeroK, K.one_mul] at hval
    exact K.zero_ne_one hval
  | ⟨4, _⟩ =>
    simp only [invDeg11] at heq
    have hz := projMDeg_inM0Sq_zero K im him 0 1 1 1 (fun _ _ _ _ _ _ _ _ => by omega) F hF
    rw [hz] at heq
    have hval := congrArg (fun p => MvPoly.eval p (fun i => if i.val = 4 ∨ i.val = 1 ∨ i.val = 5 then K.one else K.zero)) heq
    simp only [inv11, inv_vMw, pX_v, pX_w, pX_M, MvPoly.eval_zero, MvPoly.eval_add, MvPoly.eval_mul, MvPoly.eval_X,
      finSum, pidx, Fin.val_succ, Fin.val_castSucc, Fin.val_last, Fin.val_zero, K.zero_add] at hval
    simp [K.zero_add, add_zeroK, mul_zeroK, K.one_mul, mul_oneK] at hval
    exact K.zero_ne_one hval
  | ⟨5, _⟩ =>
    simp only [invDeg11] at heq
    have hz := projMDeg_inM0Sq_zero K im him 0 0 0 3 (fun _ _ _ _ _ _ _ _ => by omega) F hF
    rw [hz] at heq
    let xI : Fin 16 → K.Carrier := fun i => if i.val = 5 ∨ i.val = 10 ∨ i.val = 15 then K.one else K.zero
    have hval := congrArg (fun p => MvPoly.eval p xI) heq
    rw [MvPoly.eval_zero] at hval
    -- Evaluate `inv_det6` at `xI` (identity matrix `M = I`, where `M_{pa} = δ_{pa}`, so sum is `∑_{p,q,r} ε_{pqr}² = 6`)
    have hdetI : MvPoly.eval (inv_det6 K) xI = natCastRing K.zero K.one K.add 6 := by
      simp only [inv_det6, pX_M, MvPoly.eval_finSum, MvPoly.eval_smul, MvPoly.eval_mul, MvPoly.eval_X]
      have hM : ∀ a b : Fin 3, xI (pidx a.succ b.succ) = if a = b then K.one else K.zero := by
        intro a b; match a, b with
        | ⟨0,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨2,_⟩ => rfl
        | ⟨0,_⟩, ⟨1,_⟩ | ⟨0,_⟩, ⟨2,_⟩ | ⟨1,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨2,_⟩ | ⟨2,_⟩, ⟨0,_⟩ | ⟨2,_⟩, ⟨1,_⟩ =>
          rfl
      simp only [hM]
      have hcollapse : ∀ p q r : Fin 3,
          (finSum K.zero K.add 3 fun a => finSum K.zero K.add 3 fun b => finSum K.zero K.add 3 fun c =>
            K.mul (K.mul (eps3 K p q r) (eps3 K a b c))
              (K.mul (if p = a then K.one else K.zero) (K.mul (if q = b then K.one else K.zero) (if r = c then K.one else K.zero)))) =
          K.mul (eps3 K p q r) (eps3 K p q r) := by
        intro p q r
        rw [finSum_single K p _ (fun a ha => finSum_zero K 3 _ (fun b => finSum_zero K 3 _ (fun c => by
          rw [if_neg (Ne.symm ha), zero_mulK, mul_zeroK])))]
        rw [finSum_single K q _ (fun b hb => finSum_zero K 3 _ (fun c => by
          rw [if_neg (Ne.symm hb), zero_mulK, mul_zeroK, mul_zeroK]))]
        rw [finSum_single K r _ (fun c hc => by
          rw [if_neg (Ne.symm hc), mul_zeroK, mul_zeroK, mul_zeroK])]
        rw [if_pos rfl, if_pos rfl, if_pos rfl, K.one_mul, K.one_mul, mul_oneK]
      rw [finSum_congr K (fun p => finSum_congr K (fun q => finSum_congr K (fun r => hcollapse p q r)))]
      simp only [finSum, eps3, Fin.val_castSucc, Fin.val_last]
      simp [K.one_mul, mul_zeroK, neg_mulK, mul_negK, neg_negK, K.zero_add, add_zeroK]
      simp only [natCastRing, K.zero_add, K.add_assoc]
    change K.zero = MvPoly.eval (inv_det6 K) xI at hval
    rw [hdetI] at hval
    exact natCastRing_ne_zero K 6 (by omega) hval.symm
  | ⟨6, _⟩ =>
    simp only [invDeg11] at heq
    have hspan : ∃ lam : K.Carrier,
        projMDeg K 0 2 0 2 F = MvPoly.smul lam (MvPoly.mul (inv_vv K) (inv_trMM K)) := by
      apply projMDeg_inM0Sq_span K im 0 2 0 2 (MvPoly.mul (inv_vv K) (inv_trMM K))
      · intro a b ha hb c0 c1 c2 c3
        have hc0 : c0.val = 0 := by have := c0.isLt; omega
        have hc2 : c2.val = 0 := by have := c2.isLt; omega
        have hc1 := c1.isLt; have hc3 := c3.isLt
        by_cases h1 : c1.val = 2 ∧ c3.val = 0
        · rw [hc0, hc2, h1.1, h1.2]
          obtain ⟨ca, hca⟩ := pauliInv_mdeg_0200 K im him _ (projMDeg_pauliInv K im him _ _ _ _ _ ha.1) (projMDeg_isMHom K _ _ _ _ _)
          obtain ⟨cb, hcb⟩ := pauliInv_mdeg_0002 K im him _ (projMDeg_pauliInv K im him _ _ _ _ _ hb.1) (projMDeg_isMHom K _ _ _ _ _)
          refine ⟨K.mul ca cb, ?_⟩
          rw [hca, hcb, mvPoly_smul_mul K, mvPoly_mul_smul K]
          apply MvPoly.eq_of_eval_eq K; intro x; simp only [MvPoly.eval_smul, K.mul_assoc]
        · by_cases h2 : c1.val = 0 ∧ c3.val = 2
          · rw [hc0, hc2, h2.1, h2.2]
            obtain ⟨ca, hca⟩ := pauliInv_mdeg_0002 K im him _ (projMDeg_pauliInv K im him _ _ _ _ _ ha.1) (projMDeg_isMHom K _ _ _ _ _)
            obtain ⟨cb, hcb⟩ := pauliInv_mdeg_0200 K im him _ (projMDeg_pauliInv K im him _ _ _ _ _ hb.1) (projMDeg_isMHom K _ _ _ _ _)
            refine ⟨K.mul ca cb, ?_⟩
            rw [hca, hcb, mvPoly_smul_mul K, mvPoly_mul_smul K, mvPoly_mul_comm K (inv_trMM K) (inv_vv K)]
            apply MvPoly.eq_of_eval_eq K; intro x; simp only [MvPoly.eval_smul, K.mul_assoc]
          · refine ⟨K.zero, ?_⟩
            have hzero : MvPoly.mul (projMDeg K c0.val c1.val c2.val c3.val a)
                (projMDeg K (0 - c0.val) (2 - c1.val) (0 - c2.val) (2 - c3.val) b) = MvPoly.zero K 16 := by
              have hdisj : (c0.val + c1.val + c2.val + c3.val = 0) ∨
                  ((0 - c0.val) + (2 - c1.val) + (0 - c2.val) + (2 - c3.val) = 0) ∨
                  (c1.val + c3.val = 1 ∨ c2.val + c3.val = 1) ∨
                  ((2 - c1.val) + (2 - c3.val) = 1 ∨ (0 - c2.val) + (2 - c3.val) = 1) := by omega
              rcases hdisj with hA0 | hB0 | hA1 | hB1
              · have h0 : c0.val = 0 ∧ c1.val = 0 ∧ c2.val = 0 ∧ c3.val = 0 := by omega
                rw [h0.1, h0.2.1, h0.2.2.1, h0.2.2.2, projMDeg_zero_of_inM0 K im a ha, mvPoly_mul_zero_left K]
              · have h0 : 0 - c0.val = 0 ∧ 2 - c1.val = 0 ∧ 0 - c2.val = 0 ∧ 2 - c3.val = 0 := by omega
                rw [h0.1, h0.2.1, h0.2.2.1, h0.2.2.2, projMDeg_zero_of_inM0 K im b hb, mvPoly_mul_zero_right K]
              · rw [pauliInv_zero_of_mdeg_one K im him _ _ _ _ hA1 _ (projMDeg_pauliInv K im him _ _ _ _ _ ha.1) (projMDeg_isMHom K _ _ _ _ _),
                    mvPoly_mul_zero_left K]
              · rw [pauliInv_zero_of_mdeg_one K im him _ _ _ _ hB1 _ (projMDeg_pauliInv K im him _ _ _ _ _ hb.1) (projMDeg_isMHom K _ _ _ _ _),
                    mvPoly_mul_zero_right K]
            rw [hzero]; apply MvPoly.eq_of_eval_eq K; intro x; rw [MvPoly.eval_zero, MvPoly.eval_smul, zero_mulK]
      · exact hF
    obtain ⟨lam, hlam⟩ := hspan
    rw [hlam] at heq
    have hv1 := congrArg (fun p => MvPoly.eval p (fun i => if i.val = 4 ∨ i.val = 10 then K.one else K.zero)) heq
    simp only [inv11, inv_vv, inv_trMM, inv_vMMv, pX_v, pX_M, MvPoly.eval_smul, MvPoly.eval_mul, MvPoly.eval_add, MvPoly.eval_zero,
      MvPoly.eval_X, finSum, pidx, Fin.val_succ, Fin.val_castSucc, Fin.val_last, Fin.val_zero, K.zero_add] at hv1
    simp [K.zero_add, add_zeroK, mul_zeroK, K.one_mul, mul_oneK] at hv1
    have hv2 := congrArg (fun p => MvPoly.eval p (fun i => if i.val = 4 ∨ i.val = 5 then K.one else K.zero)) heq
    simp only [inv11, inv_vv, inv_trMM, inv_vMMv, pX_v, pX_M, MvPoly.eval_smul, MvPoly.eval_mul, MvPoly.eval_add, MvPoly.eval_zero,
      MvPoly.eval_X, finSum, pidx, Fin.val_succ, Fin.val_castSucc, Fin.val_last, Fin.val_zero, K.zero_add] at hv2
    simp [K.zero_add, add_zeroK, mul_zeroK, K.one_mul, mul_oneK] at hv2
    rw [hv1] at hv2; exact K.zero_ne_one hv2
  | ⟨7, _⟩ =>
    simp only [invDeg11] at heq
    have hspan : ∃ lam : K.Carrier,
        projMDeg K 0 0 2 2 F = MvPoly.smul lam (MvPoly.mul (inv_ww K) (inv_trMM K)) := by
      apply projMDeg_inM0Sq_span K im 0 0 2 2 (MvPoly.mul (inv_ww K) (inv_trMM K))
      · intro a b ha hb c0 c1 c2 c3
        have hc0 : c0.val = 0 := by have := c0.isLt; omega
        have hc1 : c1.val = 0 := by have := c1.isLt; omega
        have hc2 := c2.isLt; have hc3 := c3.isLt
        by_cases h1 : c2.val = 2 ∧ c3.val = 0
        · rw [hc0, hc1, h1.1, h1.2]
          obtain ⟨ca, hca⟩ := pauliInv_mdeg_0020 K im him _ (projMDeg_pauliInv K im him _ _ _ _ _ ha.1) (projMDeg_isMHom K _ _ _ _ _)
          obtain ⟨cb, hcb⟩ := pauliInv_mdeg_0002 K im him _ (projMDeg_pauliInv K im him _ _ _ _ _ hb.1) (projMDeg_isMHom K _ _ _ _ _)
          refine ⟨K.mul ca cb, ?_⟩
          rw [hca, hcb, mvPoly_smul_mul K, mvPoly_mul_smul K]
          apply MvPoly.eq_of_eval_eq K; intro x; simp only [MvPoly.eval_smul, K.mul_assoc]
        · by_cases h2 : c2.val = 0 ∧ c3.val = 2
          · rw [hc0, hc1, h2.1, h2.2]
            obtain ⟨ca, hca⟩ := pauliInv_mdeg_0002 K im him _ (projMDeg_pauliInv K im him _ _ _ _ _ ha.1) (projMDeg_isMHom K _ _ _ _ _)
            obtain ⟨cb, hcb⟩ := pauliInv_mdeg_0020 K im him _ (projMDeg_pauliInv K im him _ _ _ _ _ hb.1) (projMDeg_isMHom K _ _ _ _ _)
            refine ⟨K.mul ca cb, ?_⟩
            rw [hca, hcb, mvPoly_smul_mul K, mvPoly_mul_smul K, mvPoly_mul_comm K (inv_trMM K) (inv_ww K)]
            apply MvPoly.eq_of_eval_eq K; intro x; simp only [MvPoly.eval_smul, K.mul_assoc]
          · refine ⟨K.zero, ?_⟩
            have hzero : MvPoly.mul (projMDeg K c0.val c1.val c2.val c3.val a)
                (projMDeg K (0 - c0.val) (0 - c1.val) (2 - c2.val) (2 - c3.val) b) = MvPoly.zero K 16 := by
              have hdisj : (c0.val + c1.val + c2.val + c3.val = 0) ∨
                  ((0 - c0.val) + (0 - c1.val) + (2 - c2.val) + (2 - c3.val) = 0) ∨
                  (c1.val + c3.val = 1 ∨ c2.val + c3.val = 1) ∨
                  ((0 - c1.val) + (2 - c3.val) = 1 ∨ (2 - c2.val) + (2 - c3.val) = 1) := by omega
              rcases hdisj with hA0 | hB0 | hA1 | hB1
              · have h0 : c0.val = 0 ∧ c1.val = 0 ∧ c2.val = 0 ∧ c3.val = 0 := by omega
                rw [h0.1, h0.2.1, h0.2.2.1, h0.2.2.2, projMDeg_zero_of_inM0 K im a ha, mvPoly_mul_zero_left K]
              · have h0 : 0 - c0.val = 0 ∧ 0 - c1.val = 0 ∧ 2 - c2.val = 0 ∧ 2 - c3.val = 0 := by omega
                rw [h0.1, h0.2.1, h0.2.2.1, h0.2.2.2, projMDeg_zero_of_inM0 K im b hb, mvPoly_mul_zero_right K]
              · rw [pauliInv_zero_of_mdeg_one K im him _ _ _ _ hA1 _ (projMDeg_pauliInv K im him _ _ _ _ _ ha.1) (projMDeg_isMHom K _ _ _ _ _),
                    mvPoly_mul_zero_left K]
              · rw [pauliInv_zero_of_mdeg_one K im him _ _ _ _ hB1 _ (projMDeg_pauliInv K im him _ _ _ _ _ hb.1) (projMDeg_isMHom K _ _ _ _ _),
                    mvPoly_mul_zero_right K]
            rw [hzero]; apply MvPoly.eq_of_eval_eq K; intro x; rw [MvPoly.eval_zero, MvPoly.eval_smul, zero_mulK]
      · exact hF
    obtain ⟨lam, hlam⟩ := hspan
    rw [hlam] at heq
    have hv1 := congrArg (fun p => MvPoly.eval p (fun i => if i.val = 1 ∨ i.val = 10 then K.one else K.zero)) heq
    simp only [inv11, inv_ww, inv_trMM, inv_wMMw, pX_w, pX_M, MvPoly.eval_smul, MvPoly.eval_mul, MvPoly.eval_add, MvPoly.eval_zero,
      MvPoly.eval_X, finSum, pidx, Fin.val_succ, Fin.val_castSucc, Fin.val_last, Fin.val_zero, K.zero_add] at hv1
    simp [K.zero_add, add_zeroK, mul_zeroK, K.one_mul, mul_oneK] at hv1
    have hv2 := congrArg (fun p => MvPoly.eval p (fun i => if i.val = 1 ∨ i.val = 5 then K.one else K.zero)) heq
    simp only [inv11, inv_ww, inv_trMM, inv_wMMw, pX_w, pX_M, MvPoly.eval_smul, MvPoly.eval_mul, MvPoly.eval_add, MvPoly.eval_zero,
      MvPoly.eval_X, finSum, pidx, Fin.val_succ, Fin.val_castSucc, Fin.val_last, Fin.val_zero, K.zero_add] at hv2
    simp [K.zero_add, add_zeroK, mul_zeroK, K.one_mul, mul_oneK] at hv2
    rw [hv1] at hv2; exact K.zero_ne_one hv2
  | ⟨8, _⟩ =>
    simp only [invDeg11] at heq
    have hz := projMDeg_inM0Sq_zero K im him 0 1 1 2 (fun _ _ _ _ _ _ _ _ => by omega) F hF
    rw [hz] at heq
    let xC : Fin 16 → K.Carrier := fun i => if i.val = 4 ∨ i.val = 1 ∨ i.val = 10 ∨ i.val = 15 then K.one else K.zero
    have hval := congrArg (fun p => MvPoly.eval p xC) heq
    rw [MvPoly.eval_zero] at hval
    have hcof : MvPoly.eval (inv_vcofw K) xC = twoK K := by
      simp only [inv_vcofw, pX_v, pX_w, pX_M, MvPoly.eval_finSum, MvPoly.eval_smul, MvPoly.eval_mul, MvPoly.eval_X]
      have hv : ∀ a : Fin 3, xC (pidx a.succ 0) = if a = 0 then K.one else K.zero := by
        intro a; match a with | ⟨0,_⟩ => rfl | ⟨1,_⟩ | ⟨2,_⟩ => rfl
      have hw : ∀ b : Fin 3, xC (pidx 0 b.succ) = if b = 0 then K.one else K.zero := by
        intro b; match b with | ⟨0,_⟩ => rfl | ⟨1,_⟩ | ⟨2,_⟩ => rfl
      have hM : ∀ p r : Fin 3, xC (pidx p.succ r.succ) = if (p = 1 ∧ r = 1) ∨ (p = 2 ∧ r = 2) then K.one else K.zero := by
        intro p r; match p, r with
        | ⟨1,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨2,_⟩ => rfl
        | ⟨0,_⟩, ⟨0,_⟩ | ⟨0,_⟩, ⟨1,_⟩ | ⟨0,_⟩, ⟨2,_⟩ | ⟨1,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨2,_⟩ | ⟨2,_⟩, ⟨0,_⟩ | ⟨2,_⟩, ⟨1,_⟩ =>
          rfl
      simp only [hv, hw, hM]
      rw [finSum_single K 0 _ (fun a ha => finSum_zero K 3 _ (fun p => finSum_zero K 3 _ (fun q =>
        finSum_zero K 3 _ (fun b => finSum_zero K 3 _ (fun r => finSum_zero K 3 _ (fun s => by
          rw [if_neg ha, zero_mulK, zero_mulK, mul_zeroK]))))))]
      simp only [ite_true, K.one_mul, K.mul_assoc]
      have hcolB : ∀ p q : Fin 3,
          (finSum K.zero K.add 3 fun b => finSum K.zero K.add 3 fun r => finSum K.zero K.add 3 fun s =>
            K.mul (eps3 K 0 p q) (K.mul (eps3 K b r s)
              (K.mul (if b = 0 then K.one else K.zero)
                (K.mul (if (p = 1 ∧ r = 1) ∨ (p = 2 ∧ r = 2) then K.one else K.zero)
                       (if (q = 1 ∧ s = 1) ∨ (q = 2 ∧ s = 2) then K.one else K.zero))))) =
          finSum K.zero K.add 3 fun r => finSum K.zero K.add 3 fun s =>
            K.mul (eps3 K 0 p q) (K.mul (eps3 K 0 r s)
              (K.mul (if (p = 1 ∧ r = 1) ∨ (p = 2 ∧ r = 2) then K.one else K.zero)
                     (if (q = 1 ∧ s = 1) ∨ (q = 2 ∧ s = 2) then K.one else K.zero))) := by
        intro p q
        rw [finSum_single K 0 _ (fun b hb => finSum_zero K 3 _ (fun r => finSum_zero K 3 _ (fun s => by
          rw [if_neg hb, zero_mulK, mul_zeroK, mul_zeroK])))]
        simp only [ite_true, K.one_mul]
      rw [finSum_congr K (fun p => finSum_congr K (fun q => hcolB p q))]
      simp only [finSum, eps3, Fin.val_castSucc, Fin.val_last, Fin.val_zero, Fin.ext_iff]
      simp [K.one_mul, mul_zeroK, zero_mulK, neg_mulK, mul_negK, neg_negK, K.zero_add, add_zeroK]
    change K.zero = MvPoly.eval (inv_vcofw K) xC at hval
    rw [hcof] at hval
    exact twoK_ne_zero4 K hval.symm
  | ⟨9, _⟩ =>
    simp only [invDeg11] at heq
    have hspan : ∃ lam : K.Carrier,
        projMDeg K 0 0 0 4 F = MvPoly.smul lam (MvPoly.mul (inv_trMM K) (inv_trMM K)) := by
      apply projMDeg_inM0Sq_span K im 0 0 0 4 (MvPoly.mul (inv_trMM K) (inv_trMM K))
      · intro a b ha hb c0 c1 c2 c3
        have hc0 : c0.val = 0 := by have := c0.isLt; omega
        have hc1 : c1.val = 0 := by have := c1.isLt; omega
        have hc2 : c2.val = 0 := by have := c2.isLt; omega
        have hc3 := c3.isLt
        by_cases h1 : c3.val = 2
        · rw [hc0, hc1, hc2, h1]
          obtain ⟨ca, hca⟩ := pauliInv_mdeg_0002 K im him _ (projMDeg_pauliInv K im him _ _ _ _ _ ha.1) (projMDeg_isMHom K _ _ _ _ _)
          obtain ⟨cb, hcb⟩ := pauliInv_mdeg_0002 K im him _ (projMDeg_pauliInv K im him _ _ _ _ _ hb.1) (projMDeg_isMHom K _ _ _ _ _)
          refine ⟨K.mul ca cb, ?_⟩
          rw [hca, hcb, mvPoly_smul_mul K, mvPoly_mul_smul K]
          apply MvPoly.eq_of_eval_eq K; intro x; simp only [MvPoly.eval_smul, K.mul_assoc]
        · refine ⟨K.zero, ?_⟩
          have hzero : MvPoly.mul (projMDeg K c0.val c1.val c2.val c3.val a)
              (projMDeg K (0 - c0.val) (0 - c1.val) (0 - c2.val) (4 - c3.val) b) = MvPoly.zero K 16 := by
            have hdisj : (c0.val + c1.val + c2.val + c3.val = 0) ∨
                ((0 - c0.val) + (0 - c1.val) + (0 - c2.val) + (4 - c3.val) = 0) ∨
                (c1.val + c3.val = 1 ∨ c2.val + c3.val = 1) ∨
                ((0 - c1.val) + (4 - c3.val) = 1 ∨ (0 - c2.val) + (4 - c3.val) = 1) := by omega
            rcases hdisj with hA0 | hB0 | hA1 | hB1
            · have h0 : c0.val = 0 ∧ c1.val = 0 ∧ c2.val = 0 ∧ c3.val = 0 := by omega
              rw [h0.1, h0.2.1, h0.2.2.1, h0.2.2.2, projMDeg_zero_of_inM0 K im a ha, mvPoly_mul_zero_left K]
            · have h0 : 0 - c0.val = 0 ∧ 0 - c1.val = 0 ∧ 0 - c2.val = 0 ∧ 4 - c3.val = 0 := by omega
              rw [h0.1, h0.2.1, h0.2.2.1, h0.2.2.2, projMDeg_zero_of_inM0 K im b hb, mvPoly_mul_zero_right K]
            · rw [pauliInv_zero_of_mdeg_one K im him _ _ _ _ hA1 _ (projMDeg_pauliInv K im him _ _ _ _ _ ha.1) (projMDeg_isMHom K _ _ _ _ _),
                  mvPoly_mul_zero_left K]
            · rw [pauliInv_zero_of_mdeg_one K im him _ _ _ _ hB1 _ (projMDeg_pauliInv K im him _ _ _ _ _ hb.1) (projMDeg_isMHom K _ _ _ _ _),
                  mvPoly_mul_zero_right K]
          rw [hzero]; apply MvPoly.eq_of_eval_eq K; intro x; rw [MvPoly.eval_zero, MvPoly.eval_smul, zero_mulK]
      · exact hF
    obtain ⟨lam, hlam⟩ := hspan
    rw [hlam] at heq
    have hv1 := congrArg (fun p => MvPoly.eval p (fun i => if i.val = 5 then K.one else K.zero)) heq
    simp only [inv11, inv_trMM, inv_trMM2, pX_M, MvPoly.eval_smul, MvPoly.eval_mul, MvPoly.eval_add, MvPoly.eval_zero,
      MvPoly.eval_X, finSum, pidx, Fin.val_succ, Fin.val_castSucc, Fin.val_last, K.zero_add] at hv1
    simp [K.zero_add, add_zeroK, mul_zeroK, K.one_mul, mul_oneK] at hv1
    have hv2 := congrArg (fun p => MvPoly.eval p (fun i => if i.val = 5 ∨ i.val = 10 then K.one else K.zero)) heq
    simp only [inv11, inv_trMM, inv_trMM2, pX_M, MvPoly.eval_smul, MvPoly.eval_mul, MvPoly.eval_add, MvPoly.eval_zero,
      MvPoly.eval_X, finSum, pidx, Fin.val_succ, Fin.val_castSucc, Fin.val_last, K.zero_add] at hv2
    simp [K.zero_add, add_zeroK, mul_zeroK, K.one_mul, mul_oneK] at hv2
    rw [hv1, K.one_mul] at hv2
    have h4eq2 : K.add (twoK K) (twoK K) = twoK K := by
      unfold twoK; rw [K.left_distrib, right_distribK, K.one_mul] at hv2; exact hv2
    have h2eq0 : twoK K = K.zero := by
      have h := congrArg (fun z => K.add z (K.neg (twoK K))) h4eq2
      rw [K.add_assoc, K.add_neg, add_zeroK] at h; exact h
    exact twoK_ne_zero4 K h2eq0
  | ⟨10, _⟩ =>
    simp only [invDeg11] at heq
    have hspan : ∃ lam : K.Carrier,
        projMDeg K 0 1 1 3 F = MvPoly.smul lam (MvPoly.mul (inv_trMM K) (inv_vMw K)) := by
      apply projMDeg_inM0Sq_span K im 0 1 1 3 (MvPoly.mul (inv_trMM K) (inv_vMw K))
      · intro a b ha hb c0 c1 c2 c3
        have hc0 : c0.val = 0 := by have := c0.isLt; omega
        have hc1 := c1.isLt; have hc2 := c2.isLt; have hc3 := c3.isLt
        by_cases h1 : c1.val = 0 ∧ c2.val = 0 ∧ c3.val = 2
        · rw [hc0, h1.1, h1.2.1, h1.2.2]
          obtain ⟨ca, hca⟩ := pauliInv_mdeg_0002 K im him _ (projMDeg_pauliInv K im him _ _ _ _ _ ha.1) (projMDeg_isMHom K _ _ _ _ _)
          obtain ⟨cb, hcb⟩ := pauliInv_mdeg_0111 K im him _ (projMDeg_pauliInv K im him _ _ _ _ _ hb.1) (projMDeg_isMHom K _ _ _ _ _)
          refine ⟨K.mul ca cb, ?_⟩
          rw [hca, hcb, mvPoly_smul_mul K, mvPoly_mul_smul K]
          apply MvPoly.eq_of_eval_eq K; intro x; simp only [MvPoly.eval_smul, K.mul_assoc]
        · by_cases h2 : c1.val = 1 ∧ c2.val = 1 ∧ c3.val = 1
          · rw [hc0, h2.1, h2.2.1, h2.2.2]
            obtain ⟨ca, hca⟩ := pauliInv_mdeg_0111 K im him _ (projMDeg_pauliInv K im him _ _ _ _ _ ha.1) (projMDeg_isMHom K _ _ _ _ _)
            obtain ⟨cb, hcb⟩ := pauliInv_mdeg_0002 K im him _ (projMDeg_pauliInv K im him _ _ _ _ _ hb.1) (projMDeg_isMHom K _ _ _ _ _)
            refine ⟨K.mul ca cb, ?_⟩
            rw [hca, hcb, mvPoly_smul_mul K, mvPoly_mul_smul K, mvPoly_mul_comm K (inv_vMw K) (inv_trMM K)]
            apply MvPoly.eq_of_eval_eq K; intro x; simp only [MvPoly.eval_smul, K.mul_assoc]
          · refine ⟨K.zero, ?_⟩
            have hzero : MvPoly.mul (projMDeg K c0.val c1.val c2.val c3.val a)
                (projMDeg K (0 - c0.val) (1 - c1.val) (1 - c2.val) (3 - c3.val) b) = MvPoly.zero K 16 := by
              have hdisj : (c0.val + c1.val + c2.val + c3.val = 0) ∨
                  ((0 - c0.val) + (1 - c1.val) + (1 - c2.val) + (3 - c3.val) = 0) ∨
                  (c1.val + c3.val = 1 ∨ c2.val + c3.val = 1) ∨
                  ((1 - c1.val) + (3 - c3.val) = 1 ∨ (1 - c2.val) + (3 - c3.val) = 1) := by omega
              rcases hdisj with hA0 | hB0 | hA1 | hB1
              · have h0 : c0.val = 0 ∧ c1.val = 0 ∧ c2.val = 0 ∧ c3.val = 0 := by omega
                rw [h0.1, h0.2.1, h0.2.2.1, h0.2.2.2, projMDeg_zero_of_inM0 K im a ha, mvPoly_mul_zero_left K]
              · have h0 : 0 - c0.val = 0 ∧ 1 - c1.val = 0 ∧ 1 - c2.val = 0 ∧ 3 - c3.val = 0 := by omega
                rw [h0.1, h0.2.1, h0.2.2.1, h0.2.2.2, projMDeg_zero_of_inM0 K im b hb, mvPoly_mul_zero_right K]
              · rw [pauliInv_zero_of_mdeg_one K im him _ _ _ _ hA1 _ (projMDeg_pauliInv K im him _ _ _ _ _ ha.1) (projMDeg_isMHom K _ _ _ _ _),
                    mvPoly_mul_zero_left K]
              · rw [pauliInv_zero_of_mdeg_one K im him _ _ _ _ hB1 _ (projMDeg_pauliInv K im him _ _ _ _ _ hb.1) (projMDeg_isMHom K _ _ _ _ _),
                    mvPoly_mul_zero_right K]
            rw [hzero]; apply MvPoly.eq_of_eval_eq K; intro x; rw [MvPoly.eval_zero, MvPoly.eval_smul, zero_mulK]
      · exact hF
    obtain ⟨lam, hlam⟩ := hspan
    rw [hlam] at heq
    have hv1 := congrArg (fun p => MvPoly.eval p (fun i => if i.val = 4 ∨ i.val = 1 ∨ i.val = 5 then K.one else K.zero)) heq
    simp only [inv11, inv_trMM, inv_vMw, inv_vMMMw, pX_v, pX_w, pX_M, MvPoly.eval_smul, MvPoly.eval_mul, MvPoly.eval_add, MvPoly.eval_zero,
      MvPoly.eval_X, finSum, pidx, Fin.val_succ, Fin.val_castSucc, Fin.val_last, Fin.val_zero, K.zero_add] at hv1
    simp [K.zero_add, add_zeroK, mul_zeroK, K.one_mul, mul_oneK] at hv1
    have hv2 := congrArg (fun p => MvPoly.eval p (fun i => if i.val = 4 ∨ i.val = 1 ∨ i.val = 5 ∨ i.val = 10 then K.one else K.zero)) heq
    simp only [inv11, inv_trMM, inv_vMw, inv_vMMMw, pX_v, pX_w, pX_M, MvPoly.eval_smul, MvPoly.eval_mul, MvPoly.eval_add, MvPoly.eval_zero,
      MvPoly.eval_X, finSum, pidx, Fin.val_succ, Fin.val_castSucc, Fin.val_last, Fin.val_zero, K.zero_add] at hv2
    simp [K.zero_add, add_zeroK, mul_zeroK, K.one_mul, mul_oneK] at hv2
    rw [hv1, K.one_mul] at hv2
    have h1eq0 : K.one = K.zero := by
      have h := congrArg (fun z => K.add z (K.neg K.one)) hv2
      rw [K.add_assoc, K.add_neg, add_zeroK] at h; exact h
    exact K.zero_ne_one h1eq0.symm

/-! #### 4b.7 `InM0Sq` closure, `evalSubst` decomposition, and final contradiction -/

private theorem pauliInv_const (im : K.Carrier) (c : K.Carrier) : PauliInv K im (MvPoly.const K 16 c) :=
  fun _ _ _ => by rw [MvPoly.eval_const, MvPoly.eval_const]

private theorem pauliInv_add (im : K.Carrier) {f g : MvPoly K 16}
    (hf : PauliInv K im f) (hg : PauliInv K im g) : PauliInv K im (MvPoly.add f g) :=
  fun u v x => by rw [MvPoly.eval_add, MvPoly.eval_add, hf u v x, hg u v x]

private theorem pauliInv_smul (im : K.Carrier) (c : K.Carrier) {f : MvPoly K 16}
    (hf : PauliInv K im f) : PauliInv K im (MvPoly.smul c f) :=
  fun u v x => by rw [MvPoly.eval_smul, MvPoly.eval_smul, hf u v x]

private theorem pauliInv_mul (im : K.Carrier) {f g : MvPoly K 16}
    (hf : PauliInv K im f) (hg : PauliInv K im g) : PauliInv K im (MvPoly.mul f g) :=
  fun u v x => by rw [MvPoly.eval_mul, MvPoly.eval_mul, hf u v x, hg u v x]

private theorem pauliInv_powRing (im : K.Carrier) {f : MvPoly K 16} (hf : PauliInv K im f) (k : Nat) :
    PauliInv K im (powRing (MvPoly.const K 16 K.one) MvPoly.mul f k) := by
  induction k with
  | zero => exact pauliInv_const K im K.one
  | succ k ihk => exact pauliInv_mul K im ihk hf

private theorem pauliInv_finProd (im : K.Carrier) {m : Nat} (F : Fin m → MvPoly K 16)
    (hF : ∀ i, PauliInv K im (F i)) :
    PauliInv K im (finProd (MvPoly.const K 16 K.one) MvPoly.mul m F) := by
  induction m with
  | zero => exact pauliInv_const K im K.one
  | succ m ihm => exact pauliInv_mul K im (ihm _ (fun i => hF i.castSucc)) (hF (Fin.last m))

private theorem coeff_zero_eq_eval_zero (f : MvPoly K 16) :
    f.coeff (fun _ => 0) = MvPoly.eval f (fun _ => K.zero) := by
  obtain ⟨D, hD⟩ := f.hasDegBound
  rw [MvPoly.eval_eq_boxSum K f (fun _ => K.zero) D hD]
  rw [boxSum_single K (fun _ : Fin 16 => 0) (fun _ => Nat.zero_le D) _ (fun e _ hne => by
    have hex : ∃ i : Fin 16, e i ≠ 0 := by
      by_contra hall; apply hne; funext i
      by_contra hi; exact hall ⟨i, hi⟩
    obtain ⟨i0, hi0⟩ := hex
    have hmon0 : MvPoly.evalMonomial K (fun _ => K.zero) e = K.zero := by
      unfold MvPoly.evalMonomial
      have hgen : ∀ (n : Nat) (g : Fin n → K.Carrier) (j : Fin n), g j = K.zero → finProd K.one K.mul n g = K.zero := by
        intro n; induction n with
        | zero => intro _ j; exact Fin.elim0 j
        | succ n ihn =>
          intro g j hj; simp only [finProd]
          cases j using Fin.lastCases with
          | last => rw [hj, mul_zeroK]
          | cast j' => rw [ihn _ j' hj, zero_mulK]
      apply hgen 16 _ i0
      cases h : e i0 with
      | zero => exact absurd h hi0
      | succ k => simp only [powRing, mul_zeroK]
    rw [hmon0, mul_zeroK])]
  have h1 : MvPoly.evalMonomial K (fun _ : Fin 16 => K.zero) (fun _ : Fin 16 => 0) = K.one := by
    unfold MvPoly.evalMonomial
    have hgen : ∀ (n : Nat) (g : Fin n → K.Carrier), (∀ j, g j = K.one) → finProd K.one K.mul n g = K.one := by
      intro n; induction n with
      | zero => intro _ _; rfl
      | succ n ihn => intro g hg; simp only [finProd, ihn _ (fun j => hg j.castSucc), hg (Fin.last n), K.one_mul]
    exact hgen 16 _ (fun _ => rfl)
  rw [h1, mul_oneK]

private theorem inM0_smul (im : K.Carrier) (c : K.Carrier) {f : MvPoly K 16} (hf : InM0 K im f) :
    InM0 K im (MvPoly.smul c f) :=
  ⟨pauliInv_smul K im c hf.1, by dsimp only [MvPoly.smul]; rw [hf.2, mul_zeroK]⟩

private theorem inM0_mul_left (im : K.Carrier) {f g : MvPoly K 16} (hf : InM0 K im f) (hg : PauliInv K im g) :
    InM0 K im (MvPoly.mul f g) := by
  refine ⟨pauliInv_mul K im hf.1 hg, ?_⟩
  rw [coeff_zero_eq_eval_zero K, MvPoly.eval_mul, ← coeff_zero_eq_eval_zero K, hf.2, zero_mulK]

private theorem inM0_mul_right (im : K.Carrier) {f g : MvPoly K 16} (hf : PauliInv K im f) (hg : InM0 K im g) :
    InM0 K im (MvPoly.mul f g) := by
  rw [mvPoly_mul_comm K]; exact inM0_mul_left K im hg hf

private theorem inM0Sq_zero (im : K.Carrier) : InM0Sq K im (MvPoly.zero K 16) :=
  ⟨0, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, rfl⟩

private theorem inM0Sq_mul (im : K.Carrier) {a b : MvPoly K 16} (ha : InM0 K im a) (hb : InM0 K im b) :
    InM0Sq K im (MvPoly.mul a b) := by
  refine ⟨1, fun _ => a, fun _ => b, fun _ => ⟨ha, hb⟩, ?_⟩
  simp only [finSum]
  apply MvPoly.eq_of_eval_eq K; intro x; rw [MvPoly.eval_add, MvPoly.eval_zero, K.zero_add]

private theorem inM0Sq_add (im : K.Carrier) {f g : MvPoly K 16}
    (hf : InM0Sq K im f) (hg : InM0Sq K im g) : InM0Sq K im (MvPoly.add f g) := by
  rcases hf with ⟨r1, a1, b1, hab1, rfl⟩
  rcases hg with ⟨r2, a2, b2, hab2, rfl⟩
  let a : Fin (r1 + r2) → MvPoly K 16 := fun i =>
    if h : i.val < r1 then a1 ⟨i.val, h⟩ else a2 ⟨i.val - r1, by omega⟩
  let b : Fin (r1 + r2) → MvPoly K 16 := fun i =>
    if h : i.val < r1 then b1 ⟨i.val, h⟩ else b2 ⟨i.val - r1, by omega⟩
  refine ⟨r1 + r2, a, b, fun i => ?_, ?_⟩
  · dsimp only [a, b]; split
    · exact hab1 _
    · exact hab2 _
  · apply MvPoly.eq_of_eval_eq K; intro x
    rw [MvPoly.eval_add, MvPoly.eval_finSum, MvPoly.eval_finSum, MvPoly.eval_finSum]
    have hsplit : ∀ (m1 m2 : Nat) (F : Fin (m1 + m2) → K.Carrier),
        finSum K.zero K.add (m1 + m2) F =
        K.add (finSum K.zero K.add m1 (fun i => F ⟨i.val, by omega⟩))
              (finSum K.zero K.add m2 (fun j => F ⟨m1 + j.val, by omega⟩)) := by
      intro m1 m2; induction m2 with
      | zero => intro F; simp only [finSum, add_zeroK]; rfl
      | succ m2 ihm2 =>
        intro F
        change finSum K.zero K.add ((m1 + m2) + 1) F = _
        simp only [finSum]
        rw [ihm2 (fun i => F i.castSucc), K.add_assoc]
        apply congrArg (K.add _)
        apply congrArg₂ K.add
        · apply finSum_congr K; intro j; exact congrArg F (Fin.ext (by simp))
        · exact congrArg F (Fin.ext (by simp))
    rw [hsplit r1 r2]; apply congrArg₂ K.add
    · apply finSum_congr K; intro i; dsimp only [a, b]; simp only [dif_pos i.isLt]
    · apply finSum_congr K; intro j; dsimp only [a, b]
      have hge : ¬ (r1 + j.val < r1) := by omega
      simp only [dif_neg hge]
      have hsub : (⟨r1 + j.val - r1, by omega⟩ : Fin r2) = j := Fin.ext (by dsimp only; omega)
      rw [hsub]

private theorem inM0Sq_smul (im : K.Carrier) (c : K.Carrier) {f : MvPoly K 16} (hf : InM0Sq K im f) :
    InM0Sq K im (MvPoly.smul c f) := by
  rcases hf with ⟨r, a, b, hab, rfl⟩
  refine ⟨r, fun i => MvPoly.smul c (a i), b, fun i => ⟨inM0_smul K im c (hab i).1, (hab i).2⟩, ?_⟩
  apply MvPoly.eq_of_eval_eq K; intro x
  rw [MvPoly.eval_smul, MvPoly.eval_finSum, MvPoly.eval_finSum, finSum_mul_left K]
  apply finSum_congr K; intro i
  rw [MvPoly.eval_mul, MvPoly.eval_mul, MvPoly.eval_smul, K.mul_assoc]

private theorem inM0Sq_finSum (im : K.Carrier) {L : Nat} (F : Fin L → MvPoly K 16)
    (hF : ∀ j, InM0Sq K im (F j)) :
    InM0Sq K im (finSum (MvPoly.zero K 16) MvPoly.add L F) := by
  induction L with
  | zero => exact inM0Sq_zero K im
  | succ L ihL =>
    simp only [finSum]
    exact inM0Sq_add K im (ihL _ (fun j => hF j.castSucc)) (hF (Fin.last L))

private theorem inM0Sq_boxSum (im : K.Carrier) {m D : Nat} (F : (Fin m → Nat) → MvPoly K 16)
    (hF : ∀ e, (∀ i, e i ≤ D) → InM0Sq K im (F e)) :
    InM0Sq K im (boxSum (MvPoly.zero K 16) MvPoly.add m D F) := by
  induction m with
  | zero => exact hF (fun i => nomatch i) (fun i => nomatch i)
  | succ m ihm =>
    simp only [boxSum]
    apply inM0Sq_finSum K im; intro k
    apply ihm; intro e he
    apply hF (finCons k.val e)
    intro i; cases i using Fin.cases with
    | zero => change k.val ≤ D; have := k.isLt; omega
    | succ j => exact he j

private theorem evalMonomial_inM0 (im : K.Carrier) {N : Nat} (g : Fin N → MvPoly K 16)
    (hg : ∀ j, InM0 K im (g j)) (α : Fin N → Nat) (h1 : 1 ≤ totalDeg α) :
    InM0 K im (finProd (MvPoly.const K 16 K.one) MvPoly.mul N
      (fun j => powRing (MvPoly.const K 16 K.one) MvPoly.mul (g j) (α j))) := by
  induction N with
  | zero => unfold totalDeg at h1; simp only [finSum] at h1; omega
  | succ N ihN =>
    simp only [finProd]
    have hsplit : totalDeg α = totalDeg (fun j : Fin N => α j.castSucc) + α (Fin.last N) := rfl
    by_cases hlast : 1 ≤ α (Fin.last N)
    · have hpow : InM0 K im (powRing (MvPoly.const K 16 K.one) MvPoly.mul (g (Fin.last N)) (α (Fin.last N))) := by
        cases h : α (Fin.last N) with
        | zero => omega
        | succ k =>
          simp only [powRing]
          exact inM0_mul_right K im (pauliInv_powRing K im (hg (Fin.last N)).1 k) (hg (Fin.last N))
      exact inM0_mul_right K im
        (pauliInv_finProd K im _ (fun j => pauliInv_powRing K im (hg j.castSucc).1 _)) hpow
    · have hprev : 1 ≤ totalDeg (fun j : Fin N => α j.castSucc) := by omega
      exact inM0_mul_left K im
        (ihN (fun j => g j.castSucc) (fun j => hg j.castSucc) (fun j => α j.castSucc) hprev)
        (pauliInv_powRing K im (hg (Fin.last N)).1 _)

private theorem evalMonomial_inM0Sq (im : K.Carrier) {N : Nat} (g : Fin N → MvPoly K 16)
    (hg : ∀ j, InM0 K im (g j)) (α : Fin N → Nat) (h2 : 2 ≤ totalDeg α) :
    InM0Sq K im (finProd (MvPoly.const K 16 K.one) MvPoly.mul N
      (fun j => powRing (MvPoly.const K 16 K.one) MvPoly.mul (g j) (α j))) := by
  induction N with
  | zero => unfold totalDeg at h2; simp only [finSum] at h2; omega
  | succ N ihN =>
    simp only [finProd]
    have hsplit : totalDeg α = totalDeg (fun j : Fin N => α j.castSucc) + α (Fin.last N) := rfl
    by_cases hlast2 : 2 ≤ α (Fin.last N)
    · cases h : α (Fin.last N) with
      | zero => omega
      | succ k =>
        cases k with
        | zero => omega
        | succ k' =>
          simp only [powRing]
          have hA : InM0 K im (MvPoly.mul
              (finProd (MvPoly.const K 16 K.one) MvPoly.mul N (fun j => powRing (MvPoly.const K 16 K.one) MvPoly.mul (g j.castSucc) (α j.castSucc)))
              (MvPoly.mul (powRing (MvPoly.const K 16 K.one) MvPoly.mul (g (Fin.last N)) k') (g (Fin.last N)))) :=
            inM0_mul_right K im
              (pauliInv_finProd K im _ (fun j => pauliInv_powRing K im (hg j.castSucc).1 _))
              (inM0_mul_right K im (pauliInv_powRing K im (hg (Fin.last N)).1 k') (hg (Fin.last N)))
          have hassoc : MvPoly.mul
              (finProd (MvPoly.const K 16 K.one) MvPoly.mul N (fun j => powRing (MvPoly.const K 16 K.one) MvPoly.mul (g j.castSucc) (α j.castSucc)))
              (MvPoly.mul (MvPoly.mul (powRing (MvPoly.const K 16 K.one) MvPoly.mul (g (Fin.last N)) k') (g (Fin.last N))) (g (Fin.last N))) =
            MvPoly.mul
              (MvPoly.mul (finProd (MvPoly.const K 16 K.one) MvPoly.mul N (fun j => powRing (MvPoly.const K 16 K.one) MvPoly.mul (g j.castSucc) (α j.castSucc)))
                (MvPoly.mul (powRing (MvPoly.const K 16 K.one) MvPoly.mul (g (Fin.last N)) k') (g (Fin.last N))))
              (g (Fin.last N)) := by
            apply MvPoly.eq_of_eval_eq K; intro x; simp only [MvPoly.eval_mul, K.mul_assoc]
          rw [hassoc]
          exact inM0Sq_mul K im hA (hg (Fin.last N))
    · by_cases hlast1 : α (Fin.last N) = 1
      · have hprev1 : 1 ≤ totalDeg (fun j : Fin N => α j.castSucc) := by omega
        rw [hlast1]
        have hpow1 : powRing (MvPoly.const K 16 K.one) MvPoly.mul (g (Fin.last N)) 1 = g (Fin.last N) := by
          apply MvPoly.eq_of_eval_eq K; intro x; simp only [powRing, MvPoly.eval_mul, MvPoly.eval_const, K.one_mul]
        rw [hpow1]
        exact inM0Sq_mul K im
          (evalMonomial_inM0 K im (fun j => g j.castSucc) (fun j => hg j.castSucc) (fun j => α j.castSucc) hprev1)
          (hg (Fin.last N))
      · have hlast0 : α (Fin.last N) = 0 := by omega
        have hprev2 : 2 ≤ totalDeg (fun j : Fin N => α j.castSucc) := by omega
        rw [hlast0]
        have hmul1 : ∀ p : MvPoly K 16, MvPoly.mul p (MvPoly.const K 16 K.one) = p := fun p => by
          apply MvPoly.eq_of_eval_eq K; intro x; rw [MvPoly.eval_mul, MvPoly.eval_const, mul_oneK]
        change InM0Sq K im (MvPoly.mul _ (MvPoly.const K 16 K.one))
        rw [hmul1]
        exact ihN (fun j => g j.castSucc) (fun j => hg j.castSucc) (fun j => α j.castSucc) hprev2

private def unitExp (N : Nat) (j : Fin N) : Fin N → Nat := fun i => if i = j then 1 else 0

open Classical in
private theorem evalSubst_decomp_inM0Sq (im : K.Carrier) {N : Nat}
    (R : MvPoly K N) (g : Fin N → MvPoly K 16) (hg : ∀ j, InM0 K im (g j))
    (h0 : (MvPoly.evalSubst R g).coeff (fun _ => 0) = K.zero) :
    ∃ h : MvPoly K 16, InM0Sq K im h ∧
      MvPoly.evalSubst R g =
        MvPoly.add (finSum (MvPoly.zero K 16) MvPoly.add N (fun j => MvPoly.smul (R.coeff (unitExp N j)) (g j))) h := by
  obtain ⟨D, hD⟩ := R.hasDegBound
  -- `R.coeff 0 = 0` because evaluating `evalSubst R g` at `0` gives `R.coeff 0`
  have hR0 : R.coeff (fun _ => 0) = K.zero := by
    rw [coeff_zero_eq_eval_zero K, MvPoly.eval_evalSubst] at h0
    have hgz : (fun j => MvPoly.eval (g j) (fun _ => K.zero)) = fun _ => K.zero :=
      funext fun j => by rw [← coeff_zero_eq_eval_zero K, (hg j).2]
    rw [hgz] at h0
    rw [MvPoly.eval_eq_boxSum K R (fun _ => K.zero) D hD] at h0
    rw [boxSum_single K (fun _ : Fin N => 0) (fun _ => Nat.zero_le D) _ (fun e _ hne => by
      have hex : ∃ i : Fin N, e i ≠ 0 := by
        by_contra hall; apply hne; funext i; by_contra hi; exact hall ⟨i, hi⟩
      obtain ⟨i0, hi0⟩ := hex
      have hmon0 : MvPoly.evalMonomial K (fun _ => K.zero) e = K.zero := by
        unfold MvPoly.evalMonomial
        have hgen : ∀ (n : Nat) (u : Fin n → K.Carrier) (j : Fin n), u j = K.zero → finProd K.one K.mul n u = K.zero := by
          intro n; induction n with
          | zero => intro _ j; exact Fin.elim0 j
          | succ n ihn =>
            intro u j hj; simp only [finProd]
            cases j using Fin.lastCases with
            | last => rw [hj, mul_zeroK]
            | cast j' => rw [ihn _ j' hj, zero_mulK]
        apply hgen N _ i0
        cases h : e i0 with | zero => exact absurd h hi0 | succ k => simp only [powRing, mul_zeroK]
      rw [hmon0, mul_zeroK])] at h0
    have h1 : MvPoly.evalMonomial K (fun _ : Fin N => K.zero) (fun _ : Fin N => 0) = K.one := by
      unfold MvPoly.evalMonomial
      have hgen : ∀ (n : Nat) (u : Fin n → K.Carrier), (∀ j, u j = K.one) → finProd K.one K.mul n u = K.one := by
        intro n; induction n with
        | zero => intro _ _; rfl
        | succ n ihn => intro u hu; simp only [finProd, ihn _ (fun j => hu j.castSucc), hu (Fin.last n), K.one_mul]
      exact hgen N _ (fun _ => rfl)
    rw [h1, mul_oneK] at h0
    exact h0
  -- Define `h` as the sum over `totalDeg α ≥ 2` terms in `evalSubst R g`
  let h : MvPoly K 16 :=
    boxSum (MvPoly.zero K 16) MvPoly.add N D (fun α =>
      if 2 ≤ totalDeg α then
        MvPoly.smul (R.coeff α) (finProd (MvPoly.const K 16 K.one) MvPoly.mul N
          (fun j => powRing (MvPoly.const K 16 K.one) MvPoly.mul (g j) (α j)))
      else MvPoly.zero K 16)
  refine ⟨h, ?_, ?_⟩
  · apply inM0Sq_boxSum K im; intro α _
    by_cases h2 : 2 ≤ totalDeg α
    · rw [if_pos h2]
      exact inM0Sq_smul K im (R.coeff α) (evalMonomial_inM0Sq K im g hg α h2)
    · rw [if_neg h2]; exact inM0Sq_zero K im
  · apply MvPoly.eq_of_eval_eq K; intro x
    rw [MvPoly.eval_evalSubst, MvPoly.eval_eq_boxSum K R (fun j => MvPoly.eval (g j) x) D hD]
    rw [MvPoly.eval_add, MvPoly.eval_finSum]
    dsimp only [h]; rw [MvPoly.eval_boxSum]
    -- Compare the linear part as a `boxSum` of `totalDeg α = 1` terms
    have hlin :
        finSum K.zero K.add N (fun j => MvPoly.eval (MvPoly.smul (R.coeff (unitExp N j)) (g j)) x) =
        boxSum K.zero K.add N D (fun α =>
          if totalDeg α = 1 then K.mul (R.coeff α) (MvPoly.evalMonomial K (fun j => MvPoly.eval (g j) x) α) else K.zero) := by
      have htot_unit : ∀ j : Fin N, totalDeg (unitExp N j) = 1 := by
        intro j; unfold totalDeg unitExp
        have hgen : ∀ (n : Nat) (v : Fin n), finSum 0 (· + ·) n (fun i => if i = v then 1 else 0) = 1 := by
          intro n; induction n with
          | zero => intro v; exact Fin.elim0 v
          | succ n ihn =>
            intro v; simp only [finSum]
            cases v using Fin.lastCases with
            | last =>
              rw [if_pos rfl]
              have hz : ∀ (m : Nat) (f : Fin m → Nat), (∀ k, f k = 0) → finSum 0 (· + ·) m f = 0 := by
                intro m; induction m with
                | zero => intro _ _; rfl
                | succ m ihm => intro f hf; simp only [finSum, ihm _ (fun k => hf k.castSucc), hf (Fin.last m)]
              rw [hz n _ (fun k => by rw [if_neg (fin_castSucc_ne_last k)])]
            | cast v' =>
              rw [if_neg (Ne.symm (fin_castSucc_ne_last v'))]
              have heq : (fun k : Fin n => if k.castSucc = v'.castSucc then 1 else 0) = fun k => if k = v' then 1 else 0 :=
                funext fun k => by
                by_cases hk : k = v'
                · subst hk; simp
                · have hne : k.castSucc ≠ v'.castSucc := fun h => hk (Fin.ext (by simpa using congrArg Fin.val h))
                  rw [if_neg hne, if_neg hk]
              rw [heq, ihn v']
        exact hgen N j
      have hmon_unit : ∀ j : Fin N, MvPoly.evalMonomial K (fun i => MvPoly.eval (g i) x) (unitExp N j) = MvPoly.eval (g j) x := by
        intro j; unfold MvPoly.evalMonomial unitExp
        have hgen : ∀ (n : Nat) (u : Fin n → K.Carrier) (v : Fin n),
            finProd K.one K.mul n (fun i => powRing K.one K.mul (u i) (if i = v then 1 else 0)) = u v := by
          intro n; induction n with
          | zero => intro _ v; exact Fin.elim0 v
          | succ n ihn =>
            intro u v; simp only [finProd]
            cases v using Fin.lastCases with
            | last =>
              rw [if_pos rfl]
              have h1 : ∀ (m : Nat) (f : Fin m → K.Carrier), (∀ k, f k = K.one) → finProd K.one K.mul m f = K.one := by
                intro m; induction m with
                | zero => intro _ _; rfl
                | succ m ihm => intro f hf; simp only [finProd, ihm _ (fun k => hf k.castSucc), hf (Fin.last m), K.one_mul]
              rw [h1 n _ (fun k => by rw [if_neg (fin_castSucc_ne_last k)]; rfl)]
              simp only [powRing, K.one_mul]
            | cast v' =>
              rw [if_neg (Ne.symm (fin_castSucc_ne_last v'))]
              have hcast : (fun k : Fin n => powRing K.one K.mul (u k.castSucc) (if k.castSucc = v'.castSucc then 1 else 0)) =
                  fun k => powRing K.one K.mul (u k.castSucc) (if k = v' then 1 else 0) :=
                funext fun k => by
                by_cases hk : k = v'
                · subst hk; simp
                · have hne : k.castSucc ≠ v'.castSucc := fun h => hk (Fin.ext (by simpa using congrArg Fin.val h))
                  rw [if_neg hne, if_neg hk]
              rw [hcast, ihn (fun k => u k.castSucc) v']
              simp only [powRing, mul_oneK]
        exact hgen N (fun i => MvPoly.eval (g i) x) j
      by_cases hD0 : D = 0
      · subst hD0
        rw [boxSum_zero K N 0 _ (fun α hα => by
          have hα0 : totalDeg α = 0 := by
            unfold totalDeg
            have hz : ∀ (m : Nat) (f : Fin m → Nat), (∀ k, f k = 0) → finSum 0 (· + ·) m f = 0 := by
              intro m; induction m with
              | zero => intro _ _; rfl
              | succ m ihm => intro f hf; simp only [finSum, ihm _ (fun k => hf k.castSucc), hf (Fin.last m)]
            exact hz N α (fun i => by have := hα i; omega)
          rw [if_neg (by omega)])]
        apply finSum_zero K; intro j
        rw [MvPoly.eval_smul, hD (unitExp N j) (by rw [htot_unit j]; omega), zero_mulK]
      · have hD1 : 1 ≤ D := by omega
        -- Rewrite LHS as a double sum `∑_j boxSum (if α = unitExp j ...)` and swap
        have hsingle : ∀ j : Fin N,
            MvPoly.eval (MvPoly.smul (R.coeff (unitExp N j)) (g j)) x =
            boxSum K.zero K.add N D (fun α =>
              if α = unitExp N j then K.mul (R.coeff α) (MvPoly.evalMonomial K (fun i => MvPoly.eval (g i) x) α) else K.zero) := by
          intro j
          rw [boxSum_single K (unitExp N j) (fun i => by dsimp only [unitExp]; split <;> omega) _
            (fun α _ hne => by rw [if_neg hne])]
          rw [if_pos rfl, MvPoly.eval_smul, hmon_unit j]
        rw [finSum_congr K hsingle]
        have hswap_fb : ∀ (L : Nat) (F : Fin L → (Fin N → Nat) → K.Carrier),
            finSum K.zero K.add L (fun j => boxSum K.zero K.add N D (F j)) =
            boxSum K.zero K.add N D (fun α => finSum K.zero K.add L (fun j => F j α)) := by
          intro L; induction L with
          | zero => intro F; simp only [finSum]; exact (boxSum_zero K N D _ (fun _ _ => rfl)).symm
          | succ L ihL =>
            intro F; simp only [finSum]; rw [ihL]
            have hadd : ∀ (m : Nat) (f1 f2 : (Fin m → Nat) → K.Carrier),
                K.add (boxSum K.zero K.add m D f1) (boxSum K.zero K.add m D f2) =
                boxSum K.zero K.add m D (fun e => K.add (f1 e) (f2 e)) := by
              intro m; induction m with
              | zero => intro f1 f2; rfl
              | succ m ihm =>
                intro f1 f2; simp only [boxSum]; rw [← finSum_add K]
                apply finSum_congr K; intro k; exact ihm _ _
            exact hadd N _ _
        rw [hswap_fb N]
        apply boxSum_congr K; intro α _
        by_cases h1 : totalDeg α = 1
        · rw [if_pos h1]
          have hex1 : ∃ j0 : Fin N, α = unitExp N j0 := by
            have hgen : ∀ (n : Nat) (u : Fin n → Nat), finSum 0 (· + ·) n u = 1 → ∃ j0 : Fin n, u = unitExp n j0 := by
              intro n; induction n with
              | zero => intro u hu; simp only [finSum] at hu; omega
              | succ n ihn =>
                intro u hu; simp only [finSum] at hu
                by_cases hlast : u (Fin.last n) = 1
                · refine ⟨Fin.last n, funext fun i => ?_⟩
                  dsimp only [unitExp]
                  cases i using Fin.lastCases with
                  | last => rw [if_pos rfl]; exact hlast
                  | cast i' =>
                    rw [if_neg (fin_castSucc_ne_last i')]
                    have hsum0 : finSum 0 (· + ·) n (fun k => u k.castSucc) = 0 := by omega
                    have hle : ∀ (m : Nat) (f : Fin m → Nat) (k : Fin m), f k ≤ finSum 0 (· + ·) m f := by
                      intro m; induction m with
                      | zero => intro _ k; exact Fin.elim0 k
                      | succ m ihm =>
                        intro f k; simp only [finSum]
                        cases k using Fin.lastCases with
                        | last => omega
                        | cast k' => have := ihm (fun j => f j.castSucc) k'; omega
                    have := hle n (fun k => u k.castSucc) i'; omega
                · have hlast0 : u (Fin.last n) = 0 := by omega
                  obtain ⟨j', hj'⟩ := ihn (fun k => u k.castSucc) (by omega)
                  refine ⟨j'.castSucc, funext fun i => ?_⟩
                  dsimp only [unitExp]
                  cases i using Fin.lastCases with
                  | last => rw [if_neg (Ne.symm (fin_castSucc_ne_last j'))]; exact hlast0
                  | cast i' =>
                    have hstep := congrFun hj' i'; dsimp only [unitExp] at hstep
                    by_cases hi : i' = j'
                    · rw [if_pos hi] at hstep; rw [if_pos (congrArg Fin.castSucc hi)]; exact hstep
                    · rw [if_neg hi] at hstep; rw [if_neg (fun h => hi (Fin.castSucc_inj.mp h))]; exact hstep
            exact hgen N α h1
          obtain ⟨j0, rfl⟩ := hex1
          rw [finSum_single K j0 _ (fun j hj => by
            rw [if_neg (fun heq => hj (by
              have h := congrFun heq j0; dsimp only [unitExp] at h; rw [if_pos rfl] at h
              by_cases hjj : j0 = j
              · exact hjj.symm
              · rw [if_neg hjj] at h; omega))])]
          rw [if_pos rfl]
        · rw [if_neg h1]
          apply finSum_zero K; intro j
          rw [if_neg (fun heq => h1 (by rw [heq, htot_unit j]))]
    rw [hlin]
    have hadd : ∀ (m : Nat) (f1 f2 : (Fin m → Nat) → K.Carrier),
        K.add (boxSum K.zero K.add m D f1) (boxSum K.zero K.add m D f2) =
        boxSum K.zero K.add m D (fun e => K.add (f1 e) (f2 e)) := by
      intro m; induction m with
      | zero => intro f1 f2; rfl
      | succ m ihm =>
        intro f1 f2; simp only [boxSum]; rw [← finSum_add K]
        apply finSum_congr K; intro k; exact ihm _ _
    rw [hadd N]
    apply boxSum_congr K; intro α _
    by_cases h2 : 2 ≤ totalDeg α
    · rw [if_neg (by omega), if_pos h2, K.zero_add, MvPoly.eval_smul, MvPoly.eval_finProd]
      congr 1
      unfold MvPoly.evalMonomial
      have hcongr : ∀ (n : Nat) (f1 f2 : Fin n → K.Carrier), (∀ j, f1 j = f2 j) →
          finProd K.one K.mul n f1 = finProd K.one K.mul n f2 := by
        intro n; induction n with
        | zero => intro _ _ _; rfl
        | succ n ihn => intro f1 f2 hf12; simp only [finProd, ihn _ _ (fun j => hf12 j.castSucc), hf12 (Fin.last n)]
      exact hcongr N _ _ (fun j => (MvPoly.eval_powRing K (g j) (α j) x).symm)
    · by_cases h1 : totalDeg α = 1
      · rw [if_pos h1, if_neg h2, MvPoly.eval_zero, add_zeroK]
      · have h0' : totalDeg α = 0 := by omega
        have hα0 : α = fun _ => 0 := by
          funext i
          have hle : ∀ (m : Nat) (f : Fin m → Nat) (k : Fin m), f k ≤ finSum 0 (· + ·) m f := by
            intro m; induction m with
            | zero => intro _ k; exact Fin.elim0 k
            | succ m ihm =>
              intro f k; simp only [finSum]
              cases k using Fin.lastCases with
              | last => omega
              | cast k' => have := ihm (fun j => f j.castSucc) k'; omega
          have := hle N α i; unfold totalDeg at h0'; omega
        rw [if_neg h1, if_neg h2, hα0, hR0, zero_mulK, MvPoly.eval_zero, add_zeroK]

private theorem inv11_coeff_zero (k : Fin 11) : (inv11 K k).coeff (fun _ => 0) = K.zero := by
  apply inv11_isMHom K k (fun _ => 0)
  intro ⟨h0, h1, h2, h3⟩
  match k with
  | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ | ⟨8,_⟩ | ⟨9,_⟩ | ⟨10,_⟩ =>
    simp only [mdeg0, mdeg1, mdeg2, mdeg3, invDeg11] at h0 h1 h2 h3; omega

/-- Helper: deduplicate a list using `Classical.decEq`. -/
private def dedupList {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => if x ∈ dedupList xs then dedupList xs else x :: dedupList xs

private theorem mem_dedupList {α : Type} [DecidableEq α] (l : List α) (x : α) :
    x ∈ dedupList l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedupList]
  | cons y ys ih =>
    simp only [dedupList]
    by_cases h : y ∈ dedupList ys
    · rw [if_pos h, ih]; constructor
      · intro hx; exact List.mem_cons_of_mem y hx
      · intro hx; rcases List.mem_cons.mp hx with rfl | hmem
        · exact ih.mp h
        · exact hmem
    · rw [if_neg h, List.mem_cons, List.mem_cons, ih]

private theorem nodup_dedupList {α : Type} [DecidableEq α] (l : List α) :
    (dedupList l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons y ys ih =>
    simp only [dedupList]
    by_cases h : y ∈ dedupList ys
    · rw [if_pos h]; exact ih
    · rw [if_neg h]; exact List.nodup_cons.mpr ⟨h, ih⟩

private theorem list_get_inj_of_nodup {α : Type} {l : List α} (hnd : l.Nodup)
    {i j : Nat} (hi : i < l.length) (hj : j < l.length) (heq : l[i] = l[j]) : i = j := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        exfalso; apply hnd.1
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        rw [heq]; exact List.getElem_mem (by simp at hj; omega)
    | succ i' =>
      cases j with
      | zero =>
        exfalso; apply hnd.1
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        rw [← heq]; exact List.getElem_mem (by simp at hi; omega)
      | succ j' =>
        simp only [List.getElem_cons_succ] at heq
        exact congrArg Nat.succ (ih hnd.2 (by simp at hi; omega) (by simp at hj; omega) heq)

private theorem mem_iff_exists_fin {α : Type} (l : List α) (x : α) (hx : x ∈ l) :
    ∃ j : Fin l.length, l[j.val] = x := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact ⟨⟨0, by simp⟩, rfl⟩
    · obtain ⟨⟨j, hj⟩, hjval⟩ := ih hmem
      exact ⟨⟨j + 1, by simp; omega⟩, hjval⟩

/-- **Final contradiction (`|I| ≥ 11` vs `|I| ≤ 10`)**: `IsPauliPolyAlg K im` is impossible. -/
private theorem pauliPolyAlg_contradiction (im : K.Carrier) (him : K.mul im im = K.neg K.one) :
    ¬ IsPauliPolyAlg K im := by
  classical
  rintro ⟨I, gen, hgen, hind⟩
  -- For each of the 11 invariants, extract its generator tuple and polynomial
  have hrep : ∀ k : Fin 11, ∃ (m : Nat) (idx : Fin m → I) (P : MvPoly K m),
      inv11 K k = MvPoly.evalSubst P (fun j => (gen (idx j)).val) :=
    fun k => hgen ⟨inv11 K k, inv11_pauliInv K im him k⟩
  let mK : Fin 11 → Nat := fun k => Classical.choose (hrep k)
  let idxK : (k : Fin 11) → Fin (mK k) → I := fun k => Classical.choose (Classical.choose_spec (hrep k))
  let PK : (k : Fin 11) → MvPoly K (mK k) := fun k => Classical.choose (Classical.choose_spec (Classical.choose_spec (hrep k)))
  have hPK : ∀ k : Fin 11, inv11 K k = MvPoly.evalSubst (PK k) (fun j => (gen (idxK k j)).val) :=
    fun k => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hrep k)))
  -- Collect all used generator indices into a deduplicated list `L : List I`
  let allRaw : List I := (List.finRange 11).flatMap (fun k => (List.finRange (mK k)).map (idxK k))
  let L : List I := dedupList allRaw
  have hL_nodup : L.Nodup := nodup_dedupList allRaw
  have hL_mem : ∀ (k : Fin 11) (j : Fin (mK k)), idxK k j ∈ L := by
    intro k j
    rw [mem_dedupList]
    exact List.mem_flatMap.mpr ⟨k, List.mem_finRange k, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩
  -- Upper bound: `L.length ≤ 10` (otherwise `L` yields 11 distinct generators, contradicting `pauliPolyAlg_no_11_gens`)
  let N : Nat := L.length
  have hN_lt : N < 11 := by
    by_contra hge
    have h11 : 11 ≤ L.length := by omega
    let idx11 : Fin 11 → I := fun j => L[j.val]'(by omega)
    have hinj11 : Function.Injective idx11 := fun i j hij =>
      Fin.ext (list_get_inj_of_nodup hL_nodup (by omega) (by omega) hij)
    exact pauliPolyAlg_no_11_gens K im him gen hind ⟨idx11, hinj11⟩
  -- Shifted generators `g' : Fin N → MvPoly K 16` in `m₀`
  let g : Fin N → MvPoly K 16 := fun j => (gen (L[j.val]'j.isLt)).val
  let c0 : Fin N → K.Carrier := fun j => (g j).coeff (fun _ => 0)
  let g' : Fin N → MvPoly K 16 := fun j => MvPoly.add (g j) (MvPoly.const K 16 (K.neg (c0 j)))
  have hg'_inM0 : ∀ j : Fin N, InM0 K im (g' j) := by
    intro j
    refine ⟨pauliInv_add K im (gen (L[j.val]'j.isLt)).property (pauliInv_const K im _), ?_⟩
    dsimp only [g', MvPoly.add, MvPoly.const, c0]
    have htd0 : totalDeg (fun _ : Fin 16 => 0) = 0 := rfl; rw [if_pos htd0, K.add_neg]
  -- Express each `inv11 K k` as `MvPoly.evalSubst (RK k) g'`
  let posK : (k : Fin 11) → Fin (mK k) → Fin N := fun k j => Classical.choose (mem_iff_exists_fin L (idxK k j) (hL_mem k j))
  have hposK : ∀ k j, L[(posK k j).val]'(posK k j).isLt = idxK k j :=
    fun k j => Classical.choose_spec (mem_iff_exists_fin L (idxK k j) (hL_mem k j))
  let RK : Fin 11 → MvPoly K N := fun k =>
    MvPoly.evalSubst (PK k) (fun j => MvPoly.add (MvPoly.X K N (posK k j)) (MvPoly.const K N (c0 (posK k j))))
  have hRK : ∀ k : Fin 11, inv11 K k = MvPoly.evalSubst (RK k) g' := by
    intro k
    rw [hPK k]
    apply MvPoly.eq_of_eval_eq K; intro x
    rw [MvPoly.eval_evalSubst, MvPoly.eval_evalSubst]
    dsimp only [RK]; rw [MvPoly.eval_evalSubst]
    congr 1; funext j
    rw [MvPoly.eval_add, MvPoly.eval_X, MvPoly.eval_const]
    dsimp only [g']
    rw [MvPoly.eval_add, MvPoly.eval_const, K.add_assoc, K.add_comm (K.neg _), K.add_neg, add_zeroK]
    dsimp only [g]; rw [hposK k j]
  -- Decompose each `inv11 K k` mod `m₀²`
  have hdec : ∀ k : Fin 11, ∃ h : MvPoly K 16, InM0Sq K im h ∧
      inv11 K k = MvPoly.add (finSum (MvPoly.zero K 16) MvPoly.add N
        (fun j => MvPoly.smul ((RK k).coeff (unitExp N j)) (g' j))) h := by
    intro k
    have h0 : (MvPoly.evalSubst (RK k) g').coeff (fun _ => 0) = K.zero := by
      rw [← hRK k]; exact inv11_coeff_zero K k
    obtain ⟨h, hhsq, hheq⟩ := evalSubst_decomp_inM0Sq K im (RK k) g' hg'_inM0 h0
    exact ⟨h, hhsq, by rw [hRK k]; exact hheq⟩
  let hK : Fin 11 → MvPoly K 16 := fun k => Classical.choose (hdec k)
  have hhK_sq : ∀ k : Fin 11, InM0Sq K im (hK k) := fun k => (Classical.choose_spec (hdec k)).1
  have hhK_eq : ∀ k : Fin 11, inv11 K k = MvPoly.add (finSum (MvPoly.zero K 16) MvPoly.add N
      (fun j => MvPoly.smul ((RK k).coeff (unitExp N j)) (g' j))) (hK k) :=
    fun k => (Classical.choose_spec (hdec k)).2
  -- Linear dependence among the 11 linear parts in `K^N` (`N < 11`)
  obtain ⟨lam, ⟨k0, hlam0⟩, hlin0⟩ :=
    exists_nontrivial_lincomb K N 11 hN_lt (fun k j => (RK k).coeff (unitExp N j))
  -- Build `F = ∑_{k : Fin 11} lam k • inv11 K k`, show `F ∈ m₀²`
  let F : MvPoly K 16 := finSum (MvPoly.zero K 16) MvPoly.add 11 (fun k => MvPoly.smul (lam k) (inv11 K k))
  have hF_eq : F = finSum (MvPoly.zero K 16) MvPoly.add 11 (fun k => MvPoly.smul (lam k) (hK k)) := by
    apply MvPoly.eq_of_eval_eq K; intro x
    dsimp only [F]
    rw [MvPoly.eval_finSum, MvPoly.eval_finSum]
    have hstep : ∀ k : Fin 11,
        MvPoly.eval (MvPoly.smul (lam k) (inv11 K k)) x =
        K.add (finSum K.zero K.add N (fun j => K.mul (K.mul (lam k) ((RK k).coeff (unitExp N j))) (MvPoly.eval (g' j) x)))
              (MvPoly.eval (MvPoly.smul (lam k) (hK k)) x) := by
      intro k
      rw [hhK_eq k, MvPoly.eval_smul, MvPoly.eval_add, K.left_distrib, MvPoly.eval_finSum, finSum_mul_left K, MvPoly.eval_smul]
      congr 1; apply finSum_congr K; intro j
      rw [MvPoly.eval_smul, ← K.mul_assoc]
    rw [finSum_congr K hstep, finSum_add K, finSum_commB K]
    have hlinz : finSum K.zero K.add N (fun j => finSum K.zero K.add 11 (fun k =>
        K.mul (K.mul (lam k) ((RK k).coeff (unitExp N j))) (MvPoly.eval (g' j) x))) = K.zero := by
      apply finSum_zero K; intro j
      rw [← finSum_mul_rightB K, hlin0 j, zero_mulK]
    rw [hlinz, K.zero_add]
  have hF_sq : InM0Sq K im F := by
    rw [hF_eq]
    exact inM0Sq_finSum K im _ (fun k => inM0Sq_smul K im (lam k) (hhK_sq k))
  -- Project `F' = (lam k0)⁻¹ • F ∈ m₀²` onto `invDeg11 k0`: we get `inv11 K k0`, contradiction!
  let F' : MvPoly K 16 := MvPoly.smul (K.inv (lam k0)) F
  have hF'_sq : InM0Sq K im F' := inM0Sq_smul K im (K.inv (lam k0)) hF_sq
  have hproj : projMDeg K (invDeg11 k0).1 (invDeg11 k0).2.1 (invDeg11 k0).2.2.1 (invDeg11 k0).2.2.2 F' = inv11 K k0 := by
    dsimp only [F', F]
    rw [projMDeg_smul K, projMDeg_finSum K]
    have hdeg_inj : ∀ k : Fin 11, k ≠ k0 →
        ¬ ((invDeg11 k0).1 = (invDeg11 k).1 ∧ (invDeg11 k0).2.1 = (invDeg11 k).2.1 ∧
           (invDeg11 k0).2.2.1 = (invDeg11 k).2.2.1 ∧ (invDeg11 k0).2.2.2 = (invDeg11 k).2.2.2) := by
      intro k hk hEq
      apply hk
      match k, k0 with
      | ⟨0,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨2,_⟩ | ⟨3,_⟩, ⟨3,_⟩ | ⟨4,_⟩, ⟨4,_⟩
      | ⟨5,_⟩, ⟨5,_⟩ | ⟨6,_⟩, ⟨6,_⟩ | ⟨7,_⟩, ⟨7,_⟩ | ⟨8,_⟩, ⟨8,_⟩ | ⟨9,_⟩, ⟨9,_⟩ | ⟨10,_⟩, ⟨10,_⟩ => rfl
      | ⟨0,_⟩, ⟨1,_⟩ | ⟨0,_⟩, ⟨2,_⟩ | ⟨0,_⟩, ⟨3,_⟩ | ⟨0,_⟩, ⟨4,_⟩ | ⟨0,_⟩, ⟨5,_⟩ | ⟨0,_⟩, ⟨6,_⟩ | ⟨0,_⟩, ⟨7,_⟩ | ⟨0,_⟩, ⟨8,_⟩ | ⟨0,_⟩, ⟨9,_⟩ | ⟨0,_⟩, ⟨10,_⟩
      | ⟨1,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨2,_⟩ | ⟨1,_⟩, ⟨3,_⟩ | ⟨1,_⟩, ⟨4,_⟩ | ⟨1,_⟩, ⟨5,_⟩ | ⟨1,_⟩, ⟨6,_⟩ | ⟨1,_⟩, ⟨7,_⟩ | ⟨1,_⟩, ⟨8,_⟩ | ⟨1,_⟩, ⟨9,_⟩ | ⟨1,_⟩, ⟨10,_⟩
      | ⟨2,_⟩, ⟨0,_⟩ | ⟨2,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨3,_⟩ | ⟨2,_⟩, ⟨4,_⟩ | ⟨2,_⟩, ⟨5,_⟩ | ⟨2,_⟩, ⟨6,_⟩ | ⟨2,_⟩, ⟨7,_⟩ | ⟨2,_⟩, ⟨8,_⟩ | ⟨2,_⟩, ⟨9,_⟩ | ⟨2,_⟩, ⟨10,_⟩
      | ⟨3,_⟩, ⟨0,_⟩ | ⟨3,_⟩, ⟨1,_⟩ | ⟨3,_⟩, ⟨2,_⟩ | ⟨3,_⟩, ⟨4,_⟩ | ⟨3,_⟩, ⟨5,_⟩ | ⟨3,_⟩, ⟨6,_⟩ | ⟨3,_⟩, ⟨7,_⟩ | ⟨3,_⟩, ⟨8,_⟩ | ⟨3,_⟩, ⟨9,_⟩ | ⟨3,_⟩, ⟨10,_⟩
      | ⟨4,_⟩, ⟨0,_⟩ | ⟨4,_⟩, ⟨1,_⟩ | ⟨4,_⟩, ⟨2,_⟩ | ⟨4,_⟩, ⟨3,_⟩ | ⟨4,_⟩, ⟨5,_⟩ | ⟨4,_⟩, ⟨6,_⟩ | ⟨4,_⟩, ⟨7,_⟩ | ⟨4,_⟩, ⟨8,_⟩ | ⟨4,_⟩, ⟨9,_⟩ | ⟨4,_⟩, ⟨10,_⟩
      | ⟨5,_⟩, ⟨0,_⟩ | ⟨5,_⟩, ⟨1,_⟩ | ⟨5,_⟩, ⟨2,_⟩ | ⟨5,_⟩, ⟨3,_⟩ | ⟨5,_⟩, ⟨4,_⟩ | ⟨5,_⟩, ⟨6,_⟩ | ⟨5,_⟩, ⟨7,_⟩ | ⟨5,_⟩, ⟨8,_⟩ | ⟨5,_⟩, ⟨9,_⟩ | ⟨5,_⟩, ⟨10,_⟩
      | ⟨6,_⟩, ⟨0,_⟩ | ⟨6,_⟩, ⟨1,_⟩ | ⟨6,_⟩, ⟨2,_⟩ | ⟨6,_⟩, ⟨3,_⟩ | ⟨6,_⟩, ⟨4,_⟩ | ⟨6,_⟩, ⟨5,_⟩ | ⟨6,_⟩, ⟨7,_⟩ | ⟨6,_⟩, ⟨8,_⟩ | ⟨6,_⟩, ⟨9,_⟩ | ⟨6,_⟩, ⟨10,_⟩
      | ⟨7,_⟩, ⟨0,_⟩ | ⟨7,_⟩, ⟨1,_⟩ | ⟨7,_⟩, ⟨2,_⟩ | ⟨7,_⟩, ⟨3,_⟩ | ⟨7,_⟩, ⟨4,_⟩ | ⟨7,_⟩, ⟨5,_⟩ | ⟨7,_⟩, ⟨6,_⟩ | ⟨7,_⟩, ⟨8,_⟩ | ⟨7,_⟩, ⟨9,_⟩ | ⟨7,_⟩, ⟨10,_⟩
      | ⟨8,_⟩, ⟨0,_⟩ | ⟨8,_⟩, ⟨1,_⟩ | ⟨8,_⟩, ⟨2,_⟩ | ⟨8,_⟩, ⟨3,_⟩ | ⟨8,_⟩, ⟨4,_⟩ | ⟨8,_⟩, ⟨5,_⟩ | ⟨8,_⟩, ⟨6,_⟩ | ⟨8,_⟩, ⟨7,_⟩ | ⟨8,_⟩, ⟨9,_⟩ | ⟨8,_⟩, ⟨10,_⟩
      | ⟨9,_⟩, ⟨0,_⟩ | ⟨9,_⟩, ⟨1,_⟩ | ⟨9,_⟩, ⟨2,_⟩ | ⟨9,_⟩, ⟨3,_⟩ | ⟨9,_⟩, ⟨4,_⟩ | ⟨9,_⟩, ⟨5,_⟩ | ⟨9,_⟩, ⟨6,_⟩ | ⟨9,_⟩, ⟨7,_⟩ | ⟨9,_⟩, ⟨8,_⟩ | ⟨9,_⟩, ⟨10,_⟩
      | ⟨10,_⟩, ⟨0,_⟩ | ⟨10,_⟩, ⟨1,_⟩ | ⟨10,_⟩, ⟨2,_⟩ | ⟨10,_⟩, ⟨3,_⟩ | ⟨10,_⟩, ⟨4,_⟩ | ⟨10,_⟩, ⟨5,_⟩ | ⟨10,_⟩, ⟨6,_⟩ | ⟨10,_⟩, ⟨7,_⟩ | ⟨10,_⟩, ⟨8,_⟩ | ⟨10,_⟩, ⟨9,_⟩ =>
        simp only [invDeg11] at hEq; omega
    apply MvPoly.eq_of_eval_eq K; intro x
    rw [MvPoly.eval_smul, MvPoly.eval_finSum]
    rw [finSum_single K k0 _ (fun k hk => by
      rw [projMDeg_smul K, projMDeg_zero_of_ne K _ _ _ _ _ _ _ _ _ (inv11_isMHom K k) (hdeg_inj k hk),
          MvPoly.eval_smul, MvPoly.eval_zero, mul_zeroK])]
    rw [projMDeg_smul K, projMDeg_of_isMHom K _ _ _ _ _ (inv11_isMHom K k0),
        MvPoly.eval_smul, ← K.mul_assoc, K.mul_comm (K.inv (lam k0)), K.mul_inv (lam k0) hlam0, K.one_mul]
  exact inv11_not_proj_inM0Sq K im him k0 F' hF'_sq hproj

end LowerBoundB

/-! ### Section 5: Main Theorem -/

private theorem main_proof :
    ∀ K : AlgClosedCharZeroField, ¬ IsPolynomialAlgebra K := by
  intro K hpoly
  -- Extract a square root `im` of `-1` from `K.algClosed` applied to `1 + 0·X + X²`
  obtain ⟨im, him0⟩ := K.algClosed [K.one, K.zero] (by simp)
  have him : K.mul im im = K.neg K.one := by
    simp only [List.cons_append, List.nil_append, evalList, mul_zeroK, add_zeroK, K.zero_add, mul_oneK] at him0
    have h1 := congrArg (fun z => K.add z (K.neg K.one)) him0
    rw [K.add_comm K.one, K.add_assoc, K.add_neg, add_zeroK, K.zero_add] at h1
    exact h1
  exact pauliPolyAlg_contradiction K im him (isPolyAlg_imp_pauli K im him hpoly)

end OMA.S_mo_325520

theorem OMA.solution : type_of% @OMA.S_mo_325520.main :=
  OMA.S_mo_325520.main_proof
