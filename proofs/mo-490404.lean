import OMAStatements.S_mo_490404

namespace OMA.P_mo_490404

open OMA.S_mo_490404

section RingAndSumLemmas

variable {R : Type} (cR : CommRingHalf R)

private theorem add_zero (a : R) : cR.add a cR.zero = a := by
  rw [cR.add_comm, cR.zero_add]

private theorem add_left_comm (a b c : R) :
    cR.add a (cR.add b c) = cR.add b (cR.add a c) := by
  rw [← cR.add_assoc, cR.add_comm a b, cR.add_assoc]

private theorem add_right_comm (a b c : R) :
    cR.add (cR.add a b) c = cR.add (cR.add a c) b := by
  rw [cR.add_assoc, cR.add_comm b c, ← cR.add_assoc]

private theorem neg_add_cancel (a : R) : cR.add (cR.neg a) a = cR.zero := by
  rw [cR.add_comm, cR.add_neg_cancel]

private theorem add_neg_cancel_right (a b : R) : cR.add (cR.add a b) (cR.neg b) = a := by
  rw [cR.add_assoc, cR.add_neg_cancel, add_zero]

private theorem neg_add_cancel_right (a b : R) : cR.add (cR.add a (cR.neg b)) b = a := by
  rw [cR.add_assoc, neg_add_cancel, add_zero]

private theorem neg_unique {a b : R} (h : cR.add a b = cR.zero) : b = cR.neg a := by
  have h1 := congrArg (fun x => cR.add (cR.neg a) x) h
  simpa only [← cR.add_assoc, neg_add_cancel, cR.zero_add, add_zero] using h1

private theorem neg_zero : cR.neg cR.zero = cR.zero :=
  (neg_unique cR (cR.zero_add cR.zero)).symm

private theorem neg_neg (a : R) : cR.neg (cR.neg a) = a :=
  (neg_unique cR (neg_add_cancel cR a)).symm

private theorem neg_add (a b : R) : cR.neg (cR.add a b) = cR.add (cR.neg a) (cR.neg b) := by
  symm
  apply neg_unique cR
  rw [cR.add_assoc, add_left_comm cR b (cR.neg a), ← cR.add_assoc, cR.add_neg_cancel, cR.zero_add,
      cR.add_neg_cancel]

private theorem mul_zero (a : R) : cR.mul a cR.zero = cR.zero := by
  have h : cR.add (cR.mul a cR.zero) (cR.mul a cR.zero) = cR.mul a cR.zero := by
    rw [← cR.left_distrib, cR.zero_add]
  have h2 := congrArg (fun x => cR.add x (cR.neg (cR.mul a cR.zero))) h
  simpa only [cR.add_assoc, cR.add_neg_cancel, add_zero] using h2

private theorem zero_mul (a : R) : cR.mul cR.zero a = cR.zero := by
  rw [cR.mul_comm, mul_zero]

private theorem right_distrib (a b c : R) :
    cR.mul (cR.add a b) c = cR.add (cR.mul a c) (cR.mul b c) := by
  rw [cR.mul_comm, cR.left_distrib, cR.mul_comm c a, cR.mul_comm c b]

private theorem mul_neg (a b : R) : cR.mul a (cR.neg b) = cR.neg (cR.mul a b) := by
  apply neg_unique cR
  rw [← cR.left_distrib, cR.add_neg_cancel, mul_zero]

private theorem neg_mul (a b : R) : cR.mul (cR.neg a) b = cR.neg (cR.mul a b) := by
  rw [cR.mul_comm, mul_neg, cR.mul_comm]

private theorem sub_zero (a : R) : sub cR a cR.zero = a := by
  unfold sub; rw [neg_zero, add_zero]

private theorem sub_self (a : R) : sub cR a a = cR.zero :=
  cR.add_neg_cancel a

private theorem neg_sub (a b : R) : cR.neg (sub cR a b) = sub cR b a := by
  unfold sub; rw [neg_add, neg_neg, cR.add_comm]

private theorem mul_sub (a b c : R) :
    cR.mul a (sub cR b c) = sub cR (cR.mul a b) (cR.mul a c) := by
  unfold sub; rw [cR.left_distrib, mul_neg]

private theorem eq_of_sub_eq_zero {a b : R} (h : sub cR a b = cR.zero) : a = b := by
  have h1 := congrArg (fun x => cR.add x b) h
  simpa only [sub, neg_add_cancel_right, cR.zero_add] using h1

private theorem eq_zero_of_eq_neg {a : R} (h : a = cR.neg a) : a = cR.zero := by
  have h1 : cR.add a a = cR.zero := by
    have := congrArg (fun x => cR.add a x) h
    simpa only [cR.add_neg_cancel] using this
  have h2 : cR.mul (cR.add cR.one cR.one) a = cR.zero := by
    rw [right_distrib, cR.one_mul, h1]
  have h3 := congrArg (fun x => cR.mul cR.half x) h2
  rw [← cR.mul_assoc, cR.mul_comm cR.half, cR.two_mul_half, cR.one_mul, mul_zero] at h3
  exact h3

private theorem half_mul_two_mul (a : R) :
    cR.mul cR.half (cR.add a a) = a := by
  have h : cR.add a a = cR.mul (cR.add cR.one cR.one) a := by
    rw [right_distrib, cR.one_mul]
  rw [h, ← cR.mul_assoc, cR.mul_comm cR.half, cR.two_mul_half, cR.one_mul]

private theorem altSign_succ (m : Nat) :
    altSign cR (m + 1) = cR.neg (altSign cR m) := by
  unfold altSign
  have h : (m + 1) % 2 = 0 ↔ m % 2 ≠ 0 := by omega
  by_cases hm : m % 2 = 0
  · have hm1 : (m + 1) % 2 ≠ 0 := by omega
    simp [hm, hm1]
  · have hm1 : (m + 1) % 2 = 0 := by omega
    simp [hm, hm1, neg_neg]

private theorem altSign_mul_self (m : Nat) :
    cR.mul (altSign cR m) (altSign cR m) = cR.one := by
  unfold altSign
  by_cases hm : m % 2 = 0
  · simp [hm, cR.one_mul]
  · simp [hm, neg_mul, mul_neg, neg_neg, cR.one_mul]

private theorem finSum_congr {n : Nat} {f g : Fin n → R} (h : ∀ i, f i = g i) :
    finSum cR f = finSum cR g := by
  have hfg : f = g := funext h
  rw [hfg]

private theorem finSum_zero {n : Nat} : finSum cR (fun _ : Fin n => cR.zero) = cR.zero := by
  unfold finSum
  generalize List.finRange n = l
  induction l with
  | nil => rfl
  | cons _ _ ih => simp only [List.foldr_cons]; rw [ih, cR.zero_add]

private theorem finSum_add {n : Nat} (f g : Fin n → R) :
    finSum cR (fun i => cR.add (f i) (g i)) = cR.add (finSum cR f) (finSum cR g) := by
  unfold finSum
  generalize List.finRange n = l
  induction l with
  | nil => symm; exact cR.zero_add _
  | cons i t ih =>
    simp only [List.foldr_cons]
    rw [ih, cR.add_assoc, ← cR.add_assoc (g i), cR.add_comm (g i), cR.add_assoc, ← cR.add_assoc]

private theorem finSum_neg {n : Nat} (f : Fin n → R) :
    finSum cR (fun i => cR.neg (f i)) = cR.neg (finSum cR f) := by
  unfold finSum
  generalize List.finRange n = l
  induction l with
  | nil => symm; exact neg_zero cR
  | cons i t ih => simp only [List.foldr_cons]; rw [ih, neg_add]

private theorem finSum_sub {n : Nat} (f g : Fin n → R) :
    finSum cR (fun i => sub cR (f i) (g i)) = sub cR (finSum cR f) (finSum cR g) := by
  unfold sub
  rw [finSum_add, finSum_neg]

private theorem finSum_mul_left {n : Nat} (a : R) (f : Fin n → R) :
    cR.mul a (finSum cR f) = finSum cR (fun i => cR.mul a (f i)) := by
  unfold finSum
  generalize List.finRange n = l
  induction l with
  | nil => exact mul_zero cR a
  | cons i t ih => simp only [List.foldr_cons]; rw [cR.left_distrib, ih]

private theorem finSum_mul_right {n : Nat} (f : Fin n → R) (a : R) :
    cR.mul (finSum cR f) a = finSum cR (fun i => cR.mul (f i) a) := by
  rw [cR.mul_comm, finSum_mul_left]
  apply finSum_congr; intro i; exact cR.mul_comm a (f i)

private theorem finSum_comm {n m : Nat} (f : Fin n → Fin m → R) :
    finSum cR (fun i => finSum cR (fun j => f i j)) =
      finSum cR (fun j => finSum cR (fun i => f i j)) := by
  unfold finSum
  generalize List.finRange n = ln
  induction ln with
  | nil =>
    generalize List.finRange m = lm
    induction lm with
    | nil => rfl
    | cons j t ih =>
      simp only [List.foldr_nil, List.foldr_cons] at ih ⊢
      rw [← ih, cR.zero_add]
  | cons i t ih =>
    simp only [List.foldr_cons]
    rw [ih]
    clear ih
    generalize List.finRange m = lm
    induction lm with
    | nil => exact cR.zero_add _
    | cons j s ihs =>
      simp only [List.foldr_cons] at ihs ⊢
      rw [← ihs, cR.add_assoc, cR.add_assoc,
          add_left_comm cR (s.foldr (fun k acc => cR.add (f i k) acc) cR.zero)]

private theorem finSum_succ {n : Nat} (f : Fin (n + 1) → R) :
    finSum cR f = cR.add (f ⟨0, Nat.zero_lt_succ n⟩) (finSum cR fun i : Fin n => f i.succ) := by
  unfold finSum
  rw [List.finRange_succ, List.foldr_cons, List.foldr_map]
  rfl

private theorem finSum_const {n : Nat} (a : R) :
    finSum cR (fun _ : Fin n => a) = cR.mul (ofNat cR n) a := by
  induction n with
  | zero => simp [finSum, ofNat, zero_mul]
  | succ k ih =>
    rw [finSum_succ, ih]
    simp only [ofNat, right_distrib, cR.one_mul, cR.add_comm]

private theorem finSum_ite_eq {n : Nat} (r : Fin n) (f : Fin n → R) :
    finSum cR (fun i : Fin n => if i = r then f i else cR.zero) = f r := by
  have hfold : ∀ (l : List (Fin n)), l.Nodup →
      l.foldr (fun i acc => cR.add (if i = r then f i else cR.zero) acc) cR.zero =
        if r ∈ l then f r else cR.zero := by
    intro l hnd
    induction l with
    | nil => rfl
    | cons i t ih =>
      have ⟨hit, htnd⟩ := List.nodup_cons.mp hnd
      simp only [List.foldr_cons, List.mem_cons]
      rw [ih htnd]
      by_cases hir : i = r
      · subst hir; simp [hit, add_zero]
      · have hri : r ≠ i := fun h => hir h.symm
        simp [hir, hri, cR.zero_add]
  unfold finSum
  rw [hfold (List.finRange n) (List.nodup_finRange n)]
  simp [List.mem_finRange]

private theorem finSum_ite_eq' {n : Nat} (r : Fin n) (f : Fin n → R) :
    finSum cR (fun i : Fin n => if r = i then f i else cR.zero) = f r := by
  rw [← finSum_ite_eq cR r f]
  apply finSum_congr; intro i
  by_cases hir : i = r
  · subst hir; simp
  · have hri : r ≠ i := fun h => hir h.symm
    simp [hir, hri]

private theorem finSum_bijection {n : Nat} (e : Fin n → Fin n) (eInv : Fin n → Fin n)
    (hL : ∀ i, eInv (e i) = i) (hR : ∀ i, e (eInv i) = i) (f : Fin n → R) :
    finSum cR (fun i => f (e i)) = finSum cR f := by
  have h1 : finSum cR (fun i => f (e i)) =
      finSum cR (fun i => finSum cR (fun j => if e i = j then f j else cR.zero)) := by
    apply finSum_congr; intro i
    rw [finSum_ite_eq' cR (e i) f]
  rw [h1, finSum_comm]
  apply finSum_congr; intro j
  have h2 : (fun i => if e i = j then f j else cR.zero) =
      (fun i => if i = eInv j then f j else cR.zero) := by
    funext i
    by_cases hij : i = eInv j
    · subst hij; simp [hR j]
    · have he : e i ≠ j := fun h => hij (by rw [← h, hL i])
      simp [hij, he]
  rw [h2]
  exact finSum_ite_eq cR (eInv j) (fun _ => f j)

private theorem tupleSum_congr {d k : Nat} {f g : (Fin k → Fin d) → R} (h : ∀ μ, f μ = g μ) :
    tupleSum cR d k f = tupleSum cR d k g := by
  have hfg : f = g := funext h
  rw [hfg]

private theorem tupleSum_add {d k : Nat} (f g : (Fin k → Fin d) → R) :
    tupleSum cR d k (fun μ => cR.add (f μ) (g μ)) =
      cR.add (tupleSum cR d k f) (tupleSum cR d k g) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [tupleSum]
    rw [← finSum_add]
    apply finSum_congr; intro i; exact ih _ _

private theorem tupleSum_neg {d k : Nat} (f : (Fin k → Fin d) → R) :
    tupleSum cR d k (fun μ => cR.neg (f μ)) = cR.neg (tupleSum cR d k f) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [tupleSum]
    rw [← finSum_neg]
    apply finSum_congr; intro i; exact ih _

private theorem tupleSum_mul_left {d k : Nat} (a : R) (f : (Fin k → Fin d) → R) :
    cR.mul a (tupleSum cR d k f) = tupleSum cR d k (fun μ => cR.mul a (f μ)) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [tupleSum]
    rw [finSum_mul_left]
    apply finSum_congr; intro i; exact ih _

private theorem tupleSum_finSum_comm {d k m : Nat} (f : (Fin k → Fin d) → Fin m → R) :
    tupleSum cR d k (fun μ => finSum cR (fun r => f μ r)) =
      finSum cR (fun r => tupleSum cR d k (fun μ => f μ r)) := by
  induction k with
  | zero => rfl
  | succ k' ih =>
    simp only [tupleSum]
    rw [← finSum_comm]
    apply finSum_congr; intro i; exact ih _

private theorem tupleSum_update_comm {d k : Nat} (r : Fin k) (f : (Fin k → Fin d) → Fin d → R) :
    tupleSum cR d k (fun μ => finSum cR fun σ => f (updateIdx μ r σ) (μ r)) =
      tupleSum cR d k (fun μ => finSum cR fun σ => f μ σ) := by
  induction k with
  | zero => exact Fin.elim0 r
  | succ k' ih =>
    rcases r with ⟨rv, hrv⟩
    cases rv with
    | zero =>
      simp only [tupleSum]
      have h1 : (finSum cR fun i : Fin d => tupleSum cR d k' fun μ =>
            finSum cR fun σ => f (updateIdx (consIdx i μ) ⟨0, hrv⟩ σ) (consIdx i μ ⟨0, hrv⟩)) =
          finSum cR fun i : Fin d => finSum cR fun σ =>
            tupleSum cR d k' fun μ => f (consIdx σ μ) i := by
        apply finSum_congr; intro i
        rw [tupleSum_finSum_comm]
        apply finSum_congr; intro σ
        apply tupleSum_congr; intro μ
        have hupd : updateIdx (consIdx i μ) ⟨0, hrv⟩ σ = consIdx σ μ := by
          funext s
          rcases s with ⟨sv, hsv⟩
          cases sv with
          | zero => rfl
          | succ s' =>
            have hne : (⟨s' + 1, hsv⟩ : Fin (k' + 1)) ≠ ⟨0, hrv⟩ := by
              intro h; exact Nat.succ_ne_zero s' (congrArg Fin.val h)
            simp [updateIdx, consIdx]
        rw [hupd]; rfl
      rw [h1, finSum_comm]
      apply finSum_congr; intro σ
      rw [← tupleSum_finSum_comm]
    | succ r' =>
      have hr' : r' < k' := Nat.lt_of_succ_lt_succ hrv
      simp only [tupleSum]
      apply finSum_congr; intro i
      have hsub : ∀ (μ : Fin k' → Fin d) (σ : Fin d),
          updateIdx (consIdx i μ) ⟨r' + 1, hrv⟩ σ = consIdx i (updateIdx μ ⟨r', hr'⟩ σ) := by
        intro μ σ; funext s
        rcases s with ⟨sv, hsv⟩
        cases sv with
        | zero =>
          have hne : (⟨0, hsv⟩ : Fin (k' + 1)) ≠ ⟨r' + 1, hrv⟩ := by
            intro h; exact Nat.succ_ne_zero r' (congrArg Fin.val h).symm
          simp [updateIdx, consIdx]
        | succ s' =>
          simp only [updateIdx, consIdx]
          by_cases hsr : s' = r'
          · subst hsr; simp
          · have h1 : (⟨s' + 1, hsv⟩ : Fin (k' + 1)) ≠ ⟨r' + 1, hrv⟩ :=
              fun h => hsr (Nat.succ.inj (congrArg Fin.val h))
            have h2 : (⟨s', Nat.lt_of_succ_lt_succ hsv⟩ : Fin k') ≠ ⟨r', hr'⟩ :=
              fun h => hsr (congrArg Fin.val h)
            simp [h1, h2]
      have hcongr : (fun μ => finSum cR fun σ =>
            f (updateIdx (consIdx i μ) ⟨r' + 1, hrv⟩ σ) (consIdx i μ ⟨r' + 1, hrv⟩)) =
          (fun μ => finSum cR fun σ => f (consIdx i (updateIdx μ ⟨r', hr'⟩ σ)) (μ ⟨r', hr'⟩)) := by
        funext μ; apply finSum_congr; intro σ; rw [hsub]; rfl
      rw [hcongr]
      exact ih ⟨r', hr'⟩ (fun μ σ => f (consIdx i μ) σ)

end RingAndSumLemmas

section IndexLemmas

private theorem consIdx_zero {k d : Nat} (a : Fin d) (μ : Fin k → Fin d) :
    consIdx a μ ⟨0, Nat.zero_lt_succ k⟩ = a := rfl

private theorem consIdx_succ {k d : Nat} (a : Fin d) (μ : Fin k → Fin d) (i : Fin k) :
    consIdx a μ i.succ = μ i := rfl

private theorem updateIdx_cons_zero {k d : Nat} (a x : Fin d) (μ : Fin k → Fin d) :
    updateIdx (consIdx a μ) ⟨0, Nat.zero_lt_succ k⟩ x = consIdx x μ := by
  funext s
  rcases s with ⟨sv, hsv⟩
  cases sv with
  | zero => rfl
  | succ s' =>
    have hne : (⟨s' + 1, hsv⟩ : Fin (k + 1)) ≠ ⟨0, Nat.zero_lt_succ k⟩ := by
      intro h; exact Nat.succ_ne_zero s' (congrArg Fin.val h)
    simp [updateIdx, consIdx]

private theorem updateIdx_cons_succ {k d : Nat} (a x : Fin d) (μ : Fin k → Fin d) (r : Fin k) :
    updateIdx (consIdx a μ) r.succ x = consIdx a (updateIdx μ r x) := by
  funext s
  rcases s with ⟨sv, hsv⟩
  cases sv with
  | zero =>
    have hne : (⟨0, hsv⟩ : Fin (k + 1)) ≠ r.succ := by
      intro h; exact Nat.succ_ne_zero r.val (congrArg Fin.val h).symm
    simp only [updateIdx, hne, ite_false]; rfl
  | succ s' =>
    simp only [updateIdx]
    by_cases hsr : s' = r.val
    · have h1 : (⟨s' + 1, hsv⟩ : Fin (k + 1)) = r.succ := Fin.ext (congrArg Nat.succ hsr)
      have h2 : (⟨s', Nat.lt_of_succ_lt_succ hsv⟩ : Fin k) = r := Fin.ext hsr
      simp only [consIdx, updateIdx, h1, h2, ite_true]
    · have h1 : (⟨s' + 1, hsv⟩ : Fin (k + 1)) ≠ r.succ :=
        fun h => hsr (Nat.succ.inj (congrArg Fin.val h))
      have h2 : (⟨s', Nat.lt_of_succ_lt_succ hsv⟩ : Fin k) ≠ r :=
        fun h => hsr (congrArg Fin.val h)
      simp only [consIdx, updateIdx, h1, h2, ite_false]

private theorem swapIdx_cons_succ {k d : Nat} (a : Fin d) (μ : Fin k → Fin d) (i j : Fin k) :
    swapIdx (consIdx a μ) i.succ j.succ = consIdx a (swapIdx μ i j) := by
  funext s
  rcases s with ⟨sv, hsv⟩
  cases sv with
  | zero =>
    have hi : (⟨0, hsv⟩ : Fin (k + 1)) ≠ i.succ := fun h =>
      Nat.succ_ne_zero i.val (congrArg Fin.val h).symm
    have hj : (⟨0, hsv⟩ : Fin (k + 1)) ≠ j.succ := fun h =>
      Nat.succ_ne_zero j.val (congrArg Fin.val h).symm
    simp only [swapIdx, hi, hj, ite_false]; rfl
  | succ s' =>
    simp only [swapIdx]
    by_cases hsi : s' = i.val
    · have h1 : (⟨s' + 1, hsv⟩ : Fin (k + 1)) = i.succ := Fin.ext (congrArg Nat.succ hsi)
      have h2 : (⟨s', Nat.lt_of_succ_lt_succ hsv⟩ : Fin k) = i := Fin.ext hsi
      simp only [swapIdx, h1, ite_true, consIdx_succ]
    · have h1 : (⟨s' + 1, hsv⟩ : Fin (k + 1)) ≠ i.succ :=
        fun h => hsi (Nat.succ.inj (congrArg Fin.val h))
      have h2 : (⟨s', Nat.lt_of_succ_lt_succ hsv⟩ : Fin k) ≠ i :=
        fun h => hsi (congrArg Fin.val h)
      by_cases hsj : s' = j.val
      · have h3 : (⟨s' + 1, hsv⟩ : Fin (k + 1)) = j.succ := Fin.ext (congrArg Nat.succ hsj)
        have h4 : (⟨s', Nat.lt_of_succ_lt_succ hsv⟩ : Fin k) = j := Fin.ext hsj
        have hji : j ≠ i := fun h => hsi (hsj.trans (congrArg Fin.val h))
        have hji' : j.succ ≠ i.succ := fun h => hji (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
        simp only [swapIdx, h3, hji, hji', ite_false, ite_true, consIdx_succ]
      · have h3 : (⟨s' + 1, hsv⟩ : Fin (k + 1)) ≠ j.succ :=
          fun h => hsj (Nat.succ.inj (congrArg Fin.val h))
        have h4 : (⟨s', Nat.lt_of_succ_lt_succ hsv⟩ : Fin k) ≠ j :=
          fun h => hsj (congrArg Fin.val h)
        simp only [consIdx, swapIdx, h1, h2, h3, h4, ite_false]

private theorem swapIdx_comm {k d : Nat} (μ : Fin k → Fin d) (i j : Fin k) :
    swapIdx μ i j = swapIdx μ j i := by
  funext s; unfold swapIdx
  by_cases hsi : s = i
  · subst hsi
    by_cases hij : s = j
    · subst hij; simp
    · simp [hij]
  · by_cases hsj : s = j
    · subst hsj; simp [hsi]
    · simp [hsi, hsj]

private theorem swapIdx_self_eq {k d : Nat} (μ : Fin k → Fin d) (i j : Fin k) (h : μ i = μ j) :
    swapIdx μ i j = μ := by
  funext s
  unfold swapIdx
  by_cases hsi : s = i
  · subst hsi; simp [h]
  · by_cases hsj : s = j
    · subst hsj; simp [hsi, h]
    · simp [hsi, hsj]

private theorem alt_eq_zero_of_eq {R : Type} {cR : CommRingHalf R} {k d : Nat}
    {T : (Fin k → Fin d) → R} (hT : IsAlternating cR T)
    (μ : Fin k → Fin d) {i j : Fin k} (hij : i ≠ j) (heq : μ i = μ j) :
    T μ = cR.zero := by
  have h := hT μ i j hij
  rw [swapIdx_self_eq μ i j heq] at h
  exact eq_zero_of_eq_neg cR h

/-- Insert `x` at position `r : Fin (k + 1)` into `μ : Fin k → Fin d`. -/
private def insertIdx {k d : Nat} (r : Fin (k + 1)) (x : Fin d) (μ : Fin k → Fin d) :
    Fin (k + 1) → Fin d :=
  fun s =>
    if hlt : s.val < r.val then μ ⟨s.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ r.isLt)⟩
    else if heq : s.val = r.val then x
    else μ ⟨s.val - 1, by omega⟩

private theorem insertIdx_zero {k d : Nat} (x : Fin d) (μ : Fin k → Fin d) :
    insertIdx ⟨0, Nat.zero_lt_succ k⟩ x μ = consIdx x μ := by
  funext s
  rcases s with ⟨sv, hsv⟩
  cases sv with
  | zero => simp [insertIdx, consIdx]
  | succ s' => simp [insertIdx, consIdx]

private theorem insertIdx_at {k d : Nat} (r : Fin (k + 1)) (x : Fin d) (μ : Fin k → Fin d) :
    insertIdx r x μ r = x := by
  simp [insertIdx]

private theorem omitIdx_insertIdx {k d : Nat} (r : Fin (k + 1)) (x : Fin d) (μ : Fin k → Fin d) :
    omitIdx (insertIdx r x μ) r = μ := by
  funext s
  simp only [omitIdx, succAboveIdx, insertIdx]
  by_cases hlt : s.val < r.val
  · simp [hlt]
  · have h1 : ¬ (s.val + 1 < r.val) := by omega
    have h2 : s.val + 1 ≠ r.val := by omega
    simp [hlt, h1, h2]

private theorem swapIdx_insertIdx_step {k d : Nat} (r : Fin k) (x : Fin d) (μ : Fin k → Fin d) :
    swapIdx (insertIdx r.succ x μ) ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self k)⟩ r.succ =
      insertIdx ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self k)⟩ x μ := by
  funext s
  simp only [swapIdx, insertIdx]
  by_cases hs1 : s = ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self k)⟩
  · subst hs1; simp
  · by_cases hs2 : s = r.succ
    · subst hs2
      have hlt : ¬ (r.val + 1 < r.val) := by omega
      have hne : r.val + 1 ≠ r.val := by omega
      simp [hs1, hlt]
    · have hv1 : s.val ≠ r.val := fun h => hs1 (Fin.ext h)
      have hv2 : s.val ≠ r.val + 1 := fun h => hs2 (Fin.ext h)
      simp only [hs1, hs2, ite_false]
      by_cases hlt : s.val < r.val
      · have hlt2 : s.val < r.val + 1 := Nat.lt_succ_of_lt hlt
        simp [hlt, hlt2]
      · have hgt : ¬ (s.val < r.val + 1) := by omega
        simp [hlt, hgt, hv1, hv2]

private theorem alt_insertIdx {R : Type} {cR : CommRingHalf R} {k d : Nat}
    {T : (Fin (k + 1) → Fin d) → R} (hT : IsAlternating cR T)
    (r : Fin (k + 1)) (x : Fin d) (μ : Fin k → Fin d) :
    T (insertIdx r x μ) = cR.mul (altSign cR r.val) (T (consIdx x μ)) := by
  rcases r with ⟨rv, hrv⟩
  induction rv with
  | zero =>
    rw [insertIdx_zero]
    simp [altSign, cR.one_mul]
  | succ m ih =>
    have hm : m < k := Nat.lt_of_succ_lt_succ hrv
    let rm : Fin k := ⟨m, hm⟩
    have hne : (⟨m, Nat.lt_trans hm (Nat.lt_succ_self k)⟩ : Fin (k + 1)) ≠ rm.succ := by
      intro h; have := congrArg Fin.val h; exact Nat.ne_of_lt (Nat.lt_succ_self m) this
    have hsw := hT (insertIdx rm.succ x μ) ⟨m, Nat.lt_trans hm (Nat.lt_succ_self k)⟩ rm.succ hne
    rw [swapIdx_insertIdx_step rm x μ] at hsw
    have hstep : T (insertIdx rm.succ x μ) =
        cR.neg (T (insertIdx ⟨m, Nat.lt_trans hm (Nat.lt_succ_self k)⟩ x μ)) := by
      rw [hsw, neg_neg]
    change T (insertIdx rm.succ x μ) = _
    rw [hstep, ih (Nat.lt_trans hm (Nat.lt_succ_self k)), altSign_succ, neg_mul]

private theorem tupleSum_insertIdx {R : Type} (cR : CommRingHalf R) {d k : Nat}
    (r : Fin (k + 1)) (f : (Fin (k + 1) → Fin d) → R) :
    tupleSum cR d (k + 1) f =
      finSum cR fun x : Fin d => tupleSum cR d k fun μ => f (insertIdx r x μ) := by
  induction k with
  | zero =>
    have hr : r = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.lt_one_iff.mp r.isLt)
    subst hr
    simp only [tupleSum]
    apply finSum_congr; intro x
    rw [insertIdx_zero]
  | succ k' ih =>
    rcases r with ⟨rv, hrv⟩
    cases rv with
    | zero =>
      change finSum cR (fun x => tupleSum cR d (k' + 1) fun μ => f (consIdx x μ)) =
        finSum cR (fun x => tupleSum cR d (k' + 1) fun μ => f (insertIdx ⟨0, hrv⟩ x μ))
      apply finSum_congr; intro x
      apply tupleSum_congr; intro μ
      rw [insertIdx_zero]
    | succ r' =>
      have hr' : r' < k' + 1 := Nat.lt_of_succ_lt_succ hrv
      change finSum cR (fun y => tupleSum cR d (k' + 1) fun ν => f (consIdx y ν)) =
        finSum cR (fun x => finSum cR fun y => tupleSum cR d k' fun μ =>
          f (insertIdx ⟨r' + 1, hrv⟩ x (consIdx y μ)))
      have h1 : (finSum cR fun y : Fin d => tupleSum cR d (k' + 1) fun ν => f (consIdx y ν)) =
          finSum cR fun y : Fin d => finSum cR fun x : Fin d =>
            tupleSum cR d k' fun μ => f (consIdx y (insertIdx ⟨r', hr'⟩ x μ)) := by
        apply finSum_congr; intro y
        exact ih ⟨r', hr'⟩ (fun ν => f (consIdx y ν))
      rw [h1, finSum_comm]
      apply finSum_congr; intro x
      apply finSum_congr; intro y
      apply tupleSum_congr; intro μ
      have hcomm : consIdx y (insertIdx ⟨r', hr'⟩ x μ) = insertIdx ⟨r' + 1, hrv⟩ x (consIdx y μ) := by
        funext s
        rcases s with ⟨sv, hsv⟩
        cases sv with
        | zero => simp [consIdx, insertIdx]
        | succ s' =>
          simp only [consIdx, insertIdx]
          by_cases hlt : s' < r'
          · have hlt' : s' + 1 < r' + 1 := Nat.succ_lt_succ hlt
            simp [hlt, hlt']
          · have hlt' : ¬ (s' + 1 < r' + 1) := by omega
            by_cases heq : s' = r'
            · have heq' : s' + 1 = r' + 1 := congrArg Nat.succ heq
              simp [heq]
            · have heq' : s' + 1 ≠ r' + 1 := fun h => heq (Nat.succ.inj h)
              have hpos : s' ≠ 0 := by omega
              simp only [hlt, hlt', heq, heq', dite_false]
              cases s' with
              | zero => exact absurd rfl hpos
              | succ m => rfl
      rw [hcomm]

end IndexLemmas

section RiemannianLemmas

variable {R : Type} {cR : CommRingHalf R} {d : Nat}

private theorem christoffel_symm (M : MetricJet cR d) (lam α β : Fin d) :
    christoffel M lam α β = christoffel M lam β α := by
  unfold christoffel
  congr 1
  apply finSum_congr; intro σ
  congr 1
  rw [cR.add_comm (M.dg α β σ) (M.dg β α σ), M.dg_symm σ α β]

private theorem metric_compat_inv (M : MetricJet cR d) (lam i j : Fin d) :
    cR.add (dgInv M lam i j)
      (cR.add
        (finSum cR fun σ => cR.mul (christoffel M i lam σ) (M.gInv σ j))
        (finSum cR fun σ => cR.mul (christoffel M j lam σ) (M.gInv i σ))) = cR.zero := by
  have hterm : ∀ (a b : Fin d),
      finSum cR (fun σ => cR.mul (christoffel M a lam σ) (M.gInv σ b)) =
        cR.mul cR.half
          (finSum cR fun σ =>
            finSum cR fun τ =>
              cR.mul (M.gInv a τ)
                (cR.mul (M.gInv σ b)
                  (sub cR (cR.add (M.dg lam σ τ) (M.dg σ lam τ)) (M.dg τ lam σ)))) := by
    intro a b
    unfold christoffel
    rw [finSum_mul_left]
    apply finSum_congr; intro σ
    rw [cR.mul_assoc, finSum_mul_right]
    congr 1
    apply finSum_congr; intro τ
    rw [cR.mul_assoc, cR.mul_comm _ (M.gInv σ b), ← cR.mul_assoc, cR.mul_assoc (M.gInv a τ)]
  have h1 := hterm i j
  have h2 : finSum cR (fun σ => cR.mul (christoffel M j lam σ) (M.gInv i σ)) =
      cR.mul cR.half
        (finSum cR fun σ =>
          finSum cR fun τ =>
            cR.mul (M.gInv i τ)
              (cR.mul (M.gInv σ j)
                (sub cR (cR.add (M.dg lam τ σ) (M.dg τ lam σ)) (M.dg σ lam τ)))) := by
    have h2' := hterm j i
    have hsym : (fun σ => cR.mul (christoffel M j lam σ) (M.gInv i σ)) =
        (fun σ => cR.mul (christoffel M j lam σ) (M.gInv σ i)) := by
      funext σ; rw [M.gInv_symm i σ]
    rw [hsym, h2']
    congr 1
    rw [finSum_comm]
    apply finSum_congr; intro σ
    apply finSum_congr; intro τ
    rw [M.gInv_symm j σ, M.gInv_symm τ i, ← cR.mul_assoc, cR.mul_comm (M.gInv σ j), cR.mul_assoc]
  rw [h1, h2, ← cR.left_distrib, ← finSum_add]
  have hsum : finSum cR (fun σ =>
        cR.add
          (finSum cR fun τ =>
            cR.mul (M.gInv i τ)
              (cR.mul (M.gInv σ j)
                (sub cR (cR.add (M.dg lam σ τ) (M.dg σ lam τ)) (M.dg τ lam σ))))
          (finSum cR fun τ =>
            cR.mul (M.gInv i τ)
              (cR.mul (M.gInv σ j)
                (sub cR (cR.add (M.dg lam τ σ) (M.dg τ lam σ)) (M.dg σ lam τ))))) =
      cR.add
        (finSum cR fun τ =>
          finSum cR fun σ => cR.mul (M.gInv i τ) (cR.mul (M.dg lam τ σ) (M.gInv σ j)))
        (finSum cR fun τ =>
          finSum cR fun σ => cR.mul (M.gInv i τ) (cR.mul (M.dg lam τ σ) (M.gInv σ j))) := by
    have hstep1 : finSum cR (fun σ =>
          cR.add
            (finSum cR fun τ =>
              cR.mul (M.gInv i τ)
                (cR.mul (M.gInv σ j)
                  (sub cR (cR.add (M.dg lam σ τ) (M.dg σ lam τ)) (M.dg τ lam σ))))
            (finSum cR fun τ =>
              cR.mul (M.gInv i τ)
                (cR.mul (M.gInv σ j)
                  (sub cR (cR.add (M.dg lam τ σ) (M.dg τ lam σ)) (M.dg σ lam τ))))) =
        finSum cR fun σ => finSum cR fun τ =>
          cR.add
            (cR.mul (M.gInv i τ) (cR.mul (M.dg lam τ σ) (M.gInv σ j)))
            (cR.mul (M.gInv i τ) (cR.mul (M.dg lam τ σ) (M.gInv σ j))) := by
      apply finSum_congr; intro σ
      rw [← finSum_add]
      apply finSum_congr; intro τ
      rw [← cR.left_distrib, ← cR.left_distrib]
      have hcancel : cR.add
          (sub cR (cR.add (M.dg lam σ τ) (M.dg σ lam τ)) (M.dg τ lam σ))
          (sub cR (cR.add (M.dg lam τ σ) (M.dg τ lam σ)) (M.dg σ lam τ)) =
        cR.add (M.dg lam τ σ) (M.dg lam τ σ) := by
        rw [M.dg_symm lam σ τ]
        unfold sub
        let a := M.dg lam τ σ
        let b := M.dg σ lam τ
        let c := M.dg τ lam σ
        change cR.add (cR.add (cR.add a b) (cR.neg c)) (cR.add (cR.add a c) (cR.neg b)) = cR.add a a
        rw [cR.add_assoc (cR.add a b), ← cR.add_assoc (cR.neg c) (cR.add a c),
            cR.add_comm a c, ← cR.add_assoc (cR.neg c) c a, neg_add_cancel, cR.zero_add,
            cR.add_assoc a b, add_left_comm cR b a (cR.neg b),
            cR.add_neg_cancel, add_zero]
      rw [hcancel, cR.left_distrib, cR.left_distrib, cR.mul_comm (M.gInv σ j) (M.dg lam τ σ)]
    rw [hstep1, finSum_comm]
    have hstep2 : (finSum cR fun τ => finSum cR fun σ =>
          cR.add
            (cR.mul (M.gInv i τ) (cR.mul (M.dg lam τ σ) (M.gInv σ j)))
            (cR.mul (M.gInv i τ) (cR.mul (M.dg lam τ σ) (M.gInv σ j)))) =
        finSum cR fun τ =>
          cR.add
            (finSum cR fun σ => cR.mul (M.gInv i τ) (cR.mul (M.dg lam τ σ) (M.gInv σ j)))
            (finSum cR fun σ => cR.mul (M.gInv i τ) (cR.mul (M.dg lam τ σ) (M.gInv σ j))) := by
      apply finSum_congr; intro τ; exact finSum_add cR _ _
    rw [hstep2, finSum_add]
  rw [hsum, half_mul_two_mul]
  unfold dgInv
  exact neg_add_cancel cR _

private theorem raiseTensor_congr {k : Nat} (gInv : Fin d → Fin d → R)
    {T S : (Fin k → Fin d) → R} (h : ∀ μ, T μ = S μ) (μ : Fin k → Fin d) :
    raiseTensor cR gInv T μ = raiseTensor cR gInv S μ := by
  have hTS : T = S := funext h
  rw [hTS]

private theorem raiseTensor_neg {k : Nat} (gInv : Fin d → Fin d → R)
    (T : (Fin k → Fin d) → R) (μ : Fin k → Fin d) :
    raiseTensor cR gInv (fun ν => cR.neg (T ν)) μ = cR.neg (raiseTensor cR gInv T μ) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [raiseTensor]
    rw [← finSum_neg]
    apply finSum_congr; intro α
    rw [ih, mul_neg]

private theorem raiseTensor_add {k : Nat} (gInv : Fin d → Fin d → R)
    (T S : (Fin k → Fin d) → R) (μ : Fin k → Fin d) :
    raiseTensor cR gInv (fun ν => cR.add (T ν) (S ν)) μ =
      cR.add (raiseTensor cR gInv T μ) (raiseTensor cR gInv S μ) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [raiseTensor]
    rw [← finSum_add]
    apply finSum_congr; intro α
    rw [ih, cR.left_distrib]

private theorem raiseTensor_sub {k : Nat} (gInv : Fin d → Fin d → R)
    (T S : (Fin k → Fin d) → R) (μ : Fin k → Fin d) :
    raiseTensor cR gInv (fun ν => sub cR (T ν) (S ν)) μ =
      sub cR (raiseTensor cR gInv T μ) (raiseTensor cR gInv S μ) := by
  unfold sub; rw [raiseTensor_add, raiseTensor_neg]

private theorem raiseTensor_finSum {k m : Nat} (gInv : Fin d → Fin d → R)
    (f : Fin m → (Fin k → Fin d) → R) (μ : Fin k → Fin d) :
    raiseTensor cR gInv (fun ν => finSum cR fun r => f r ν) μ =
      finSum cR fun r => raiseTensor cR gInv (f r) μ := by
  induction k with
  | zero => rfl
  | succ k' ih =>
    simp only [raiseTensor]
    rw [← finSum_comm]
    apply finSum_congr; intro α
    rw [ih, finSum_mul_left]

private theorem raiseTensor_mul_left {k : Nat} (gInv : Fin d → Fin d → R)
    (a : R) (T : (Fin k → Fin d) → R) (μ : Fin k → Fin d) :
    raiseTensor cR gInv (fun ν => cR.mul a (T ν)) μ =
      cR.mul a (raiseTensor cR gInv T μ) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [raiseTensor]
    rw [finSum_mul_left]
    apply finSum_congr; intro α
    rw [ih (fun ν => T (consIdx α ν)), ← cR.mul_assoc, cR.mul_comm (gInv _ α) a, cR.mul_assoc]

private theorem raiseTensor_swap_01 {m' : Nat} (gInv : Fin d → Fin d → R)
    {T : (Fin (m' + 2) → Fin d) → R} (hT : IsAlternating cR T) (μ : Fin (m' + 2) → Fin d) :
    raiseTensor cR gInv T
      (swapIdx μ ⟨0, Nat.zero_lt_succ (m' + 1)⟩ ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m')⟩) =
      cR.neg (raiseTensor cR gInv T μ) := by
  let i0 : Fin (m' + 2) := ⟨0, Nat.zero_lt_succ (m' + 1)⟩
  let i1 : Fin (m' + 2) := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m')⟩
  have hne01 : i0 ≠ i1 := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  have h0 : swapIdx μ i0 i1 i0 = μ i1 := by simp [swapIdx]
  have h1 : swapIdx μ i0 i1 i1 = μ i0 := by simp [swapIdx, hne01.symm]
  have htail : (fun r : Fin m' => swapIdx μ i0 i1 r.succ.succ) = (fun r : Fin m' => μ r.succ.succ) := by
    funext r
    have hne1 : r.succ.succ ≠ i0 := fun h => Nat.succ_ne_zero _ (congrArg Fin.val h)
    have hne2 : r.succ.succ ≠ i1 := by
      intro h; have hv := congrArg Fin.val h; simp [i1] at hv
    simp [swapIdx, hne1, hne2]
  have hsw : ∀ (α β : Fin d), (fun ν => T (consIdx β (consIdx α ν))) =
      (fun ν => cR.neg (T (consIdx α (consIdx β ν)))) := by
    intro α β; funext ν
    have h := hT (consIdx α (consIdx β ν)) i0 i1 hne01
    have heq : swapIdx (consIdx α (consIdx β ν)) i0 i1 = consIdx β (consIdx α ν) := by
      funext s
      rcases s with ⟨sv, hsv⟩
      cases sv with
      | zero => simp [swapIdx, consIdx, i0, i1]
      | succ sv1 =>
        cases sv1 with
        | zero => simp [swapIdx, consIdx, i0, i1]
        | succ sv2 =>
          have hne1 : (⟨sv2 + 2, hsv⟩ : Fin (m' + 2)) ≠ i0 := fun h0' =>
            Nat.succ_ne_zero _ (congrArg Fin.val h0')
          have hne2 : (⟨sv2 + 2, hsv⟩ : Fin (m' + 2)) ≠ i1 := by
            intro h0'; have hv := congrArg Fin.val h0'; simp [i1] at hv
          simp [swapIdx, consIdx, hne1, hne2]
    rw [heq] at h; exact h
  simp only [raiseTensor]
  have hlhs : (finSum cR fun α => cR.mul (gInv (swapIdx μ i0 i1 i0) α)
        (finSum cR fun β => cR.mul (gInv (swapIdx μ i0 i1 i1) β)
          (raiseTensor cR gInv (fun ν => T (consIdx α (consIdx β ν)))
            (fun r => swapIdx μ i0 i1 r.succ.succ)))) =
      finSum cR fun α => finSum cR fun β =>
        cR.mul (gInv (μ i1) α)
          (cR.mul (gInv (μ i0) β)
            (raiseTensor cR gInv (fun ν => T (consIdx α (consIdx β ν))) (fun r => μ r.succ.succ))) := by
    apply finSum_congr; intro α
    rw [h0, finSum_mul_left]
    apply finSum_congr; intro β
    rw [h1, htail]
  have hrhs : cR.neg (finSum cR fun α => cR.mul (gInv (μ i0) α)
        (finSum cR fun β => cR.mul (gInv (μ i1) β)
          (raiseTensor cR gInv (fun ν => T (consIdx α (consIdx β ν))) (fun r => μ r.succ.succ)))) =
      finSum cR fun α => finSum cR fun β =>
        cR.neg (cR.mul (gInv (μ i0) α)
          (cR.mul (gInv (μ i1) β)
            (raiseTensor cR gInv (fun ν => T (consIdx α (consIdx β ν))) (fun r => μ r.succ.succ)))) := by
    rw [← finSum_neg]
    apply finSum_congr; intro α
    rw [finSum_mul_left, ← finSum_neg]
  change (finSum cR fun α => cR.mul (gInv (swapIdx μ i0 i1 i0) α)
        (finSum cR fun β => cR.mul (gInv (swapIdx μ i0 i1 i1) β)
          (raiseTensor cR gInv (fun ν => T (consIdx α (consIdx β ν)))
            (fun r => swapIdx μ i0 i1 r.succ.succ)))) =
      cR.neg (finSum cR fun α => cR.mul (gInv (μ i0) α)
        (finSum cR fun β => cR.mul (gInv (μ i1) β)
          (raiseTensor cR gInv (fun ν => T (consIdx α (consIdx β ν))) (fun r => μ r.succ.succ))))
  rw [hlhs, hrhs, finSum_comm]
  apply finSum_congr; intro α
  apply finSum_congr; intro β
  rw [hsw α β, raiseTensor_neg, mul_neg, mul_neg,
      ← cR.mul_assoc, cR.mul_comm (gInv (μ i1) β), cR.mul_assoc]

private theorem raiseTensor_alt {k : Nat} (gInv : Fin d → Fin d → R)
    {T : (Fin k → Fin d) → R} (hT : IsAlternating cR T) :
    IsAlternating cR (raiseTensor cR gInv T) := by
  induction k with
  | zero => intro _ i; exact Fin.elim0 i
  | succ m ih =>
    have hsucc : ∀ (μ : Fin (m + 1) → Fin d) (i' j' : Fin m), i' ≠ j' →
        raiseTensor cR gInv T (swapIdx μ i'.succ j'.succ) = cR.neg (raiseTensor cR gInv T μ) := by
      intro μ i' j' hij'
      simp only [raiseTensor]
      rw [← finSum_neg]
      apply finSum_congr; intro α
      have h0 : swapIdx μ i'.succ j'.succ 0 = μ 0 := by
        have hi0 : (0 : Fin (m + 1)) ≠ i'.succ :=
          fun h => Nat.succ_ne_zero i'.val (congrArg Fin.val h).symm
        have hj0 : (0 : Fin (m + 1)) ≠ j'.succ :=
          fun h => Nat.succ_ne_zero j'.val (congrArg Fin.val h).symm
        simp only [swapIdx, hi0, hj0, ite_false]
      have ht : (fun r : Fin m => swapIdx μ i'.succ j'.succ r.succ) =
          swapIdx (fun r : Fin m => μ r.succ) i' j' := by
        funext r; simp only [swapIdx]
        by_cases hri : r = i'
        · subst hri; simp
        · have hri' : r.succ ≠ i'.succ := fun h => hri (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
          by_cases hrj : r = j'
          · subst hrj; simp [hri, hri']
          · have hrj' : r.succ ≠ j'.succ := fun h => hrj (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
            simp [hri, hri', hrj, hrj']
      have hTα : IsAlternating cR (fun ρ => T (consIdx α ρ)) := by
        intro ρ a b hab
        dsimp only
        rw [← swapIdx_cons_succ]
        exact hT (consIdx α ρ) a.succ b.succ
          (fun h => hab (Fin.ext (Nat.succ.inj (congrArg Fin.val h))))
      have hstep := ih hTα (fun r => μ r.succ) i' j' hij'
      rw [h0, ht, hstep, mul_neg]
    have hzero : ∀ (μ : Fin (m + 1) → Fin d) (j' : Fin m),
        raiseTensor cR gInv T (swapIdx μ ⟨0, Nat.zero_lt_succ m⟩ j'.succ) =
          cR.neg (raiseTensor cR gInv T μ) := by
      intro μ j'
      cases m with
      | zero => exact Fin.elim0 j'
      | succ m' =>
        by_cases hj1 : j' = ⟨0, Nat.zero_lt_succ m'⟩
        · subst hj1
          exact raiseTensor_swap_01 gInv hT μ
        · let i0 : Fin (m' + 2) := ⟨0, Nat.zero_lt_succ (m' + 1)⟩
          let i1 : Fin (m' + 2) := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m')⟩
          have hne01 : i0 ≠ i1 := fun h => Nat.zero_ne_one (congrArg Fin.val h)
          have hne0j : i0 ≠ j'.succ := fun h => Nat.succ_ne_zero j'.val (congrArg Fin.val h).symm
          have hne1j : i1 ≠ j'.succ := fun h => hj1 (Fin.ext (Nat.succ.inj (congrArg Fin.val h)).symm)
          have hdecomp : swapIdx μ i0 j'.succ =
              swapIdx (swapIdx (swapIdx μ i1 j'.succ) i0 i1) i1 j'.succ := by
            funext s; simp only [swapIdx]
            by_cases hs0 : s = i0
            · subst hs0; simp only [hne01, hne0j, hne01.symm, hne0j.symm, hne1j, hne1j.symm, ite_true, ite_false]
            · by_cases hs1 : s = i1
              · subst hs1; simp only [hne01, hne0j, hne01.symm, hne0j.symm, hne1j, hne1j.symm, ite_true, ite_false]
              · by_cases hsj : s = j'.succ
                · subst hsj; simp [hs0, hs1, hne01, hne01.symm, hne0j]
                · simp only [hs0, hs1, hsj, ite_false]
          have hstep1 : ∀ ν, raiseTensor cR gInv T (swapIdx ν i1 j'.succ) =
              cR.neg (raiseTensor cR gInv T ν) := by
            intro ν
            exact hsucc ν ⟨0, Nat.zero_lt_succ m'⟩ j' (fun h => hj1 h.symm)
          change raiseTensor cR gInv T (swapIdx μ i0 j'.succ) = _
          rw [hdecomp, hstep1, raiseTensor_swap_01 gInv hT, hstep1, neg_neg]
    intro μ i j hij
    rcases i with ⟨iv, hiv⟩
    rcases j with ⟨jv, hjv⟩
    cases iv with
    | zero =>
      cases jv with
      | zero => exact absurd rfl hij
      | succ j' => exact hzero μ ⟨j', Nat.lt_of_succ_lt_succ hjv⟩
    | succ i' =>
      cases jv with
      | zero =>
        rw [swapIdx_comm]
        exact hzero μ ⟨i', Nat.lt_of_succ_lt_succ hiv⟩
      | succ j' =>
        have hij' : (⟨i', Nat.lt_of_succ_lt_succ hiv⟩ : Fin m) ≠ ⟨j', Nat.lt_of_succ_lt_succ hjv⟩ :=
          fun h => hij (Fin.ext (congrArg Nat.succ (congrArg Fin.val h)))
        exact hsucc μ ⟨i', Nat.lt_of_succ_lt_succ hiv⟩ ⟨j', Nat.lt_of_succ_lt_succ hjv⟩ hij'

/-- Raising indices commutes with the Levi-Civita covariant derivative:
`∂_λ (T^μ) + ∑_r Γ^{μ_r}_{λ σ} T^{μ[r ↦ σ]} = (∇_λ T)^μ`. -/
private theorem raise_covDeriv (M : MetricJet cR d) :
    ∀ {k : Nat} (T dT : (Fin k → Fin d) → R) (lam : Fin d) (μ : Fin k → Fin d),
      cR.add (dRaiseTensor M T dT lam μ)
        (finSum cR fun r : Fin k =>
          finSum cR fun σ : Fin d =>
            cR.mul (christoffel M (μ r) lam σ) (raiseTensor cR M.gInv T (updateIdx μ r σ))) =
      raiseTensor cR M.gInv
        (fun ν =>
          sub cR (dT ν)
            (finSum cR fun r : Fin k =>
              finSum cR fun τ : Fin d =>
                cR.mul (christoffel M τ lam (ν r)) (T (updateIdx ν r τ))))
        μ := by
  intro k
  induction k with
  | zero =>
    intro T dT lam μ
    simp only [dRaiseTensor, raiseTensor, finSum, List.finRange_zero, List.foldr_nil]
    rw [add_zero, sub_zero]
  | succ m ih =>
    intro T dT lam μ
    rw [finSum_succ]
    simp only [dRaiseTensor, raiseTensor]
    rw [finSum_add]
    have hIH : finSum cR (fun α : Fin d =>
        cR.mul (M.gInv (μ ⟨0, Nat.zero_lt_succ m⟩) α)
          (dRaiseTensor M (fun ν => T (consIdx α ν)) (fun ν => dT (consIdx α ν)) lam (fun r => μ r.succ))) =
      sub cR
        (finSum cR fun α : Fin d =>
          cR.mul (M.gInv (μ ⟨0, Nat.zero_lt_succ m⟩) α)
            (raiseTensor cR M.gInv
              (fun ν =>
                sub cR (dT (consIdx α ν))
                  (finSum cR fun r : Fin m =>
                    finSum cR fun τ : Fin d =>
                      cR.mul (christoffel M τ lam (ν r)) (T (consIdx α (updateIdx ν r τ)))))
              (fun r => μ r.succ)))
        (finSum cR fun r : Fin m =>
          finSum cR fun σ : Fin d =>
            cR.mul (christoffel M (μ r.succ) lam σ)
              (raiseTensor cR M.gInv T (updateIdx μ r.succ σ))) := by
      have hstep : ∀ α : Fin d,
          dRaiseTensor M (fun ν => T (consIdx α ν)) (fun ν => dT (consIdx α ν)) lam (fun r => μ r.succ) =
            sub cR
              (raiseTensor cR M.gInv
                (fun ν =>
                  sub cR (dT (consIdx α ν))
                    (finSum cR fun r : Fin m =>
                      finSum cR fun τ : Fin d =>
                        cR.mul (christoffel M τ lam (ν r)) (T (consIdx α (updateIdx ν r τ)))))
                (fun r => μ r.succ))
              (finSum cR fun r : Fin m =>
                finSum cR fun σ : Fin d =>
                  cR.mul (christoffel M (μ r.succ) lam σ)
                    (raiseTensor cR M.gInv (fun ν => T (consIdx α ν)) (updateIdx (fun r => μ r.succ) r σ))) := by
        intro α
        have h := ih (fun ν => T (consIdx α ν)) (fun ν => dT (consIdx α ν)) lam (fun r => μ r.succ)
        have h' := congrArg (fun x => sub cR x (finSum cR fun r : Fin m =>
            finSum cR fun σ : Fin d =>
              cR.mul (christoffel M (μ r.succ) lam σ)
                (raiseTensor cR M.gInv (fun ν => T (consIdx α ν)) (updateIdx (fun r => μ r.succ) r σ)))) h
        simpa only [sub, add_neg_cancel_right] using h'
      have hcongr : (fun α : Fin d =>
          cR.mul (M.gInv (μ ⟨0, Nat.zero_lt_succ m⟩) α)
            (dRaiseTensor M (fun ν => T (consIdx α ν)) (fun ν => dT (consIdx α ν)) lam (fun r => μ r.succ))) =
        (fun α : Fin d =>
          sub cR
            (cR.mul (M.gInv (μ ⟨0, Nat.zero_lt_succ m⟩) α)
              (raiseTensor cR M.gInv
                (fun ν =>
                  sub cR (dT (consIdx α ν))
                    (finSum cR fun r : Fin m =>
                      finSum cR fun τ : Fin d =>
                        cR.mul (christoffel M τ lam (ν r)) (T (consIdx α (updateIdx ν r τ)))))
                (fun r => μ r.succ)))
            (cR.mul (M.gInv (μ ⟨0, Nat.zero_lt_succ m⟩) α)
              (finSum cR fun r : Fin m =>
                finSum cR fun σ : Fin d =>
                  cR.mul (christoffel M (μ r.succ) lam σ)
                    (raiseTensor cR M.gInv (fun ν => T (consIdx α ν)) (updateIdx (fun r => μ r.succ) r σ))))) := by
        funext α; rw [hstep α, mul_sub]
      rw [hcongr, finSum_sub]
      congr 1
      have hswap : finSum cR (fun α : Fin d =>
          cR.mul (M.gInv (μ ⟨0, Nat.zero_lt_succ m⟩) α)
            (finSum cR fun r : Fin m =>
              finSum cR fun σ : Fin d =>
                cR.mul (christoffel M (μ r.succ) lam σ)
                  (raiseTensor cR M.gInv (fun ν => T (consIdx α ν)) (updateIdx (fun r => μ r.succ) r σ)))) =
        finSum cR (fun r : Fin m =>
          finSum cR fun σ : Fin d =>
            cR.mul (christoffel M (μ r.succ) lam σ)
              (finSum cR fun α : Fin d =>
                cR.mul (M.gInv (μ ⟨0, Nat.zero_lt_succ m⟩) α)
                  (raiseTensor cR M.gInv (fun ν => T (consIdx α ν)) (updateIdx (fun r => μ r.succ) r σ)))) := by
        have h1 : (fun α : Fin d =>
            cR.mul (M.gInv (μ ⟨0, Nat.zero_lt_succ m⟩) α)
              (finSum cR fun r : Fin m =>
                finSum cR fun σ : Fin d =>
                  cR.mul (christoffel M (μ r.succ) lam σ)
                    (raiseTensor cR M.gInv (fun ν => T (consIdx α ν)) (updateIdx (fun r => μ r.succ) r σ)))) =
          (fun α : Fin d =>
            finSum cR fun r : Fin m =>
              finSum cR fun σ : Fin d =>
                cR.mul (M.gInv (μ ⟨0, Nat.zero_lt_succ m⟩) α)
                  (cR.mul (christoffel M (μ r.succ) lam σ)
                    (raiseTensor cR M.gInv (fun ν => T (consIdx α ν)) (updateIdx (fun r => μ r.succ) r σ)))) := by
          funext α; rw [finSum_mul_left]; apply finSum_congr; intro r; rw [finSum_mul_left]
        rw [h1, finSum_comm]
        apply finSum_congr; intro r
        rw [finSum_comm]
        apply finSum_congr; intro σ
        rw [finSum_mul_left]
        apply finSum_congr; intro α
        rw [← cR.mul_assoc, cR.mul_comm (M.gInv _ α), cR.mul_assoc]
      rw [hswap]
      apply finSum_congr; intro r
      apply finSum_congr; intro σ
      congr 1
      simp only [raiseTensor]
      have h0 : updateIdx μ r.succ σ 0 = μ 0 := by
        have hne : (0 : Fin (m + 1)) ≠ r.succ :=
          fun h => Nat.succ_ne_zero r.val (congrArg Fin.val h).symm
        simp only [updateIdx, hne, ite_false]
      have ht : (fun s : Fin m => updateIdx μ r.succ σ s.succ) = updateIdx (fun s : Fin m => μ s.succ) r σ := by
        funext s; simp only [updateIdx]
        by_cases hsr : s = r
        · subst hsr; simp
        · have hsr' : s.succ ≠ r.succ := fun h => hsr (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
          simp [hsr, hsr']
      rw [h0, ht]; rfl
    change cR.add
      (cR.add
        (finSum cR fun α => cR.mul (dgInv M lam (μ ⟨0, Nat.zero_lt_succ m⟩) α)
          (raiseTensor cR M.gInv (fun ν => T (consIdx α ν)) (fun r => μ r.succ)))
        (finSum cR fun α => cR.mul (M.gInv (μ ⟨0, Nat.zero_lt_succ m⟩) α)
          (dRaiseTensor M (fun ν => T (consIdx α ν)) (fun ν => dT (consIdx α ν)) lam (fun r => μ r.succ))))
      (cR.add
        (finSum cR fun σ => cR.mul (christoffel M (μ ⟨0, Nat.zero_lt_succ m⟩) lam σ)
          (raiseTensor cR M.gInv T (updateIdx μ ⟨0, Nat.zero_lt_succ m⟩ σ)))
        (finSum cR fun r : Fin m => finSum cR fun σ =>
          cR.mul (christoffel M (μ r.succ) lam σ) (raiseTensor cR M.gInv T (updateIdx μ r.succ σ)))) = _
    rw [hIH]
    let A := finSum cR fun α : Fin d =>
      cR.mul (dgInv M lam (μ ⟨0, Nat.zero_lt_succ m⟩) α)
        (raiseTensor cR M.gInv (fun ν => T (consIdx α ν)) (fun r => μ r.succ))
    let B := finSum cR fun α : Fin d =>
      cR.mul (M.gInv (μ ⟨0, Nat.zero_lt_succ m⟩) α)
        (raiseTensor cR M.gInv
          (fun ν =>
            sub cR (dT (consIdx α ν))
              (finSum cR fun r : Fin m =>
                finSum cR fun τ : Fin d =>
                  cR.mul (christoffel M τ lam (ν r)) (T (consIdx α (updateIdx ν r τ)))))
          (fun r => μ r.succ))
    let C := finSum cR fun r : Fin m =>
      finSum cR fun σ : Fin d =>
        cR.mul (christoffel M (μ r.succ) lam σ) (raiseTensor cR M.gInv T (updateIdx μ r.succ σ))
    let D := finSum cR fun σ : Fin d =>
      cR.mul (christoffel M (μ ⟨0, Nat.zero_lt_succ m⟩) lam σ)
        (raiseTensor cR M.gInv T (updateIdx μ ⟨0, Nat.zero_lt_succ m⟩ σ))
    have hrearr : cR.add (cR.add A (sub cR B C)) (cR.add D C) = cR.add B (cR.add A D) := by
      unfold sub
      rw [cR.add_assoc A, add_left_comm cR (cR.add B (cR.neg C)) D,
          cR.add_assoc B (cR.neg C) C, neg_add_cancel, add_zero,
          cR.add_comm D B, add_left_comm cR A B]
    change cR.add (cR.add A (sub cR B C)) (cR.add D C) = _
    rw [hrearr]
    -- Rewrite A + D using metric_compat_inv
    have hAD : cR.add A D =
        cR.neg (finSum cR fun α : Fin d =>
          cR.mul (M.gInv (μ ⟨0, Nat.zero_lt_succ m⟩) α)
            (finSum cR fun τ : Fin d =>
              cR.mul (christoffel M τ lam α)
                (raiseTensor cR M.gInv (fun ν => T (consIdx τ ν)) (fun r => μ r.succ)))) := by
      have hD : D = finSum cR fun α : Fin d =>
          cR.mul
            (finSum cR fun σ : Fin d =>
              cR.mul (christoffel M (μ ⟨0, Nat.zero_lt_succ m⟩) lam σ) (M.gInv σ α))
            (raiseTensor cR M.gInv (fun ν => T (consIdx α ν)) (fun r => μ r.succ)) := by
        change finSum cR (fun σ : Fin d =>
            cR.mul (christoffel M (μ ⟨0, Nat.zero_lt_succ m⟩) lam σ)
              (raiseTensor cR M.gInv T (updateIdx μ ⟨0, Nat.zero_lt_succ m⟩ σ))) = _
        have h1 : (fun σ : Fin d =>
            cR.mul (christoffel M (μ ⟨0, Nat.zero_lt_succ m⟩) lam σ)
              (raiseTensor cR M.gInv T (updateIdx μ ⟨0, Nat.zero_lt_succ m⟩ σ))) =
          (fun σ : Fin d =>
            finSum cR fun α : Fin d =>
              cR.mul (cR.mul (christoffel M (μ ⟨0, Nat.zero_lt_succ m⟩) lam σ) (M.gInv σ α))
                (raiseTensor cR M.gInv (fun ν => T (consIdx α ν)) (fun r => μ r.succ))) := by
          funext σ
          simp only [raiseTensor]
          have hu0 : updateIdx μ ⟨0, Nat.zero_lt_succ m⟩ σ 0 = σ := by
            simp only [updateIdx]; rfl
          have ht : (fun r : Fin m => updateIdx μ ⟨0, Nat.zero_lt_succ m⟩ σ r.succ) =
              (fun r : Fin m => μ r.succ) := by
            funext r
            have hne : r.succ ≠ (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) :=
              fun h => Nat.succ_ne_zero r.val (congrArg Fin.val h)
            simp only [updateIdx, hne, ite_false]
          rw [hu0, ht, finSum_mul_left]
          apply finSum_congr; intro α
          rw [cR.mul_assoc]
        rw [h1, finSum_comm]
        apply finSum_congr; intro α
        rw [finSum_mul_right]
      have hE : finSum cR (fun α : Fin d =>
          cR.mul (M.gInv (μ ⟨0, Nat.zero_lt_succ m⟩) α)
            (finSum cR fun τ : Fin d =>
              cR.mul (christoffel M τ lam α)
                (raiseTensor cR M.gInv (fun ν => T (consIdx τ ν)) (fun r => μ r.succ)))) =
        finSum cR (fun τ : Fin d =>
          cR.mul
            (finSum cR fun σ : Fin d =>
              cR.mul (christoffel M τ lam σ) (M.gInv (μ ⟨0, Nat.zero_lt_succ m⟩) σ))
            (raiseTensor cR M.gInv (fun ν => T (consIdx τ ν)) (fun r => μ r.succ))) := by
        have h1 : (fun α : Fin d =>
            cR.mul (M.gInv (μ ⟨0, Nat.zero_lt_succ m⟩) α)
              (finSum cR fun τ : Fin d =>
                cR.mul (christoffel M τ lam α)
                  (raiseTensor cR M.gInv (fun ν => T (consIdx τ ν)) (fun r => μ r.succ)))) =
          (fun α : Fin d =>
            finSum cR fun τ : Fin d =>
              cR.mul (cR.mul (christoffel M τ lam α) (M.gInv (μ ⟨0, Nat.zero_lt_succ m⟩) α))
                (raiseTensor cR M.gInv (fun ν => T (consIdx τ ν)) (fun r => μ r.succ))) := by
          funext α; rw [finSum_mul_left]
          apply finSum_congr; intro τ
          rw [← cR.mul_assoc, cR.mul_comm (M.gInv _ α)]
        rw [h1, finSum_comm]
        apply finSum_congr; intro τ
        rw [finSum_mul_right]
      rw [hD, hE, ← finSum_add, ← finSum_neg]
      apply finSum_congr; intro α
      rw [← right_distrib, ← neg_mul]
      congr 1
      have hmc := metric_compat_inv M lam (μ ⟨0, Nat.zero_lt_succ m⟩) α
      rw [← cR.add_assoc] at hmc
      exact neg_unique cR (by rw [cR.add_comm]; exact hmc)
    rw [hAD]
    change sub cR B _ = _
    rw [← finSum_sub]
    apply finSum_congr; intro α
    rw [← mul_sub]
    congr 1
    have h2 : finSum cR (fun τ : Fin d =>
        cR.mul (christoffel M τ lam α)
          (raiseTensor cR M.gInv (fun ν => T (consIdx τ ν)) (fun r => μ r.succ))) =
      raiseTensor cR M.gInv
        (fun ν => finSum cR fun τ : Fin d => cR.mul (christoffel M τ lam α) (T (consIdx τ ν)))
        (fun r => μ r.succ) := by
      rw [raiseTensor_finSum]
      apply finSum_congr; intro τ
      rw [raiseTensor_mul_left]
    rw [h2, ← raiseTensor_sub]
    apply raiseTensor_congr; intro ν
    rw [finSum_succ]
    have h0 : (fun τ : Fin d =>
        cR.mul (christoffel M τ lam (consIdx α ν ⟨0, Nat.zero_lt_succ m⟩))
          (T (updateIdx (consIdx α ν) ⟨0, Nat.zero_lt_succ m⟩ τ))) =
      (fun τ : Fin d => cR.mul (christoffel M τ lam α) (T (consIdx τ ν))) := by
      funext τ; rw [consIdx_zero, updateIdx_cons_zero]
    have hs : (fun r : Fin m =>
        finSum cR fun τ : Fin d =>
          cR.mul (christoffel M τ lam (consIdx α ν r.succ))
            (T (updateIdx (consIdx α ν) r.succ τ))) =
      (fun r : Fin m =>
        finSum cR fun τ : Fin d =>
          cR.mul (christoffel M τ lam (ν r)) (T (consIdx α (updateIdx ν r τ)))) := by
      funext r; apply finSum_congr; intro τ; rw [consIdx_succ, updateIdx_cons_succ]
    rw [h0, hs]
    unfold sub
    rw [neg_add, cR.add_assoc, cR.add_comm (cR.neg (finSum cR fun τ => cR.mul (christoffel M τ lam α) (T (consIdx τ ν))))]

private theorem codiffCov_sub_star {k : Nat} (M : MetricJet cR d)
    (ω : FormJet cR d (k + 1)) (μ : Fin k → Fin d) :
    sub cR (codiffCov M ω μ) (codiffStar M ω μ) =
      finSum cR fun r : Fin k =>
        finSum cR fun α : Fin d =>
          finSum cR fun β : Fin d =>
            finSum cR fun lam : Fin d =>
              cR.mul (M.gInv α β)
                (cR.mul (christoffel M lam α (μ r))
                  (ω.val (consIdx β (updateIdx μ r lam)))) := by
  unfold codiffCov codiffStar covDerivForm
  have h1 : ∀ α β : Fin d,
      sub cR (ω.dval α (consIdx β μ))
        (finSum cR fun r : Fin (k + 1) =>
          finSum cR fun lam : Fin d =>
            cR.mul (christoffel M lam α (consIdx β μ r)) (ω.val (updateIdx (consIdx β μ) r lam))) =
      sub cR
        (sub cR (ω.dval α (consIdx β μ))
          (finSum cR fun lam : Fin d =>
            cR.mul (christoffel M lam α β) (ω.val (consIdx lam μ))))
        (finSum cR fun r : Fin k =>
          finSum cR fun lam : Fin d =>
            cR.mul (christoffel M lam α (μ r)) (ω.val (consIdx β (updateIdx μ r lam)))) := by
    intro α β
    rw [finSum_succ]
    have h0 : (fun lam : Fin d =>
        cR.mul (christoffel M lam α (consIdx β μ ⟨0, Nat.zero_lt_succ k⟩))
          (ω.val (updateIdx (consIdx β μ) ⟨0, Nat.zero_lt_succ k⟩ lam))) =
      (fun lam : Fin d => cR.mul (christoffel M lam α β) (ω.val (consIdx lam μ))) := by
      funext lam; rw [consIdx_zero, updateIdx_cons_zero]
    have hs : (fun r : Fin k =>
        finSum cR fun lam : Fin d =>
          cR.mul (christoffel M lam α (consIdx β μ r.succ))
            (ω.val (updateIdx (consIdx β μ) r.succ lam))) =
      (fun r : Fin k =>
        finSum cR fun lam : Fin d =>
          cR.mul (christoffel M lam α (μ r)) (ω.val (consIdx β (updateIdx μ r lam)))) := by
      funext r; apply finSum_congr; intro lam; rw [consIdx_succ, updateIdx_cons_succ]
    rw [h0, hs]
    unfold sub; rw [neg_add, cR.add_assoc]
  have h2 : finSum cR (fun α : Fin d =>
      finSum cR fun β : Fin d =>
        cR.mul (M.gInv α β)
          (sub cR (ω.dval α (consIdx β μ))
            (finSum cR fun r : Fin (k + 1) =>
              finSum cR fun lam : Fin d =>
                cR.mul (christoffel M lam α (consIdx β μ r)) (ω.val (updateIdx (consIdx β μ) r lam))))) =
    sub cR
      (finSum cR fun α : Fin d =>
        finSum cR fun β : Fin d =>
          cR.mul (M.gInv α β)
            (sub cR (ω.dval α (consIdx β μ))
              (finSum cR fun lam : Fin d =>
                cR.mul (christoffel M lam α β) (ω.val (consIdx lam μ)))))
      (finSum cR fun α : Fin d =>
        finSum cR fun β : Fin d =>
          cR.mul (M.gInv α β)
            (finSum cR fun r : Fin k =>
              finSum cR fun lam : Fin d =>
                cR.mul (christoffel M lam α (μ r)) (ω.val (consIdx β (updateIdx μ r lam))))) := by
    rw [← finSum_sub]
    apply finSum_congr; intro α
    rw [← finSum_sub]
    apply finSum_congr; intro β
    rw [h1 α β, mul_sub]
  rw [h2]
  have hcancel : ∀ a b : R, sub cR (cR.neg (sub cR a b)) (cR.neg a) = b := by
    intro a b; unfold sub
    rw [neg_add, neg_neg, neg_neg, cR.add_comm (cR.neg a), cR.add_assoc, neg_add_cancel, add_zero]
  rw [hcancel]
  have hpush : finSum cR (fun α : Fin d =>
      finSum cR fun β : Fin d =>
        cR.mul (M.gInv α β)
          (finSum cR fun r : Fin k =>
            finSum cR fun lam : Fin d =>
              cR.mul (christoffel M lam α (μ r)) (ω.val (consIdx β (updateIdx μ r lam))))) =
    finSum cR (fun α : Fin d =>
      finSum cR fun r : Fin k =>
        finSum cR fun β : Fin d =>
          finSum cR fun lam : Fin d =>
            cR.mul (M.gInv α β)
              (cR.mul (christoffel M lam α (μ r)) (ω.val (consIdx β (updateIdx μ r lam))))) := by
    apply finSum_congr; intro α
    rw [finSum_comm]
    apply finSum_congr; intro β
    rw [finSum_mul_left]
    apply finSum_congr; intro r
    rw [finSum_mul_left]
  -- Wait: rewrite cleanly by pushing mul inside first, then finSum_comm twice!
  clear hpush
  have hstep1 : (fun α : Fin d =>
      finSum cR fun β : Fin d =>
        cR.mul (M.gInv α β)
          (finSum cR fun r : Fin k =>
            finSum cR fun lam : Fin d =>
              cR.mul (christoffel M lam α (μ r)) (ω.val (consIdx β (updateIdx μ r lam))))) =
    (fun α : Fin d =>
      finSum cR fun r : Fin k =>
        finSum cR fun β : Fin d =>
          finSum cR fun lam : Fin d =>
            cR.mul (M.gInv α β)
              (cR.mul (christoffel M lam α (μ r)) (ω.val (consIdx β (updateIdx μ r lam))))) := by
    funext α
    have hβ : (fun β : Fin d =>
        cR.mul (M.gInv α β)
          (finSum cR fun r : Fin k =>
            finSum cR fun lam : Fin d =>
              cR.mul (christoffel M lam α (μ r)) (ω.val (consIdx β (updateIdx μ r lam))))) =
      (fun β : Fin d =>
        finSum cR fun r : Fin k =>
          finSum cR fun lam : Fin d =>
            cR.mul (M.gInv α β)
              (cR.mul (christoffel M lam α (μ r)) (ω.val (consIdx β (updateIdx μ r lam))))) := by
      funext β; rw [finSum_mul_left]; apply finSum_congr; intro r; rw [finSum_mul_left]
    rw [hβ, finSum_comm]
  rw [hstep1, finSum_comm]

private theorem covDerivForm_alt {k : Nat} (M : MetricJet cR d) (ω : FormJet cR d k) (α : Fin d) :
    IsAlternating cR (covDerivForm M ω α) := by
  intro μ i j hij
  unfold covDerivForm
  rw [ω.dval_alt α μ i j hij]
  have hsum : finSum cR (fun r : Fin k =>
      finSum cR fun lam : Fin d =>
        cR.mul (christoffel M lam α (swapIdx μ i j r)) (ω.val (updateIdx (swapIdx μ i j) r lam))) =
    cR.neg (finSum cR fun r : Fin k =>
      finSum cR fun lam : Fin d =>
        cR.mul (christoffel M lam α (μ r)) (ω.val (updateIdx μ r lam))) := by
    let sw : Fin k → Fin k := fun s => if s = i then j else if s = j then i else s
    have hswInv : ∀ s, sw (sw s) = s := by
      intro s; simp only [sw]
      by_cases hsi : s = i
      · subst hsi; simp [hij.symm]
      · by_cases hsj : s = j
        · subst hsj; simp [hsi]
        · simp [hsi, hsj]
    rw [← finSum_bijection cR sw sw hswInv hswInv]
    rw [← finSum_neg]
    apply finSum_congr; intro r
    rw [← finSum_neg]
    apply finSum_congr; intro lam
    have hidx : swapIdx μ i j (sw r) = μ r := by
      simp only [swapIdx, sw]
      by_cases hri : r = i
      · subst hri; simp [hij.symm]
      · by_cases hrj : r = j
        · subst hrj; simp [hri]
        · simp [hri, hrj]
    have hupd : updateIdx (swapIdx μ i j) (sw r) lam = swapIdx (updateIdx μ r lam) i j := by
      funext s
      simp only [updateIdx, swapIdx, sw]
      by_cases hri : r = i
      · subst hri
        by_cases hsi : s = r
        · subst hsi; simp [hij, hij.symm]
        · by_cases hsj : s = j
          · subst hsj; simp [hsi]
          · simp [hsi, hsj]
      · by_cases hrj : r = j
        · subst hrj
          by_cases hsi : s = i
          · subst hsi; simp [hri]
          · by_cases hsj : s = r
            · subst hsj; simp [hsi, hij]
            · simp [hsi, hsj, hri]
        · by_cases hsi : s = i
          · subst hsi; simp [hri, hrj, Ne.symm hri, Ne.symm hrj]
          · by_cases hsj : s = j
            · subst hsj; simp [hsi, hri, hrj, Ne.symm hri, Ne.symm hrj]
            · by_cases hsr : s = r
              · subst hsr; simp [hsi, hsj]
              · simp [hsi, hsj, hri, hrj, hsr]
    rw [hidx, hupd, ω.val_alt (updateIdx μ r lam) i j hij, mul_neg]
  rw [hsum]
  unfold sub; rw [neg_add]

private theorem codiffCov_alt {k : Nat} (M : MetricJet cR d) (ω : FormJet cR d (k + 1)) :
    IsAlternating cR (codiffCov M ω) := by
  intro μ i j hij
  unfold codiffCov
  rw [neg_neg]
  have h1 : finSum cR (fun α : Fin d =>
      finSum cR fun β : Fin d =>
        cR.mul (M.gInv α β) (covDerivForm M ω α (consIdx β (swapIdx μ i j)))) =
    cR.neg (finSum cR fun α : Fin d =>
      finSum cR fun β : Fin d =>
        cR.mul (M.gInv α β) (covDerivForm M ω α (consIdx β μ))) := by
    rw [← finSum_neg]
    apply finSum_congr; intro α
    rw [← finSum_neg]
    apply finSum_congr; intro β
    rw [← swapIdx_cons_succ, covDerivForm_alt M ω α (consIdx β μ) i.succ j.succ
        (fun h => hij (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))), mul_neg]
  rw [h1, neg_neg]

private theorem contract_extDeriv {k : Nat} (M : MetricJet cR d)
    (ω : FormJet cR d (k + 1)) (α : FormJet cR d k) :
    contract M ω.val (extDeriv α) =
      cR.mul (ofNat cR (k + 1))
        (finSum cR fun lam : Fin d =>
          tupleSum cR d k fun μ =>
            cR.mul (raiseTensor cR M.gInv ω.val (consIdx lam μ)) (α.dval lam μ)) := by
  unfold contract extDeriv
  have h1 : (fun ν : Fin (k + 1) → Fin d =>
      cR.mul (raiseTensor cR M.gInv ω.val ν)
        (finSum cR fun r : Fin (k + 1) => cR.mul (altSign cR r.val) (α.dval (ν r) (omitIdx ν r)))) =
    (fun ν => finSum cR fun r : Fin (k + 1) =>
      cR.mul (raiseTensor cR M.gInv ω.val ν) (cR.mul (altSign cR r.val) (α.dval (ν r) (omitIdx ν r)))) := by
    funext ν; exact finSum_mul_left cR _ _
  rw [h1, tupleSum_finSum_comm]
  have hconst : (fun r : Fin (k + 1) =>
      tupleSum cR d (k + 1) fun ν =>
        cR.mul (raiseTensor cR M.gInv ω.val ν)
          (cR.mul (altSign cR r.val) (α.dval (ν r) (omitIdx ν r)))) =
    (fun _ : Fin (k + 1) =>
      finSum cR fun lam : Fin d =>
        tupleSum cR d k fun μ =>
          cR.mul (raiseTensor cR M.gInv ω.val (consIdx lam μ)) (α.dval lam μ)) := by
    funext r
    rw [tupleSum_insertIdx cR r]
    apply finSum_congr; intro lam
    apply tupleSum_congr; intro μ
    rw [insertIdx_at, omitIdx_insertIdx,
        alt_insertIdx (raiseTensor_alt M.gInv ω.val_alt) r lam μ]
    rw [cR.mul_assoc, ← cR.mul_assoc (raiseTensor cR M.gInv ω.val (consIdx lam μ)),
        cR.mul_comm (raiseTensor cR M.gInv ω.val (consIdx lam μ)) (altSign cR r.val),
        ← cR.mul_assoc (altSign cR r.val), ← cR.mul_assoc (altSign cR r.val),
        altSign_mul_self, cR.one_mul]
  rw [hconst, finSum_const]

private theorem alt_symm_christoffel_zero {k : Nat} (M : MetricJet cR d)
    (ω : FormJet cR d (k + 1)) (α : FormJet cR d k) :
    finSum cR (fun lam : Fin d =>
      tupleSum cR d k fun μ =>
        finSum cR fun r : Fin k =>
          finSum cR fun σ : Fin d =>
            cR.mul (raiseTensor cR M.gInv ω.val (consIdx lam μ))
              (cR.mul (christoffel M σ lam (μ r)) (α.val (updateIdx μ r σ)))) = cR.zero := by
  have h1 : finSum cR (fun lam : Fin d =>
      tupleSum cR d k fun μ =>
        finSum cR fun r : Fin k =>
          finSum cR fun σ : Fin d =>
            cR.mul (raiseTensor cR M.gInv ω.val (consIdx lam μ))
              (cR.mul (christoffel M σ lam (μ r)) (α.val (updateIdx μ r σ)))) =
    finSum cR (fun r : Fin k =>
      finSum cR fun lam : Fin d =>
        tupleSum cR d k fun μ =>
          finSum cR fun σ : Fin d =>
            cR.mul (raiseTensor cR M.gInv ω.val (consIdx lam μ))
              (cR.mul (christoffel M σ lam (μ r)) (α.val (updateIdx μ r σ)))) := by
    rw [← finSum_comm]
    apply finSum_congr; intro lam
    rw [tupleSum_finSum_comm]
  rw [h1]
  have hzero : ∀ r : Fin k,
      finSum cR (fun lam : Fin d =>
        tupleSum cR d k fun μ =>
          finSum cR fun σ : Fin d =>
            cR.mul (raiseTensor cR M.gInv ω.val (consIdx lam μ))
              (cR.mul (christoffel M σ lam (μ r)) (α.val (updateIdx μ r σ)))) = cR.zero := by
    intro r
    apply eq_zero_of_eq_neg cR
    -- Swap lam and μ r by rewriting tupleSum via insertIdx (r.castSucc) ... actually use tupleSum_insertIdx!
    cases k with
    | zero => exact Fin.elim0 r
    | succ k' =>
      have hr : ∀ lam : Fin d,
          tupleSum cR d (k' + 1) (fun μ =>
            finSum cR fun σ : Fin d =>
              cR.mul (raiseTensor cR M.gInv ω.val (consIdx lam μ))
                (cR.mul (christoffel M σ lam (μ r)) (α.val (updateIdx μ r σ)))) =
          finSum cR (fun x : Fin d =>
            tupleSum cR d k' fun ν =>
              finSum cR fun σ : Fin d =>
                cR.mul (raiseTensor cR M.gInv ω.val (consIdx lam (insertIdx r x ν)))
                  (cR.mul (christoffel M σ lam x) (α.val (insertIdx r σ ν)))) := by
        intro lam
        rw [tupleSum_insertIdx cR r]
        apply finSum_congr; intro x
        apply tupleSum_congr; intro ν
        apply finSum_congr; intro σ
        have hupd : updateIdx (insertIdx r x ν) r σ = insertIdx r σ ν := by
          funext s; simp only [updateIdx, insertIdx]
          by_cases hsr : s = r
          · subst hsr; simp
          · have hne : s.val ≠ r.val := fun h => hsr (Fin.ext h)
            simp [hsr, hne]
        rw [insertIdx_at, hupd]
      have hcongr : (fun lam : Fin d =>
          tupleSum cR d (k' + 1) fun μ =>
            finSum cR fun σ : Fin d =>
              cR.mul (raiseTensor cR M.gInv ω.val (consIdx lam μ))
                (cR.mul (christoffel M σ lam (μ r)) (α.val (updateIdx μ r σ)))) =
        (fun lam : Fin d =>
          finSum cR fun x : Fin d =>
            tupleSum cR d k' fun ν =>
              finSum cR fun σ : Fin d =>
                cR.mul (raiseTensor cR M.gInv ω.val (consIdx lam (insertIdx r x ν)))
                  (cR.mul (christoffel M σ lam x) (α.val (insertIdx r σ ν)))) := funext hr
      rw [hcongr]
      have hcomm := finSum_comm cR (fun lam x =>
        tupleSum cR d k' fun ν => finSum cR fun σ : Fin d =>
          cR.mul (raiseTensor cR M.gInv ω.val (consIdx lam (insertIdx r x ν)))
            (cR.mul (christoffel M σ lam x) (α.val (insertIdx r σ ν))))
      refine Eq.trans hcomm ?_
      rw [← finSum_neg]
      apply finSum_congr; intro x
      rw [← finSum_neg]
      apply finSum_congr; intro lam
      rw [← tupleSum_neg]
      apply tupleSum_congr; intro ν
      rw [← finSum_neg]
      apply finSum_congr; intro σ
      have hne : (⟨0, Nat.zero_lt_succ (k' + 1)⟩ : Fin (k' + 2)) ≠ r.succ :=
        fun h => Nat.succ_ne_zero r.val (congrArg Fin.val h).symm
      have hsw := raiseTensor_alt M.gInv ω.val_alt (consIdx x (insertIdx r lam ν))
          ⟨0, Nat.zero_lt_succ (k' + 1)⟩ r.succ hne
      have heq : swapIdx (consIdx x (insertIdx r lam ν)) ⟨0, Nat.zero_lt_succ (k' + 1)⟩ r.succ =
          consIdx lam (insertIdx r x ν) := by
        funext s
        rcases s with ⟨sv, hsv⟩
        cases sv with
        | zero =>
          simp only [swapIdx, ite_true]
          exact insertIdx_at r lam ν
        | succ s' =>
          have h0 : (⟨s' + 1, hsv⟩ : Fin (k' + 2)) ≠ ⟨0, Nat.zero_lt_succ (k' + 1)⟩ :=
            fun h => Nat.succ_ne_zero s' (congrArg Fin.val h)
          by_cases hsr : s' = r.val
          · have h1 : (⟨s' + 1, hsv⟩ : Fin (k' + 2)) = r.succ := Fin.ext (congrArg Nat.succ hsr)
            have h2 : (⟨s', Nat.lt_of_succ_lt_succ hsv⟩ : Fin (k' + 1)) = r := Fin.ext hsr
            have hr0 : r.succ ≠ (⟨0, Nat.zero_lt_succ (k' + 1)⟩ : Fin (k' + 2)) :=
              fun h => Nat.succ_ne_zero r.val (congrArg Fin.val h)
            simp only [swapIdx, h1, hr0, ite_false, ite_true, consIdx_zero, consIdx_succ, insertIdx_at]
          · have h1 : (⟨s' + 1, hsv⟩ : Fin (k' + 2)) ≠ r.succ :=
              fun h => hsr (Nat.succ.inj (congrArg Fin.val h))
            simp only [swapIdx, h0, h1, ite_false]
            change insertIdx r lam ν ⟨s', Nat.lt_of_succ_lt_succ hsv⟩ =
              insertIdx r x ν ⟨s', Nat.lt_of_succ_lt_succ hsv⟩
            simp only [insertIdx, hsr, dite_false]
      rw [heq] at hsw
      rw [hsw, christoffel_symm M σ lam x, neg_mul]
  rw [finSum_congr cR hzero, finSum_zero]

private theorem adjointDiv_identity {k : Nat} (M : MetricJet cR d)
    (ω : FormJet cR d (k + 1)) (α : FormJet cR d k) :
    sub cR
      (cR.mul (ofNat cR (k + 1)) (contract M (codiffCov M ω) α.val))
      (contract M ω.val (extDeriv α)) =
    cR.neg (cR.mul (ofNat cR (k + 1)) (adjointDiv M ω α)) := by
  have hdiv : adjointDiv M ω α =
      sub cR
        (finSum cR fun lam : Fin d =>
          tupleSum cR d k fun μ =>
            cR.mul (raiseTensor cR M.gInv ω.val (consIdx lam μ)) (α.dval lam μ))
        (contract M (codiffCov M ω) α.val) := by
    unfold adjointDiv
    dsimp only
    -- Move the Christoffel term inside tupleSum
    have hchr : ∀ lam : Fin d,
        finSum cR (fun σ : Fin d =>
          cR.mul (christoffel M lam lam σ)
            (tupleSum cR d k fun μ =>
              cR.mul (raiseTensor cR M.gInv ω.val (consIdx σ μ)) (α.val μ))) =
        tupleSum cR d k (fun μ =>
          finSum cR fun σ : Fin d =>
            cR.mul (christoffel M lam lam σ)
              (cR.mul (raiseTensor cR M.gInv ω.val (consIdx σ μ)) (α.val μ))) := by
      intro lam
      rw [tupleSum_finSum_comm]
      apply finSum_congr; intro σ
      rw [tupleSum_mul_left]
    have hA : finSum cR (fun lam : Fin d =>
        cR.add
          (tupleSum cR d k fun μ =>
            cR.add
              (cR.mul (dRaiseTensor M ω.val (ω.dval lam) lam (consIdx lam μ)) (α.val μ))
              (cR.mul (raiseTensor cR M.gInv ω.val (consIdx lam μ)) (α.dval lam μ)))
          (finSum cR fun σ : Fin d =>
            cR.mul (christoffel M lam lam σ)
              (tupleSum cR d k fun μ =>
                cR.mul (raiseTensor cR M.gInv ω.val (consIdx σ μ)) (α.val μ)))) =
      cR.add
        (finSum cR fun lam : Fin d =>
          tupleSum cR d k fun μ =>
            cR.mul
              (cR.add (dRaiseTensor M ω.val (ω.dval lam) lam (consIdx lam μ))
                (finSum cR fun σ : Fin d =>
                  cR.mul (christoffel M lam lam σ)
                    (raiseTensor cR M.gInv ω.val (consIdx σ μ))))
              (α.val μ))
        (finSum cR fun lam : Fin d =>
          tupleSum cR d k fun μ =>
            cR.mul (raiseTensor cR M.gInv ω.val (consIdx lam μ)) (α.dval lam μ)) := by
      rw [← finSum_add]
      apply finSum_congr; intro lam
      rw [hchr lam, ← tupleSum_add, ← tupleSum_add]
      apply tupleSum_congr; intro μ
      rw [right_distrib, finSum_mul_right]
      have hassoc : (fun σ : Fin d =>
          cR.mul (christoffel M lam lam σ)
            (cR.mul (raiseTensor cR M.gInv ω.val (consIdx σ μ)) (α.val μ))) =
        (fun σ : Fin d =>
          cR.mul (cR.mul (christoffel M lam lam σ)
            (raiseTensor cR M.gInv ω.val (consIdx σ μ))) (α.val μ)) := by
        funext σ; rw [cR.mul_assoc]
      rw [hassoc, add_right_comm]
    rw [hA]
    -- Show that the extra tail Christoffel sum on μ is 0 by alt_symm_christoffel_zero + tupleSum_update_comm!
    have htail : finSum cR (fun lam : Fin d =>
        tupleSum cR d k fun μ =>
          cR.mul
            (finSum cR fun r : Fin k =>
              finSum cR fun σ : Fin d =>
                cR.mul (christoffel M (μ r) lam σ)
                  (raiseTensor cR M.gInv ω.val (consIdx lam (updateIdx μ r σ))))
            (α.val μ)) = cR.zero := by
      have h1 : finSum cR (fun lam : Fin d =>
          tupleSum cR d k fun μ =>
            cR.mul
              (finSum cR fun r : Fin k =>
                finSum cR fun σ : Fin d =>
                  cR.mul (christoffel M (μ r) lam σ)
                    (raiseTensor cR M.gInv ω.val (consIdx lam (updateIdx μ r σ))))
              (α.val μ)) =
        finSum cR (fun lam : Fin d =>
          finSum cR fun r : Fin k =>
            tupleSum cR d k fun μ =>
              finSum cR fun σ : Fin d =>
                cR.mul (raiseTensor cR M.gInv ω.val (consIdx lam (updateIdx μ r σ)))
                  (cR.mul (christoffel M (μ r) lam σ) (α.val μ))) := by
        apply finSum_congr; intro lam
        rw [← tupleSum_finSum_comm]
        apply tupleSum_congr; intro μ
        rw [finSum_mul_right]
        apply finSum_congr; intro r
        rw [finSum_mul_right]
        apply finSum_congr; intro σ
        rw [cR.mul_assoc, cR.mul_comm (christoffel M (μ r) lam σ),
            cR.mul_assoc, cR.mul_comm (α.val μ) (christoffel M (μ r) lam σ)]
      rw [h1]
      have h2 : (fun lam : Fin d =>
          finSum cR fun r : Fin k =>
            tupleSum cR d k fun μ =>
              finSum cR fun σ : Fin d =>
                cR.mul (raiseTensor cR M.gInv ω.val (consIdx lam (updateIdx μ r σ)))
                  (cR.mul (christoffel M (μ r) lam σ) (α.val μ))) =
        (fun lam : Fin d =>
          finSum cR fun r : Fin k =>
            tupleSum cR d k fun μ =>
              finSum cR fun σ : Fin d =>
                cR.mul (raiseTensor cR M.gInv ω.val (consIdx lam μ))
                  (cR.mul (christoffel M σ lam (μ r)) (α.val (updateIdx μ r σ)))) := by
        funext lam; apply finSum_congr; intro r
        have hupd := tupleSum_update_comm cR r
            (fun ν x => cR.mul (raiseTensor cR M.gInv ω.val (consIdx lam ν))
              (cR.mul (christoffel M x lam (ν r)) (α.val (updateIdx ν r x))))
        have hL : (fun μ => finSum cR fun σ =>
            cR.mul (raiseTensor cR M.gInv ω.val (consIdx lam (updateIdx μ r σ)))
              (cR.mul (christoffel M (μ r) lam σ) (α.val μ))) =
          (fun μ => finSum cR fun σ =>
            cR.mul (raiseTensor cR M.gInv ω.val (consIdx lam (updateIdx μ r σ)))
              (cR.mul (christoffel M (μ r) lam (updateIdx μ r σ r))
                (α.val (updateIdx (updateIdx μ r σ) r (μ r))))) := by
          funext μ; apply finSum_congr; intro σ
          have hu1 : updateIdx μ r σ r = σ := by simp [updateIdx]
          have hu2 : updateIdx (updateIdx μ r σ) r (μ r) = μ := by
            funext s; simp only [updateIdx]; by_cases hsr : s = r <;> simp [hsr]
          rw [hu1, hu2]
        rw [hL, hupd]
      rw [h2]
      have h3 : finSum cR (fun lam : Fin d =>
          finSum cR fun r : Fin k =>
            tupleSum cR d k fun μ =>
              finSum cR fun σ : Fin d =>
                cR.mul (raiseTensor cR M.gInv ω.val (consIdx lam μ))
                  (cR.mul (christoffel M σ lam (μ r)) (α.val (updateIdx μ r σ)))) =
        finSum cR (fun lam : Fin d =>
          tupleSum cR d k fun μ =>
            finSum cR fun r : Fin k =>
              finSum cR fun σ : Fin d =>
                cR.mul (raiseTensor cR M.gInv ω.val (consIdx lam μ))
                  (cR.mul (christoffel M σ lam (μ r)) (α.val (updateIdx μ r σ)))) := by
        apply finSum_congr; intro lam; rw [tupleSum_finSum_comm]
      rw [h3]
      exact alt_symm_christoffel_zero M ω α
    -- Add htail = 0 into the first term, then apply raise_covDeriv!
    have hcodiff : finSum cR (fun lam : Fin d =>
        tupleSum cR d k fun μ =>
          cR.mul
            (cR.add (dRaiseTensor M ω.val (ω.dval lam) lam (consIdx lam μ))
              (finSum cR fun σ : Fin d =>
                cR.mul (christoffel M lam lam σ)
                  (raiseTensor cR M.gInv ω.val (consIdx σ μ))))
            (α.val μ)) =
      cR.neg (contract M (codiffCov M ω) α.val) := by
      have hadd0 := (add_zero cR (finSum cR fun lam : Fin d =>
        tupleSum cR d k fun μ =>
          cR.mul
            (cR.add (dRaiseTensor M ω.val (ω.dval lam) lam (consIdx lam μ))
              (finSum cR fun σ : Fin d =>
                cR.mul (christoffel M lam lam σ)
                  (raiseTensor cR M.gInv ω.val (consIdx σ μ))))
            (α.val μ))).symm
      rw [hadd0, ← htail, ← finSum_add]
      have hcomb : finSum cR (fun lam : Fin d =>
          cR.add
            (tupleSum cR d k fun μ =>
              cR.mul
                (cR.add (dRaiseTensor M ω.val (ω.dval lam) lam (consIdx lam μ))
                  (finSum cR fun σ : Fin d =>
                    cR.mul (christoffel M lam lam σ)
                      (raiseTensor cR M.gInv ω.val (consIdx σ μ))))
                (α.val μ))
            (tupleSum cR d k fun μ =>
              cR.mul
                (finSum cR fun r : Fin k =>
                  finSum cR fun σ : Fin d =>
                    cR.mul (christoffel M (μ r) lam σ)
                      (raiseTensor cR M.gInv ω.val (consIdx lam (updateIdx μ r σ))))
                (α.val μ))) =
        finSum cR (fun lam : Fin d =>
          tupleSum cR d k fun μ =>
            cR.mul (raiseTensor cR M.gInv (covDerivForm M ω lam) (consIdx lam μ)) (α.val μ)) := by
        apply finSum_congr; intro lam
        rw [← tupleSum_add]
        apply tupleSum_congr; intro μ
        rw [← right_distrib]
        congr 1
        have hrc := raise_covDeriv M ω.val (ω.dval lam) lam (consIdx lam μ)
        rw [finSum_succ] at hrc
        have h0 : (fun σ : Fin d =>
            cR.mul (christoffel M (consIdx lam μ ⟨0, Nat.zero_lt_succ k⟩) lam σ)
              (raiseTensor cR M.gInv ω.val (updateIdx (consIdx lam μ) ⟨0, Nat.zero_lt_succ k⟩ σ))) =
          (fun σ : Fin d =>
            cR.mul (christoffel M lam lam σ) (raiseTensor cR M.gInv ω.val (consIdx σ μ))) := by
          funext σ; rw [consIdx_zero, updateIdx_cons_zero]
        have hs : (fun r : Fin k =>
            finSum cR fun σ : Fin d =>
              cR.mul (christoffel M (consIdx lam μ r.succ) lam σ)
                (raiseTensor cR M.gInv ω.val (updateIdx (consIdx lam μ) r.succ σ))) =
          (fun r : Fin k =>
            finSum cR fun σ : Fin d =>
              cR.mul (christoffel M (μ r) lam σ)
                (raiseTensor cR M.gInv ω.val (consIdx lam (updateIdx μ r σ)))) := by
          funext r; apply finSum_congr; intro σ; rw [consIdx_succ, updateIdx_cons_succ]
        rw [h0, hs] at hrc
        rw [cR.add_assoc, hrc]
        rfl
      rw [hcomb]
      unfold contract codiffCov
      rw [← tupleSum_finSum_comm, ← tupleSum_neg]
      apply tupleSum_congr; intro μ
      rw [raiseTensor_neg, neg_mul, neg_neg, raiseTensor_finSum, finSum_mul_right]
      apply finSum_congr; intro lam
      have hcons0 : consIdx lam μ 0 = lam := rfl
      have hconss : (fun r : Fin k => consIdx lam μ r.succ) = μ := rfl
      simp only [raiseTensor]
      rw [hcons0, hconss, raiseTensor_finSum, finSum_mul_right, finSum_mul_right]
      apply finSum_congr; intro β
      rw [raiseTensor_mul_left]
    rw [hcodiff, cR.add_comm]
    rfl
  rw [contract_extDeriv, hdiv, mul_sub, neg_sub]

end RiemannianLemmas

section PolarCounterexample

variable {R : Type} (cR : CommRingHalf R)

/-- Standard volume `m`-form `dx^0 ∧ ... ∧ dx^{m-1}` in `d` dimensions, defined via Laplace
expansion along `dx^{m-1}`. -/
private def stdForm {d : Nat} : ∀ m : Nat, (Fin m → Fin d) → R
  | 0, _ => cR.one
  | m + 1, μ =>
      finSum cR fun r : Fin (m + 1) =>
        if (μ r).val = m then
          cR.mul (altSign cR (m - r.val)) (stdForm m (omitIdx μ r))
        else cR.zero

private theorem stdForm_id {d : Nat} :
    ∀ (m : Nat) (hm : m ≤ d),
      stdForm cR (d := d) m (fun i : Fin m => ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩) = cR.one := by
  intro m hm
  induction m with
  | zero => rfl
  | succ m' ih =>
    simp only [stdForm]
    have h1 : (fun r : Fin (m' + 1) =>
        if r.val = m' then
          cR.mul (altSign cR (m' - r.val))
            (stdForm cR m' (omitIdx (fun i : Fin (m' + 1) => ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩) r))
        else cR.zero) =
      (fun r : Fin (m' + 1) =>
        if r = ⟨m', Nat.lt_succ_self m'⟩ then cR.one else cR.zero) := by
      funext r
      by_cases hr : r = ⟨m', Nat.lt_succ_self m'⟩
      · subst hr
        have homit : omitIdx (fun i : Fin (m' + 1) => ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩)
            ⟨m', Nat.lt_succ_self m'⟩ =
          fun i : Fin m' => ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hm)⟩ := by
          funext s
          simp [omitIdx, succAboveIdx, s.isLt]
        rw [homit, ih (Nat.le_of_succ_le hm)]
        simp [altSign, cR.one_mul]
      · have hrv : r.val ≠ m' := fun h => hr (Fin.ext h)
        simp [hr, hrv]
    rw [h1]
    exact finSum_ite_eq cR ⟨m', Nat.lt_succ_self m'⟩ (fun _ => cR.one)

private theorem stdForm_alt {d : Nat} :
    ∀ m : Nat, IsAlternating cR (stdForm cR (d := d) m) := by
  intro m
  induction m with
  | zero => intro _ i; exact Fin.elim0 i
  | succ m' ih =>
    intro μ i j hij
    -- Helper: prove adjacent swap (k, k+1), then any swap follows or prove general swap directly
    -- Direct proof for any i ≠ j using bijection `sw` on Fin (m' + 1):
    simp only [stdForm]
    let sw : Fin (m' + 1) → Fin (m' + 1) := fun s => if s = i then j else if s = j then i else s
    have hswInv : ∀ s, sw (sw s) = s := by
      intro s; simp only [sw]
      by_cases hsi : s = i
      · subst hsi; simp [hij.symm]
      · by_cases hsj : s = j
        · subst hsj; simp [hsi]
        · simp [hsi, hsj]
    -- First handle adjacent swap `j = i + 1`? Even simpler: prove for arbitrary `i < j` by
    -- induction on `j.val - i.val`, OR compute the exact sign for `omitIdx (swapIdx μ i j) (sw r)`!
    -- Wait: let's check `omitIdx (swapIdx μ i j) (sw r)` directly!
    -- Case 1: r = i (so sw r = j). Moving from omitting i to omitting j shifts the element at i..j
    --         Wait: it's MUCH cleaner to prove `stdForm_alt_adj` (for adjacent `p, p+1`), then derive
    --         general `swapIdx μ i j` from adjacent swaps!
    have hadj : ∀ (ν : Fin (m' + 1) → Fin d) (p : Fin m'),
        stdForm cR (m' + 1)
          (swapIdx ν ⟨p.val, Nat.lt_trans p.isLt (Nat.lt_succ_self m')⟩ p.succ) =
        cR.neg (stdForm cR (m' + 1) ν) := by
      intro ν p
      let p0 : Fin (m' + 1) := ⟨p.val, Nat.lt_trans p.isLt (Nat.lt_succ_self m')⟩
      let p1 : Fin (m' + 1) := p.succ
      have hp0v : p0.val = p.val := rfl
      have hp1v : p1.val = p.val + 1 := rfl
      have hp01 : p0 ≠ p1 := fun h => Nat.ne_of_lt (Nat.lt_succ_self p.val) (congrArg Fin.val h)
      let swp : Fin (m' + 1) → Fin (m' + 1) := fun s => if s = p0 then p1 else if s = p1 then p0 else s
      have hswpInv : ∀ s, swp (swp s) = s := by
        intro s; simp only [swp]
        by_cases h0 : s = p0
        · subst h0; simp [hp01.symm]
        · by_cases h1 : s = p1
          · subst h1; simp [h0]
          · simp [h0, h1]
      simp only [stdForm]
      rw [← finSum_bijection cR swp swp hswpInv hswpInv, ← finSum_neg]
      apply finSum_congr; intro r
      have hval : swapIdx ν p0 p1 (swp r) = ν r := by
        simp only [swapIdx, swp]
        by_cases h0 : r = p0
        · subst h0; simp [hp01.symm]
        · by_cases h1 : r = p1
          · subst h1; simp [h0]
          · simp [h0, h1]
      rw [hval]
      by_cases hrm : (ν r).val = m'
      · simp only [hrm, ite_true]
        by_cases hr0 : r = p0
        · subst hr0
          have hswp : swp p0 = p1 := by simp [swp]
          have homit : omitIdx (swapIdx ν p0 p1) p1 = omitIdx ν p0 := by
            funext s
            simp only [omitIdx, succAboveIdx, swapIdx]
            by_cases hslt : s.val < p.val
            · have hslt1 : s.val < p1.val := by omega
              have hne0 : (⟨s.val, Nat.lt_trans s.isLt (Nat.lt_succ_self m')⟩ : Fin (m' + 1)) ≠ p0 :=
                fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
              have hne1 : (⟨s.val, Nat.lt_trans s.isLt (Nat.lt_succ_self m')⟩ : Fin (m' + 1)) ≠ p1 :=
                fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
              simp only [hp0v, hslt, hslt1, hne0, hne1, ite_true, ite_false]
            · by_cases hseq : s.val = p.val
              · have hslt1 : s.val < p1.val := by omega
                have hnotlt : ¬ (s.val < p0.val) := by omega
                have heq0 : (⟨s.val, Nat.lt_trans s.isLt (Nat.lt_succ_self m')⟩ : Fin (m' + 1)) = p0 :=
                  Fin.ext hseq
                have hps : (⟨s.val + 1, Nat.succ_lt_succ s.isLt⟩ : Fin (m' + 1)) = p1 :=
                  Fin.ext (by dsimp; omega)
                simp only [hslt1, hnotlt, ite_true, ite_false, heq0, hps]
              · have hslt1 : ¬ (s.val < p1.val) := by omega
                have hnotlt : ¬ (s.val < p0.val) := by omega
                have hne0 : (⟨s.val + 1, Nat.succ_lt_succ s.isLt⟩ : Fin (m' + 1)) ≠ p0 :=
                  fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
                have hne1 : (⟨s.val + 1, Nat.succ_lt_succ s.isLt⟩ : Fin (m' + 1)) ≠ p1 :=
                  fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
                simp only [hslt1, hnotlt, hne0, hne1, ite_false]
          rw [hswp, homit]
          have hsub : m' - p0.val = (m' - p1.val) + 1 := by omega
          rw [hsub, altSign_succ, neg_mul, neg_neg]
        · by_cases hr1 : r = p1
          · subst hr1
            have hswp : swp p1 = p0 := by simp [swp, hp01.symm]
            have homit : omitIdx (swapIdx ν p0 p1) p0 = omitIdx ν p1 := by
              funext s
              simp only [omitIdx, succAboveIdx, swapIdx]
              by_cases hslt : s.val < p.val
              · have hslt1 : s.val < p1.val := by omega
                have hlt0 : s.val < p0.val := by omega
                have hne0 : (⟨s.val, Nat.lt_trans s.isLt (Nat.lt_succ_self m')⟩ : Fin (m' + 1)) ≠ p0 :=
                  fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
                have hne1 : (⟨s.val, Nat.lt_trans s.isLt (Nat.lt_succ_self m')⟩ : Fin (m' + 1)) ≠ p1 :=
                  fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
                simp only [hlt0, hslt1, hne0, hne1, ite_true, ite_false]
              · by_cases hseq : s.val = p.val
                · have hslt1 : s.val < p1.val := by omega
                  have hnotlt : ¬ (s.val < p0.val) := by omega
                  have heq1 : (⟨s.val + 1, Nat.succ_lt_succ s.isLt⟩ : Fin (m' + 1)) = p1 :=
                    Fin.ext (by dsimp; omega)
                  have hne0 : (⟨s.val + 1, Nat.succ_lt_succ s.isLt⟩ : Fin (m' + 1)) ≠ p0 :=
                    fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
                  have heq0 : (⟨s.val, Nat.lt_trans s.isLt (Nat.lt_succ_self m')⟩ : Fin (m' + 1)) = p0 :=
                    Fin.ext hseq
                  simp only [hnotlt, hslt1, heq1, heq0, hp01.symm, ite_true, ite_false]
                · have hslt1 : ¬ (s.val < p1.val) := by omega
                  have hnotlt : ¬ (s.val < p0.val) := by omega
                  have hne0 : (⟨s.val + 1, Nat.succ_lt_succ s.isLt⟩ : Fin (m' + 1)) ≠ p0 :=
                    fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
                  have hne1 : (⟨s.val + 1, Nat.succ_lt_succ s.isLt⟩ : Fin (m' + 1)) ≠ p1 :=
                    fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
                  simp only [hnotlt, hslt1, hne0, hne1, ite_false]
            rw [hswp, homit]
            have hsub : m' - p0.val = (m' - p1.val) + 1 := by omega
            rw [hsub, altSign_succ, neg_mul]
          · have hswp : swp r = r := by simp [swp, hr0, hr1]
            rw [hswp]
            have hrv0 : r.val ≠ p.val := fun h => hr0 (Fin.ext h)
            have hrv1 : r.val ≠ p.val + 1 := fun h => hr1 (Fin.ext h)
            by_cases hlt : p.val < r.val
            · have hp1lt : p.val + 1 < r.val := by omega
              let q0 : Fin m' := ⟨p.val, p.isLt⟩
              let q1 : Fin m' := ⟨p.val + 1, by omega⟩
              have hq0v : q0.val = p.val := rfl
              have hq1v : q1.val = p.val + 1 := rfl
              have hq01 : q0 ≠ q1 := fun h => Nat.ne_of_lt (Nat.lt_succ_self p.val) (congrArg Fin.val h)
              have homit : omitIdx (swapIdx ν p0 p1) r = swapIdx (omitIdx ν r) q0 q1 := by
                funext s
                simp only [omitIdx, succAboveIdx, swapIdx]
                by_cases hsq0 : s = q0
                · subst hsq0
                  have h1 : q0.val < r.val := by omega
                  have h2 : q1.val < r.val := by omega
                  have h3 : (⟨q0.val, Nat.lt_trans q0.isLt (Nat.lt_succ_self m')⟩ : Fin (m' + 1)) = p0 := rfl
                  have h4 : (⟨q1.val, Nat.lt_trans q1.isLt (Nat.lt_succ_self m')⟩ : Fin (m' + 1)) = p1 :=
                    Fin.ext (by dsimp; omega)
                  simp only [h1, h2, h3, h4, ite_true]
                · by_cases hsq1 : s = q1
                  · subst hsq1
                    have h1 : q0.val < r.val := by omega
                    have h2 : q1.val < r.val := by omega
                    have h3 : (⟨q0.val, Nat.lt_trans q0.isLt (Nat.lt_succ_self m')⟩ : Fin (m' + 1)) = p0 := rfl
                    have h4 : (⟨q1.val, Nat.lt_trans q1.isLt (Nat.lt_succ_self m')⟩ : Fin (m' + 1)) = p1 :=
                      Fin.ext (by dsimp; omega)
                    simp only [hsq0, h1, h2, h3, h4, hp01.symm, ite_true, ite_false]
                  · by_cases hsltr : s.val < r.val
                    · have hne0 : (⟨s.val, Nat.lt_trans s.isLt (Nat.lt_succ_self m')⟩ : Fin (m' + 1)) ≠ p0 :=
                        fun h => hsq0 (Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv ⊢; omega))
                      have hne1 : (⟨s.val, Nat.lt_trans s.isLt (Nat.lt_succ_self m')⟩ : Fin (m' + 1)) ≠ p1 :=
                        fun h => hsq1 (Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv ⊢; omega))
                      simp only [hsq0, hsq1, hsltr, hne0, hne1, ite_true, ite_false]
                    · have hne0 : (⟨s.val + 1, Nat.succ_lt_succ s.isLt⟩ : Fin (m' + 1)) ≠ p0 :=
                        fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
                      have hne1 : (⟨s.val + 1, Nat.succ_lt_succ s.isLt⟩ : Fin (m' + 1)) ≠ p1 :=
                        fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
                      simp only [hsq0, hsq1, hsltr, hne0, hne1, ite_false]
              rw [homit, ih (omitIdx ν r) q0 q1 hq01, mul_neg]
            · have hrltp : r.val < p.val := by omega
              let q0 : Fin m' := ⟨p.val - 1, by omega⟩
              let q1 : Fin m' := ⟨p.val, p.isLt⟩
              have hq0v : q0.val = p.val - 1 := rfl
              have hq1v : q1.val = p.val := rfl
              have hq01 : q0 ≠ q1 := fun h => by have hv := congrArg Fin.val h; omega
              have homit : omitIdx (swapIdx ν p0 p1) r = swapIdx (omitIdx ν r) q0 q1 := by
                funext s
                simp only [omitIdx, succAboveIdx, swapIdx]
                by_cases hsq0 : s = q0
                · subst hsq0
                  have h1 : ¬ (q0.val < r.val) := by omega
                  have h2 : ¬ (q1.val < r.val) := by omega
                  have h3 : (⟨q0.val + 1, Nat.succ_lt_succ q0.isLt⟩ : Fin (m' + 1)) = p0 :=
                    Fin.ext (by dsimp; omega)
                  have h4 : (⟨q1.val + 1, Nat.succ_lt_succ q1.isLt⟩ : Fin (m' + 1)) = p1 :=
                    Fin.ext (by dsimp; omega)
                  simp only [h1, h2, h3, h4, ite_true, ite_false]
                · by_cases hsq1 : s = q1
                  · subst hsq1
                    have h1 : ¬ (q0.val < r.val) := by omega
                    have h2 : ¬ (q1.val < r.val) := by omega
                    have h3 : (⟨q0.val + 1, Nat.succ_lt_succ q0.isLt⟩ : Fin (m' + 1)) = p0 :=
                      Fin.ext (by dsimp; omega)
                    have h4 : (⟨q1.val + 1, Nat.succ_lt_succ q1.isLt⟩ : Fin (m' + 1)) = p1 :=
                      Fin.ext (by dsimp; omega)
                    simp only [hsq0, h1, h2, h3, h4, hp01.symm, ite_true, ite_false]
                  · by_cases hsltr : s.val < r.val
                    · have hne0 : (⟨s.val, Nat.lt_trans s.isLt (Nat.lt_succ_self m')⟩ : Fin (m' + 1)) ≠ p0 :=
                        fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
                      have hne1 : (⟨s.val, Nat.lt_trans s.isLt (Nat.lt_succ_self m')⟩ : Fin (m' + 1)) ≠ p1 :=
                        fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
                      simp only [hsq0, hsq1, hsltr, hne0, hne1, ite_true, ite_false]
                    · have hne0 : (⟨s.val + 1, Nat.succ_lt_succ s.isLt⟩ : Fin (m' + 1)) ≠ p0 :=
                        fun h => hsq0 (Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv ⊢; omega))
                      have hne1 : (⟨s.val + 1, Nat.succ_lt_succ s.isLt⟩ : Fin (m' + 1)) ≠ p1 :=
                        fun h => hsq1 (Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv ⊢; omega))
                      simp only [hsq0, hsq1, hsltr, hne0, hne1, ite_false]
              rw [homit, ih (omitIdx ν r) q0 q1 hq01, mul_neg]
      · simp [hrm, neg_zero]
    -- Derive general swap (i, j) from adjacent swaps by induction on |j - i|
    have hlt_swap : ∀ (gap : Nat) (a b : Fin (m' + 1)) (ν : Fin (m' + 1) → Fin d),
        a.val < b.val → b.val - a.val = gap →
        stdForm cR (m' + 1) (swapIdx ν a b) = cR.neg (stdForm cR (m' + 1) ν) := by
      intro gap
      induction gap with
      | zero => intro a b _ hlt hgap; omega
      | succ g ihg =>
        intro a b ν hlt hgap
        cases g with
        | zero =>
          have ham : a.val < m' := by omega
          let p : Fin m' := ⟨a.val, ham⟩
          have ha : a = ⟨p.val, Nat.lt_trans p.isLt (Nat.lt_succ_self m')⟩ := rfl
          have hb : b = p.succ := Fin.ext (by show b.val = a.val + 1; omega)
          rw [ha, hb]
          exact hadj ν p
        | succ g' =>
          have ham : a.val < m' := by omega
          let p : Fin m' := ⟨a.val, ham⟩
          let mid : Fin (m' + 1) := p.succ
          have hmidv : mid.val = a.val + 1 := rfl
          have ha_mid : a ≠ mid := fun h => by have hv := congrArg Fin.val h; omega
          have hmid_b : mid ≠ b := fun h => by have hv := congrArg Fin.val h; omega
          have hab : a ≠ b := fun h => by have hv := congrArg Fin.val h; omega
          have hdecomp : swapIdx ν a b = swapIdx (swapIdx (swapIdx ν mid b) a mid) mid b := by
            funext s; simp only [swapIdx]
            by_cases hsa : s = a
            · subst hsa; simp [ha_mid, hab]
            · by_cases hsm : s = mid
              · subst hsm; simp [ha_mid.symm, hmid_b, hmid_b.symm, hab.symm]
              · by_cases hsb : s = b
                · subst hsb; simp [hsa, hsm, ha_mid, ha_mid.symm, hab]
                · simp [hsa, hsm, hsb]
          have hstep_am : ∀ ρ, stdForm cR (m' + 1) (swapIdx ρ a mid) =
              cR.neg (stdForm cR (m' + 1) ρ) := fun ρ => hadj ρ p
          have hstep_mb : ∀ ρ, stdForm cR (m' + 1) (swapIdx ρ mid b) =
              cR.neg (stdForm cR (m' + 1) ρ) := fun ρ =>
            ihg mid b ρ (by omega) (by omega)
          rw [hdecomp, hstep_mb, hstep_am, hstep_mb, neg_neg]
    change stdForm cR (m' + 1) (swapIdx μ i j) = cR.neg (stdForm cR (m' + 1) μ)
    by_cases hlt : i.val < j.val
    · exact hlt_swap (j.val - i.val) i j μ hlt rfl
    · have hgt : j.val < i.val := by
        have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
        omega
      have hcomm : swapIdx μ i j = swapIdx μ j i := by
        funext s; simp only [swapIdx]
        by_cases hsi : s = i
        · subst hsi; simp [hij]
        · by_cases hsj : s = j
          · subst hsj; simp [hsi]
          · simp [hsi, hsj]
      rw [hcomm]
      exact hlt_swap (i.val - j.val) j i μ hgt rfl

/-- If `v < m` does not appear in `μ : Fin m → Fin d`, then `stdForm cR m μ = 0`. -/
private theorem stdForm_eq_zero_of_missing {d : Nat} :
    ∀ (m : Nat) (μ : Fin m → Fin d) (v : Nat),
      v < m → (∀ r : Fin m, (μ r).val ≠ v) → stdForm cR (d := d) m μ = cR.zero := by
  intro m
  induction m with
  | zero => intro _ v hv; omega
  | succ m' ih =>
    intro μ v hv hmiss
    simp only [stdForm]
    have h0 : (fun r : Fin (m' + 1) =>
        if (μ r).val = m' then
          cR.mul (altSign cR (m' - r.val)) (stdForm cR m' (omitIdx μ r))
        else cR.zero) = fun _ => cR.zero := by
      funext r
      by_cases hrm : (μ r).val = m'
      · by_cases hvm : v = m'
        · subst hvm; exact absurd hrm (hmiss r)
        · have hvlt : v < m' := by omega
          have hmiss' : ∀ s : Fin m', (omitIdx μ r s).val ≠ v := fun s => hmiss (succAboveIdx r s)
          rw [if_pos hrm, ih (omitIdx μ r) v hvlt hmiss', mul_zero]
      · simp [hrm]
    rw [h0, finSum_zero]

/-- Polar-coordinates flat metric jet `ds² = dr² + r² dθ² + ∑_{m≥2} (dx^m)²` at `r = 1`. -/
private def polarMetric (d : Nat) : MetricJet cR d where
  g i j := if i = j then cR.one else cR.zero
  gInv i j := if i = j then cR.one else cR.zero
  dg α i j := if α.val = 0 ∧ i.val = 1 ∧ j.val = 1 then cR.add cR.one cR.one else cR.zero
  g_symm i j := by
    by_cases hij : i = j
    · subst hij; rfl
    · have hji : j ≠ i := fun h => hij h.symm; simp [hij, hji]
  gInv_symm i j := by
    by_cases hij : i = j
    · subst hij; rfl
    · have hji : j ≠ i := fun h => hij h.symm; simp [hij, hji]
  dg_symm α i j := by
    by_cases h : α.val = 0 ∧ i.val = 1 ∧ j.val = 1
    · rcases h with ⟨h0, h1, h2⟩; simp [h0, h1, h2]
    · have h' : ¬ (α.val = 0 ∧ j.val = 1 ∧ i.val = 1) := fun ⟨h0, h2, h1⟩ => h ⟨h0, h1, h2⟩
      simp [h, h']
  gInv_mul_g i j := by
    have h1 : (fun m : Fin d =>
        cR.mul (if i = m then cR.one else cR.zero) (if m = j then cR.one else cR.zero)) =
      (fun m : Fin d => if m = i then (if i = j then cR.one else cR.zero) else cR.zero) := by
      funext m
      by_cases hmi : m = i
      · subst hmi
        by_cases hij : m = j
        · subst hij; simp [cR.one_mul]
        · simp [hij, mul_zero]
      · have him : i ≠ m := fun h => hmi h.symm
        simp [hmi, him, zero_mul]
    rw [h1]
    exact finSum_ite_eq cR i (fun _ => if i = j then cR.one else cR.zero)

private theorem polarChristoffel {d : Nat} (lam α β : Fin d) :
    christoffel (polarMetric cR d) lam α β =
      if (lam.val = 1 ∧ α.val = 0 ∧ β.val = 1) ∨ (lam.val = 1 ∧ α.val = 1 ∧ β.val = 0) then
        cR.one
      else if lam.val = 0 ∧ α.val = 1 ∧ β.val = 1 then
        cR.neg cR.one
      else cR.zero := by
  unfold christoffel polarMetric
  dsimp only
  have hsum : finSum cR (fun σ : Fin d =>
      cR.mul (if lam = σ then cR.one else cR.zero)
        (sub cR
          (cR.add
            (if α.val = 0 ∧ β.val = 1 ∧ σ.val = 1 then cR.add cR.one cR.one else cR.zero)
            (if β.val = 0 ∧ α.val = 1 ∧ σ.val = 1 then cR.add cR.one cR.one else cR.zero))
          (if σ.val = 0 ∧ α.val = 1 ∧ β.val = 1 then cR.add cR.one cR.one else cR.zero))) =
    sub cR
      (cR.add
        (if α.val = 0 ∧ β.val = 1 ∧ lam.val = 1 then cR.add cR.one cR.one else cR.zero)
        (if β.val = 0 ∧ α.val = 1 ∧ lam.val = 1 then cR.add cR.one cR.one else cR.zero))
      (if lam.val = 0 ∧ α.val = 1 ∧ β.val = 1 then cR.add cR.one cR.one else cR.zero) := by
    have h1 : (fun σ : Fin d =>
        cR.mul (if lam = σ then cR.one else cR.zero)
          (sub cR
            (cR.add
              (if α.val = 0 ∧ β.val = 1 ∧ σ.val = 1 then cR.add cR.one cR.one else cR.zero)
              (if β.val = 0 ∧ α.val = 1 ∧ σ.val = 1 then cR.add cR.one cR.one else cR.zero))
            (if σ.val = 0 ∧ α.val = 1 ∧ β.val = 1 then cR.add cR.one cR.one else cR.zero))) =
      (fun σ : Fin d =>
        if lam = σ then
          sub cR
            (cR.add
              (if α.val = 0 ∧ β.val = 1 ∧ σ.val = 1 then cR.add cR.one cR.one else cR.zero)
              (if β.val = 0 ∧ α.val = 1 ∧ σ.val = 1 then cR.add cR.one cR.one else cR.zero))
            (if σ.val = 0 ∧ α.val = 1 ∧ β.val = 1 then cR.add cR.one cR.one else cR.zero)
        else cR.zero) := by
      funext σ
      by_cases h : lam = σ
      · subst h; simp [cR.one_mul]
      · simp [h, zero_mul]
    rw [h1]
    exact finSum_ite_eq' cR lam _
  rw [hsum]
  by_cases h1 : lam.val = 1 ∧ α.val = 0 ∧ β.val = 1
  · rcases h1 with ⟨hl, ha, hb⟩
    simp only [hl, ha, hb, true_and, true_or, ite_true, Nat.one_ne_zero, Nat.zero_ne_one,
      false_and, ite_false]
    rw [add_zero, sub_zero, cR.mul_comm, cR.two_mul_half]
  · by_cases h2 : lam.val = 1 ∧ α.val = 1 ∧ β.val = 0
    · rcases h2 with ⟨hl, ha, hb⟩
      simp only [hl, ha, hb, true_and, or_true, ite_true, Nat.one_ne_zero, Nat.zero_ne_one,
        false_and, ite_false]
      rw [cR.zero_add, sub_zero, cR.mul_comm, cR.two_mul_half]
    · by_cases h3 : lam.val = 0 ∧ α.val = 1 ∧ β.val = 1
      · rcases h3 with ⟨hl, ha, hb⟩
        simp only [hl, ha, hb, true_and, ite_true, Nat.zero_ne_one, Nat.one_ne_zero,
          false_and, or_self, ite_false]
        rw [cR.zero_add]
        unfold sub
        rw [cR.zero_add, mul_neg, cR.mul_comm, cR.two_mul_half]
      · have ha1 : ¬ (α.val = 0 ∧ β.val = 1 ∧ lam.val = 1) := fun ⟨ha, hb, hl⟩ => h1 ⟨hl, ha, hb⟩
        have ha2 : ¬ (β.val = 0 ∧ α.val = 1 ∧ lam.val = 1) := fun ⟨hb, ha, hl⟩ => h2 ⟨hl, ha, hb⟩
        simp only [h1, h2, h3, ha1, ha2, or_self, ite_false]
        rw [cR.zero_add, sub_zero, mul_zero]

/-- Parallel `(k + 1)`-form `r dr ∧ dθ ∧ dx^2 ∧ ... ∧ dx^k` at `r = 1`. -/
private def polarForm (d k : Nat) : FormJet cR d (k + 1) where
  val := stdForm cR (k + 1)
  dval α μ := if α.val = 0 then stdForm cR (k + 1) μ else cR.zero
  val_alt := stdForm_alt cR (k + 1)
  dval_alt α μ i j hij := by
    by_cases h0 : α.val = 0
    · simp only [h0, ite_true]; exact stdForm_alt cR (k + 1) μ i j hij
    · simp [h0, neg_zero]

private theorem polarForm_parallel {d k : Nat} (hd : 2 ≤ d) (hk1 : 1 ≤ k)
    (α : Fin d) (ν : Fin (k + 1) → Fin d) :
    covDerivForm (polarMetric cR d) (polarForm cR d k) α ν = cR.zero := by
  unfold covDerivForm
  dsimp only [polarForm]
  let f0 : Fin d := ⟨0, Nat.lt_of_lt_of_le (by decide) hd⟩
  let f1 : Fin d := ⟨1, hd⟩
  by_cases hα0 : α.val = 0
  · simp only [hα0, ite_true]
    have hsum : finSum cR (fun r : Fin (k + 1) =>
        finSum cR fun lam : Fin d =>
          cR.mul (christoffel (polarMetric cR d) lam α (ν r))
            (stdForm cR (k + 1) (updateIdx ν r lam))) = stdForm cR (k + 1) ν := by
      have hinner : ∀ r : Fin (k + 1),
          finSum cR (fun lam : Fin d =>
            cR.mul (christoffel (polarMetric cR d) lam α (ν r))
              (stdForm cR (k + 1) (updateIdx ν r lam))) =
          if (ν r).val = 1 then stdForm cR (k + 1) ν else cR.zero := by
        intro r
        have hlam : (fun lam : Fin d =>
            cR.mul (christoffel (polarMetric cR d) lam α (ν r))
              (stdForm cR (k + 1) (updateIdx ν r lam))) =
          (fun lam : Fin d =>
            if lam = f1 then
              if (ν r).val = 1 then stdForm cR (k + 1) ν else cR.zero
            else cR.zero) := by
          funext lam
          rw [polarChristoffel cR lam α (ν r)]
          by_cases hlf : lam = f1
          · subst hlf
            by_cases hν1 : (ν r).val = 1
            · have hupd : updateIdx ν r f1 = ν := by
                funext s; simp only [updateIdx]
                by_cases hsr : s = r
                · subst hsr; simp only [ite_true]; exact Fin.ext (show f1.val = (ν s).val from hν1.symm)
                · simp [hsr]
              simp [f1, hα0, hν1, hupd, cR.one_mul]
            · simp [f1, hα0, hν1, zero_mul]
          · have hlv : lam.val ≠ 1 := fun h => hlf (Fin.ext h)
            simp [hlf, hlv, hα0, zero_mul]
        rw [hlam]
        exact finSum_ite_eq cR f1 (fun _ => if (ν r).val = 1 then stdForm cR (k + 1) ν else cR.zero)
      rw [finSum_congr cR hinner]
      by_cases hex : ∃ r : Fin (k + 1), (ν r).val = 1
      · rcases hex with ⟨r₀, hr₀⟩
        by_cases hdup : ∃ r₁ : Fin (k + 1), r₁ ≠ r₀ ∧ (ν r₁).val = 1
        · rcases hdup with ⟨r₁, hne, hr₁⟩
          have h0 := alt_eq_zero_of_eq (stdForm_alt cR (k + 1)) ν hne (Fin.ext (hr₁.trans hr₀.symm))
          rw [h0]
          have hz : (fun r : Fin (k + 1) => if (ν r).val = 1 then cR.zero else cR.zero) = fun _ => cR.zero := by
            funext r; split <;> rfl
          rw [hz, finSum_zero]
        · have huniq : (fun r : Fin (k + 1) => if (ν r).val = 1 then stdForm cR (k + 1) ν else cR.zero) =
            (fun r : Fin (k + 1) => if r = r₀ then stdForm cR (k + 1) ν else cR.zero) := by
            funext r
            by_cases hrr : r = r₀
            · subst hrr; simp [hr₀]
            · have hne1 : (ν r).val ≠ 1 := fun h => hdup ⟨r, hrr, h⟩
              simp [hrr, hne1]
          rw [huniq]
          exact finSum_ite_eq cR r₀ (fun _ => stdForm cR (k + 1) ν)
      · have hmiss : ∀ r : Fin (k + 1), (ν r).val ≠ 1 := fun r h => hex ⟨r, h⟩
        have h0 := stdForm_eq_zero_of_missing cR (k + 1) ν 1 (by omega) hmiss
        have hz : (fun r : Fin (k + 1) => if (ν r).val = 1 then stdForm cR (k + 1) ν else cR.zero) =
            fun _ => cR.zero := by
          funext r; simp [hmiss r]
        rw [hz, finSum_zero, h0]
    rw [hsum, sub_self]
  · simp only [hα0, ite_false]
    unfold sub; rw [cR.zero_add]
    have hzero : finSum cR (fun r : Fin (k + 1) =>
        finSum cR fun lam : Fin d =>
          cR.mul (christoffel (polarMetric cR d) lam α (ν r))
            (stdForm cR (k + 1) (updateIdx ν r lam))) = cR.zero := by
      by_cases hα1 : α.val = 1
      · have hinner : ∀ r : Fin (k + 1),
            finSum cR (fun lam : Fin d =>
              cR.mul (christoffel (polarMetric cR d) lam α (ν r))
                (stdForm cR (k + 1) (updateIdx ν r lam))) =
            if (ν r).val = 0 then stdForm cR (k + 1) (updateIdx ν r f1)
            else if (ν r).val = 1 then cR.neg (stdForm cR (k + 1) (updateIdx ν r f0))
            else cR.zero := by
          intro r
          by_cases hν0 : (ν r).val = 0
          · simp only [hν0, ite_true]
            have hlam : (fun lam : Fin d =>
                cR.mul (christoffel (polarMetric cR d) lam α (ν r))
                  (stdForm cR (k + 1) (updateIdx ν r lam))) =
              (fun lam : Fin d => if lam = f1 then stdForm cR (k + 1) (updateIdx ν r f1) else cR.zero) := by
              funext lam; rw [polarChristoffel cR lam α (ν r)]
              by_cases hlf : lam = f1
              · subst hlf; simp [f1, hα1, hν0, cR.one_mul]
              · have hlv : lam.val ≠ 1 := fun h => hlf (Fin.ext h)
                simp [hlf, hlv, hα1, hν0, zero_mul]
            rw [hlam]; exact finSum_ite_eq cR f1 (fun _ => stdForm cR (k + 1) (updateIdx ν r f1))
          · by_cases hν1 : (ν r).val = 1
            · simp only [hν1, ite_true]
              have hlam : (fun lam : Fin d =>
                  cR.mul (christoffel (polarMetric cR d) lam α (ν r))
                    (stdForm cR (k + 1) (updateIdx ν r lam))) =
                (fun lam : Fin d =>
                  if lam = f0 then cR.neg (stdForm cR (k + 1) (updateIdx ν r f0)) else cR.zero) := by
                funext lam; rw [polarChristoffel cR lam α (ν r)]
                by_cases hlf : lam = f0
                · subst hlf; simp [f0, hα1, hν1, neg_mul, cR.one_mul]
                · have hlv : lam.val ≠ 0 := fun h => hlf (Fin.ext h)
                  simp [hlf, hlv, hα1, hν1, zero_mul]
              rw [hlam]
              exact finSum_ite_eq cR f0 (fun _ => cR.neg (stdForm cR (k + 1) (updateIdx ν r f0)))
            · simp only [hν0, hν1, ite_false]
              have hlam : (fun lam : Fin d =>
                  cR.mul (christoffel (polarMetric cR d) lam α (ν r))
                    (stdForm cR (k + 1) (updateIdx ν r lam))) = fun _ => cR.zero := by
                funext lam; rw [polarChristoffel cR lam α (ν r)]
                simp [hα1, hν0, hν1, zero_mul]
              rw [hlam, finSum_zero]
        rw [finSum_congr cR hinner]
        -- Case split on whether 0 and/or 1 appear in ν!
        -- Actually, for each term r:
        --   if ν r = 0: updateIdx ν r f1 has 1 at r. If 1 already appeared at some s ≠ r, it vanishes!
        --               If 0 appeared at two places r1 ≠ r2, updating r1 gives a tuple with (0 at r2, 1 at r1)
        --               and updating r2 gives its swap (1 at r2, 0 at r1), which cancel!
        --               If 0 appeared at a unique r0 and 1 never appeared, updateIdx ν r0 f1 misses 0, so it vanishes!
        --   By exact symmetry for ν r = 1!
        have hpart : ∀ (a b : Fin d) (av bv : Nat), a.val = av → b.val = bv → av < k + 1 → bv < k + 1 → av ≠ bv →
            finSum cR (fun r : Fin (k + 1) =>
              if (ν r).val = av then stdForm cR (k + 1) (updateIdx ν r b) else cR.zero) = cR.zero := by
          intro a b av bv ha hb hav hbv hab
          by_cases hexB : ∃ s : Fin (k + 1), (ν s).val = bv
          · rcases hexB with ⟨s, hs⟩
            have h0 : (fun r : Fin (k + 1) =>
                if (ν r).val = av then stdForm cR (k + 1) (updateIdx ν r b) else cR.zero) =
              fun _ => cR.zero := by
              funext r
              by_cases hra : (ν r).val = av
              · have hrs : r ≠ s := fun h => hab (by rw [← hra, h, hs])
                have heq : updateIdx ν r b r = updateIdx ν r b s := by
                  simp only [updateIdx, ite_true, hrs.symm, ite_false]
                  exact Fin.ext (hb.trans hs.symm)
                rw [if_pos hra, alt_eq_zero_of_eq (stdForm_alt cR (k + 1)) _ hrs heq]
              · simp [hra]
            rw [h0, finSum_zero]
          · have hnoB : ∀ s : Fin (k + 1), (ν s).val ≠ bv := fun s h => hexB ⟨s, h⟩
            by_cases hexA2 : ∃ r₁ r₂ : Fin (k + 1), r₁ ≠ r₂ ∧ (ν r₁).val = av ∧ (ν r₂).val = av
            · rcases hexA2 with ⟨r₁, r₂, hne, hr₁, hr₂⟩
              -- Check if there is a 3rd occurrence r3; if so, every updateIdx still has two av's and vanishes.
              -- Even simpler: swap r1 and r2 in the sum using finSum_bijection!
              let sw : Fin (k + 1) → Fin (k + 1) :=
                fun s => if s = r₁ then r₂ else if s = r₂ then r₁ else s
              have hswInv : ∀ s, sw (sw s) = s := by
                intro s; simp only [sw]
                by_cases h1 : s = r₁
                · subst h1; simp [hne.symm]
                · by_cases h2 : s = r₂
                  · subst h2; simp [h1]
                  · simp [h1, h2]
              apply eq_zero_of_eq_neg cR
              refine Eq.trans (finSum_bijection cR sw sw hswInv hswInv _).symm ?_
              rw [← finSum_neg]
              apply finSum_congr; intro r
              by_cases h1 : r = r₁
              · rw [h1]
                have hsw : sw r₁ = r₂ := by simp [sw]
                rw [hsw, if_pos hr₂, if_pos hr₁]
                have hupd : updateIdx ν r₂ b = swapIdx (updateIdx ν r₁ b) r₁ r₂ := by
                  funext s; simp only [updateIdx, swapIdx]
                  by_cases hs1 : s = r₁
                  · subst hs1; simp [hne, hne.symm, Fin.ext (hr₁.trans hr₂.symm)]
                  · by_cases hs2 : s = r₂
                    · subst hs2; simp [hs1]
                    · simp [hs1, hs2]
                rw [hupd, stdForm_alt cR (k + 1) _ r₁ r₂ hne]
              · by_cases h2 : r = r₂
                · rw [h2]
                  have hsw : sw r₂ = r₁ := by simp [sw, hne.symm]
                  rw [hsw, if_pos hr₁, if_pos hr₂]
                  have hupd : updateIdx ν r₁ b = swapIdx (updateIdx ν r₂ b) r₁ r₂ := by
                    funext s; simp only [updateIdx, swapIdx]
                    by_cases hs1 : s = r₁
                    · subst hs1; simp
                    · by_cases hs2 : s = r₂
                      · subst hs2; simp [hs1, hne, Fin.ext (hr₂.trans hr₁.symm)]
                      · simp [hs1, hs2]
                  rw [hupd, stdForm_alt cR (k + 1) _ r₁ r₂ hne]
                · have hsw : sw r = r := by simp [sw, h1, h2]
                  rw [hsw]
                  by_cases hra : (ν r).val = av
                  · have heq : updateIdx ν r b r₁ = updateIdx ν r b r₂ := by
                      simp only [updateIdx, Ne.symm h1, Ne.symm h2, ite_false]
                      exact Fin.ext (hr₁.trans hr₂.symm)
                    rw [if_pos hra, alt_eq_zero_of_eq (stdForm_alt cR (k + 1)) _ hne heq, neg_zero]
                  · simp [hra, neg_zero]
            · -- At most one occurrence of av in ν: updating it removes all av's, so stdForm vanishes!
              have h0 : (fun r : Fin (k + 1) =>
                  if (ν r).val = av then stdForm cR (k + 1) (updateIdx ν r b) else cR.zero) =
                fun _ => cR.zero := by
                funext r
                by_cases hra : (ν r).val = av
                · have hmissA : ∀ s : Fin (k + 1), (updateIdx ν r b s).val ≠ av := by
                    intro s
                    by_cases hsr : s = r
                    · subst hsr; simp [updateIdx, hb, hab.symm]
                    · simp only [updateIdx, hsr, ite_false]
                      intro hs; exact hexA2 ⟨s, r, hsr, hs, hra⟩
                  rw [if_pos hra, stdForm_eq_zero_of_missing cR (k + 1) _ av hav hmissA]
                · simp [hra]
              rw [h0, finSum_zero]
        have hsplit : (fun r : Fin (k + 1) =>
            if (ν r).val = 0 then stdForm cR (k + 1) (updateIdx ν r f1)
            else if (ν r).val = 1 then cR.neg (stdForm cR (k + 1) (updateIdx ν r f0))
            else cR.zero) =
          (fun r : Fin (k + 1) =>
            cR.add
              (if (ν r).val = 0 then stdForm cR (k + 1) (updateIdx ν r f1) else cR.zero)
              (cR.neg (if (ν r).val = 1 then stdForm cR (k + 1) (updateIdx ν r f0) else cR.zero))) := by
          funext r
          by_cases h0 : (ν r).val = 0
          · have h1 : (ν r).val ≠ 1 := by omega
            simp [h0, neg_zero, add_zero]
          · by_cases h1 : (ν r).val = 1
            · simp [h1, cR.zero_add]
            · simp [h0, h1, neg_zero, add_zero]
        rw [hsplit, finSum_add, finSum_neg]
        rw [hpart f0 f1 0 1 rfl rfl (Nat.zero_lt_succ k) (by omega) (by decide)]
        rw [hpart f1 f0 1 0 rfl rfl (by omega) (Nat.zero_lt_succ k) (by decide)]
        rw [neg_zero, add_zero]
      · have h0 : (fun r : Fin (k + 1) =>
            finSum cR fun lam : Fin d =>
              cR.mul (christoffel (polarMetric cR d) lam α (ν r))
                (stdForm cR (k + 1) (updateIdx ν r lam))) = fun _ => cR.zero := by
          funext r
          have hlam : (fun lam : Fin d =>
              cR.mul (christoffel (polarMetric cR d) lam α (ν r))
                (stdForm cR (k + 1) (updateIdx ν r lam))) = fun _ => cR.zero := by
            funext lam; rw [polarChristoffel cR lam α (ν r)]
            simp [hα0, hα1, zero_mul]
          rw [hlam, finSum_zero]
        rw [h0, finSum_zero]
    rw [hzero, neg_zero]

private theorem polarForm_codiffStar_ne_zero {d k : Nat} (hne : cR.one ≠ cR.zero)
    (hd : 2 ≤ d) (_hk1 : 1 ≤ k) (hkd : k < d) :
    let μ : Fin k → Fin d := fun s => ⟨s.val + 1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ s.isLt) hkd⟩
    codiffStar (polarMetric cR d) (polarForm cR d k) μ ≠ cR.zero := by
  intro μ
  let f0 : Fin d := ⟨0, Nat.lt_of_lt_of_le (by decide) hd⟩
  let f1 : Fin d := ⟨1, hd⟩
  have hcons0 : consIdx f0 μ = fun i : Fin (k + 1) => ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkd⟩ := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i' => rfl
  have hval0 : stdForm cR (k + 1) (consIdx f0 μ) = cR.one := by
    rw [hcons0]
    exact stdForm_id cR (k + 1) hkd
  -- Compute codiffStar explicitly: only α = β = f0 (from dval) and α = β = f1, lam = f0 (from Γ^0_{11} = -1) survive!
  have hstar : codiffStar (polarMetric cR d) (polarForm cR d k) μ =
      cR.neg (cR.add cR.one cR.one) := by
    unfold codiffStar
    congr 1
    have hdiag : (fun α : Fin d =>
        finSum cR fun β : Fin d =>
          cR.mul ((polarMetric cR d).gInv α β)
            (sub cR ((polarForm cR d k).dval α (consIdx β μ))
              (finSum cR fun lam : Fin d =>
                cR.mul (christoffel (polarMetric cR d) lam α β)
                  ((polarForm cR d k).val (consIdx lam μ))))) =
      (fun α : Fin d =>
        sub cR ((polarForm cR d k).dval α (consIdx α μ))
          (finSum cR fun lam : Fin d =>
            cR.mul (christoffel (polarMetric cR d) lam α α)
              ((polarForm cR d k).val (consIdx lam μ)))) := by
      funext α
      have hβ : (fun β : Fin d =>
          cR.mul ((polarMetric cR d).gInv α β)
            (sub cR ((polarForm cR d k).dval α (consIdx β μ))
              (finSum cR fun lam : Fin d =>
                cR.mul (christoffel (polarMetric cR d) lam α β)
                  ((polarForm cR d k).val (consIdx lam μ))))) =
        (fun β : Fin d =>
          if α = β then
            sub cR ((polarForm cR d k).dval α (consIdx β μ))
              (finSum cR fun lam : Fin d =>
                cR.mul (christoffel (polarMetric cR d) lam α β)
                  ((polarForm cR d k).val (consIdx lam μ)))
          else cR.zero) := by
        funext β; dsimp only [polarMetric]
        by_cases hαβ : α = β
        · subst hαβ; simp [cR.one_mul]
        · simp [hαβ, zero_mul]
      rw [hβ]
      exact finSum_ite_eq' cR α _
    rw [finSum_congr cR (fun α => congrFun hdiag α)]
    rw [finSum_sub]
    -- First sum: only α = f0 survives, giving 1
    have hfirst : finSum cR (fun α : Fin d => (polarForm cR d k).dval α (consIdx α μ)) = cR.one := by
      have h1 : (fun α : Fin d => (polarForm cR d k).dval α (consIdx α μ)) =
          (fun α : Fin d => if α = f0 then cR.one else cR.zero) := by
        funext α; dsimp only [polarForm]
        by_cases h0 : α = f0
        · subst h0; simp [f0, hval0]
        · have hv : α.val ≠ 0 := fun h => h0 (Fin.ext h)
          simp [h0, hv]
      rw [h1]
      exact finSum_ite_eq cR f0 (fun _ => cR.one)
    -- Second sum: only α = f1, lam = f0 survives, giving -1
    have hsecond : finSum cR (fun α : Fin d =>
        finSum cR fun lam : Fin d =>
          cR.mul (christoffel (polarMetric cR d) lam α α)
            ((polarForm cR d k).val (consIdx lam μ))) = cR.neg cR.one := by
      have h1 : (fun α : Fin d =>
          finSum cR fun lam : Fin d =>
            cR.mul (christoffel (polarMetric cR d) lam α α)
              ((polarForm cR d k).val (consIdx lam μ))) =
        (fun α : Fin d => if α = f1 then cR.neg cR.one else cR.zero) := by
        funext α; dsimp only [polarForm]
        by_cases h1 : α = f1
        · subst h1; simp only [ite_true]
          have hlam : (fun lam : Fin d =>
              cR.mul (christoffel (polarMetric cR d) lam f1 f1)
                (stdForm cR (k + 1) (consIdx lam μ))) =
            (fun lam : Fin d => if lam = f0 then cR.neg cR.one else cR.zero) := by
            funext lam; rw [polarChristoffel cR lam f1 f1]
            by_cases hl0 : lam = f0
            · subst hl0; simp [f0, f1, hval0, neg_mul, cR.one_mul]
            · have hlv : lam.val ≠ 0 := fun h => hl0 (Fin.ext h)
              simp [hl0, hlv, f1, zero_mul]
          rw [hlam]
          exact finSum_ite_eq cR f0 (fun _ => cR.neg cR.one)
        · simp only [h1, ite_false]
          have hαv : α.val ≠ 1 := fun h => h1 (Fin.ext h)
          have hlam : (fun lam : Fin d =>
              cR.mul (christoffel (polarMetric cR d) lam α α)
                (stdForm cR (k + 1) (consIdx lam μ))) = fun _ => cR.zero := by
            funext lam; rw [polarChristoffel cR lam α α]
            simp [hαv, zero_mul]
          rw [hlam, finSum_zero]
      rw [h1]
      exact finSum_ite_eq cR f1 (fun _ => cR.neg cR.one)
    rw [hfirst, hsecond]
    unfold sub; rw [neg_neg]
  rw [hstar]
  intro h0
  have h2 : cR.add cR.one cR.one = cR.zero := by
    have := congrArg cR.neg h0
    simpa only [neg_neg, neg_zero] using this
  have h1 : cR.one = cR.zero := by
    have := congrArg (fun x => cR.mul x cR.half) h2
    simpa only [cR.two_mul_half, zero_mul] using this
  exact hne h1

end PolarCounterexample

end OMA.P_mo_490404

theorem OMA.solution : type_of% @OMA.S_mo_490404.main := by
  intro R cR
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d k M ω μ
    exact OMA.P_mo_490404.codiffCov_sub_star M ω μ
  · intro d M ω μ
    apply OMA.P_mo_490404.eq_of_sub_eq_zero cR
    rw [OMA.P_mo_490404.codiffCov_sub_star M ω μ]
    rfl
  · intro d k M hdg ω μ
    apply OMA.P_mo_490404.eq_of_sub_eq_zero cR
    rw [OMA.P_mo_490404.codiffCov_sub_star M ω μ]
    have hchr : ∀ lam α β, OMA.S_mo_490404.christoffel M lam α β = cR.zero := by
      intro lam α β
      unfold OMA.S_mo_490404.christoffel
      have h0 : (fun σ =>
          cR.mul (M.gInv lam σ)
            (OMA.S_mo_490404.sub cR (cR.add (M.dg α β σ) (M.dg β α σ)) (M.dg σ α β))) =
        fun _ => cR.zero := by
        funext σ
        rw [hdg α β σ, hdg β α σ, hdg σ α β, cR.zero_add,
            OMA.P_mo_490404.sub_zero, OMA.P_mo_490404.mul_zero]
      rw [h0, OMA.P_mo_490404.finSum_zero, OMA.P_mo_490404.mul_zero]
    have hzero : (fun r : Fin k =>
        OMA.S_mo_490404.finSum cR fun α : Fin d =>
          OMA.S_mo_490404.finSum cR fun β : Fin d =>
            OMA.S_mo_490404.finSum cR fun lam : Fin d =>
              cR.mul (M.gInv α β)
                (cR.mul (OMA.S_mo_490404.christoffel M lam α (μ r))
                  (ω.val (OMA.S_mo_490404.consIdx β (OMA.S_mo_490404.updateIdx μ r lam))))) =
      fun _ => cR.zero := by
      funext r
      have hα : ∀ α : Fin d,
          OMA.S_mo_490404.finSum cR (fun β : Fin d =>
            OMA.S_mo_490404.finSum cR fun lam : Fin d =>
              cR.mul (M.gInv α β)
                (cR.mul (OMA.S_mo_490404.christoffel M lam α (μ r))
                  (ω.val (OMA.S_mo_490404.consIdx β (OMA.S_mo_490404.updateIdx μ r lam))))) =
            cR.zero := by
        intro α
        have hβ : ∀ β : Fin d,
            OMA.S_mo_490404.finSum cR (fun lam : Fin d =>
              cR.mul (M.gInv α β)
                (cR.mul (OMA.S_mo_490404.christoffel M lam α (μ r))
                  (ω.val (OMA.S_mo_490404.consIdx β (OMA.S_mo_490404.updateIdx μ r lam))))) =
              cR.zero := by
          intro β
          have hlam : (fun lam : Fin d =>
              cR.mul (M.gInv α β)
                (cR.mul (OMA.S_mo_490404.christoffel M lam α (μ r))
                  (ω.val (OMA.S_mo_490404.consIdx β (OMA.S_mo_490404.updateIdx μ r lam))))) =
            fun _ => cR.zero := by
            funext lam
            rw [hchr lam α (μ r), OMA.P_mo_490404.zero_mul, OMA.P_mo_490404.mul_zero]
          rw [hlam, OMA.P_mo_490404.finSum_zero]
        rw [OMA.P_mo_490404.finSum_congr cR hβ, OMA.P_mo_490404.finSum_zero]
      rw [OMA.P_mo_490404.finSum_congr cR hα, OMA.P_mo_490404.finSum_zero]
    rw [hzero, OMA.P_mo_490404.finSum_zero]
  · intro d k M ω α
    exact ⟨OMA.P_mo_490404.codiffCov_alt M ω, OMA.P_mo_490404.adjointDiv_identity M ω α⟩
  · intro hne d k hd hk1 hkd
    refine ⟨OMA.P_mo_490404.polarMetric cR d, OMA.P_mo_490404.polarForm cR d k,
      fun s => ⟨s.val + 1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ s.isLt) hkd⟩, ?_, ?_, ?_⟩
    · intro α ν
      exact OMA.P_mo_490404.polarForm_parallel cR hd hk1 α ν
    · intro ν
      unfold OMA.S_mo_490404.codiffCov
      have hα : ∀ α : Fin d,
          OMA.S_mo_490404.finSum cR (fun β : Fin d =>
            cR.mul ((OMA.P_mo_490404.polarMetric cR d).gInv α β)
              (OMA.S_mo_490404.covDerivForm (OMA.P_mo_490404.polarMetric cR d)
                (OMA.P_mo_490404.polarForm cR d k) α (OMA.S_mo_490404.consIdx β ν))) = cR.zero := by
        intro α
        have hβ : (fun β : Fin d =>
            cR.mul ((OMA.P_mo_490404.polarMetric cR d).gInv α β)
              (OMA.S_mo_490404.covDerivForm (OMA.P_mo_490404.polarMetric cR d)
                (OMA.P_mo_490404.polarForm cR d k) α (OMA.S_mo_490404.consIdx β ν))) =
          fun _ => cR.zero := by
          funext β
          rw [OMA.P_mo_490404.polarForm_parallel cR hd hk1 α (OMA.S_mo_490404.consIdx β ν),
              OMA.P_mo_490404.mul_zero]
        rw [hβ, OMA.P_mo_490404.finSum_zero]
      rw [OMA.P_mo_490404.finSum_congr cR hα, OMA.P_mo_490404.finSum_zero, OMA.P_mo_490404.neg_zero]
    · have hcov0 : OMA.S_mo_490404.codiffCov (OMA.P_mo_490404.polarMetric cR d)
          (OMA.P_mo_490404.polarForm cR d k)
          (fun s => ⟨s.val + 1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ s.isLt) hkd⟩) = cR.zero := by
        unfold OMA.S_mo_490404.codiffCov
        have hα : ∀ α : Fin d,
            OMA.S_mo_490404.finSum cR (fun β : Fin d =>
              cR.mul ((OMA.P_mo_490404.polarMetric cR d).gInv α β)
                (OMA.S_mo_490404.covDerivForm (OMA.P_mo_490404.polarMetric cR d)
                  (OMA.P_mo_490404.polarForm cR d k) α
                  (OMA.S_mo_490404.consIdx β
                    (fun s => ⟨s.val + 1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ s.isLt) hkd⟩)))) =
              cR.zero := by
          intro α
          have hβ : (fun β : Fin d =>
              cR.mul ((OMA.P_mo_490404.polarMetric cR d).gInv α β)
                (OMA.S_mo_490404.covDerivForm (OMA.P_mo_490404.polarMetric cR d)
                  (OMA.P_mo_490404.polarForm cR d k) α
                  (OMA.S_mo_490404.consIdx β
                    (fun s => ⟨s.val + 1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ s.isLt) hkd⟩)))) =
            fun _ => cR.zero := by
            funext β
            rw [OMA.P_mo_490404.polarForm_parallel cR hd hk1 α _, OMA.P_mo_490404.mul_zero]
          rw [hβ, OMA.P_mo_490404.finSum_zero]
        rw [OMA.P_mo_490404.finSum_congr cR hα, OMA.P_mo_490404.finSum_zero, OMA.P_mo_490404.neg_zero]
      rw [hcov0]
      exact OMA.P_mo_490404.polarForm_codiffStar_ne_zero cR hne hd hk1 hkd
