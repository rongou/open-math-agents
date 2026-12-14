import OMAStatements.S_mo_500733

namespace OMA.P_mo_500733

open OMA.S_mo_500733

-- ============================================================================
-- Section 1: Field, fSum, zSum, natCount, and constructive finite choice
-- ============================================================================

private theorem add_zero (K : FieldData) (a : K.α) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

private theorem neg_add (K : FieldData) (a : K.α) : K.add (K.neg a) a = K.zero := by
  rw [K.add_comm, K.add_neg]

private theorem add_left_cancel (K : FieldData) {a b c : K.α}
    (h : K.add a b = K.add a c) : b = c := by
  have h1 := congrArg (K.add (K.neg a)) h
  rw [← K.add_assoc, ← K.add_assoc, neg_add, K.zero_add, K.zero_add] at h1
  exact h1

private theorem mul_one (K : FieldData) (a : K.α) : K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

private theorem right_distrib (K : FieldData) (a b c : K.α) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

private theorem mul_zero (K : FieldData) (a : K.α) : K.mul a K.zero = K.zero := by
  have h : K.add (K.mul a K.zero) (K.mul a K.zero) = K.add (K.mul a K.zero) K.zero := by
    rw [← K.left_distrib, K.zero_add, add_zero]
  exact add_left_cancel K h

private theorem zero_mul (K : FieldData) (a : K.α) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, mul_zero]

private theorem mul_neg (K : FieldData) (a b : K.α) :
    K.mul a (K.neg b) = K.neg (K.mul a b) := by
  apply add_left_cancel K (a := K.mul a b)
  rw [← K.left_distrib, K.add_neg, mul_zero, K.add_neg]

private theorem neg_mul (K : FieldData) (a b : K.α) :
    K.mul (K.neg a) b = K.neg (K.mul a b) := by
  rw [K.mul_comm, mul_neg, K.mul_comm]

private theorem inv_mul (K : FieldData) {a : K.α} (ha : a ≠ K.zero) :
    K.mul (K.inv a) a = K.one := by
  rw [K.mul_comm, K.mul_inv a ha]

private theorem eq_of_add_neg_eq_zero (K : FieldData) {a b : K.α}
    (h : K.add a (K.neg b) = K.zero) : a = b := by
  have h1 := congrArg (fun x => K.add x b) h
  rw [K.add_assoc, neg_add, add_zero, K.zero_add] at h1
  exact h1

private theorem fSum_congr (K : FieldData) {n : Nat} {f g : Fin n -> K.α}
    (h : ∀ i, f i = g i) : fSum K n f = fSum K n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [fSum]
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨n, Nat.lt_succ_self n⟩]

private theorem fSum_zero (K : FieldData) (n : Nat) :
    fSum K n (fun _ => K.zero) = K.zero := by
  induction n with
  | zero => rfl
  | succ n ih => dsimp only [fSum]; rw [ih, K.zero_add]

private theorem fSum_add (K : FieldData) (n : Nat) (f g : Fin n -> K.α) :
    fSum K n (fun i => K.add (f i) (g i)) = K.add (fSum K n f) (fSum K n g) := by
  induction n with
  | zero => dsimp only [fSum]; exact (K.zero_add K.zero).symm
  | succ n ih =>
    dsimp only [fSum]
    rw [ih]
    rw [K.add_assoc, ← K.add_assoc (fSum K n (fun i => g ⟨i.val, _⟩)),
        K.add_comm (fSum K n (fun i => g ⟨i.val, _⟩)), K.add_assoc, ← K.add_assoc]

private theorem fSum_neg (K : FieldData) (n : Nat) (f : Fin n -> K.α) :
    fSum K n (fun i => K.neg (f i)) = K.neg (fSum K n f) := by
  apply add_left_cancel K (a := fSum K n f)
  rw [← fSum_add, K.add_neg]
  rw [fSum_congr K (fun i => K.add_neg (f i)), fSum_zero]

private theorem fSum_mul_left (K : FieldData) (n : Nat) (c : K.α) (f : Fin n -> K.α) :
    K.mul c (fSum K n f) = fSum K n (fun i => K.mul c (f i)) := by
  induction n with
  | zero => dsimp only [fSum]; exact mul_zero K c
  | succ n ih => dsimp only [fSum]; rw [K.left_distrib, ih]

private theorem fSum_mul_right (K : FieldData) (n : Nat) (c : K.α) (f : Fin n -> K.α) :
    K.mul (fSum K n f) c = fSum K n (fun i => K.mul (f i) c) := by
  rw [K.mul_comm, fSum_mul_left]
  apply fSum_congr; intro i; exact K.mul_comm c (f i)

private theorem fSum_comm (K : FieldData) (m n : Nat) (f : Fin m -> Fin n -> K.α) :
    fSum K m (fun i => fSum K n (fun j => f i j)) =
    fSum K n (fun j => fSum K m (fun i => f i j)) := by
  induction m with
  | zero => dsimp only [fSum]; exact (fSum_zero K n).symm
  | succ m ih =>
    dsimp only [fSum]
    rw [ih, ← fSum_add]

private theorem fSum_ite_eq (K : FieldData) {n : Nat} (j : Fin n) (f : Fin n -> K.α) :
    fSum K n (fun i => if i = j then f i else K.zero) = f j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    dsimp only [fSum]
    by_cases hlt : j.val < n
    · have hneq : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ j := by
        intro h; have hv : n = j.val := congrArg Fin.val h; omega
      rw [if_neg hneq, add_zero]
      have hsub : fSum K n (fun i => if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = j
                                     then f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ else K.zero) =
                  fSum K n (fun i => if i = ⟨j.val, hlt⟩
                                     then f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ else K.zero) := by
        apply fSum_congr; intro i
        have hiff : ((⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = j) ↔ (i = ⟨j.val, hlt⟩) := by
          constructor
          · intro h; have hv : i.val = j.val := congrArg Fin.val h; exact Fin.ext hv
          · intro h; have hv : i.val = j.val := congrArg Fin.val h; exact Fin.ext hv
        by_cases h : i = ⟨j.val, hlt⟩
        · rw [if_pos (hiff.2 h), if_pos h]
        · rw [if_neg (fun hh => h (hiff.1 hh)), if_neg h]
      rw [hsub, ih ⟨j.val, hlt⟩ (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    · have heq : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = j := Fin.ext (by dsimp only; omega)
      rw [if_pos heq]
      have hz : fSum K n (fun i => if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = j
                                   then f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ else K.zero) = K.zero := by
        rw [fSum_congr K (fun i => if_neg (by intro h; have hv : i.val = j.val := congrArg Fin.val h; omega)), fSum_zero]
      rw [hz, K.zero_add, heq]

private theorem fSum_ite_eq_symm (K : FieldData) {n : Nat} (j : Fin n) (f : Fin n -> K.α) :
    fSum K n (fun i => if j = i then f i else K.zero) = f j := by
  rw [← fSum_ite_eq K j f]
  apply fSum_congr; intro i
  by_cases h : i = j
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (fun hh => h hh.symm), if_neg h]

private theorem fSum_eq_zero_of_all (K : FieldData) {n : Nat} {f : Fin n -> K.α}
    (h : ∀ i, f i = K.zero) : fSum K n f = K.zero := by
  rw [fSum_congr K h, fSum_zero]

private theorem fin_choice {α : Type} {n : Nat} {P : Fin n -> α -> Prop}
    (h : ∀ i, ∃ x, P i x) : ∃ f : Fin n -> α, ∀ i, P i (f i) := by
  induction n with
  | zero => exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n ih =>
    rcases ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) with ⟨f, hf⟩
    rcases h ⟨n, Nat.lt_succ_self n⟩ with ⟨x, hx⟩
    refine ⟨fun i => if hi : i.val < n then f ⟨i.val, hi⟩ else x, fun i => ?_⟩
    by_cases hi : i.val < n
    · simp only [dif_pos hi]
      exact hf ⟨i.val, hi⟩
    · simp only [dif_neg hi]
      have heq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp only; omega)
      rw [heq]; exact hx

private theorem fin_exists_or_forall {n : Nat} (P : Fin n -> Prop) [∀ i, Decidable (P i)] :
    (∃ i : Fin n, P i) ∨ (∀ i : Fin n, ¬ P i) := by
  induction n with
  | zero => exact Or.inr (fun i => Fin.elim0 i)
  | succ n ih =>
    rcases ih (fun i => P ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) with ⟨i, hi⟩ | hno
    · exact Or.inl ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, hi⟩
    · by_cases hn : P ⟨n, Nat.lt_succ_self n⟩
      · exact Or.inl ⟨⟨n, Nat.lt_succ_self n⟩, hn⟩
      · refine Or.inr (fun i hi => ?_)
        by_cases hlt : i.val < n
        · exact hno ⟨i.val, hlt⟩ hi
        · have heq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp only; omega)
          rw [heq] at hi; exact hn hi

-- ============================================================================
-- Section 2: Constructive linear algebra and Euler characteristic of exact sequences
-- ============================================================================

private def zeroVec (K : FieldData) (n : Nat) : Fin n -> K.α := fun _ => K.zero

private def fDelta (K : FieldData) {n : Nat} (i j : Fin n) : K.α :=
  if i = j then K.one else K.zero

private def matVec (K : FieldData) {a b : Nat} (M : Fin b -> Fin a -> K.α)
    (v : Fin a -> K.α) (i : Fin b) : K.α :=
  fSum K a (fun j => K.mul (M i j) (v j))

private def matMulK (K : FieldData) {a b c : Nat}
    (A : Fin c -> Fin b -> K.α) (B : Fin b -> Fin a -> K.α) (i : Fin c) (k : Fin a) : K.α :=
  fSum K b (fun j => K.mul (A i j) (B j k))

private theorem matVec_zero (K : FieldData) {a b : Nat} (M : Fin b -> Fin a -> K.α) :
    matVec K M (zeroVec K a) = zeroVec K b := by
  funext i; dsimp only [matVec, zeroVec]
  apply fSum_eq_zero_of_all; intro j; exact mul_zero K (M i j)

private theorem matVec_add (K : FieldData) {a b : Nat} (M : Fin b -> Fin a -> K.α)
    (u v : Fin a -> K.α) :
    matVec K M (fun j => K.add (u j) (v j)) = fun i => K.add (matVec K M u i) (matVec K M v i) := by
  funext i; dsimp only [matVec]
  rw [← fSum_add]; apply fSum_congr; intro j; exact K.left_distrib _ _ _

private theorem matVec_neg (K : FieldData) {a b : Nat} (M : Fin b -> Fin a -> K.α)
    (u : Fin a -> K.α) :
    matVec K M (fun j => K.neg (u j)) = fun i => K.neg (matVec K M u i) := by
  funext i; dsimp only [matVec]
  rw [← fSum_neg]; apply fSum_congr; intro j; exact mul_neg K _ _

private theorem matVec_smul (K : FieldData) {a b : Nat} (M : Fin b -> Fin a -> K.α)
    (c : K.α) (u : Fin a -> K.α) :
    matVec K M (fun j => K.mul c (u j)) = fun i => K.mul c (matVec K M u i) := by
  funext i; dsimp only [matVec]
  rw [fSum_mul_left]; apply fSum_congr; intro j
  rw [← K.mul_assoc, K.mul_comm (M i j) c, K.mul_assoc]

private theorem matVec_comp (K : FieldData) {a b c : Nat}
    (A : Fin c -> Fin b -> K.α) (B : Fin b -> Fin a -> K.α) (v : Fin a -> K.α) :
    matVec K A (matVec K B v) = matVec K (matMulK K A B) v := by
  funext i; dsimp only [matVec, matMulK]
  calc fSum K b (fun j => K.mul (A i j) (fSum K a (fun k => K.mul (B j k) (v k))))
      = fSum K b (fun j => fSum K a (fun k => K.mul (A i j) (K.mul (B j k) (v k)))) := by
        apply fSum_congr; intro j; exact fSum_mul_left K a _ _
    _ = fSum K a (fun k => fSum K b (fun j => K.mul (A i j) (K.mul (B j k) (v k)))) := fSum_comm K b a _
    _ = fSum K a (fun k => K.mul (fSum K b (fun j => K.mul (A i j) (B j k))) (v k)) := by
        apply fSum_congr; intro k; rw [fSum_mul_right]; apply fSum_congr; intro j; exact (K.mul_assoc _ _ _).symm

private theorem matVec_id (K : FieldData) {a : Nat} (v : Fin a -> K.α) :
    matVec K (fDelta K) v = v := by
  funext i; dsimp only [matVec, fDelta]
  rw [← fSum_ite_eq_symm K i v]
  apply fSum_congr; intro j
  by_cases h : i = j
  · rw [if_pos h, if_pos h, K.one_mul]
  · rw [if_neg h, if_neg h, zero_mul]

private def skipIdx {k : Nat} (p : Fin (k + 1)) (j : Fin k) : Fin (k + 1) :=
  if j.val < p.val then ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
  else ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩

private theorem skipIdx_ne {k : Nat} (p : Fin (k + 1)) (j : Fin k) : skipIdx p j ≠ p := by
  dsimp only [skipIdx]
  by_cases h : j.val < p.val
  · simp only [if_pos h]; intro heq; have hv : j.val = p.val := congrArg Fin.val heq; omega
  · simp only [if_neg h]; intro heq; have hv : j.val + 1 = p.val := congrArg Fin.val heq; omega

private theorem skipIdx_inj {k : Nat} (p : Fin (k + 1)) {j1 j2 : Fin k}
    (h : skipIdx p j1 = skipIdx p j2) : j1 = j2 := by
  dsimp only [skipIdx] at h
  by_cases h1 : j1.val < p.val <;> by_cases h2 : j2.val < p.val
  · simp only [if_pos h1, if_pos h2] at h; have hv : j1.val = j2.val := congrArg (@Fin.val (k + 1)) h; exact Fin.ext hv
  · simp only [if_pos h1, if_neg h2] at h; have hv : j1.val = j2.val + 1 := congrArg Fin.val h; omega
  · simp only [if_neg h1, if_pos h2] at h; have hv : j1.val + 1 = j2.val := congrArg Fin.val h; omega
  · simp only [if_neg h1, if_neg h2] at h; have hv : j1.val + 1 = j2.val + 1 := congrArg Fin.val h; exact Fin.ext (by omega)

private theorem fSum_split_at (K : FieldData) {k : Nat} (p : Fin (k + 1)) (f : Fin (k + 1) -> K.α) :
    fSum K (k + 1) f = K.add (f p) (fSum K k (fun j => f (skipIdx p j))) := by
  induction k with
  | zero =>
    have hp : p = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
    rw [hp]; dsimp only [fSum]; rw [K.zero_add, add_zero]
  | succ k ih =>
    by_cases hlt : p.val < k + 1
    · let p' : Fin (k + 1) := ⟨p.val, hlt⟩
      have h1 := ih p' (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      change K.add (fSum K (k + 1) (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                   (f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) = _
      rw [h1]
      have hlast : skipIdx p ⟨k, Nat.lt_succ_self k⟩ = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := by
        dsimp only [skipIdx]
        have hnot : ¬ (k < p.val) := by omega
        rw [if_neg hnot]
      rw [← hlast, K.add_assoc]
      congr 1
      change K.add (fSum K k (fun j => f ⟨(skipIdx p' j).val, Nat.lt_succ_of_lt (skipIdx p' j).isLt⟩))
                   (f (skipIdx p ⟨k, Nat.lt_succ_self k⟩)) =
             K.add (fSum K k (fun j => f (skipIdx p ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)))
                   (f (skipIdx p ⟨k, Nat.lt_succ_self k⟩))
      congr 1
      apply fSum_congr; intro j
      dsimp only [skipIdx, p']
      by_cases hj : j.val < p.val
      · simp only [if_pos hj]
      · simp only [if_neg hj]
    · have hp : p = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := Fin.ext (by dsimp only; omega)
      rw [hp]
      change K.add (fSum K (k + 1) (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                   (f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) = _
      rw [K.add_comm]
      congr 1
      apply fSum_congr; intro j
      dsimp only [skipIdx]; rw [if_pos j.isLt]

private def hyperMat (K : FieldData) {k : Nat} (ℓ : Fin (k + 1) -> K.α)
    (p : Fin (k + 1)) (q : Fin (k + 1)) (j : Fin k) : K.α :=
  if q = p then K.neg (K.mul (K.inv (ℓ p)) (ℓ (skipIdx p j)))
  else if q = skipIdx p j then K.one
  else K.zero

private theorem hyperMat_skip (K : FieldData) {k : Nat} (ℓ : Fin (k + 1) -> K.α)
    (p : Fin (k + 1)) (u : Fin k -> K.α) (j : Fin k) :
    matVec K (hyperMat K ℓ p) u (skipIdx p j) = u j := by
  dsimp only [matVec, hyperMat]
  rw [← fSum_ite_eq K j u]
  apply fSum_congr; intro j'
  rw [if_neg (skipIdx_ne p j)]
  by_cases h : j' = j
  · rw [h, if_pos rfl, if_pos rfl, K.one_mul]
  · have hne : skipIdx p j ≠ skipIdx p j' := fun heq => h (skipIdx_inj p heq).symm
    rw [if_neg hne, if_neg h, zero_mul]

private theorem hyperMat_pivot (K : FieldData) {k : Nat} (ℓ : Fin (k + 1) -> K.α)
    (p : Fin (k + 1)) (u : Fin k -> K.α) :
    matVec K (hyperMat K ℓ p) u p =
      K.neg (K.mul (K.inv (ℓ p)) (fSum K k (fun j => K.mul (ℓ (skipIdx p j)) (u j)))) := by
  dsimp only [matVec, hyperMat]
  rw [fSum_mul_left, ← fSum_neg]
  apply fSum_congr; intro j
  rw [if_pos rfl, neg_mul, K.mul_assoc]

private theorem hyperMat_inj (K : FieldData) {k : Nat} (ℓ : Fin (k + 1) -> K.α)
    (p : Fin (k + 1)) (u : Fin k -> K.α)
    (h : matVec K (hyperMat K ℓ p) u = zeroVec K (k + 1)) : u = zeroVec K k := by
  funext j
  have h1 := congrFun h (skipIdx p j)
  rw [hyperMat_skip] at h1
  exact h1

private theorem hyperMat_dot_zero (K : FieldData) {k : Nat} (ℓ : Fin (k + 1) -> K.α)
    (p : Fin (k + 1)) (hp : ℓ p ≠ K.zero) (u : Fin k -> K.α) :
    fSum K (k + 1) (fun q => K.mul (ℓ q) (matVec K (hyperMat K ℓ p) u q)) = K.zero := by
  rw [fSum_split_at K p]
  rw [hyperMat_pivot]
  have h2 : fSum K k (fun j => K.mul (ℓ (skipIdx p j)) (matVec K (hyperMat K ℓ p) u (skipIdx p j))) =
            fSum K k (fun j => K.mul (ℓ (skipIdx p j)) (u j)) := by
    apply fSum_congr; intro j; rw [hyperMat_skip]
  rw [h2, mul_neg, ← K.mul_assoc, K.mul_inv (ℓ p) hp, K.one_mul, neg_add]

private theorem hyperMat_surj (K : FieldData) {k : Nat} (ℓ : Fin (k + 1) -> K.α)
    (p : Fin (k + 1)) (hp : ℓ p ≠ K.zero) (v : Fin (k + 1) -> K.α)
    (hv : fSum K (k + 1) (fun q => K.mul (ℓ q) (v q)) = K.zero) :
    matVec K (hyperMat K ℓ p) (fun j => v (skipIdx p j)) = v := by
  funext q
  by_cases hqp : q = p
  · rw [hqp, hyperMat_pivot]
    rw [fSum_split_at K p] at hv
    have hmul := congrArg (K.mul (K.inv (ℓ p))) hv
    rw [K.left_distrib, ← K.mul_assoc, inv_mul K hp, K.one_mul, mul_zero] at hmul
    apply add_left_cancel K (a := K.mul (K.inv (ℓ p)) (fSum K k (fun j => K.mul (ℓ (skipIdx p j)) (v (skipIdx p j)))))
    rw [K.add_neg, K.add_comm, hmul]
  · have hex : ∃ j : Fin k, skipIdx p j = q := by
      by_cases hlt : q.val < p.val
      · refine ⟨⟨q.val, by omega⟩, ?_⟩
        dsimp only [skipIdx]; simp only [if_pos hlt]
      · refine ⟨⟨q.val - 1, by omega⟩, ?_⟩
        dsimp only [skipIdx]
        have hne : q.val ≠ p.val := fun he => hqp (Fin.ext he)
        have hnot : ¬ (q.val - 1 < p.val) := by omega
        simp only [if_neg hnot]; exact Fin.ext (by dsimp only; omega)
    rcases hex with ⟨j, hj⟩
    rw [← hj, hyperMat_skip]

private theorem exists_ker_basis (K : FieldData) {a b : Nat} (M : Fin b -> Fin a -> K.α) :
    ∃ (k : Nat) (B : Fin a -> Fin k -> K.α),
      (∀ v, matVec K M (matVec K B v) = zeroVec K b) ∧
      (∀ v, matVec K B v = zeroVec K a -> v = zeroVec K k) ∧
      (∀ w, matVec K M w = zeroVec K b -> ∃ v, matVec K B v = w) := by
  induction b with
  | zero =>
    refine ⟨a, fDelta K, fun _ => funext (fun i => Fin.elim0 i), ?_, ?_⟩
    · intro v hv; rw [matVec_id] at hv; exact hv
    · intro w _; exact ⟨w, matVec_id K w⟩
  | succ b ih =>
    let M' : Fin b -> Fin a -> K.α := fun i => M ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    rcases ih M' with ⟨k, B, hMB, hBinj, hBsurj⟩
    let r : Fin a -> K.α := M ⟨b, Nat.lt_succ_self b⟩
    let ℓ : Fin k -> K.α := fun j => fSum K a (fun i => K.mul (r i) (B i j))
    have hrow : ∀ v : Fin k -> K.α,
        matVec K M (matVec K B v) ⟨b, Nat.lt_succ_self b⟩ =
        fSum K k (fun j => K.mul (ℓ j) (v j)) := by
      intro v; dsimp only [matVec, ℓ, r]
      calc fSum K a (fun i => K.mul (M ⟨b, Nat.lt_succ_self b⟩ i) (fSum K k (fun j => K.mul (B i j) (v j))))
          = fSum K a (fun i => fSum K k (fun j => K.mul (M ⟨b, Nat.lt_succ_self b⟩ i) (K.mul (B i j) (v j)))) := by
            apply fSum_congr; intro i; exact fSum_mul_left K k _ _
        _ = fSum K k (fun j => fSum K a (fun i => K.mul (M ⟨b, Nat.lt_succ_self b⟩ i) (K.mul (B i j) (v j)))) := fSum_comm K a k _
        _ = fSum K k (fun j => K.mul (fSum K a (fun i => K.mul (M ⟨b, Nat.lt_succ_self b⟩ i) (B i j))) (v j)) := by
            apply fSum_congr; intro j; rw [fSum_mul_right]; apply fSum_congr; intro i; exact (K.mul_assoc _ _ _).symm
    let _ : DecidableEq K.α := K.decEq
    rcases fin_exists_or_forall (fun j : Fin k => ℓ j ≠ K.zero) with ⟨p, hp⟩ | hzero
    · cases k with
      | zero => exact Fin.elim0 p
      | succ k' =>
        let H := hyperMat K ℓ p
        let B' := matMulK K B H
        refine ⟨k', B', ?_, ?_, ?_⟩
        · intro u
          rw [← matVec_comp]
          funext i
          by_cases hlt : i.val < b
          · exact congrFun (hMB (matVec K H u)) ⟨i.val, hlt⟩
          · have heq : i = ⟨b, Nat.lt_succ_self b⟩ := Fin.ext (by dsimp only; omega)
            rw [heq, hrow]
            exact hyperMat_dot_zero K ℓ p hp u
        · intro u hu
          rw [← matVec_comp] at hu
          exact hyperMat_inj K ℓ p u (hBinj (matVec K H u) hu)
        · intro w hw
          rcases hBsurj w (funext fun i => congrFun hw ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) with ⟨v, hv⟩
          have hdot : fSum K (k' + 1) (fun j => K.mul (ℓ j) (v j)) = K.zero := by
            rw [← hrow v, hv]; exact congrFun hw ⟨b, Nat.lt_succ_self b⟩
          refine ⟨fun j => v (skipIdx p j), ?_⟩
          rw [← matVec_comp, hyperMat_surj K ℓ p hp v hdot, hv]
    · have hℓ0 : ∀ j, ℓ j = K.zero := fun j =>
        match K.decEq (ℓ j) K.zero with
        | isTrue h => h
        | isFalse h => absurd h (hzero j)
      refine ⟨k, B, ?_, hBinj, ?_⟩
      · intro v; funext i
        by_cases hlt : i.val < b
        · exact congrFun (hMB v) ⟨i.val, hlt⟩
        · have heq : i = ⟨b, Nat.lt_succ_self b⟩ := Fin.ext (by dsimp only; omega)
          rw [heq, hrow]
          apply fSum_eq_zero_of_all; intro j; rw [hℓ0 j, zero_mul]
      · intro w hw
        exact hBsurj w (funext fun i => congrFun hw ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

private theorem lin_inj_le (K : FieldData) {a k : Nat} (B : Fin a -> Fin k -> K.α)
    (hinj : ∀ v, matVec K B v = zeroVec K a -> v = zeroVec K k) : k ≤ a := by
  induction a generalizing k with
  | zero =>
    cases k with
    | zero => exact Nat.le_refl 0
    | succ k' =>
      have h0 : matVec K B (fun _ => K.one) = zeroVec K 0 := funext fun i => Fin.elim0 i
      have h1 := congrFun (hinj (fun _ => K.one) h0) ⟨0, Nat.zero_lt_succ k'⟩
      exact absurd h1 K.one_ne_zero
  | succ a ih =>
    let B' : Fin a -> Fin k -> K.α := fun i => B ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    let ℓ : Fin k -> K.α := B ⟨a, Nat.lt_succ_self a⟩
    let _ : DecidableEq K.α := K.decEq
    rcases fin_exists_or_forall (fun j : Fin k => ℓ j ≠ K.zero) with ⟨p, hp⟩ | hzero
    · cases k with
      | zero => exact Fin.elim0 p
      | succ k' =>
        let H := hyperMat K ℓ p
        let B'' := matMulK K B' H
        have hinj'' : ∀ u, matVec K B'' u = zeroVec K a -> u = zeroVec K k' := by
          intro u hu
          apply hyperMat_inj K ℓ p u
          apply hinj (matVec K H u)
          funext i
          by_cases hlt : i.val < a
          · rw [← matVec_comp] at hu; exact congrFun hu ⟨i.val, hlt⟩
          · have heq : i = ⟨a, Nat.lt_succ_self a⟩ := Fin.ext (by dsimp only; omega)
            rw [heq]; exact hyperMat_dot_zero K ℓ p hp u
        exact Nat.succ_le_succ (ih B'' hinj'')
    · have hℓ0 : ∀ j, ℓ j = K.zero := fun j =>
        match K.decEq (ℓ j) K.zero with
        | isTrue h => h
        | isFalse h => absurd h (hzero j)
      have hinj' : ∀ v, matVec K B' v = zeroVec K a -> v = zeroVec K k := by
        intro v hv; apply hinj v; funext i
        by_cases hlt : i.val < a
        · exact congrFun hv ⟨i.val, hlt⟩
        · have heq : i = ⟨a, Nat.lt_succ_self a⟩ := Fin.ext (by dsimp only; omega)
          rw [heq]; dsimp only [matVec]
          apply fSum_eq_zero_of_all; intro j
          have : B ⟨a, Nat.lt_succ_self a⟩ j = K.zero := hℓ0 j
          rw [this, zero_mul]
      exact Nat.le_succ_of_le (ih B' hinj')

private theorem ses_dim (K : FieldData) {a b c : Nat}
    (F : Fin b -> Fin a -> K.α) (G : Fin c -> Fin b -> K.α)
    (hFinj : ∀ u, matVec K F u = zeroVec K b -> u = zeroVec K a)
    (hGsurj : ∀ z, ∃ w, matVec K G w = z)
    (hcomp : ∀ u, matVec K G (matVec K F u) = zeroVec K c)
    (hexact : ∀ w, matVec K G w = zeroVec K c -> ∃ u, matVec K F u = w) :
    a + c = b := by
  have hexU : ∀ j : Fin c, ∃ w : Fin b -> K.α, matVec K G w = fDelta K j :=
    fun j => hGsurj (fDelta K j)
  rcases fin_choice hexU with ⟨Ucols, hUcols⟩
  let U : Fin b -> Fin c -> K.α := fun i j => Ucols j i
  have hGU : ∀ z : Fin c -> K.α, matVec K G (matVec K U z) = z := by
    intro z
    rw [matVec_comp]
    funext k; dsimp only [matVec, matMulK]
    rw [← fSum_ite_eq K k z]
    apply fSum_congr; intro j
    have h1 : fSum K b (fun i => K.mul (G k i) (U i j)) = fDelta K j k :=
      congrFun (hUcols j) k
    rw [h1]; dsimp only [fDelta]
    by_cases h : j = k
    · rw [if_pos h, if_pos h, K.one_mul]
    · rw [if_neg h, if_neg h, zero_mul]
  let FU : Fin b -> Fin (a + c) -> K.α := fun i idx =>
    if h : idx.val < a then F i ⟨idx.val, h⟩ else U i ⟨idx.val - a, by omega⟩
  have hFU_split : ∀ (u : Fin a -> K.α) (z : Fin c -> K.α),
      matVec K FU (fun idx => if h : idx.val < a then u ⟨idx.val, h⟩ else z ⟨idx.val - a, by omega⟩) =
      fun i => K.add (matVec K F u i) (matVec K U z i) := by
    intro u z; funext i; dsimp only [matVec]
    have hsplit : ∀ (n : Nat) (f : Fin (a + n) -> K.α),
        fSum K (a + n) f =
        K.add (fSum K a (fun j => f ⟨j.val, by omega⟩))
              (fSum K n (fun j => f ⟨a + j.val, by omega⟩)) := by
      intro n f
      induction n with
      | zero => dsimp only [fSum]; rw [add_zero]; rfl
      | succ n ihn =>
        change K.add (fSum K (a + n) (fun i => f ⟨i.val, by omega⟩)) (f ⟨a + n, by omega⟩) = _
        rw [ihn, K.add_assoc]; rfl
    rw [hsplit c]
    congr 1
    · apply fSum_congr; intro j; dsimp only [FU]; simp only [dif_pos j.isLt]
    · apply fSum_congr; intro j; dsimp only [FU]
      have hnot : ¬ (a + j.val < a) := by omega
      simp only [dif_neg hnot]
      have heq : (⟨a + j.val - a, by omega⟩ : Fin c) = j := Fin.ext (by dsimp only; omega)
      rw [heq]
  have hFU_inj : ∀ v, matVec K FU v = zeroVec K b -> v = zeroVec K (a + c) := by
    intro v hv
    let u : Fin a -> K.α := fun j => v ⟨j.val, by omega⟩
    let z : Fin c -> K.α := fun j => v ⟨a + j.val, by omega⟩
    have hv_eq : v = fun idx => if h : idx.val < a then u ⟨idx.val, h⟩ else z ⟨idx.val - a, by omega⟩ := by
      funext idx
      by_cases h : idx.val < a
      · simp only [dif_pos h, u]
      · simp only [dif_neg h, z]
        exact congrArg v (Fin.ext (by dsimp only; omega))
    rw [hv_eq, hFU_split] at hv
    have hGz : z = zeroVec K c := by
      have h1 := congrArg (matVec K G) hv
      rw [matVec_add, hcomp, hGU, matVec_zero] at h1
      funext j
      have h2 := congrFun h1 j
      dsimp only [zeroVec] at h2
      rw [K.zero_add] at h2
      exact h2
    have hFu : u = zeroVec K a := by
      apply hFinj
      rw [hGz, matVec_zero] at hv
      funext i
      have h2 := congrFun hv i
      dsimp only [zeroVec] at h2
      rw [add_zero] at h2
      exact h2
    rw [hv_eq]; funext idx
    by_cases h : idx.val < a
    · simp only [dif_pos h, hFu, zeroVec]
    · simp only [dif_neg h, hGz, zeroVec]
  have hFU_surj : ∀ w : Fin b -> K.α, ∃ v : Fin (a + c) -> K.α, matVec K FU v = w := by
    intro w
    let z := matVec K G w
    let w' : Fin b -> K.α := fun i => K.add (w i) (K.neg (matVec K U z i))
    have hGw' : matVec K G w' = zeroVec K c := by
      dsimp only [w']; rw [matVec_add, matVec_neg, hGU]
      funext j; exact K.add_neg (z j)
    rcases hexact w' hGw' with ⟨u, hu⟩
    refine ⟨fun idx => if h : idx.val < a then u ⟨idx.val, h⟩ else z ⟨idx.val - a, by omega⟩, ?_⟩
    rw [hFU_split, hu]; funext i; dsimp only [w']
    rw [K.add_assoc, neg_add, add_zero]
  have hle1 : a + c ≤ b := lin_inj_le K FU hFU_inj
  rcases fin_choice (fun i : Fin b => hFU_surj (fDelta K i)) with ⟨Vcols, hVcols⟩
  let V : Fin (a + c) -> Fin b -> K.α := fun idx i => Vcols i idx
  have hV_inj : ∀ w, matVec K V w = zeroVec K (a + c) -> w = zeroVec K b := by
    intro w hw
    have h1 := congrArg (matVec K FU) hw
    rw [matVec_comp, matVec_zero] at h1
    have hFUV : matMulK K FU V = fDelta K := by
      funext i j
      change matVec K FU (Vcols j) i = fDelta K i j
      rw [congrFun (hVcols j) i]; dsimp only [fDelta]
      by_cases h : j = i
      · rw [if_pos h, if_pos h.symm]
      · rw [if_neg h, if_neg (fun hh => h hh.symm)]
    rw [hFUV, matVec_id] at h1
    exact h1
  have hle2 : b ≤ a + c := lin_inj_le K V hV_inj
  exact Nat.le_antisymm hle1 hle2

private theorem altSign_succ (n : Nat) : altSign (n + 1) = - altSign n := by
  dsimp only [altSign]
  by_cases h : n % 2 = 0
  · have h1 : (n + 1) % 2 ≠ 0 := by omega
    rw [if_pos h, if_neg h1]
  · have h1 : (n + 1) % 2 = 0 := by omega
    rw [if_neg h, if_pos h1]; rfl

private theorem zSum_congr {n : Nat} {f g : Fin n -> Int} (h : ∀ i, f i = g i) :
    zSum n f = zSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [zSum]
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨n, Nat.lt_succ_self n⟩]

private theorem zSum_succ_head (n : Nat) (f : Fin (n + 1) -> Int) :
    zSum (n + 1) f = f ⟨0, Nat.zero_lt_succ n⟩ +
      zSum n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := by
  induction n with
  | zero => dsimp only [zSum]; omega
  | succ n ih =>
    change zSum (n + 1) (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ = _
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    change f ⟨0, Nat.zero_lt_succ (n + 1)⟩ + zSum n (fun i => f ⟨i.val + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ i.isLt)⟩) + f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ =
           f ⟨0, Nat.zero_lt_succ (n + 1)⟩ + (zSum n (fun i => f ⟨i.val + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ i.isLt)⟩) + f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩)
    omega

private theorem zSum_neg (n : Nat) (f : Fin n -> Int) :
    zSum n (fun i => - f i) = - zSum n f := by
  induction n with
  | zero => rfl
  | succ n ih => dsimp only [zSum]; rw [ih]; omega

private theorem les_euler (K : FieldData) :
    ∀ (d : Nat) (dims : Fin (d + 1) -> Nat) (n_out : Nat)
      (M0 : Fin n_out -> Fin (dims ⟨0, Nat.zero_lt_succ d⟩) -> K.α)
      (Ms : (r : Fin d) ->
        Fin (dims ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩) ->
        Fin (dims ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩) -> K.α),
      (∀ z, ∃ x, matVec K M0 x = z) ->
      (d = 0 -> ∀ x, matVec K M0 x = zeroVec K n_out -> x = zeroVec K (dims ⟨0, Nat.zero_lt_succ d⟩)) ->
      (∀ (hd : 0 < d) x, matVec K M0 (matVec K (Ms ⟨0, hd⟩) x) = zeroVec K n_out) ->
      (∀ (hd : 0 < d) y, matVec K M0 y = zeroVec K n_out -> ∃ x, matVec K (Ms ⟨0, hd⟩) x = y) ->
      (∀ (r : Fin d) (hr : r.val + 1 < d) x,
        matVec K (Ms r) (matVec K (Ms ⟨r.val + 1, hr⟩) x) = zeroVec K (dims ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩)) ->
      (∀ (r : Fin d) (hr : r.val + 1 < d) y,
        matVec K (Ms r) y = zeroVec K (dims ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩) ->
        ∃ x, matVec K (Ms ⟨r.val + 1, hr⟩) x = y) ->
      (∀ (r : Fin d), r.val + 1 = d ->
        ∀ x, matVec K (Ms r) x = zeroVec K (dims ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩) ->
        x = zeroVec K (dims ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩)) ->
      zSum (d + 1) (fun r => altSign r.val * Int.ofNat (dims r)) = Int.ofNat n_out := by
  intro d
  induction d with
  | zero =>
    intro dims n_out M0 _ hsurj hinj _ _ _ _ _
    have hdim := ses_dim K (a := 0) (b := dims ⟨0, Nat.zero_lt_one⟩) (c := n_out)
      (fun _ i => Fin.elim0 i) M0
      (fun u _ => funext fun i => Fin.elim0 i)
      hsurj
      (fun u => by
        have hu : matVec K (fun _ (i : Fin 0) => Fin.elim0 i) u = zeroVec K (dims ⟨0, Nat.zero_lt_one⟩) := rfl
        rw [hu, matVec_zero])
      (fun w hw => ⟨fun i => Fin.elim0 i, (hinj rfl w hw).symm⟩)
    change (0 : Int) + (1 : Int) * Int.ofNat (dims ⟨0, Nat.zero_lt_one⟩) = Int.ofNat n_out
    rw [Int.zero_add, Int.one_mul]
    exact congrArg Int.ofNat (by omega)
  | succ d ih =>
    intro dims n_out M0 Ms hsurj _ hcomp0 hex0 hcomp hmid htop
    rcases exists_ker_basis K M0 with ⟨k, B, hMB, hBinj, hBsurj⟩
    have hses : k + n_out = dims ⟨0, Nat.zero_lt_succ (d + 1)⟩ :=
      ses_dim K B M0 hBinj hsurj hMB hBsurj
    have hlift : ∀ j : Fin (dims ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ d)⟩),
        ∃ col : Fin k -> K.α,
          matVec K B col = matVec K (Ms ⟨0, Nat.zero_lt_succ d⟩) (fDelta K j) := by
      intro j
      exact hBsurj _ (hcomp0 (Nat.zero_lt_succ d) (fDelta K j))
    rcases fin_choice hlift with ⟨Lcols, hLcols⟩
    let M0' : Fin k -> Fin (dims ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ d)⟩) -> K.α :=
      fun p j => Lcols j p
    have hBM0' : ∀ x, matVec K B (matVec K M0' x) = matVec K (Ms ⟨0, Nat.zero_lt_succ d⟩) x := by
      intro x
      rw [matVec_comp]
      funext i; dsimp only [matVec, matMulK]
      apply fSum_congr; intro j
      have h1 : fSum K k (fun p => K.mul (B i p) (M0' p j)) =
                Ms ⟨0, Nat.zero_lt_succ d⟩ i j := by
        have hc := congrFun (hLcols j) i
        dsimp only [matVec] at hc
        rw [hc]
        rw [← fSum_ite_eq_symm K j (fun q => Ms ⟨0, Nat.zero_lt_succ d⟩ i q)]
        apply fSum_congr; intro q; dsimp only [fDelta]
        by_cases h : j = q
        · rw [if_pos h, if_pos h, mul_one]
        · rw [if_neg h, if_neg h, mul_zero]
      rw [h1]
    let dims' : Fin (d + 1) -> Nat := fun r => dims ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩
    let Ms' : (r : Fin d) ->
        Fin (dims' ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩) ->
        Fin (dims' ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩) -> K.α :=
      fun r => Ms ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩
    have hih := ih dims' k M0' Ms'
      (fun z => by
        rcases hex0 (Nat.zero_lt_succ d) (matVec K B z) (hMB z) with ⟨x, hx⟩
        refine ⟨x, ?_⟩
        have hdiff : matVec K B (fun p => K.add (matVec K M0' x p) (K.neg (z p))) =
            zeroVec K (dims ⟨0, Nat.zero_lt_succ (d + 1)⟩) := by
          rw [matVec_add, matVec_neg, hBM0', hx]
          funext i; exact K.add_neg _
        have h0 := hBinj _ hdiff
        funext p; exact eq_of_add_neg_eq_zero K (congrFun h0 p))
      (fun hd0 x hx => by
        have h1 : matVec K (Ms ⟨0, Nat.zero_lt_succ d⟩) x =
            zeroVec K (dims ⟨0, Nat.zero_lt_succ (d + 1)⟩) := by
          rw [← hBM0', hx, matVec_zero]
        exact htop ⟨0, Nat.zero_lt_succ d⟩ (by omega) x h1)
      (fun hd x => by
        have h1 := hcomp ⟨0, Nat.zero_lt_succ d⟩ (Nat.succ_lt_succ hd) x
        rw [← hBM0'] at h1
        exact hBinj _ h1)
      (fun hd y hy => by
        have h1 : matVec K (Ms ⟨0, Nat.zero_lt_succ d⟩) y =
            zeroVec K (dims ⟨0, Nat.zero_lt_succ (d + 1)⟩) := by
          rw [← hBM0', hy, matVec_zero]
        exact hmid ⟨0, Nat.zero_lt_succ d⟩ (Nat.succ_lt_succ hd) y h1)
      (fun r hr x => hcomp ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩ (Nat.succ_lt_succ hr) x)
      (fun r hr y hy => hmid ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩ (Nat.succ_lt_succ hr) y hy)
      (fun r hr x hx => htop ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩ (by dsimp only; omega) x hx)
    rw [zSum_succ_head (d + 1)]
    have htail : zSum (d + 1) (fun i => altSign (i.val + 1) * Int.ofNat (dims ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) =
        - Int.ofNat k := by
      rw [← hih, ← zSum_neg]
      apply zSum_congr; intro r
      rw [altSign_succ, Int.neg_mul]
    change altSign 0 * Int.ofNat (dims ⟨0, Nat.zero_lt_succ (d + 1)⟩) +
           zSum (d + 1) (fun i => altSign (i.val + 1) * Int.ofNat (dims ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) =
           Int.ofNat n_out
    rw [htail]
    have h1 : altSign 0 = 1 := rfl
    rw [h1, Int.one_mul, ← hses]
    have hcast : Int.ofNat (k + n_out) = Int.ofNat k + Int.ofNat n_out := rfl
    rw [hcast]; omega


-- ============================================================================
-- Section 3: Part 1 — Euler-Cartan identity, Class I, and Class II
-- ============================================================================

private theorem zSum_zero (n : Nat) : zSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => dsimp only [zSum]; rw [ih]; rfl

private theorem zSum_add (n : Nat) (f g : Fin n -> Int) :
    zSum n (fun i => f i + g i) = zSum n f + zSum n g := by
  induction n with
  | zero => rfl
  | succ n ih => dsimp only [zSum]; rw [ih]; omega

private theorem zSum_mul_left (n : Nat) (c : Int) (f : Fin n -> Int) :
    c * zSum n f = zSum n (fun i => c * f i) := by
  induction n with
  | zero => dsimp only [zSum]; rw [Int.mul_zero]
  | succ n ih => dsimp only [zSum]; rw [Int.mul_add, ih]

private theorem zSum_mul_right (n : Nat) (c : Int) (f : Fin n -> Int) :
    zSum n f * c = zSum n (fun i => f i * c) := by
  induction n with
  | zero => dsimp only [zSum]; rw [Int.zero_mul]
  | succ n ih => dsimp only [zSum]; rw [Int.add_mul, ih]

private theorem zSum_comm (m n : Nat) (f : Fin m -> Fin n -> Int) :
    zSum m (fun i => zSum n (fun j => f i j)) =
    zSum n (fun j => zSum m (fun i => f i j)) := by
  induction m with
  | zero => dsimp only [zSum]; exact (zSum_zero n).symm
  | succ m ih => dsimp only [zSum]; rw [ih, ← zSum_add]

private theorem zSum_ite_eq {n : Nat} (j : Fin n) (f : Fin n -> Int) :
    zSum n (fun i => if i = j then f i else 0) = f j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    dsimp only [zSum]
    by_cases hlt : j.val < n
    · have hneq : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ j := by
        intro h; have hv : n = j.val := congrArg Fin.val h; omega
      rw [if_neg hneq, Int.add_zero]
      have hsub : zSum n (fun i => if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = j
                                   then f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ else 0) =
                  zSum n (fun i => if i = ⟨j.val, hlt⟩
                                   then f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ else 0) := by
        apply zSum_congr; intro i
        have hiff : ((⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = j) ↔ (i = ⟨j.val, hlt⟩) := by
          constructor
          · intro h; have hv : i.val = j.val := congrArg Fin.val h; exact Fin.ext hv
          · intro h; have hv : i.val = j.val := congrArg Fin.val h; exact Fin.ext hv
        by_cases h : i = ⟨j.val, hlt⟩
        · rw [if_pos (hiff.2 h), if_pos h]
        · rw [if_neg (fun hh => h (hiff.1 hh)), if_neg h]
      rw [hsub, ih ⟨j.val, hlt⟩ (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    · have heq : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = j := Fin.ext (by dsimp only; omega)
      rw [if_pos heq]
      have hz : zSum n (fun i => if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = j
                                 then f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ else 0) = 0 := by
        rw [zSum_congr (fun i => if_neg (by intro h; have hv : i.val = j.val := congrArg Fin.val h; omega)), zSum_zero]
      rw [hz, Int.zero_add, heq]

private theorem zSum_delta_right {n : Nat} (j : Fin n) (f : Fin n -> Int) :
    zSum n (fun i => f i * zDelta i j) = f j := by
  rw [← zSum_ite_eq j f]
  apply zSum_congr; intro i; dsimp only [zDelta]
  by_cases h : i = j
  · rw [if_pos h, if_pos h, Int.mul_one]
  · rw [if_neg h, if_neg h, Int.mul_zero]

private theorem zSum_delta_left {n : Nat} (i : Fin n) (f : Fin n -> Int) :
    zSum n (fun j => zDelta i j * f j) = f i := by
  rw [← zSum_ite_eq i f]
  apply zSum_congr; intro j; dsimp only [zDelta]
  by_cases h : j = i
  · rw [if_pos h.symm, if_pos h, Int.one_mul]
  · rw [if_neg (fun hh => h hh.symm), if_neg h, Int.zero_mul]

private theorem natCount_congr {n : Nat} {f g : Fin n -> Bool} (h : ∀ i, f i = g i) :
    natCount n f = natCount n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [natCount]
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨n, Nat.lt_succ_self n⟩]

private theorem natCount_eq_zero {n : Nat} {f : Fin n -> Bool} (h : ∀ i, f i = false) :
    natCount n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [natCount]
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨n, Nat.lt_succ_self n⟩]; rfl

private theorem natCount_pos_of_true {n : Nat} {f : Fin n -> Bool} (j : Fin n) (hj : f j = true) :
    0 < natCount n f := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    dsimp only [natCount]
    by_cases hlt : j.val < n
    · have h1 := ih (f := fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ⟨j.val, hlt⟩ hj
      omega
    · have heq : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = j := Fin.ext (by dsimp only; omega)
      rw [heq, hj]; simp only [if_true]; omega

private theorem natCount_exists_true {n : Nat} {f : Fin n -> Bool} (h : 0 < natCount n f) :
    ∃ j : Fin n, f j = true := by
  induction n with
  | zero => dsimp only [natCount] at h; omega
  | succ n ih =>
    dsimp only [natCount] at h
    cases hn : f ⟨n, Nat.lt_succ_self n⟩
    · rw [hn] at h; simp only [Bool.false_eq_true, if_false] at h
      rcases ih (by omega) with ⟨j, hj⟩
      exact ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, hj⟩
    · exact ⟨⟨n, Nat.lt_succ_self n⟩, hn⟩

private theorem natCount_eq_one_of_unique {n : Nat} {f : Fin n -> Bool} (j : Fin n)
    (hj : f j = true) (huniq : ∀ i, f i = true -> i = j) : natCount n f = 1 := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    dsimp only [natCount]
    by_cases hlt : j.val < n
    · have hfn : f ⟨n, Nat.lt_succ_self n⟩ = false := by
        cases h : f ⟨n, Nat.lt_succ_self n⟩
        · rfl
        · have heq := huniq ⟨n, Nat.lt_succ_self n⟩ h
          have hv : n = j.val := congrArg Fin.val heq
          omega
      rw [hfn]; simp only [Bool.false_eq_true, if_false]
      have h1 := ih (f := fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ⟨j.val, hlt⟩ hj (fun i hi => by
        have heq := huniq ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ hi
        have hv : i.val = j.val := congrArg Fin.val heq
        exact Fin.ext hv)
      omega
    · have heq : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = j := Fin.ext (by dsimp only; omega)
      rw [heq, hj]
      have hz : natCount n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = 0 := by
        apply natCount_eq_zero; intro i
        cases h : f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        · rfl
        · have h2 := huniq ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ h
          have hv : i.val = j.val := congrArg Fin.val h2
          omega
      rw [hz]; rfl

private theorem natCount_inj_image {d m : Nat} (a : Fin d -> Fin m)
    (hinj : ∀ r1 r2, a r1 = a r2 -> r1 = r2) :
    natCount m (fun j => decide (∃ r : Fin d, a r = j)) = d := by
  -- Use fin_exists_or_forall to make the decidability match cleanly; actually decide (∃ r, a r = j)
  -- Wait: Fin d has Fintype? No, in Lean 4 core `∃ r : Fin d, a r = j` is decidable via Nat/Fin!
  induction d with
  | zero =>
    apply natCount_eq_zero; intro j
    have hno : ¬ ∃ r : Fin 0, a r = j := fun ⟨r, _⟩ => Fin.elim0 r
    exact decide_eq_false hno
  | succ d ih =>
    let a' : Fin d -> Fin m := fun r => a ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩
    have hinj' : ∀ r1 r2, a' r1 = a' r2 -> r1 = r2 := fun r1 r2 h => by
      have h1 := hinj ⟨r1.val, Nat.lt_succ_of_lt r1.isLt⟩ ⟨r2.val, Nat.lt_succ_of_lt r2.isLt⟩ h
      have hv : r1.val = r2.val := congrArg (@Fin.val (d + 1)) h1
      exact Fin.ext hv
    have hprev := ih a' hinj'
    let j0 := a ⟨d, Nat.lt_succ_self d⟩
    have hnot : ∀ r : Fin d, a' r ≠ j0 := fun r h => by
      have h1 := hinj ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ ⟨d, Nat.lt_succ_self d⟩ h
      have hv : r.val = d := congrArg Fin.val h1
      omega
    have hstep : ∀ (n : Nat) (f g : Fin n -> Bool) (j0 : Fin n),
        f j0 = false -> g j0 = true -> (∀ j, j ≠ j0 -> f j = g j) ->
        natCount n g = natCount n f + 1 := by
      intro n f g j0 hf0 hg0 hrest
      induction n with
      | zero => exact Fin.elim0 j0
      | succ n ihn =>
        dsimp only [natCount]
        by_cases hlt : j0.val < n
        · have hneq : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ j0 := by
            intro h; have hv : n = j0.val := congrArg Fin.val h; omega
          rw [hrest ⟨n, Nat.lt_succ_self n⟩ hneq]
          have h1 := ihn (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                         (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                         ⟨j0.val, hlt⟩ hf0 hg0 (fun i hi => hrest ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
                           (fun he => hi (Fin.ext (congrArg (@Fin.val (n + 1)) he))))
          omega
        · have heq : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = j0 := Fin.ext (by dsimp only; omega)
          rw [heq, hf0, hg0]
          have hsame : natCount n (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
                       natCount n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
            apply natCount_congr; intro i
            exact (hrest ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ (fun he => by
              have hv : i.val = j0.val := congrArg Fin.val he; omega)).symm
          rw [hsame]; simp only [Bool.false_eq_true, if_false, if_true]
    have hfinal : natCount m (fun j => decide (∃ r : Fin (d + 1), a r = j)) =
        natCount m (fun j => decide (∃ r : Fin d, a' r = j)) + 1 := by
      apply hstep m (fun j => decide (∃ r : Fin d, a' r = j))
                  (fun j => decide (∃ r : Fin (d + 1), a r = j)) j0
      · exact decide_eq_false (fun ⟨r, hr⟩ => hnot r hr)
      · exact decide_eq_true ⟨⟨d, Nat.lt_succ_self d⟩, rfl⟩
      · intro j hne
        by_cases hex : ∃ r : Fin d, a' r = j
        · rcases hex with ⟨r, hr⟩
          rw [decide_eq_true ⟨r, hr⟩, decide_eq_true ⟨⟨r.val, Nat.lt_succ_of_lt r.isLt⟩, hr⟩]
        · rw [decide_eq_false hex]
          apply Eq.symm; apply decide_eq_false
          intro ⟨r, hr⟩
          by_cases hlt : r.val < d
          · exact hex ⟨⟨r.val, hlt⟩, hr⟩
          · have heq : r = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext (by dsimp only; omega)
            rw [heq] at hr; exact hne hr.symm
    rw [hfinal, hprev]

-- Coordinate enumeration for projective components (P^{(r)})_k
private def finFilter : (n : Nat) -> (Fin n -> Bool) -> List (Fin n)
  | 0, _ => []
  | n + 1, p =>
    let rest := (finFilter n (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)).map
                  (fun i => ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    if p ⟨n, Nat.lt_succ_self n⟩ then rest ++ [⟨n, Nat.lt_succ_self n⟩] else rest

private theorem finFilter_length (n : Nat) (p : Fin n -> Bool) :
    (finFilter n p).length = natCount n p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [finFilter, natCount]
    cases hp : p ⟨n, Nat.lt_succ_self n⟩
    · simp only [Bool.false_eq_true, if_false, List.length_map, ih]; omega
    · simp only [if_true, List.length_append, List.length_map, List.length_singleton, ih]

private theorem finFilter_mem {n : Nat} (p : Fin n -> Bool) (i : Fin n) :
    i ∈ finFilter n p ↔ p i = true := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    dsimp only [finFilter]
    by_cases hlt : i.val < n
    · have hne : i ≠ ⟨n, Nat.lt_succ_self n⟩ := fun h => by
        have hv : i.val = n := congrArg Fin.val h; omega
      cases hp : p ⟨n, Nat.lt_succ_self n⟩
      · simp only [Bool.false_eq_true, if_false, List.mem_map]
        constructor
        · rintro ⟨j, hj, hji⟩
          have h1 := (ih (fun x => p ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩) j).1 hj
          rw [← hji]; exact h1
        · intro hi
          refine ⟨⟨i.val, hlt⟩, ?_, rfl⟩
          exact (ih (fun x => p ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩) ⟨i.val, hlt⟩).2 hi
      · simp only [if_true, List.mem_append, List.mem_map, List.mem_singleton]
        constructor
        · rintro (⟨j, hj, hji⟩ | hEq)
          · have h1 := (ih (fun x => p ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩) j).1 hj
            rw [← hji]; exact h1
          · exact absurd hEq hne
        · intro hi
          left
          refine ⟨⟨i.val, hlt⟩, ?_, rfl⟩
          exact (ih (fun x => p ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩) ⟨i.val, hlt⟩).2 hi
    · have heq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp only; omega)
      rw [heq]
      cases hp : p ⟨n, Nat.lt_succ_self n⟩
      · simp only [Bool.false_eq_true, if_false, List.mem_map]
        constructor
        · rintro ⟨j, _, hji⟩
          have hv : j.val = n := congrArg Fin.val hji; omega
        · intro h; exact absurd h (by decide)
      · simp only [if_true, List.mem_append, List.mem_singleton]
        exact ⟨fun _ => trivial, fun _ => Or.inr trivial⟩

private theorem finFilter_getElem_inj {n : Nat} (p : Fin n -> Bool) :
    ∀ (a b : Nat) (ha : a < (finFilter n p).length) (hb : b < (finFilter n p).length),
      (finFilter n p)[a]'ha = (finFilter n p)[b]'hb -> a = b := by
  induction n with
  | zero => intro a _ ha; exact False.elim (Nat.not_lt_zero a ha)
  | succ n ih =>
    intro a b ha hb heq
    let L' := finFilter n (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let M := L'.map (fun i => (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)))
    have hMinj : ∀ (x y : Nat) (hx : x < M.length) (hy : y < M.length),
        M[x]'hx = M[y]'hy -> x = y := by
      intro x y hx hy hxy
      simp only [M, List.getElem_map] at hxy
      have hv : (L'[x]'(by simp only [M, List.length_map] at hx; exact hx)).val =
                (L'[y]'(by simp only [M, List.length_map] at hy; exact hy)).val :=
        congrArg (@Fin.val (n + 1)) hxy
      exact ih _ x y _ _ (Fin.ext hv)
    have htrans : ∀ (X Y : List (Fin (n + 1))), X = Y ->
        (∀ (x y : Nat) (hx : x < Y.length) (hy : y < Y.length), Y[x]'hx = Y[y]'hy -> x = y) ->
        (∀ (x y : Nat) (hx : x < X.length) (hy : y < X.length), X[x]'hx = X[y]'hy -> x = y) := by
      intro X Y h; subst h; exact id
    by_cases hp : p ⟨n, Nat.lt_succ_self n⟩ = true
    · have hF : finFilter (n + 1) p = M ++ [(⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1))] := by
        dsimp only [finFilter, M, L']; rw [if_pos hp]
      refine htrans _ _ hF ?_ a b ha hb heq
      intro x y hx hy hxy
      by_cases h1 : x < M.length <;> by_cases h2 : y < M.length
      · simp only [List.getElem_append_left h1, List.getElem_append_left h2] at hxy
        exact hMinj x y h1 h2 hxy
      · simp only [List.getElem_append_left h1, List.getElem_append_right (Nat.le_of_not_lt h2)] at hxy
        have hy0 : y - M.length = 0 := by
          simp only [List.length_append, List.length_singleton] at hy; omega
        simp only [hy0, List.getElem_singleton, M, List.getElem_map] at hxy
        have hlt := (L'[x]'(by simp only [M, List.length_map] at h1; exact h1)).isLt
        have hv : (L'[x]'(by simp only [M, List.length_map] at h1; exact h1)).val = n :=
          congrArg (@Fin.val (n + 1)) hxy
        omega
      · simp only [List.getElem_append_right (Nat.le_of_not_lt h1), List.getElem_append_left h2] at hxy
        have hx0 : x - M.length = 0 := by
          simp only [List.length_append, List.length_singleton] at hx; omega
        simp only [hx0, List.getElem_singleton, M, List.getElem_map] at hxy
        have hlt := (L'[y]'(by simp only [M, List.length_map] at h2; exact h2)).isLt
        have hv : n = (L'[y]'(by simp only [M, List.length_map] at h2; exact h2)).val :=
          congrArg (@Fin.val (n + 1)) hxy
        omega
      · simp only [List.length_append, List.length_singleton] at hx hy; omega
    · have hF : finFilter (n + 1) p = M := by
        dsimp only [finFilter, M, L']; rw [if_neg hp]
      exact htrans _ _ hF hMinj a b ha hb heq

private def pairFilter (r d : Nat) (p : Fin r -> Fin d -> Bool) : List (Fin r × Fin d) :=
  (finFilter r (fun _ => true)).flatMap (fun u =>
    (finFilter d (fun b => p u b)).map (fun b => (u, b)))

private theorem pairFilter_mem {r d : Nat} (p : Fin r -> Fin d -> Bool) (u : Fin r) (b : Fin d) :
    (u, b) ∈ pairFilter r d p ↔ p u b = true := by
  dsimp only [pairFilter]
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨u', _, hmem⟩
    rw [List.mem_map] at hmem
    rcases hmem with ⟨b', hb', hpair⟩
    cases hpair
    exact (finFilter_mem (fun b => p u b) b).1 hb'
  · intro hp
    refine ⟨u, (finFilter_mem (fun _ => true) u).2 rfl, ?_⟩
    rw [List.mem_map]
    exact ⟨b, (finFilter_mem (fun b => p u b) b).2 hp, rfl⟩

private theorem pairFilter_getElem_inj {r d : Nat} (p : Fin r -> Fin d -> Bool) :
    ∀ (a b : Nat) (ha : a < (pairFilter r d p).length) (hb : b < (pairFilter r d p).length),
      (pairFilter r d p)[a]'ha = (pairFilter r d p)[b]'hb -> a = b := by
  induction r with
  | zero => intro a _ ha; exact False.elim (Nat.not_lt_zero a ha)
  | succ r ih =>
    intro a b ha hb heq
    let L1 := (finFilter r (fun _ => true)).flatMap (fun u =>
      (finFilter d (fun b0 => p ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ b0)).map (fun b0 => ((⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ : Fin (r + 1)), b0)))
    let L2 := (finFilter d (fun b0 => p ⟨r, Nat.lt_succ_self r⟩ b0)).map (fun b0 => ((⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)), b0))
    have hPF : pairFilter (r + 1) d p = L1 ++ L2 := by
      dsimp only [pairFilter, finFilter, L1, L2]
      simp only [if_true, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_map]
    have hL1_eq : L1 = (pairFilter r d (fun u b0 => p ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ b0)).map
        (fun ub => (⟨ub.1.val, Nat.lt_succ_of_lt ub.1.isLt⟩, ub.2)) := by
      dsimp only [L1, pairFilter]
      rw [List.map_flatMap]
      congr 1; funext u; rw [List.map_map]; rfl
    have ha' : a < (L1 ++ L2).length := hPF ▸ ha
    have hb' : b < (L1 ++ L2).length := hPF ▸ hb
    have heq' : (L1 ++ L2)[a]'ha' = (L1 ++ L2)[b]'hb' := by
      have h1 : ∀ (X Y : List (Fin (r + 1) × Fin d)) (hXY : X = Y) (k : Nat) (hk1 : k < X.length) (hk2 : k < Y.length),
          X[k]'hk1 = Y[k]'hk2 := by intro X Y hXY; subst hXY; intro _ _ _; rfl
      rw [← h1 _ _ hPF a ha ha', ← h1 _ _ hPF b hb hb']; exact heq
    by_cases h1 : a < L1.length <;> by_cases h2 : b < L1.length
    · simp only [List.getElem_append_left h1, List.getElem_append_left h2] at heq'
      have h1' : a < (pairFilter r d (fun u b0 => p ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ b0)).length := by
        rw [hL1_eq, List.length_map] at h1; exact h1
      have h2' : b < (pairFilter r d (fun u b0 => p ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ b0)).length := by
        rw [hL1_eq, List.length_map] at h2; exact h2
      have hget : ∀ (X Y : List (Fin (r + 1) × Fin d)) (hXY : X = Y) (k : Nat) (hk1 : k < X.length) (hk2 : k < Y.length),
          X[k]'hk1 = Y[k]'hk2 := by intro X Y hXY; subst hXY; intro _ _ _; rfl
      have heq'' := hget _ _ hL1_eq a h1 (by rw [List.length_map]; exact h1')
      have heq''' := hget _ _ hL1_eq b h2 (by rw [List.length_map]; exact h2')
      rw [heq'', heq''', List.getElem_map, List.getElem_map] at heq'
      have hf1 : ((pairFilter r d (fun u b0 => p ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ b0))[a]'h1').1 =
                 ((pairFilter r d (fun u b0 => p ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ b0))[b]'h2').1 :=
        Fin.ext (congrArg (@Fin.val (r + 1)) (congrArg Prod.fst heq'))
      have hf2 : ((pairFilter r d (fun u b0 => p ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ b0))[a]'h1').2 =
                 ((pairFilter r d (fun u b0 => p ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ b0))[b]'h2').2 :=
        congrArg (@Prod.snd (Fin (r + 1)) (Fin d)) heq'
      exact ih _ a b h1' h2' (Prod.ext hf1 hf2)
    · simp only [List.getElem_append_left h1, List.getElem_append_right (Nat.le_of_not_lt h2)] at heq'
      have hmem1 : (L1[a]'h1).1.val < r := by
        let x := L1[a]'h1
        have hmem : x ∈ L1 := List.getElem_mem h1
        rw [hL1_eq, List.mem_map] at hmem
        rcases hmem with ⟨ub, _, hub⟩
        change x.1.val < r; rw [← hub]; exact ub.1.isLt
      have hmem2 : (L2[b - L1.length]'(by rw [List.length_append] at hb'; omega)).1.val = r := by
        dsimp only [L2]; simp only [List.getElem_map]
      have hv := congrArg (fun x => x.1.val) heq'
      omega
    · simp only [List.getElem_append_right (Nat.le_of_not_lt h1), List.getElem_append_left h2] at heq'
      have hmem2 : (L1[b]'h2).1.val < r := by
        let x := L1[b]'h2
        have hmem : x ∈ L1 := List.getElem_mem h2
        rw [hL1_eq, List.mem_map] at hmem
        rcases hmem with ⟨ub, _, hub⟩
        change x.1.val < r; rw [← hub]; exact ub.1.isLt
      have hmem1 : (L2[a - L1.length]'(by rw [List.length_append] at ha'; omega)).1.val = r := by
        dsimp only [L2]; simp only [List.getElem_map]
      have hv := congrArg (fun x => x.1.val) heq'
      omega
    · simp only [List.getElem_append_right (Nat.le_of_not_lt h1),
                 List.getElem_append_right (Nat.le_of_not_lt h2)] at heq'
      dsimp only [L2] at heq'
      simp only [List.getElem_map] at heq'
      have hsub := finFilter_getElem_inj (fun b0 => p ⟨r, Nat.lt_succ_self r⟩ b0)
        (a - L1.length) (b - L1.length) _ _ (congrArg Prod.snd heq')
      omega

private theorem pairFilter_length_zSum {m r d : Nat} (s : Fin r -> Fin m)
    (src tgt : Fin d -> Fin m) (k : Fin m) :
    Int.ofNat (pairFilter r d (fun u b => decide (src b = s u ∧ tgt b = k))).length =
    zSum m (fun j =>
      Int.ofNat (natCount d (fun b => decide (src b = j ∧ tgt b = k))) *
      Int.ofNat (projMult r s j)) := by
  -- Prove by induction on r!
  induction r with
  | zero =>
    have hL : (pairFilter 0 d (fun u b => decide (src b = s u ∧ tgt b = k))).length = 0 := rfl
    rw [hL]
    apply Eq.symm
    rw [zSum_congr (fun j => by change _ * (0 : Int) = 0; exact Int.mul_zero _), zSum_zero]; rfl
  | succ r ih =>
    let s' : Fin r -> Fin m := fun u => s ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩
    have hL : (pairFilter (r + 1) d (fun u b => decide (src b = s u ∧ tgt b = k))).length =
        (pairFilter r d (fun u b => decide (src b = s' u ∧ tgt b = k))).length +
        natCount d (fun b => decide (src b = s ⟨r, Nat.lt_succ_self r⟩ ∧ tgt b = k)) := by
      dsimp only [pairFilter, finFilter]
      simp only [if_true, List.flatMap_append, List.length_append, List.flatMap_cons,
                 List.flatMap_nil, List.append_nil, List.length_map, finFilter_length]
      congr 1
      rw [List.flatMap_map]
      have hmap_len : ∀ (xs : List (Fin r)) (f : Fin r -> List (Fin d)),
          (xs.flatMap (fun a => (f a).map (fun b => ((⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ : Fin (r + 1)), b)))).length =
          (xs.flatMap (fun a => (f a).map (fun b => (a, b)))).length := by
        intro xs f; induction xs with
        | nil => rfl
        | cons x xs ihx => simp only [List.flatMap_cons, List.length_append, List.length_map, ihx]
      exact hmap_len (finFilter r (fun _ => true)) (fun u => finFilter d (fun b => decide (src b = s' u ∧ tgt b = k)))
    rw [hL]
    have hcast : Int.ofNat ((pairFilter r d (fun u b => decide (src b = s' u ∧ tgt b = k))).length +
        natCount d (fun b => decide (src b = s ⟨r, Nat.lt_succ_self r⟩ ∧ tgt b = k))) =
        Int.ofNat (pairFilter r d (fun u b => decide (src b = s' u ∧ tgt b = k))).length +
        Int.ofNat (natCount d (fun b => decide (src b = s ⟨r, Nat.lt_succ_self r⟩ ∧ tgt b = k))) := rfl
    rw [hcast, ih s']
    let j0 := s ⟨r, Nat.lt_succ_self r⟩
    have hadd : Int.ofNat (natCount d (fun b => decide (src b = j0 ∧ tgt b = k))) =
        zSum m (fun j => Int.ofNat (natCount d (fun b => decide (src b = j ∧ tgt b = k))) *
                         (if j = j0 then 1 else 0)) := by
      rw [← zSum_ite_eq j0 (fun j => Int.ofNat (natCount d (fun b => decide (src b = j ∧ tgt b = k))))]
      apply zSum_congr; intro j
      by_cases h : j = j0
      · rw [if_pos h, if_pos h, Int.mul_one]
      · rw [if_neg h, if_neg h, Int.mul_zero]
    rw [hadd, ← zSum_add]
    apply zSum_congr; intro j
    rw [← Int.mul_add]
    congr 1
    dsimp only [projMult, natCount, j0]
    by_cases h : j = s ⟨r, Nat.lt_succ_self r⟩
    · rw [if_pos h]
      have hd : decide (s ⟨r, Nat.lt_succ_self r⟩ = j) = true := decide_eq_true h.symm
      simp only [hd, if_true]; rfl
    · rw [if_neg h]
      have hd : decide (s ⟨r, Nat.lt_succ_self r⟩ = j) = false := decide_eq_false (fun hh => h hh.symm)
      simp only [hd, Bool.false_eq_true, if_false]; rfl

-- Helper: sum over a nodup list of Fin pairs vs double fSum
private theorem fSum_pairFilter_eq (K : FieldData) {r d : Nat}
    (p : Fin r -> Fin d -> Bool) (f : Fin r -> Fin d -> K.α)
    (hsupp : ∀ u b, f u b ≠ K.zero -> p u b = true) :
    let L := pairFilter r d p
    fSum K L.length (fun idx => let ub := L[idx.val]'idx.isLt; f ub.1 ub.2) =
    fSum K r (fun u => fSum K d (fun b => f u b)) := by
  intro L
  -- Prove by induction on r!
  have h1D : ∀ (n : Nat) (q : Fin n -> Bool) (g : Fin n -> K.α),
      (∀ i, g i ≠ K.zero -> q i = true) ->
      fSum K (finFilter n q).length (fun idx => g ((finFilter n q)[idx.val]'idx.isLt)) =
      fSum K n g := by
    intro n q g hq
    induction n with
    | zero => rfl
    | succ n ih =>
      have hlistEq : ∀ (X Y : List (Fin (n + 1))), X = Y ->
          fSum K X.length (fun idx => g (X[idx.val]'idx.isLt)) =
          fSum K Y.length (fun idx => g (Y[idx.val]'idx.isLt)) := by
        intro X Y h; subst h; rfl
      let L' := finFilter n (fun i => q ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      let M := L'.map (fun i => (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)))
      have hcast : ∀ (m1 m2 : Nat) (hm : m1 = m2) (f1 : Fin m1 -> K.α) (f2 : Fin m2 -> K.α),
          (∀ (k : Nat) (hk1 : k < m1) (hk2 : k < m2), f1 ⟨k, hk1⟩ = f2 ⟨k, hk2⟩) ->
          fSum K m1 f1 = fSum K m2 f2 := by
        intro m1 m2 hm; subst hm; intro f1 f2 h; apply fSum_congr; intro k; exact h k.val k.isLt k.isLt
      by_cases hqn : q ⟨n, Nat.lt_succ_self n⟩ = true
      · have hF : finFilter (n + 1) q = M ++ [(⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1))] := by
          dsimp only [finFilter, M, L']; rw [if_pos hqn]
        rw [hlistEq _ _ hF]
        have hlen : (M ++ [(⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1))]).length = L'.length + 1 := by
          simp only [M, List.length_append, List.length_map, List.length_singleton]
        have hstep : fSum K (M ++ [(⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1))]).length
              (fun idx => g ((M ++ [(⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1))])[idx.val]'idx.isLt)) =
            fSum K (L'.length + 1)
              (fun idx => if h : idx.val < L'.length then g ⟨(L'[idx.val]'h).val, Nat.lt_succ_of_lt (L'[idx.val]'h).isLt⟩
                          else g ⟨n, Nat.lt_succ_self n⟩) := by
          apply hcast _ (L'.length + 1) hlen
          intro k hk1 hk2
          by_cases hlt : k < L'.length
          · have hltM : k < M.length := by simp only [M, List.length_map]; exact hlt
            simp only [dif_pos hlt, List.getElem_append_left hltM, M, List.getElem_map]
          · have hgeM : M.length ≤ k := by simp only [M, List.length_map]; omega
            have hk0 : k - M.length = 0 := by simp only [M, List.length_map]; omega
            simp only [dif_neg hlt, List.getElem_append_right hgeM, hk0, List.getElem_singleton]
        rw [hstep]
        dsimp only [fSum]
        have hnot : ¬ (L'.length < L'.length) := Nat.lt_irrefl _
        simp only [dif_neg hnot]
        congr 1
        rw [← ih (fun i => q ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                 (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                 (fun i hi => hq ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ hi)]
        apply fSum_congr; intro idx; simp only [dif_pos idx.isLt]; rfl
      · have hF : finFilter (n + 1) q = M := by
          dsimp only [finFilter, M, L']; rw [if_neg hqn]
        rw [hlistEq _ _ hF]
        have hg0 : g ⟨n, Nat.lt_succ_self n⟩ = K.zero :=
          match K.decEq (g ⟨n, Nat.lt_succ_self n⟩) K.zero with
          | isTrue h => h
          | isFalse h => absurd (hq ⟨n, Nat.lt_succ_self n⟩ h) hqn
        dsimp only [fSum]; rw [hg0, add_zero]
        have hlen : M.length = L'.length := List.length_map _
        rw [hcast _ L'.length hlen _ (fun idx => g ⟨(L'[idx.val]'idx.isLt).val, Nat.lt_succ_of_lt (L'[idx.val]'idx.isLt).isLt⟩)
            (fun k hk1 hk2 => by simp only [M, List.getElem_map])]
        exact ih (fun i => q ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                 (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                 (fun i hi => hq ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ hi)
  -- Now prove by induction on r using fSum_append!
  have hApp : ∀ {α : Type} (L1 L2 : List α) (g : α -> K.α),
      fSum K (L1 ++ L2).length (fun idx => g ((L1 ++ L2)[idx.val]'idx.isLt)) =
      K.add (fSum K L1.length (fun idx => g (L1[idx.val]'idx.isLt)))
            (fSum K L2.length (fun idx => g (L2[idx.val]'idx.isLt))) := by
    intro α L1 L2 g
    have hcast : ∀ (m1 m2 : Nat) (hm : m1 = m2) (f1 : Fin m1 -> K.α) (f2 : Fin m2 -> K.α),
        (∀ (k : Nat) (hk1 : k < m1) (hk2 : k < m2), f1 ⟨k, hk1⟩ = f2 ⟨k, hk2⟩) ->
        fSum K m1 f1 = fSum K m2 f2 := by
      intro m1 m2 hm; subst hm; intro f1 f2 h; apply fSum_congr; intro k; exact h k.val k.isLt k.isLt
    have hsplit : ∀ (a b : Nat) (h : Fin (a + b) -> K.α),
        fSum K (a + b) h =
        K.add (fSum K a (fun i => h ⟨i.val, by omega⟩))
              (fSum K b (fun j => h ⟨a + j.val, by omega⟩)) := by
      intro a b h
      induction b with
      | zero => dsimp only [fSum]; rw [add_zero]; rfl
      | succ b ihb =>
        change K.add (fSum K (a + b) (fun i => h ⟨i.val, by omega⟩)) (h ⟨a + b, by omega⟩) = _
        rw [ihb, K.add_assoc]; rfl
    rw [hcast _ (L1.length + L2.length) (List.length_append) _
        (fun idx => if h : idx.val < L1.length then g (L1[idx.val]'h)
                    else g (L2[idx.val - L1.length]'(by omega)))
        (fun k hk1 hk2 => by
          by_cases hlt : k < L1.length
          · simp only [dif_pos hlt, List.getElem_append_left hlt]
          · have hge : L1.length ≤ k := by omega
            simp only [dif_neg hlt, List.getElem_append_right hge])]
    rw [hsplit L1.length L2.length]
    congr 1
    · apply fSum_congr; intro i; simp only [dif_pos i.isLt]
    · apply fSum_congr; intro j
      have hnot : ¬ (L1.length + j.val < L1.length) := by omega
      simp only [dif_neg hnot]
      have hsub : L1.length + j.val - L1.length = j.val := by omega
      simp only [hsub]
  induction r with
  | zero => rfl
  | succ r ih =>
    let L1 := (pairFilter r d (fun u b => p ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ b)).map
        (fun ub => ((⟨ub.1.val, Nat.lt_succ_of_lt ub.1.isLt⟩ : Fin (r + 1)), ub.2))
    let Llast := finFilter d (fun b => p ⟨r, Nat.lt_succ_self r⟩ b)
    let L2 := Llast.map (fun b => ((⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)), b))
    have hPF : pairFilter (r + 1) d p = L1 ++ L2 := by
      dsimp only [pairFilter, finFilter, L1, L2, Llast]
      simp only [if_true, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                 List.flatMap_map, List.map_flatMap]
      congr 1; congr 1; funext u; rw [List.map_map]; rfl
    have hlistEq : ∀ (X Y : List (Fin (r + 1) × Fin d)), X = Y ->
        fSum K X.length (fun idx => f (X[idx.val]'idx.isLt).1 (X[idx.val]'idx.isLt).2) =
        fSum K Y.length (fun idx => f (Y[idx.val]'idx.isLt).1 (Y[idx.val]'idx.isLt).2) := by
      intro X Y h; subst h; rfl
    have hcast : ∀ (m1 m2 : Nat) (hm : m1 = m2) (f1 : Fin m1 -> K.α) (f2 : Fin m2 -> K.α),
        (∀ (k : Nat) (hk1 : k < m1) (hk2 : k < m2), f1 ⟨k, hk1⟩ = f2 ⟨k, hk2⟩) ->
        fSum K m1 f1 = fSum K m2 f2 := by
      intro m1 m2 hm; subst hm; intro f1 f2 h; apply fSum_congr; intro k; exact h k.val k.isLt k.isLt
    change fSum K (pairFilter (r + 1) d p).length _ = _
    rw [hlistEq _ _ hPF, hApp L1 L2 (fun ub => f ub.1 ub.2)]
    dsimp only [fSum]
    congr 1
    · rw [hcast L1.length (pairFilter r d (fun u b => p ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ b)).length (List.length_map _) _
          (fun idx => f ⟨((pairFilter r d (fun u b => p ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ b))[idx.val]'idx.isLt).1.val,
                         Nat.lt_succ_of_lt ((pairFilter r d (fun u b => p ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ b))[idx.val]'idx.isLt).1.isLt⟩
                        ((pairFilter r d (fun u b => p ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ b))[idx.val]'idx.isLt).2)
          (fun k hk1 hk2 => by simp only [L1, List.getElem_map])]
      exact ih (fun u b => p ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ b)
               (fun u b => f ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ b)
               (fun u b h => hsupp ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ b h)
    · rw [hcast L2.length Llast.length (List.length_map _) _
          (fun idx => f ⟨r, Nat.lt_succ_self r⟩ (Llast[idx.val]'idx.isLt))
          (fun k hk1 hk2 => by simp only [L2, List.getElem_map])]
      exact h1D d (fun b => p ⟨r, Nat.lt_succ_self r⟩ b)
                  (fun b => f ⟨r, Nat.lt_succ_self r⟩ b)
                  (fun b hb => hsupp ⟨r, Nat.lt_succ_self r⟩ b hb)

-- Coordinate isomorphism for InProjComp A r s k
private theorem euler_cartan_id {K : FieldData} {m : Nat} (A : BasicAlg K m)
    (Cinv : Fin m -> Fin m -> Int) (hinv : IsIntMatInv m (cartan A) Cinv)
    (i : Fin m) (d : Nat) (R : MinProjRes A i d) :
    ∀ j : Fin m,
      Cinv j i = zSum (d + 1) (fun r =>
        altSign r.val * Int.ofNat (projMult (R.rk r) (R.idx r) j)) := by
  have hcol : ∀ k : Fin m,
      zSum m (fun j => cartan A k j *
        zSum (d + 1) (fun r => altSign r.val * Int.ofNat (projMult (R.rk r) (R.idx r) j))) =
      zDelta k i := by
    intro k
    let L : (r : Fin (d + 1)) -> List (Fin (R.rk r) × Fin A.dim) := fun r =>
      pairFilter (R.rk r) A.dim (fun u b => decide (A.src b = R.idx r u ∧ A.tgt b = k))
    let dims : Fin (d + 1) -> Nat := fun r => (L r).length
    -- Convert between coordinate vector v : Fin (dims r) -> K.α and x : Fin (R.rk r) -> Fin A.dim -> K.α
    let toComp : (r : Fin (d + 1)) -> (Fin (dims r) -> K.α) -> Fin (R.rk r) -> Fin A.dim -> K.α :=
      fun r v u b => fSum K (dims r) (fun idx =>
        if (L r)[idx.val]'idx.isLt = (u, b) then v idx else K.zero)
    let ofComp : (r : Fin (d + 1)) -> (Fin (R.rk r) -> Fin A.dim -> K.α) -> Fin (dims r) -> K.α :=
      fun r x idx => let ub := (L r)[idx.val]'idx.isLt; x ub.1 ub.2
    have htoComp_in : ∀ (r : Fin (d + 1)) v, InProjComp A (R.rk r) (R.idx r) k (toComp r v) := by
      intro r v u b hne
      rcases fin_exists_or_forall (fun idx : Fin (dims r) => (L r)[idx.val]'idx.isLt = (u, b)) with
        ⟨idx, hidx⟩ | hno
      · have hmem : (u, b) ∈ L r := hidx ▸ List.getElem_mem idx.isLt
        have hdec := (pairFilter_mem _ u b).1 hmem
        exact of_decide_eq_true hdec
      · exfalso; apply hne; dsimp only [toComp]
        apply fSum_eq_zero_of_all; intro idx; rw [if_neg (hno idx)]
    have hof_to : ∀ (r : Fin (d + 1)) v, ofComp r (toComp r v) = v := by
      intro r v; funext idx; dsimp only [ofComp, toComp]
      rw [← fSum_ite_eq K idx v]
      apply fSum_congr; intro idx'
      by_cases heq : idx' = idx
      · rw [heq, if_pos rfl, if_pos rfl]
      · have hne : (L r)[idx'.val]'idx'.isLt ≠ (L r)[idx.val]'idx.isLt := by
          intro hget
          have hval := pairFilter_getElem_inj _ idx'.val idx.val idx'.isLt idx.isLt hget
          exact heq (Fin.ext hval)
        rw [if_neg hne, if_neg heq]
    have hto_of : ∀ (r : Fin (d + 1)) x, InProjComp A (R.rk r) (R.idx r) k x ->
        toComp r (ofComp r x) = x := by
      intro r x hx; funext u b; dsimp only [toComp, ofComp]
      by_cases hmem : A.src b = R.idx r u ∧ A.tgt b = k
      · have hin : (u, b) ∈ L r := (pairFilter_mem _ u b).2 (decide_eq_true hmem)
        rcases List.getElem_of_mem hin with ⟨p, hp, hget⟩
        let idx0 : Fin (dims r) := ⟨p, hp⟩
        have h1 : fSum K (dims r) (fun idx => if (L r)[idx.val]'idx.isLt = (u, b) then
            x ((L r)[idx.val]'idx.isLt).1 ((L r)[idx.val]'idx.isLt).2 else K.zero) =
            fSum K (dims r) (fun idx => if idx = idx0 then
            x ((L r)[idx.val]'idx.isLt).1 ((L r)[idx.val]'idx.isLt).2 else K.zero) := by
          apply fSum_congr; intro idx
          by_cases h : idx = idx0
          · rw [h, if_pos hget, if_pos rfl]
          · have hne : (L r)[idx.val]'idx.isLt ≠ (u, b) := by
              intro h2; rw [← hget] at h2
              have hval := pairFilter_getElem_inj _ idx.val p idx.isLt hp h2
              exact h (Fin.ext hval)
            rw [if_neg hne, if_neg h]
        rw [h1, fSum_ite_eq]
        dsimp only [idx0]; rw [hget]
      · have hx0 : x u b = K.zero :=
          match K.decEq (x u b) K.zero with
          | isTrue h => h
          | isFalse h => absurd (hx u b h) hmem
        rw [hx0]
        apply fSum_eq_zero_of_all; intro idx
        have hne : (L r)[idx.val]'idx.isLt ≠ (u, b) := by
          intro h2
          have hin : (u, b) ∈ L r := h2 ▸ List.getElem_mem idx.isLt
          exact hmem (of_decide_eq_true ((pairFilter_mem _ u b).1 hin))
        rw [if_neg hne]
    -- Matrix of diff r on coordinates
    let Ms : (r : Fin d) ->
        Fin (dims ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩) ->
        Fin (dims ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩) -> K.α :=
      fun r row col =>
        let r0 : Fin (d + 1) := ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩
        let r1 : Fin (d + 1) := ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩
        let vd := (L r0)[row.val]'row.isLt
        let ub := (L r1)[col.val]'col.isLt
        fSum K A.dim (fun c => K.mul (R.diff r vd.1 ub.1 c) (A.mul ub.2 c vd.2))
    have hMs_eq : ∀ (r : Fin d) (v : Fin (dims ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩) -> K.α),
        matVec K (Ms r) v =
        ofComp ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩
          (applyProjMap A (R.diff r) (toComp ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩ v)) := by
      intro r v; funext row
      let r0 : Fin (d + 1) := ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩
      let r1 : Fin (d + 1) := ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩
      let vd := (L r0)[row.val]'row.isLt
      dsimp only [matVec, Ms, ofComp, applyProjMap]
      rw [← fSum_pairFilter_eq K (fun u b => decide (A.src b = R.idx r1 u ∧ A.tgt b = k))
          (fun u b => fSum K A.dim (fun c => K.mul (K.mul (toComp r1 v u b) (R.diff r vd.1 u c)) (A.mul b c vd.2)))
          (fun u b hne => by
            have hxne : toComp r1 v u b ≠ K.zero := by
              intro hz; apply hne; apply fSum_eq_zero_of_all; intro c
              rw [hz, zero_mul, zero_mul]
            exact decide_eq_true (htoComp_in r1 v u b hxne))]
      apply fSum_congr; intro col
      have htv : toComp r1 v ((L r1)[col.val]'col.isLt).1 ((L r1)[col.val]'col.isLt).2 = v col :=
        congrFun (hof_to r1 v) col
      change K.mul (fSum K A.dim (fun c => K.mul (R.diff r vd.1 ((L r1)[col.val]'col.isLt).1 c) (A.mul ((L r1)[col.val]'col.isLt).2 c vd.2))) (v col) =
             fSum K A.dim (fun c => K.mul (K.mul (toComp r1 v ((L r1)[col.val]'col.isLt).1 ((L r1)[col.val]'col.isLt).2) (R.diff r vd.1 ((L r1)[col.val]'col.isLt).1 c)) (A.mul ((L r1)[col.val]'col.isLt).2 c vd.2))
      rw [htv, fSum_mul_right]
      apply fSum_congr; intro c
      rw [K.mul_assoc, K.mul_comm (A.mul _ c vd.2) (v col), ← K.mul_assoc, K.mul_comm (R.diff r vd.1 _ c) (v col)]
    have happly_in : ∀ (r : Fin d) x,
        InProjComp A (R.rk ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩)
                   (R.idx ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩) k x ->
        InProjComp A (R.rk ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩)
                   (R.idx ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩) k (applyProjMap A (R.diff r) x) := by
      intro r x hx v d0 hne
      let _ : DecidableEq K.α := K.decEq
      rcases fin_exists_or_forall (fun u => fSum K A.dim (fun b => fSum K A.dim (fun c =>
          K.mul (K.mul (x u b) (R.diff r v u c)) (A.mul b c d0))) ≠ K.zero) with ⟨u, hu⟩ | hno
      · rcases fin_exists_or_forall (fun b => fSum K A.dim (fun c =>
            K.mul (K.mul (x u b) (R.diff r v u c)) (A.mul b c d0)) ≠ K.zero) with ⟨b, hb⟩ | hno2
        · rcases fin_exists_or_forall (fun c =>
              K.mul (K.mul (x u b) (R.diff r v u c)) (A.mul b c d0) ≠ K.zero) with ⟨c, hc⟩ | hno3
          · have hxb : x u b ≠ K.zero := fun h => hc (by rw [h, zero_mul, zero_mul])
            have hdiff : R.diff r v u c ≠ K.zero := fun h => hc (by rw [h, mul_zero, zero_mul])
            have hmul : A.mul b c d0 ≠ K.zero := fun h => hc (by rw [h, mul_zero])
            have h1 := hx u b hxb
            have h2 := R.diff_grading r v u c hdiff
            have h3 := A.mul_grading b c d0 hmul
            exact ⟨h3.2.1.trans h2.1, h3.2.2.trans h1.2⟩
          · exfalso; apply hb; apply fSum_eq_zero_of_all; intro c
            by_cases h : K.mul (K.mul (x u b) (R.diff r v u c)) (A.mul b c d0) = K.zero
            · exact h
            · exact absurd h (hno3 c)
        · exfalso; apply hu; apply fSum_eq_zero_of_all; intro b
          by_cases h : fSum K A.dim (fun c => K.mul (K.mul (x u b) (R.diff r v u c)) (A.mul b c d0)) = K.zero
          · exact h
          · exact absurd h (hno2 b)
      · exfalso; apply hne; dsimp only [applyProjMap]
        apply fSum_eq_zero_of_all; intro u
        by_cases h : fSum K A.dim (fun b => fSum K A.dim (fun c => K.mul (K.mul (x u b) (R.diff r v u c)) (A.mul b c d0))) = K.zero
        · exact h
        · exact absurd h (hno u)
    -- Augmentation matrix M0 : Fin n_out -> Fin (dims 0) -> K.α
    let n_out : Nat := if k = i then 1 else 0
    let r0 : Fin (d + 1) := ⟨0, Nat.zero_lt_succ d⟩
    let M0 : Fin n_out -> Fin (dims r0) -> K.α := fun _ col =>
      if ((L r0)[col.val]'col.isLt).2 = A.idemp i then K.one else K.zero
    have hM0_zero_iff : ∀ v : Fin (dims r0) -> K.α,
        matVec K M0 v = zeroVec K n_out ↔ ∀ u, toComp r0 v u (A.idemp i) = K.zero := by
      intro v
      by_cases hki : k = i
      · have hn1 : n_out = 1 := if_pos hki
        let u0 : Fin (R.rk r0) := ⟨0, by rw [R.rk_zero]; exact Nat.zero_lt_one⟩
        have hu_uniq : ∀ u : Fin (R.rk r0), u = u0 := fun u => Fin.ext (by
          have hlt : u.val < 1 := R.rk_zero ▸ u.isLt; dsimp only [u0]; omega)
        have hM0_val : ∀ (row : Fin n_out),
            matVec K M0 v row = toComp r0 v u0 (A.idemp i) := by
          intro row; dsimp only [matVec, M0, toComp]
          apply fSum_congr; intro col
          by_cases h2 : ((L r0)[col.val]'col.isLt).2 = A.idemp i
          · have h1 : (L r0)[col.val]'col.isLt = (u0, A.idemp i) := by
              cases hp : (L r0)[col.val]'col.isLt with
              | mk uu bb =>
                rw [hp] at h2; dsimp only at h2; rw [hu_uniq uu, h2]
            rw [if_pos h2, if_pos h1, K.one_mul]
          · have h1 : (L r0)[col.val]'col.isLt ≠ (u0, A.idemp i) := fun h => h2 (congrArg Prod.snd h)
            rw [if_neg h2, if_neg h1, zero_mul]
        constructor
        · intro hM u
          rw [hu_uniq u, ← hM0_val ⟨0, by rw [hn1]; exact Nat.zero_lt_one⟩]
          exact congrFun hM ⟨0, by rw [hn1]; exact Nat.zero_lt_one⟩
        · intro hto; funext row
          rw [hM0_val row, hto u0]; rfl
      · have hn0 : n_out = 0 := if_neg hki
        constructor
        · intro _ u
          match K.decEq (toComp r0 v u (A.idemp i)) K.zero with
          | isTrue h => exact h
          | isFalse h =>
            have htg := (htoComp_in r0 v u (A.idemp i) h).2
            rw [A.idemp_tgt] at htg; exact absurd htg.symm hki
        · intro _; funext row; exfalso; have hlt := row.isLt; omega
    have hM0_surj : ∀ z : Fin n_out -> K.α, ∃ v, matVec K M0 v = z := by
      intro z
      by_cases hki : k = i
      · have hn1 : n_out = 1 := if_pos hki
        let u0 : Fin (R.rk r0) := ⟨0, by rw [R.rk_zero]; exact Nat.zero_lt_one⟩
        let x : Fin (R.rk r0) -> Fin A.dim -> K.α := fun u b =>
          if b = A.idemp i then z ⟨0, by rw [hn1]; exact Nat.zero_lt_one⟩ else K.zero
        have hxin : InProjComp A (R.rk r0) (R.idx r0) k x := by
          intro u b hne
          have hb : b = A.idemp i := by
            by_cases h : b = A.idemp i
            · exact h
            · exfalso; apply hne; dsimp only [x]; rw [if_neg h]
          rw [hb, A.idemp_src, A.idemp_tgt, R.idx_zero u, hki]; exact ⟨rfl, rfl⟩
        refine ⟨ofComp r0 x, ?_⟩
        funext row
        have hrow : row = ⟨0, by rw [hn1]; exact Nat.zero_lt_one⟩ := Fin.ext (by
          have hlt := row.isLt; dsimp only; omega)
        rw [hrow]
        have hu_uniq : ∀ u : Fin (R.rk r0), u = u0 := fun u => Fin.ext (by
          have hlt : u.val < 1 := R.rk_zero ▸ u.isLt; dsimp only [u0]; omega)
        have h1 : matVec K M0 (ofComp r0 x) ⟨0, by rw [hn1]; exact Nat.zero_lt_one⟩ =
            toComp r0 (ofComp r0 x) u0 (A.idemp i) := by
          dsimp only [matVec, M0, toComp]; apply fSum_congr; intro col
          by_cases h2 : ((L r0)[col.val]'col.isLt).2 = A.idemp i
          · have hp : (L r0)[col.val]'col.isLt = (u0, A.idemp i) := by
              cases hq : (L r0)[col.val]'col.isLt with
              | mk uu bb => rw [hq] at h2; dsimp only at h2; rw [hu_uniq uu, h2]
            rw [if_pos h2, if_pos hp, K.one_mul]
          · have hp : (L r0)[col.val]'col.isLt ≠ (u0, A.idemp i) := fun h => h2 (congrArg Prod.snd h)
            rw [if_neg h2, if_neg hp, zero_mul]
        rw [h1, hto_of r0 x hxin]; dsimp only [x]; rw [if_pos rfl]
      · have hn0 : n_out = 0 := if_neg hki
        exact ⟨zeroVec K (dims r0), funext fun row => by exfalso; have hlt := row.isLt; omega⟩
    -- Apply les_euler!
    have heul := les_euler K d dims n_out M0 Ms
      hM0_surj
      (fun hd0 v hv => by
        have hto0 := (hM0_zero_iff v).1 hv
        have hall := R.exact_zero_0 hd0 k (toComp r0 v) (htoComp_in r0 v) hto0
        rw [← hof_to r0 v]; funext idx; exact hall _ _)
      (fun hd v => by
        rw [hM0_zero_iff, hMs_eq ⟨0, hd⟩ v, hto_of r0 _ (happly_in ⟨0, hd⟩ _ (htoComp_in _ v))]
        intro u; dsimp only [applyProjMap]
        apply fSum_eq_zero_of_all; intro u1
        apply fSum_eq_zero_of_all; intro b
        apply fSum_eq_zero_of_all; intro c
        by_cases hc : c = A.idemp (A.src c)
        · rw [hc, R.diff_minimal, mul_zero, zero_mul]
        · rw [A.rad_ideal b c i (Or.inr hc), mul_zero])
      (fun hd v hv => by
        have hto0 := (hM0_zero_iff v).1 hv
        rcases R.exact_zero_succ hd k (toComp r0 v) (htoComp_in r0 v) hto0 with ⟨x, hxin, hx⟩
        refine ⟨ofComp ⟨1, Nat.succ_lt_succ hd⟩ x, ?_⟩
        rw [hMs_eq ⟨0, hd⟩, hto_of ⟨1, Nat.succ_lt_succ hd⟩ x hxin, hx, hof_to r0 v])
      (fun r hr v => by
        rw [hMs_eq ⟨r.val + 1, hr⟩ v, hMs_eq r,
            hto_of ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩ _ (happly_in ⟨r.val + 1, hr⟩ _ (htoComp_in _ v)),
            R.complex r hr k _ (htoComp_in _ v)]
        rfl)
      (fun r hr v hv => by
        have happ : applyProjMap A (R.diff r) (toComp ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩ v) =
            fun _ _ => K.zero := by
          rw [← hto_of ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ _ (happly_in r _ (htoComp_in _ v)),
              ← hMs_eq r v, hv]
          funext u b; dsimp only [toComp, zeroVec]
          apply fSum_eq_zero_of_all; intro idx; split <;> rfl
        rcases R.exact_mid r hr k _ (htoComp_in _ v) happ with ⟨x, hxin, hx⟩
        refine ⟨ofComp ⟨r.val + 2, Nat.succ_lt_succ hr⟩ x, ?_⟩
        rw [hMs_eq ⟨r.val + 1, hr⟩, hto_of ⟨r.val + 2, Nat.succ_lt_succ hr⟩ x hxin, hx, hof_to])
      (fun r hr v hv => by
        have happ : applyProjMap A (R.diff r) (toComp ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩ v) =
            fun _ _ => K.zero := by
          rw [← hto_of ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ _ (happly_in r _ (htoComp_in _ v)),
              ← hMs_eq r v, hv]
          funext u b; dsimp only [toComp, zeroVec]
          apply fSum_eq_zero_of_all; intro idx; split <;> rfl
        have h0 := R.exact_top r hr k _ (htoComp_in _ v) happ
        rw [← hof_to ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩ v]
        funext idx; exact h0 _ _)
    have hnout : Int.ofNat n_out = zDelta k i := by
      dsimp only [n_out, zDelta]
      by_cases h : k = i
      · rw [if_pos h, if_pos h]; rfl
      · rw [if_neg h, if_neg h]; rfl
    rw [hnout] at heul
    rw [← heul]
    calc zSum m (fun j => cartan A k j * zSum (d + 1) (fun r => altSign r.val * Int.ofNat (projMult (R.rk r) (R.idx r) j)))
        = zSum m (fun j => zSum (d + 1) (fun r => cartan A k j * (altSign r.val * Int.ofNat (projMult (R.rk r) (R.idx r) j)))) := by
          apply zSum_congr; intro j; exact zSum_mul_left (d + 1) _ _
      _ = zSum (d + 1) (fun r => zSum m (fun j => cartan A k j * (altSign r.val * Int.ofNat (projMult (R.rk r) (R.idx r) j)))) :=
          zSum_comm m (d + 1) _
      _ = zSum (d + 1) (fun r => altSign r.val * Int.ofNat (dims r)) := by
          apply zSum_congr; intro r
          have hlen := pairFilter_length_zSum (R.idx r) A.src A.tgt k
          change zSum m (fun j => cartan A k j * (altSign r.val * Int.ofNat (projMult (R.rk r) (R.idx r) j))) =
                 altSign r.val * Int.ofNat (pairFilter (R.rk r) A.dim (fun u b => decide (A.src b = R.idx r u ∧ A.tgt b = k))).length
          rw [hlen, zSum_mul_left]
          apply zSum_congr; intro j
          dsimp only [cartan]
          rw [← Int.mul_assoc, Int.mul_comm (Int.ofNat (natCount A.dim _)) (altSign r.val), Int.mul_assoc]
  -- Left-multiply by Cinv!
  intro j
  let v : Fin m -> Int := fun q => zSum (d + 1) (fun r => altSign r.val * Int.ofNat (projMult (R.rk r) (R.idx r) q))
  have h1 : zSum m (fun k => Cinv j k * zDelta k i) =
            zSum m (fun k => Cinv j k * zSum m (fun q => cartan A k q * v q)) := by
    apply zSum_congr; intro k; rw [hcol k]
  rw [zSum_delta_right] at h1
  rw [h1]
  calc zSum m (fun k => Cinv j k * zSum m (fun q => cartan A k q * v q))
      = zSum m (fun k => zSum m (fun q => Cinv j k * (cartan A k q * v q))) := by
        apply zSum_congr; intro k; exact zSum_mul_left m _ _
    _ = zSum m (fun q => zSum m (fun k => Cinv j k * (cartan A k q * v q))) := zSum_comm m m _
    _ = zSum m (fun q => zMatMul m Cinv (cartan A) j q * v q) := by
        apply zSum_congr; intro q; dsimp only [zMatMul]; rw [zSum_mul_right]
        apply zSum_congr; intro k; exact (Int.mul_assoc _ _ _).symm
    _ = zSum m (fun q => zDelta j q * v q) := by
        apply zSum_congr; intro q; rw [congrFun (congrFun hinv.2 j) q]
    _ = v j := zSum_delta_left j v

private theorem part1_proof :
    ∀ (K : FieldData) (m : Nat) (A : BasicAlg K m) (Cinv : Fin m -> Fin m -> Int),
      IsIntMatInv m (cartan A) Cinv ->
      ∀ (i : Fin m) (d : Nat) (R : MinProjRes A i d),
        (∀ j : Fin m,
          Cinv j i = zSum (d + 1) (fun r =>
            altSign r.val * Int.ofNat (projMult (R.rk r) (R.idx r) j))) ∧
        (IsThinDisjoint R ->
          (∀ j : Fin m, Cinv j i = -1 ∨ Cinv j i = 0 ∨ Cinv j i = 1) ∧
          d + 1 = colSupport m Cinv i) ∧
        (∀ w : Fin m -> Nat, IsLinearlyResolved w R ->
          (∀ j : Fin m, Cinv j i ≠ 0 -> w i ≤ w j ∧ w j - w i ≤ d) ∧
          (∃ j : Fin m, Cinv j i ≠ 0 ∧ w j - w i = d)) := by
  intro K m A Cinv hinv i d R
  have heul := euler_cartan_id A Cinv hinv i d R
  refine ⟨heul, ?_, ?_⟩
  · -- Class I: thin-disjoint resolutions
    rintro ⟨hrk, hdisj⟩
    let a : Fin (d + 1) -> Fin m := fun r => R.idx r ⟨0, by rw [hrk r]; exact Nat.zero_lt_one⟩
    have hainj : ∀ r1 r2, a r1 = a r2 -> r1 = r2 := fun r1 r2 h => hdisj r1 r2 _ _ h
    have hmult : ∀ (r : Fin (d + 1)) (j : Fin m),
        projMult (R.rk r) (R.idx r) j = if a r = j then 1 else 0 := by
      intro r j
      by_cases h : a r = j
      · rw [if_pos h]
        apply natCount_eq_one_of_unique ⟨0, by rw [hrk r]; exact Nat.zero_lt_one⟩
        · exact decide_eq_true h
        · intro u _; exact Fin.ext (by have hlt : u.val < 1 := hrk r ▸ u.isLt; dsimp only; omega)
      · rw [if_neg h]
        apply natCount_eq_zero; intro u
        have hu : u = ⟨0, by rw [hrk r]; exact Nat.zero_lt_one⟩ :=
          Fin.ext (by have hlt : u.val < 1 := hrk r ▸ u.isLt; dsimp only; omega)
        rw [hu]; exact decide_eq_false h
    have hCval : ∀ j : Fin m,
        (∀ r, a r = j -> Cinv j i = altSign r.val) ∧
        ((∀ r, a r ≠ j) -> Cinv j i = 0) := by
      intro j
      constructor
      · intro r0 hr0
        rw [heul j]
        rw [← zSum_ite_eq r0 (fun r => altSign r.val)]
        apply zSum_congr; intro r
        rw [hmult r j]
        by_cases h : r = r0
        · rw [h, if_pos hr0, if_pos rfl]; exact Int.mul_one _
        · have hne : a r ≠ j := fun hh => h (hainj r r0 (hh.trans hr0.symm))
          rw [if_neg hne, if_neg h]; exact Int.mul_zero _
      · intro hno
        rw [heul j]
        exact Eq.trans (zSum_congr (fun r => by rw [hmult r j, if_neg (hno r)]; exact Int.mul_zero _)) (zSum_zero (d + 1))
    constructor
    · intro j
      rcases fin_exists_or_forall (fun r : Fin (d + 1) => a r = j) with ⟨r0, hr0⟩ | hno
      · rw [(hCval j).1 r0 hr0]
        dsimp only [altSign]
        by_cases h : r0.val % 2 = 0
        · rw [if_pos h]; exact Or.inr (Or.inr rfl)
        · rw [if_neg h]; exact Or.inl rfl
      · rw [(hCval j).2 hno]; exact Or.inr (Or.inl rfl)
    · dsimp only [colSupport]
      rw [← natCount_inj_image a hainj]
      apply natCount_congr; intro j
      rcases fin_exists_or_forall (fun r : Fin (d + 1) => a r = j) with ⟨r0, hr0⟩ | hno
      · have hne : Cinv j i ≠ 0 := by
          rw [(hCval j).1 r0 hr0]; dsimp only [altSign]
          by_cases h : r0.val % 2 = 0
          · rw [if_pos h]; decide
          · rw [if_neg h]; decide
        rw [decide_eq_true ⟨r0, hr0⟩, decide_eq_true hne]
      · have h0 : Cinv j i = 0 := (hCval j).2 hno
        rw [decide_eq_false (fun ⟨r, hr⟩ => hno r hr), decide_eq_false (fun h => h h0)]
  · -- Class II: linearly-resolved graded algebras
    intro w hlin
    constructor
    · intro j hne
      rcases fin_exists_or_forall (fun r : Fin (d + 1) => 0 < projMult (R.rk r) (R.idx r) j) with
        ⟨r, hr⟩ | hno
      · rcases natCount_exists_true hr with ⟨u, hu⟩
        have heq : R.idx r u = j := of_decide_eq_true hu
        have hw := hlin r u
        rw [heq] at hw
        omega
      · exfalso; apply hne; rw [heul j]
        have hz : ∀ r, projMult (R.rk r) (R.idx r) j = 0 := fun r => by
          have h := hno r; omega
        exact Eq.trans (zSum_congr (fun r => by rw [hz r]; exact Int.mul_zero _)) (zSum_zero (d + 1))
    · let rd : Fin (d + 1) := ⟨d, Nat.lt_succ_self d⟩
      let u0 : Fin (R.rk rd) := ⟨0, R.rk_top_pos⟩
      let j0 : Fin m := R.idx rd u0
      have hw0 : w j0 = w i + d := hlin rd u0
      have hpos : 0 < projMult (R.rk rd) (R.idx rd) j0 :=
        natCount_pos_of_true u0 (decide_eq_true rfl)
      have hother : ∀ r : Fin (d + 1), r ≠ rd -> projMult (R.rk r) (R.idx r) j0 = 0 := by
        intro r hne
        apply natCount_eq_zero; intro u
        apply decide_eq_false; intro heq
        have hw := hlin r u
        rw [heq, hw0] at hw
        exact hne (Fin.ext (by dsimp only [rd]; omega))
      have hval : Cinv j0 i = altSign d * Int.ofNat (projMult (R.rk rd) (R.idx rd) j0) := by
        rw [heul j0]
        rw [← zSum_ite_eq rd (fun r => altSign r.val * Int.ofNat (projMult (R.rk r) (R.idx r) j0))]
        apply zSum_congr; intro r
        by_cases h : r = rd
        · rw [if_pos h]
        · rw [if_neg h, hother r h]; exact Int.mul_zero _
      refine ⟨j0, ?_, by omega⟩
      rw [hval]; dsimp only [altSign]
      by_cases h : d % 2 = 0
      · rw [if_pos h, Int.one_mul]; intro hz; have : projMult (R.rk rd) (R.idx rd) j0 = 0 := Int.ofNat.inj hz
        omega
      · rw [if_neg h]; intro hz
        have hneg : (-1 : Int) * Int.ofNat (projMult (R.rk rd) (R.idx rd) j0) = - Int.ofNat (projMult (R.rk rd) (R.idx rd) j0) := by
          rw [Int.neg_mul, Int.one_mul]
        rw [hneg] at hz
        have h0 : Int.ofNat (projMult (R.rk rd) (R.idx rd) j0) = 0 := by omega
        have : projMult (R.rk rd) (R.idx rd) j0 = 0 := Int.ofNat.inj h0
        omega


/-! ## Section 4: Part 2 - Complete Linear Nakayama Algebra Theorem -/

private theorem fSum_eq_single (K : FieldData) {n : Nat} (i0 : Fin n) (f : Fin n -> K.α)
    (hzero : ∀ i, i ≠ i0 -> f i = K.zero) : fSum K n f = f i0 := by
  induction n with
  | zero => exact Fin.elim0 i0
  | succ n ih =>
    dsimp only [fSum]
    by_cases h : i0.val < n
    · have hlast : f ⟨n, Nat.lt_succ_self n⟩ = K.zero :=
        hzero ⟨n, Nat.lt_succ_self n⟩ (fun he => by have hv := congrArg Fin.val he; dsimp only at hv; omega)
      rw [hlast, add_zero]
      have h1 := ih ⟨i0.val, h⟩ (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun i hne => hzero ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
          (fun he => hne (Fin.ext (by have hv := congrArg Fin.val he; exact hv))))
      have heq : (⟨i0.val, Nat.lt_succ_of_lt h⟩ : Fin (n + 1)) = i0 := Fin.ext rfl
      rw [heq] at h1; exact h1
    · have heq : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = i0 := Fin.ext (by dsimp only; omega)
      rw [fSum_eq_zero_of_all K (fun i => hzero ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        (fun he => by have hv := congrArg Fin.val he; dsimp only at hv; omega)), K.zero_add, heq]

private theorem natCount_eq_single {n : Nat} (i0 : Fin n) :
    natCount n (fun i => decide (i = i0)) = 1 := by
  induction n with
  | zero => exact Fin.elim0 i0
  | succ n ih =>
    dsimp only [natCount]
    by_cases h : i0.val < n
    · have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ i0 :=
        fun he => by have hv := congrArg Fin.val he; dsimp only at hv; omega
      have hd : decide ((⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = i0) = false := decide_eq_false hne
      simp only [hd, Bool.false_eq_true, if_false, Nat.add_zero]
      have h1 : natCount n (fun i => decide ((⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = i0)) =
                natCount n (fun i => decide (i = ⟨i0.val, h⟩)) := by
        apply natCount_congr; intro i
        by_cases hi : i = ⟨i0.val, h⟩
        · rw [decide_eq_true hi, decide_eq_true (Fin.ext (by have hv := congrArg Fin.val hi; exact hv))]
        · rw [decide_eq_false hi, decide_eq_false (fun he => hi (Fin.ext (by have hv := congrArg Fin.val he; exact hv)))]
      rw [h1]; exact ih ⟨i0.val, h⟩
    · have heq : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = i0 := Fin.ext (by dsimp only; omega)
      have hd : decide ((⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = i0) = true := decide_eq_true heq
      simp only [hd, if_true]
      rw [natCount_eq_zero (fun i => decide_eq_false (fun he => by have hv := congrArg Fin.val he; dsimp only at hv; omega))]

private theorem zSum_swap {m n : Nat} (f : Fin m -> Fin n -> Int) :
    zSum m (fun i => zSum n (fun j => f i j)) = zSum n (fun j => zSum m (fun i => f i j)) := by
  induction m with
  | zero => exact (zSum_zero n).symm
  | succ m ih =>
    dsimp only [zSum]
    rw [ih (fun i j => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j), ← zSum_add]


private theorem kupisch_end_mono {m : Nat} (ks : KupischSeries m)
    (i j : Fin m) (hij : i.val ≤ j.val) :
    i.val + ks.c i ≤ j.val + ks.c j := by
  have hstep : ∀ (d : Nat) (x : Fin m) (hx : x.val + d < m),
      x.val + ks.c x ≤ (x.val + d) + ks.c ⟨x.val + d, hx⟩ := by
    intro d
    induction d with
    | zero => intro x _; exact Nat.le_refl _
    | succ d ih =>
      intro x hx
      have hx' : x.val + d < m := by omega
      have h1 := ih x hx'
      have h2 := ks.admissible ⟨x.val + d, hx'⟩ hx
      have heq : (⟨(⟨x.val + d, hx'⟩ : Fin m).val + 1, hx⟩ : Fin m) = ⟨x.val + (d + 1), hx⟩ := Fin.ext rfl
      rw [heq] at h2
      omega
  have hle : i.val + (j.val - i.val) < m := by omega
  have h := hstep (j.val - i.val) i hle
  have heq : (⟨i.val + (j.val - i.val), hle⟩ : Fin m) = j := Fin.ext (by dsimp only; omega)
  rw [heq] at h
  omega

private def listFindIdx {α : Type} [DecidableEq α] (a : α) : (L : List α) -> a ∈ L -> Fin L.length
  | [], h => False.elim (List.not_mem_nil h)
  | x :: xs, h =>
    if hx : x = a then ⟨0, Nat.zero_lt_succ _⟩
    else
      have hmem : a ∈ xs := by
        rcases List.mem_cons.1 h with h1 | h2
        · exact absurd h1.symm hx
        · exact h2
      let idx := listFindIdx a xs hmem
      ⟨idx.val + 1, Nat.succ_lt_succ idx.isLt⟩

private theorem listFindIdx_getElem {α : Type} [DecidableEq α] (a : α) :
    ∀ (L : List α) (h : a ∈ L), L[(listFindIdx a L h).val]'(listFindIdx a L h).isLt = a
  | [], h => False.elim (List.not_mem_nil h)
  | x :: xs, h => by
    by_cases hx : x = a
    · simp only [listFindIdx, dif_pos hx]; exact hx
    · simp only [listFindIdx, dif_neg hx]
      exact listFindIdx_getElem a xs _

private def nakList {m : Nat} (ks : KupischSeries m) : List (Fin m × Fin m) :=
  pairFilter m m (fun i j => decide (i.val ≤ j.val ∧ j.val < i.val + ks.c i))

private theorem nakList_mem {m : Nat} (ks : KupischSeries m) (i j : Fin m) :
    (i, j) ∈ nakList ks ↔ i.val ≤ j.val ∧ j.val < i.val + ks.c i := by
  dsimp only [nakList]
  rw [pairFilter_mem]
  constructor
  · intro h; exact of_decide_eq_true h
  · intro h; exact decide_eq_true h

private theorem nakList_getElem_inj {m : Nat} (ks : KupischSeries m)
    (a b : Fin (nakList ks).length)
    (h : (nakList ks)[a.val]'a.isLt = (nakList ks)[b.val]'b.isLt) : a = b :=
  Fin.ext (pairFilter_getElem_inj _ a.val b.val a.isLt b.isLt h)

private def nakFind {m : Nat} (ks : KupischSeries m) (i j : Fin m)
    (h : i.val ≤ j.val ∧ j.val < i.val + ks.c i) : Fin (nakList ks).length :=
  listFindIdx (i, j) (nakList ks) ((nakList_mem ks i j).2 h)

private theorem nakFind_spec {m : Nat} (ks : KupischSeries m) (i j : Fin m)
    (h : i.val ≤ j.val ∧ j.val < i.val + ks.c i) :
    (nakList ks)[(nakFind ks i j h).val]'(nakFind ks i j h).isLt = (i, j) :=
  listFindIdx_getElem (i, j) (nakList ks) ((nakList_mem ks i j).2 h)

private theorem nakElem_valid {m : Nat} (ks : KupischSeries m) (b : Fin (nakList ks).length) :
    ((nakList ks)[b.val]'b.isLt).1.val ≤ ((nakList ks)[b.val]'b.isLt).2.val ∧
    ((nakList ks)[b.val]'b.isLt).2.val < ((nakList ks)[b.val]'b.isLt).1.val + ks.c ((nakList ks)[b.val]'b.isLt).1 := by
  have hmem : (nakList ks)[b.val]'b.isLt ∈ nakList ks := List.getElem_mem b.isLt
  exact (nakList_mem ks _ _).1 hmem

private abbrev nakayamaAlg (K : FieldData) {m : Nat} (ks : KupischSeries m) : BasicAlg K m where
  dim := (nakList ks).length
  src b := ((nakList ks)[b.val]'b.isLt).1
  tgt b := ((nakList ks)[b.val]'b.isLt).2
  idemp i := nakFind ks i i ⟨Nat.le_refl _, by have := ks.pos i; omega⟩
  mul a b c :=
    if ((nakList ks)[a.val]'a.isLt).1 = ((nakList ks)[b.val]'b.isLt).2 ∧
       ((nakList ks)[c.val]'c.isLt).1 = ((nakList ks)[b.val]'b.isLt).1 ∧
       ((nakList ks)[c.val]'c.isLt).2 = ((nakList ks)[a.val]'a.isLt).2
    then K.one else K.zero
  idemp_src i := congrArg Prod.fst (nakFind_spec ks i i _)
  idemp_tgt i := congrArg Prod.snd (nakFind_spec ks i i _)
  idemp_inj i j h := by
    have h1 := congrArg Prod.fst (nakFind_spec ks i i ⟨Nat.le_refl _, by have := ks.pos i; omega⟩)
    have h2 := congrArg Prod.fst (nakFind_spec ks j j ⟨Nat.le_refl _, by have := ks.pos j; omega⟩)
    have h3 := congrArg (fun b : Fin (nakList ks).length => ((nakList ks)[b.val]'b.isLt).1) h
    exact h1.symm.trans (h3.trans h2)
  mul_grading a b c hne := by
    by_cases h : ((nakList ks)[a.val]'a.isLt).1 = ((nakList ks)[b.val]'b.isLt).2 ∧
                 ((nakList ks)[c.val]'c.isLt).1 = ((nakList ks)[b.val]'b.isLt).1 ∧
                 ((nakList ks)[c.val]'c.isLt).2 = ((nakList ks)[a.val]'a.isLt).2
    · exact h
    · exfalso; apply hne; rw [if_neg h]
  mul_assoc a b c e := by
    let pa := (nakList ks)[a.val]'a.isLt
    let pb := (nakList ks)[b.val]'b.isLt
    let pc := (nakList ks)[c.val]'c.isLt
    let pe := (nakList ks)[e.val]'e.isLt
    have hva := nakElem_valid ks a
    have hvb := nakElem_valid ks b
    have hvc := nakElem_valid ks c
    have hve := nakElem_valid ks e
    by_cases hcond : pa.1 = pb.2 ∧ pb.1 = pc.2 ∧ pe.1 = pc.1 ∧ pe.2 = pa.2
    · rcases hcond with ⟨hab, hbc, he1, he2⟩
      have h_ab : pa.1.val = pb.2.val := congrArg Fin.val hab
      have h_bc : pb.1.val = pc.2.val := congrArg Fin.val hbc
      have h_e1 : pe.1.val = pc.1.val := congrArg Fin.val he1
      have h_e2 : pe.2.val = pa.2.val := congrArg Fin.val he2
      have hce : ks.c pe.1 = ks.c pc.1 := congrArg ks.c he1
      have hu_val : pb.1.val ≤ pa.2.val ∧ pa.2.val < pb.1.val + ks.c pb.1 := by
        have hmono := kupisch_end_mono ks pc.1 pb.1 (by dsimp only [pa, pb, pc, pe] at *; omega)
        dsimp only [pa, pb, pc, pe] at *; omega
      have hv_val : pc.1.val ≤ pb.2.val ∧ pb.2.val < pc.1.val + ks.c pc.1 := by
        dsimp only [pa, pb, pc, pe] at *; omega
      let u0 := nakFind ks pb.1 pa.2 hu_val
      let v0 := nakFind ks pc.1 pb.2 hv_val
      have hu0s : (nakList ks)[u0.val]'u0.isLt = (pb.1, pa.2) := nakFind_spec ks pb.1 pa.2 hu_val
      have hv0s : (nakList ks)[v0.val]'v0.isLt = (pc.1, pb.2) := nakFind_spec ks pc.1 pb.2 hv_val
      have hL : fSum K (nakList ks).length (fun u =>
          K.mul (if pa.1 = pb.2 ∧ ((nakList ks)[u.val]'u.isLt).1 = pb.1 ∧ ((nakList ks)[u.val]'u.isLt).2 = pa.2 then K.one else K.zero)
                (if ((nakList ks)[u.val]'u.isLt).1 = pc.2 ∧ pe.1 = pc.1 ∧ pe.2 = ((nakList ks)[u.val]'u.isLt).2 then K.one else K.zero)) = K.one := by
        rw [fSum_eq_single K u0]
        · rw [hu0s, if_pos ⟨hab, rfl, rfl⟩, if_pos ⟨hbc, he1, he2⟩, K.one_mul]
        · intro u hne
          by_cases hu : pa.1 = pb.2 ∧ ((nakList ks)[u.val]'u.isLt).1 = pb.1 ∧ ((nakList ks)[u.val]'u.isLt).2 = pa.2
          · exfalso; apply hne
            apply nakList_getElem_inj ks
            rw [hu0s]
            exact Prod.ext hu.2.1 hu.2.2
          · rw [if_neg hu, zero_mul]
      have hR : fSum K (nakList ks).length (fun v =>
          K.mul (if pa.1 = ((nakList ks)[v.val]'v.isLt).2 ∧ pe.1 = ((nakList ks)[v.val]'v.isLt).1 ∧ pe.2 = pa.2 then K.one else K.zero)
                (if pb.1 = pc.2 ∧ ((nakList ks)[v.val]'v.isLt).1 = pc.1 ∧ ((nakList ks)[v.val]'v.isLt).2 = pb.2 then K.one else K.zero)) = K.one := by
        rw [fSum_eq_single K v0]
        · rw [hv0s, if_pos ⟨hab, he1, he2⟩, if_pos ⟨hbc, rfl, rfl⟩, K.one_mul]
        · intro v hne
          by_cases hv : pb.1 = pc.2 ∧ ((nakList ks)[v.val]'v.isLt).1 = pc.1 ∧ ((nakList ks)[v.val]'v.isLt).2 = pb.2
          · exfalso; apply hne
            apply nakList_getElem_inj ks
            rw [hv0s]
            exact Prod.ext hv.2.1 hv.2.2
          · rw [if_neg hv, mul_zero]
      exact hL.trans hR.symm
    · have hL : fSum K (nakList ks).length (fun u =>
          K.mul (if pa.1 = pb.2 ∧ ((nakList ks)[u.val]'u.isLt).1 = pb.1 ∧ ((nakList ks)[u.val]'u.isLt).2 = pa.2 then K.one else K.zero)
                (if ((nakList ks)[u.val]'u.isLt).1 = pc.2 ∧ pe.1 = pc.1 ∧ pe.2 = ((nakList ks)[u.val]'u.isLt).2 then K.one else K.zero)) = K.zero := by
        apply fSum_eq_zero_of_all; intro u
        by_cases h1 : pa.1 = pb.2 ∧ ((nakList ks)[u.val]'u.isLt).1 = pb.1 ∧ ((nakList ks)[u.val]'u.isLt).2 = pa.2
        · by_cases h2 : ((nakList ks)[u.val]'u.isLt).1 = pc.2 ∧ pe.1 = pc.1 ∧ pe.2 = ((nakList ks)[u.val]'u.isLt).2
          · exfalso; apply hcond
            exact ⟨h1.1, h1.2.1.symm.trans h2.1, h2.2.1, h2.2.2.trans h1.2.2⟩
          · rw [if_neg h2, mul_zero]
        · rw [if_neg h1, zero_mul]
      have hR : fSum K (nakList ks).length (fun v =>
          K.mul (if pa.1 = ((nakList ks)[v.val]'v.isLt).2 ∧ pe.1 = ((nakList ks)[v.val]'v.isLt).1 ∧ pe.2 = pa.2 then K.one else K.zero)
                (if pb.1 = pc.2 ∧ ((nakList ks)[v.val]'v.isLt).1 = pc.1 ∧ ((nakList ks)[v.val]'v.isLt).2 = pb.2 then K.one else K.zero)) = K.zero := by
        apply fSum_eq_zero_of_all; intro v
        by_cases h1 : pa.1 = ((nakList ks)[v.val]'v.isLt).2 ∧ pe.1 = ((nakList ks)[v.val]'v.isLt).1 ∧ pe.2 = pa.2
        · by_cases h2 : pb.1 = pc.2 ∧ ((nakList ks)[v.val]'v.isLt).1 = pc.1 ∧ ((nakList ks)[v.val]'v.isLt).2 = pb.2
          · exfalso; apply hcond
            exact ⟨h1.1.trans h2.2.2, h2.1, h1.2.1.trans h2.2.1, h1.2.2⟩
          · rw [if_neg h2, mul_zero]
        · rw [if_neg h1, zero_mul]
      exact hL.trans hR.symm
  mul_idemp_left i b c := by
    have hi := nakFind_spec ks i i ⟨Nat.le_refl _, by have := ks.pos i; omega⟩
    rw [hi]
    by_cases h : ((nakList ks)[b.val]'b.isLt).2 = i ∧ b = c
    · rw [if_pos h, if_pos ⟨h.1.symm, by rw [h.2], by rw [← h.2, h.1]⟩]
    · rw [if_neg h]
      apply if_neg; intro hc; apply h
      refine ⟨hc.1.symm, nakList_getElem_inj ks b c ?_⟩
      exact Prod.ext hc.2.1.symm (hc.1.symm.trans hc.2.2.symm)
  mul_idemp_right a j c := by
    have hj := nakFind_spec ks j j ⟨Nat.le_refl _, by have := ks.pos j; omega⟩
    rw [hj]
    by_cases h : ((nakList ks)[a.val]'a.isLt).1 = j ∧ a = c
    · rw [if_pos h, if_pos ⟨h.1, by rw [← h.2, h.1], by rw [h.2]⟩]
    · rw [if_neg h]
      apply if_neg; intro hc; apply h
      refine ⟨hc.1, nakList_getElem_inj ks a c ?_⟩
      exact Prod.ext (hc.1.trans hc.2.1.symm) hc.2.2.symm
  rad_ideal a b k hrad := by
    have hk := nakFind_spec ks k k ⟨Nat.le_refl _, by have := ks.pos k; omega⟩
    rw [hk]
    apply if_neg; intro hc
    have hva := nakElem_valid ks a
    have hvb := nakElem_valid ks b
    have hc1 : ((nakList ks)[a.val]'a.isLt).1.val = ((nakList ks)[b.val]'b.isLt).2.val := congrArg Fin.val hc.1
    have hc2 : k.val = ((nakList ks)[b.val]'b.isLt).1.val := congrArg Fin.val hc.2.1
    have hc3 : k.val = ((nakList ks)[a.val]'a.isLt).2.val := congrArg Fin.val hc.2.2
    have h1 : ((nakList ks)[a.val]'a.isLt).1 = ((nakList ks)[a.val]'a.isLt).2 := Fin.ext (by omega)
    have h2 : ((nakList ks)[b.val]'b.isLt).1 = ((nakList ks)[b.val]'b.isLt).2 := Fin.ext (by omega)
    rcases hrad with ha | hb
    · apply ha; apply nakList_getElem_inj ks
      rw [nakFind_spec ks _ _ _]
      exact Prod.ext rfl h1.symm
    · apply hb; apply nakList_getElem_inj ks
      rw [nakFind_spec ks _ _ _]
      exact Prod.ext rfl h2.symm

private theorem nakayamaAlg_connected (K : FieldData) {m : Nat} (ks : KupischSeries m) :
    IsConnected (nakayamaAlg K ks) := by
  have hfwd : ∀ (d : Nat) (i : Fin m) (hi : i.val + d < m),
      UndirReach (nakayamaAlg K ks) i ⟨i.val + d, hi⟩ := by
    intro d
    induction d with
    | zero => intro i _; exact UndirReach.refl i
    | succ d ih =>
      intro i hi
      have h1 : i.val + 1 < m := by omega
      have hc := ks.connected i h1
      let b := nakFind ks i ⟨i.val + 1, h1⟩ ⟨by dsimp only; omega, by dsimp only; omega⟩
      have hb := nakFind_spec ks i ⟨i.val + 1, h1⟩ ⟨by dsimp only; omega, by dsimp only; omega⟩
      have hnext := ih ⟨i.val + 1, h1⟩ (by dsimp only; omega)
      have heq : (⟨i.val + 1 + d, by omega⟩ : Fin m) = ⟨i.val + (d + 1), hi⟩ := Fin.ext (by dsimp only; omega)
      rw [heq] at hnext
      exact UndirReach.step_fwd b (congrArg Prod.fst hb) (congrArg Prod.snd hb) hnext
  have hbwd : ∀ (d : Nat) (j : Fin m) (hj : j.val + d < m),
      UndirReach (nakayamaAlg K ks) ⟨j.val + d, hj⟩ j := by
    intro d
    induction d with
    | zero => intro j _; exact UndirReach.refl j
    | succ d ih =>
      intro j hj
      have h1 : j.val + d < m := by omega
      have h2 : j.val + d + 1 < m := by omega
      have hc := ks.connected ⟨j.val + d, h1⟩ h2
      let b := nakFind ks ⟨j.val + d, h1⟩ ⟨j.val + (d + 1), hj⟩ ⟨by dsimp only; omega, by dsimp only at hc ⊢; omega⟩
      have hb := nakFind_spec ks ⟨j.val + d, h1⟩ ⟨j.val + (d + 1), hj⟩ ⟨by dsimp only; omega, by dsimp only at hc ⊢; omega⟩
      exact UndirReach.step_bwd b (congrArg Prod.snd hb) (congrArg Prod.fst hb) (ih j h1)
  intro i j
  by_cases h : i.val ≤ j.val
  · have hlt : i.val + (j.val - i.val) < m := by omega
    have hr := hfwd (j.val - i.val) i hlt
    have heq : (⟨i.val + (j.val - i.val), hlt⟩ : Fin m) = j := Fin.ext (by dsimp only; omega)
    rw [heq] at hr; exact hr
  · have hlt : j.val + (i.val - j.val) < m := by omega
    have hr := hbwd (i.val - j.val) j hlt
    have heq : (⟨j.val + (i.val - j.val), hlt⟩ : Fin m) = i := Fin.ext (by dsimp only; omega)
    rw [heq] at hr; exact hr

private theorem nakayamaAlg_cartan (K : FieldData) {m : Nat} (ks : KupischSeries m) :
    cartan (nakayamaAlg K ks) = nakayamaCartan ks := by
  funext j i
  dsimp only [cartan, nakayamaCartan, nakayamaAlg]
  by_cases h : i.val ≤ j.val ∧ j.val < i.val + ks.c i
  · rw [if_pos h]
    let b0 := nakFind ks i j h
    have hb0 := nakFind_spec ks i j h
    have hcnt : natCount (nakList ks).length (fun b =>
        decide (((nakList ks)[b.val]'b.isLt).1 = i ∧ ((nakList ks)[b.val]'b.isLt).2 = j)) = 1 := by
      apply Eq.trans _ (natCount_eq_single b0)
      apply natCount_congr
      intro b
      by_cases hbb : b = b0
      · rw [decide_eq_true hbb, decide_eq_true (by rw [hbb, hb0]; exact ⟨rfl, rfl⟩)]
      · rw [decide_eq_false hbb]
        apply decide_eq_false; intro hp; apply hbb
        apply nakList_getElem_inj ks
        rw [hb0]; exact Prod.ext hp.1 hp.2
    rw [hcnt]; rfl
  · rw [if_neg h]
    have hcnt : natCount (nakList ks).length (fun b =>
        decide (((nakList ks)[b.val]'b.isLt).1 = i ∧ ((nakList ks)[b.val]'b.isLt).2 = j)) = 0 := by
      apply natCount_eq_zero; intro b
      apply decide_eq_false; intro hp; apply h
      have hv := nakElem_valid ks b
      rw [hp.1, hp.2] at hv; exact hv
    rw [hcnt]; rfl

-- Constructive inverse of any lower-unitriangular integer matrix
private def lowerUnitriRightInvAux {m : Nat} (C : Fin m -> Fin m -> Int) : Nat -> Fin m -> Fin m -> Int
  | 0, j, i => if j = i then 1 else 0
  | k + 1, j, i =>
    if j.val < i.val then 0
    else if j = i then 1
    else - zSum m (fun t => if i.val ≤ t.val ∧ t.val < j.val then C j t * lowerUnitriRightInvAux C k t i else 0)

private theorem lowerUnitriRightInvAux_stab {m : Nat} (C : Fin m -> Fin m -> Int) :
    ∀ (k1 k2 : Nat) (j i : Fin m), j.val - i.val ≤ k1 -> j.val - i.val ≤ k2 ->
      lowerUnitriRightInvAux C k1 j i = lowerUnitriRightInvAux C k2 j i := by
  intro k1
  induction k1 with
  | zero =>
    intro k2 j i h1 h2
    cases k2 with
    | zero => rfl
    | succ k2 =>
      dsimp only [lowerUnitriRightInvAux]
      by_cases hlt : j.val < i.val
      · have hne : j ≠ i := fun h => by subst h; omega
        rw [if_neg hne, if_pos hlt]
      · have heq : j = i := Fin.ext (by omega)
        rw [if_pos heq, if_neg hlt, if_pos heq]
  | succ k1 ih =>
    intro k2 j i h1 h2
    cases k2 with
    | zero =>
      dsimp only [lowerUnitriRightInvAux]
      by_cases hlt : j.val < i.val
      · have hne : j ≠ i := fun h => by subst h; omega
        rw [if_pos hlt, if_neg hne]
      · have heq : j = i := Fin.ext (by omega)
        rw [if_neg hlt, if_pos heq, if_pos heq]
    | succ k2 =>
      dsimp only [lowerUnitriRightInvAux]
      by_cases hlt : j.val < i.val
      · rw [if_pos hlt, if_pos hlt]
      · rw [if_neg hlt, if_neg hlt]
        by_cases heq : j = i
        · rw [if_pos heq, if_pos heq]
        · rw [if_neg heq, if_neg heq]
          congr 1; apply zSum_congr; intro t
          by_cases ht : i.val ≤ t.val ∧ t.val < j.val
          · rw [if_pos ht, if_pos ht]
            congr 1; exact ih k2 t i (by omega) (by omega)
          · rw [if_neg ht, if_neg ht]

private def lowerUnitriLeftInvAux {m : Nat} (C : Fin m -> Fin m -> Int) : Nat -> Fin m -> Fin m -> Int
  | 0, j, i => if j = i then 1 else 0
  | k + 1, j, i =>
    if j.val < i.val then 0
    else if j = i then 1
    else - zSum m (fun t => if i.val < t.val ∧ t.val ≤ j.val then lowerUnitriLeftInvAux C k j t * C t i else 0)

private theorem lowerUnitriLeftInvAux_stab {m : Nat} (C : Fin m -> Fin m -> Int) :
    ∀ (k1 k2 : Nat) (j i : Fin m), j.val - i.val ≤ k1 -> j.val - i.val ≤ k2 ->
      lowerUnitriLeftInvAux C k1 j i = lowerUnitriLeftInvAux C k2 j i := by
  intro k1
  induction k1 with
  | zero =>
    intro k2 j i h1 h2
    cases k2 with
    | zero => rfl
    | succ k2 =>
      dsimp only [lowerUnitriLeftInvAux]
      by_cases hlt : j.val < i.val
      · have hne : j ≠ i := fun h => by subst h; omega
        rw [if_neg hne, if_pos hlt]
      · have heq : j = i := Fin.ext (by omega)
        rw [if_pos heq, if_neg hlt, if_pos heq]
  | succ k1 ih =>
    intro k2 j i h1 h2
    cases k2 with
    | zero =>
      dsimp only [lowerUnitriLeftInvAux]
      by_cases hlt : j.val < i.val
      · have hne : j ≠ i := fun h => by subst h; omega
        rw [if_pos hlt, if_neg hne]
      · have heq : j = i := Fin.ext (by omega)
        rw [if_neg hlt, if_pos heq, if_pos heq]
    | succ k2 =>
      dsimp only [lowerUnitriLeftInvAux]
      by_cases hlt : j.val < i.val
      · rw [if_pos hlt, if_pos hlt]
      · rw [if_neg hlt, if_neg hlt]
        by_cases heq : j = i
        · rw [if_pos heq, if_pos heq]
        · rw [if_neg heq, if_neg heq]
          congr 1; apply zSum_congr; intro t
          by_cases ht : i.val < t.val ∧ t.val ≤ j.val
          · rw [if_pos ht, if_pos ht]
            congr 1; exact ih k2 j t (by omega) (by omega)
          · rw [if_neg ht, if_neg ht]

private theorem zMatMul_assoc {m : Nat} (A B C : Fin m -> Fin m -> Int) :
    zMatMul m (zMatMul m A B) C = zMatMul m A (zMatMul m B C) := by
  funext i l
  dsimp only [zMatMul]
  have h1 : zSum m (fun k => zSum m (fun j => A i j * B j k) * C k l) =
            zSum m (fun k => zSum m (fun j => A i j * (B j k * C k l))) := by
    apply zSum_congr; intro k
    rw [zSum_mul_right]
    apply zSum_congr; intro j; exact Int.mul_assoc _ _ _
  rw [h1, zSum_swap]
  apply zSum_congr; intro j
  rw [← zSum_mul_left]

private theorem zMatMul_delta_left {m : Nat} (A : Fin m -> Fin m -> Int) :
    zMatMul m zDelta A = A := by
  funext i j; dsimp only [zMatMul, zDelta]
  rw [← zSum_ite_eq i (fun t => A t j)]
  apply zSum_congr; intro t
  by_cases h : t = i
  · rw [if_pos h, if_pos h.symm, Int.one_mul]
  · rw [if_neg h, if_neg (fun hh => h hh.symm), Int.zero_mul]

private theorem zMatMul_delta_right {m : Nat} (A : Fin m -> Fin m -> Int) :
    zMatMul m A zDelta = A := by
  funext i j; dsimp only [zMatMul, zDelta]
  rw [← zSum_ite_eq j (fun t => A i t)]
  apply zSum_congr; intro t
  by_cases h : t = j
  · rw [if_pos h, if_pos h, Int.mul_one]
  · rw [if_neg h, if_neg h, Int.mul_zero]

private theorem exists_lowerUnitri_inv {m : Nat} (C : Fin m -> Fin m -> Int)
    (hdiag : ∀ i : Fin m, C i i = 1)
    (hlower : ∀ j i : Fin m, j.val < i.val -> C j i = 0) :
    ∃ Cinv : Fin m -> Fin m -> Int, IsIntMatInv m C Cinv := by
  let R : Fin m -> Fin m -> Int := fun j i => lowerUnitriRightInvAux C m j i
  let L : Fin m -> Fin m -> Int := fun j i => lowerUnitriLeftInvAux C m j i
  have hR_zero : ∀ j i : Fin m, j.val < i.val -> R j i = 0 := by
    intro j i hlt
    have hstab : R j i = lowerUnitriRightInvAux C 0 j i :=
      lowerUnitriRightInvAux_stab C m 0 j i (by omega) (by omega)
    rw [hstab]; dsimp only [lowerUnitriRightInvAux]
    exact if_neg (fun h => by subst h; omega)
  have hR_diag : ∀ i : Fin m, R i i = 1 := by
    intro i
    have hstab : R i i = lowerUnitriRightInvAux C 0 i i :=
      lowerUnitriRightInvAux_stab C m 0 i i (by omega) (by omega)
    rw [hstab]; dsimp only [lowerUnitriRightInvAux]; exact if_pos rfl
  have hL_zero : ∀ j i : Fin m, j.val < i.val -> L j i = 0 := by
    intro j i hlt
    have hstab : L j i = lowerUnitriLeftInvAux C 0 j i :=
      lowerUnitriLeftInvAux_stab C m 0 j i (by omega) (by omega)
    rw [hstab]; dsimp only [lowerUnitriLeftInvAux]
    exact if_neg (fun h => by subst h; omega)
  have hL_diag : ∀ i : Fin m, L i i = 1 := by
    intro i
    have hstab : L i i = lowerUnitriLeftInvAux C 0 i i :=
      lowerUnitriLeftInvAux_stab C m 0 i i (by omega) (by omega)
    rw [hstab]; dsimp only [lowerUnitriLeftInvAux]; exact if_pos rfl
  have hCR : zMatMul m C R = zDelta := by
    funext j i
    dsimp only [zMatMul, zDelta]
    by_cases hlt : j.val < i.val
    · rw [if_neg (fun h => by subst h; omega)]
      exact Eq.trans (zSum_congr (fun t => by
        by_cases ht : t.val < i.val
        · rw [hR_zero t i ht, Int.mul_zero]
        · rw [hlower j t (by omega), Int.zero_mul])) (zSum_zero m)
    · by_cases heq : j = i
      · subst heq; rw [if_pos rfl]
        have h1 : (1 : Int) = C j j * R j j := by rw [hdiag j, hR_diag j]; rfl
        rw [h1, ← zSum_ite_eq j (fun t => C j t * R t j)]
        apply zSum_congr; intro t
        by_cases ht : t = j
        · rw [if_pos ht]
        · rw [if_neg ht]
          by_cases htj : t.val < j.val
          · rw [hR_zero t j htj, Int.mul_zero]
          · rw [hlower j t (by have := Fin.val_ne_of_ne ht; omega), Int.zero_mul]
      · rw [if_neg heq]
        have hlt2 : i.val < j.val := by have := Fin.val_ne_of_ne heq; omega
        have hRval : R j i = - zSum m (fun t => if i.val ≤ t.val ∧ t.val < j.val then C j t * R t i else 0) := by
          have hstab : R j i = lowerUnitriRightInvAux C (m + 1) j i :=
            lowerUnitriRightInvAux_stab C m (m + 1) j i (by omega) (by omega)
          rw [hstab]; dsimp only [lowerUnitriRightInvAux]
          rw [if_neg hlt, if_neg heq]
        have hsplit : zSum m (fun t => C j t * R t i) =
            zSum m (fun t => (if i.val ≤ t.val ∧ t.val < j.val then C j t * R t i else 0) +
                             (if t = j then C j t * R t i else 0)) := by
          apply zSum_congr; intro t
          by_cases ht1 : i.val ≤ t.val ∧ t.val < j.val
          · have hne : t ≠ j := fun h => by subst h; omega
            rw [if_pos ht1, if_neg hne, Int.add_zero]
          · rw [if_neg ht1, Int.zero_add]
            by_cases htj : t = j
            · rw [if_pos htj]
            · rw [if_neg htj]
              by_cases hti : t.val < i.val
              · rw [hR_zero t i hti, Int.mul_zero]
              · rw [hlower j t (by have := Fin.val_ne_of_ne htj; omega), Int.zero_mul]
        rw [hsplit, zSum_add, zSum_ite_eq j (fun t => C j t * R t i), hdiag j, Int.one_mul, hRval]
        omega
  have hLC : zMatMul m L C = zDelta := by
    funext j i
    dsimp only [zMatMul, zDelta]
    by_cases hlt : j.val < i.val
    · rw [if_neg (fun h => by subst h; omega)]
      exact Eq.trans (zSum_congr (fun t => by
        by_cases ht : j.val < t.val
        · rw [hL_zero j t ht, Int.zero_mul]
        · rw [hlower t i (by omega), Int.mul_zero])) (zSum_zero m)
    · by_cases heq : j = i
      · subst heq; rw [if_pos rfl]
        have h1 : (1 : Int) = L j j * C j j := by rw [hL_diag j, hdiag j]; rfl
        rw [h1, ← zSum_ite_eq j (fun t => L j t * C t j)]
        apply zSum_congr; intro t
        by_cases ht : t = j
        · rw [if_pos ht]
        · rw [if_neg ht]
          by_cases htj : t.val < j.val
          · rw [hlower t j htj, Int.mul_zero]
          · rw [hL_zero j t (by have := Fin.val_ne_of_ne ht; omega), Int.zero_mul]
      · rw [if_neg heq]
        have hlt2 : i.val < j.val := by have := Fin.val_ne_of_ne heq; omega
        have hLval : L j i = - zSum m (fun t => if i.val < t.val ∧ t.val ≤ j.val then L j t * C t i else 0) := by
          have hstab : L j i = lowerUnitriLeftInvAux C (m + 1) j i :=
            lowerUnitriLeftInvAux_stab C m (m + 1) j i (by omega) (by omega)
          rw [hstab]; dsimp only [lowerUnitriLeftInvAux]
          rw [if_neg hlt, if_neg heq]
        have hsplit : zSum m (fun t => L j t * C t i) =
            zSum m (fun t => (if i.val < t.val ∧ t.val ≤ j.val then L j t * C t i else 0) +
                             (if t = i then L j t * C t i else 0)) := by
          apply zSum_congr; intro t
          by_cases ht1 : i.val < t.val ∧ t.val ≤ j.val
          · have hne : t ≠ i := fun h => by subst h; omega
            rw [if_pos ht1, if_neg hne, Int.add_zero]
          · rw [if_neg ht1, Int.zero_add]
            by_cases hti : t = i
            · rw [if_pos hti]
            · rw [if_neg hti]
              by_cases htj : j.val < t.val
              · rw [hL_zero j t htj, Int.zero_mul]
              · rw [hlower t i (by have := Fin.val_ne_of_ne hti; omega), Int.mul_zero]
        rw [hsplit, zSum_add, zSum_ite_eq i (fun t => L j t * C t i), hdiag i, Int.mul_one, hLval]
        omega
  have hLR : L = R := by
    have h1 : zMatMul m L (zMatMul m C R) = zMatMul m (zMatMul m L C) R := (zMatMul_assoc L C R).symm
    rw [hCR, hLC, zMatMul_delta_right, zMatMul_delta_left] at h1
    exact h1
  refine ⟨R, hCR, ?_⟩
  rw [← hLR]; exact hLC

-- Kupisch interval state machine for minimal projective resolution of S_i in nakayamaAlg
private def nakStep {m : Nat} (ks : KupischSeries m) (p : Nat × Nat) : Nat × Nat :=
  if h : p.1 < m then (p.2, p.1 + ks.c ⟨p.1, h⟩) else (m, m)

private def nakState {m : Nat} (ks : KupischSeries m) (i : Fin m) : Nat -> Nat × Nat
  | 0 => (i.val, i.val + 1)
  | r + 1 => nakStep ks (nakState ks i r)

private def nakFindLen {m : Nat} (ks : KupischSeries m) (i : Fin m) : Nat -> Nat -> Nat
  | r, 0 => r
  | r, fuel + 1 =>
    let p := nakState ks i r
    if h : p.1 < m then
      if p.2 < p.1 + ks.c ⟨p.1, h⟩ then nakFindLen ks i (r + 1) fuel else r
    else r

private theorem nakState_invariants {m : Nat} (ks : KupischSeries m) (i : Fin m) :
    ∀ (fuel r : Nat),
      let p := nakState ks i r
      (h1 : p.1 < m) ->
      p.1 < p.2 ->
      p.2 ≤ p.1 + ks.c ⟨p.1, h1⟩ ->
      m - p.1 ≤ fuel + 1 ->
      let d := nakFindLen ks i r fuel
      r ≤ d ∧
      (∀ s, r ≤ s -> s ≤ d ->
        ∃ (hs : (nakState ks i s).1 < m),
          (nakState ks i s).1 < (nakState ks i s).2 ∧
          (nakState ks i s).2 ≤ (nakState ks i s).1 + ks.c ⟨(nakState ks i s).1, hs⟩) ∧
      (∀ s, r ≤ s -> s < d ->
        ∃ (hs : (nakState ks i s).1 < m),
          (nakState ks i s).2 < (nakState ks i s).1 + ks.c ⟨(nakState ks i s).1, hs⟩) ∧
      (∃ (hd : (nakState ks i d).1 < m),
        (nakState ks i d).2 = (nakState ks i d).1 + ks.c ⟨(nakState ks i d).1, hd⟩) := by
  intro fuel
  induction fuel with
  | zero =>
    intro r p h1 hlt hle hfuel
    have hm1 : p.1 + 1 = m := by omega
    have hbd := ks.bound ⟨p.1, h1⟩
    have hpos := ks.pos ⟨p.1, h1⟩
    dsimp only at hbd
    have hc1 : ks.c ⟨p.1, h1⟩ = 1 := by omega
    have heq : p.2 = p.1 + ks.c ⟨p.1, h1⟩ := by omega
    refine ⟨Nat.le_refl r, ?_, ?_, ⟨h1, heq⟩⟩
    · intro s hs1 hs2
      have hsr : s = r := by dsimp only [nakFindLen] at hs2; omega
      subst hsr; exact ⟨h1, hlt, hle⟩
    · intro s hs1 hs2; dsimp only [nakFindLen] at hs2; omega
  | succ fuel ih =>
    intro r p h1 hlt hle hfuel
    dsimp only [nakFindLen]
    rw [dif_pos h1]
    by_cases hcont : p.2 < p.1 + ks.c ⟨p.1, h1⟩
    · rw [if_pos hcont]
      have hnext_eq : nakState ks i (r + 1) = (p.2, p.1 + ks.c ⟨p.1, h1⟩) := by
        dsimp only [nakState, nakStep]; rw [dif_pos h1]
      have hbd := ks.bound ⟨p.1, h1⟩
      dsimp only at hbd
      have h1' : (nakState ks i (r + 1)).1 < m := by rw [hnext_eq]; dsimp only; omega
      have hlt' : (nakState ks i (r + 1)).1 < (nakState ks i (r + 1)).2 := by rw [hnext_eq]; dsimp only; omega
      have hle' : (nakState ks i (r + 1)).2 ≤ (nakState ks i (r + 1)).1 + ks.c ⟨(nakState ks i (r + 1)).1, h1'⟩ := by
        have hmono := kupisch_end_mono ks ⟨p.1, h1⟩ ⟨(nakState ks i (r + 1)).1, h1'⟩
          (by dsimp only; rw [hnext_eq]; dsimp only; omega)
        dsimp only at hmono
        have h2eq : (nakState ks i (r + 1)).2 = p.1 + ks.c ⟨p.1, h1⟩ := congrArg Prod.snd hnext_eq
        omega
      have hfuel' : m - (nakState ks i (r + 1)).1 ≤ fuel + 1 := by rw [hnext_eq]; dsimp only; omega
      rcases ih (r + 1) h1' hlt' hle' hfuel' with ⟨hdle, hall, hstrict, hstop⟩
      refine ⟨by omega, ?_, ?_, hstop⟩
      · intro s hs1 hs2
        by_cases hsr : s = r
        · subst hsr; exact ⟨h1, hlt, hle⟩
        · exact hall s (by omega) hs2
      · intro s hs1 hs2
        by_cases hsr : s = r
        · subst hsr; exact ⟨h1, hcont⟩
        · exact hstrict s (by omega) hs2
    · rw [if_neg hcont]
      have heq : p.2 = p.1 + ks.c ⟨p.1, h1⟩ := by omega
      refine ⟨Nat.le_refl r, ?_, ?_, ⟨h1, heq⟩⟩
      · intro s hs1 hs2
        have hsr : s = r := by omega
        subst hsr; exact ⟨h1, hlt, hle⟩
      · intro s hs1 hs2; omega

private theorem exists_nakayama_res (K : FieldData) {m : Nat} (ks : KupischSeries m) (i : Fin m) :
    ∃ (d : Nat) (R : MinProjRes (nakayamaAlg K ks) i d), IsThinDisjoint R := by
  let d := nakFindLen ks i 0 m
  have hinv := nakState_invariants ks i m 0 i.isLt (Nat.lt_succ_self _)
    (by have hpos := ks.pos i; dsimp only [nakState]; have hi : (⟨i.val, i.isLt⟩ : Fin m) = i := Fin.ext rfl; rw [hi]; omega)
    (by dsimp only [nakState]; omega)
  rcases hinv with ⟨_, hall, hstrict, hstop⟩
  have ha_lt : ∀ s, s ≤ d -> (nakState ks i s).1 < m := fun s hs => (hall s (Nat.zero_le s) hs).1
  let a : Fin (d + 1) -> Fin m := fun r => ⟨(nakState ks i r.val).1, ha_lt r.val (Nat.le_of_lt_succ r.isLt)⟩
  have ha_succ : ∀ (r : Fin d),
      (a ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩).val = (nakState ks i r.val).2 := by
    intro r
    dsimp only [a, nakState, nakStep]
    rw [dif_pos (ha_lt r.val (Nat.le_of_lt r.isLt))]
  have hx_succ : ∀ (r : Fin d),
      (nakState ks i (r.val + 1)).2 = (a ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩).val + ks.c (a ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩) := by
    intro r
    dsimp only [a, nakState, nakStep]
    rw [dif_pos (ha_lt r.val (Nat.le_of_lt r.isLt))]
  have ha_lt_next : ∀ (r : Fin d),
      (a ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩).val < (a ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩).val ∧
      (a ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩).val <
        (a ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩).val + ks.c (a ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩) := by
    intro r
    rw [ha_succ r]
    have h1 := hall r.val (Nat.zero_le _) (Nat.le_of_lt r.isLt)
    have h2 := hstrict r.val (Nat.zero_le _) r.isLt
    exact ⟨h1.2.1, h2.2⟩
  have ha_strict : ∀ (r1 r2 : Fin (d + 1)), r1.val < r2.val -> (a r1).val < (a r2).val := by
    intro r1 r2 hlt
    have hstep : ∀ (t : Nat) (s : Nat) (hs : s + t ≤ d),
        (a ⟨s, Nat.lt_succ_of_le (by omega)⟩).val ≤ (a ⟨s + t, Nat.lt_succ_of_le hs⟩).val := by
      intro t
      induction t with
      | zero => intro s _; exact Nat.le_refl _
      | succ t iht =>
        intro s hs
        have h1 := iht s (by omega)
        have h2 := (ha_lt_next ⟨s + t, by omega⟩).1
        have heq : (⟨s + t + 1, Nat.succ_lt_succ (by omega)⟩ : Fin (d + 1)) = ⟨s + (t + 1), Nat.lt_succ_of_le hs⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [heq] at h2
        dsimp only [a] at h1 h2 ⊢; omega
    have h1 := (ha_lt_next ⟨r1.val, by omega⟩).1
    have h2 := hstep (r2.val - (r1.val + 1)) (r1.val + 1) (by omega)
    have heq1 : (⟨r1.val, Nat.lt_succ_of_lt (by omega : r1.val < d)⟩ : Fin (d + 1)) = r1 := Fin.ext rfl
    have heq2 : (⟨r1.val + 1 + (r2.val - (r1.val + 1)), Nat.lt_succ_of_le (by omega)⟩ : Fin (d + 1)) = r2 :=
      Fin.ext (by dsimp only; omega)
    rw [heq1] at h1
    rw [heq2] at h2
    dsimp only [a] at h1 h2 ⊢; omega
  -- Differential basis element b_r : a_r -> a_{r+1}
  let br : (r : Fin d) -> Fin (nakList ks).length := fun r =>
    nakFind ks (a ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩) (a ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩)
      ⟨Nat.le_of_lt (ha_lt_next r).1, (ha_lt_next r).2⟩
  have hbr_spec : ∀ r, (nakList ks)[(br r).val]'(br r).isLt =
      (a ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩, a ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩) :=
    fun r => nakFind_spec ks _ _ _
  let A := nakayamaAlg K ks
  let diff : (r : Fin d) -> Fin 1 -> Fin 1 -> Fin (nakList ks).length -> K.α :=
    fun r _ _ c => if c = br r then K.one else K.zero
  -- Exact evaluation of applyProjMap A (diff r) x on a vector x in component k
  have happly : ∀ (r : Fin d) (k : Fin m) (x : Fin 1 -> Fin (nakList ks).length -> K.α)
      (hx : InProjComp (nakayamaAlg K ks) 1 (fun _ => a ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩) k x)
      (v : Fin 1) (d0 : Fin (nakList ks).length),
      applyProjMap (nakayamaAlg K ks) (diff r) x v d0 =
        if hcond : ((nakList ks)[d0.val]'d0.isLt).1 = a ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ ∧
                   ((nakList ks)[d0.val]'d0.isLt).2 = k ∧
                   (a ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩).val ≤ k.val
        then
          have hk1 : (a ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩).val ≤ k.val ∧
                     k.val < (a ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩).val + ks.c (a ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩) := by
            have hv := nakElem_valid ks d0
            have h1 := hcond.1; have h2 := hcond.2.1
            have hv1 := hv.1; have hv2 := hv.2
            rw [h1, h2] at hv1 hv2
            have hmono := kupisch_end_mono ks (a ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩)
              (a ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩) (Nat.le_of_lt (ha_lt_next r).1)
            exact ⟨hcond.2.2, by omega⟩
          x ⟨0, Nat.zero_lt_one⟩ (nakFind ks (a ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩) k hk1)
        else K.zero := by
    intro r k x hx v d0
    dsimp only [applyProjMap, fSum, diff]
    rw [K.zero_add]
    have hinner : ∀ b : Fin (nakList ks).length,
        fSum K (nakList ks).length (fun c => K.mul (K.mul (x ⟨0, Nat.zero_lt_one⟩ b) (if c = br r then K.one else K.zero)) (A.mul b c d0)) =
        K.mul (x ⟨0, Nat.zero_lt_one⟩ b) (A.mul b (br r) d0) := by
      intro b
      rw [fSum_eq_single K (br r)]
      · rw [if_pos rfl, mul_one]
      · intro c hne; rw [if_neg hne, mul_zero, zero_mul]
    rw [fSum_congr K (fun b => hinner b)]
    by_cases hcond : ((nakList ks)[d0.val]'d0.isLt).1 = a ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ ∧
                     ((nakList ks)[d0.val]'d0.isLt).2 = k ∧
                     (a ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩).val ≤ k.val
    · rw [dif_pos hcond]
      have hk1 : (a ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩).val ≤ k.val ∧
                 k.val < (a ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩).val + ks.c (a ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩) := by
        have hv := nakElem_valid ks d0
        rw [hcond.1, hcond.2.1] at hv
        have hmono := kupisch_end_mono ks (a ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩)
          (a ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩) (Nat.le_of_lt (ha_lt_next r).1)
        exact ⟨hcond.2.2, by omega⟩
      let b0 := nakFind ks (a ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩) k hk1
      have hb0 := nakFind_spec ks (a ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩) k hk1
      rw [fSum_eq_single K b0]
      · dsimp only [A, nakayamaAlg]
        rw [hb0, hbr_spec r, if_pos ⟨rfl, hcond.1, hcond.2.1⟩, mul_one]
      · intro b hne
        let _ : DecidableEq K.α := K.decEq
        by_cases hxb : x ⟨0, Nat.zero_lt_one⟩ b = K.zero
        · rw [hxb, zero_mul]
        · exfalso; apply hne
          have hgr := hx ⟨0, Nat.zero_lt_one⟩ b hxb
          apply nakList_getElem_inj ks
          rw [hb0]; exact Prod.ext hgr.1 hgr.2
    · rw [dif_neg hcond]
      apply fSum_eq_zero_of_all; intro b
      let _ : DecidableEq K.α := K.decEq
      by_cases hxb : x ⟨0, Nat.zero_lt_one⟩ b = K.zero
      · rw [hxb, zero_mul]
      · have hgr := hx ⟨0, Nat.zero_lt_one⟩ b hxb
        have hvb := nakElem_valid ks b
        dsimp only [A, nakayamaAlg]
        rw [hbr_spec r]
        have hneg : ¬ (((nakList ks)[b.val]'b.isLt).1 = a ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩ ∧
                       ((nakList ks)[d0.val]'d0.isLt).1 = a ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ ∧
                       ((nakList ks)[d0.val]'d0.isLt).2 = ((nakList ks)[b.val]'b.isLt).2) := by
          intro hm; apply hcond
          refine ⟨hm.2.1, hm.2.2.trans hgr.2, ?_⟩
          dsimp only [nakayamaAlg] at hgr; rw [hgr.1, hgr.2] at hvb; exact hvb.1
        rw [if_neg hneg, mul_zero]
  let R : MinProjRes (nakayamaAlg K ks) i d := {
    rk := fun _ => 1
    idx := fun r _ => a r
    rk_zero := rfl
    idx_zero := fun _ => Fin.ext rfl
    rk_top_pos := Nat.zero_lt_one
    diff := diff
    diff_grading := fun r _ _ c hne => by
      change (if c = br r then K.one else K.zero) ≠ K.zero at hne
      have hc : c = br r := by
        by_cases h : c = br r
        · exact h
        · exfalso; apply hne; rw [if_neg h]
      rw [hc]
      exact ⟨congrArg Prod.fst (hbr_spec r), congrArg Prod.snd (hbr_spec r)⟩
    diff_minimal := fun r _ _ k => by
      dsimp only [diff]
      apply if_neg; intro heq
      have h1 := hbr_spec r
      have h2 := nakFind_spec ks k k ⟨Nat.le_refl _, by have := ks.pos k; omega⟩
      have h3 : (nakList ks)[(A.idemp k).val]'(A.idemp k).isLt = (nakList ks)[(br r).val]'(br r).isLt :=
        congrArg (fun b : Fin (nakList ks).length => (nakList ks)[b.val]'b.isLt) heq
      rw [h1] at h3
      have h2' : (nakList ks)[(A.idemp k).val]'(A.idemp k).isLt = (k, k) := h2
      rw [h2'] at h3
      have hlt := (ha_lt_next r).1
      have hk1 : k = a ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ := congrArg Prod.fst h3
      have hk2 : k = a ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩ := congrArg Prod.snd h3
      have heq_a : a ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ = a ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩ := hk1.symm.trans hk2
      have := congrArg Fin.val heq_a; omega
    exact_zero_0 := fun hd0 k y hy hy0 u b => by
      let _ : DecidableEq K.α := K.decEq
      by_cases hne : y u b = K.zero
      · exact hne
      · exfalso
        have hgr := hy u b hne
        have hv := nakElem_valid ks b
        have ha0 : a ⟨0, Nat.zero_lt_succ d⟩ = i := Fin.ext rfl
        rw [ha0] at hgr
        dsimp only [A, nakayamaAlg] at hgr
        rw [hgr.1, hgr.2] at hv
        rcases hstop with ⟨hdlt, hdeq⟩
        have hc1 : ks.c i = 1 := by
          have hst1 : (nakState ks i d).1 = i.val := by rw [hd0]; rfl
          have hst2 : (nakState ks i d).2 = i.val + 1 := by rw [hd0]; rfl
          have heqi : (⟨(nakState ks i d).1, hdlt⟩ : Fin m) = i := Fin.ext hst1
          rw [heqi, hst1, hst2] at hdeq; omega
        have hki : k = i := Fin.ext (by omega)
        have hb_id : b = (nakayamaAlg K ks).idemp i := by
          apply nakList_getElem_inj ks
          dsimp only [nakayamaAlg]
          rw [nakFind_spec ks i i _]
          exact Prod.ext hgr.1 (hgr.2.trans hki)
        rw [hb_id] at hne
        exact hne (hy0 u)
    exact_zero_succ := fun hd k y hy hy0 => by
      have ha0 : a ⟨0, Nat.zero_lt_succ d⟩ = i := Fin.ext rfl
      have ha1 : (a ⟨1, Nat.succ_lt_succ hd⟩).val = i.val + 1 := ha_succ ⟨0, hd⟩
      by_cases hk : i.val + 1 ≤ k.val ∧ k.val < i.val + ks.c i
      · have hk0 : i.val ≤ k.val ∧ k.val < i.val + ks.c i := ⟨by omega, hk.2⟩
        have hk1 : (a ⟨1, Nat.succ_lt_succ hd⟩).val ≤ k.val ∧
                   k.val < (a ⟨1, Nat.succ_lt_succ hd⟩).val + ks.c (a ⟨1, Nat.succ_lt_succ hd⟩) := by
          have hmono := kupisch_end_mono ks i (a ⟨1, Nat.succ_lt_succ hd⟩) (by omega)
          exact ⟨by omega, by omega⟩
        let p0 := nakFind ks i k hk0
        let p1 := nakFind ks (a ⟨1, Nat.succ_lt_succ hd⟩) k hk1
        let x : Fin 1 -> Fin (nakList ks).length -> K.α := fun _ b => if b = p1 then y ⟨0, Nat.zero_lt_one⟩ p0 else K.zero
        have hx : InProjComp (nakayamaAlg K ks) 1 (fun _ => a ⟨1, Nat.succ_lt_succ hd⟩) k x := by
          intro u b hne
          change (if b = p1 then y ⟨0, Nat.zero_lt_one⟩ p0 else K.zero) ≠ K.zero at hne
          have hbp : b = p1 := by
            by_cases h : b = p1
            · exact h
            · exfalso; apply hne; rw [if_neg h]
          rw [hbp]; have hp1 := nakFind_spec ks _ _ hk1
          exact ⟨congrArg Prod.fst hp1, congrArg Prod.snd hp1⟩
        refine ⟨x, hx, ?_⟩
        funext v d0
        rw [happly ⟨0, hd⟩ k x hx v d0]
        have hv0 : v = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
        subst hv0
        by_cases hd_eq : d0 = p0
        · subst hd_eq
          have hp0 := nakFind_spec ks i k hk0
          have hc : ((nakList ks)[p0.val]'p0.isLt).1 = a ⟨0, Nat.lt_succ_of_lt hd⟩ ∧
                    ((nakList ks)[p0.val]'p0.isLt).2 = k ∧
                    (a ⟨1, Nat.succ_lt_succ hd⟩).val ≤ k.val := by
            rw [hp0]; exact ⟨ha0.symm, rfl, by omega⟩
          rw [dif_pos hc]
          dsimp only [x]
          rw [if_pos rfl]
        · have hcond_neg : ¬ (((nakList ks)[d0.val]'d0.isLt).1 = a ⟨0, Nat.lt_succ_of_lt hd⟩ ∧
                              ((nakList ks)[d0.val]'d0.isLt).2 = k ∧
                              (a ⟨1, Nat.succ_lt_succ hd⟩).val ≤ k.val) := by
            intro hc; apply hd_eq
            apply nakList_getElem_inj ks
            rw [nakFind_spec ks i k hk0]
            exact Prod.ext (hc.1.trans ha0) hc.2.1
          rw [dif_neg hcond_neg]
          let _ : DecidableEq K.α := K.decEq
          by_cases hyz : y ⟨0, Nat.zero_lt_one⟩ d0 = K.zero
          · exact hyz.symm
          · exfalso; apply hd_eq
            have hgr := hy ⟨0, Nat.zero_lt_one⟩ d0 hyz
            apply nakList_getElem_inj ks
            rw [nakFind_spec ks i k hk0]
            exact Prod.ext (hgr.1.trans ha0) hgr.2
      · refine ⟨fun _ _ => K.zero, fun _ _ h => absurd rfl h, ?_⟩
        funext v d0
        rw [happly ⟨0, hd⟩ k (fun _ _ => K.zero) (fun _ _ h => absurd rfl h) v d0]
        have hzero : ∀ b, y v b = K.zero := by
          intro b
          let _ : DecidableEq K.α := K.decEq
          by_cases hyz : y v b = K.zero
          · exact hyz
          · exfalso
            have hgr := hy v b hyz
            rw [ha0] at hgr
            dsimp only [A, nakayamaAlg] at hgr
            have hv := nakElem_valid ks b
            rw [hgr.1, hgr.2] at hv
            by_cases hki : k = i
            · have hb_id : b = (nakayamaAlg K ks).idemp i := by
                apply nakList_getElem_inj ks
                dsimp only [nakayamaAlg]
                rw [nakFind_spec ks i i _]
                exact Prod.ext hgr.1 (hgr.2.trans hki)
              rw [hb_id] at hyz; exact hyz (hy0 v)
            · apply hk; exact ⟨by have := Fin.val_ne_of_ne hki; omega, hv.2⟩
        rw [hzero d0]
        by_cases hc : ((nakList ks)[d0.val]'d0.isLt).1 = a ⟨0, Nat.lt_succ_of_lt hd⟩ ∧
                      ((nakList ks)[d0.val]'d0.isLt).2 = k ∧
                      (a ⟨1, Nat.succ_lt_succ hd⟩).val ≤ k.val
        · rw [dif_pos hc]
        · rw [dif_neg hc]
    complex := fun r hr k x hx => by
      have hx1 : InProjComp (nakayamaAlg K ks) 1 (fun _ => a ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩) k
          (applyProjMap (nakayamaAlg K ks) (diff ⟨r.val + 1, hr⟩) x) := by
        intro u b hne
        rw [happly ⟨r.val + 1, hr⟩ k x hx u b] at hne
        by_cases hc : ((nakList ks)[b.val]'b.isLt).1 = a ⟨r.val + 1, Nat.lt_succ_of_lt hr⟩ ∧
                      ((nakList ks)[b.val]'b.isLt).2 = k ∧
                      (a ⟨r.val + 2, Nat.succ_lt_succ hr⟩).val ≤ k.val
        · exact ⟨hc.1, hc.2.1⟩
        · exfalso; apply hne; rw [dif_neg hc]
      funext v d0
      rw [happly r k _ hx1 v d0]
      by_cases hc1 : ((nakList ks)[d0.val]'d0.isLt).1 = a ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ ∧
                     ((nakList ks)[d0.val]'d0.isLt).2 = k ∧
                     (a ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩).val ≤ k.val
      · rw [dif_pos hc1]
        rw [happly ⟨r.val + 1, hr⟩ k x hx ⟨0, Nat.zero_lt_one⟩ _]
        apply dif_neg; intro hc2
        have hv := nakElem_valid ks d0
        rw [hc1.1, hc1.2.1] at hv
        have ha2 : (a ⟨r.val + 2, Nat.succ_lt_succ hr⟩).val =
            (a ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩).val + ks.c (a ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩) :=
          (ha_succ ⟨r.val + 1, hr⟩).trans (hx_succ r)
        have h22 : (a ⟨r.val + 2, Nat.succ_lt_succ hr⟩).val ≤ k.val := hc2.2.2
        omega
      · rw [dif_neg hc1]
    exact_mid := fun r hr k y hy hy0 => by
      have ha2 : (a ⟨r.val + 2, Nat.succ_lt_succ hr⟩).val =
          (a ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩).val + ks.c (a ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩) :=
        (ha_succ ⟨r.val + 1, hr⟩).trans (hx_succ r)
      by_cases hk : (a ⟨r.val + 2, Nat.succ_lt_succ hr⟩).val ≤ k.val ∧
                    k.val < (a ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩).val + ks.c (a ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩)
      · have hk1 : (a ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩).val ≤ k.val ∧
                   k.val < (a ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩).val + ks.c (a ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩) :=
          ⟨by have hlt := (ha_lt_next ⟨r.val + 1, hr⟩).1; dsimp only [a] at hlt hk ⊢; change (nakState ks i (r.val + 1)).1 < (nakState ks i (r.val + 2)).1 at hlt; omega, hk.2⟩
        have hk2 : (a ⟨r.val + 2, Nat.succ_lt_succ hr⟩).val ≤ k.val ∧
                   k.val < (a ⟨r.val + 2, Nat.succ_lt_succ hr⟩).val + ks.c (a ⟨r.val + 2, Nat.succ_lt_succ hr⟩) := by
          have hmono := kupisch_end_mono ks (a ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩)
            (a ⟨r.val + 2, Nat.succ_lt_succ hr⟩) (Nat.le_of_lt (ha_lt_next ⟨r.val + 1, hr⟩).1)
          exact ⟨hk.1, by omega⟩
        let p1 := nakFind ks (a ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩) k hk1
        let p2 := nakFind ks (a ⟨r.val + 2, Nat.succ_lt_succ hr⟩) k hk2
        let x : Fin 1 -> Fin (nakList ks).length -> K.α := fun _ b => if b = p2 then y ⟨0, Nat.zero_lt_one⟩ p1 else K.zero
        have hx : InProjComp (nakayamaAlg K ks) 1 (fun _ => a ⟨r.val + 2, Nat.succ_lt_succ hr⟩) k x := by
          intro u b hne; change (if b = p2 then y ⟨0, Nat.zero_lt_one⟩ p1 else K.zero) ≠ K.zero at hne
          have hbp : b = p2 := by
            by_cases h : b = p2
            · exact h
            · exfalso; apply hne; rw [if_neg h]
          rw [hbp]; have hp2 := nakFind_spec ks _ _ hk2
          exact ⟨congrArg Prod.fst hp2, congrArg Prod.snd hp2⟩
        refine ⟨x, hx, ?_⟩
        funext v d0
        rw [happly ⟨r.val + 1, hr⟩ k x hx v d0]
        have hv0 : v = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
        subst hv0
        by_cases hd_eq : d0 = p1
        · subst hd_eq
          have hp1 := nakFind_spec ks _ _ hk1
          have hc : ((nakList ks)[p1.val]'p1.isLt).1 = a ⟨r.val + 1, Nat.lt_succ_of_lt hr⟩ ∧
                    ((nakList ks)[p1.val]'p1.isLt).2 = k ∧
                    (a ⟨r.val + 2, Nat.succ_lt_succ hr⟩).val ≤ k.val := by
            rw [hp1]; exact ⟨rfl, rfl, hk.1⟩
          rw [dif_pos hc]; dsimp only [x]; rw [if_pos rfl]
        · have hneg : ¬ (((nakList ks)[d0.val]'d0.isLt).1 = a ⟨r.val + 1, Nat.lt_succ_of_lt hr⟩ ∧
                         ((nakList ks)[d0.val]'d0.isLt).2 = k ∧
                         (a ⟨r.val + 2, Nat.succ_lt_succ hr⟩).val ≤ k.val) := by
            intro hc; apply hd_eq
            apply nakList_getElem_inj ks
            rw [nakFind_spec ks _ _ hk1]
            exact Prod.ext hc.1 hc.2.1
          rw [dif_neg hneg]
          let _ : DecidableEq K.α := K.decEq
          by_cases hyz : y ⟨0, Nat.zero_lt_one⟩ d0 = K.zero
          · exact hyz.symm
          · exfalso; apply hd_eq
            have hgr := hy ⟨0, Nat.zero_lt_one⟩ d0 hyz
            apply nakList_getElem_inj ks
            rw [nakFind_spec ks _ _ hk1]
            exact Prod.ext hgr.1 hgr.2
      · refine ⟨fun _ _ => K.zero, fun _ _ h => absurd rfl h, ?_⟩
        funext v d0
        rw [happly ⟨r.val + 1, hr⟩ k (fun _ _ => K.zero) (fun _ _ h => absurd rfl h) v d0]
        have hzero : ∀ b, y v b = K.zero := by
          intro b
          let _ : DecidableEq K.α := K.decEq
          by_cases hyz : y v b = K.zero
          · exact hyz
          · exfalso
            have hgr := hy v b hyz
            dsimp only [A, nakayamaAlg] at hgr
            have hv := nakElem_valid ks b
            rw [hgr.1, hgr.2] at hv
            have hk0 : (a ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩).val ≤ k.val ∧
                       k.val < (a ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩).val + ks.c (a ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩) := by
              have hlt1 := (ha_lt_next r).1
              omega
            let p0 := nakFind ks (a ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩) k hk0
            have hval := congrFun (congrFun hy0 ⟨0, Nat.zero_lt_one⟩) p0
            rw [happly r k y hy ⟨0, Nat.zero_lt_one⟩ p0] at hval
            have hp0 := nakFind_spec ks _ _ hk0
            have hc : ((nakList ks)[p0.val]'p0.isLt).1 = a ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ ∧
                      ((nakList ks)[p0.val]'p0.isLt).2 = k ∧
                      (a ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩).val ≤ k.val := by
              rw [hp0]; exact ⟨rfl, rfl, hv.1⟩
            rw [dif_pos hc] at hval
            have hv0 : v = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
            have hbp : b = nakFind ks (a ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩) k hv := by
              apply nakList_getElem_inj ks
              rw [nakFind_spec ks _ _ _]
              exact Prod.ext hgr.1 hgr.2
            rw [hv0, hbp] at hyz
            exact hyz hval
        rw [hzero d0]
        by_cases hc : ((nakList ks)[d0.val]'d0.isLt).1 = a ⟨r.val + 1, Nat.lt_succ_of_lt hr⟩ ∧
                      ((nakList ks)[d0.val]'d0.isLt).2 = k ∧
                      (a ⟨r.val + 2, Nat.succ_lt_succ hr⟩).val ≤ k.val
        · rw [dif_pos hc]
        · rw [dif_neg hc]
    exact_top := fun r htop k x hx hx0 u b => by
      let _ : DecidableEq K.α := K.decEq
      by_cases hxz : x u b = K.zero
      · exact hxz
      · exfalso
        have hgr := hx u b hxz
        dsimp only [A, nakayamaAlg] at hgr
        have hv := nakElem_valid ks b
        rw [hgr.1, hgr.2] at hv
        rcases hstop with ⟨hdlt, hdeq⟩
        have hxd : (nakState ks i d).2 =
            (a ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩).val + ks.c (a ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩) := by
          have := hx_succ r; rw [htop] at this; exact this
        have had_eq : (⟨(nakState ks i d).1, hdlt⟩ : Fin m) = a ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩ :=
          Fin.ext (by dsimp only [a]; rw [htop])
        have hke : k.val < (a ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩).val + ks.c (a ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩) := by
          rw [had_eq] at hdeq
          have : (a ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩).val + ks.c (a ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩) =
                 (a ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩).val + ks.c (a ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩) := by
            have hde := hdeq.symm.trans hxd
            have h1eq : (nakState ks i (nakFindLen ks i 0 m)).1 = (a ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩).val := by
              dsimp only [a]; rw [htop]
            omega
          omega
        have hk0 : (a ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩).val ≤ k.val ∧
                   k.val < (a ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩).val + ks.c (a ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩) :=
          ⟨by have := (ha_lt_next r).1; omega, hke⟩
        let p0 := nakFind ks (a ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩) k hk0
        have hval := congrFun (congrFun hx0 ⟨0, Nat.zero_lt_one⟩) p0
        rw [happly r k x hx ⟨0, Nat.zero_lt_one⟩ p0] at hval
        have hp0 := nakFind_spec ks _ _ hk0
        have hc : ((nakList ks)[p0.val]'p0.isLt).1 = a ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ ∧
                  ((nakList ks)[p0.val]'p0.isLt).2 = k ∧
                  (a ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩).val ≤ k.val := by
          rw [hp0]; exact ⟨rfl, rfl, hv.1⟩
        rw [dif_pos hc] at hval
        have hu0 : u = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
        have hbp : b = nakFind ks (a ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩) k hv := by
          apply nakList_getElem_inj ks
          rw [nakFind_spec ks _ _ _]
          exact Prod.ext hgr.1 hgr.2
        rw [hu0, hbp] at hxz
        exact hxz hval
  }
  refine ⟨d, R, fun _ => rfl, ?_⟩
  intro r1 r2 _ _ heq
  have heq' : a r1 = a r2 := heq
  by_cases h1 : r1.val < r2.val
  · exfalso; have := ha_strict r1 r2 h1; rw [heq'] at this; omega
  · by_cases h2 : r2.val < r1.val
    · exfalso; have := ha_strict r2 r1 h2; rw [heq'] at this; omega
    · exact Fin.ext (by omega)

-- Maximum of a Nat-valued function on nonempty Fin m
private theorem fin_exists_max {m : Nat} (hm : 0 < m) (f : Fin m -> Nat) :
    ∃ g : Nat, (∀ i : Fin m, f i ≤ g) ∧ (∃ i : Fin m, f i = g) := by
  induction m with
  | zero => exact False.elim (Nat.lt_irrefl 0 hm)
  | succ m ih =>
    cases m with
    | zero =>
      refine ⟨f ⟨0, Nat.zero_lt_one⟩, ?_, ⟨⟨0, Nat.zero_lt_one⟩, rfl⟩⟩
      intro i; have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
      rw [hi]; exact Nat.le_refl _
    | succ m =>
      rcases ih (Nat.zero_lt_succ m) (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) with
        ⟨g0, hle0, ⟨i0, hi0⟩⟩
      let last : Fin (m + 2) := ⟨m + 1, Nat.lt_succ_self _⟩
      by_cases hcmp : g0 ≤ f last
      · refine ⟨f last, ?_, ⟨last, rfl⟩⟩
        intro i
        by_cases hlt : i.val < m + 1
        · have hle := hle0 ⟨i.val, hlt⟩; dsimp only at hle; have hi : (⟨i.val, Nat.lt_succ_of_lt hlt⟩ : Fin (m + 2)) = i := Fin.ext rfl; rw [hi] at hle; omega
        · have hi : i = last := Fin.ext (by dsimp only [last]; omega)
          rw [hi]; exact Nat.le_refl _
      · refine ⟨g0, ?_, ⟨⟨i0.val, Nat.lt_succ_of_lt i0.isLt⟩, hi0⟩⟩
        intro i
        by_cases hlt : i.val < m + 1
        · exact hle0 ⟨i.val, hlt⟩
        · have hi : i = last := Fin.ext (by dsimp only [last]; omega)
          rw [hi]; omega

private theorem part2_proof :
    ∀ (K : FieldData) (m : Nat) (_hm : 0 < m) (ks : KupischSeries m),
      ∃ (A : BasicAlg K m) (Cinv : Fin m -> Fin m -> Int) (g : Nat),
        IsConnected A ∧
        cartan A = nakayamaCartan ks ∧
        IsIntMatInv m (cartan A) Cinv ∧
        (∀ i : Fin m, ∃ R : MinProjRes A i (colSupport m Cinv i - 1), IsThinDisjoint R) ∧
        HasGlobalDim A g ∧
        (∀ i : Fin m, colSupport m Cinv i - 1 ≤ g) ∧
        (∃ i : Fin m, colSupport m Cinv i - 1 = g) := by
  intro K m hm ks
  let A := nakayamaAlg K ks
  have hconn : IsConnected A := nakayamaAlg_connected K ks
  have hcart : cartan A = nakayamaCartan ks := nakayamaAlg_cartan K ks
  have hdiag : ∀ i : Fin m, cartan A i i = 1 := by
    intro i; rw [hcart]; dsimp only [nakayamaCartan]
    rw [if_pos ⟨Nat.le_refl _, by have := ks.pos i; omega⟩]
  have hlower : ∀ j i : Fin m, j.val < i.val -> cartan A j i = 0 := by
    intro j i hlt; rw [hcart]; dsimp only [nakayamaCartan]
    rw [if_neg (fun h => by omega)]
  rcases exists_lowerUnitri_inv (cartan A) hdiag hlower with ⟨Cinv, hinv⟩
  have hres : ∀ i : Fin m, ∃ R : MinProjRes A i (colSupport m Cinv i - 1), IsThinDisjoint R := by
    intro i
    rcases exists_nakayama_res K ks i with ⟨d, R, hthin⟩
    have hp1 := (part1_proof K m A Cinv hinv i d R).2.1 hthin
    have hdeq : d = colSupport m Cinv i - 1 := by omega
    subst hdeq
    exact ⟨R, hthin⟩
  rcases fin_exists_max hm (fun i => colSupport m Cinv i - 1) with ⟨g, hgle, ⟨ig, hig⟩⟩
  refine ⟨A, Cinv, g, hconn, hcart, hinv, hres, ?_, hgle, ⟨ig, hig⟩⟩
  constructor
  · intro i
    rcases hres i with ⟨R, _⟩
    exact ⟨colSupport m Cinv i - 1, hgle i, ⟨R⟩⟩
  · rcases hres ig with ⟨R, _⟩
    rw [hig] at R
    exact ⟨ig, ⟨R⟩⟩


/-! ## Section 5: Parts 3 & 4 (Impossibility, Separation, Non-trivial Witness) and Main Theorem -/

-- General construction of a rad^2 = 0 path algebra on m vertices and n arrows (no loops)
private abbrev rad2QuiverAlg (K : FieldData) (m n : Nat)
    (eSrc eTgt : Fin n -> Fin m) (_hnoLoop : ∀ e : Fin n, eSrc e ≠ eTgt e) : BasicAlg K m where
  dim := m + n
  src b := if h : b.val < m then ⟨b.val, h⟩ else eSrc ⟨b.val - m, by omega⟩
  tgt b := if h : b.val < m then ⟨b.val, h⟩ else eTgt ⟨b.val - m, by omega⟩
  idemp i := ⟨i.val, by omega⟩
  mul a b c :=
    if h1 : a.val < m then
      if (if h : b.val < m then (⟨b.val, h⟩ : Fin m) else eTgt ⟨b.val - m, by omega⟩) = ⟨a.val, h1⟩ ∧ b = c
      then K.one else K.zero
    else if h2 : b.val < m then
      if eSrc ⟨a.val - m, by omega⟩ = ⟨b.val, h2⟩ ∧ a = c
      then K.one else K.zero
    else K.zero
  idemp_src i := by dsimp only; rw [dif_pos i.isLt]
  idemp_tgt i := by dsimp only; rw [dif_pos i.isLt]
  idemp_inj i j h := Fin.ext (by have hv := congrArg Fin.val h; exact hv)
  mul_grading a b c hne := by
    by_cases h1 : a.val < m
    · rw [dif_pos h1] at hne
      by_cases hc : (if h : b.val < m then (⟨b.val, h⟩ : Fin m) else eTgt ⟨b.val - m, by omega⟩) = ⟨a.val, h1⟩ ∧ b = c
      · rcases hc with ⟨htb, hbc⟩
        subst hbc
        refine ⟨?_, rfl, ?_⟩
        · rw [dif_pos h1]; exact htb.symm
        · rw [dif_pos h1]; exact htb
      · exfalso; apply hne; rw [if_neg hc]
    · rw [dif_neg h1] at hne
      by_cases h2 : b.val < m
      · rw [dif_pos h2] at hne
        by_cases hc : eSrc ⟨a.val - m, by omega⟩ = ⟨b.val, h2⟩ ∧ a = c
        · rcases hc with ⟨hsa, hac⟩
          subst hac
          refine ⟨?_, ?_, rfl⟩
          · rw [dif_neg h1, dif_pos h2]; exact hsa
          · rw [dif_neg h1, dif_pos h2]; exact hsa
        · exfalso; apply hne; rw [if_neg hc]
      · exfalso; apply hne; rw [dif_neg h2]
  mul_assoc a b c e := by
    let srcOf : Fin (m + n) -> Fin m := fun x => if h : x.val < m then ⟨x.val, h⟩ else eSrc ⟨x.val - m, by omega⟩
    let tgtOf : Fin (m + n) -> Fin m := fun x => if h : x.val < m then ⟨x.val, h⟩ else eTgt ⟨x.val - m, by omega⟩
    let mulOf : Fin (m + n) -> Fin (m + n) -> Fin (m + n) -> K.α := fun x y z =>
      if h1 : x.val < m then
        if tgtOf y = ⟨x.val, h1⟩ ∧ y = z then K.one else K.zero
      else if h2 : y.val < m then
        if eSrc ⟨x.val - m, by omega⟩ = ⟨y.val, h2⟩ ∧ x = z then K.one else K.zero
      else K.zero
    change fSum K (m + n) (fun u => K.mul (mulOf a b u) (mulOf u c e)) =
           fSum K (m + n) (fun v => K.mul (mulOf a v e) (mulOf b c v))
    by_cases ha : a.val < m
    · -- a is idempotent
      have hL : fSum K (m + n) (fun u => K.mul (mulOf a b u) (mulOf u c e)) =
                if tgtOf b = ⟨a.val, ha⟩ then mulOf b c e else K.zero := by
        by_cases htb : tgtOf b = ⟨a.val, ha⟩
        · rw [if_pos htb, fSum_eq_single K b]
          · dsimp only [mulOf]; rw [dif_pos ha, if_pos ⟨htb, rfl⟩, K.one_mul]
          · intro u hne; dsimp only [mulOf]; rw [dif_pos ha, if_neg (fun h => hne h.2.symm), zero_mul]
        · rw [if_neg htb]; apply fSum_eq_zero_of_all; intro u
          dsimp only [mulOf]; rw [dif_pos ha, if_neg (fun h => htb h.1), zero_mul]
      have hR : fSum K (m + n) (fun v => K.mul (mulOf a v e) (mulOf b c v)) =
                if tgtOf e = ⟨a.val, ha⟩ then mulOf b c e else K.zero := by
        by_cases hte : tgtOf e = ⟨a.val, ha⟩
        · rw [if_pos hte, fSum_eq_single K e]
          · dsimp only [mulOf]; rw [dif_pos ha, if_pos ⟨hte, rfl⟩, K.one_mul]
          · intro v hne; dsimp only [mulOf]; rw [dif_pos ha, if_neg (fun h => hne h.2), zero_mul]
        · rw [if_neg hte]; apply fSum_eq_zero_of_all; intro v
          dsimp only [mulOf]; rw [dif_pos ha, if_neg (fun h => hte (by rw [← h.2]; exact h.1)), zero_mul]
      rw [hL, hR]
      by_cases htb : tgtOf b = ⟨a.val, ha⟩ <;> by_cases hte : tgtOf e = ⟨a.val, ha⟩
      · rw [if_pos htb, if_pos hte]
      · rw [if_pos htb, if_neg hte]
        dsimp only [mulOf]
        by_cases hb : b.val < m
        · rw [dif_pos hb]; apply if_neg; intro hc; apply hte
          rw [← hc.2, hc.1]; dsimp only [tgtOf] at htb; rw [dif_pos hb] at htb; exact htb
        · rw [dif_neg hb]
          by_cases hc : c.val < m
          · rw [dif_pos hc]; apply if_neg; intro h; apply hte; rw [← h.2]; exact htb
          · rw [dif_neg hc]
      · rw [if_neg htb, if_pos hte]; apply Eq.symm
        dsimp only [mulOf]
        by_cases hb : b.val < m
        · rw [dif_pos hb]; apply if_neg; intro hc; apply htb
          dsimp only [tgtOf]; rw [dif_pos hb]; rw [← hc.2] at hte; exact hc.1.symm.trans hte
        · rw [dif_neg hb]
          by_cases hc : c.val < m
          · rw [dif_pos hc]; apply if_neg; intro h; apply htb; rw [h.2]; exact hte
          · rw [dif_neg hc]
      · rw [if_neg htb, if_neg hte]
    · -- a is arrow
      by_cases hb : b.val < m
      · -- a arrow, b idemp
        have hL : fSum K (m + n) (fun u => K.mul (mulOf a b u) (mulOf u c e)) =
                  if eSrc ⟨a.val - m, by omega⟩ = ⟨b.val, hb⟩ then mulOf a c e else K.zero := by
          by_cases hsb : eSrc ⟨a.val - m, by omega⟩ = ⟨b.val, hb⟩
          · rw [if_pos hsb, fSum_eq_single K a]
            · dsimp only [mulOf]; rw [dif_neg ha, dif_pos hb, if_pos ⟨hsb, rfl⟩, K.one_mul]
            · intro u hne; dsimp only [mulOf]; rw [dif_neg ha, dif_pos hb, if_neg (fun h => hne h.2.symm), zero_mul]
          · rw [if_neg hsb]; apply fSum_eq_zero_of_all; intro u
            dsimp only [mulOf]; rw [dif_neg ha, dif_pos hb, if_neg (fun h => hsb h.1), zero_mul]
        have hR : fSum K (m + n) (fun v => K.mul (mulOf a v e) (mulOf b c v)) =
                  if tgtOf c = ⟨b.val, hb⟩ then mulOf a c e else K.zero := by
          by_cases htc : tgtOf c = ⟨b.val, hb⟩
          · rw [if_pos htc, fSum_eq_single K c]
            · dsimp only [mulOf]; rw [dif_pos hb, if_pos ⟨htc, rfl⟩, mul_one]
            · intro v hne; dsimp only [mulOf]; rw [dif_pos hb, if_neg (fun h => hne h.2.symm), mul_zero]
          · rw [if_neg htc]; apply fSum_eq_zero_of_all; intro v
            dsimp only [mulOf]; rw [dif_pos hb, if_neg (fun h => htc h.1), mul_zero]
        rw [hL, hR]
        by_cases hsb : eSrc ⟨a.val - m, by omega⟩ = ⟨b.val, hb⟩ <;> by_cases htc : tgtOf c = ⟨b.val, hb⟩
        · rw [if_pos hsb, if_pos htc]
        · rw [if_pos hsb, if_neg htc]
          dsimp only [mulOf]; rw [dif_neg ha]
          by_cases hc : c.val < m
          · rw [dif_pos hc]; apply if_neg; intro h; apply htc
            dsimp only [tgtOf]; rw [dif_pos hc]; exact h.1.symm.trans hsb
          · rw [dif_neg hc]
        · rw [if_neg hsb, if_pos htc]; apply Eq.symm
          dsimp only [mulOf]; rw [dif_neg ha]
          by_cases hc : c.val < m
          · rw [dif_pos hc]; apply if_neg; intro h; apply hsb
            dsimp only [tgtOf] at htc; rw [dif_pos hc] at htc; exact h.1.trans htc
          · rw [dif_neg hc]
        · rw [if_neg hsb, if_neg htc]
      · -- a arrow, b arrow => both sides 0
        have hL : fSum K (m + n) (fun u => K.mul (mulOf a b u) (mulOf u c e)) = K.zero := by
          apply fSum_eq_zero_of_all; intro u
          dsimp only [mulOf]; rw [dif_neg ha, dif_neg hb, zero_mul]
        have hR : fSum K (m + n) (fun v => K.mul (mulOf a v e) (mulOf b c v)) = K.zero := by
          apply fSum_eq_zero_of_all; intro v
          by_cases hc : c.val < m
          · by_cases hv : v.val < m
            · dsimp only [mulOf]; rw [dif_neg hb, dif_pos hc, if_neg (fun h => by have := congrArg Fin.val h.2; omega), mul_zero]
            · dsimp only [mulOf]; rw [dif_neg ha, dif_neg hv, zero_mul]
          · dsimp only [mulOf]; rw [dif_neg hb, dif_neg hc, mul_zero]
        exact hL.trans hR.symm
  mul_idemp_left i b c := by
    have hi : (⟨i.val, by omega⟩ : Fin (m + n)).val < m := i.isLt
    dsimp only
    rw [dif_pos hi]
  mul_idemp_right a j c := by
    have hj : (⟨j.val, by omega⟩ : Fin (m + n)).val < m := j.isLt
    dsimp only
    by_cases ha : a.val < m
    · simp only [dif_pos ha, dif_pos hj]
      by_cases h : (⟨a.val, ha⟩ : Fin m) = j ∧ a = c
      · rcases h with ⟨h1, h2⟩
        subst h2
        have hjc : (⟨j.val, by omega⟩ : Fin (m + n)) = a :=
          Fin.ext (by have hv := congrArg Fin.val h1; exact hv.symm)
        rw [if_pos ⟨h1.symm, hjc⟩, if_pos ⟨h1, rfl⟩]
      · rw [if_neg h]; apply if_neg; intro hc; apply h
        refine ⟨hc.1.symm, ?_⟩
        rw [← hc.2]; exact Fin.ext (by have hv := congrArg Fin.val hc.1; exact hv.symm)
    · simp only [dif_neg ha, dif_pos hj]
  rad_ideal a b k hrad := by
    by_cases ha : a.val < m
    · rw [dif_pos ha]
      rcases hrad with ha' | hb'
      · exfalso; apply ha'; apply Fin.ext; dsimp only; rw [dif_pos ha]
      · apply if_neg; intro hc; apply hb'
        have hbk : b = ⟨k.val, by omega⟩ := hc.2
        rw [hbk]
        apply Fin.ext; dsimp only; rw [dif_pos k.isLt]
    · rw [dif_neg ha]
      by_cases hb : b.val < m
      · rw [dif_pos hb]
        apply if_neg; intro hc
        have := congrArg Fin.val hc.2; dsimp only at this; omega
      · rw [dif_neg hb]

-- Helper: Cartan matrix uniqueness of inverse
private theorem intMatInv_unique {m : Nat} {C B1 B2 : Fin m -> Fin m -> Int}
    (h1 : IsIntMatInv m C B1) (h2 : IsIntMatInv m C B2) : B1 = B2 := by
  have h : zMatMul m B1 (zMatMul m C B2) = zMatMul m (zMatMul m B1 C) B2 := (zMatMul_assoc B1 C B2).symm
  rw [h2.1, h1.2, zMatMul_delta_right, zMatMul_delta_left] at h
  exact h

-- Helper: trivial length-0 resolution for a simple projective S_i (no outgoing arrows from i)
private def simpleProjRes {K : FieldData} {m : Nat} (A : BasicAlg K m) (i : Fin m)
    (hsimple : ∀ b : Fin A.dim, A.src b = i -> b = A.idemp i) : MinProjRes A i 0 where
  rk _ := 1
  idx _ _ := i
  rk_zero := rfl
  idx_zero _ := rfl
  rk_top_pos := Nat.zero_lt_one
  diff r := Fin.elim0 r
  diff_grading r := Fin.elim0 r
  diff_minimal r := Fin.elim0 r
  exact_zero_0 _ _ y hy hy0 u b := by
    let _ : DecidableEq K.α := K.decEq
    by_cases h : y u b = K.zero
    · exact h
    · exfalso
      have hgr := hy u b h
      have hbi := hsimple b hgr.1
      rw [hbi] at h
      exact h (hy0 u)
  exact_zero_succ hd := False.elim (Nat.lt_irrefl 0 hd)
  complex r := Fin.elim0 r
  exact_mid r := Fin.elim0 r
  exact_top r := Fin.elim0 r

-- Specific Kupisch series for A_3: c = (3, 2, 1)
private theorem rad2QuiverAlg_cartan (K : FieldData) (m n : Nat)
    (eSrc eTgt : Fin n -> Fin m) (_hnoLoop : ∀ e : Fin n, eSrc e ≠ eTgt e) (j i : Fin m) :
    cartan (rad2QuiverAlg K m n eSrc eTgt _hnoLoop) j i =
      Int.ofNat (natCount (m + n) (fun b =>
        decide ((if h : b.val < m then ⟨b.val, h⟩ else eSrc ⟨b.val - m, by omega⟩) = i ∧
                (if h : b.val < m then ⟨b.val, h⟩ else eTgt ⟨b.val - m, by omega⟩) = j))) := rfl

private theorem fin1_eq_zero (v : Fin 1) : v = ⟨0, Nat.zero_lt_one⟩ :=
  Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ v.isLt))

private def ks_A3 : KupischSeries 3 where
  c i := 3 - i.val
  pos i := by omega
  bound i := by omega
  admissible i hi := by dsimp only; omega
  connected i hi := by omega

-- Specific 3x3 algebra A_2 = K(0 -> 1 -> 2, 0 -> 2) / (beta * alpha)
private def a2Src : Fin 3 -> Fin 3
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨0, by decide⟩

private def a2Tgt : Fin 3 -> Fin 3
  | ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩ => ⟨2, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩

private abbrev algA2 (K : FieldData) : BasicAlg K 3 :=
  rad2QuiverAlg K 3 3 a2Src a2Tgt (fun e => by
    match e with
    | ⟨0, _⟩ => decide +revert
    | ⟨1, _⟩ => decide +revert
    | ⟨2, _⟩ => decide +revert)

-- Explicit 3x3 inverse of lower-triangular all-ones matrix
private def cinvA3 : Fin 3 -> Fin 3 -> Int
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => -1
  | ⟨1, _⟩, ⟨1, _⟩ => 1
  | ⟨2, _⟩, ⟨1, _⟩ => -1
  | ⟨2, _⟩, ⟨2, _⟩ => 1
  | _, _ => 0

private def algA2_res1 (K : FieldData) : MinProjRes (algA2 K) ⟨1, by decide⟩ 1 :=
-- Resolution of S_1: 0 -> P_2 --(beta=4)--> P_1 -> S_1 -> 0
{
  rk := fun _ => 1
  idx := fun r _ => match r with | ⟨0, _⟩ => ⟨1, by decide⟩ | ⟨1, _⟩ => ⟨2, by decide⟩
  rk_zero := rfl
  idx_zero := fun _ => rfl
  rk_top_pos := Nat.zero_lt_one
  diff := fun _ _ _ c => if c = ⟨4, (by decide : 4 < 6)⟩ then K.one else K.zero
  diff_grading := fun r _ _ c hne => by
    have hr0 : r = ⟨0, Nat.zero_lt_one⟩ := fin1_eq_zero r
    subst hr0
    have hc : c = ⟨4, (by decide : 4 < 6)⟩ := by
      by_cases h : c = ⟨4, (by decide : 4 < 6)⟩
      · exact h
      · exfalso; apply hne; rw [if_neg h]
    rw [hc]; exact ⟨rfl, rfl⟩
  diff_minimal := fun _ _ _ k => by
    match k with
    | ⟨0, _⟩ => exact if_neg (by intro h; have hval := congrArg Fin.val h; dsimp only [algA2, rad2QuiverAlg] at hval; omega)
    | ⟨1, _⟩ => exact if_neg (by intro h; have hval := congrArg Fin.val h; dsimp only [algA2, rad2QuiverAlg] at hval; omega)
    | ⟨2, _⟩ => exact if_neg (by intro h; have hval := congrArg Fin.val h; dsimp only [algA2, rad2QuiverAlg] at hval; omega)
  exact_zero_0 := fun h => False.elim (by omega)
  exact_zero_succ := fun _ k y hy hy0 => by
    match k with
    | ⟨0, _⟩ =>
      refine ⟨fun _ _ => K.zero, fun _ _ h => absurd rfl h, ?_⟩
      funext v d0; apply Eq.symm
      let _ : DecidableEq K.α := K.decEq
      by_cases h : y v d0 = K.zero
      · rw [h]; dsimp only [applyProjMap]; apply Eq.symm
        apply fSum_eq_zero_of_all; intro u
        apply fSum_eq_zero_of_all; intro b
        apply fSum_eq_zero_of_all; intro c
        rw [zero_mul, zero_mul]
      · exfalso; have hgr := hy v d0 h
        match d0 with
        | ⟨0, _⟩ => exact False.elim (by have hval := congrArg Fin.val hgr.1; cases hval)
        | ⟨1, _⟩ => exact False.elim (by have hval := congrArg Fin.val hgr.2; cases hval)
        | ⟨2, _⟩ => exact False.elim (by have hval := congrArg Fin.val hgr.1; cases hval)
        | ⟨3, _⟩ => exact False.elim (by have hval := congrArg Fin.val hgr.1; cases hval)
        | ⟨4, _⟩ => exact False.elim (by have hval := congrArg Fin.val hgr.2; cases hval)
        | ⟨5, _⟩ => exact False.elim (by have hval := congrArg Fin.val hgr.1; cases hval)
    | ⟨1, _⟩ =>
      refine ⟨fun _ _ => K.zero, fun _ _ h => absurd rfl h, ?_⟩
      funext v d0; apply Eq.symm
      let _ : DecidableEq K.α := K.decEq
      by_cases h : y v d0 = K.zero
      · rw [h]; dsimp only [applyProjMap]; apply Eq.symm
        apply fSum_eq_zero_of_all; intro u
        apply fSum_eq_zero_of_all; intro b
        apply fSum_eq_zero_of_all; intro c
        rw [zero_mul, zero_mul]
      · exfalso; have hgr := hy v d0 h
        match d0 with
        | ⟨0, _⟩ => exact False.elim (by have hval := congrArg Fin.val hgr.1; cases hval)
        | ⟨1, _⟩ => exact h (hy0 v)
        | ⟨2, _⟩ => exact False.elim (by have hval := congrArg Fin.val hgr.1; cases hval)
        | ⟨3, _⟩ => exact False.elim (by have hval := congrArg Fin.val hgr.1; cases hval)
        | ⟨4, _⟩ => exact False.elim (by have hval := congrArg Fin.val hgr.2; cases hval)
        | ⟨5, _⟩ => exact False.elim (by have hval := congrArg Fin.val hgr.1; cases hval)
    | ⟨2, _⟩ =>
      let x : Fin 1 -> Fin 6 -> K.α := fun _ b => if b = ⟨2, (by decide : 2 < 6)⟩ then y ⟨0, Nat.zero_lt_one⟩ ⟨4, (by decide : 4 < 6)⟩ else K.zero
      refine ⟨x, fun _ b hne => ?_, ?_⟩
      · have hb : b = ⟨2, (by decide : 2 < 6)⟩ := by
          by_cases h : b = ⟨2, (by decide : 2 < 6)⟩
          · exact h
          · exfalso; apply hne; dsimp only [x]; rw [if_neg h]
        rw [hb]; exact ⟨rfl, rfl⟩
      · funext v d0
        have hv0 : v = ⟨0, Nat.zero_lt_one⟩ := fin1_eq_zero v
        subst hv0
        dsimp only [applyProjMap, x]
        rw [fSum, fSum, K.zero_add]
        have hstep : fSum K 6 (fun b => fSum K 6 (fun c =>
            K.mul (K.mul (if b = ⟨2, (by decide : 2 < 6)⟩ then y ⟨0, Nat.zero_lt_one⟩ ⟨4, (by decide : 4 < 6)⟩ else K.zero)
                         (if c = ⟨4, (by decide : 4 < 6)⟩ then K.one else K.zero))
                  ((algA2 K).mul b c d0))) =
            K.mul (y ⟨0, Nat.zero_lt_one⟩ ⟨4, (by decide : 4 < 6)⟩) ((algA2 K).mul ⟨2, (by decide : 2 < 6)⟩ ⟨4, (by decide : 4 < 6)⟩ d0) := by
          rw [fSum_eq_single K ⟨2, (by decide : 2 < 6)⟩]
          · rw [if_pos rfl, fSum_eq_single K ⟨4, (by decide : 4 < 6)⟩]
            · rw [if_pos rfl, mul_one]
            · intro c hne; rw [if_neg hne, mul_zero, zero_mul]
          · intro b hne; apply fSum_eq_zero_of_all; intro c; rw [if_neg hne, zero_mul, zero_mul]
        rw [hstep]
        match d0 with
        | ⟨4, _⟩ => rw [show (algA2 K).mul _ _ _ = K.one from rfl, mul_one]
        | ⟨0, _⟩ =>
          rw [show (algA2 K).mul _ _ _ = K.zero from rfl, mul_zero]
          let _ : DecidableEq K.α := K.decEq
          by_cases h : y ⟨0, Nat.zero_lt_one⟩ ⟨0, (by decide : 0 < 6)⟩ = K.zero
          · exact h.symm
          · exfalso; exact False.elim (by have hval := congrArg Fin.val (hy _ _ h).1; cases hval)
        | ⟨1, _⟩ =>
          rw [show (algA2 K).mul _ _ _ = K.zero from rfl, mul_zero]
          let _ : DecidableEq K.α := K.decEq
          by_cases h : y ⟨0, Nat.zero_lt_one⟩ ⟨1, (by decide : 1 < 6)⟩ = K.zero
          · exact h.symm
          · exfalso; exact False.elim (by have hval := congrArg Fin.val (hy _ _ h).2; cases hval)
        | ⟨2, _⟩ =>
          rw [show (algA2 K).mul _ _ _ = K.zero from rfl, mul_zero]
          let _ : DecidableEq K.α := K.decEq
          by_cases h : y ⟨0, Nat.zero_lt_one⟩ ⟨2, (by decide : 2 < 6)⟩ = K.zero
          · exact h.symm
          · exfalso; exact False.elim (by have hval := congrArg Fin.val (hy _ _ h).1; cases hval)
        | ⟨3, _⟩ =>
          rw [show (algA2 K).mul _ _ _ = K.zero from rfl, mul_zero]
          let _ : DecidableEq K.α := K.decEq
          by_cases h : y ⟨0, Nat.zero_lt_one⟩ ⟨3, (by decide : 3 < 6)⟩ = K.zero
          · exact h.symm
          · exfalso; exact False.elim (by have hval := congrArg Fin.val (hy _ _ h).1; cases hval)
        | ⟨5, _⟩ =>
          rw [show (algA2 K).mul _ _ _ = K.zero from rfl, mul_zero]
          let _ : DecidableEq K.α := K.decEq
          by_cases h : y ⟨0, Nat.zero_lt_one⟩ ⟨5, (by decide : 5 < 6)⟩ = K.zero
          · exact h.symm
          · exfalso; exact False.elim (by have hval := congrArg Fin.val (hy _ _ h).1; cases hval)
  complex := fun r hr => False.elim (by omega)
  exact_mid := fun r hr => False.elim (by omega)
  exact_top := fun r _ k x hx hx0 u b => by
    have hr0 : r = ⟨0, Nat.zero_lt_one⟩ := fin1_eq_zero r
    subst hr0
    let _ : DecidableEq K.α := K.decEq
    by_cases h : x u b = K.zero
    · exact h
    · exfalso
      have hu0 : u = ⟨0, Nat.zero_lt_one⟩ := fin1_eq_zero u
      subst hu0
      have hgr := hx ⟨0, Nat.zero_lt_one⟩ b h
      have hb2 : b = ⟨2, (by decide : 2 < 6)⟩ := by
        match b with
        | ⟨2, _⟩ => rfl
        | ⟨0, _⟩ => exact False.elim (by have hval := congrArg Fin.val hgr.1; cases hval)
        | ⟨1, _⟩ => exact False.elim (by have hval := congrArg Fin.val hgr.1; cases hval)
        | ⟨3, _⟩ => exact False.elim (by have hval := congrArg Fin.val hgr.1; cases hval)
        | ⟨4, _⟩ => exact False.elim (by have hval := congrArg Fin.val hgr.1; cases hval)
        | ⟨5, _⟩ => exact False.elim (by have hval := congrArg Fin.val hgr.1; cases hval)
      subst hb2
      have hval := congrFun (congrFun hx0 ⟨0, Nat.zero_lt_one⟩) ⟨4, (by decide : 4 < 6)⟩
      dsimp only [applyProjMap] at hval
      rw [fSum, fSum, K.zero_add] at hval
      have hstep : fSum K 6 (fun b0 => fSum K 6 (fun c =>
          K.mul (K.mul (x ⟨0, Nat.zero_lt_one⟩ b0) (if c = ⟨4, (by decide : 4 < 6)⟩ then K.one else K.zero))
                ((algA2 K).mul b0 c ⟨4, (by decide : 4 < 6)⟩))) = x ⟨0, Nat.zero_lt_one⟩ ⟨2, (by decide : 2 < 6)⟩ := by
        rw [fSum_eq_single K ⟨2, (by decide : 2 < 6)⟩]
        · rw [fSum_eq_single K ⟨4, (by decide : 4 < 6)⟩]
          · rw [if_pos rfl, mul_one]; rw [show (algA2 K).mul _ _ _ = K.one from rfl, mul_one]
          · intro c hne; rw [if_neg hne, mul_zero, zero_mul]
        · intro b0 hne; apply fSum_eq_zero_of_all; intro c
          by_cases hx0b : x ⟨0, Nat.zero_lt_one⟩ b0 = K.zero
          · rw [hx0b, zero_mul, zero_mul]
          · exfalso; apply hne
            have hg := hx ⟨0, Nat.zero_lt_one⟩ b0 hx0b
            match b0 with
            | ⟨2, _⟩ => rfl
            | ⟨0, _⟩ => exact False.elim (by have hval := congrArg Fin.val hg.1; cases hval)
            | ⟨1, _⟩ => exact False.elim (by have hval := congrArg Fin.val hg.1; cases hval)
            | ⟨3, _⟩ => exact False.elim (by have hval := congrArg Fin.val hg.1; cases hval)
            | ⟨4, _⟩ => exact False.elim (by have hval := congrArg Fin.val hg.1; cases hval)
            | ⟨5, _⟩ => exact False.elim (by have hval := congrArg Fin.val hg.1; cases hval)
      rw [hstep] at hval
      exact h hval
}

private def algA2_res0 (K : FieldData) : MinProjRes (algA2 K) ⟨0, by decide⟩ 2 := by
  -- Resolution of S_0 in A2: 0 -> P_2 --(beta=4, 0)--> P_1 + P_2 --(alpha=3, delta=5)--> P_0 -> S_0 -> 0
  let rkA2_0 : Fin 3 -> Nat
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => 1
  let idxA2_0 : (r : Fin 3) -> Fin (rkA2_0 r) -> Fin 3
    | ⟨0, _⟩, _ => ⟨0, by decide⟩
    | ⟨1, _⟩, ⟨0, _⟩ => ⟨1, by decide⟩
    | ⟨1, _⟩, ⟨1, _⟩ => ⟨2, by decide⟩
    | ⟨2, _⟩, _ => ⟨2, by decide⟩
  let diffA2_0 : (r : Fin 2) -> Fin (rkA2_0 ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩) ->
      Fin (rkA2_0 ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩) -> Fin 6 -> K.α
    | ⟨0, _⟩, _, ⟨0, _⟩, c => if c = ⟨3, (by decide : 3 < 6)⟩ then K.one else K.zero
    | ⟨0, _⟩, _, ⟨1, _⟩, c => if c = ⟨5, (by decide : 5 < 6)⟩ then K.one else K.zero
    | ⟨1, _⟩, ⟨0, _⟩, _, c => if c = ⟨4, (by decide : 4 < 6)⟩ then K.one else K.zero
    | ⟨1, _⟩, ⟨1, _⟩, _, _ => K.zero
  -- Helper evaluation for diffA2_0 0 and diffA2_0 1
  have hd0_eval : ∀ (x : Fin 2 -> Fin 6 -> K.α) (d0 : Fin 6),
      (∀ u b, x u b ≠ K.zero -> (algA2 K).src b = idxA2_0 ⟨1, by decide⟩ u) ->
      applyProjMap (algA2 K) (diffA2_0 ⟨0, by decide⟩) x ⟨0, Nat.zero_lt_one⟩ d0 =
        if d0 = ⟨3, (by decide : 3 < 6)⟩ then x ⟨0, by decide⟩ ⟨1, by decide⟩
        else if d0 = ⟨5, (by decide : 5 < 6)⟩ then x ⟨1, by decide⟩ ⟨2, by decide⟩
        else K.zero := by
    intro x d0 hx
    dsimp only [applyProjMap, diffA2_0]
    rw [fSum, fSum, fSum, K.zero_add]
    have ht0 : fSum K 6 (fun b => fSum K 6 (fun c =>
        K.mul (K.mul (x ⟨0, by decide⟩ b) (if c = ⟨3, (by decide : 3 < 6)⟩ then K.one else K.zero))
              ((algA2 K).mul b c d0))) =
        if d0 = ⟨3, (by decide : 3 < 6)⟩ then x ⟨0, by decide⟩ ⟨1, by decide⟩ else K.zero := by
      have h1 : ∀ b : Fin 6, fSum K 6 (fun c =>
          K.mul (K.mul (x ⟨0, by decide⟩ b) (if c = ⟨3, (by decide : 3 < 6)⟩ then K.one else K.zero))
                ((algA2 K).mul b c d0)) =
          K.mul (x ⟨0, by decide⟩ b) ((algA2 K).mul b ⟨3, (by decide : 3 < 6)⟩ d0) := by
        intro b; rw [fSum_eq_single K ⟨3, (by decide : 3 < 6)⟩]
        · rw [if_pos rfl, mul_one]
        · intro c hne; rw [if_neg hne, mul_zero, zero_mul]
      rw [fSum_congr K h1]
      rw [fSum_eq_single K ⟨1, by decide⟩]
      · match d0 with
        | ⟨3, _⟩ => rw [show (algA2 K).mul _ _ _ = K.one from rfl, mul_one, if_pos rfl]
        | ⟨0, _⟩ => rw [show (algA2 K).mul _ _ _ = K.zero from rfl, mul_zero]; rfl
        | ⟨1, _⟩ => rw [show (algA2 K).mul _ _ _ = K.zero from rfl, mul_zero]; rfl
        | ⟨2, _⟩ => rw [show (algA2 K).mul _ _ _ = K.zero from rfl, mul_zero]; rfl
        | ⟨4, _⟩ => rw [show (algA2 K).mul _ _ _ = K.zero from rfl, mul_zero]; rfl
        | ⟨5, _⟩ => rw [show (algA2 K).mul _ _ _ = K.zero from rfl, mul_zero]; rfl
      · intro b hne
        match b with
        | ⟨0, _⟩ => rw [show (algA2 K).mul _ _ _ = K.zero from rfl, mul_zero]
        | ⟨1, _⟩ => exact absurd rfl hne
        | ⟨2, _⟩ => rw [show (algA2 K).mul _ _ _ = K.zero from rfl, mul_zero]
        | ⟨3, _⟩ => rw [show (algA2 K).mul _ _ _ = K.zero from rfl, mul_zero]
        | ⟨4, _⟩ => rw [show (algA2 K).mul _ _ _ = K.zero from rfl, mul_zero]
        | ⟨5, _⟩ => rw [show (algA2 K).mul _ _ _ = K.zero from rfl, mul_zero]
    have ht1 : fSum K 6 (fun b => fSum K 6 (fun c =>
        K.mul (K.mul (x ⟨1, by decide⟩ b) (if c = ⟨5, (by decide : 5 < 6)⟩ then K.one else K.zero))
              ((algA2 K).mul b c d0))) =
        if d0 = ⟨5, (by decide : 5 < 6)⟩ then x ⟨1, by decide⟩ ⟨2, by decide⟩ else K.zero := by
      have h1 : ∀ b : Fin 6, fSum K 6 (fun c =>
          K.mul (K.mul (x ⟨1, by decide⟩ b) (if c = ⟨5, (by decide : 5 < 6)⟩ then K.one else K.zero))
                ((algA2 K).mul b c d0)) =
          K.mul (x ⟨1, by decide⟩ b) ((algA2 K).mul b ⟨5, (by decide : 5 < 6)⟩ d0) := by
        intro b; rw [fSum_eq_single K ⟨5, (by decide : 5 < 6)⟩]
        · rw [if_pos rfl, mul_one]
        · intro c hne; rw [if_neg hne, mul_zero, zero_mul]
      rw [fSum_congr K h1]
      rw [fSum_eq_single K ⟨2, (by decide : 2 < 6)⟩]
      · match d0 with
        | ⟨5, _⟩ => rw [show (algA2 K).mul _ _ _ = K.one from rfl, mul_one, if_pos rfl]
        | ⟨0, _⟩ => rw [show (algA2 K).mul _ _ _ = K.zero from rfl, mul_zero]; rfl
        | ⟨1, _⟩ => rw [show (algA2 K).mul _ _ _ = K.zero from rfl, mul_zero]; rfl
        | ⟨2, _⟩ => rw [show (algA2 K).mul _ _ _ = K.zero from rfl, mul_zero]; rfl
        | ⟨3, _⟩ => rw [show (algA2 K).mul _ _ _ = K.zero from rfl, mul_zero]; rfl
        | ⟨4, _⟩ => rw [show (algA2 K).mul _ _ _ = K.zero from rfl, mul_zero]; rfl
      · intro b hne
        match b with
        | ⟨0, _⟩ => rw [show (algA2 K).mul _ _ _ = K.zero from rfl, mul_zero]
        | ⟨1, _⟩ => rw [show (algA2 K).mul _ _ _ = K.zero from rfl, mul_zero]
        | ⟨2, _⟩ => exact absurd rfl hne
        | ⟨3, _⟩ => rw [show (algA2 K).mul _ _ _ = K.zero from rfl, mul_zero]
        | ⟨4, _⟩ => rw [show (algA2 K).mul _ _ _ = K.zero from rfl, mul_zero]
        | ⟨5, _⟩ => rw [show (algA2 K).mul _ _ _ = K.zero from rfl, mul_zero]
    rw [ht0, ht1]
    match d0 with
    | ⟨3, _⟩ => rw [if_pos rfl, if_neg (fun h => by have hval := congrArg Fin.val h; cases hval)]; exact add_zero K _
    | ⟨5, _⟩ => rw [if_neg (fun h => by have hval := congrArg Fin.val h; cases hval), if_pos rfl]; exact K.zero_add _
    | ⟨0, _⟩ => exact K.zero_add _
    | ⟨1, _⟩ => exact K.zero_add _
    | ⟨2, _⟩ => exact K.zero_add _
    | ⟨4, _⟩ => exact K.zero_add _
  have hd1_eval : ∀ (x : Fin 1 -> Fin 6 -> K.α) (v : Fin 2) (d0 : Fin 6),
      applyProjMap (algA2 K) (diffA2_0 ⟨1, by decide⟩) x v d0 =
        if v = ⟨0, by decide⟩ ∧ d0 = ⟨4, (by decide : 4 < 6)⟩ then x ⟨0, Nat.zero_lt_one⟩ ⟨2, by decide⟩ else K.zero := by
    intro x v d0
    match v with
    | ⟨0, _⟩ =>
      dsimp only [applyProjMap, diffA2_0]
      rw [fSum, fSum, K.zero_add]
      have h1 : ∀ b : Fin 6, fSum K 6 (fun c =>
          K.mul (K.mul (x ⟨0, Nat.zero_lt_one⟩ b) (if c = ⟨4, (by decide : 4 < 6)⟩ then K.one else K.zero))
                ((algA2 K).mul b c d0)) =
          K.mul (x ⟨0, Nat.zero_lt_one⟩ b) ((algA2 K).mul b ⟨4, (by decide : 4 < 6)⟩ d0) := by
        intro b; rw [fSum_eq_single K ⟨4, (by decide : 4 < 6)⟩]
        · rw [if_pos rfl, mul_one]
        · intro c hne; rw [if_neg hne, mul_zero, zero_mul]
      rw [fSum_congr K h1]
      rw [fSum_eq_single K ⟨2, (by decide : 2 < 6)⟩]
      · match d0 with
        | ⟨4, _⟩ => rw [show (algA2 K).mul _ _ _ = K.one from rfl, mul_one, if_pos ⟨rfl, rfl⟩]
        | ⟨0, _⟩ => rw [show (algA2 K).mul _ _ _ = K.zero from rfl, mul_zero]; rfl
        | ⟨1, _⟩ => rw [show (algA2 K).mul _ _ _ = K.zero from rfl, mul_zero]; rfl
        | ⟨2, _⟩ => rw [show (algA2 K).mul _ _ _ = K.zero from rfl, mul_zero]; rfl
        | ⟨3, _⟩ => rw [show (algA2 K).mul _ _ _ = K.zero from rfl, mul_zero]; rfl
        | ⟨5, _⟩ => rw [show (algA2 K).mul _ _ _ = K.zero from rfl, mul_zero]; rfl
      · intro b hne
        match b with
        | ⟨0, _⟩ => rw [show (algA2 K).mul _ _ _ = K.zero from rfl, mul_zero]
        | ⟨1, _⟩ => rw [show (algA2 K).mul _ _ _ = K.zero from rfl, mul_zero]
        | ⟨2, _⟩ => exact absurd rfl hne
        | ⟨3, _⟩ => rw [show (algA2 K).mul _ _ _ = K.zero from rfl, mul_zero]
        | ⟨4, _⟩ => rw [show (algA2 K).mul _ _ _ = K.zero from rfl, mul_zero]
        | ⟨5, _⟩ => rw [show (algA2 K).mul _ _ _ = K.zero from rfl, mul_zero]
    | ⟨1, _⟩ =>
      dsimp only [applyProjMap, diffA2_0]
      rw [fSum, fSum, K.zero_add]
      rw [if_neg (by intro h; exact absurd h.1 (by decide +revert))]
      apply fSum_eq_zero_of_all; intro b; apply fSum_eq_zero_of_all; intro c
      rw [mul_zero, zero_mul]
  exact {
    rk := rkA2_0
    idx := idxA2_0
    rk_zero := rfl
    idx_zero := fun _ => rfl
    rk_top_pos := Nat.zero_lt_one
    diff := diffA2_0
    diff_grading := fun r v u c hne => by
      match r, v, u with
      | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ =>
        have hc : c = ⟨3, (by decide : 3 < 6)⟩ := if h : c = ⟨3, (by decide : 3 < 6)⟩ then h else False.elim (hne (if_neg h))
        rw [hc]; exact ⟨rfl, rfl⟩
      | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ =>
        have hc : c = ⟨5, (by decide : 5 < 6)⟩ := if h : c = ⟨5, (by decide : 5 < 6)⟩ then h else False.elim (hne (if_neg h))
        rw [hc]; exact ⟨rfl, rfl⟩
      | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ =>
        have hc : c = ⟨4, (by decide : 4 < 6)⟩ := if h : c = ⟨4, (by decide : 4 < 6)⟩ then h else False.elim (hne (if_neg h))
        rw [hc]; exact ⟨rfl, rfl⟩
      | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ => exact absurd rfl hne
    diff_minimal := fun r v u k => by
      match r, v, u, k with
      | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => exact if_neg (by intro h; have hval := congrArg Fin.val h; dsimp only [algA2, rad2QuiverAlg] at hval; omega)
      | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ => exact if_neg (by intro h; have hval := congrArg Fin.val h; dsimp only [algA2, rad2QuiverAlg] at hval; omega)
      | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨2, _⟩ => exact if_neg (by intro h; have hval := congrArg Fin.val h; dsimp only [algA2, rad2QuiverAlg] at hval; omega)
      | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ => exact if_neg (by intro h; have hval := congrArg Fin.val h; dsimp only [algA2, rad2QuiverAlg] at hval; omega)
      | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => exact if_neg (by intro h; have hval := congrArg Fin.val h; dsimp only [algA2, rad2QuiverAlg] at hval; omega)
      | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨2, _⟩ => exact if_neg (by intro h; have hval := congrArg Fin.val h; dsimp only [algA2, rad2QuiverAlg] at hval; omega)
      | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => exact if_neg (by intro h; have hval := congrArg Fin.val h; dsimp only [algA2, rad2QuiverAlg] at hval; omega)
      | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ => exact if_neg (by intro h; have hval := congrArg Fin.val h; dsimp only [algA2, rad2QuiverAlg] at hval; omega)
      | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨2, _⟩ => exact if_neg (by intro h; have hval := congrArg Fin.val h; dsimp only [algA2, rad2QuiverAlg] at hval; omega)
      | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩, _ => rfl
    exact_zero_0 := fun h => False.elim (by omega)
    exact_zero_succ := fun _ k y hy hy0 => by
      match k with
      | ⟨0, _⟩ =>
        refine ⟨fun _ _ => K.zero, fun _ _ h => absurd rfl h, ?_⟩
        funext v d0
        have hv0 : v = ⟨0, Nat.zero_lt_one⟩ := fin1_eq_zero v
        subst hv0
        rw [hd0_eval _ _ (fun _ _ h => absurd rfl h)]
        have hyz : y ⟨0, Nat.zero_lt_one⟩ d0 = K.zero := by
          let _ : DecidableEq K.α := K.decEq
          by_cases h : y ⟨0, Nat.zero_lt_one⟩ d0 = K.zero
          · exact h
          · exfalso; have hg := hy _ _ h
            match d0 with
            | ⟨0, _⟩ => exact h (hy0 _)
            | ⟨1, _⟩ => exact False.elim (by have hval := congrArg Fin.val hg.1; cases hval)
            | ⟨2, _⟩ => exact False.elim (by have hval := congrArg Fin.val hg.1; cases hval)
            | ⟨3, _⟩ => exact False.elim (by have hval := congrArg Fin.val hg.2; cases hval)
            | ⟨4, _⟩ => exact False.elim (by have hval := congrArg Fin.val hg.1; cases hval)
            | ⟨5, _⟩ => exact False.elim (by have hval := congrArg Fin.val hg.2; cases hval)
        rw [hyz]; split <;> (try split) <;> rfl
      | ⟨1, _⟩ =>
        let x : Fin 2 -> Fin 6 -> K.α := fun u b =>
          if u = ⟨0, by decide⟩ ∧ b = ⟨1, (by decide : 1 < 6)⟩ then y ⟨0, Nat.zero_lt_one⟩ ⟨3, (by decide : 3 < 6)⟩ else K.zero
        have hx : InProjComp (algA2 K) 2 (idxA2_0 ⟨1, by decide⟩) ⟨1, by decide⟩ x := by
          intro u b hne
          by_cases h : u = ⟨0, by decide⟩ ∧ b = ⟨1, (by decide : 1 < 6)⟩
          · rw [h.1, h.2]; exact ⟨rfl, rfl⟩
          · exfalso; apply hne; exact if_neg h
        refine ⟨x, hx, ?_⟩
        funext v d0
        have hv0 : v = ⟨0, Nat.zero_lt_one⟩ := fin1_eq_zero v
        subst hv0
        rw [hd0_eval x d0 (fun u b h => (hx u b h).1)]
        match d0 with
        | ⟨3, _⟩ => rw [if_pos rfl]; dsimp only [x]; rw [if_pos ⟨rfl, rfl⟩]
        | ⟨5, _⟩ =>
          have h53 : (⟨5, (by decide : 5 < 6)⟩ : Fin 6) ≠ ⟨3, (by decide : 3 < 6)⟩ := by decide
          have hu10 : ¬ ((⟨1, by decide⟩ : Fin 2) = ⟨0, by decide⟩ ∧ (⟨2, (by decide : 2 < 6)⟩ : Fin 6) = ⟨1, (by decide : 1 < 6)⟩) := by decide
          rw [if_neg h53, if_pos rfl]; dsimp only [x]; rw [if_neg hu10]
          let _ : DecidableEq K.α := K.decEq
          by_cases h : y ⟨0, Nat.zero_lt_one⟩ ⟨5, (by decide : 5 < 6)⟩ = K.zero
          · exact h.symm
          · exfalso; exact False.elim (by have hval := congrArg Fin.val (hy _ _ h).2; cases hval)
        | ⟨0, _⟩ =>
          let _ : DecidableEq K.α := K.decEq
          by_cases h : y ⟨0, Nat.zero_lt_one⟩ ⟨0, (by decide : 0 < 6)⟩ = K.zero
          · exact h.symm
          · exfalso; exact False.elim (by have hval := congrArg Fin.val (hy _ _ h).2; cases hval)
        | ⟨1, _⟩ =>
          let _ : DecidableEq K.α := K.decEq
          by_cases h : y ⟨0, Nat.zero_lt_one⟩ ⟨1, (by decide : 1 < 6)⟩ = K.zero
          · exact h.symm
          · exfalso; exact False.elim (by have hval := congrArg Fin.val (hy _ _ h).1; cases hval)
        | ⟨2, _⟩ =>
          let _ : DecidableEq K.α := K.decEq
          by_cases h : y ⟨0, Nat.zero_lt_one⟩ ⟨2, (by decide : 2 < 6)⟩ = K.zero
          · exact h.symm
          · exfalso; exact False.elim (by have hval := congrArg Fin.val (hy _ _ h).1; cases hval)
        | ⟨4, _⟩ =>
          let _ : DecidableEq K.α := K.decEq
          by_cases h : y ⟨0, Nat.zero_lt_one⟩ ⟨4, (by decide : 4 < 6)⟩ = K.zero
          · exact h.symm
          · exfalso; exact False.elim (by have hval := congrArg Fin.val (hy _ _ h).1; cases hval)
      | ⟨2, _⟩ =>
        let x : Fin 2 -> Fin 6 -> K.α := fun u b =>
          if u = ⟨1, by decide⟩ ∧ b = ⟨2, (by decide : 2 < 6)⟩ then y ⟨0, Nat.zero_lt_one⟩ ⟨5, (by decide : 5 < 6)⟩ else K.zero
        have hx : InProjComp (algA2 K) 2 (idxA2_0 ⟨1, by decide⟩) ⟨2, by decide⟩ x := by
          intro u b hne
          by_cases h : u = ⟨1, by decide⟩ ∧ b = ⟨2, (by decide : 2 < 6)⟩
          · rw [h.1, h.2]; exact ⟨rfl, rfl⟩
          · exfalso; apply hne; exact if_neg h
        refine ⟨x, hx, ?_⟩
        funext v d0
        have hv0 : v = ⟨0, Nat.zero_lt_one⟩ := fin1_eq_zero v
        subst hv0
        rw [hd0_eval x d0 (fun u b h => (hx u b h).1)]
        match d0 with
        | ⟨5, _⟩ =>
          have h53 : (⟨5, (by decide : 5 < 6)⟩ : Fin 6) ≠ ⟨3, (by decide : 3 < 6)⟩ := by decide
          rw [if_neg h53, if_pos rfl]; dsimp only [x]; rw [if_pos ⟨rfl, rfl⟩]
        | ⟨3, _⟩ =>
          have hu01 : ¬ ((⟨0, by decide⟩ : Fin 2) = ⟨1, by decide⟩ ∧ (⟨1, (by decide : 1 < 6)⟩ : Fin 6) = ⟨2, (by decide : 2 < 6)⟩) := by decide
          rw [if_pos rfl]; dsimp only [x]; rw [if_neg hu01]
          let _ : DecidableEq K.α := K.decEq
          by_cases h : y ⟨0, Nat.zero_lt_one⟩ ⟨3, (by decide : 3 < 6)⟩ = K.zero
          · exact h.symm
          · exfalso; exact False.elim (by have hval := congrArg Fin.val (hy _ _ h).2; cases hval)
        | ⟨0, _⟩ =>
          let _ : DecidableEq K.α := K.decEq
          by_cases h : y ⟨0, Nat.zero_lt_one⟩ ⟨0, (by decide : 0 < 6)⟩ = K.zero
          · exact h.symm
          · exfalso; exact False.elim (by have hval := congrArg Fin.val (hy _ _ h).2; cases hval)
        | ⟨1, _⟩ =>
          let _ : DecidableEq K.α := K.decEq
          by_cases h : y ⟨0, Nat.zero_lt_one⟩ ⟨1, (by decide : 1 < 6)⟩ = K.zero
          · exact h.symm
          · exfalso; exact False.elim (by have hval := congrArg Fin.val (hy _ _ h).1; cases hval)
        | ⟨2, _⟩ =>
          let _ : DecidableEq K.α := K.decEq
          by_cases h : y ⟨0, Nat.zero_lt_one⟩ ⟨2, (by decide : 2 < 6)⟩ = K.zero
          · exact h.symm
          · exfalso; exact False.elim (by have hval := congrArg Fin.val (hy _ _ h).1; cases hval)
        | ⟨4, _⟩ =>
          let _ : DecidableEq K.α := K.decEq
          by_cases h : y ⟨0, Nat.zero_lt_one⟩ ⟨4, (by decide : 4 < 6)⟩ = K.zero
          · exact h.symm
          · exfalso; exact False.elim (by have hval := congrArg Fin.val (hy _ _ h).1; cases hval)
    complex := fun r hr k x hx => by
      have hr0 : r = ⟨0, by decide⟩ := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hr)))
      subst hr0
      funext v d0
      have hv0 : v = ⟨0, Nat.zero_lt_one⟩ := fin1_eq_zero v
      subst hv0
      rw [hd0_eval _ d0 (fun u b hne => by
        rw [hd1_eval] at hne
        by_cases h : u = ⟨0, by decide⟩ ∧ b = ⟨4, (by decide : 4 < 6)⟩
        · rw [h.1, h.2]; rfl
        · exfalso; apply hne; exact if_neg h)]
      rw [hd1_eval, hd1_eval]
      have h14 : ¬ ((⟨0, by decide⟩ : Fin 2) = ⟨0, by decide⟩ ∧ (⟨1, (by decide : 1 < 6)⟩ : Fin 6) = ⟨4, (by decide : 4 < 6)⟩) := by decide
      have h24 : ¬ ((⟨1, by decide⟩ : Fin 2) = ⟨0, by decide⟩ ∧ (⟨2, (by decide : 2 < 6)⟩ : Fin 6) = ⟨4, (by decide : 4 < 6)⟩) := by decide
      rw [if_neg h14, if_neg h24]
      by_cases hc1 : d0 = ⟨3, (by decide : 3 < 6)⟩
      · rw [if_pos hc1]
      · rw [if_neg hc1]
        by_cases hc2 : d0 = ⟨5, (by decide : 5 < 6)⟩
        · rw [if_pos hc2]
        · rw [if_neg hc2]
    exact_mid := fun r hr k y hy hy0 => by
      have hr0 : r = ⟨0, by decide⟩ := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hr)))
      subst hr0
      have hy0_3 : y ⟨0, by decide⟩ ⟨1, (by decide : 1 < 6)⟩ = K.zero := by
        have h := congrFun (congrFun hy0 ⟨0, Nat.zero_lt_one⟩) ⟨3, (by decide : 3 < 6)⟩
        rw [hd0_eval y ⟨3, (by decide : 3 < 6)⟩ (fun u b hb => (hy u b hb).1), if_pos rfl] at h
        exact h
      have hy0_5 : y ⟨1, by decide⟩ ⟨2, (by decide : 2 < 6)⟩ = K.zero := by
        have h := congrFun (congrFun hy0 ⟨0, Nat.zero_lt_one⟩) ⟨5, (by decide : 5 < 6)⟩
        rw [hd0_eval y ⟨5, (by decide : 5 < 6)⟩ (fun u b hb => (hy u b hb).1),
            if_neg (fun h => by have hval := congrArg Fin.val h; cases hval), if_pos rfl] at h
        exact h
      match k with
      | ⟨2, _⟩ =>
        let x : Fin 1 -> Fin 6 -> K.α := fun _ b =>
          if b = ⟨2, (by decide : 2 < 6)⟩ then y ⟨0, by decide⟩ ⟨4, (by decide : 4 < 6)⟩ else K.zero
        refine ⟨x, fun _ b hne => ?_, ?_⟩
        · have hb : b = ⟨2, (by decide : 2 < 6)⟩ := if h : b = ⟨2, (by decide : 2 < 6)⟩ then h else False.elim (hne (if_neg h))
          rw [hb]; exact ⟨rfl, rfl⟩
        · funext v d0
          rw [hd1_eval x v d0]
          match v, d0 with
          | ⟨0, _⟩, ⟨4, _⟩ => dsimp only [x]; rw [if_pos ⟨rfl, rfl⟩, if_pos rfl]
          | ⟨0, _⟩, ⟨0, _⟩ =>
            let _ : DecidableEq K.α := K.decEq
            by_cases h : y ⟨0, by decide⟩ ⟨0, (by decide : 0 < 6)⟩ = K.zero
            · exact h.symm
            · exfalso; exact False.elim (by have hval := congrArg Fin.val (hy _ _ h).1; cases hval)
          | ⟨0, _⟩, ⟨1, _⟩ => exact hy0_3.symm
          | ⟨0, _⟩, ⟨2, _⟩ =>
            let _ : DecidableEq K.α := K.decEq
            by_cases h : y ⟨0, by decide⟩ ⟨2, (by decide : 2 < 6)⟩ = K.zero
            · exact h.symm
            · exfalso; exact False.elim (by have hval := congrArg Fin.val (hy _ _ h).1; cases hval)
          | ⟨0, _⟩, ⟨3, _⟩ =>
            let _ : DecidableEq K.α := K.decEq
            by_cases h : y ⟨0, by decide⟩ ⟨3, (by decide : 3 < 6)⟩ = K.zero
            · exact h.symm
            · exfalso; exact False.elim (by have hval := congrArg Fin.val (hy _ _ h).1; cases hval)
          | ⟨0, _⟩, ⟨5, _⟩ =>
            let _ : DecidableEq K.α := K.decEq
            by_cases h : y ⟨0, by decide⟩ ⟨5, (by decide : 5 < 6)⟩ = K.zero
            · exact h.symm
            · exfalso; exact False.elim (by have hval := congrArg Fin.val (hy _ _ h).1; cases hval)
          | ⟨1, _⟩, ⟨2, _⟩ => exact hy0_5.symm
          | ⟨1, _⟩, ⟨0, _⟩ =>
            let _ : DecidableEq K.α := K.decEq
            by_cases h : y ⟨1, by decide⟩ ⟨0, (by decide : 0 < 6)⟩ = K.zero
            · exact h.symm
            · exfalso; exact False.elim (by have hval := congrArg Fin.val (hy _ _ h).1; cases hval)
          | ⟨1, _⟩, ⟨1, _⟩ =>
            let _ : DecidableEq K.α := K.decEq
            by_cases h : y ⟨1, by decide⟩ ⟨1, (by decide : 1 < 6)⟩ = K.zero
            · exact h.symm
            · exfalso; exact False.elim (by have hval := congrArg Fin.val (hy _ _ h).1; cases hval)
          | ⟨1, _⟩, ⟨3, _⟩ =>
            let _ : DecidableEq K.α := K.decEq
            by_cases h : y ⟨1, by decide⟩ ⟨3, (by decide : 3 < 6)⟩ = K.zero
            · exact h.symm
            · exfalso; exact False.elim (by have hval := congrArg Fin.val (hy _ _ h).1; cases hval)
          | ⟨1, _⟩, ⟨4, _⟩ =>
            let _ : DecidableEq K.α := K.decEq
            by_cases h : y ⟨1, by decide⟩ ⟨4, (by decide : 4 < 6)⟩ = K.zero
            · exact h.symm
            · exfalso; exact False.elim (by have hval := congrArg Fin.val (hy _ _ h).1; cases hval)
          | ⟨1, _⟩, ⟨5, _⟩ =>
            let _ : DecidableEq K.α := K.decEq
            by_cases h : y ⟨1, by decide⟩ ⟨5, (by decide : 5 < 6)⟩ = K.zero
            · exact h.symm
            · exfalso; exact False.elim (by have hval := congrArg Fin.val (hy _ _ h).1; cases hval)
      | ⟨0, _⟩ =>
        refine ⟨fun _ _ => K.zero, fun _ _ h => absurd rfl h, ?_⟩
        funext v d0; rw [hd1_eval]
        have hyz : y v d0 = K.zero := by
          let _ : DecidableEq K.α := K.decEq
          by_cases h : y v d0 = K.zero
          · exact h
          · exfalso; have hg := hy v d0 h
            match v, d0 with
            | ⟨0, _⟩, ⟨0, _⟩ => exact False.elim (by have hval := congrArg Fin.val hg.1; cases hval)
            | ⟨0, _⟩, ⟨1, _⟩ => exact False.elim (by have hval := congrArg Fin.val hg.2; cases hval)
            | ⟨0, _⟩, ⟨2, _⟩ => exact False.elim (by have hval := congrArg Fin.val hg.1; cases hval)
            | ⟨0, _⟩, ⟨3, _⟩ => exact False.elim (by have hval := congrArg Fin.val hg.1; cases hval)
            | ⟨0, _⟩, ⟨4, _⟩ => exact False.elim (by have hval := congrArg Fin.val hg.2; cases hval)
            | ⟨0, _⟩, ⟨5, _⟩ => exact False.elim (by have hval := congrArg Fin.val hg.1; cases hval)
            | ⟨1, _⟩, ⟨0, _⟩ => exact False.elim (by have hval := congrArg Fin.val hg.1; cases hval)
            | ⟨1, _⟩, ⟨1, _⟩ => exact False.elim (by have hval := congrArg Fin.val hg.1; cases hval)
            | ⟨1, _⟩, ⟨2, _⟩ => exact False.elim (by have hval := congrArg Fin.val hg.2; cases hval)
            | ⟨1, _⟩, ⟨3, _⟩ => exact False.elim (by have hval := congrArg Fin.val hg.1; cases hval)
            | ⟨1, _⟩, ⟨4, _⟩ => exact False.elim (by have hval := congrArg Fin.val hg.1; cases hval)
            | ⟨1, _⟩, ⟨5, _⟩ => exact False.elim (by have hval := congrArg Fin.val hg.1; cases hval)
        rw [hyz]; split <;> rfl
      | ⟨1, _⟩ =>
        refine ⟨fun _ _ => K.zero, fun _ _ h => absurd rfl h, ?_⟩
        funext v d0; rw [hd1_eval]
        have hyz : y v d0 = K.zero := by
          let _ : DecidableEq K.α := K.decEq
          by_cases h : y v d0 = K.zero
          · exact h
          · exfalso; have hg := hy v d0 h
            match v, d0 with
            | ⟨0, _⟩, ⟨1, _⟩ => exact h hy0_3
            | ⟨0, _⟩, ⟨0, _⟩ => exact False.elim (by have hval := congrArg Fin.val hg.1; cases hval)
            | ⟨0, _⟩, ⟨2, _⟩ => exact False.elim (by have hval := congrArg Fin.val hg.1; cases hval)
            | ⟨0, _⟩, ⟨3, _⟩ => exact False.elim (by have hval := congrArg Fin.val hg.1; cases hval)
            | ⟨0, _⟩, ⟨4, _⟩ => exact False.elim (by have hval := congrArg Fin.val hg.2; cases hval)
            | ⟨0, _⟩, ⟨5, _⟩ => exact False.elim (by have hval := congrArg Fin.val hg.1; cases hval)
            | ⟨1, _⟩, ⟨0, _⟩ => exact False.elim (by have hval := congrArg Fin.val hg.1; cases hval)
            | ⟨1, _⟩, ⟨1, _⟩ => exact False.elim (by have hval := congrArg Fin.val hg.1; cases hval)
            | ⟨1, _⟩, ⟨2, _⟩ => exact False.elim (by have hval := congrArg Fin.val hg.2; cases hval)
            | ⟨1, _⟩, ⟨3, _⟩ => exact False.elim (by have hval := congrArg Fin.val hg.1; cases hval)
            | ⟨1, _⟩, ⟨4, _⟩ => exact False.elim (by have hval := congrArg Fin.val hg.1; cases hval)
            | ⟨1, _⟩, ⟨5, _⟩ => exact False.elim (by have hval := congrArg Fin.val hg.1; cases hval)
        rw [hyz]; split <;> rfl
    exact_top := fun r htop k x hx hx0 u b => by
      have hr1 : r = ⟨1, by decide⟩ := Fin.ext (Nat.succ.inj htop)
      subst hr1
      let _ : DecidableEq K.α := K.decEq
      by_cases h : x u b = K.zero
      · exact h
      · exfalso
        have hu0 : u = ⟨0, Nat.zero_lt_one⟩ := fin1_eq_zero u
        subst hu0
        have hg := hx ⟨0, Nat.zero_lt_one⟩ b h
        have hb2 : b = ⟨2, (by decide : 2 < 6)⟩ := by
          match b with
          | ⟨2, _⟩ => rfl
          | ⟨0, _⟩ => exact False.elim (by have hval := congrArg Fin.val hg.1; cases hval)
          | ⟨1, _⟩ => exact False.elim (by have hval := congrArg Fin.val hg.1; cases hval)
          | ⟨3, _⟩ => exact False.elim (by have hval := congrArg Fin.val hg.1; cases hval)
          | ⟨4, _⟩ => exact False.elim (by have hval := congrArg Fin.val hg.1; cases hval)
          | ⟨5, _⟩ => exact False.elim (by have hval := congrArg Fin.val hg.1; cases hval)
        subst hb2
        have hv := congrFun (congrFun hx0 ⟨0, by decide⟩) ⟨4, (by decide : 4 < 6)⟩
        rw [hd1_eval x ⟨0, by decide⟩ ⟨4, (by decide : 4 < 6)⟩, if_pos ⟨rfl, rfl⟩] at hv
        exact h hv
  }

private theorem part3_proof :
    ∀ (K : FieldData),
      ∃ (A1 A2 : BasicAlg K 3) (Cinv : Fin 3 -> Fin 3 -> Int),
        IsConnected A1 ∧ IsConnected A2 ∧
        cartan A1 = cartan A2 ∧
        IsIntMatInv 3 (cartan A1) Cinv ∧
        HasGlobalDim A1 1 ∧
        HasGlobalDim A2 2 ∧
        (¬ HasGlobalDim A2 0 ∧ ¬ HasGlobalDim A2 1) ∧
        (¬ ∃ f : (Fin 3 -> Fin 3 -> Int) -> Nat,
          ∀ (A : BasicAlg K 3) (g : Nat),
            IsConnected A -> HasGlobalDim A g -> f (cartan A) = g) := by
  intro K
  rcases part2_proof K 3 (by decide +revert) ks_A3 with ⟨A1, Cinv, g1, hconn1, hcart1, hinv1, hres1, hg1, hgle1, ⟨ig1, hig1⟩⟩
  have hcinv_eq : Cinv = cinvA3 := by
    apply intMatInv_unique hinv1
    rw [hcart1]
    constructor
    · funext j i
      match j, i with
      | ⟨0, _⟩, ⟨0, _⟩ => decide +revert
      | ⟨0, _⟩, ⟨1, _⟩ => decide +revert
      | ⟨0, _⟩, ⟨2, _⟩ => decide +revert
      | ⟨1, _⟩, ⟨0, _⟩ => decide +revert
      | ⟨1, _⟩, ⟨1, _⟩ => decide +revert
      | ⟨1, _⟩, ⟨2, _⟩ => decide +revert
      | ⟨2, _⟩, ⟨0, _⟩ => decide +revert
      | ⟨2, _⟩, ⟨1, _⟩ => decide +revert
      | ⟨2, _⟩, ⟨2, _⟩ => decide +revert
    · funext j i
      match j, i with
      | ⟨0, _⟩, ⟨0, _⟩ => decide +revert
      | ⟨0, _⟩, ⟨1, _⟩ => decide +revert
      | ⟨0, _⟩, ⟨2, _⟩ => decide +revert
      | ⟨1, _⟩, ⟨0, _⟩ => decide +revert
      | ⟨1, _⟩, ⟨1, _⟩ => decide +revert
      | ⟨1, _⟩, ⟨2, _⟩ => decide +revert
      | ⟨2, _⟩, ⟨0, _⟩ => decide +revert
      | ⟨2, _⟩, ⟨1, _⟩ => decide +revert
      | ⟨2, _⟩, ⟨2, _⟩ => decide +revert
  have hg1_eq : g1 = 1 := by
    have h0 : colSupport 3 Cinv ⟨0, by decide⟩ - 1 = 1 := by rw [hcinv_eq]; decide
    have h1 : colSupport 3 Cinv ⟨1, by decide⟩ - 1 = 1 := by rw [hcinv_eq]; decide
    have h2 : colSupport 3 Cinv ⟨2, by decide⟩ - 1 = 0 := by rw [hcinv_eq]; decide
    have hge : 1 ≤ g1 := by rw [← h0]; exact hgle1 ⟨0, by decide⟩
    have hle : g1 ≤ 1 := by
      rw [← hig1]
      match ig1 with
      | ⟨0, _⟩ => omega
      | ⟨1, _⟩ => omega
      | ⟨2, _⟩ => omega
    omega
  rw [hg1_eq] at hg1
  -- Now construct A2 = algA2 K
  let A2 := algA2 K
  have hconn2 : IsConnected A2 := by
    have h01 : UndirReach A2 ⟨0, by decide⟩ ⟨1, by decide⟩ :=
      UndirReach.step_fwd ⟨3, (by decide : 3 < 6)⟩ rfl rfl (UndirReach.refl _)
    have h12 : UndirReach A2 ⟨1, by decide⟩ ⟨2, by decide⟩ :=
      UndirReach.step_fwd ⟨4, (by decide : 4 < 6)⟩ rfl rfl (UndirReach.refl _)
    have h02 : UndirReach A2 ⟨0, by decide⟩ ⟨2, by decide⟩ :=
      UndirReach.step_fwd ⟨5, (by decide : 5 < 6)⟩ rfl rfl (UndirReach.refl _)
    have h10 : UndirReach A2 ⟨1, by decide⟩ ⟨0, by decide⟩ :=
      UndirReach.step_bwd ⟨3, (by decide : 3 < 6)⟩ rfl rfl (UndirReach.refl _)
    have h21 : UndirReach A2 ⟨2, by decide⟩ ⟨1, by decide⟩ :=
      UndirReach.step_bwd ⟨4, (by decide : 4 < 6)⟩ rfl rfl (UndirReach.refl _)
    have h20 : UndirReach A2 ⟨2, by decide⟩ ⟨0, by decide⟩ :=
      UndirReach.step_bwd ⟨5, (by decide : 5 < 6)⟩ rfl rfl (UndirReach.refl _)
    intro i j
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => exact UndirReach.refl _
    | ⟨0, _⟩, ⟨1, _⟩ => exact h01
    | ⟨0, _⟩, ⟨2, _⟩ => exact h02
    | ⟨1, _⟩, ⟨0, _⟩ => exact h10
    | ⟨1, _⟩, ⟨1, _⟩ => exact UndirReach.refl _
    | ⟨1, _⟩, ⟨2, _⟩ => exact h12
    | ⟨2, _⟩, ⟨0, _⟩ => exact h20
    | ⟨2, _⟩, ⟨1, _⟩ => exact h21
    | ⟨2, _⟩, ⟨2, _⟩ => exact UndirReach.refl _
  have hcart_eq : cartan A1 = cartan A2 := by
    rw [hcart1]
    funext j i
    dsimp only [A2, algA2]
    rw [rad2QuiverAlg_cartan]
    match j, i with
    | ⟨0, _⟩, ⟨0, _⟩ => decide +revert
    | ⟨0, _⟩, ⟨1, _⟩ => decide +revert
    | ⟨0, _⟩, ⟨2, _⟩ => decide +revert
    | ⟨1, _⟩, ⟨0, _⟩ => decide +revert
    | ⟨1, _⟩, ⟨1, _⟩ => decide +revert
    | ⟨1, _⟩, ⟨2, _⟩ => decide +revert
    | ⟨2, _⟩, ⟨0, _⟩ => decide +revert
    | ⟨2, _⟩, ⟨1, _⟩ => decide +revert
    | ⟨2, _⟩, ⟨2, _⟩ => decide +revert
  -- Resolutions of S_2 (len 0), S_1 (len 1), S_0 (len 2) in A2
  have hpd2 : HasProjDim A2 ⟨2, by decide⟩ 0 := ⟨simpleProjRes (algA2 K) ⟨2, by decide⟩ (fun b hb => by
    match b with
    | ⟨0, _⟩ => exact False.elim (by have hval := congrArg Fin.val hb; cases hval)
    | ⟨1, _⟩ => exact False.elim (by have hval := congrArg Fin.val hb; cases hval)
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => exact False.elim (by have hval := congrArg Fin.val hb; cases hval)
    | ⟨4, _⟩ => exact False.elim (by have hval := congrArg Fin.val hb; cases hval)
    | ⟨5, _⟩ => exact False.elim (by have hval := congrArg Fin.val hb; cases hval))⟩
  let R1 := algA2_res1 K
  let R0 := algA2_res0 K
  have hg2 : HasGlobalDim A2 2 := by
    constructor
    · intro i
      match i with
      | ⟨0, _⟩ => exact ⟨2, Nat.le_refl 2, ⟨R0⟩⟩
      | ⟨1, _⟩ => exact ⟨1, by decide, ⟨R1⟩⟩
      | ⟨2, _⟩ => exact ⟨0, by decide, hpd2⟩
    · exact ⟨⟨0, by decide⟩, ⟨R0⟩⟩
  -- Prove ¬ HasProjDim A2 0 0 and ¬ HasProjDim A2 0 1
  have hno0 : ¬ HasProjDim A2 ⟨0, by decide⟩ 0 := by
    rintro ⟨R⟩
    let y : Fin (R.rk ⟨0, Nat.zero_lt_one⟩) -> Fin 6 -> K.α := fun _ b => if b = ⟨3, (by decide : 3 < 6)⟩ then K.one else K.zero
    have hy : InProjComp A2 (R.rk ⟨0, Nat.zero_lt_one⟩) (R.idx ⟨0, Nat.zero_lt_one⟩) ⟨1, by decide⟩ y := by
      intro u b hne
      have hb : b = ⟨3, (by decide : 3 < 6)⟩ := if h : b = ⟨3, (by decide : 3 < 6)⟩ then h else False.elim (hne (if_neg h))
      rw [hb, R.idx_zero u]; exact ⟨rfl, rfl⟩
    have hy0 : ∀ u, y u (A2.idemp ⟨0, by decide⟩) = K.zero := fun _ => if_neg (by intro h; have hval := congrArg Fin.val h; cases hval)
    have hzero := R.exact_zero_0 rfl ⟨1, by decide⟩ y hy hy0 ⟨0, by rw [R.rk_zero]; exact Nat.zero_lt_one⟩ ⟨3, (by decide : 3 < 6)⟩
    dsimp only [y] at hzero
    rw [if_pos rfl] at hzero
    exact K.one_ne_zero hzero
  have hno1 : ¬ HasProjDim A2 ⟨0, by decide⟩ 1 := by
    rintro ⟨R⟩
    have hinv2 : IsIntMatInv 3 (cartan A2) Cinv := by rw [← hcart_eq]; exact hinv1
    have heul := (part1_proof K 3 A2 Cinv hinv2 ⟨0, by decide⟩ 1 R).1
    -- From Euler-Cartan on column 0 = (1, -1, 0), R at degree 1 has only P_1!
    have hmult0 : projMult (R.rk ⟨1, by decide⟩) (R.idx ⟨1, by decide⟩) ⟨0, by decide⟩ = 0 := by
      have h := heul ⟨0, by decide⟩
      rw [hcinv_eq] at h
      have h' : (1 : Int) = 0 + 1 * ((projMult (R.rk ⟨0, by decide⟩) (R.idx ⟨0, by decide⟩) ⟨0, by decide⟩ : Nat) : Int) +
          (-1) * ((projMult (R.rk ⟨1, by decide⟩) (R.idx ⟨1, by decide⟩) ⟨0, by decide⟩ : Nat) : Int) := h
      have h0 : projMult (R.rk ⟨0, by decide⟩) (R.idx ⟨0, by decide⟩) ⟨0, by decide⟩ = 1 := by
        dsimp only [projMult]
        have hrk0 := R.rk_zero
        have : ∀ (n : Nat) (hn : n = 1) (s : Fin n -> Fin 3), (∀ u, s u = ⟨0, by decide⟩) ->
            natCount n (fun u => decide (s u = ⟨0, by decide⟩)) = 1 := by
          intro n hn; subst hn; intro s hs
          rw [natCount, natCount]
          have hs0 : s ⟨0, Nat.zero_lt_one⟩ = ⟨0, by decide⟩ := hs ⟨0, Nat.zero_lt_one⟩
          rw [hs0]; rfl
        exact this _ hrk0 _ R.idx_zero
      rw [h0] at h'; omega
    have hmult2 : projMult (R.rk ⟨1, by decide⟩) (R.idx ⟨1, by decide⟩) ⟨2, by decide⟩ = 0 := by
      have h := heul ⟨2, by decide⟩
      rw [hcinv_eq] at h
      have h' : (0 : Int) = 0 + 1 * ((projMult (R.rk ⟨0, by decide⟩) (R.idx ⟨0, by decide⟩) ⟨2, by decide⟩ : Nat) : Int) +
          (-1) * ((projMult (R.rk ⟨1, by decide⟩) (R.idx ⟨1, by decide⟩) ⟨2, by decide⟩ : Nat) : Int) := h
      have h0 : projMult (R.rk ⟨0, by decide⟩) (R.idx ⟨0, by decide⟩) ⟨2, by decide⟩ = 0 := by
        apply natCount_eq_zero; intro u; rw [R.idx_zero u]; decide
      rw [h0] at h'; omega
    have hall1 : ∀ u : Fin (R.rk ⟨1, by decide⟩), R.idx ⟨1, by decide⟩ u = ⟨1, by decide⟩ := by
      intro u
      have hne0 : R.idx ⟨1, by decide⟩ u ≠ ⟨0, by decide⟩ := fun he => by
        have hpos := natCount_pos_of_true (f := fun v => decide (R.idx ⟨1, by decide⟩ v = ⟨0, by decide⟩)) u (decide_eq_true he)
        have hzero : natCount (R.rk ⟨1, by decide⟩) (fun v => decide (R.idx ⟨1, by decide⟩ v = ⟨0, by decide⟩)) = 0 := hmult0
        omega
      have hne2 : R.idx ⟨1, by decide⟩ u ≠ ⟨2, by decide⟩ := fun he => by
        have hpos := natCount_pos_of_true (f := fun v => decide (R.idx ⟨1, by decide⟩ v = ⟨2, by decide⟩)) u (decide_eq_true he)
        have hzero : natCount (R.rk ⟨1, by decide⟩) (fun v => decide (R.idx ⟨1, by decide⟩ v = ⟨2, by decide⟩)) = 0 := hmult2
        omega
      match hidx : R.idx ⟨1, by decide⟩ u with
      | ⟨0, _⟩ => exact absurd hidx hne0
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ => exact absurd hidx hne2
    -- Apply exact_zero_succ to y = delta (basis 5) in e_2 P_0
    let y : Fin (R.rk ⟨0, by decide⟩) -> Fin 6 -> K.α := fun _ b => if b = ⟨5, (by decide : 5 < 6)⟩ then K.one else K.zero
    have hy : InProjComp A2 (R.rk ⟨0, by decide⟩) (R.idx ⟨0, by decide⟩) ⟨2, by decide⟩ y := by
      intro u b hne
      have hb : b = ⟨5, (by decide : 5 < 6)⟩ := if h : b = ⟨5, (by decide : 5 < 6)⟩ then h else False.elim (hne (if_neg h))
      rw [hb, R.idx_zero u]; exact ⟨rfl, rfl⟩
    have hy0 : ∀ u, y u (A2.idemp ⟨0, by decide⟩) = K.zero := fun _ => if_neg (by intro h; have hval := congrArg Fin.val h; cases hval)
    rcases R.exact_zero_succ Nat.zero_lt_one ⟨2, by decide⟩ y hy hy0 with ⟨x, hx, hxy⟩
    have hval := congrFun (congrFun hxy ⟨0, by rw [R.rk_zero]; exact Nat.zero_lt_one⟩) ⟨5, (by decide : 5 < 6)⟩
    dsimp only [y] at hval; rw [if_pos rfl] at hval
    have hzero : applyProjMap A2 (R.diff ⟨0, Nat.zero_lt_one⟩) x ⟨0, by rw [R.rk_zero]; exact Nat.zero_lt_one⟩ ⟨5, (by decide : 5 < 6)⟩ = K.zero := by
      dsimp only [applyProjMap]
      apply fSum_eq_zero_of_all; intro u
      apply fSum_eq_zero_of_all; intro b
      apply fSum_eq_zero_of_all; intro c
      let _ : DecidableEq K.α := K.decEq
      by_cases hxb : x u b = K.zero
      · rw [hxb, zero_mul, zero_mul]
      · by_cases hdc : R.diff ⟨0, Nat.zero_lt_one⟩ ⟨0, by rw [R.rk_zero]; exact Nat.zero_lt_one⟩ u c = K.zero
        · rw [hdc, mul_zero, zero_mul]
        · have hbgr := hx u b hxb
          rw [hall1 u] at hbgr
          have hcgr := R.diff_grading ⟨0, Nat.zero_lt_one⟩ ⟨0, by rw [R.rk_zero]; exact Nat.zero_lt_one⟩ u c hdc
          rw [R.idx_zero, hall1 u] at hcgr
          -- b has src=1, tgt=2 => b = 4 (beta); c has src=0, tgt=1 => c = 3 (alpha); mul 4 3 5 = 0!
          have hb4 : b = ⟨4, (by decide : 4 < 6)⟩ := by
            match b with
            | ⟨4, _⟩ => rfl
            | ⟨0, _⟩ => exact False.elim (by have hval := congrArg Fin.val hbgr.1; cases hval)
            | ⟨1, _⟩ => exact False.elim (by have hval := congrArg Fin.val hbgr.2; cases hval)
            | ⟨2, _⟩ => exact False.elim (by have hval := congrArg Fin.val hbgr.1; cases hval)
            | ⟨3, _⟩ => exact False.elim (by have hval := congrArg Fin.val hbgr.1; cases hval)
            | ⟨5, _⟩ => exact False.elim (by have hval := congrArg Fin.val hbgr.1; cases hval)
          have hc3 : c = ⟨3, (by decide : 3 < 6)⟩ := by
            match c with
            | ⟨3, _⟩ => rfl
            | ⟨0, _⟩ => exact False.elim (by have hval := congrArg Fin.val hcgr.2; cases hval)
            | ⟨1, _⟩ => exact False.elim (by have hval := congrArg Fin.val hcgr.1; cases hval)
            | ⟨2, _⟩ => exact False.elim (by have hval := congrArg Fin.val hcgr.1; cases hval)
            | ⟨4, _⟩ => exact False.elim (by have hval := congrArg Fin.val hcgr.1; cases hval)
            | ⟨5, _⟩ => exact False.elim (by have hval := congrArg Fin.val hcgr.2; cases hval)
          rw [hb4, hc3, show A2.mul ⟨4, (by decide : 4 < 6)⟩ ⟨3, (by decide : 3 < 6)⟩ ⟨5, (by decide : 5 < 6)⟩ = K.zero from rfl, mul_zero]
    rw [hzero] at hval
    exact K.one_ne_zero hval.symm
  have hnot01 : ¬ HasGlobalDim A2 0 ∧ ¬ HasGlobalDim A2 1 := by
    constructor
    · intro hg0
      rcases hg0.1 ⟨0, by decide⟩ with ⟨d, hd, hpd⟩
      have hd0 : d = 0 := by omega
      subst hd0; exact hno0 hpd
    · intro hg1'
      rcases hg1'.1 ⟨0, by decide⟩ with ⟨d, hd, hpd⟩
      by_cases hd0 : d = 0
      · subst hd0; exact hno0 hpd
      · have hd1 : d = 1 := by omega
        subst hd1; exact hno1 hpd
  refine ⟨A1, A2, Cinv, hconn1, hconn2, hcart_eq, hinv1, hg1, hg2, hnot01, ?_⟩
  rintro ⟨f, hf⟩
  have h1 := hf A1 1 hconn1 hg1
  have h2 := hf A2 2 hconn2 hg2
  rw [hcart_eq] at h1
  have : (1 : Nat) = 2 := h1.symm.trans h2
  omega

-- Part 4a: Fork quiver K(0 -> 1, 0 -> 2)
private def forkSrc : Fin 2 -> Fin 3
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨0, by decide⟩

private def forkTgt : Fin 2 -> Fin 3
  | ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩ => ⟨2, by decide⟩

private abbrev algFork (K : FieldData) : BasicAlg K 3 :=
  rad2QuiverAlg K 3 2 forkSrc forkTgt (fun e => by
    match e with
    | ⟨0, _⟩ => decide +revert
    | ⟨1, _⟩ => decide +revert)

private def cinvFork : Fin 3 -> Fin 3 -> Int
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => -1
  | ⟨2, _⟩, ⟨0, _⟩ => -1
  | ⟨1, _⟩, ⟨1, _⟩ => 1
  | ⟨2, _⟩, ⟨2, _⟩ => 1
  | _, _ => 0

private def wFork : Fin 3 -> Nat
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1

-- Part 4b: Kupisch series (2, 2, 2, 1) for K A_4 / rad^2
private def ks_A4_rad2 : KupischSeries 4 where
  c i := if i.val < 3 then 2 else 1
  pos i := by split <;> omega
  bound i := by split <;> omega
  admissible i hi := by dsimp only; split <;> split <;> omega
  connected i hi := by split <;> omega

private def cinvA4Rad2 : Fin 4 -> Fin 4 -> Int
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => -1
  | ⟨2, _⟩, ⟨0, _⟩ => 1
  | ⟨3, _⟩, ⟨0, _⟩ => -1
  | ⟨1, _⟩, ⟨1, _⟩ => 1
  | ⟨2, _⟩, ⟨1, _⟩ => -1
  | ⟨3, _⟩, ⟨1, _⟩ => 1
  | ⟨2, _⟩, ⟨2, _⟩ => 1
  | ⟨3, _⟩, ⟨2, _⟩ => -1
  | ⟨3, _⟩, ⟨3, _⟩ => 1
  | _, _ => 0

private theorem part4_proof :
    ∀ (K : FieldData),
      (∃ (A : BasicAlg K 3) (Cinv : Fin 3 -> Fin 3 -> Int) (w : Fin 3 -> Nat),
        IsConnected A ∧
        IsIntMatInv 3 (cartan A) Cinv ∧
        HasGlobalDim A 1 ∧
        (∃ R : MinProjRes A ⟨0, Nat.zero_lt_succ 2⟩ 1, IsLinearlyResolved w R) ∧
        colSupport 3 Cinv ⟨0, Nat.zero_lt_succ 2⟩ - 1 = 2 ∧
        (∀ j : Fin 3, Cinv j ⟨0, Nat.zero_lt_succ 2⟩ ≠ 0 -> w j - w ⟨0, Nat.zero_lt_succ 2⟩ ≤ 1) ∧
        (∃ j : Fin 3, Cinv j ⟨0, Nat.zero_lt_succ 2⟩ ≠ 0 ∧ w j - w ⟨0, Nat.zero_lt_succ 2⟩ = 1)) ∧
      (∃ (ks : KupischSeries 4) (A : BasicAlg K 4) (Cinv : Fin 4 -> Fin 4 -> Int),
        IsConnected A ∧
        cartan A = nakayamaCartan ks ∧
        IsIntMatInv 4 (cartan A) Cinv ∧
        HasGlobalDim A 3 ∧
        colSupport 4 Cinv ⟨0, Nat.zero_lt_succ 3⟩ - 1 = 3) := by
  intro K
  constructor
  · -- Part 4a: Fork quiver
    let A := algFork K
    have hconn : IsConnected A := by
      have h01 : UndirReach A ⟨0, by decide⟩ ⟨1, by decide⟩ :=
        UndirReach.step_fwd ⟨3, (by decide : 3 < 5)⟩ rfl rfl (UndirReach.refl _)
      have h02 : UndirReach A ⟨0, by decide⟩ ⟨2, by decide⟩ :=
        UndirReach.step_fwd ⟨4, (by decide : 4 < 5)⟩ rfl rfl (UndirReach.refl _)
      have h10 : UndirReach A ⟨1, by decide⟩ ⟨0, by decide⟩ :=
        UndirReach.step_bwd ⟨3, (by decide : 3 < 5)⟩ rfl rfl (UndirReach.refl _)
      have h20 : UndirReach A ⟨2, by decide⟩ ⟨0, by decide⟩ :=
        UndirReach.step_bwd ⟨4, (by decide : 4 < 5)⟩ rfl rfl (UndirReach.refl _)
      have h12 : UndirReach A ⟨1, by decide⟩ ⟨2, by decide⟩ :=
        UndirReach.step_bwd ⟨3, (by decide : 3 < 5)⟩ rfl rfl h02
      have h21 : UndirReach A ⟨2, by decide⟩ ⟨1, by decide⟩ :=
        UndirReach.step_bwd ⟨4, (by decide : 4 < 5)⟩ rfl rfl h01
      intro i j
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => exact UndirReach.refl _
      | ⟨0, _⟩, ⟨1, _⟩ => exact h01
      | ⟨0, _⟩, ⟨2, _⟩ => exact h02
      | ⟨1, _⟩, ⟨0, _⟩ => exact h10
      | ⟨1, _⟩, ⟨1, _⟩ => exact UndirReach.refl _
      | ⟨1, _⟩, ⟨2, _⟩ => exact h12
      | ⟨2, _⟩, ⟨0, _⟩ => exact h20
      | ⟨2, _⟩, ⟨1, _⟩ => exact h21
      | ⟨2, _⟩, ⟨2, _⟩ => exact UndirReach.refl _
    have hinv : IsIntMatInv 3 (cartan A) cinvFork := by
      have hcartA : ∀ j i, cartan A j i = Int.ofNat (natCount 5 (fun b =>
          decide ((if h : b.val < 3 then ⟨b.val, h⟩ else forkSrc ⟨b.val - 3, by omega⟩) = i ∧
                  (if h : b.val < 3 then ⟨b.val, h⟩ else forkTgt ⟨b.val - 3, by omega⟩) = j))) :=
        fun j i => rad2QuiverAlg_cartan K 3 2 forkSrc forkTgt _ j i
      constructor
      · funext j i
        dsimp only [zMatMul, zSum]
        simp only [hcartA]
        match j, i with
        | ⟨0, _⟩, ⟨0, _⟩ => decide +revert
        | ⟨0, _⟩, ⟨1, _⟩ => decide +revert
        | ⟨0, _⟩, ⟨2, _⟩ => decide +revert
        | ⟨1, _⟩, ⟨0, _⟩ => decide +revert
        | ⟨1, _⟩, ⟨1, _⟩ => decide +revert
        | ⟨1, _⟩, ⟨2, _⟩ => decide +revert
        | ⟨2, _⟩, ⟨0, _⟩ => decide +revert
        | ⟨2, _⟩, ⟨1, _⟩ => decide +revert
        | ⟨2, _⟩, ⟨2, _⟩ => decide +revert
      · funext j i
        dsimp only [zMatMul, zSum]
        simp only [hcartA]
        match j, i with
        | ⟨0, _⟩, ⟨0, _⟩ => decide +revert
        | ⟨0, _⟩, ⟨1, _⟩ => decide +revert
        | ⟨0, _⟩, ⟨2, _⟩ => decide +revert
        | ⟨1, _⟩, ⟨0, _⟩ => decide +revert
        | ⟨1, _⟩, ⟨1, _⟩ => decide +revert
        | ⟨1, _⟩, ⟨2, _⟩ => decide +revert
        | ⟨2, _⟩, ⟨0, _⟩ => decide +revert
        | ⟨2, _⟩, ⟨1, _⟩ => decide +revert
        | ⟨2, _⟩, ⟨2, _⟩ => decide +revert
    have hpd1 : HasProjDim A ⟨1, by decide⟩ 0 := ⟨simpleProjRes (algFork K) ⟨1, by decide⟩ (fun b hb => by
      match b with
      | ⟨1, _⟩ => rfl
      | ⟨0, _⟩ => exact False.elim (by have hval := congrArg Fin.val hb; cases hval)
      | ⟨2, _⟩ => exact False.elim (by have hval := congrArg Fin.val hb; cases hval)
      | ⟨3, _⟩ => exact False.elim (by have hval := congrArg Fin.val hb; cases hval)
      | ⟨4, _⟩ => exact False.elim (by have hval := congrArg Fin.val hb; cases hval))⟩
    have hpd2 : HasProjDim A ⟨2, by decide⟩ 0 := ⟨simpleProjRes (algFork K) ⟨2, by decide⟩ (fun b hb => by
      match b with
      | ⟨2, _⟩ => rfl
      | ⟨0, _⟩ => exact False.elim (by have hval := congrArg Fin.val hb; cases hval)
      | ⟨1, _⟩ => exact False.elim (by have hval := congrArg Fin.val hb; cases hval)
      | ⟨3, _⟩ => exact False.elim (by have hval := congrArg Fin.val hb; cases hval)
      | ⟨4, _⟩ => exact False.elim (by have hval := congrArg Fin.val hb; cases hval))⟩
    -- Resolution of S_0: 0 -> P_1 + P_2 --(alpha=3, gamma=4)--> P_0 -> S_0 -> 0
    let rkF : Fin 2 -> Nat
      | ⟨0, _⟩ => 1
      | ⟨1, _⟩ => 2
    let idxF : (r : Fin 2) -> Fin (rkF r) -> Fin 3
      | ⟨0, _⟩, _ => ⟨0, by decide⟩
      | ⟨1, _⟩, ⟨0, _⟩ => ⟨1, by decide⟩
      | ⟨1, _⟩, ⟨1, _⟩ => ⟨2, by decide⟩
    let diffF : (r : Fin 1) -> Fin (rkF ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩) ->
        Fin (rkF ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩) -> Fin 5 -> K.α
      | ⟨0, _⟩, _, ⟨0, _⟩, c => if c = ⟨3, (by decide : 3 < 5)⟩ then K.one else K.zero
      | ⟨0, _⟩, _, ⟨1, _⟩, c => if c = ⟨4, (by decide : 4 < 5)⟩ then K.one else K.zero
    have hdf_eval : ∀ (x : Fin 2 -> Fin 5 -> K.α) (d0 : Fin 5),
        applyProjMap (algFork K) (diffF ⟨0, Nat.zero_lt_one⟩) x ⟨0, Nat.zero_lt_one⟩ d0 =
          if d0 = ⟨3, (by decide : 3 < 5)⟩ then x ⟨0, by decide⟩ ⟨1, by decide⟩
          else if d0 = ⟨4, (by decide : 4 < 5)⟩ then x ⟨1, by decide⟩ ⟨2, by decide⟩
          else K.zero := by
      intro x d0
      dsimp only [applyProjMap, diffF]
      rw [fSum, fSum, fSum, K.zero_add]
      have ht0 : fSum K 5 (fun b => fSum K 5 (fun c =>
          K.mul (K.mul (x ⟨0, by decide⟩ b) (if c = ⟨3, (by decide : 3 < 5)⟩ then K.one else K.zero))
                ((algFork K).mul b c d0))) =
          if d0 = ⟨3, (by decide : 3 < 5)⟩ then x ⟨0, by decide⟩ ⟨1, by decide⟩ else K.zero := by
        have h1 : ∀ b : Fin 5, fSum K 5 (fun c =>
            K.mul (K.mul (x ⟨0, by decide⟩ b) (if c = ⟨3, (by decide : 3 < 5)⟩ then K.one else K.zero))
                  ((algFork K).mul b c d0)) =
            K.mul (x ⟨0, by decide⟩ b) ((algFork K).mul b ⟨3, (by decide : 3 < 5)⟩ d0) := by
          intro b; rw [fSum_eq_single K ⟨3, (by decide : 3 < 5)⟩]
          · rw [if_pos rfl, mul_one]
          · intro c hne; rw [if_neg hne, mul_zero, zero_mul]
        rw [fSum_congr K h1, fSum_eq_single K ⟨1, by decide⟩]
        · match d0 with
          | ⟨3, _⟩ => rw [show (algFork K).mul _ _ _ = K.one from rfl, mul_one, if_pos rfl]
          | ⟨0, _⟩ => rw [show (algFork K).mul _ _ _ = K.zero from rfl, mul_zero]; rfl
          | ⟨1, _⟩ => rw [show (algFork K).mul _ _ _ = K.zero from rfl, mul_zero]; rfl
          | ⟨2, _⟩ => rw [show (algFork K).mul _ _ _ = K.zero from rfl, mul_zero]; rfl
          | ⟨4, _⟩ => rw [show (algFork K).mul _ _ _ = K.zero from rfl, mul_zero]; rfl
        · intro b hne
          match b with
          | ⟨0, _⟩ => rw [show (algFork K).mul _ _ _ = K.zero from rfl, mul_zero]
          | ⟨1, _⟩ => exact absurd rfl hne
          | ⟨2, _⟩ => rw [show (algFork K).mul _ _ _ = K.zero from rfl, mul_zero]
          | ⟨3, _⟩ => rw [show (algFork K).mul _ _ _ = K.zero from rfl, mul_zero]
          | ⟨4, _⟩ => rw [show (algFork K).mul _ _ _ = K.zero from rfl, mul_zero]
      have ht1 : fSum K 5 (fun b => fSum K 5 (fun c =>
          K.mul (K.mul (x ⟨1, by decide⟩ b) (if c = ⟨4, (by decide : 4 < 5)⟩ then K.one else K.zero))
                ((algFork K).mul b c d0))) =
          if d0 = ⟨4, (by decide : 4 < 5)⟩ then x ⟨1, by decide⟩ ⟨2, by decide⟩ else K.zero := by
        have h1 : ∀ b : Fin 5, fSum K 5 (fun c =>
            K.mul (K.mul (x ⟨1, by decide⟩ b) (if c = ⟨4, (by decide : 4 < 5)⟩ then K.one else K.zero))
                  ((algFork K).mul b c d0)) =
            K.mul (x ⟨1, by decide⟩ b) ((algFork K).mul b ⟨4, (by decide : 4 < 5)⟩ d0) := by
          intro b; rw [fSum_eq_single K ⟨4, (by decide : 4 < 5)⟩]
          · rw [if_pos rfl, mul_one]
          · intro c hne; rw [if_neg hne, mul_zero, zero_mul]
        rw [fSum_congr K h1, fSum_eq_single K ⟨2, (by decide : 2 < 5)⟩]
        · match d0 with
          | ⟨4, _⟩ => rw [show (algFork K).mul _ _ _ = K.one from rfl, mul_one, if_pos rfl]
          | ⟨0, _⟩ => rw [show (algFork K).mul _ _ _ = K.zero from rfl, mul_zero]; rfl
          | ⟨1, _⟩ => rw [show (algFork K).mul _ _ _ = K.zero from rfl, mul_zero]; rfl
          | ⟨2, _⟩ => rw [show (algFork K).mul _ _ _ = K.zero from rfl, mul_zero]; rfl
          | ⟨3, _⟩ => rw [show (algFork K).mul _ _ _ = K.zero from rfl, mul_zero]; rfl
        · intro b hne
          match b with
          | ⟨0, _⟩ => rw [show (algFork K).mul _ _ _ = K.zero from rfl, mul_zero]
          | ⟨1, _⟩ => rw [show (algFork K).mul _ _ _ = K.zero from rfl, mul_zero]
          | ⟨2, _⟩ => exact absurd rfl hne
          | ⟨3, _⟩ => rw [show (algFork K).mul _ _ _ = K.zero from rfl, mul_zero]
          | ⟨4, _⟩ => rw [show (algFork K).mul _ _ _ = K.zero from rfl, mul_zero]
      rw [ht0, ht1]
      match d0 with
      | ⟨3, _⟩ => rw [if_pos rfl, if_neg (fun h => by have hval := congrArg Fin.val h; cases hval)]; exact add_zero K _
      | ⟨4, _⟩ => rw [if_neg (fun h => by have hval := congrArg Fin.val h; cases hval), if_pos rfl]; exact K.zero_add _
      | ⟨0, _⟩ => exact K.zero_add _
      | ⟨1, _⟩ => exact K.zero_add _
      | ⟨2, _⟩ => exact K.zero_add _
    let RF : MinProjRes (algFork K) ⟨0, by decide⟩ 1 := {
      rk := rkF
      idx := idxF
      rk_zero := rfl
      idx_zero := fun _ => rfl
      rk_top_pos := Nat.zero_lt_succ 1
      diff := diffF
      diff_grading := fun r v u c hne => by
        match r, v, u with
        | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ =>
          have hc : c = ⟨3, (by decide : 3 < 5)⟩ := if h : c = ⟨3, (by decide : 3 < 5)⟩ then h else False.elim (hne (if_neg h))
          rw [hc]; exact ⟨rfl, rfl⟩
        | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ =>
          have hc : c = ⟨4, (by decide : 4 < 5)⟩ := if h : c = ⟨4, (by decide : 4 < 5)⟩ then h else False.elim (hne (if_neg h))
          rw [hc]; exact ⟨rfl, rfl⟩
      diff_minimal := fun r v u k => by
        match r, v, u, k with
        | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => exact if_neg (by intro h; have hval := congrArg Fin.val h; dsimp only [algFork, rad2QuiverAlg] at hval; omega)
        | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ => exact if_neg (by intro h; have hval := congrArg Fin.val h; dsimp only [algFork, rad2QuiverAlg] at hval; omega)
        | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨2, _⟩ => exact if_neg (by intro h; have hval := congrArg Fin.val h; dsimp only [algFork, rad2QuiverAlg] at hval; omega)
        | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ => exact if_neg (by intro h; have hval := congrArg Fin.val h; dsimp only [algFork, rad2QuiverAlg] at hval; omega)
        | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => exact if_neg (by intro h; have hval := congrArg Fin.val h; dsimp only [algFork, rad2QuiverAlg] at hval; omega)
        | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨2, _⟩ => exact if_neg (by intro h; have hval := congrArg Fin.val h; dsimp only [algFork, rad2QuiverAlg] at hval; omega)
      exact_zero_0 := fun h => False.elim (by omega)
      exact_zero_succ := fun _ k y hy hy0 => by
        match k with
        | ⟨0, _⟩ =>
          refine ⟨fun _ _ => K.zero, fun _ _ h => absurd rfl h, ?_⟩
          funext v d0; have hv0 : v = ⟨0, Nat.zero_lt_one⟩ := fin1_eq_zero v; subst hv0
          rw [hdf_eval]
          have hyz : y ⟨0, Nat.zero_lt_one⟩ d0 = K.zero := by
            let _ : DecidableEq K.α := K.decEq
            by_cases h : y ⟨0, Nat.zero_lt_one⟩ d0 = K.zero
            · exact h
            · exfalso; have hg := hy _ _ h
              match d0 with
              | ⟨0, _⟩ => exact h (hy0 _)
              | ⟨1, _⟩ => exact False.elim (by have hval := congrArg Fin.val hg.1; cases hval)
              | ⟨2, _⟩ => exact False.elim (by have hval := congrArg Fin.val hg.1; cases hval)
              | ⟨3, _⟩ => exact False.elim (by have hval := congrArg Fin.val hg.2; cases hval)
              | ⟨4, _⟩ => exact False.elim (by have hval := congrArg Fin.val hg.2; cases hval)
          rw [hyz]; split <;> (try split) <;> rfl
        | ⟨1, _⟩ =>
          let x : Fin 2 -> Fin 5 -> K.α := fun u b =>
            if u = ⟨0, by decide⟩ ∧ b = ⟨1, (by decide : 1 < 5)⟩ then y ⟨0, Nat.zero_lt_one⟩ ⟨3, (by decide : 3 < 5)⟩ else K.zero
          refine ⟨x, fun u b hne => ?_, ?_⟩
          · by_cases h : u = ⟨0, (by decide : 0 < 2)⟩ ∧ b = ⟨1, (by decide : 1 < 5)⟩
            · rw [h.1, h.2]; exact ⟨rfl, rfl⟩
            · exfalso; apply hne; exact if_neg h
          · funext v d0; have hv0 : v = ⟨0, Nat.zero_lt_one⟩ := fin1_eq_zero v; subst hv0
            rw [hdf_eval]
            match d0 with
            | ⟨3, _⟩ => rw [if_pos rfl]; dsimp only [x]; rw [if_pos ⟨rfl, rfl⟩]
            | ⟨4, _⟩ =>
              have h43 : (⟨4, (by decide : 4 < 5)⟩ : Fin 5) ≠ ⟨3, (by decide : 3 < 5)⟩ := by decide
              have hu10 : ¬ ((⟨1, by decide⟩ : Fin 2) = ⟨0, by decide⟩ ∧ (⟨2, (by decide : 2 < 5)⟩ : Fin 5) = ⟨1, (by decide : 1 < 5)⟩) := by decide
              rw [if_neg h43, if_pos rfl]; dsimp only [x]; rw [if_neg hu10]
              let _ : DecidableEq K.α := K.decEq
              by_cases h : y ⟨0, Nat.zero_lt_one⟩ ⟨4, (by decide : 4 < 5)⟩ = K.zero
              · exact h.symm
              · exfalso; exact False.elim (by have hval := congrArg Fin.val (hy _ _ h).2; cases hval)
            | ⟨0, _⟩ =>
              let _ : DecidableEq K.α := K.decEq
              by_cases h : y ⟨0, Nat.zero_lt_one⟩ ⟨0, (by decide : 0 < 5)⟩ = K.zero
              · exact h.symm
              · exfalso; exact False.elim (by have hval := congrArg Fin.val (hy _ _ h).2; cases hval)
            | ⟨1, _⟩ =>
              let _ : DecidableEq K.α := K.decEq
              by_cases h : y ⟨0, Nat.zero_lt_one⟩ ⟨1, (by decide : 1 < 5)⟩ = K.zero
              · exact h.symm
              · exfalso; exact False.elim (by have hval := congrArg Fin.val (hy _ _ h).1; cases hval)
            | ⟨2, _⟩ =>
              let _ : DecidableEq K.α := K.decEq
              by_cases h : y ⟨0, Nat.zero_lt_one⟩ ⟨2, (by decide : 2 < 5)⟩ = K.zero
              · exact h.symm
              · exfalso; exact False.elim (by have hval := congrArg Fin.val (hy _ _ h).1; cases hval)
        | ⟨2, _⟩ =>
          let x : Fin 2 -> Fin 5 -> K.α := fun u b =>
            if u = ⟨1, by decide⟩ ∧ b = ⟨2, (by decide : 2 < 5)⟩ then y ⟨0, Nat.zero_lt_one⟩ ⟨4, (by decide : 4 < 5)⟩ else K.zero
          refine ⟨x, fun u b hne => ?_, ?_⟩
          · by_cases h : u = ⟨1, (by decide : 1 < 2)⟩ ∧ b = ⟨2, (by decide : 2 < 5)⟩
            · rw [h.1, h.2]; exact ⟨rfl, rfl⟩
            · exfalso; apply hne; exact if_neg h
          · funext v d0; have hv0 : v = ⟨0, Nat.zero_lt_one⟩ := fin1_eq_zero v; subst hv0
            rw [hdf_eval]
            match d0 with
            | ⟨4, _⟩ =>
              have h43 : (⟨4, (by decide : 4 < 5)⟩ : Fin 5) ≠ ⟨3, (by decide : 3 < 5)⟩ := by decide
              rw [if_neg h43, if_pos rfl]; dsimp only [x]; rw [if_pos ⟨rfl, rfl⟩]
            | ⟨3, _⟩ =>
              have hu01 : ¬ ((⟨0, by decide⟩ : Fin 2) = ⟨1, by decide⟩ ∧ (⟨1, (by decide : 1 < 5)⟩ : Fin 5) = ⟨2, (by decide : 2 < 5)⟩) := by decide
              rw [if_pos rfl]; dsimp only [x]; rw [if_neg hu01]
              let _ : DecidableEq K.α := K.decEq
              by_cases h : y ⟨0, Nat.zero_lt_one⟩ ⟨3, (by decide : 3 < 5)⟩ = K.zero
              · exact h.symm
              · exfalso; exact False.elim (by have hval := congrArg Fin.val (hy _ _ h).2; cases hval)
            | ⟨0, _⟩ =>
              let _ : DecidableEq K.α := K.decEq
              by_cases h : y ⟨0, Nat.zero_lt_one⟩ ⟨0, (by decide : 0 < 5)⟩ = K.zero
              · exact h.symm
              · exfalso; exact False.elim (by have hval := congrArg Fin.val (hy _ _ h).2; cases hval)
            | ⟨1, _⟩ =>
              let _ : DecidableEq K.α := K.decEq
              by_cases h : y ⟨0, Nat.zero_lt_one⟩ ⟨1, (by decide : 1 < 5)⟩ = K.zero
              · exact h.symm
              · exfalso; exact False.elim (by have hval := congrArg Fin.val (hy _ _ h).1; cases hval)
            | ⟨2, _⟩ =>
              let _ : DecidableEq K.α := K.decEq
              by_cases h : y ⟨0, Nat.zero_lt_one⟩ ⟨2, (by decide : 2 < 5)⟩ = K.zero
              · exact h.symm
              · exfalso; exact False.elim (by have hval := congrArg Fin.val (hy _ _ h).1; cases hval)
      complex := fun r hr => False.elim (by omega)
      exact_mid := fun r hr => False.elim (by omega)
      exact_top := fun r _ k x hx hx0 u b => by
        have hr0 : r = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
        subst hr0
        let _ : DecidableEq K.α := K.decEq
        by_cases h : x u b = K.zero
        · exact h
        · exfalso
          have hg := hx u b h
          match u, b with
          | ⟨0, _⟩, ⟨1, _⟩ =>
            have hv := congrFun (congrFun hx0 ⟨0, Nat.zero_lt_one⟩) ⟨3, (by decide : 3 < 5)⟩
            rw [hdf_eval, if_pos rfl] at hv; exact h hv
          | ⟨1, _⟩, ⟨2, _⟩ =>
            have hv := congrFun (congrFun hx0 ⟨0, Nat.zero_lt_one⟩) ⟨4, (by decide : 4 < 5)⟩
            rw [hdf_eval, if_neg (fun h => by have hval := congrArg Fin.val h; cases hval), if_pos rfl] at hv
            exact h hv
          | ⟨0, _⟩, ⟨0, _⟩ => exact False.elim (by have hval := congrArg Fin.val hg.1; cases hval)
          | ⟨0, _⟩, ⟨2, _⟩ => exact False.elim (by have hval := congrArg Fin.val hg.1; cases hval)
          | ⟨0, _⟩, ⟨3, _⟩ => exact False.elim (by have hval := congrArg Fin.val hg.1; cases hval)
          | ⟨0, _⟩, ⟨4, _⟩ => exact False.elim (by have hval := congrArg Fin.val hg.1; cases hval)
          | ⟨1, _⟩, ⟨0, _⟩ => exact False.elim (by have hval := congrArg Fin.val hg.1; cases hval)
          | ⟨1, _⟩, ⟨1, _⟩ => exact False.elim (by have hval := congrArg Fin.val hg.1; cases hval)
          | ⟨1, _⟩, ⟨3, _⟩ => exact False.elim (by have hval := congrArg Fin.val hg.1; cases hval)
          | ⟨1, _⟩, ⟨4, _⟩ => exact False.elim (by have hval := congrArg Fin.val hg.1; cases hval)
    }
    have hlin : IsLinearlyResolved wFork RF := by
      intro r u
      match r, u with
      | ⟨0, _⟩, ⟨0, _⟩ => rfl
      | ⟨1, _⟩, ⟨0, _⟩ => rfl
      | ⟨1, _⟩, ⟨1, _⟩ => rfl
    have hgF : HasGlobalDim A 1 := by
      constructor
      · intro i
        match i with
        | ⟨0, _⟩ => exact ⟨1, Nat.le_refl 1, ⟨RF⟩⟩
        | ⟨1, _⟩ => exact ⟨0, by decide, hpd1⟩
        | ⟨2, _⟩ => exact ⟨0, by decide, hpd2⟩
      · exact ⟨⟨0, by decide⟩, ⟨RF⟩⟩
    refine ⟨A, cinvFork, wFork, hconn, hinv, hgF, ⟨RF, hlin⟩, by decide, ?_, ⟨⟨1, by decide⟩, by decide, rfl⟩⟩
    intro j _
    match j with
    | ⟨0, _⟩ => decide +revert
    | ⟨1, _⟩ => decide +revert
    | ⟨2, _⟩ => decide +revert
  · -- Part 4b: K A_4 / rad^2 with Kupisch series (2, 2, 2, 1) and gldim = 3
    rcases part2_proof K 4 (by decide +revert) ks_A4_rad2 with ⟨A, Cinv, g, hconn, hcart, hinv, _, hg, hgle, ⟨ig, hig⟩⟩
    have hcinv_eq : Cinv = cinvA4Rad2 := by
      apply intMatInv_unique hinv
      rw [hcart]
      constructor
      · funext j i
        match j, i with
        | ⟨0, _⟩, ⟨0, _⟩ => decide +revert | ⟨0, _⟩, ⟨1, _⟩ => decide +revert | ⟨0, _⟩, ⟨2, _⟩ => decide +revert | ⟨0, _⟩, ⟨3, _⟩ => decide +revert
        | ⟨1, _⟩, ⟨0, _⟩ => decide +revert | ⟨1, _⟩, ⟨1, _⟩ => decide +revert | ⟨1, _⟩, ⟨2, _⟩ => decide +revert | ⟨1, _⟩, ⟨3, _⟩ => decide +revert
        | ⟨2, _⟩, ⟨0, _⟩ => decide +revert | ⟨2, _⟩, ⟨1, _⟩ => decide +revert | ⟨2, _⟩, ⟨2, _⟩ => decide +revert | ⟨2, _⟩, ⟨3, _⟩ => decide +revert
        | ⟨3, _⟩, ⟨0, _⟩ => decide +revert | ⟨3, _⟩, ⟨1, _⟩ => decide +revert | ⟨3, _⟩, ⟨2, _⟩ => decide +revert | ⟨3, _⟩, ⟨3, _⟩ => decide +revert
      · funext j i
        match j, i with
        | ⟨0, _⟩, ⟨0, _⟩ => decide +revert | ⟨0, _⟩, ⟨1, _⟩ => decide +revert | ⟨0, _⟩, ⟨2, _⟩ => decide +revert | ⟨0, _⟩, ⟨3, _⟩ => decide +revert
        | ⟨1, _⟩, ⟨0, _⟩ => decide +revert | ⟨1, _⟩, ⟨1, _⟩ => decide +revert | ⟨1, _⟩, ⟨2, _⟩ => decide +revert | ⟨1, _⟩, ⟨3, _⟩ => decide +revert
        | ⟨2, _⟩, ⟨0, _⟩ => decide +revert | ⟨2, _⟩, ⟨1, _⟩ => decide +revert | ⟨2, _⟩, ⟨2, _⟩ => decide +revert | ⟨2, _⟩, ⟨3, _⟩ => decide +revert
        | ⟨3, _⟩, ⟨0, _⟩ => decide +revert | ⟨3, _⟩, ⟨1, _⟩ => decide +revert | ⟨3, _⟩, ⟨2, _⟩ => decide +revert | ⟨3, _⟩, ⟨3, _⟩ => decide +revert
    have hcol0 : colSupport 4 Cinv ⟨0, by decide⟩ - 1 = 3 := by rw [hcinv_eq]; decide
    have hcol1 : colSupport 4 Cinv ⟨1, by decide⟩ - 1 = 2 := by rw [hcinv_eq]; decide
    have hcol2 : colSupport 4 Cinv ⟨2, by decide⟩ - 1 = 1 := by rw [hcinv_eq]; decide
    have hcol3 : colSupport 4 Cinv ⟨3, (by decide : 3 < 4)⟩ - 1 = 0 := by rw [hcinv_eq]; decide
    have hg3 : g = 3 := by
      have hge : 3 ≤ g := by rw [← hcol0]; exact hgle ⟨0, by decide⟩
      have hle : g ≤ 3 := by
        rw [← hig]
        match ig with
        | ⟨0, _⟩ => omega
        | ⟨1, _⟩ => omega
        | ⟨2, _⟩ => omega
        | ⟨3, _⟩ => omega
      omega
    rw [hg3] at hg
    exact ⟨ks_A4_rad2, A, Cinv, hconn, hcart, hinv, hg, hcol0⟩

theorem main_proof : type_of% @OMA.S_mo_500733.main :=
  ⟨part1_proof, part2_proof, part3_proof, part4_proof⟩

end OMA.P_mo_500733

theorem OMA.solution : type_of% @OMA.S_mo_500733.main :=
  OMA.P_mo_500733.main_proof
