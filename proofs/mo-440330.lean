import OMAStatements.S_mo_440330

namespace OMA.P_mo_440330

open OMA.S_mo_440330

/-! ### Part 0: Field algebra toolkit over arbitrary `FieldData K` -/

section FieldOps

variable {K : Type} (F : FieldData K)

private theorem add_zero (a : K) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

private theorem add_right_neg (a : K) : F.add a (F.neg a) = F.zero := by
  rw [F.add_comm, F.add_left_neg]

private theorem add_left_cancel {a b c : K} (h : F.add a b = F.add a c) : b = c := by
  have h1 := congrArg (F.add (F.neg a)) h
  rw [← F.add_assoc, ← F.add_assoc, F.add_left_neg, F.zero_add, F.zero_add] at h1
  exact h1

private theorem add_right_cancel {a b c : K} (h : F.add a c = F.add b c) : a = b := by
  rw [F.add_comm a c, F.add_comm b c] at h
  exact add_left_cancel F h

private theorem neg_eq_of_add_eq_zero {a b : K} (h : F.add a b = F.zero) : F.neg a = b := by
  apply add_left_cancel F (a := a)
  rw [add_right_neg F, h]

private theorem neg_zero : F.neg F.zero = F.zero :=
  neg_eq_of_add_eq_zero F (F.zero_add F.zero)

private theorem neg_neg (a : K) : F.neg (F.neg a) = a :=
  neg_eq_of_add_eq_zero F (F.add_left_neg a)

private theorem neg_add (a b : K) : F.neg (F.add a b) = F.add (F.neg a) (F.neg b) := by
  apply neg_eq_of_add_eq_zero F
  rw [F.add_assoc, ← F.add_assoc b (F.neg a), F.add_comm b (F.neg a), F.add_assoc (F.neg a),
      add_right_neg F, add_zero F, add_right_neg F]

private theorem mul_one (a : K) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

private theorem right_distrib (a b c : K) : F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

private theorem mul_zero (a : K) : F.mul a F.zero = F.zero := by
  apply add_left_cancel F (a := F.mul a F.zero)
  rw [← F.left_distrib, F.zero_add, add_zero F]

private theorem zero_mul (a : K) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, mul_zero F]

private theorem mul_neg (a b : K) : F.mul a (F.neg b) = F.neg (F.mul a b) := by
  symm
  apply neg_eq_of_add_eq_zero F
  rw [← F.left_distrib, add_right_neg F, mul_zero F]

private theorem neg_mul (a b : K) : F.mul (F.neg a) b = F.neg (F.mul a b) := by
  rw [F.mul_comm, mul_neg F, F.mul_comm]

private theorem neg_mul_neg (a b : K) : F.mul (F.neg a) (F.neg b) = F.mul a b := by
  rw [neg_mul F, mul_neg F, neg_neg F]

private theorem sub_self (a : K) : subK F a a = F.zero :=
  add_right_neg F a

private theorem sub_zero (a : K) : subK F a F.zero = a := by
  simp only [subK, neg_zero F, add_zero F]

private theorem zero_sub (a : K) : subK F F.zero a = F.neg a := by
  simp only [subK, F.zero_add]

private theorem sub_eq_zero {a b : K} : subK F a b = F.zero ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun t => F.add t b) h
    simp only [subK] at h1
    rw [F.add_assoc, F.add_left_neg, add_zero F, F.zero_add] at h1
    exact h1
  · intro h; subst h; exact sub_self F a

private theorem mul_sub (a b c : K) : F.mul a (subK F b c) = subK F (F.mul a b) (F.mul a c) := by
  simp only [subK, F.left_distrib, mul_neg F]

private theorem sub_mul (a b c : K) : F.mul (subK F a b) c = subK F (F.mul a c) (F.mul b c) := by
  simp only [subK, right_distrib F, neg_mul F]

private theorem inv_mul_cancel {a : K} (ha : a ≠ F.zero) : F.mul (F.inv a) a = F.one := by
  rw [F.mul_comm, F.mul_inv_cancel a ha]

private theorem mul_eq_zero {a b : K} (h : F.mul a b = F.zero) : a = F.zero ∨ b = F.zero := by
  by_cases ha : a = F.zero
  · exact Or.inl ha
  · right
    have h1 := congrArg (F.mul (F.inv a)) h
    rw [← F.mul_assoc, inv_mul_cancel F ha, F.one_mul, mul_zero F] at h1
    exact h1

private theorem mul_left_cancel {a b c : K} (ha : a ≠ F.zero) (h : F.mul a b = F.mul a c) : b = c := by
  have h1 := congrArg (F.mul (F.inv a)) h
  rw [← F.mul_assoc, ← F.mul_assoc, inv_mul_cancel F ha, F.one_mul, F.one_mul] at h1
  exact h1

private theorem mul_right_cancel {a b c : K} (hc : c ≠ F.zero) (h : F.mul a c = F.mul b c) : a = b := by
  rw [F.mul_comm a c, F.mul_comm b c] at h
  exact mul_left_cancel F hc h

private theorem powK_ne_zero {x : K} (hx : x ≠ F.zero) (n : Nat) : powK F x n ≠ F.zero := by
  induction n with
  | zero => exact F.one_ne_zero
  | succ m ih =>
    intro h
    rcases mul_eq_zero F h with h1 | h2
    · exact hx h1
    · exact ih h2

private theorem add_swap_mid (a b c d : K) :
    F.add (F.add a b) (F.add c d) = F.add (F.add a c) (F.add b d) := by
  rw [F.add_assoc a b, ← F.add_assoc b c d, F.add_comm b c, F.add_assoc c b d, ← F.add_assoc a c]

private theorem add_cancel_inner (a b c : K) :
    F.add (F.add a b) (F.add (F.neg b) c) = F.add a c := by
  rw [F.add_assoc a b, ← F.add_assoc b (F.neg b) c, add_right_neg F, F.zero_add]

private theorem add_cancel_inner_neg (a b c : K) :
    F.add (F.add a (F.neg b)) (F.add b c) = F.add a c := by
  rw [F.add_assoc a (F.neg b), ← F.add_assoc (F.neg b) b c, F.add_left_neg, F.zero_add]

private theorem mul_outer_swap (a b c : K) :
    F.mul a (F.mul c b) = F.mul b (F.mul c a) := by
  rw [← F.mul_assoc, F.mul_comm a c, F.mul_assoc, F.mul_comm a b,
      ← F.mul_assoc, F.mul_comm c b, F.mul_assoc]

private theorem cycle3_cancel (p q r : K) :
    F.add (F.add (F.add p (F.neg q)) (F.add r (F.neg p))) (F.add q (F.neg r)) = F.zero := by
  rw [F.add_comm p (F.neg q), F.add_comm r (F.neg p), add_cancel_inner F,
      F.add_comm (F.neg q) r, F.add_comm q (F.neg r), add_swap_mid F,
      add_right_neg F, F.add_left_neg, F.zero_add]

private theorem mul_swap_mid (a b c d : K) :
    F.mul (F.mul a b) (F.mul c d) = F.mul (F.mul a c) (F.mul b d) := by
  rw [F.mul_assoc a b, ← F.mul_assoc b c d, F.mul_comm b c, F.mul_assoc c b d, ← F.mul_assoc a c]

private theorem sumFin_congr {n : Nat} {g1 g2 : Fin n → K} (h : ∀ i, g1 i = g2 i) :
    sumFin F g1 = sumFin F g2 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun i => h i.castSucc), h (Fin.last m)]

private theorem sumFin_add {n : Nat} (g1 g2 : Fin n → K) :
    sumFin F (fun i => F.add (g1 i) (g2 i)) = F.add (sumFin F g1) (sumFin F g2) := by
  induction n with
  | zero => simp only [sumFin, F.zero_add]
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun i => g1 i.castSucc) (fun i => g2 i.castSucc), add_swap_mid F]

private theorem sumFin_zero {n : Nat} : sumFin F (fun _ : Fin n => F.zero) = F.zero := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [sumFin, ih, F.zero_add]

private theorem sumFin_eq_zero_of_all_zero {n : Nat} {g : Fin n → K} (h : ∀ i, g i = F.zero) :
    sumFin F g = F.zero := by
  rw [sumFin_congr F h, sumFin_zero F]

private theorem sumFin_split_first {n : Nat} (g : Fin (n + 1) → K) :
    sumFin F g = F.add (g ⟨0, Nat.zero_lt_succ n⟩) (sumFin F (fun i : Fin n => g i.succ)) := by
  induction n with
  | zero =>
    simp only [sumFin, F.zero_add, add_zero F]
    rfl
  | succ m ih =>
    have hstep : sumFin F g = F.add (sumFin F (fun i : Fin (m + 1) => g i.castSucc)) (g (Fin.last (m + 1))) := rfl
    have hstep2 : sumFin F (fun i : Fin (m + 1) => g i.succ) =
        F.add (sumFin F (fun i : Fin m => g i.castSucc.succ)) (g (Fin.last m).succ) := rfl
    rw [hstep, ih (fun i => g i.castSucc), F.add_assoc, hstep2]
    rfl

end FieldOps

/-! ### Part 1: Characteristic-free exact binary-form factor theorem -/

section FactorTheorem

variable {K : Type} (F : FieldData K)

private theorem sumFin_telescope (n : Nat) (h : Fin (n + 1) → K) :
    sumFin F (fun i : Fin n => subK F (h i.castSucc) (h i.succ)) =
      subK F (h ⟨0, Nat.zero_lt_succ n⟩) (h (Fin.last n)) := by
  induction n with
  | zero =>
    simp only [sumFin]
    symm
    exact sub_self F (h ⟨0, Nat.zero_lt_succ 0⟩)
  | succ m ih =>
    simp only [sumFin]
    have hpre : sumFin F (fun i : Fin m => subK F (h i.castSucc.castSucc) (h i.castSucc.succ)) =
        sumFin F (fun i : Fin m => subK F (h i.castSucc.castSucc) (h i.succ.castSucc)) := by
      apply sumFin_congr F
      intro i
      have hi : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
      rw [hi]
    rw [hpre, ih (fun i => h i.castSucc)]
    simp only [subK]
    rw [F.add_assoc, ← F.add_assoc (F.neg (h (Fin.last m).castSucc)),
        F.add_left_neg, F.zero_add]
    have hlast_succ : (Fin.last m).succ = Fin.last (m + 1) := Fin.ext rfl
    rw [hlast_succ]
    rfl

private theorem evalForm_mulLinear {d : Nat} (x0 y0 : K) (q : BinaryForm K d) :
    evalForm F (mulLinear F x0 y0 q) x0 y0 = F.zero := by
  -- Define the telescoping sequence `t : Fin (d + 3) → K`
  -- `t 0 = 0`, `t (k + 1) = q k * x0^(d + 1 - k) * y0^(k + 1)` for `k ≤ d`, `t (d + 2) = 0`.
  -- Wait: use `t (k) = if k = 0 then 0 else if k = d + 2 then 0 else q (k-1) * x0^(d+2-k) * y0^k`
  let t : Fin (d + 3) → K := fun k =>
    if h0 : k.val = 0 then F.zero
    else if hlast : k.val = d + 2 then F.zero
    else F.mul (q ⟨k.val - 1, by omega⟩)
           (F.mul (powK F x0 (d + 2 - k.val)) (powK F y0 k.val))
  have hterm : ∀ k : Fin (d + 2),
      F.mul (mulLinear F x0 y0 q k) (F.mul (powK F x0 (d + 1 - k.val)) (powK F y0 k.val)) =
      subK F (t k.succ) (t k.castSucc) := by
    intro k
    dsimp only [mulLinear, t]
    by_cases h0 : k.val = 0
    · have h10 : ¬ (0 + 1 = 0) := by omega
      have h1last : ¬ (0 + 1 = d + 2) := by omega
      simp only [Fin.val_succ, Fin.val_castSucc, h0, h10, h1last, ↓reduceDIte, sub_zero F]
      have hsub1 : d + 2 - (0 + 1) = d + 1 - 0 := by omega
      have hsub2 : 0 + 1 - 1 = 0 := rfl
      simp only [hsub1, hsub2, powK, mul_one F]
      rw [F.mul_comm y0 (q ⟨0, Nat.zero_lt_succ d⟩), F.mul_assoc]
      congr 1
      rw [F.mul_comm y0]
    · by_cases hd : k.val = d + 1
      · have hd0 : ¬ (d + 1 = 0) := Nat.succ_ne_zero d
        have hdlast : ¬ (d + 1 = d + 2) := by omega
        have hslast : d + 1 + 1 = d + 2 := rfl
        have hs0 : ¬ (d + 1 + 1 = 0) := Nat.succ_ne_zero (d + 1)
        simp only [Fin.val_succ, Fin.val_castSucc, hd, hd0, hdlast, hslast, hs0, ↓reduceDIte,
                   zero_sub F]
        have hsub1 : d + 1 - (d + 1) = 0 := Nat.sub_self (d + 1)
        have hsub2 : d + 2 - (d + 1) = 1 := by omega
        have hsub3 : d + 1 - 1 = d := Nat.add_sub_cancel d 1
        simp only [hsub1, hsub2, hsub3, powK, F.one_mul, mul_one F]
        rw [neg_mul F, F.mul_comm x0 (q ⟨d, Nat.lt_succ_self d⟩), F.mul_assoc]
      · have hs0 : ¬ (k.val + 1 = 0) := by omega
        have hslast : ¬ (k.val + 1 = d + 2) := by omega
        have hclast : ¬ (k.val = d + 2) := by omega
        simp only [h0, hd, ↓reduceDIte, Fin.val_succ, hs0, hslast, Fin.val_castSucc, hclast]
        rw [sub_mul F]
        congr 1
        · have hsub1 : k.val + 1 - 1 = k.val := Nat.add_sub_cancel k.val 1
          have hsub2 : d + 2 - (k.val + 1) = d + 1 - k.val := by omega
          simp only [hsub1, hsub2, powK]
          rw [F.mul_comm y0 (q ⟨k.val, by omega⟩), F.mul_assoc]
          congr 1
          rw [← F.mul_assoc y0, F.mul_comm y0 (powK F x0 (d + 1 - k.val)), F.mul_assoc]
        · have hsub2 : d + 2 - k.val = (d + 1 - k.val) + 1 := by omega
          simp only [hsub2, powK]
          rw [F.mul_comm x0 (q ⟨k.val - 1, by omega⟩), F.mul_assoc, F.mul_assoc]
  -- Negate the telescope: `sum (t (k+1) - t k) = t (d+2) - t 0 = 0 - 0 = 0`
  have hneg : sumFin F (fun k : Fin (d + 2) => subK F (t k.succ) (t k.castSucc)) = F.zero := by
    have htele := sumFin_telescope F (d + 2) t
    have ht0 : t ⟨0, Nat.zero_lt_succ (d + 2)⟩ = F.zero := by simp [t]
    have htl : t (Fin.last (d + 2)) = F.zero := by simp [t]
    rw [ht0, htl, sub_self F] at htele
    have hsum_neg :
        F.add (sumFin F (fun k : Fin (d + 2) => subK F (t k.castSucc) (t k.succ)))
              (sumFin F (fun k : Fin (d + 2) => subK F (t k.succ) (t k.castSucc))) = F.zero := by
      rw [← sumFin_add F]
      apply sumFin_eq_zero_of_all_zero F
      intro k
      simp only [subK]
      rw [add_swap_mid F, add_cancel_inner F, add_right_neg F]
    rw [htele, F.zero_add] at hsum_neg
    exact hsum_neg
  simp only [evalForm]
  rw [sumFin_congr F hterm]
  exact hneg

private theorem mulLinear_unique_y {d : Nat} {x0 y0 : K} (hy : y0 ≠ F.zero)
    (q1 q2 : BinaryForm K d)
    (h : ∀ i, mulLinear F x0 y0 q1 i = mulLinear F x0 y0 q2 i) :
    ∀ j : Fin (d + 1), q1 j = q2 j := by
  have aux : ∀ k (hk : k < d + 1), q1 ⟨k, hk⟩ = q2 ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0 := h ⟨0, Nat.zero_lt_succ (d + 1)⟩
      simp only [mulLinear, ↓reduceDIte] at h0
      exact mul_left_cancel F hy h0
    | succ m ih =>
      intro hk
      have hm : m < d + 1 := by omega
      have ihm := ih hm
      have h1 := h ⟨m + 1, by omega⟩
      have hne0 : ¬ (m + 1 = 0) := by omega
      have hned : ¬ (m + 1 = d + 1) := by omega
      simp only [mulLinear, hne0, hned, ↓reduceDIte] at h1
      have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
      simp only [hsub, ihm] at h1
      simp only [subK] at h1
      exact mul_left_cancel F hy (add_right_cancel F h1)
  intro j
  exact aux j.val j.isLt

private theorem mulLinear_unique_x {d : Nat} {x0 y0 : K} (hx : x0 ≠ F.zero)
    (q1 q2 : BinaryForm K d)
    (h : ∀ i, mulLinear F x0 y0 q1 i = mulLinear F x0 y0 q2 i) :
    ∀ j : Fin (d + 1), q1 j = q2 j := by
  have aux : ∀ r (hr : r ≤ d), q1 ⟨d - r, by omega⟩ = q2 ⟨d - r, by omega⟩ := by
    intro r
    induction r with
    | zero =>
      intro _
      have hlast := h ⟨d + 1, Nat.lt_succ_self (d + 1)⟩
      have hne0 : ¬ (d + 1 = 0) := by omega
      simp only [mulLinear, hne0, ↓reduceDIte] at hlast
      have h1 := congrArg F.neg hlast
      rw [neg_neg F, neg_neg F] at h1
      have h2 := mul_left_cancel F hx h1
      simpa [Nat.sub_zero] using h2
    | succ m ih =>
      intro hr
      have hm : m ≤ d := by omega
      have ihm := ih hm
      have h1 := h ⟨d - m, by omega⟩
      have hne0 : ¬ (d - m = 0) := by omega
      have hned : ¬ (d - m = d + 1) := by omega
      simp only [mulLinear, hne0, hned, ↓reduceDIte] at h1
      have hidx : d - m - 1 = d - (m + 1) := by omega
      simp only [hidx, ihm] at h1
      simp only [subK] at h1
      have h2 := add_left_cancel F h1
      have h3 := congrArg F.neg h2
      rw [neg_neg F, neg_neg F] at h3
      exact mul_left_cancel F hx h3
  intro j
  have hr : d - j.val ≤ d := by omega
  have heq : d - (d - j.val) = j.val := by omega
  have hres := aux (d - j.val) hr
  simpa [heq] using hres

private def hornerUp {d : Nat} (x0 y0 : K) (f : BinaryForm K (d + 1)) : Nat → K
  | 0 => F.mul (F.inv y0) (f ⟨0, Nat.zero_lt_succ (d + 1)⟩)
  | k + 1 =>
    if hk : k + 1 < d + 2 then
      F.mul (F.inv y0) (F.add (f ⟨k + 1, hk⟩) (F.mul x0 (hornerUp x0 y0 f k)))
    else F.zero

private theorem mulLinear_exists_y {d : Nat} {x0 y0 : K} (hy : y0 ≠ F.zero)
    (f : BinaryForm K (d + 1)) (hf : evalForm F f x0 y0 = F.zero) :
    ∃ q : BinaryForm K d, ∀ i, f i = mulLinear F x0 y0 q i := by
  let q : BinaryForm K d := fun k => hornerUp F x0 y0 f k.val
  refine ⟨q, ?_⟩
  have hprefix : ∀ i : Fin (d + 1), f i.castSucc = mulLinear F x0 y0 q i.castSucc := by
    intro i
    dsimp only [mulLinear, q]
    by_cases h0 : i.val = 0
    · simp only [Fin.val_castSucc, h0, ↓reduceDIte, hornerUp]
      rw [← F.mul_assoc, F.mul_inv_cancel y0 hy, F.one_mul]
      have hfi : i.castSucc = ⟨0, Nat.zero_lt_succ (d + 1)⟩ := Fin.ext h0
      rw [hfi]
    · have hne : ¬ (i.val = d + 1) := by omega
      simp only [Fin.val_castSucc, h0, hne, ↓reduceDIte]
      obtain ⟨m, hm⟩ : ∃ m, i.val = m + 1 := ⟨i.val - 1, by omega⟩
      have hlt : m + 1 < d + 2 := by omega
      simp only [hm, Nat.add_sub_cancel, hornerUp, hlt, ↓reduceDIte]
      rw [← F.mul_assoc, F.mul_inv_cancel y0 hy, F.one_mul]
      simp only [subK]
      rw [F.add_assoc, add_right_neg F, add_zero F]
      have hfi : i.castSucc = ⟨m + 1, hlt⟩ := Fin.ext hm
      rw [hfi]
  have hlast : f (Fin.last (d + 1)) = mulLinear F x0 y0 q (Fin.last (d + 1)) := by
    have he1 : evalForm F f x0 y0 = evalForm F (mulLinear F x0 y0 q) x0 y0 := by
      rw [hf, evalForm_mulLinear F]
    have hstep : ∀ g : Fin (d + 2) → K,
        sumFin F g = F.add (sumFin F (fun i : Fin (d + 1) => g i.castSucc)) (g (Fin.last (d + 1))) :=
      fun _ => rfl
    unfold evalForm at he1
    rw [hstep, hstep] at he1
    have hpre_sum :
        sumFin F (fun i : Fin (d + 1) =>
          F.mul (f i.castSucc) (F.mul (powK F x0 (d + 1 - i.castSucc.val)) (powK F y0 i.castSucc.val))) =
        sumFin F (fun i : Fin (d + 1) =>
          F.mul (mulLinear F x0 y0 q i.castSucc) (F.mul (powK F x0 (d + 1 - i.castSucc.val)) (powK F y0 i.castSucc.val))) := by
      apply sumFin_congr F
      intro i
      rw [hprefix i]
    rw [hpre_sum] at he1
    have hlast_mul := add_left_cancel F he1
    have hsub : d + 1 - (d + 1) = 0 := Nat.sub_self (d + 1)
    simp only [Fin.val_last, hsub, powK, F.one_mul] at hlast_mul
    exact mul_right_cancel F (powK_ne_zero F hy (d + 1)) hlast_mul
  intro i
  by_cases hi : i.val < d + 1
  · exact hprefix ⟨i.val, hi⟩
  · have heq : i = Fin.last (d + 1) := Fin.ext (by simp only [Fin.val_last]; omega)
    rw [heq]
    exact hlast

private def hornerDown {d : Nat} (x0 y0 : K) (f : BinaryForm K (d + 1)) : Nat → K
  | 0 => F.mul (F.inv x0) (F.neg (f ⟨d + 1, Nat.lt_succ_self (d + 1)⟩))
  | r + 1 =>
    if hr : d - r < d + 2 then
      F.mul (F.inv x0) (subK F (F.mul y0 (hornerDown x0 y0 f r)) (f ⟨d - r, hr⟩))
    else F.zero

private theorem mulLinear_exists_x {d : Nat} {x0 y0 : K} (hx : x0 ≠ F.zero)
    (f : BinaryForm K (d + 1)) (hf : evalForm F f x0 y0 = F.zero) :
    ∃ q : BinaryForm K d, ∀ i, f i = mulLinear F x0 y0 q i := by
  let q : BinaryForm K d := fun k => hornerDown F x0 y0 f (d - k.val)
  refine ⟨q, ?_⟩
  have htail : ∀ i : Fin (d + 1), f i.succ = mulLinear F x0 y0 q i.succ := by
    intro i
    dsimp only [mulLinear, q]
    have hne0 : ¬ (i.val + 1 = 0) := by omega
    by_cases hd : i.val + 1 = d + 1
    · simp only [Fin.val_succ, hd, Nat.succ_ne_zero, ↓reduceDIte, Nat.sub_self, hornerDown]
      rw [← F.mul_assoc, F.mul_inv_cancel x0 hx, F.one_mul, neg_neg F]
      have hfi : i.succ = ⟨d + 1, Nat.lt_succ_self (d + 1)⟩ := Fin.ext hd
      rw [hfi]
    · simp only [Fin.val_succ, hne0, hd, ↓reduceDIte]
      have hsub1 : i.val + 1 - 1 = i.val := Nat.add_sub_cancel i.val 1
      have hstep : d - i.val = (d - (i.val + 1)) + 1 := by omega
      have hlt : d - (d - (i.val + 1)) < d + 2 := by omega
      simp only [hsub1, hstep, hornerDown, hlt, ↓reduceDIte]
      rw [← F.mul_assoc, F.mul_inv_cancel x0 hx, F.one_mul]
      simp only [subK]
      rw [neg_add F, neg_neg F, F.add_comm (F.neg (F.mul y0 _)), ← F.add_assoc,
          F.add_comm (F.mul y0 _) (f _), F.add_assoc, add_right_neg F, add_zero F]
      have hfi : i.succ = ⟨d - (d - (i.val + 1)), hlt⟩ := Fin.ext (by simp only [Fin.val_succ]; omega)
      rw [hfi]
  have hfirst : f ⟨0, Nat.zero_lt_succ (d + 1)⟩ = mulLinear F x0 y0 q ⟨0, Nat.zero_lt_succ (d + 1)⟩ := by
    have he1 : evalForm F f x0 y0 = evalForm F (mulLinear F x0 y0 q) x0 y0 := by
      rw [hf, evalForm_mulLinear F]
    simp only [evalForm] at he1
    rw [sumFin_split_first F (fun k : Fin (d + 2) => F.mul (f k) (F.mul (powK F x0 (d + 1 - k.val)) (powK F y0 k.val))),
        sumFin_split_first F (fun k : Fin (d + 2) => F.mul (mulLinear F x0 y0 q k) (F.mul (powK F x0 (d + 1 - k.val)) (powK F y0 k.val)))] at he1
    have htail_sum :
        sumFin F (fun i : Fin (d + 1) =>
          F.mul (f i.succ) (F.mul (powK F x0 (d + 1 - i.succ.val)) (powK F y0 i.succ.val))) =
        sumFin F (fun i : Fin (d + 1) =>
          F.mul (mulLinear F x0 y0 q i.succ) (F.mul (powK F x0 (d + 1 - i.succ.val)) (powK F y0 i.succ.val))) := by
      apply sumFin_congr F
      intro i
      rw [htail i]
    rw [htail_sum] at he1
    have h0_mul := add_right_cancel F he1
    simp only [Nat.sub_zero, powK, mul_one F] at h0_mul
    exact mul_right_cancel F (powK_ne_zero F hx (d + 1)) h0_mul
  intro i
  by_cases hi : i.val = 0
  · have heq : i = ⟨0, Nat.zero_lt_succ (d + 1)⟩ := Fin.ext hi
    rw [heq]
    exact hfirst
  · have hlt : i.val - 1 < d + 1 := by omega
    have heq : i = (⟨i.val - 1, hlt⟩ : Fin (d + 1)).succ := Fin.ext (by simp only [Fin.val_succ]; omega)
    rw [heq]
    exact htail ⟨i.val - 1, hlt⟩

private theorem part1_factor_theorem (d : Nat) (x0 y0 : K) (hne : x0 ≠ F.zero ∨ y0 ≠ F.zero) :
    (∀ q : BinaryForm K d, evalForm F (mulLinear F x0 y0 q) x0 y0 = F.zero) ∧
    (∀ q1 q2 : BinaryForm K d,
      (∀ i, mulLinear F x0 y0 q1 i = mulLinear F x0 y0 q2 i) → ∀ j, q1 j = q2 j) ∧
    (∀ f : BinaryForm K (d + 1), evalForm F f x0 y0 = F.zero →
      ∃ q : BinaryForm K d, ∀ i, f i = mulLinear F x0 y0 q i) := by
  refine ⟨fun q => evalForm_mulLinear F x0 y0 q, ?_, ?_⟩
  · intro q1 q2 h
    rcases hne with hx | hy
    · exact mulLinear_unique_x F hx q1 q2 h
    · exact mulLinear_unique_y F hy q1 q2 h
  · intro f hf
    rcases hne with hx | hy
    · exact mulLinear_exists_x F hx f hf
    · exact mulLinear_exists_y F hy f hf

end FactorTheorem

/-! ### Part 2: Explicit affine cell stratification of `R_tilde_{d,e}` -/

private theorem sumNat_mul_left (c n : Nat) (g : Nat → Nat) :
    sumNat n (fun k => c * g k) = c * sumNat n g := by
  induction n with
  | zero => simp [sumNat]
  | succ m ih => simp only [sumNat, ih, Nat.mul_add]

private theorem sumNat_mul_right (n c : Nat) (g : Nat → Nat) :
    sumNat n (fun k => g k * c) = sumNat n g * c := by
  induction n with
  | zero => simp [sumNat]
  | succ m ih => simp only [sumNat, ih, Nat.add_mul]

private theorem geomSum_one (n : Nat) : geomSum 1 n = n := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [geomSum, sumNat, Nat.one_pow] at ih ⊢; omega

private theorem cellWeightPoly_eq (d e q : Nat) :
    cellWeightPoly d e q = (1 + q) * geomSum q d * geomSum q e := by
  have hinner : ∀ a b,
      sumNat e (fun c => q ^ ((1 - a) + b + c)) = q ^ ((1 - a) + b) * geomSum q e := by
    intro a b
    have hcongr : ∀ n, sumNat n (fun c => q ^ ((1 - a) + b + c)) =
        sumNat n (fun c => q ^ ((1 - a) + b) * q ^ c) := by
      intro n
      induction n with
      | zero => rfl
      | succ m ih => simp only [sumNat]; rw [ih, Nat.pow_add q ((1 - a) + b) m]
    rw [hcongr e, sumNat_mul_left]
    rfl
  have hmid : ∀ a,
      sumNat d (fun b => sumNat e (fun c => q ^ ((1 - a) + b + c))) =
      q ^ (1 - a) * geomSum q d * geomSum q e := by
    intro a
    have h1 : ∀ n, sumNat n (fun b => sumNat e (fun c => q ^ ((1 - a) + b + c))) =
        sumNat n (fun b => q ^ (1 - a) * q ^ b * geomSum q e) := by
      intro n
      induction n with
      | zero => rfl
      | succ m ih => simp only [sumNat]; rw [ih, hinner, Nat.pow_add]
    rw [h1 d, sumNat_mul_right, sumNat_mul_left]
    rfl
  simp only [cellWeightPoly, sumNat, hmid]
  simp only [Nat.zero_add, Nat.sub_zero, Nat.sub_self, Nat.pow_one, Nat.pow_zero, Nat.one_mul]
  rw [Nat.add_comm (q * geomSum q d * geomSum q e), ← Nat.add_mul]
  have h1q : geomSum q d + q * geomSum q d = (1 + q) * geomSum q d := by
    rw [Nat.add_mul, Nat.one_mul]
  rw [h1q]

private theorem part2_cell_stratification (d e q : Nat) :
    cellWeightPoly d e q = (1 + q) * geomSum q d * geomSum q e ∧
    cellWeightPoly d e 1 = 2 * d * e := by
  refine ⟨cellWeightPoly_eq d e q, ?_⟩
  rw [cellWeightPoly_eq d e 1, geomSum_one, geomSum_one]

/-! ### Part 3, 4, 5: Concrete `(d, e) = (2, 2)` Sylvester resultant, singular locus & birationality -/

section QuadResultant

variable {K : Type} (F : FieldData K)

private theorem evalForm2 (f : BinaryForm K 2) (x y : K) :
    evalForm F f x y =
      F.add (F.add (F.mul (f 0) (F.mul x x)) (F.mul (f 1) (F.mul x y))) (F.mul (f 2) (F.mul y y)) := by
  simp only [evalForm, sumFin, F.zero_add, Fin.val_castSucc, Fin.val_last]
  have i0 : (Fin.last 0).castSucc.castSucc = (0 : Fin 3) := rfl
  have i1 : (Fin.last 1).castSucc = (1 : Fin 3) := rfl
  have i2 : (Fin.last 2) = (2 : Fin 3) := rfl
  rw [i0, i1, i2]
  simp only [Nat.sub_self, powK, mul_one F, F.one_mul]

private theorem evalForm1 (f : BinaryForm K 1) (x y : K) :
    evalForm F f x y = F.add (F.mul (f 0) x) (F.mul (f 1) y) := by
  simp only [evalForm, sumFin, F.zero_add, Fin.val_castSucc, Fin.val_last]
  have i0 : (Fin.last 0).castSucc = (0 : Fin 2) := rfl
  have i1 : (Fin.last 1) = (1 : Fin 2) := rfl
  rw [i0, i1]
  simp only [Nat.sub_self, powK, mul_one F, F.one_mul]

private theorem mulLinear1_0 (x0 y0 : K) (u : BinaryForm K 1) :
    mulLinear F x0 y0 u 0 = F.mul y0 (u 0) := rfl

private theorem mulLinear1_1 (x0 y0 : K) (u : BinaryForm K 1) :
    mulLinear F x0 y0 u 1 = subK F (F.mul y0 (u 1)) (F.mul x0 (u 0)) := rfl

private theorem mulLinear1_2 (x0 y0 : K) (u : BinaryForm K 1) :
    mulLinear F x0 y0 u 2 = F.neg (F.mul x0 (u 1)) := rfl

private theorem veronese_minors (x0 y0 : K) (u v : BinaryForm K 1) :
    let f := mulLinear F x0 y0 u
    let g := mulLinear F x0 y0 v
    let delta := subK F (F.mul (u 0) (v 1)) (F.mul (u 1) (v 0))
    minor0 F f g = F.mul delta (F.mul x0 x0) ∧
    minor1 F f g = F.mul delta (F.mul x0 y0) ∧
    minor2 F f g = F.mul delta (F.mul y0 y0) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · -- minor0 = (y0*u1 - x0*u0)*(-x0*v1) - (-x0*u1)*(y0*v1 - x0*v0)
    simp only [minor0, mulLinear1_1, mulLinear1_2]
    rw [sub_mul F, mul_sub F, mul_neg F, mul_neg F, neg_mul F, neg_mul F]
    simp only [subK]
    rw [neg_neg F, neg_add F, neg_neg F, neg_neg F]
    -- `(-(y0*u1*(x0*v1)) + x0*u0*(x0*v1)) + (x0*u1*(y0*v1) + -(x0*u1*(x0*v0)))`
    have hc : F.mul (F.mul y0 (u 1)) (F.mul x0 (v 1)) = F.mul (F.mul x0 (u 1)) (F.mul y0 (v 1)) := by
      rw [mul_swap_mid F y0 (u 1) x0 (v 1), mul_swap_mid F x0 (u 1) y0 (v 1), F.mul_comm y0 x0]
    rw [hc, F.add_comm (F.neg (F.mul (F.mul x0 (u 1)) (F.mul y0 (v 1)))),
        add_cancel_inner_neg F]
    rw [right_distrib F, neg_mul F]
    congr 1
    · rw [mul_swap_mid F x0 (u 0) x0 (v 1), F.mul_comm (F.mul x0 x0)]
    · congr 1
      rw [mul_swap_mid F x0 (u 1) x0 (v 0), F.mul_comm (F.mul x0 x0)]
  · -- minor1 = (-x0*u1)*(y0*v0) - (y0*u0)*(-x0*v1)
    simp only [minor1, mulLinear1_0, mulLinear1_2]
    rw [neg_mul F, mul_neg F, subK, neg_neg F, F.add_comm]
    rw [sub_mul F, subK]
    congr 1
    · rw [mul_swap_mid F y0 (u 0) x0 (v 1), F.mul_comm y0 x0, F.mul_comm (F.mul x0 y0)]
    · congr 1
      rw [mul_swap_mid F x0 (u 1) y0 (v 0), F.mul_comm (F.mul x0 y0)]
  · -- minor2 = (y0*u0)*(y0*v1 - x0*v0) - (y0*u1 - x0*u0)*(y0*v0)
    simp only [minor2, mulLinear1_0, mulLinear1_1]
    rw [mul_sub F, sub_mul F, subK, subK, subK, neg_add F, neg_neg F]
    have hc : F.mul (F.mul y0 (u 0)) (F.mul x0 (v 0)) = F.mul (F.mul x0 (u 0)) (F.mul y0 (v 0)) := by
      rw [mul_swap_mid F y0 (u 0) x0 (v 0), mul_swap_mid F x0 (u 0) y0 (v 0), F.mul_comm y0 x0]
    rw [hc, F.add_comm (F.neg (F.mul (F.mul y0 (u 1)) (F.mul y0 (v 0)))),
        F.add_assoc, ← F.add_assoc (F.neg (F.mul (F.mul x0 (u 0)) (F.mul y0 (v 0)))),
        F.add_left_neg, F.zero_add]
    rw [sub_mul F, subK]
    congr 1
    · rw [mul_swap_mid F y0 (u 0) y0 (v 1), F.mul_comm (F.mul y0 y0)]
    · congr 1
      rw [mul_swap_mid F y0 (u 1) y0 (v 0), F.mul_comm (F.mul y0 y0)]

private theorem syl22_and_res22_of_common_root (f g : BinaryForm K 2) (x0 y0 : K)
    (hne : x0 ≠ F.zero ∨ y0 ≠ F.zero)
    (hf : evalForm F f x0 y0 = F.zero) (hg : evalForm F g x0 y0 = F.zero) :
    syl22Apply F f g
      (powK F x0 3) (F.mul (powK F x0 2) y0)
      (F.mul x0 (powK F y0 2)) (powK F y0 3) = (F.zero, F.zero, F.zero, F.zero) ∧
    res22 F f g = F.zero := by
  have hrow_x : ∀ h : BinaryForm K 2, evalForm F h x0 y0 = F.zero →
      F.add (F.add (F.mul (h 0) (powK F x0 3)) (F.mul (h 1) (F.mul (powK F x0 2) y0)))
            (F.mul (h 2) (F.mul x0 (powK F y0 2))) = F.zero := by
    intro h hh
    have h1 := congrArg (F.mul x0) hh
    rw [evalForm2 F, mul_zero F, F.left_distrib, F.left_distrib] at h1
    simp only [powK, mul_one F]
    have t0 : F.mul (h 0) (F.mul x0 (F.mul x0 x0)) = F.mul x0 (F.mul (h 0) (F.mul x0 x0)) := by
      rw [← F.mul_assoc, F.mul_comm (h 0) x0, F.mul_assoc]
    have t1 : F.mul (h 1) (F.mul (F.mul x0 x0) y0) = F.mul x0 (F.mul (h 1) (F.mul x0 y0)) := by
      rw [F.mul_assoc x0 x0 y0, ← F.mul_assoc, F.mul_comm (h 1) x0, F.mul_assoc]
    have t2 : F.mul (h 2) (F.mul x0 (F.mul y0 y0)) = F.mul x0 (F.mul (h 2) (F.mul y0 y0)) := by
      rw [← F.mul_assoc, F.mul_comm (h 2) x0, F.mul_assoc]
    rw [t0, t1, t2]
    exact h1
  have hrow_y : ∀ h : BinaryForm K 2, evalForm F h x0 y0 = F.zero →
      F.add (F.add (F.mul (h 0) (F.mul (powK F x0 2) y0)) (F.mul (h 1) (F.mul x0 (powK F y0 2))))
            (F.mul (h 2) (powK F y0 3)) = F.zero := by
    intro h hh
    have h1 := congrArg (F.mul y0) hh
    rw [evalForm2 F, mul_zero F, F.left_distrib, F.left_distrib] at h1
    simp only [powK, mul_one F]
    have t0 : F.mul (h 0) (F.mul (F.mul x0 x0) y0) = F.mul y0 (F.mul (h 0) (F.mul x0 x0)) := by
      rw [F.mul_comm (F.mul x0 x0) y0, ← F.mul_assoc, F.mul_comm (h 0) y0, F.mul_assoc]
    have t1 : F.mul (h 1) (F.mul x0 (F.mul y0 y0)) = F.mul y0 (F.mul (h 1) (F.mul x0 y0)) := by
      rw [← F.mul_assoc x0 y0 y0, F.mul_comm (F.mul x0 y0) y0, ← F.mul_assoc, F.mul_comm (h 1) y0, F.mul_assoc]
    have t2 : F.mul (h 2) (F.mul y0 (F.mul y0 y0)) = F.mul y0 (F.mul (h 2) (F.mul y0 y0)) := by
      rw [← F.mul_assoc, F.mul_comm (h 2) y0, F.mul_assoc]
    rw [t0, t1, t2]
    exact h1
  constructor
  · simp only [syl22Apply]
    rw [hrow_x f hf, hrow_y f hf, hrow_x g hg, hrow_y g hg]
  · obtain ⟨u, hu⟩ := (part1_factor_theorem F 1 x0 y0 hne).2.2 f hf
    obtain ⟨v, hv⟩ := (part1_factor_theorem F 1 x0 y0 hne).2.2 g hg
    have hf_eq : f = mulLinear F x0 y0 u := funext hu
    have hg_eq : g = mulLinear F x0 y0 v := funext hv
    rw [hf_eq, hg_eq]
    have hvm := veronese_minors F x0 y0 u v
    simp only [res22, hvm.1, hvm.2.1, hvm.2.2]
    apply (sub_eq_zero F).mpr
    rw [mul_swap_mid F _ (F.mul x0 y0) _ (F.mul x0 y0),
        mul_swap_mid F _ (F.mul x0 x0) _ (F.mul y0 y0)]
    congr 1
    exact mul_swap_mid F x0 y0 x0 y0

private theorem grad_id_m0 (f g : BinaryForm K 2) :
    let m0 := minor0 F f g
    let m1 := minor1 F f g
    let two := F.add F.one F.one
    let da0 := subK F (F.neg (F.mul (F.mul two m1) (g 2))) (F.mul m0 (g 1))
    let db0 := F.add (F.mul (F.mul two m1) (f 2)) (F.mul m0 (f 1))
    F.add (F.mul (f 2) da0) (F.mul (g 2) db0) = F.mul m0 m0 := by
  dsimp only
  rw [mul_sub F, F.left_distrib, mul_neg F]
  simp only [subK]
  have hc : F.mul (f 2) (F.mul (F.mul (F.add F.one F.one) (minor1 F f g)) (g 2)) =
      F.mul (g 2) (F.mul (F.mul (F.add F.one F.one) (minor1 F f g)) (f 2)) :=
    mul_outer_swap F (f 2) (g 2) (F.mul (F.add F.one F.one) (minor1 F f g))
  rw [hc, F.add_comm (F.neg _), add_cancel_inner_neg F]
  rw [F.add_comm, ← F.mul_assoc, F.mul_comm (g 2) (minor0 F f g), F.mul_assoc,
      ← F.mul_assoc (f 2), F.mul_comm (f 2) (minor0 F f g), F.mul_assoc,
      ← mul_neg F (minor0 F f g), ← F.left_distrib,
      F.mul_comm (g 2) (f 1)]
  rfl

private theorem grad_id_m2 (f g : BinaryForm K 2) :
    let m1 := minor1 F f g
    let m2 := minor2 F f g
    let two := F.add F.one F.one
    let da2 := F.add (F.mul (F.mul two m1) (g 0)) (F.mul m2 (g 1))
    let db2 := subK F (F.neg (F.mul (F.mul two m1) (f 0))) (F.mul m2 (f 1))
    F.add (F.mul (f 0) da2) (F.mul (g 0) db2) = F.mul m2 m2 := by
  dsimp only
  rw [F.left_distrib, mul_sub F, mul_neg F]
  simp only [subK]
  have hc : F.mul (f 0) (F.mul (F.mul (F.add F.one F.one) (minor1 F f g)) (g 0)) =
      F.mul (g 0) (F.mul (F.mul (F.add F.one F.one) (minor1 F f g)) (f 0)) :=
    mul_outer_swap F (f 0) (g 0) (F.mul (F.add F.one F.one) (minor1 F f g))
  rw [hc, F.add_comm (F.mul (g 0) _), add_cancel_inner F]
  rw [← F.mul_assoc (f 0), F.mul_comm (f 0) (minor2 F f g), F.mul_assoc,
      ← F.mul_assoc (g 0), F.mul_comm (g 0) (minor2 F f g), F.mul_assoc,
      ← mul_neg F (minor2 F f g), ← F.left_distrib,
      F.mul_comm (g 0) (f 1)]
  rfl

private theorem sq_eq_zero {a : K} (h : F.mul a a = F.zero) : a = F.zero := by
  rcases mul_eq_zero F h with h1 | h1 <;> exact h1

private theorem part4_singular_locus (f g : BinaryForm K 2)
    (hf : NonzeroForm F f) (hg : NonzeroForm F g) (hres : res22 F f g = F.zero) :
    (res22GradZero F f g ↔
      (minor0 F f g = F.zero ∧ minor1 F f g = F.zero ∧ minor2 F f g = F.zero)) ∧
    ((minor0 F f g = F.zero ∧ minor1 F f g = F.zero ∧ minor2 F f g = F.zero) ↔
      ProjEqForm F f g) := by
  constructor
  · constructor
    · intro hgrad
      have hm0_sq : F.mul (minor0 F f g) (minor0 F f g) = F.zero := by
        rw [← grad_id_m0 F f g, hgrad.1, hgrad.2.2.2.1, mul_zero F, mul_zero F, F.zero_add]
      have hm2_sq : F.mul (minor2 F f g) (minor2 F f g) = F.zero := by
        rw [← grad_id_m2 F f g, hgrad.2.2.1, hgrad.2.2.2.2.2, mul_zero F, mul_zero F, F.zero_add]
      have hm0 : minor0 F f g = F.zero := sq_eq_zero F hm0_sq
      have hm2 : minor2 F f g = F.zero := sq_eq_zero F hm2_sq
      have hm1_sq : F.mul (minor1 F f g) (minor1 F f g) = F.zero := by
        have := (sub_eq_zero F).mp hres
        rw [hm0, zero_mul F] at this
        exact this
      exact ⟨hm0, sq_eq_zero F hm1_sq, hm2⟩
    · rintro ⟨hm0, hm1, hm2⟩
      simp only [res22GradZero, hm0, hm1, hm2, mul_zero F, zero_mul F, neg_zero F,
                 sub_self F, F.zero_add, and_self]
  · constructor
    · rintro ⟨hm0, hm1, hm2⟩
      have h01 : F.mul (f 0) (g 1) = F.mul (f 1) (g 0) := (sub_eq_zero F).mp hm2
      have h20 : F.mul (f 2) (g 0) = F.mul (f 0) (g 2) := (sub_eq_zero F).mp hm1
      have h12 : F.mul (f 1) (g 2) = F.mul (f 2) (g 1) := (sub_eq_zero F).mp hm0
      have hcross : ∀ i j : Fin 3, F.mul (f i) (g j) = F.mul (f j) (g i) := by
        rintro ⟨i, hi⟩ ⟨j, hj⟩
        match i, j with
        | 0, 0 => rfl
        | 0, 1 => exact h01
        | 0, 2 => exact h20.symm
        | 1, 0 => exact h01.symm
        | 1, 1 => rfl
        | 1, 2 => exact h12
        | 2, 0 => exact h20
        | 2, 1 => exact h12.symm
        | 2, 2 => rfl
      rcases hf with ⟨i0, hi0⟩
      let c := F.mul (g i0) (F.inv (f i0))
      have hprop : ∀ j : Fin 3, g j = F.mul c (f j) := by
        intro j
        apply mul_left_cancel F hi0
        rw [hcross i0 j]
        dsimp only [c]
        rw [← F.mul_assoc, F.mul_comm (f i0) (F.mul (g i0) (F.inv (f i0))),
            F.mul_assoc (g i0), inv_mul_cancel F hi0, mul_one F, F.mul_comm]
      have hc_ne : c ≠ F.zero := by
        intro hc0
        rcases hg with ⟨j0, hj0⟩
        apply hj0
        rw [hprop j0, hc0, zero_mul F]
      exact ⟨c, hc_ne, hprop⟩
    · rintro ⟨c, _, hc⟩
      have hminor : ∀ i j : Fin 3, subK F (F.mul (f i) (g j)) (F.mul (f j) (g i)) = F.zero := by
        intro i j
        rw [hc j, hc i]
        apply (sub_eq_zero F).mpr
        rw [← F.mul_assoc, ← F.mul_assoc, F.mul_comm (f i) c, F.mul_comm (f j) c,
            F.mul_assoc, F.mul_assoc, F.mul_comm (f i) (f j)]
      exact ⟨hminor 1 2, hminor 2 0, hminor 0 1⟩

private theorem det3_row_vanish (f g : BinaryForm K 2) :
    F.add (F.add (F.mul (f 0) (minor0 F f g)) (F.mul (f 1) (minor1 F f g)))
          (F.mul (f 2) (minor2 F f g)) = F.zero ∧
    F.add (F.add (F.mul (g 0) (minor0 F f g)) (F.mul (g 1) (minor1 F f g)))
          (F.mul (g 2) (minor2 F f g)) = F.zero := by
  have haux : ∀ a0 a1 a2 b0 b1 b2 : K,
      F.add (F.add (F.mul a0 (subK F (F.mul a1 b2) (F.mul a2 b1)))
                   (F.mul a1 (subK F (F.mul a2 b0) (F.mul a0 b2))))
            (F.mul a2 (subK F (F.mul a0 b1) (F.mul a1 b0))) = F.zero := by
    intro a0 a1 a2 b0 b1 b2
    rw [mul_sub F, mul_sub F, mul_sub F]
    simp only [subK]
    have e1 : F.mul a0 (F.mul a1 b2) = F.mul a1 (F.mul a0 b2) := by
      rw [← F.mul_assoc, F.mul_comm a0 a1, F.mul_assoc]
    have e2 : F.mul a0 (F.mul a2 b1) = F.mul a2 (F.mul a0 b1) := by
      rw [← F.mul_assoc, F.mul_comm a0 a2, F.mul_assoc]
    have e3 : F.mul a1 (F.mul a2 b0) = F.mul a2 (F.mul a1 b0) := by
      rw [← F.mul_assoc, F.mul_comm a1 a2, F.mul_assoc]
    rw [e1, e2, e3]
    exact cycle3_cancel F (F.mul a1 (F.mul a0 b2)) (F.mul a2 (F.mul a0 b1)) (F.mul a2 (F.mul a1 b0))
  constructor
  · exact haux (f 0) (f 1) (f 2) (g 0) (g 1) (g 2)
  · have hswap := haux (g 0) (g 1) (g 2) (f 0) (f 1) (f 2)
    have hneg_sub : ∀ x y : K, subK F y x = F.neg (subK F x y) := by
      intro x y; simp only [subK, neg_add F, neg_neg F, F.add_comm]
    have hm0 : minor0 F f g = F.neg (subK F (F.mul (g 1) (f 2)) (F.mul (g 2) (f 1))) := by
      simp only [minor0]; rw [F.mul_comm (g 1) (f 2), F.mul_comm (g 2) (f 1), hneg_sub]
    have hm1 : minor1 F f g = F.neg (subK F (F.mul (g 2) (f 0)) (F.mul (g 0) (f 2))) := by
      simp only [minor1]; rw [F.mul_comm (g 2) (f 0), F.mul_comm (g 0) (f 2), hneg_sub]
    have hm2 : minor2 F f g = F.neg (subK F (F.mul (g 0) (f 1)) (F.mul (g 1) (f 0))) := by
      simp only [minor2]; rw [F.mul_comm (g 0) (f 1), F.mul_comm (g 1) (f 0), hneg_sub]
    rw [hm0, hm1, hm2, mul_neg F, mul_neg F, mul_neg F, ← neg_add F, ← neg_add F, hswap, neg_zero F]

private theorem part5_birational (f g : BinaryForm K 2)
    (hf : NonzeroForm F f) (hg : NonzeroForm F g)
    (hres : res22 F f g = F.zero) (hsm : ¬ res22GradZero F f g) :
    ∃ x0 y0 : K, (x0 ≠ F.zero ∨ y0 ≠ F.zero) ∧
      evalForm F f x0 y0 = F.zero ∧ evalForm F g x0 y0 = F.zero ∧
      ∀ x1 y1 : K, (x1 ≠ F.zero ∨ y1 ≠ F.zero) →
        evalForm F f x1 y1 = F.zero → evalForm F g x1 y1 = F.zero →
        ProjEqP1 F x0 y0 x1 y1 := by
  have hm_sq : F.mul (minor1 F f g) (minor1 F f g) = F.mul (minor0 F f g) (minor2 F f g) :=
    (sub_eq_zero F).mp hres
  have hnot_all : ¬ (minor0 F f g = F.zero ∧ minor1 F f g = F.zero ∧ minor2 F f g = F.zero) := by
    intro h; exact hsm ((part4_singular_locus F f g hf hg hres).1.mpr h)
  have hor : minor0 F f g ≠ F.zero ∨ minor2 F f g ≠ F.zero := by
    by_cases hm0 : minor0 F f g = F.zero
    · by_cases hm2 : minor2 F f g = F.zero
      · exfalso
        have hm1 : minor1 F f g = F.zero := by
          apply sq_eq_zero F
          rw [hm_sq, hm0, zero_mul F]
        exact hnot_all ⟨hm0, hm1, hm2⟩
      · exact Or.inr hm2
    · exact Or.inl hm0
  have hdet := det3_row_vanish F f g
  rcases hor with hm0 | hm2
  · refine ⟨minor0 F f g, minor1 F f g, Or.inl hm0, ?_, ?_, ?_⟩
    · rw [evalForm2 F, hm_sq]
      have h1 := congrArg (F.mul (minor0 F f g)) hdet.1
      rw [mul_zero F, F.left_distrib, F.left_distrib] at h1
      have t0 : F.mul (f 0) (F.mul (minor0 F f g) (minor0 F f g)) =
          F.mul (minor0 F f g) (F.mul (f 0) (minor0 F f g)) := by
        rw [← F.mul_assoc, F.mul_comm (F.mul (f 0) (minor0 F f g)) (minor0 F f g)]
      have t1 : F.mul (f 1) (F.mul (minor0 F f g) (minor1 F f g)) =
          F.mul (minor0 F f g) (F.mul (f 1) (minor1 F f g)) := by
        rw [← F.mul_assoc, F.mul_comm (f 1) (minor0 F f g), F.mul_assoc]
      have t2 : F.mul (f 2) (F.mul (minor0 F f g) (minor2 F f g)) =
          F.mul (minor0 F f g) (F.mul (f 2) (minor2 F f g)) := by
        rw [← F.mul_assoc, F.mul_comm (f 2) (minor0 F f g), F.mul_assoc]
      rw [t0, t1, t2]; exact h1
    · rw [evalForm2 F, hm_sq]
      have h1 := congrArg (F.mul (minor0 F f g)) hdet.2
      rw [mul_zero F, F.left_distrib, F.left_distrib] at h1
      have t0 : F.mul (g 0) (F.mul (minor0 F f g) (minor0 F f g)) =
          F.mul (minor0 F f g) (F.mul (g 0) (minor0 F f g)) := by
        rw [← F.mul_assoc, F.mul_comm (F.mul (g 0) (minor0 F f g)) (minor0 F f g)]
      have t1 : F.mul (g 1) (F.mul (minor0 F f g) (minor1 F f g)) =
          F.mul (minor0 F f g) (F.mul (g 1) (minor1 F f g)) := by
        rw [← F.mul_assoc, F.mul_comm (g 1) (minor0 F f g), F.mul_assoc]
      have t2 : F.mul (g 2) (F.mul (minor0 F f g) (minor2 F f g)) =
          F.mul (minor0 F f g) (F.mul (g 2) (minor2 F f g)) := by
        rw [← F.mul_assoc, F.mul_comm (g 2) (minor0 F f g), F.mul_assoc]
      rw [t0, t1, t2]; exact h1
    · intro x1 y1 hne1 hf1 hg1
      obtain ⟨u, hu⟩ := (part1_factor_theorem F 1 x1 y1 hne1).2.2 f hf1
      obtain ⟨v, hv⟩ := (part1_factor_theorem F 1 x1 y1 hne1).2.2 g hg1
      have hf_eq : f = mulLinear F x1 y1 u := funext hu
      have hg_eq : g = mulLinear F x1 y1 v := funext hv
      have hvm := veronese_minors F x1 y1 u v
      simp only [ProjEqP1]
      rw [hf_eq, hg_eq, hvm.1, hvm.2.1]
      rw [F.mul_assoc _ (F.mul x1 x1) y1, F.mul_assoc _ (F.mul x1 y1) x1]
      congr 1
      rw [F.mul_assoc, F.mul_comm x1 (F.mul x1 y1)]
  · refine ⟨minor1 F f g, minor2 F f g, Or.inr hm2, ?_, ?_, ?_⟩
    · rw [evalForm2 F, hm_sq]
      have h1 := congrArg (F.mul (minor2 F f g)) hdet.1
      rw [mul_zero F, F.left_distrib, F.left_distrib] at h1
      have t0 : F.mul (f 0) (F.mul (minor0 F f g) (minor2 F f g)) =
          F.mul (minor2 F f g) (F.mul (f 0) (minor0 F f g)) := by
        rw [F.mul_comm (minor0 F f g) (minor2 F f g), ← F.mul_assoc, F.mul_comm (f 0) (minor2 F f g), F.mul_assoc]
      have t1 : F.mul (f 1) (F.mul (minor1 F f g) (minor2 F f g)) =
          F.mul (minor2 F f g) (F.mul (f 1) (minor1 F f g)) := by
        rw [F.mul_comm (minor1 F f g) (minor2 F f g), ← F.mul_assoc, F.mul_comm (f 1) (minor2 F f g), F.mul_assoc]
      have t2 : F.mul (f 2) (F.mul (minor2 F f g) (minor2 F f g)) =
          F.mul (minor2 F f g) (F.mul (f 2) (minor2 F f g)) := by
        rw [← F.mul_assoc, F.mul_comm (F.mul (f 2) (minor2 F f g)) (minor2 F f g)]
      rw [t0, t1, t2]; exact h1
    · rw [evalForm2 F, hm_sq]
      have h1 := congrArg (F.mul (minor2 F f g)) hdet.2
      rw [mul_zero F, F.left_distrib, F.left_distrib] at h1
      have t0 : F.mul (g 0) (F.mul (minor0 F f g) (minor2 F f g)) =
          F.mul (minor2 F f g) (F.mul (g 0) (minor0 F f g)) := by
        rw [F.mul_comm (minor0 F f g) (minor2 F f g), ← F.mul_assoc, F.mul_comm (g 0) (minor2 F f g), F.mul_assoc]
      have t1 : F.mul (g 1) (F.mul (minor1 F f g) (minor2 F f g)) =
          F.mul (minor2 F f g) (F.mul (g 1) (minor1 F f g)) := by
        rw [F.mul_comm (minor1 F f g) (minor2 F f g), ← F.mul_assoc, F.mul_comm (g 1) (minor2 F f g), F.mul_assoc]
      have t2 : F.mul (g 2) (F.mul (minor2 F f g) (minor2 F f g)) =
          F.mul (minor2 F f g) (F.mul (g 2) (minor2 F f g)) := by
        rw [← F.mul_assoc, F.mul_comm (F.mul (g 2) (minor2 F f g)) (minor2 F f g)]
      rw [t0, t1, t2]; exact h1
    · intro x1 y1 hne1 hf1 hg1
      obtain ⟨u, hu⟩ := (part1_factor_theorem F 1 x1 y1 hne1).2.2 f hf1
      obtain ⟨v, hv⟩ := (part1_factor_theorem F 1 x1 y1 hne1).2.2 g hg1
      have hf_eq : f = mulLinear F x1 y1 u := funext hu
      have hg_eq : g = mulLinear F x1 y1 v := funext hv
      have hvm := veronese_minors F x1 y1 u v
      simp only [ProjEqP1]
      rw [hf_eq, hg_eq, hvm.2.1, hvm.2.2]
      rw [F.mul_assoc _ (F.mul x1 y1) y1, F.mul_assoc _ (F.mul y1 y1) x1]
      congr 1
      rw [F.mul_assoc, F.mul_comm x1 (F.mul y1 y1)]

private theorem part5_branch_witness :
    NonzeroForm F (formXY F) ∧
    res22 F (formXY F) (formXY F) = F.zero ∧
    res22GradZero F (formXY F) (formXY F) ∧
    evalForm F (formXY F) F.one F.zero = F.zero ∧
    evalForm F (formXY F) F.zero F.one = F.zero ∧
    ¬ ProjEqP1 F F.one F.zero F.zero F.one := by
  have h0 : formXY F 0 = F.zero := rfl
  have h1 : formXY F 1 = F.one := rfl
  have h2 : formXY F 2 = F.zero := rfl
  have hm0 : minor0 F (formXY F) (formXY F) = F.zero := by
    simp only [minor0, h1, h2, mul_zero F, zero_mul F, sub_self F]
  have hm1 : minor1 F (formXY F) (formXY F) = F.zero := by
    simp only [minor1, h0, h2, mul_zero F, sub_self F]
  have hm2 : minor2 F (formXY F) (formXY F) = F.zero := by
    simp only [minor2, h0, h1, mul_zero F, zero_mul F, sub_self F]
  refine ⟨⟨1, F.one_ne_zero⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [res22, hm0, hm1, hm2, mul_zero F, sub_self F]
  · simp only [res22GradZero, hm0, hm1, hm2, mul_zero F, zero_mul F, neg_zero F,
               sub_self F, F.zero_add, and_self]
  · rw [evalForm2 F, h0, h1, h2]
    simp only [mul_zero F, zero_mul F, F.zero_add]
  · rw [evalForm2 F, h0, h1, h2]
    simp only [mul_zero F, zero_mul F, F.zero_add]
  · intro h
    simp only [ProjEqP1, F.one_mul, zero_mul F] at h
    exact F.one_ne_zero h

end QuadResultant

/-! ### Part 6: Degree-1 `r`-polynomial resultant locus = big diagonal in `(P^1)^r` -/

private theorem part6_big_diagonal {K : Type} (F : FieldData K) (r : Nat)
    (fs : Fin r → BinaryForm K 1) (hfs : ∀ i, NonzeroForm F (fs i)) :
    (∃ i j : Fin r, i ≠ j ∧
      ∃ x y : K, (x ≠ F.zero ∨ y ≠ F.zero) ∧
        evalForm F (fs i) x y = F.zero ∧ evalForm F (fs j) x y = F.zero) ↔
    (∃ i j : Fin r, i ≠ j ∧
      ProjEqP1 F (F.neg (fs i 1)) (fs i 0) (F.neg (fs j 1)) (fs j 0)) := by
  constructor
  · rintro ⟨i, j, hij, x, y, hxy, hi, hj⟩
    refine ⟨i, j, hij, ?_⟩
    rw [evalForm1 F] at hi hj
    simp only [ProjEqP1]
    have hi' : F.mul (fs i 0) x = F.mul (F.neg (fs i 1)) y := by
      rw [neg_mul F]
      symm
      exact neg_eq_of_add_eq_zero F (by rw [F.add_comm]; exact hi)
    have hj' : F.mul (fs j 0) x = F.mul (F.neg (fs j 1)) y := by
      rw [neg_mul F]
      symm
      exact neg_eq_of_add_eq_zero F (by rw [F.add_comm]; exact hj)
    rcases hxy with hx | hy
    · apply mul_right_cancel F hx
      rw [F.mul_assoc, hj', ← F.mul_assoc, F.mul_comm (F.neg (fs i 1)) (F.neg (fs j 1)),
          F.mul_assoc, ← hi', ← F.mul_assoc, F.mul_comm (F.neg (fs j 1)) (fs i 0)]
    · apply mul_right_cancel F hy
      rw [F.mul_assoc, F.mul_comm (fs j 0) y, ← F.mul_assoc, ← hi',
          F.mul_assoc (fs i 0), F.mul_comm x (fs j 0), hj', ← F.mul_assoc]
  · rintro ⟨i, j, hij, hproj⟩
    refine ⟨i, j, hij, F.neg (fs i 1), fs i 0, ?_, ?_, ?_⟩
    · rcases hfs i with ⟨⟨k, hklt⟩, hk⟩
      match k with
      | 0 => exact Or.inr hk
      | 1 =>
        left
        intro hneg
        apply hk
        have := congrArg F.neg hneg
        rw [neg_neg F, neg_zero F] at this
        exact this
    · rw [evalForm1 F, mul_neg F, F.mul_comm (fs i 0) (fs i 1), F.add_left_neg]
    · rw [evalForm1 F]
      simp only [ProjEqP1] at hproj
      rw [F.mul_comm (fs j 0) (F.neg (fs i 1)), hproj, mul_neg F, F.mul_comm (fs i 0) (fs j 1),
          F.add_left_neg]

end OMA.P_mo_440330

theorem OMA.solution : type_of% @OMA.S_mo_440330.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K F d x0 y0 hne
    exact OMA.P_mo_440330.part1_factor_theorem F d x0 y0 hne
  · intro d e q
    exact OMA.P_mo_440330.part2_cell_stratification d e q
  · intro K F f g x0 y0 hne hf hg
    exact OMA.P_mo_440330.syl22_and_res22_of_common_root F f g x0 y0 hne hf hg
  · intro K F x0 y0 u v
    exact OMA.P_mo_440330.veronese_minors F x0 y0 u v
  · intro K F f g hf hg hres
    exact OMA.P_mo_440330.part4_singular_locus F f g hf hg hres
  · intro K F f g hf hg hres hsm
    exact OMA.P_mo_440330.part5_birational F f g hf hg hres hsm
  · intro K F
    exact OMA.P_mo_440330.part5_branch_witness F
  · intro K F r fs hfs
    exact OMA.P_mo_440330.part6_big_diagonal F r fs hfs
