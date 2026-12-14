import OMAStatements.S_mo_303291
import Mathlib.Logic.Equiv.Defs

open OMA.S_mo_303291

namespace OMA.P_mo_303291

/-! ## Section 1: Rat and finSum algebra -/

private theorem rat_sub_self (a : Rat) : a - a = 0 := by
  rw [Rat.sub_eq_add_neg, Rat.add_neg_cancel]

private theorem rat_add_sub_cancel (a b : Rat) : a + b - b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]

private theorem rat_neg_one_mul (a : Rat) : (-1 : Rat) * a = -a := by
  rw [Rat.neg_mul, Rat.one_mul]

private theorem rat_mul_neg_one (a : Rat) : a * (-1 : Rat) = -a := by
  rw [Rat.mul_neg, Rat.mul_one]

private theorem rat_neg_one_sq : (-1 : Rat) * (-1 : Rat) = 1 := by
  rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg, Rat.one_mul]

private theorem rat_mul_eq_zero {a b : Rat} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    have h1 := congrArg (fun x => a⁻¹ * x) h
    simp only [Rat.mul_zero] at h1
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel a ha, Rat.one_mul] at h1
    exact h1

private theorem rat_mul_ne_zero {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  rcases rat_mul_eq_zero h with rfl | rfl
  · exact ha rfl
  · exact hb rfl

private theorem rat_sq_nonneg (a : Rat) : (0 : Rat) ≤ a * a := by
  by_cases h : (0 : Rat) ≤ a
  · exact Rat.mul_nonneg h h
  · have hlt : a < 0 := Rat.not_le.mp h
    have hneg : (0 : Rat) ≤ -a := by
      have := Rat.neg_lt_neg_iff.mpr hlt
      simp only [Rat.neg_zero] at this
      exact Rat.le_of_lt this
    have heq : a * a = (-a) * (-a) := by rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
    rw [heq]
    exact Rat.mul_nonneg hneg hneg

private theorem rat_sq_pos {a : Rat} (ha : a ≠ 0) : (0 : Rat) < a * a := by
  have hge := rat_sq_nonneg a
  have hne : a * a ≠ 0 := rat_mul_ne_zero ha ha
  exact Rat.lt_of_le_of_ne hge (Ne.symm hne)

private theorem finSum_congr {m : Nat} {f g : Fin m → Rat} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last m)]

private theorem finSum_zero {m : Nat} : finSum (fun _ : Fin m => (0 : Rat)) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [finSum, ih, Rat.add_zero]

private theorem finSum_add {m : Nat} (f g : Fin m → Rat) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction m with
  | zero => simp [finSum, Rat.add_zero]
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [Rat.add_assoc, ← Rat.add_assoc (finSum (fun i : Fin m => g i.castSucc)),
        Rat.add_comm (finSum (fun i : Fin m => g i.castSucc)) (f (Fin.last m)),
        Rat.add_assoc, ← Rat.add_assoc]

private theorem finSum_mul_left {m : Nat} (c : Rat) (f : Fin m → Rat) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction m with
  | zero => simp [finSum, Rat.mul_zero]
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), Rat.mul_add]

private theorem finSum_mul_right {m : Nat} (f : Fin m → Rat) (c : Rat) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction m with
  | zero => simp [finSum, Rat.zero_mul]
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), Rat.add_mul]

private theorem finSum_comm {m k : Nat} (f : Fin m → Fin k → Rat) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    symm
    exact finSum_zero
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.castSucc j)]
    rw [← finSum_add]

private theorem finSum_single {m : Nat} (j : Fin m) (c : Rat) :
    finSum (fun i : Fin m => if i = j then c else 0) = c := by
  induction m with
  | zero => exact j.elim0
  | succ m ih =>
    simp only [finSum]
    by_cases hj : j = Fin.last m
    · subst hj
      have h0 : finSum (fun i : Fin m => if i.castSucc = Fin.last m then c else 0) = 0 := by
        trans (finSum (fun _ : Fin m => (0 : Rat)))
        · apply finSum_congr; intro i
          have hne : i.castSucc ≠ Fin.last m := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          simp [hne]
        · exact finSum_zero
      rw [h0, if_pos rfl, Rat.zero_add]
    · have hjlt : j.val < m := by
        have hlt := j.isLt
        have hne : j.val ≠ m := fun h => hj (Fin.ext h)
        omega
      let j' : Fin m := ⟨j.val, hjlt⟩
      have hj_eq : j'.castSucc = j := Fin.ext rfl
      have h1 : finSum (fun i : Fin m => if i.castSucc = j then c else 0) =
          finSum (fun i : Fin m => if i = j' then c else 0) := by
        apply finSum_congr; intro i
        have hiff : i.castSucc = j ↔ i = j' := by
          constructor
          · intro h; apply Fin.ext; have hv := congrArg Fin.val h; exact hv
          · intro h; rw [h]; exact hj_eq
        by_cases hi : i = j'
        · rw [if_pos (hiff.mpr hi), if_pos hi]
        · rw [if_neg (fun h => hi (hiff.mp h)), if_neg hi]
      have hne_last : Fin.last m ≠ j := Ne.symm hj
      rw [h1, ih j', if_neg hne_last, Rat.add_zero]

private theorem finSum_single_val {m : Nat} (j : Fin m) (c : Rat) :
    finSum (fun i : Fin m => if i.val == j.val then c else 0) = c := by
  trans (finSum (fun i : Fin m => if i = j then c else 0))
  · apply finSum_congr; intro i
    by_cases h : i = j
    · subst h; simp
    · have hne : (i.val == j.val) = false := beq_eq_false_iff_ne.mpr (fun hv => h (Fin.ext hv))
      simp [h, hne]
  · exact finSum_single j c

private theorem finSum_nonneg {m : Nat} (f : Fin m → Rat) (hf : ∀ i, (0 : Rat) ≤ f i) :
    (0 : Rat) ≤ finSum f := by
  induction m with
  | zero => exact Rat.le_refl
  | succ m ih =>
    simp only [finSum]
    exact Rat.add_nonneg (ih (fun i => f i.castSucc) (fun i => hf i.castSucc)) (hf (Fin.last m))

private theorem finSum_eq_zero_of_nonneg {m : Nat} {f : Fin m → Rat}
    (hf : ∀ i, (0 : Rat) ≤ f i) (hsum : finSum f = 0) : ∀ i, f i = 0 := by
  induction m with
  | zero => intro i; exact i.elim0
  | succ m ih =>
    simp only [finSum] at hsum
    have h1 : (0 : Rat) ≤ finSum (fun i : Fin m => f i.castSucc) :=
      finSum_nonneg _ (fun i => hf i.castSucc)
    have h2 : (0 : Rat) ≤ f (Fin.last m) := hf (Fin.last m)
    have hlast : f (Fin.last m) = 0 := by
      by_contra hne
      have hpos : (0 : Rat) < f (Fin.last m) := Rat.lt_of_le_of_ne h2 (Ne.symm hne)
      have hstep : finSum (fun i : Fin m => f i.castSucc) + 0 <
          finSum (fun i : Fin m => f i.castSucc) + f (Fin.last m) :=
        Rat.add_lt_add_left.mpr hpos
      rw [Rat.add_zero, hsum] at hstep
      exact Rat.not_le.mpr hstep h1
    have hrest : finSum (fun i : Fin m => f i.castSucc) = 0 := by
      rw [hlast, Rat.add_zero] at hsum; exact hsum
    have ih' := ih (fun i => hf i.castSucc) hrest
    intro i
    by_cases hi : i = Fin.last m
    · rw [hi]; exact hlast
    · have hlt : i.val < m := by
        have := i.isLt; have : i.val ≠ m := fun h => hi (Fin.ext h); omega
      exact ih' ⟨i.val, hlt⟩

private theorem finSum_append {a b : Nat} (f : Fin (a + b) → Rat) :
    finSum f = finSum (fun i : Fin a => f ⟨i.val, by omega⟩) +
               finSum (fun j : Fin b => f ⟨a + j.val, by omega⟩) := by
  induction b with
  | zero =>
    simp only [finSum, Rat.add_zero]
    apply finSum_congr; intro i; rfl
  | succ b ih =>
    simp only [finSum]
    have hih := ih (fun i : Fin (a + b) => f i.castSucc)
    change finSum (fun i : Fin (a + b) => f i.castSucc) + f (Fin.last (a + b)) = _
    rw [hih, Rat.add_assoc]; rfl

/-! ## Section 2: Bitmask & sign combinatorics -/

private theorem two_pow_pos (k : Nat) : 0 < 2 ^ k := Nat.two_pow_pos k

private theorem hasBit_zero (i : Nat) : hasBit 0 i = false := by
  unfold hasBit; simp

private theorem hasBit_of_lt {m i : Nat} (h : m < 2 ^ i) : hasBit m i = false := by
  unfold hasBit
  rw [Nat.div_eq_of_lt h]
  decide

private theorem hasBit_two_pow (i j : Nat) : hasBit (2 ^ i) j = (i == j) := by
  unfold hasBit
  by_cases hij : i = j
  · subst hij
    rw [Nat.div_self (two_pow_pos i)]
    simp
  · have hne : (i == j) = false := beq_eq_false_iff_ne.mpr hij
    rw [hne]
    by_cases hlt : i < j
    · have hpow : 2 ^ i < 2 ^ j := Nat.pow_lt_pow_right (by omega) hlt
      rw [Nat.div_eq_of_lt hpow]; decide
    · have hgt : j < i := by omega
      have hsub : i = j + (i - j) := by omega
      have hpow : 2 ^ i = 2 ^ j * 2 ^ (i - j) := by rw [← Nat.pow_add, ← hsub]
      rw [hpow, Nat.mul_div_right _ (two_pow_pos j)]
      obtain ⟨d, hd⟩ : ∃ d, i - j = d + 1 := ⟨i - j - 1, by omega⟩
      rw [hd, Nat.pow_succ]
      have : (2 ^ d * 2) % 2 = 0 := by omega
      rw [this]; decide

private theorem mask_eq_of_hasBit {n a b : Nat} (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (h : ∀ i < n, hasBit a i = hasBit b i) : a = b := by
  induction n generalizing a b with
  | zero => simp at ha hb; omega
  | succ n ih =>
    have ha' : a / 2 < 2 ^ n := by rw [Nat.pow_succ] at ha; omega
    have hb' : b / 2 < 2 ^ n := by rw [Nat.pow_succ] at hb; omega
    have h0 := h 0 (Nat.zero_lt_succ n)
    unfold hasBit at h0
    simp only [Nat.pow_zero, Nat.div_one] at h0
    have hmod : a % 2 = b % 2 := by
      have hm1 : a % 2 = 0 ∨ a % 2 = 1 := by omega
      have hm2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
      rcases hm1 with x | x <;> rcases hm2 with y | y <;> simp [x, y] at h0 ⊢
    have hq : a / 2 = b / 2 := by
      apply ih ha' hb'
      intro i hi
      have hs := h (i + 1) (Nat.succ_lt_succ hi)
      unfold hasBit at hs ⊢
      have hd1 : a / 2 / 2 ^ i = a / 2 ^ (i + 1) := by
        rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
      have hd2 : b / 2 / 2 ^ i = b / 2 ^ (i + 1) := by
        rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
      rw [hd1, hd2]; exact hs
    omega

private theorem disjointMask_iff {n a b : Nat} :
    disjointMask n a b = true ↔ ∀ i < n, (!(hasBit a i && hasBit b i)) = true := by
  induction n with
  | zero => simp [disjointMask]
  | succ n ih =>
    simp only [disjointMask]; rw [Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hn, hrest⟩ i hi
      by_cases hin : i = n
      · subst hin; exact hn
      · exact hrest i (by omega)
    · intro hall
      exact ⟨hall n (Nat.lt_succ_self n), fun i hi => hall i (Nat.lt_succ_of_lt hi)⟩

private theorem disjointMask_comm (n a b : Nat) : disjointMask n a b = disjointMask n b a := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [disjointMask, Bool.and_comm (hasBit a n), ih]

private theorem disjointMask_zero_left (n b : Nat) : disjointMask n 0 b = true := by
  rw [disjointMask_iff]; intro i _; simp [hasBit_zero]

private theorem disjointMask_zero_right (n a : Nat) : disjointMask n a 0 = true := by
  rw [disjointMask_comm]; exact disjointMask_zero_left n a

private theorem add_lt_and_hasBit_of_disjoint {n a b : Nat} (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (hd : disjointMask n a b = true) :
    a + b < 2 ^ n ∧ ∀ i < n, hasBit (a + b) i = (hasBit a i || hasBit b i) := by
  induction n generalizing a b with
  | zero =>
    simp at ha hb
    exact ⟨by omega, fun i hi => by omega⟩
  | succ n ih =>
    have hiff := disjointMask_iff.mp hd
    have h0 := hiff 0 (Nat.zero_lt_succ n)
    have hmod_disj : a % 2 + b % 2 ≤ 1 := by
      unfold hasBit at h0
      simp only [Nat.pow_zero, Nat.div_one] at h0
      have hm1 : a % 2 = 0 ∨ a % 2 = 1 := by omega
      have hm2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
      rcases hm1 with x | x <;> rcases hm2 with y | y <;> simp [x, y] at h0 ⊢
    have ha' : a / 2 < 2 ^ n := by rw [Nat.pow_succ] at ha; omega
    have hb' : b / 2 < 2 ^ n := by rw [Nat.pow_succ] at hb; omega
    have hd' : disjointMask n (a / 2) (b / 2) = true := by
      rw [disjointMask_iff]
      intro i hi
      have hs := hiff (i + 1) (Nat.succ_lt_succ hi)
      unfold hasBit at hs ⊢
      have hd1 : a / 2 / 2 ^ i = a / 2 ^ (i + 1) := by
        rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
      have hd2 : b / 2 / 2 ^ i = b / 2 ^ (i + 1) := by
        rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
      rw [hd1, hd2]; exact hs
    obtain ⟨hlt', hbit'⟩ := ih ha' hb' hd'
    have hdiv_add : (a + b) / 2 = a / 2 + b / 2 := by omega
    have hmod_add : (a + b) % 2 = a % 2 + b % 2 := by omega
    constructor
    · rw [Nat.pow_succ]; omega
    · intro i hi
      cases i with
      | zero =>
        unfold hasBit
        simp only [Nat.pow_zero, Nat.div_one, hmod_add]
        have hm1 : a % 2 = 0 ∨ a % 2 = 1 := by omega
        have hm2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
        rcases hm1 with x | x <;> rcases hm2 with y | y <;> simp [x, y] at hmod_disj ⊢
      | succ i =>
        have hbi := hbit' i (by omega)
        unfold hasBit at hbi ⊢
        have h1 : (a + b) / 2 ^ (i + 1) = (a / 2 + b / 2) / 2 ^ i := by
          rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul, hdiv_add]
        have h2 : a / 2 ^ (i + 1) = a / 2 / 2 ^ i := by
          rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
        have h3 : b / 2 ^ (i + 1) = b / 2 / 2 ^ i := by
          rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
        rw [h1, h2, h3]; exact hbi

private theorem popcount_zero (n : Nat) : popcount n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [popcount, hasBit_zero, ih]

private theorem popcount_eq_zero_iff {n m : Nat} (hm : m < 2 ^ n) :
    popcount n m = 0 ↔ m = 0 := by
  constructor
  · intro hp
    apply mask_eq_of_hasBit hm (two_pow_pos n)
    intro i hi
    rw [hasBit_zero]
    have hle : ∀ k, k ≤ n → popcount k m = 0 → ∀ j < k, hasBit m j = false := by
      intro k
      induction k with
      | zero => intro _ _ j hj; omega
      | succ k ih =>
        intro hk hpk j hj
        simp only [popcount] at hpk
        have hb : hasBit m k = false := by
          cases h : hasBit m k
          · rfl
          · rw [h] at hpk; simp at hpk
        have hp' : popcount k m = 0 := by rw [hb] at hpk; simp at hpk; exact hpk
        by_cases hjk : j = k
        · subst hjk; exact hb
        · exact ih (by omega) hp' j (by omega)
    exact hle n (Nat.le_refl n) hp i hi
  · intro h; subst h; exact popcount_zero n

private theorem popcount_le (n m : Nat) : popcount n m ≤ n := by
  induction n with
  | zero => simp [popcount]
  | succ n ih =>
    simp only [popcount]
    cases hasBit m n <;> simp <;> omega

private theorem popcount_two_pow {n i : Nat} (hi : i < n) : popcount n (2 ^ i) = 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [popcount, hasBit_two_pow]
    by_cases hin : i = n
    · subst hin
      have h0 : popcount i (2 ^ i) = 0 := by
        have h : ∀ k ≤ i, popcount k (2 ^ i) = 0 := by
          intro k
          induction k with
          | zero => intro _; rfl
          | succ k ihk =>
            intro hk
            simp only [popcount, hasBit_two_pow]
            have hne : (i == k) = false := beq_eq_false_iff_ne.mpr (by omega)
            rw [hne]; simp [ihk (by omega)]
        exact h i (Nat.le_refl i)
      simp [h0]
    · have hne : (i == n) = false := beq_eq_false_iff_ne.mpr hin
      rw [hne]; simp [ih (by omega)]

private theorem popcount_add_of_disjoint {n a b : Nat} (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (hd : disjointMask n a b = true) :
    popcount n (a + b) = popcount n a + popcount n b := by
  have hbit := (add_lt_and_hasBit_of_disjoint ha hb hd).2
  have hdisj := disjointMask_iff.mp hd
  have hgen : ∀ k ≤ n, popcount k (a + b) = popcount k a + popcount k b := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      simp only [popcount]
      rw [ih (by omega), hbit k (by omega)]
      have hdk := hdisj k (by omega)
      cases ha' : hasBit a k <;> cases hb' : hasBit b k <;> simp [ha', hb'] at hdk ⊢ <;> omega
  exact hgen n (Nat.le_refl n)

private theorem countBelow_add_of_disjoint {n a b : Nat} (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (hd : disjointMask n a b = true) {k : Nat} (hk : k ≤ n) :
    countBelow k (a + b) = countBelow k a + countBelow k b := by
  have hbit := (add_lt_and_hasBit_of_disjoint ha hb hd).2
  have hdisj := disjointMask_iff.mp hd
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [countBelow]
    rw [ih (by omega), hbit k (by omega)]
    have hdk := hdisj k (by omega)
    cases ha' : hasBit a k <;> cases hb' : hasBit b k <;> simp [ha', hb'] at hdk ⊢ <;> omega

private theorem countBelow_eq_popcount (k m : Nat) : countBelow k m = popcount k m := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [countBelow, popcount, ih]

private theorem invCount_zero_left (n b : Nat) : invCount n 0 b = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [invCount, hasBit_zero, ih]

private theorem invCount_zero_right (n a : Nat) : invCount n a 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [invCount, countBelow_eq_popcount, popcount_zero, ih]
    cases hasBit a n <;> simp

private theorem invCount_add_left {n a1 a2 b : Nat} (ha1 : a1 < 2 ^ n) (ha2 : a2 < 2 ^ n)
    (hd : disjointMask n a1 a2 = true) :
    invCount n (a1 + a2) b = invCount n a1 b + invCount n a2 b := by
  have hbit := (add_lt_and_hasBit_of_disjoint ha1 ha2 hd).2
  have hdisj := disjointMask_iff.mp hd
  have hgen : ∀ k ≤ n, invCount k (a1 + a2) b = invCount k a1 b + invCount k a2 b := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      simp only [invCount]
      rw [ih (by omega), hbit k (by omega)]
      have hdk := hdisj k (by omega)
      cases h1 : hasBit a1 k <;> cases h2 : hasBit a2 k <;> simp [h1, h2] at hdk ⊢ <;> omega
  exact hgen n (Nat.le_refl n)

private theorem invCount_add_right {n a b1 b2 : Nat} (hb1 : b1 < 2 ^ n) (hb2 : b2 < 2 ^ n)
    (hd : disjointMask n b1 b2 = true) :
    invCount n a (b1 + b2) = invCount n a b1 + invCount n a b2 := by
  have hgen : ∀ k ≤ n, invCount k a (b1 + b2) = invCount k a b1 + invCount k a b2 := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      simp only [invCount]
      rw [ih (by omega), countBelow_add_of_disjoint hb1 hb2 hd (by omega)]
      cases hasBit a k <;> simp <;> omega
  exact hgen n (Nat.le_refl n)

private theorem invCount_comm_sum {n a b : Nat} (hd : disjointMask n a b = true) :
    invCount n a b + invCount n b a = popcount n a * popcount n b := by
  have hdisj := disjointMask_iff.mp hd
  have hgen : ∀ k ≤ n, invCount k a b + invCount k b a = popcount k a * popcount k b := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      simp only [invCount, popcount, countBelow_eq_popcount]
      have hdk := hdisj k (by omega)
      have ih' := ih (by omega)
      cases ha : hasBit a k <;> cases hb : hasBit b k <;> simp [ha, hb] at hdk ⊢
      · exact ih'
      · rw [Nat.mul_add, Nat.mul_one]; omega
      · rw [Nat.add_mul, Nat.one_mul]; omega
  exact hgen n (Nat.le_refl n)

private theorem wedgeSign_sq (n a b : Nat) : wedgeSign n a b * wedgeSign n a b = 1 := by
  unfold wedgeSign
  by_cases h : invCount n a b % 2 = 0
  · simp [h]
  · have h1 : (invCount n a b % 2 == 0) = false := beq_eq_false_iff_ne.mpr h
    simp [h1, rat_neg_one_sq]

private theorem wedgeSign_zero_left (n b : Nat) : wedgeSign n 0 b = 1 := by
  unfold wedgeSign; rw [invCount_zero_left]; decide

private theorem wedgeSign_zero_right (n a : Nat) : wedgeSign n a 0 = 1 := by
  unfold wedgeSign; rw [invCount_zero_right]; decide

private theorem wedgeSign_mul_parity (p q : Nat) :
    (if p % 2 == 0 then (1 : Rat) else -1) * (if q % 2 == 0 then (1 : Rat) else -1) =
    (if (p + q) % 2 == 0 then (1 : Rat) else -1) := by
  have hp : p % 2 = 0 ∨ p % 2 = 1 := by omega
  have hq : q % 2 = 0 ∨ q % 2 = 1 := by omega
  rcases hp with h1 | h1 <;> rcases hq with h2 | h2
  · have h3 : (p + q) % 2 = 0 := by omega
    simp [h1, h2, h3]
  · have h3 : (p + q) % 2 = 1 := by omega
    simp [h1, h2, h3]
  · have h3 : (p + q) % 2 = 1 := by omega
    simp [h1, h2, h3]
  · have h3 : (p + q) % 2 = 0 := by omega
    simp [h1, h2, h3, rat_neg_one_sq]

private theorem wedgeSign_assoc {n a b c : Nat}
    (ha : a < 2 ^ n) (hb : b < 2 ^ n) (hc : c < 2 ^ n)
    (hab : disjointMask n a b = true) (hbc : disjointMask n b c = true) :
    wedgeSign n a b * wedgeSign n (a + b) c = wedgeSign n b c * wedgeSign n a (b + c) := by
  unfold wedgeSign
  rw [wedgeSign_mul_parity, wedgeSign_mul_parity]
  rw [invCount_add_left ha hb hab, invCount_add_right hb hc hbc]
  have h : (invCount n a b + (invCount n a c + invCount n b c)) =
      (invCount n b c + (invCount n a b + invCount n a c)) := by omega
  rw [h]

private theorem wedgeSign_comm {n a b : Nat} (hd : disjointMask n a b = true) :
    wedgeSign n a b * wedgeSign n b a =
      if (popcount n a * popcount n b) % 2 == 0 then 1 else -1 := by
  unfold wedgeSign
  rw [wedgeSign_mul_parity, invCount_comm_sum hd]

private theorem compMask_props {n m : Nat} (hm : m < 2 ^ n) :
    let comp := 2 ^ n - 1 - m
    comp < 2 ^ n ∧
    disjointMask n comp m = true ∧
    comp + m = 2 ^ n - 1 ∧
    ∀ i < n, hasBit comp i = !(hasBit m i) := by
  have hpos : 0 < 2 ^ n := two_pow_pos n
  have hlt : 2 ^ n - 1 - m < 2 ^ n := by omega
  have hsum : 2 ^ n - 1 - m + m = 2 ^ n - 1 := by omega
  have hbit : ∀ k m, m < 2 ^ k → ∀ i < k, hasBit (2 ^ k - 1 - m) i = !(hasBit m i) := by
    intro k
    induction k with
    | zero => intro _ _ i hi; omega
    | succ k ih =>
      intro m hm i hi
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      have hm' : m / 2 < 2 ^ k := by omega
      have hdiv_comp : (2 ^ (k + 1) - 1 - m) / 2 = 2 ^ k - 1 - m / 2 := by omega
      have hmod_comp : (2 ^ (k + 1) - 1 - m) % 2 = 1 - m % 2 := by omega
      cases i with
      | zero =>
        unfold hasBit
        simp only [Nat.pow_zero, Nat.div_one, hmod_comp]
        have hmo : m % 2 = 0 ∨ m % 2 = 1 := by omega
        rcases hmo with h0 | h0 <;> simp [h0]
      | succ i =>
        have hbi := ih (m / 2) hm' i (by omega)
        unfold hasBit at hbi ⊢
        have h1 : (2 ^ (k + 1) - 1 - m) / 2 ^ (i + 1) = (2 ^ k - 1 - m / 2) / 2 ^ i := by
          rw [Nat.pow_succ 2 i, Nat.mul_comm (2 ^ i) 2, ← Nat.div_div_eq_div_mul, hdiv_comp]
        have h2 : m / 2 ^ (i + 1) = m / 2 / 2 ^ i := by
          rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
        rw [h1, h2]; exact hbi
  have hbits := hbit n m hm
  have hdisj : disjointMask n (2 ^ n - 1 - m) m = true := by
    rw [disjointMask_iff]
    intro i hi
    rw [hbits i hi]
    cases hasBit m i <;> decide
  exact ⟨hlt, hdisj, hsum, hbits⟩


/-! ## Section 3: Exterior algebra identities and contraction -/

private def extAdd {n : Nat} (α β : Ext n) : Ext n := fun m => α m + β m

private def extDot {n : Nat} (α β : Ext n) : Rat :=
  finSum (fun m : Fin (2 ^ n) => α m * β m)

private def extBasis {n : Nat} (I : Fin (2 ^ n)) : Ext n :=
  fun m => if m = I then 1 else 0

private def IsHomogeneous {n : Nat} (k : Nat) (α : Ext n) : Prop :=
  ∀ m : Fin (2 ^ n), popcount n m.val ≠ k → α m = 0

private theorem extSmul_one {n : Nat} (α : Ext n) : extSmul 1 α = α := by
  funext m; simp [extSmul, Rat.one_mul]

private theorem extSmul_zero_scalar {n : Nat} (α : Ext n) : extSmul 0 α = extZero := by
  funext m; simp [extSmul, extZero, Rat.zero_mul]

private theorem extSmul_zero {n : Nat} (c : Rat) : extSmul c (extZero (n := n)) = extZero := by
  funext m; simp [extSmul, extZero, Rat.mul_zero]

private theorem extSmul_smul {n : Nat} (a b : Rat) (α : Ext n) :
    extSmul a (extSmul b α) = extSmul (a * b) α := by
  funext m; simp [extSmul, Rat.mul_assoc]

private theorem extSmul_add {n : Nat} (c : Rat) (α β : Ext n) :
    extSmul c (extAdd α β) = extAdd (extSmul c α) (extSmul c β) := by
  funext m; simp [extSmul, extAdd, Rat.mul_add]

private theorem extAdd_zero {n : Nat} (α : Ext n) : extAdd α extZero = α := by
  funext m; simp [extAdd, extZero, Rat.add_zero]

private theorem extZero_add {n : Nat} (α : Ext n) : extAdd extZero α = α := by
  funext m; simp [extAdd, extZero, Rat.zero_add]

private theorem extAdd_comm {n : Nat} (α β : Ext n) : extAdd α β = extAdd β α := by
  funext m; simp [extAdd, Rat.add_comm]

private theorem extAdd_assoc {n : Nat} (α β γ : Ext n) :
    extAdd (extAdd α β) γ = extAdd α (extAdd β γ) := by
  funext m; simp [extAdd, Rat.add_assoc]

private theorem extDot_comm {n : Nat} (α β : Ext n) : extDot α β = extDot β α := by
  unfold extDot; apply finSum_congr; intro m; exact Rat.mul_comm _ _

private theorem extDot_add_left {n : Nat} (α β γ : Ext n) :
    extDot (extAdd α β) γ = extDot α γ + extDot β γ := by
  unfold extDot extAdd
  trans (finSum (fun m : Fin (2 ^ n) => α m * γ m + β m * γ m))
  · apply finSum_congr; intro m; exact Rat.add_mul _ _ _
  · exact finSum_add _ _

private theorem extDot_add_right {n : Nat} (α β γ : Ext n) :
    extDot α (extAdd β γ) = extDot α β + extDot α γ := by
  rw [extDot_comm, extDot_add_left, extDot_comm β, extDot_comm γ]

private theorem extDot_smul_left {n : Nat} (c : Rat) (α β : Ext n) :
    extDot (extSmul c α) β = c * extDot α β := by
  unfold extDot extSmul
  trans (finSum (fun m : Fin (2 ^ n) => c * (α m * β m)))
  · apply finSum_congr; intro m; exact Rat.mul_assoc _ _ _
  · exact finSum_mul_left _ _

private theorem extDot_smul_right {n : Nat} (c : Rat) (α β : Ext n) :
    extDot α (extSmul c β) = c * extDot α β := by
  rw [extDot_comm, extDot_smul_left, extDot_comm]

private theorem extDot_self_eq_zero {n : Nat} {α : Ext n} (h : extDot α α = 0) : α = extZero := by
  have hall := finSum_eq_zero_of_nonneg (fun m => rat_sq_nonneg (α m)) h
  funext m
  have hm := hall m
  rcases rat_mul_eq_zero hm with h0 | h0 <;> exact h0

private theorem extDot_self_pos {n : Nat} {α : Ext n} (h : α ≠ extZero) : (0 : Rat) < extDot α α := by
  have hge : (0 : Rat) ≤ extDot α α := finSum_nonneg _ (fun m => rat_sq_nonneg (α m))
  have hne : extDot α α ≠ 0 := fun hz => h (extDot_self_eq_zero hz)
  exact Rat.lt_of_le_of_ne hge (Ne.symm hne)

private theorem wedge_zero_left {n : Nat} (β : Ext n) : wedge extZero β = extZero := by
  funext k; unfold wedge extZero
  trans (finSum (fun _ : Fin (2 ^ n) => (0 : Rat)))
  · apply finSum_congr; intro a
    trans (finSum (fun _ : Fin (2 ^ n) => (0 : Rat)))
    · apply finSum_congr; intro b; split <;> simp [Rat.mul_zero, Rat.zero_mul]
    · exact finSum_zero
  · exact finSum_zero

private theorem wedge_zero_right {n : Nat} (α : Ext n) : wedge α extZero = extZero := by
  funext k; unfold wedge extZero
  trans (finSum (fun _ : Fin (2 ^ n) => (0 : Rat)))
  · apply finSum_congr; intro a
    trans (finSum (fun _ : Fin (2 ^ n) => (0 : Rat)))
    · apply finSum_congr; intro b; split <;> simp [Rat.mul_zero]
    · exact finSum_zero
  · exact finSum_zero

private theorem wedge_add_left {n : Nat} (α1 α2 β : Ext n) :
    wedge (extAdd α1 α2) β = extAdd (wedge α1 β) (wedge α2 β) := by
  funext k; unfold wedge extAdd
  rw [← finSum_add]
  apply finSum_congr; intro a
  rw [← finSum_add]
  apply finSum_congr; intro b
  split
  · rw [Rat.mul_add, Rat.add_mul]
  · simp [Rat.add_zero]

private theorem wedge_add_right {n : Nat} (α β1 β2 : Ext n) :
    wedge α (extAdd β1 β2) = extAdd (wedge α β1) (wedge α β2) := by
  funext k; unfold wedge extAdd
  rw [← finSum_add]
  apply finSum_congr; intro a
  rw [← finSum_add]
  apply finSum_congr; intro b
  split
  · rw [Rat.mul_add]
  · simp [Rat.add_zero]

private theorem wedge_smul_left {n : Nat} (c : Rat) (α β : Ext n) :
    wedge (extSmul c α) β = extSmul c (wedge α β) := by
  funext k; unfold wedge extSmul
  rw [← finSum_mul_left]
  apply finSum_congr; intro a
  rw [← finSum_mul_left]
  apply finSum_congr; intro b
  split
  · rw [← Rat.mul_assoc (wedgeSign n a.val b.val), Rat.mul_comm (wedgeSign n a.val b.val) c,
        Rat.mul_assoc, Rat.mul_assoc, ← Rat.mul_assoc (wedgeSign n a.val b.val)]
  · simp [Rat.mul_zero]

private theorem wedge_smul_right {n : Nat} (c : Rat) (α β : Ext n) :
    wedge α (extSmul c β) = extSmul c (wedge α β) := by
  funext k; unfold wedge extSmul
  rw [← finSum_mul_left]
  apply finSum_congr; intro a
  rw [← finSum_mul_left]
  apply finSum_congr; intro b
  split
  · rw [← Rat.mul_assoc, Rat.mul_comm (wedgeSign n a.val b.val * α a) c, Rat.mul_assoc]
  · simp [Rat.mul_zero]

private theorem wedge_one_left {n : Nat} (β : Ext n) : wedge extOne β = β := by
  funext k; unfold wedge extOne
  have h0 : (0 : Nat) < 2 ^ n := two_pow_pos n
  trans (finSum (fun a : Fin (2 ^ n) => if a = ⟨0, h0⟩ then β k else 0))
  · apply finSum_congr; intro a
    by_cases ha : a = ⟨0, h0⟩
    · subst ha
      simp only [↓reduceIte, beq_self_eq_true, disjointMask_zero_left, Nat.zero_add,
        Bool.true_and, wedgeSign_zero_left, Rat.mul_one, Rat.one_mul]
      trans (finSum (fun b : Fin (2 ^ n) => if b = k then β k else 0))
      · apply finSum_congr; intro b
        by_cases hbk : b = k
        · subst hbk; simp
        · have hne : (b.val == k.val) = false := beq_eq_false_iff_ne.mpr (fun hv => hbk (Fin.ext hv))
          simp [hbk, hne]
      · exact finSum_single k (β k)
    · have hne : (a.val == 0) = false := beq_eq_false_iff_ne.mpr (fun hv => ha (Fin.ext hv))
      rw [if_neg ha]
      trans (finSum (fun _ : Fin (2 ^ n) => (0 : Rat)))
      · apply finSum_congr; intro b
        simp only [hne, Bool.false_eq_true, ↓reduceIte, Rat.mul_zero, Rat.zero_mul]
        split <;> rfl
      · exact finSum_zero
  · exact finSum_single ⟨0, h0⟩ (β k)

private theorem wedge_one_right {n : Nat} (α : Ext n) : wedge α extOne = α := by
  funext k; unfold wedge extOne
  have h0 : (0 : Nat) < 2 ^ n := two_pow_pos n
  trans (finSum (fun a : Fin (2 ^ n) => if a = k then α k else 0))
  · apply finSum_congr; intro a
    trans (finSum (fun b : Fin (2 ^ n) =>
      if b = ⟨0, h0⟩ then (if a = k then α k else 0) else 0))
    · apply finSum_congr; intro b
      by_cases hb : b = ⟨0, h0⟩
      · subst hb
        simp only [↓reduceIte, beq_self_eq_true, disjointMask_zero_right, Nat.add_zero,
          Bool.true_and, wedgeSign_zero_right, Rat.one_mul, Rat.mul_one]
        by_cases hak : a = k
        · subst hak; simp
        · have hne : (a.val == k.val) = false := beq_eq_false_iff_ne.mpr (fun hv => hak (Fin.ext hv))
          simp [hak, hne]
      · have hne : (b.val == 0) = false := beq_eq_false_iff_ne.mpr (fun hv => hb (Fin.ext hv))
        simp only [hb, ↓reduceIte, hne, Bool.false_eq_true, Rat.mul_zero]
        split <;> rfl
    · exact finSum_single ⟨0, h0⟩ _
  · exact finSum_single k (α k)

private theorem disjointMask_add_left_iff {n a b c : Nat} (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (hab : disjointMask n a b = true) :
    disjointMask n (a + b) c = true ↔ disjointMask n a c = true ∧ disjointMask n b c = true := by
  have hbit := (add_lt_and_hasBit_of_disjoint ha hb hab).2
  simp only [disjointMask_iff]
  constructor
  · intro h
    constructor
    · intro i hi; have := h i hi; rw [hbit i hi] at this
      cases ha' : hasBit a i <;> cases hb' : hasBit b i <;> cases hc' : hasBit c i <;> simp_all
    · intro i hi; have := h i hi; rw [hbit i hi] at this
      cases ha' : hasBit a i <;> cases hb' : hasBit b i <;> cases hc' : hasBit c i <;> simp_all
  · rintro ⟨h1, h2⟩ i hi
    rw [hbit i hi]
    have hi1 := h1 i hi; have hi2 := h2 i hi
    cases ha' : hasBit a i <;> cases hb' : hasBit b i <;> cases hc' : hasBit c i <;> simp_all

private theorem disjointMask_add_right_iff {n a b c : Nat} (hb : b < 2 ^ n) (hc : c < 2 ^ n)
    (hbc : disjointMask n b c = true) :
    disjointMask n a (b + c) = true ↔ disjointMask n a b = true ∧ disjointMask n a c = true := by
  rw [disjointMask_comm n a (b + c), disjointMask_add_left_iff hb hc hbc,
      disjointMask_comm n b a, disjointMask_comm n c a]

private theorem wedge_assoc {n : Nat} (α β γ : Ext n) :
    wedge (wedge α β) γ = wedge α (wedge β γ) := by
  funext k
  have hL : wedge (wedge α β) γ k =
      finSum (fun a : Fin (2 ^ n) => finSum (fun b : Fin (2 ^ n) => finSum (fun c : Fin (2 ^ n) =>
        if disjointMask n a.val b.val && disjointMask n (a.val + b.val) c.val &&
           (a.val + b.val + c.val == k.val) then
          wedgeSign n a.val b.val * wedgeSign n (a.val + b.val) c.val * (α a * β b * γ c)
        else 0))) := by
    unfold wedge
    have step1 : ∀ (ab : Fin (2 ^ n)),
        finSum (fun c : Fin (2 ^ n) =>
          if disjointMask n ab.val c.val && (ab.val + c.val == k.val) then
            wedgeSign n ab.val c.val *
              finSum (fun a : Fin (2 ^ n) => finSum (fun b : Fin (2 ^ n) =>
                if disjointMask n a.val b.val && (a.val + b.val == ab.val) then
                  wedgeSign n a.val b.val * α a * β b
                else 0)) * γ c
          else 0) =
        finSum (fun a : Fin (2 ^ n) => finSum (fun b : Fin (2 ^ n) => finSum (fun c : Fin (2 ^ n) =>
          if disjointMask n a.val b.val && (a.val + b.val == ab.val) &&
             disjointMask n ab.val c.val && (ab.val + c.val == k.val) then
            wedgeSign n a.val b.val * wedgeSign n ab.val c.val * (α a * β b * γ c)
          else 0))) := by
      intro ab
      trans (finSum (fun c : Fin (2 ^ n) => finSum (fun a : Fin (2 ^ n) => finSum (fun b : Fin (2 ^ n) =>
          if disjointMask n a.val b.val && (a.val + b.val == ab.val) &&
             disjointMask n ab.val c.val && (ab.val + c.val == k.val) then
            wedgeSign n a.val b.val * wedgeSign n ab.val c.val * (α a * β b * γ c)
          else 0))))
      · apply finSum_congr; intro c
        by_cases hc : disjointMask n ab.val c.val && (ab.val + c.val == k.val)
        · rw [if_pos hc, ← finSum_mul_left, ← finSum_mul_right]
          apply finSum_congr; intro a
          rw [← finSum_mul_left, ← finSum_mul_right]
          apply finSum_congr; intro b
          by_cases hab : disjointMask n a.val b.val && (a.val + b.val == ab.val)
          · have hcond : (disjointMask n a.val b.val && (a.val + b.val == ab.val) &&
                disjointMask n ab.val c.val && (ab.val + c.val == k.val)) = true := by
              simp only [Bool.and_eq_true] at hc hab ⊢; exact ⟨⟨hab, hc.1⟩, hc.2⟩
            rw [if_pos hab, if_pos hcond]
            have hmul : wedgeSign n ab.val c.val * (wedgeSign n a.val b.val * α a * β b) * γ c =
                wedgeSign n a.val b.val * wedgeSign n ab.val c.val * (α a * β b * γ c) := by
              rw [← Rat.mul_assoc (wedgeSign n ab.val c.val),
                  ← Rat.mul_assoc (wedgeSign n ab.val c.val),
                  Rat.mul_comm (wedgeSign n ab.val c.val) (wedgeSign n a.val b.val)]
              simp only [Rat.mul_assoc]
            exact hmul
          · have hcond : (disjointMask n a.val b.val && (a.val + b.val == ab.val) &&
                disjointMask n ab.val c.val && (ab.val + c.val == k.val)) = false := by
              cases h1 : disjointMask n a.val b.val && (a.val + b.val == ab.val)
              · simp
              · exact absurd h1 hab
            rw [if_neg hab, hcond]; simp [Rat.mul_zero, Rat.zero_mul]
        · rw [if_neg hc]
          symm
          trans (finSum (fun _ : Fin (2 ^ n) => (0 : Rat)))
          · apply finSum_congr; intro a
            trans (finSum (fun _ : Fin (2 ^ n) => (0 : Rat)))
            · apply finSum_congr; intro b
              have hcond : (disjointMask n a.val b.val && (a.val + b.val == ab.val) &&
                  disjointMask n ab.val c.val && (ab.val + c.val == k.val)) = false := by
                cases h1 : disjointMask n ab.val c.val <;> cases h2 : (ab.val + c.val == k.val) <;>
                  simp_all
              rw [hcond]; rfl
            · exact finSum_zero
          · exact finSum_zero
      · rw [finSum_comm]; apply finSum_congr; intro a; rw [finSum_comm]
    trans (finSum (fun ab : Fin (2 ^ n) =>
        finSum (fun a : Fin (2 ^ n) => finSum (fun b : Fin (2 ^ n) => finSum (fun c : Fin (2 ^ n) =>
          if disjointMask n a.val b.val && (a.val + b.val == ab.val) &&
             disjointMask n ab.val c.val && (ab.val + c.val == k.val) then
            wedgeSign n a.val b.val * wedgeSign n ab.val c.val * (α a * β b * γ c)
          else 0)))))
    · apply finSum_congr; exact step1
    · rw [finSum_comm]
      apply finSum_congr; intro a
      rw [finSum_comm]
      apply finSum_congr; intro b
      rw [finSum_comm]
      apply finSum_congr; intro c
      by_cases hab : disjointMask n a.val b.val = true
      · have hlt := (add_lt_and_hasBit_of_disjoint a.isLt b.isLt hab).1
        let ab0 : Fin (2 ^ n) := ⟨a.val + b.val, hlt⟩
        trans (finSum (fun ab : Fin (2 ^ n) =>
          if ab = ab0 then
            (if disjointMask n a.val b.val && disjointMask n (a.val + b.val) c.val &&
                (a.val + b.val + c.val == k.val) then
              wedgeSign n a.val b.val * wedgeSign n (a.val + b.val) c.val * (α a * β b * γ c)
            else 0)
          else 0))
        · apply finSum_congr; intro ab
          by_cases heq : ab = ab0
          · subst heq; simp [ab0, hab]
          · have hne : (a.val + b.val == ab.val) = false :=
              beq_eq_false_iff_ne.mpr (fun hv => heq (Fin.ext hv.symm))
            simp [heq, hne]
        · exact finSum_single ab0 _
      · have hf : disjointMask n a.val b.val = false := by
          cases h : disjointMask n a.val b.val
          · rfl
          · exact absurd h hab
        simp only [hf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact finSum_zero
  have hR : wedge α (wedge β γ) k =
      finSum (fun a : Fin (2 ^ n) => finSum (fun b : Fin (2 ^ n) => finSum (fun c : Fin (2 ^ n) =>
        if disjointMask n b.val c.val && disjointMask n a.val (b.val + c.val) &&
           (a.val + (b.val + c.val) == k.val) then
          wedgeSign n b.val c.val * wedgeSign n a.val (b.val + c.val) * (α a * β b * γ c)
        else 0))) := by
    unfold wedge
    apply finSum_congr; intro a
    have step1 : ∀ (bc : Fin (2 ^ n)),
        (if disjointMask n a.val bc.val && (a.val + bc.val == k.val) then
          wedgeSign n a.val bc.val * α a *
            finSum (fun b : Fin (2 ^ n) => finSum (fun c : Fin (2 ^ n) =>
              if disjointMask n b.val c.val && (b.val + c.val == bc.val) then
                wedgeSign n b.val c.val * β b * γ c
              else 0))
        else 0) =
        finSum (fun b : Fin (2 ^ n) => finSum (fun c : Fin (2 ^ n) =>
          if disjointMask n b.val c.val && (b.val + c.val == bc.val) &&
             disjointMask n a.val bc.val && (a.val + bc.val == k.val) then
            wedgeSign n b.val c.val * wedgeSign n a.val bc.val * (α a * β b * γ c)
          else 0)) := by
      intro bc
      by_cases ha : disjointMask n a.val bc.val && (a.val + bc.val == k.val)
      · rw [if_pos ha, ← finSum_mul_left]
        apply finSum_congr; intro b
        rw [← finSum_mul_left]
        apply finSum_congr; intro c
        by_cases hbc : disjointMask n b.val c.val && (b.val + c.val == bc.val)
        · have hcond : (disjointMask n b.val c.val && (b.val + c.val == bc.val) &&
              disjointMask n a.val bc.val && (a.val + bc.val == k.val)) = true := by
            simp only [Bool.and_eq_true] at ha hbc ⊢; exact ⟨⟨hbc, ha.1⟩, ha.2⟩
          rw [if_pos hbc, if_pos hcond]
          have hmul : wedgeSign n a.val bc.val * α a * (wedgeSign n b.val c.val * β b * γ c) =
              wedgeSign n b.val c.val * wedgeSign n a.val bc.val * (α a * β b * γ c) := by
            rw [Rat.mul_assoc (wedgeSign n a.val bc.val),
                Rat.mul_assoc (wedgeSign n b.val c.val),
                ← Rat.mul_assoc (α a) (wedgeSign n b.val c.val),
                Rat.mul_comm (α a) (wedgeSign n b.val c.val),
                ← Rat.mul_assoc (wedgeSign n a.val bc.val),
                ← Rat.mul_assoc (wedgeSign n a.val bc.val),
                Rat.mul_comm (wedgeSign n a.val bc.val) (wedgeSign n b.val c.val)]
            simp only [Rat.mul_assoc]
          exact hmul
        · have hcond : (disjointMask n b.val c.val && (b.val + c.val == bc.val) &&
              disjointMask n a.val bc.val && (a.val + bc.val == k.val)) = false := by
            cases h1 : disjointMask n b.val c.val && (b.val + c.val == bc.val)
            · simp
            · exact absurd h1 hbc
          rw [if_neg hbc, hcond]; simp [Rat.mul_zero]
      · rw [if_neg ha]
        symm
        trans (finSum (fun _ : Fin (2 ^ n) => (0 : Rat)))
        · apply finSum_congr; intro b
          trans (finSum (fun _ : Fin (2 ^ n) => (0 : Rat)))
          · apply finSum_congr; intro c
            have hcond : (disjointMask n b.val c.val && (b.val + c.val == bc.val) &&
                disjointMask n a.val bc.val && (a.val + bc.val == k.val)) = false := by
              cases h1 : disjointMask n a.val bc.val <;> cases h2 : (a.val + bc.val == k.val) <;>
                simp_all
            rw [hcond]; rfl
          · exact finSum_zero
        · exact finSum_zero
    trans (finSum (fun bc : Fin (2 ^ n) =>
        finSum (fun b : Fin (2 ^ n) => finSum (fun c : Fin (2 ^ n) =>
          if disjointMask n b.val c.val && (b.val + c.val == bc.val) &&
             disjointMask n a.val bc.val && (a.val + bc.val == k.val) then
            wedgeSign n b.val c.val * wedgeSign n a.val bc.val * (α a * β b * γ c)
          else 0))))
    · apply finSum_congr; exact step1
    · rw [finSum_comm]
      apply finSum_congr; intro b
      rw [finSum_comm]
      apply finSum_congr; intro c
      by_cases hbc : disjointMask n b.val c.val = true
      · have hlt := (add_lt_and_hasBit_of_disjoint b.isLt c.isLt hbc).1
        let bc0 : Fin (2 ^ n) := ⟨b.val + c.val, hlt⟩
        trans (finSum (fun bc : Fin (2 ^ n) =>
          if bc = bc0 then
            (if disjointMask n b.val c.val && disjointMask n a.val (b.val + c.val) &&
                (a.val + (b.val + c.val) == k.val) then
              wedgeSign n b.val c.val * wedgeSign n a.val (b.val + c.val) * (α a * β b * γ c)
            else 0)
          else 0))
        · apply finSum_congr; intro bc
          by_cases heq : bc = bc0
          · subst heq; simp [bc0, hbc]
          · have hne : (b.val + c.val == bc.val) = false :=
              beq_eq_false_iff_ne.mpr (fun hv => heq (Fin.ext hv.symm))
            simp [heq, hne]
        · exact finSum_single bc0 _
      · have hf : disjointMask n b.val c.val = false := by
          cases h : disjointMask n b.val c.val
          · rfl
          · exact absurd h hbc
        simp only [hf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact finSum_zero
  rw [hL, hR]
  apply finSum_congr; intro a
  apply finSum_congr; intro b
  apply finSum_congr; intro c
  by_cases hcondL : (disjointMask n a.val b.val && disjointMask n (a.val + b.val) c.val &&
      (a.val + b.val + c.val == k.val)) = true
  · simp only [Bool.and_eq_true, beq_iff_eq] at hcondL
    rcases hcondL with ⟨⟨hab, habc⟩, hsum⟩
    have ⟨hac, hbc⟩ := (disjointMask_add_left_iff a.isLt b.isLt hab).mp habc
    have habc' : disjointMask n a.val (b.val + c.val) = true :=
      (disjointMask_add_right_iff b.isLt c.isLt hbc).mpr ⟨hab, hac⟩
    have hcondR : (disjointMask n b.val c.val && disjointMask n a.val (b.val + c.val) &&
        (a.val + (b.val + c.val) == k.val)) = true := by
      simp only [Bool.and_eq_true, beq_iff_eq]
      exact ⟨⟨hbc, habc'⟩, by omega⟩
    rw [if_pos (by simp only [Bool.and_eq_true, beq_iff_eq]; exact ⟨⟨hab, habc⟩, hsum⟩),
        if_pos hcondR, wedgeSign_assoc a.isLt b.isLt c.isLt hab hbc]
  · have hcondR : ¬ ((disjointMask n b.val c.val && disjointMask n a.val (b.val + c.val) &&
        (a.val + (b.val + c.val) == k.val)) = true) := by
      intro hR'
      simp only [Bool.and_eq_true, beq_iff_eq] at hR'
      rcases hR' with ⟨⟨hbc, habc'⟩, hsum⟩
      have ⟨hab, hac⟩ := (disjointMask_add_right_iff b.isLt c.isLt hbc).mp habc'
      have habc : disjointMask n (a.val + b.val) c.val = true :=
        (disjointMask_add_left_iff a.isLt b.isLt hab).mpr ⟨hac, hbc⟩
      apply hcondL
      simp only [Bool.and_eq_true, beq_iff_eq]
      exact ⟨⟨hab, habc⟩, by omega⟩
    rw [if_neg hcondL, if_neg hcondR]

private theorem extOfVec_eval_two_pow {n : Nat} (v : Vec n) (i : Fin n) :
    extOfVec v ⟨2 ^ i.val, Nat.pow_lt_pow_right (by omega) i.isLt⟩ = v i := by
  unfold extOfVec
  trans (finSum (fun j : Fin n => if j = i then v i else 0))
  · apply finSum_congr; intro j
    by_cases hji : j = i
    · subst hji; simp
    · have hpow_ne : (2 ^ i.val == 2 ^ j.val) = false := by
        rw [beq_eq_false_iff_ne]
        intro heq
        have hval : i.val = j.val := by
          by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · exact Nat.ne_of_lt (Nat.pow_lt_pow_right (by omega) hlt) heq
          · exact Nat.ne_of_gt (Nat.pow_lt_pow_right (by omega) hgt) heq
        exact hji (Fin.ext hval.symm)
      simp [hji, hpow_ne]
  · exact finSum_single i (v i)

private theorem extOfVec_homogeneous {n : Nat} (v : Vec n) : IsHomogeneous 1 (extOfVec v) := by
  intro m hm
  unfold extOfVec
  trans (finSum (fun _ : Fin n => (0 : Rat)))
  · apply finSum_congr; intro i
    have hne : (m.val == 2 ^ i.val) = false := by
      rw [beq_eq_false_iff_ne]
      intro heq
      rw [heq, popcount_two_pow i.isLt] at hm
      exact hm rfl
    simp [hne]
  · exact finSum_zero

private theorem extOne_homogeneous {n : Nat} : IsHomogeneous 0 (extOne (n := n)) := by
  intro m hm
  unfold extOne
  have hne : (m.val == 0) = false := by
    rw [beq_eq_false_iff_ne]
    intro h0; rw [h0, popcount_zero] at hm; exact hm rfl
  simp [hne]

private theorem wedge_homogeneous {n p q : Nat} {α β : Ext n}
    (hα : IsHomogeneous p α) (hβ : IsHomogeneous q β) :
    IsHomogeneous (p + q) (wedge α β) := by
  intro k hk
  unfold wedge
  trans (finSum (fun _ : Fin (2 ^ n) => (0 : Rat)))
  · apply finSum_congr; intro a
    trans (finSum (fun _ : Fin (2 ^ n) => (0 : Rat)))
    · apply finSum_congr; intro b
      by_cases hcond : (disjointMask n a.val b.val && (a.val + b.val == k.val)) = true
      · rw [if_pos hcond]
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        by_cases hpa : popcount n a.val = p
        · have hpb : popcount n b.val ≠ q := by
            intro hq
            have hpk := popcount_add_of_disjoint a.isLt b.isLt hcond.1
            rw [hcond.2, hpa, hq] at hpk
            exact hk hpk
          rw [hβ b hpb, Rat.mul_zero]
        · rw [hα a hpa, Rat.mul_zero, Rat.zero_mul]
      · rw [if_neg hcond]
    · exact finSum_zero
  · exact finSum_zero

private theorem wedgeFin_homogeneous {n k : Nat} (vs : Fin k → Vec n) :
    IsHomogeneous k (wedgeFin vs) := by
  induction k with
  | zero => exact extOne_homogeneous
  | succ k ih =>
    exact wedge_homogeneous (ih (fun j => vs j.castSucc)) (extOfVec_homogeneous (vs (Fin.last k)))

private theorem wedge_comm_hom {n p q : Nat} {α β : Ext n}
    (hα : IsHomogeneous p α) (hβ : IsHomogeneous q β) :
    wedge α β = extSmul (if (p * q) % 2 == 0 then 1 else -1) (wedge β α) := by
  funext k; unfold wedge extSmul
  rw [← finSum_mul_left]
  trans (finSum (fun a : Fin (2 ^ n) => finSum (fun b : Fin (2 ^ n) =>
    (if (p * q) % 2 == 0 then 1 else -1) *
      (if disjointMask n b.val a.val && (b.val + a.val == k.val) then
        wedgeSign n b.val a.val * β b * α a
      else 0))))
  · apply finSum_congr; intro a
    apply finSum_congr; intro b
    by_cases hcond : (disjointMask n a.val b.val && (a.val + b.val == k.val)) = true
    · simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      have hcond' : (disjointMask n b.val a.val && (b.val + a.val == k.val)) = true := by
        simp only [Bool.and_eq_true, beq_iff_eq]
        exact ⟨by rw [disjointMask_comm]; exact hcond.1, by omega⟩
      rw [if_pos (by simp only [Bool.and_eq_true, beq_iff_eq]; exact hcond), if_pos hcond']
      by_cases hpa : popcount n a.val = p
      · by_cases hqb : popcount n b.val = q
        · have hs := wedgeSign_comm hcond.1
          rw [hpa, hqb] at hs
          have hsign : wedgeSign n a.val b.val =
              (if (p * q) % 2 == 0 then 1 else -1) * wedgeSign n b.val a.val := by
            calc wedgeSign n a.val b.val
                = wedgeSign n a.val b.val * (wedgeSign n b.val a.val * wedgeSign n b.val a.val) := by
                  rw [wedgeSign_sq, Rat.mul_one]
              _ = (wedgeSign n a.val b.val * wedgeSign n b.val a.val) * wedgeSign n b.val a.val := by
                  rw [Rat.mul_assoc]
              _ = (if (p * q) % 2 == 0 then 1 else -1) * wedgeSign n b.val a.val := by rw [hs]
          rw [hsign]
          simp only [Rat.mul_assoc]
          congr 1; congr 1
          exact Rat.mul_comm (α a) (β b)
        · rw [hβ b hqb]; simp [Rat.mul_zero, Rat.zero_mul]
      · rw [hα a hpa]; simp [Rat.mul_zero, Rat.zero_mul]
    · have hcond' : ¬ ((disjointMask n b.val a.val && (b.val + a.val == k.val)) = true) := by
        intro h'
        simp only [Bool.and_eq_true, beq_iff_eq] at h'
        apply hcond
        simp only [Bool.and_eq_true, beq_iff_eq]
        exact ⟨by rw [disjointMask_comm]; exact h'.1, by omega⟩
      rw [if_neg hcond, if_neg hcond', Rat.mul_zero]
  · rw [finSum_comm]
    apply finSum_congr; intro b; rw [← finSum_mul_left]

private theorem wedge_extOfVec_self {n : Nat} (v : Vec n) :
    wedge (extOfVec v) (extOfVec v) = extZero := by
  have h := wedge_comm_hom (extOfVec_homogeneous v) (extOfVec_homogeneous v)
  have h1 : (if (1 * 1) % 2 == 0 then (1 : Rat) else -1) = -1 := rfl
  rw [h1] at h
  funext k
  have hk : wedge (extOfVec v) (extOfVec v) k = -(wedge (extOfVec v) (extOfVec v) k) := by
    have := congrFun h k
    simpa [extSmul, rat_neg_one_mul] using this
  have h2 : wedge (extOfVec v) (extOfVec v) k + wedge (extOfVec v) (extOfVec v) k = 0 := by
    calc wedge (extOfVec v) (extOfVec v) k + wedge (extOfVec v) (extOfVec v) k
        = wedge (extOfVec v) (extOfVec v) k + -(wedge (extOfVec v) (extOfVec v) k) := by
          congr 1
      _ = 0 := Rat.add_neg_cancel _
  have h2' : (1 + 1 : Rat) * wedge (extOfVec v) (extOfVec v) k = 0 := by
    rw [Rat.add_mul, Rat.one_mul]; exact h2
  rcases rat_mul_eq_zero h2' with h2z | hz
  · exfalso
    have hpos1 : (0 : Rat) < 1 := by decide
    have hstep : (1 : Rat) + 0 < 1 + 1 := Rat.add_lt_add_left.mpr hpos1
    rw [Rat.add_zero, h2z] at hstep
    exact Rat.not_le.mpr hstep (Rat.le_of_lt hpos1)
  · exact hz

private theorem extOfVec_vzero {n : Nat} : extOfVec (vzero (n := n)) = extZero := by
  funext m; unfold extOfVec vzero extZero
  trans (finSum (fun _ : Fin n => (0 : Rat)))
  · apply finSum_congr; intro i; split <;> rfl
  · exact finSum_zero

private theorem extOfVec_vadd {n : Nat} (u v : Vec n) :
    extOfVec (vadd u v) = extAdd (extOfVec u) (extOfVec v) := by
  funext m; unfold extOfVec vadd extAdd
  rw [← finSum_add]
  apply finSum_congr; intro i; split <;> simp [Rat.add_zero]

private theorem extOfVec_vsmul {n : Nat} (c : Rat) (v : Vec n) :
    extOfVec (vsmul c v) = extSmul c (extOfVec v) := by
  funext m; unfold extOfVec vsmul extSmul
  rw [← finSum_mul_left]
  apply finSum_congr; intro i; split <;> simp [Rat.mul_zero]

private theorem wedge_wedgeFin_self_mem {n k : Nat} (vs : Fin k → Vec n) (j : Fin k) :
    wedge (wedgeFin vs) (extOfVec (vs j)) = extZero := by
  induction k with
  | zero => exact j.elim0
  | succ k ih =>
    simp only [wedgeFin]
    by_cases hj : j = Fin.last k
    · subst hj
      rw [wedge_assoc, wedge_extOfVec_self, wedge_zero_right]
    · have hjlt : j.val < k := by
        have := j.isLt; have : j.val ≠ k := fun h => hj (Fin.ext h); omega
      let j' : Fin k := ⟨j.val, hjlt⟩
      have hvs : vs j = vs j'.castSucc := rfl
      rw [hvs, wedge_assoc]
      have hcomm := wedge_comm_hom (extOfVec_homogeneous (vs (Fin.last k)))
        (extOfVec_homogeneous (vs j'.castSucc))
      rw [hcomm, wedge_smul_right, ← wedge_assoc, ih (fun i => vs i.castSucc) j',
          wedge_zero_left, extSmul_zero]

private theorem wedge_extOfVec_linComb_zero {n k : Nat} {α : Ext n} {vs : Fin k → Vec n}
    (h : ∀ j, wedge α (extOfVec (vs j)) = extZero) (c : Fin k → Rat) :
    wedge α (extOfVec (linComb c vs)) = extZero := by
  induction k with
  | zero =>
    have h0 : linComb c vs = vzero := rfl
    rw [h0, extOfVec_vzero, wedge_zero_right]
  | succ k ih =>
    have hsplit : linComb c vs =
        vadd (linComb (fun j => c j.castSucc) (fun j => vs j.castSucc))
             (vsmul (c (Fin.last k)) (vs (Fin.last k))) := by
      funext i; rfl
    rw [hsplit, extOfVec_vadd, extOfVec_vsmul, wedge_add_right, wedge_smul_right,
        ih (fun j => h j.castSucc), h (Fin.last k), extSmul_zero, extAdd_zero]

private def appendVec {n a b : Nat} (us : Fin a → Vec n) (vs : Fin b → Vec n) :
    Fin (a + b) → Vec n :=
  fun i => if h : i.val < a then us ⟨i.val, h⟩ else vs ⟨i.val - a, by omega⟩

private theorem wedgeFin_append {n a b : Nat} (us : Fin a → Vec n) (vs : Fin b → Vec n) :
    wedgeFin (appendVec us vs) = wedge (wedgeFin us) (wedgeFin vs) := by
  induction b with
  | zero =>
    rw [wedgeFin, wedge_one_right]
    congr 1; funext i; simp [appendVec]
  | succ b ih =>
    have hstep : wedgeFin (appendVec us vs) =
        wedge (wedgeFin (appendVec us (fun j : Fin b => vs j.castSucc)))
              (extOfVec (vs (Fin.last b))) := by
      change wedge (wedgeFin (fun i : Fin (a + b) => appendVec us vs i.castSucc))
        (extOfVec (appendVec us vs (Fin.last (a + b)))) = _
      refine congrArg₂ wedge ?_ ?_
      · congr 1
      · congr 1
        simp only [appendVec, Fin.val_last]
        have hnot : ¬ (a + b < a) := by omega
        rw [dif_neg hnot]
        congr 1; apply Fin.ext; simp only [Fin.val_last]; omega
    rw [hstep, ih (fun j => vs j.castSucc), wedge_assoc]; rfl

/-! ### Contraction `contractMask` and graded Leibniz rule -/

private theorem contractMask_zero_left {n : Nat} (β : Ext n) :
    contractMask ⟨0, two_pow_pos n⟩ β = β := by
  funext J; unfold contractMask
  have hcond : (disjointMask n 0 J.val && decide (0 + J.val < 2 ^ n)) = true := by
    simp [disjointMask_zero_left, J.isLt]
  rw [dif_pos hcond, wedgeSign_zero_left, Rat.one_mul]
  congr 1; apply Fin.ext; simp

private theorem contractMask_eval_zero {n : Nat} (I : Fin (2 ^ n)) (β : Ext n) :
    contractMask I β ⟨0, two_pow_pos n⟩ = β I := by
  unfold contractMask
  have hcond : (disjointMask n I.val 0 && decide (I.val + 0 < 2 ^ n)) = true := by
    simp [disjointMask_zero_right, I.isLt]
  rw [dif_pos hcond, wedgeSign_zero_right, Rat.one_mul]
  congr 1

private theorem contractMask_zero_right {n : Nat} (I : Fin (2 ^ n)) :
    contractMask I extZero = extZero := by
  funext J; unfold contractMask extZero
  split <;> simp [Rat.mul_zero]

private theorem contractMask_add {n : Nat} (I : Fin (2 ^ n)) (α β : Ext n) :
    contractMask I (extAdd α β) = extAdd (contractMask I α) (contractMask I β) := by
  funext J; simp only [contractMask, extAdd]
  split
  · rw [Rat.mul_add]
  · simp [Rat.add_zero]

private theorem contractMask_smul {n : Nat} (I : Fin (2 ^ n)) (c : Rat) (β : Ext n) :
    contractMask I (extSmul c β) = extSmul c (contractMask I β) := by
  funext J; simp only [contractMask, extSmul]
  split
  · rw [← Rat.mul_assoc, Rat.mul_comm (wedgeSign n I.val J.val) c, Rat.mul_assoc]
  · simp [Rat.mul_zero]

private theorem contractMask_comp {n : Nat} (I1 I2 : Fin (2 ^ n))
    (hd : disjointMask n I1.val I2.val = true) (β : Ext n) :
    contractMask I2 (contractMask I1 β) =
      extSmul (wedgeSign n I1.val I2.val)
        (contractMask ⟨I1.val + I2.val, (add_lt_and_hasBit_of_disjoint I1.isLt I2.isLt hd).1⟩ β) := by
  funext J; simp only [contractMask, extSmul]
  by_cases h1 : (disjointMask n I2.val J.val && decide (I2.val + J.val < 2 ^ n)) = true
  · rw [dif_pos h1]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    rcases h1 with ⟨hd2J, hlt2J⟩
    by_cases h2 : (disjointMask n I1.val (I2.val + J.val) && decide (I1.val + (I2.val + J.val) < 2 ^ n)) = true
    · rw [dif_pos h2]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      rcases h2 with ⟨hd1_2J, hlt12J⟩
      have ⟨_, hd1J⟩ := (disjointMask_add_right_iff I2.isLt J.isLt hd2J).mp hd1_2J
      have hd12J : disjointMask n (I1.val + I2.val) J.val = true :=
        (disjointMask_add_left_iff I1.isLt I2.isLt hd).mpr ⟨hd1J, hd2J⟩
      have hcond : (disjointMask n (I1.val + I2.val) J.val &&
          decide (I1.val + I2.val + J.val < 2 ^ n)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hd12J, by omega⟩
      rw [dif_pos hcond, ← Rat.mul_assoc, ← Rat.mul_assoc]
      have hsign : wedgeSign n I2.val J.val * wedgeSign n I1.val (I2.val + J.val) =
          wedgeSign n I1.val I2.val * wedgeSign n (I1.val + I2.val) J.val :=
        (wedgeSign_assoc I1.isLt I2.isLt J.isLt hd hd2J).symm
      rw [hsign]
      congr 1; congr 1; apply Fin.ext; simp only; omega
    · rw [dif_neg h2, Rat.mul_zero]
      have hneg : ¬ ((disjointMask n (I1.val + I2.val) J.val &&
          decide (I1.val + I2.val + J.val < 2 ^ n)) = true) := by
        intro hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        have ⟨hd1J, _⟩ := (disjointMask_add_left_iff I1.isLt I2.isLt hd).mp hc.1
        have hd1_2J : disjointMask n I1.val (I2.val + J.val) = true :=
          (disjointMask_add_right_iff I2.isLt J.isLt hd2J).mpr ⟨hd, hd1J⟩
        apply h2
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hd1_2J, by omega⟩
      rw [dif_neg hneg, Rat.mul_zero]
  · rw [dif_neg h1]
    have hneg : ¬ ((disjointMask n (I1.val + I2.val) J.val &&
        decide (I1.val + I2.val + J.val < 2 ^ n)) = true) := by
      intro hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have ⟨_, hd2J⟩ := (disjointMask_add_left_iff I1.isLt I2.isLt hd).mp hc.1
      apply h1
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hd2J, by omega⟩
    rw [dif_neg hneg, Rat.mul_zero]

private theorem contractMask_single_extOfVec {n : Nat} (i : Fin n) (v : Vec n) :
    contractMask ⟨2 ^ i.val, Nat.pow_lt_pow_right (by omega) i.isLt⟩ (extOfVec v) =
      extSmul (v i) extOne := by
  funext J; unfold contractMask extSmul extOne
  by_cases hJ : J.val = 0
  · have hcond : (disjointMask n (2 ^ i.val) J.val && decide (2 ^ i.val + J.val < 2 ^ n)) = true := by
      have hlt2 : 2 ^ i.val < 2 ^ n := Nat.pow_lt_pow_right (by omega) i.isLt
      rw [hJ]; simp [disjointMask_zero_right, hlt2]
    rw [dif_pos hcond]
    simp only [hJ, beq_self_eq_true, ↓reduceIte, Rat.mul_one, wedgeSign_zero_right, Rat.one_mul]
    have hfin : (⟨2 ^ i.val + 0, by rw [Nat.add_zero]; exact Nat.pow_lt_pow_right (by omega) i.isLt⟩ : Fin (2 ^ n)) =
        ⟨2 ^ i.val, Nat.pow_lt_pow_right (by omega) i.isLt⟩ := by apply Fin.ext; simp
    rw [hfin, extOfVec_eval_two_pow]
  · have hne : (J.val == 0) = false := beq_eq_false_iff_ne.mpr hJ
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Rat.mul_zero]
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have hpopJ : popcount n J.val ≠ 0 := by
        intro hp; exact hJ ((popcount_eq_zero_iff J.isLt).mp hp)
      have hpop := popcount_add_of_disjoint (Nat.pow_lt_pow_right (by omega) i.isLt) J.isLt hcond.1
      rw [popcount_two_pow i.isLt] at hpop
      have hne1 : popcount n (2 ^ i.val + J.val) ≠ 1 := by omega
      rw [extOfVec_homogeneous v _ hne1, Rat.mul_zero]
    · rfl

private theorem ext_eq_sum_basis {n : Nat} (α : Ext n) :
    ∀ m, α m = finSum (fun A : Fin (2 ^ n) => α A * extBasis A m) := by
  intro m
  trans (finSum (fun A : Fin (2 ^ n) => if A = m then α m else 0))
  · exact (finSum_single m (α m)).symm
  · apply finSum_congr; intro A
    unfold extBasis
    by_cases h : m = A
    · subst h; simp [Rat.mul_one]
    · have h' : A ≠ m := Ne.symm h
      simp [h, h', Rat.mul_zero]

private theorem wedge_basis {n : Nat} (A B : Fin (2 ^ n)) :
    wedge (extBasis A) (extBasis B) =
      fun k => if disjointMask n A.val B.val && (A.val + B.val == k.val) then
        wedgeSign n A.val B.val else 0 := by
  funext k; unfold wedge extBasis
  trans (finSum (fun a : Fin (2 ^ n) => if a = A then
      (if disjointMask n A.val B.val && (A.val + B.val == k.val) then wedgeSign n A.val B.val else 0)
    else 0))
  · apply finSum_congr; intro a
    by_cases ha : a = A
    · subst a
      rw [if_pos rfl]
      trans (finSum (fun b : Fin (2 ^ n) => if b = B then
          (if disjointMask n A.val B.val && (A.val + B.val == k.val) then wedgeSign n A.val B.val else 0)
        else 0))
      · apply finSum_congr; intro b
        by_cases hb : b = B
        · subst b; simp [Rat.mul_one]
        · rw [if_neg hb, if_neg hb]
          split <;> simp [Rat.mul_zero]
      · rw [if_pos rfl]; exact finSum_single B _
    · rw [if_neg ha, if_neg ha]
      trans (finSum (fun _ : Fin (2 ^ n) => (0 : Rat)))
      · apply finSum_congr; intro b
        split <;> simp [Rat.mul_zero, Rat.zero_mul]
      · exact finSum_zero
  · exact finSum_single A _

private theorem contractMask_basis {n : Nat} (I A : Fin (2 ^ n)) :
    contractMask I (extBasis A) =
      fun J => if disjointMask n I.val J.val && (I.val + J.val == A.val) then
        wedgeSign n I.val J.val else 0 := by
  funext J; simp only [contractMask, extBasis]
  by_cases h1 : (disjointMask n I.val J.val && decide (I.val + J.val < 2 ^ n)) = true
  · rw [dif_pos h1]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    by_cases h2 : I.val + J.val = A.val
    · have hfin : (⟨I.val + J.val, h1.2⟩ : Fin (2 ^ n)) = A := Fin.ext h2
      rw [if_pos hfin, Rat.mul_one, if_pos (by simp [h1.1, h2])]
    · have hfin : (⟨I.val + J.val, h1.2⟩ : Fin (2 ^ n)) ≠ A := fun h => h2 (congrArg Fin.val h)
      have hne : (I.val + J.val == A.val) = false := beq_eq_false_iff_ne.mpr h2
      rw [if_neg hfin, Rat.mul_zero, if_neg (by simp [hne])]
  · rw [dif_neg h1]
    have hneg : ¬ ((disjointMask n I.val J.val && (I.val + J.val == A.val)) = true) := by
      intro hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      apply h1
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hc.1, by omega⟩
    rw [if_neg hneg]

private theorem clearBit_props {n m : Nat} (hm : m < 2 ^ n) {i : Fin n}
    (hi : hasBit m i.val = true) :
    let m' := m - 2 ^ i.val
    2 ^ i.val ≤ m ∧ m' < 2 ^ n ∧ disjointMask n (2 ^ i.val) m' = true ∧
    2 ^ i.val + m' = m ∧ hasBit m' i.val = false ∧
    ∀ j < n, j ≠ i.val → hasBit m' j = hasBit m j := by
  have hpow_le : 2 ^ i.val ≤ m := by
    unfold hasBit at hi
    have hmod : (m / 2 ^ i.val) % 2 = 1 := beq_iff_eq.mp hi
    have hdiv_pos : 1 ≤ m / 2 ^ i.val := by
      cases hq : m / 2 ^ i.val with
      | zero => rw [hq] at hmod; simp at hmod
      | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
    have hq := Nat.div_add_mod m (2 ^ i.val)
    have hle : 2 ^ i.val ≤ 2 ^ i.val * (m / 2 ^ i.val) := by
      calc 2 ^ i.val = 2 ^ i.val * 1 := (Nat.mul_one _).symm
        _ ≤ 2 ^ i.val * (m / 2 ^ i.val) := Nat.mul_le_mul_left _ hdiv_pos
    omega
  have hlt' : m - 2 ^ i.val < 2 ^ n := by
    have hsub : m - 2 ^ i.val ≤ m := Nat.sub_le m _
    omega
  have hadd : 2 ^ i.val + (m - 2 ^ i.val) = m := Nat.add_sub_of_le hpow_le
  have hbit_i : hasBit (m - 2 ^ i.val) i.val = false := by
    unfold hasBit at hi ⊢
    have hmod : (m / 2 ^ i.val) % 2 = 1 := beq_iff_eq.mp hi
    have hdiv : (m - 2 ^ i.val) / 2 ^ i.val = m / 2 ^ i.val - 1 := by
      have h1 : m = (m - 2 ^ i.val) + 1 * 2 ^ i.val := by rw [Nat.one_mul, Nat.add_comm]; exact hadd.symm
      have h2 := Nat.add_mul_div_right (m - 2 ^ i.val) 1 (two_pow_pos i.val)
      rw [← h1] at h2
      exact Nat.eq_sub_of_add_eq h2.symm
    rw [hdiv]
    have hdiv_pos : 1 ≤ m / 2 ^ i.val := by
      cases hq : m / 2 ^ i.val with
      | zero => rw [hq] at hmod; simp at hmod
      | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
    have hmod0 : (m / 2 ^ i.val - 1) % 2 = 0 := by
      generalize m / 2 ^ i.val = q at hmod hdiv_pos ⊢
      omega
    rw [hmod0]; decide
  have hdisj : disjointMask n (2 ^ i.val) (m - 2 ^ i.val) = true := by
    rw [disjointMask_iff]
    intro j _
    rw [hasBit_two_pow]
    by_cases hij : i.val = j
    · subst hij; simp [hbit_i]
    · have hne : (i.val == j) = false := beq_eq_false_iff_ne.mpr hij
      simp [hne]
  have hbits : ∀ j < n, j ≠ i.val → hasBit (m - 2 ^ i.val) j = hasBit m j := by
    intro j hj hne
    have h := (add_lt_and_hasBit_of_disjoint (Nat.pow_lt_pow_right (by omega) i.isLt) hlt' hdisj).2 j hj
    rw [hadd, hasBit_two_pow] at h
    have hbe : (i.val == j) = false := beq_eq_false_iff_ne.mpr (Ne.symm hne)
    rw [hbe, Bool.false_or] at h
    exact h.symm
  exact ⟨hpow_le, hlt', hdisj, hadd, hbit_i, hbits⟩

private theorem contractMask_single_leibniz_basis {n : Nat} (i : Fin n) (A B : Fin (2 ^ n)) :
    let ei : Fin (2 ^ n) := ⟨2 ^ i.val, Nat.pow_lt_pow_right (by omega) i.isLt⟩
    contractMask ei (wedge (extBasis A) (extBasis B)) =
      extAdd (wedge (contractMask ei (extBasis A)) (extBasis B))
        (extSmul (if popcount n A.val % 2 == 0 then 1 else -1)
          (wedge (extBasis A) (contractMask ei (extBasis B)))) := by
  intro ei
  have hei_pop : popcount n ei.val = 1 := popcount_two_pow i.isLt
  have hdisj_ei_iff : ∀ m < 2 ^ n, disjointMask n ei.val m = true ↔ hasBit m i.val = false := by
    intro m _
    rw [disjointMask_iff]
    constructor
    · intro h; have := h i.val i.isLt; rw [hasBit_two_pow] at this
      cases hm : hasBit m i.val <;> simp [hm] at this ⊢
    · intro hm j _; rw [hasBit_two_pow]
      by_cases hij : i.val = j
      · subst hij; simp [hm]
      · simp [beq_eq_false_iff_ne.mpr hij]
  have hcontract_eq : ∀ (X : Fin (2 ^ n)),
      contractMask ei (extBasis X) =
        if h : hasBit X.val i.val = true then
          let hcl := clearBit_props X.isLt h
          extSmul (wedgeSign n ei.val (X.val - ei.val)) (extBasis ⟨X.val - ei.val, hcl.2.1⟩)
        else extZero := by
    intro X
    rw [contractMask_basis]
    split
    · rename_i hX
      have hcl := clearBit_props X.isLt hX
      funext J; simp only [extSmul, extBasis]
      by_cases hJ : J = ⟨X.val - ei.val, hcl.2.1⟩
      · subst hJ
        have hcond : (disjointMask n ei.val (X.val - ei.val) && (ei.val + (X.val - ei.val) == X.val)) = true := by
          simp [ei, hcl.2.2.1, hcl.2.2.2.1]
        rw [if_pos hcond, if_pos rfl, Rat.mul_one]
      · have hneg : ¬ ((disjointMask n ei.val J.val && (ei.val + J.val == X.val)) = true) := by
          intro hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
          apply hJ; apply Fin.ext; simp only; omega
        rw [if_neg hneg, if_neg hJ, Rat.mul_zero]
    · rename_i hX
      have hXf : hasBit X.val i.val = false := by
        cases h : hasBit X.val i.val
        · rfl
        · exact absurd h hX
      funext J; simp only [extZero]
      have hneg : ¬ ((disjointMask n ei.val J.val && (ei.val + J.val == X.val)) = true) := by
        intro hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
        have hb := (add_lt_and_hasBit_of_disjoint ei.isLt J.isLt hc.1).2 i.val i.isLt
        rw [hc.2, hXf, hasBit_two_pow] at hb; simp at hb
      rw [if_neg hneg]
  have hwedge_eq : wedge (extBasis A) (extBasis B) =
      if h : disjointMask n A.val B.val = true then
        extSmul (wedgeSign n A.val B.val)
          (extBasis ⟨A.val + B.val, (add_lt_and_hasBit_of_disjoint A.isLt B.isLt h).1⟩)
      else extZero := by
    rw [wedge_basis]
    split
    · rename_i hd
      funext k; simp only [extSmul, extBasis]
      by_cases hk : k = ⟨A.val + B.val, (add_lt_and_hasBit_of_disjoint A.isLt B.isLt hd).1⟩
      · subst hk; simp [hd, Rat.mul_one]
      · have hne : (A.val + B.val == k.val) = false :=
          beq_eq_false_iff_ne.mpr (fun hv => hk (Fin.ext hv.symm))
        simp [hk, hne, Rat.mul_zero]
    · rename_i hd
      have hdf : disjointMask n A.val B.val = false := by
        cases h : disjointMask n A.val B.val
        · rfl
        · exact absurd h hd
      funext k; simp [hdf, extZero]
  cases hA : hasBit A.val i.val <;> cases hB : hasBit B.val i.val
  · rw [hcontract_eq A, hcontract_eq B, dif_neg (by simp [hA]), dif_neg (by simp [hB]),
        wedge_zero_left, wedge_zero_right, extSmul_zero, extAdd_zero, hwedge_eq]
    split
    · rename_i hd
      rw [contractMask_smul, hcontract_eq]
      have hABf : hasBit (A.val + B.val) i.val = false := by
        rw [(add_lt_and_hasBit_of_disjoint A.isLt B.isLt hd).2 i.val i.isLt, hA, hB]; rfl
      rw [dif_neg (by simp [hABf]), extSmul_zero]
    · rw [contractMask_zero_right]
  · have hclB := clearBit_props B.isLt hB
    let B' : Fin (2 ^ n) := ⟨B.val - ei.val, hclB.2.1⟩
    rw [hcontract_eq A, hcontract_eq B, dif_neg (by simp [hA]), dif_pos hB,
        wedge_zero_left, extZero_add, wedge_smul_right, extSmul_smul, hwedge_eq]
    by_cases hd : disjointMask n A.val B.val = true
    · rw [dif_pos hd, contractMask_smul, hcontract_eq]
      have hABt : hasBit (A.val + B.val) i.val = true := by
        rw [(add_lt_and_hasBit_of_disjoint A.isLt B.isLt hd).2 i.val i.isLt, hA, hB]; rfl
      rw [dif_pos hABt, extSmul_smul]
      have hdAB' : disjointMask n A.val B'.val = true := by
        rw [← hclB.2.2.2.1] at hd
        exact ((disjointMask_add_right_iff ei.isLt B'.isLt hclB.2.2.1).mp hd).2
      have hAB_sub : A.val + B.val - ei.val = A.val + B'.val := by
        have := hclB.1; simp only [B', ei]; omega
      have hbasis_eq : (⟨A.val + B.val - ei.val, (clearBit_props (add_lt_and_hasBit_of_disjoint A.isLt B.isLt hd).1 hABt).2.1⟩ : Fin (2 ^ n)) =
          ⟨A.val + B'.val, (add_lt_and_hasBit_of_disjoint A.isLt B'.isLt hdAB').1⟩ :=
        Fin.ext hAB_sub
      rw [hbasis_eq]
      have hR : wedge (extBasis A) (extBasis B') =
          extSmul (wedgeSign n A.val B'.val)
            (extBasis ⟨A.val + B'.val, (add_lt_and_hasBit_of_disjoint A.isLt B'.isLt hdAB').1⟩) := by
        rw [wedge_basis]; funext k; simp only [extSmul, extBasis]
        by_cases hk : k = ⟨A.val + B'.val, (add_lt_and_hasBit_of_disjoint A.isLt B'.isLt hdAB').1⟩
        · subst hk; simp [hdAB', Rat.mul_one]
        · have hne : (A.val + B'.val == k.val) = false :=
            beq_eq_false_iff_ne.mpr (fun hv => hk (Fin.ext hv.symm))
          simp [hk, hne, Rat.mul_zero]
      rw [hR, extSmul_smul]
      congr 1
      have hd_eiA : disjointMask n ei.val A.val = true := (hdisj_ei_iff A.val A.isLt).mpr hA
      have hd_Aei : disjointMask n A.val ei.val = true := by rw [disjointMask_comm]; exact hd_eiA
      rw [hAB_sub, ← hclB.2.2.2.1]
      unfold wedgeSign
      rw [wedgeSign_mul_parity, wedgeSign_mul_parity, wedgeSign_mul_parity]
      rw [invCount_add_right ei.isLt B'.isLt hclB.2.2.1,
          invCount_add_right A.isLt B'.isLt hdAB']
      have hcomm := invCount_comm_sum hd_Aei
      rw [hei_pop, Nat.mul_one] at hcomm
      have hpar : (invCount n A.val ei.val + invCount n A.val B'.val +
          (invCount n ei.val A.val + invCount n ei.val B'.val)) % 2 =
          (popcount n A.val + invCount n ei.val B'.val + invCount n A.val B'.val) % 2 := by omega
      rw [hpar]
      have hB'_eq : 2 ^ i.val + (B.val - 2 ^ i.val) - ei.val = B'.val := by simp only [B', ei]; omega
      rw [hB'_eq]
    · rw [dif_neg hd, contractMask_zero_right]
      have hnd : disjointMask n A.val B'.val = false := by
        cases h : disjointMask n A.val B'.val
        · rfl
        · exfalso; apply hd
          rw [← hclB.2.2.2.1]
          have hd_Aei : disjointMask n A.val ei.val = true := by
            rw [disjointMask_comm]; exact (hdisj_ei_iff A.val A.isLt).mpr hA
          exact (disjointMask_add_right_iff ei.isLt B'.isLt hclB.2.2.1).mpr ⟨hd_Aei, h⟩
      have hR : wedge (extBasis A) (extBasis B') = extZero := by
        rw [wedge_basis]; funext k; simp [hnd, extZero]
      rw [hR, extSmul_zero]
  · have hclA := clearBit_props A.isLt hA
    let A' : Fin (2 ^ n) := ⟨A.val - ei.val, hclA.2.1⟩
    rw [hcontract_eq A, hcontract_eq B, dif_pos hA, dif_neg (by simp [hB]),
        wedge_zero_right, extSmul_zero, extAdd_zero, wedge_smul_left, hwedge_eq]
    by_cases hd : disjointMask n A.val B.val = true
    · rw [dif_pos hd, contractMask_smul, hcontract_eq]
      have hABt : hasBit (A.val + B.val) i.val = true := by
        rw [(add_lt_and_hasBit_of_disjoint A.isLt B.isLt hd).2 i.val i.isLt, hA, hB]; rfl
      rw [dif_pos hABt, extSmul_smul]
      have hdA'B : disjointMask n A'.val B.val = true := by
        rw [← hclA.2.2.2.1] at hd
        exact ((disjointMask_add_left_iff ei.isLt A'.isLt hclA.2.2.1).mp hd).2
      have hAB_sub : A.val + B.val - ei.val = A'.val + B.val := by
        have := hclA.1; simp only [A', ei]; omega
      have hbasis_eq : (⟨A.val + B.val - ei.val, (clearBit_props (add_lt_and_hasBit_of_disjoint A.isLt B.isLt hd).1 hABt).2.1⟩ : Fin (2 ^ n)) =
          ⟨A'.val + B.val, (add_lt_and_hasBit_of_disjoint A'.isLt B.isLt hdA'B).1⟩ :=
        Fin.ext hAB_sub
      rw [hbasis_eq]
      have hR : wedge (extBasis A') (extBasis B) =
          extSmul (wedgeSign n A'.val B.val)
            (extBasis ⟨A'.val + B.val, (add_lt_and_hasBit_of_disjoint A'.isLt B.isLt hdA'B).1⟩) := by
        rw [wedge_basis]; funext k; simp only [extSmul, extBasis]
        by_cases hk : k = ⟨A'.val + B.val, (add_lt_and_hasBit_of_disjoint A'.isLt B.isLt hdA'B).1⟩
        · subst hk; simp [hdA'B, Rat.mul_one]
        · have hne : (A'.val + B.val == k.val) = false :=
            beq_eq_false_iff_ne.mpr (fun hv => hk (Fin.ext hv.symm))
          simp [hk, hne, Rat.mul_zero]
      rw [hR, extSmul_smul]
      congr 1
      rw [hAB_sub, ← hclA.2.2.2.1]
      unfold wedgeSign
      rw [wedgeSign_mul_parity, wedgeSign_mul_parity]
      rw [invCount_add_left ei.isLt A'.isLt hclA.2.2.1,
          invCount_add_right A'.isLt B.isLt hdA'B]
      have hpar : (invCount n ei.val B.val + invCount n A'.val B.val +
          (invCount n ei.val A'.val + invCount n ei.val B.val)) % 2 =
          (invCount n ei.val A'.val + invCount n A'.val B.val) % 2 := by omega
      rw [hpar]
      have hA'_eq : 2 ^ i.val + (A.val - 2 ^ i.val) - ei.val = A'.val := by simp only [A', ei]; omega
      rw [hA'_eq]
    · rw [dif_neg hd, contractMask_zero_right]
      have hnd : disjointMask n A'.val B.val = false := by
        cases h : disjointMask n A'.val B.val
        · rfl
        · exfalso; apply hd
          rw [← hclA.2.2.2.1]
          have hd_eiB : disjointMask n ei.val B.val = true := (hdisj_ei_iff B.val B.isLt).mpr hB
          exact (disjointMask_add_left_iff ei.isLt A'.isLt hclA.2.2.1).mpr ⟨hd_eiB, h⟩
      have hR : wedge (extBasis A') (extBasis B) = extZero := by
        rw [wedge_basis]; funext k; simp [hnd, extZero]
      rw [hR, extSmul_zero]
  · have hndAB : disjointMask n A.val B.val = false := by
      cases h : disjointMask n A.val B.val
      · rfl
      · have := disjointMask_iff.mp h i.val i.isLt; simp [hA, hB] at this
    rw [hwedge_eq, dif_neg (by simp [hndAB]), contractMask_zero_right]
    have hclA := clearBit_props A.isLt hA
    have hclB := clearBit_props B.isLt hB
    let A' : Fin (2 ^ n) := ⟨A.val - ei.val, hclA.2.1⟩
    let B' : Fin (2 ^ n) := ⟨B.val - ei.val, hclB.2.1⟩
    rw [hcontract_eq A, hcontract_eq B, dif_pos hA, dif_pos hB,
        wedge_smul_left, wedge_smul_right, extSmul_smul]
    by_cases hd' : disjointMask n A'.val B'.val = true
    · have hdA'B : disjointMask n A'.val B.val = true := by
        rw [← hclB.2.2.2.1]
        have hd_A'ei : disjointMask n A'.val ei.val = true := by
          rw [disjointMask_comm]; exact hclA.2.2.1
        exact (disjointMask_add_right_iff ei.isLt B'.isLt hclB.2.2.1).mpr ⟨hd_A'ei, hd'⟩
      have hdAB' : disjointMask n A.val B'.val = true := by
        rw [← hclA.2.2.2.1]
        exact (disjointMask_add_left_iff ei.isLt A'.isLt hclA.2.2.1).mpr ⟨hclB.2.2.1, hd'⟩
      have hsum_eq : A'.val + B.val = A.val + B'.val := by
        have := hclA.1; have := hclB.1; simp only [A', B', ei]; omega
      have hlt_sum := (add_lt_and_hasBit_of_disjoint A'.isLt B.isLt hdA'B).1
      let K : Fin (2 ^ n) := ⟨A'.val + B.val, hlt_sum⟩
      have hW1 : wedge (extBasis A') (extBasis B) = extSmul (wedgeSign n A'.val B.val) (extBasis K) := by
        rw [wedge_basis]; funext k; simp only [extSmul, extBasis]
        by_cases hk : k = K
        · subst hk; simp [K, hdA'B, Rat.mul_one]
        · have hne : (A'.val + B.val == k.val) = false :=
            beq_eq_false_iff_ne.mpr (fun hv => hk (Fin.ext hv.symm))
          simp [hk, hne, Rat.mul_zero]
      have hW2 : wedge (extBasis A) (extBasis B') = extSmul (wedgeSign n A.val B'.val) (extBasis K) := by
        rw [wedge_basis]; funext k; simp only [extSmul, extBasis]
        by_cases hk : k = K
        · subst hk; simp [K, hdAB', hsum_eq, Rat.mul_one]
        · have hne : (A.val + B'.val == k.val) = false :=
            beq_eq_false_iff_ne.mpr (fun hv => hk (Fin.ext (hsum_eq.trans hv).symm))
          simp [hk, hne, Rat.mul_zero]
      rw [hW1, hW2, extSmul_smul, extSmul_smul]
      have hpopA : popcount n A.val = 1 + popcount n A'.val := by
        have := popcount_add_of_disjoint ei.isLt A'.isLt hclA.2.2.1
        rw [hclA.2.2.2.1, hei_pop] at this; exact this
      have hcomm : invCount n ei.val A'.val + invCount n A'.val ei.val = popcount n A'.val := by
        have := invCount_comm_sum hclA.2.2.1
        rw [hei_pop, Nat.one_mul] at this; exact this
      have hcoeff : wedgeSign n ei.val A'.val * wedgeSign n A'.val B.val +
          (if popcount n A.val % 2 == 0 then 1 else -1) * wedgeSign n ei.val B'.val *
            wedgeSign n A.val B'.val = 0 := by
        unfold wedgeSign
        rw [wedgeSign_mul_parity, wedgeSign_mul_parity, wedgeSign_mul_parity]
        rw [← hclB.2.2.2.1, invCount_add_right ei.isLt B'.isLt hclB.2.2.1]
        have hinvA : invCount n A.val B'.val = invCount n ei.val B'.val + invCount n A'.val B'.val := by
          rw [← hclA.2.2.2.1]; exact invCount_add_left ei.isLt A'.isLt hclA.2.2.1
        rw [hinvA]
        have hpar1 : (invCount n ei.val A'.val + (invCount n A'.val ei.val + invCount n A'.val B'.val)) % 2 =
            (popcount n A'.val + invCount n A'.val B'.val) % 2 := by omega
        have hpar2 : (popcount n A.val + invCount n ei.val B'.val +
            (invCount n ei.val B'.val + invCount n A'.val B'.val)) % 2 =
            (1 + popcount n A'.val + invCount n A'.val B'.val) % 2 := by omega
        rw [hpar1, hpar2]
        have hp : (popcount n A'.val + invCount n A'.val B'.val) % 2 = 0 ∨
            (popcount n A'.val + invCount n A'.val B'.val) % 2 = 1 := by omega
        rcases hp with h0 | h1
        · have h1' : (1 + popcount n A'.val + invCount n A'.val B'.val) % 2 = 1 := by omega
          simp [h0, h1', Rat.add_neg_cancel]
        · have h0' : (1 + popcount n A'.val + invCount n A'.val B'.val) % 2 = 0 := by omega
          simp [h1, h0', Rat.neg_add_cancel]
      funext k; simp only [extZero, extAdd, extSmul]
      rw [← Rat.add_mul, hcoeff, Rat.zero_mul]
    · have hndA'B : disjointMask n A'.val B.val = false := by
        cases h : disjointMask n A'.val B.val
        · rfl
        · exfalso; apply hd'; rw [← hclB.2.2.2.1] at h
          exact ((disjointMask_add_right_iff ei.isLt B'.isLt hclB.2.2.1).mp h).2
      have hndAB' : disjointMask n A.val B'.val = false := by
        cases h : disjointMask n A.val B'.val
        · rfl
        · exfalso; apply hd'; rw [← hclA.2.2.2.1] at h
          exact ((disjointMask_add_left_iff ei.isLt A'.isLt hclA.2.2.1).mp h).2
      have hW1 : wedge (extBasis A') (extBasis B) = extZero := by
        rw [wedge_basis]; funext k; simp [hndA'B, extZero]
      have hW2 : wedge (extBasis A) (extBasis B') = extZero := by
        rw [wedge_basis]; funext k; simp [hndAB', extZero]
      rw [hW1, hW2, extSmul_zero, extSmul_zero, extAdd_zero]

private theorem extSum_apply {n m : Nat} (f : Fin m → Ext n) (H : Ext n → Ext n)
    (hadd : ∀ x y, H (extAdd x y) = extAdd (H x) (H y)) (hz : H extZero = extZero) :
    H (fun k => finSum (fun j : Fin m => f j k)) = fun k => finSum (fun j : Fin m => H (f j) k) := by
  induction m with
  | zero => exact hz
  | succ m ih =>
    have hsplit : (fun k => finSum (fun j : Fin (m + 1) => f j k)) =
        extAdd (fun k => finSum (fun j : Fin m => f j.castSucc k)) (f (Fin.last m)) := rfl
    rw [hsplit, hadd, ih (fun j => f j.castSucc)]
    rfl

private theorem contractMask_single_leibniz {n p : Nat} (i : Fin n) {α β : Ext n}
    (hα : IsHomogeneous p α) :
    let ei : Fin (2 ^ n) := ⟨2 ^ i.val, Nat.pow_lt_pow_right (by omega) i.isLt⟩
    contractMask ei (wedge α β) =
      extAdd (wedge (contractMask ei α) β)
        (extSmul (if p % 2 == 0 then 1 else -1) (wedge α (contractMask ei β))) := by
  intro ei
  have hlin : ∀ (F G : Ext n → Ext n → Ext n),
      (∀ (α1 α2 β : Ext n), F (extAdd α1 α2) β = extAdd (F α1 β) (F α2 β)) →
      (∀ (c : Rat) (α β : Ext n), F (extSmul c α) β = extSmul c (F α β)) →
      (∀ (α β1 β2 : Ext n), F α (extAdd β1 β2) = extAdd (F α β1) (F α β2)) →
      (∀ (c : Rat) (α β : Ext n), F α (extSmul c β) = extSmul c (F α β)) →
      (∀ (α1 α2 β : Ext n), G (extAdd α1 α2) β = extAdd (G α1 β) (G α2 β)) →
      (∀ (c : Rat) (α β : Ext n), G (extSmul c α) β = extSmul c (G α β)) →
      (∀ (α β1 β2 : Ext n), G α (extAdd β1 β2) = extAdd (G α β1) (G α β2)) →
      (∀ (c : Rat) (α β : Ext n), G α (extSmul c β) = extSmul c (G α β)) →
      (∀ (A B : Fin (2 ^ n)), popcount n A.val = p → F (extBasis A) (extBasis B) = G (extBasis A) (extBasis B)) →
      F α β = G α β := by
    intro F G hFa hFs hFb hFsb hGa hGs hGb hGsb hAB
    have hF0L : ∀ β', F extZero β' = extZero := fun β' => by
      have := hFs 0 extZero β'; rw [extSmul_zero_scalar, extSmul_zero_scalar] at this; exact this
    have hG0L : ∀ β', G extZero β' = extZero := fun β' => by
      have := hGs 0 extZero β'; rw [extSmul_zero_scalar, extSmul_zero_scalar] at this; exact this
    have hF0R : ∀ α', F α' extZero = extZero := fun α' => by
      have := hFsb 0 α' extZero; rw [extSmul_zero_scalar, extSmul_zero_scalar] at this; exact this
    have hG0R : ∀ α', G α' extZero = extZero := fun α' => by
      have := hGsb 0 α' extZero; rw [extSmul_zero_scalar, extSmul_zero_scalar] at this; exact this
    have hα_eq : α = fun k => finSum (fun A : Fin (2 ^ n) => extSmul (α A) (extBasis A) k) :=
      funext (ext_eq_sum_basis α)
    have hβ_eq : β = fun k => finSum (fun B : Fin (2 ^ n) => extSmul (β B) (extBasis B) k) :=
      funext (ext_eq_sum_basis β)
    calc F α β
        = F (fun k => finSum (fun A : Fin (2 ^ n) => extSmul (α A) (extBasis A) k)) β := by rw [← hα_eq]
      _ = fun k => finSum (fun A : Fin (2 ^ n) => F (extSmul (α A) (extBasis A)) β k) :=
          extSum_apply _ (fun x => F x β) (fun x y => hFa x y β) (hF0L β)
      _ = fun k => finSum (fun A : Fin (2 ^ n) => G (extSmul (α A) (extBasis A)) β k) := by
          funext k; apply finSum_congr; intro A
          by_cases hpA : popcount n A.val = p
          · rw [hFs, hGs]
            congr 1
            have hEq : F (extBasis A) β = G (extBasis A) β := by
              calc F (extBasis A) β
                  = F (extBasis A) (fun k => finSum (fun B : Fin (2 ^ n) => extSmul (β B) (extBasis B) k)) := by rw [← hβ_eq]
                _ = fun k' => finSum (fun B : Fin (2 ^ n) => F (extBasis A) (extSmul (β B) (extBasis B)) k') :=
                    extSum_apply _ (F (extBasis A)) (hFb (extBasis A)) (hF0R (extBasis A))
                _ = fun k' => finSum (fun B : Fin (2 ^ n) => G (extBasis A) (extSmul (β B) (extBasis B)) k') := by
                    funext k'; apply finSum_congr; intro B; rw [hFsb, hGsb, hAB A B hpA]
                _ = G (extBasis A) (fun k => finSum (fun B : Fin (2 ^ n) => extSmul (β B) (extBasis B) k)) :=
                    (extSum_apply _ (G (extBasis A)) (hGb (extBasis A)) (hG0R (extBasis A))).symm
                _ = G (extBasis A) β := by rw [← hβ_eq]
            exact hEq
          · rw [hα A hpA, extSmul_zero_scalar, hF0L, hG0L]
      _ = G (fun k => finSum (fun A : Fin (2 ^ n) => extSmul (α A) (extBasis A) k)) β :=
          (extSum_apply _ (fun x => G x β) (fun x y => hGa x y β) (hG0L β)).symm
      _ = G α β := by rw [← hα_eq]
  apply hlin
    (fun x y => contractMask ei (wedge x y))
    (fun x y => extAdd (wedge (contractMask ei x) y)
      (extSmul (if p % 2 == 0 then 1 else -1) (wedge x (contractMask ei y))))
  · intro a1 a2 b; rw [wedge_add_left, contractMask_add]
  · intro c a b; rw [wedge_smul_left, contractMask_smul]
  · intro a b1 b2; rw [wedge_add_right, contractMask_add]
  · intro c a b; rw [wedge_smul_right, contractMask_smul]
  · intro a1 a2 b
    rw [contractMask_add, wedge_add_left, wedge_add_left, extSmul_add]
    funext k; simp only [extAdd]
    rw [Rat.add_assoc, ← Rat.add_assoc (wedge (contractMask ei a2) b k),
        Rat.add_comm (wedge (contractMask ei a2) b k), Rat.add_assoc, ← Rat.add_assoc]
  · intro c a b
    rw [contractMask_smul, wedge_smul_left, wedge_smul_left, extSmul_smul,
        Rat.mul_comm _ c, ← extSmul_smul, extSmul_add]
  · intro a b1 b2
    rw [contractMask_add, wedge_add_right, wedge_add_right, extSmul_add]
    funext k; simp only [extAdd]
    rw [Rat.add_assoc, ← Rat.add_assoc (wedge (contractMask ei a) b2 k),
        Rat.add_comm (wedge (contractMask ei a) b2 k), Rat.add_assoc, ← Rat.add_assoc]
  · intro c a b
    rw [contractMask_smul, wedge_smul_right, wedge_smul_right, extSmul_smul,
        Rat.mul_comm _ c, ← extSmul_smul, extSmul_add]
  · intro A B hpA
    rw [← hpA]
    exact contractMask_single_leibniz_basis i A B

private def removeVec {n r : Nat} (us : Fin (r + 1) → Vec n) (j : Fin (r + 1)) : Fin r → Vec n :=
  fun t => if h : t.val < j.val then us ⟨t.val, by omega⟩ else us ⟨t.val + 1, by omega⟩

private theorem contractMask_single_wedgeFin {n r : Nat} (i : Fin n) (us : Fin (r + 1) → Vec n) :
    let ei : Fin (2 ^ n) := ⟨2 ^ i.val, Nat.pow_lt_pow_right (by omega) i.isLt⟩
    contractMask ei (wedgeFin us) =
      fun k => finSum (fun j : Fin (r + 1) =>
        extSmul ((if j.val % 2 == 0 then 1 else -1) * us j i) (wedgeFin (removeVec us j)) k) := by
  intro ei
  induction r with
  | zero =>
    simp only [wedgeFin, wedge_one_left]
    rw [contractMask_single_extOfVec]
    funext k; simp only [finSum, Rat.zero_add, extSmul, Fin.val_last]
    have h1 : ((if 0 % 2 == 0 then (1 : Rat) else -1) * us (Fin.last 0) i) = us (Fin.last 0) i := by
      simp [Rat.one_mul]
    rw [h1]
  | succ r ih =>
    change contractMask ei (wedge (wedgeFin (fun j : Fin (r + 1) => us j.castSucc))
      (extOfVec (us (Fin.last (r + 1))))) = _
    rw [contractMask_single_leibniz i (wedgeFin_homogeneous (fun j : Fin (r + 1) => us j.castSucc))]
    rw [contractMask_single_extOfVec i (us (Fin.last (r + 1)))]
    rw [wedge_smul_right, wedge_one_right, extSmul_smul]
    rw [ih (fun j => us j.castSucc)]
    rw [extSum_apply _ (fun x => wedge x (extOfVec (us (Fin.last (r + 1)))))
        (fun x y => wedge_add_left x y _) (wedge_zero_left _)]
    funext k
    change finSum (fun j : Fin (r + 1) => wedge (extSmul ((if j.val % 2 == 0 then 1 else -1) * us j.castSucc i) (wedgeFin (removeVec (fun t => us t.castSucc) j))) (extOfVec (us (Fin.last (r + 1)))) k) + _ = finSum (fun j : Fin (r + 1) => extSmul ((if j.castSucc.val % 2 == 0 then 1 else -1) * us j.castSucc i) (wedgeFin (removeVec us j.castSucc)) k) + _
    congr 1
    · apply finSum_congr; intro j
      rw [wedge_smul_left]
      congr 1
      have hrem : wedge (wedgeFin (removeVec (fun t : Fin (r + 1) => us t.castSucc) j))
          (extOfVec (us (Fin.last (r + 1)))) = wedgeFin (removeVec us j.castSucc) := by
        change wedge (wedgeFin (removeVec (fun t : Fin (r + 1) => us t.castSucc) j))
          (extOfVec (us (Fin.last (r + 1)))) =
          wedge (wedgeFin (fun t : Fin r => removeVec us j.castSucc t.castSucc))
            (extOfVec (removeVec us j.castSucc (Fin.last r)))
        refine congrArg₂ wedge ?_ ?_
        · congr 1
        · congr 1
          simp only [removeVec, Fin.val_last, Fin.val_castSucc]
          have hnot : ¬ (r < j.val) := by omega
          rw [dif_neg hnot]
          rfl
      exact hrem
    · have hrem_last : wedgeFin (fun j : Fin (r + 1) => us j.castSucc) =
          wedgeFin (removeVec us (Fin.last (r + 1))) := by
        congr 1; funext t
        simp only [removeVec, Fin.val_last]
        rw [dif_pos t.isLt]; rfl
      rw [hrem_last]
      simp only [extSmul, Fin.val_last]

private theorem exists_set_bit_of_popcount_pos {n m : Nat} (_hm : m < 2 ^ n) (hp : 0 < popcount n m) :
    ∃ i : Fin n, hasBit m i.val = true := by
  have hgen : ∀ k, k ≤ n → 0 < popcount k m → ∃ i : Fin n, hasBit m i.val = true := by
    intro k
    induction k with
    | zero => intro _ h0; simp [popcount] at h0
    | succ k ih =>
      intro hk hpk
      simp only [popcount] at hpk
      cases hb : hasBit m k
      · rw [hb] at hpk; simp at hpk; exact ih (by omega) hpk
      · exact ⟨⟨k, by omega⟩, hb⟩
  exact hgen n (Nat.le_refl n) hp

/-- Key common-prefix theorem: vanishing for `|I| < r` and exact scalar multiple for `|I| = r`. -/
private theorem wedge_contractMask_prefix {n : Nat} (m : Nat) :
    ∀ {r : Nat} (α : Ext n) (us : Fin r → Vec n) (W : Ext n) (I : Fin (2 ^ n)),
      (∀ j : Fin r, wedge α (extOfVec (us j)) = extZero) →
      popcount n I.val = m →
      (m < r → wedge α (contractMask I (wedge (wedgeFin us) W)) = extZero) ∧
      (m = r → wedge α (contractMask I (wedge (wedgeFin us) W)) =
        extSmul (wedgeFin us I) (wedge α W)) := by
  induction m with
  | zero =>
    intro r α us W I hkill hm
    have hI0 : I = ⟨0, two_pow_pos n⟩ := Fin.ext ((popcount_eq_zero_iff I.isLt).mp hm)
    subst hI0
    rw [contractMask_zero_left]
    constructor
    · intro hr
      cases r with
      | zero => omega
      | succ r' =>
        simp only [wedgeFin]
        rw [← wedge_assoc, ← wedge_assoc]
        have hcomm := wedge_comm_hom (wedgeFin_homogeneous (fun j : Fin r' => us j.castSucc))
          (extOfVec_homogeneous (us (Fin.last r')))
        rw [wedge_assoc α, hcomm, wedge_smul_right, ← wedge_assoc, hkill (Fin.last r'),
            wedge_zero_left, extSmul_zero, wedge_zero_left]
    · intro hr
      subst hr
      simp only [wedgeFin, wedge_one_left, extOne, beq_self_eq_true, ↓reduceIte, extSmul_one]
  | succ m ih =>
    intro r α us W I hkill hm
    obtain ⟨i, hi⟩ := exists_set_bit_of_popcount_pos I.isLt (by omega)
    have hcl := clearBit_props I.isLt hi
    let ei : Fin (2 ^ n) := ⟨2 ^ i.val, Nat.pow_lt_pow_right (by omega) i.isLt⟩
    let I' : Fin (2 ^ n) := ⟨I.val - ei.val, hcl.2.1⟩
    have hpopI' : popcount n I'.val = m := by
      have hp := popcount_add_of_disjoint ei.isLt I'.isLt hcl.2.2.1
      rw [hcl.2.2.2.1, popcount_two_pow i.isLt, hm] at hp; omega
    have hcomp_eq : ∀ X : Ext n,
        contractMask I X = extSmul (wedgeSign n ei.val I'.val) (contractMask I' (contractMask ei X)) := by
      intro X
      have h := contractMask_comp ei I' hcl.2.2.1 X
      have hfin : (⟨ei.val + I'.val, (add_lt_and_hasBit_of_disjoint ei.isLt I'.isLt hcl.2.2.1).1⟩ : Fin (2 ^ n)) = I :=
        Fin.ext hcl.2.2.2.1
      rw [hfin] at h
      rw [h, extSmul_smul, wedgeSign_sq, extSmul_one]
    constructor
    · intro hlt
      cases r with
      | zero => omega
      | succ r' =>
        rw [hcomp_eq, wedge_smul_right]
        rw [contractMask_single_leibniz i (wedgeFin_homogeneous us)]
        rw [contractMask_add, contractMask_smul, wedge_add_right, wedge_smul_right]
        have hterm2 : wedge α (contractMask I' (wedge (wedgeFin us) (contractMask ei W))) = extZero :=
          (ih α us (contractMask ei W) I' hkill hpopI').1 (by omega)
        rw [hterm2, extSmul_zero, extAdd_zero]
        rw [contractMask_single_wedgeFin i us]
        rw [extSum_apply _ (fun x => wedge x W) (fun x y => wedge_add_left x y W) (wedge_zero_left W)]
        rw [extSum_apply _ (contractMask I') (contractMask_add I') (contractMask_zero_right I')]
        rw [extSum_apply _ (wedge α) (wedge_add_right α) (wedge_zero_right α)]
        have hsum0 : (fun k => finSum (fun j : Fin (r' + 1) =>
            wedge α (contractMask I' (wedge
              (extSmul ((if j.val % 2 == 0 then 1 else -1) * us j i) (wedgeFin (removeVec us j))) W)) k)) =
            extZero := by
          funext k; unfold extZero
          trans (finSum (fun _ : Fin (r' + 1) => (0 : Rat)))
          · apply finSum_congr; intro j
            rw [wedge_smul_left, contractMask_smul, wedge_smul_right]
            have hkill' : ∀ t : Fin r', wedge α (extOfVec (removeVec us j t)) = extZero := by
              intro t; unfold removeVec; split <;> exact hkill _
            have hj0 := (ih α (removeVec us j) W I' hkill' hpopI').1 (by omega)
            rw [hj0, extSmul_zero]; rfl
          · exact finSum_zero
        rw [hsum0, extSmul_zero]
    · intro heq
      cases r with
      | zero => omega
      | succ r' =>
        have hmr : m = r' := by omega
        rw [hcomp_eq, wedge_smul_right]
        rw [contractMask_single_leibniz i (wedgeFin_homogeneous us)]
        rw [contractMask_add, contractMask_smul, wedge_add_right, wedge_smul_right]
        have hterm2 : wedge α (contractMask I' (wedge (wedgeFin us) (contractMask ei W))) = extZero :=
          (ih α us (contractMask ei W) I' hkill hpopI').1 (by omega)
        rw [hterm2, extSmul_zero, extAdd_zero]
        have hcoeff_eq : wedgeFin us I =
            wedgeSign n ei.val I'.val *
              finSum (fun j : Fin (r' + 1) =>
                ((if j.val % 2 == 0 then 1 else -1) * us j i) * wedgeFin (removeVec us j) I') := by
          have h0 := (contractMask_eval_zero I (wedgeFin us)).symm
          rw [h0, hcomp_eq, extSmul, contractMask_single_wedgeFin i us]
          congr 1
          rw [extSum_apply _ (contractMask I') (contractMask_add I') (contractMask_zero_right I')]
          apply finSum_congr; intro j
          rw [contractMask_smul]
          simp only [extSmul, contractMask_eval_zero]
        rw [contractMask_single_wedgeFin i us]
        rw [extSum_apply _ (fun x => wedge x W) (fun x y => wedge_add_left x y W) (wedge_zero_left W)]
        rw [extSum_apply _ (contractMask I') (contractMask_add I') (contractMask_zero_right I')]
        rw [extSum_apply _ (wedge α) (wedge_add_right α) (wedge_zero_right α)]
        rw [hcoeff_eq]
        funext k; simp only [extSmul]
        rw [Rat.mul_assoc]
        congr 1
        rw [← finSum_mul_right]
        apply finSum_congr; intro j
        rw [wedge_smul_left, contractMask_smul, wedge_smul_right]
        have hkill' : ∀ t : Fin r', wedge α (extOfVec (removeVec us j t)) = extZero := by
          intro t; unfold removeVec; split <;> exact hkill _
        have hj_eq := (ih α (removeVec us j) W I' hkill' hpopI').2 hmr
        rw [hj_eq]; simp only [extSmul, Rat.mul_assoc]


/-! ## Section 4: Rational linear algebra, Gram-Schmidt, and basis theory -/

private def vsub {n : Nat} (u v : Vec n) : Vec n := fun i => u i - v i

private theorem vadd_zero {n : Nat} (u : Vec n) : vadd u vzero = u := by
  funext i; simp [vadd, vzero, Rat.add_zero]

private theorem vzero_add {n : Nat} (u : Vec n) : vadd vzero u = u := by
  funext i; simp [vadd, vzero, Rat.zero_add]

private theorem vadd_comm {n : Nat} (u v : Vec n) : vadd u v = vadd v u := by
  funext i; exact Rat.add_comm (u i) (v i)

private theorem vadd_assoc {n : Nat} (u v w : Vec n) : vadd (vadd u v) w = vadd u (vadd v w) := by
  funext i; exact Rat.add_assoc (u i) (v i) (w i)

private theorem vsmul_zero_scalar {n : Nat} (u : Vec n) : vsmul 0 u = vzero := by
  funext i; simp [vsmul, vzero, Rat.zero_mul]

private theorem vsmul_one {n : Nat} (u : Vec n) : vsmul 1 u = u := by
  funext i; simp [vsmul, Rat.one_mul]

private theorem vsmul_smul {n : Nat} (a b : Rat) (u : Vec n) :
    vsmul a (vsmul b u) = vsmul (a * b) u := by
  funext i; simp [vsmul, Rat.mul_assoc]

private theorem vsmul_add {n : Nat} (c : Rat) (u v : Vec n) :
    vsmul c (vadd u v) = vadd (vsmul c u) (vsmul c v) := by
  funext i; simp [vsmul, vadd, Rat.mul_add]

private theorem vsub_eq_vadd_neg {n : Nat} (u v : Vec n) :
    vsub u v = vadd u (vsmul (-1) v) := by
  funext i; simp only [vsub, vadd, vsmul]
  rw [Rat.sub_eq_add_neg, Rat.neg_mul, Rat.one_mul]

private theorem vadd_vsub_cancel {n : Nat} (u v : Vec n) :
    vadd (vsub u v) v = u := by
  funext i; simp only [vadd, vsub]
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]

private theorem subspace_vsub_mem {n : Nat} (S : Subspace n) {u v : Vec n}
    (hu : S.mem u) (hv : S.mem v) : S.mem (vsub u v) := by
  rw [vsub_eq_vadd_neg]
  exact S.add_mem _ _ hu (S.smul_mem (-1) _ hv)

private theorem subspace_linComb_mem {n k : Nat} (S : Subspace n) {vs : Fin k → Vec n}
    (hvs : ∀ j, S.mem (vs j)) (c : Fin k → Rat) : S.mem (linComb c vs) := by
  induction k with
  | zero => exact S.zero_mem
  | succ k ih =>
    have hsplit : linComb c vs =
        vadd (linComb (fun j => c j.castSucc) (fun j => vs j.castSucc))
             (vsmul (c (Fin.last k)) (vs (Fin.last k))) := by
      funext i; rfl
    rw [hsplit]
    exact S.add_mem _ _ (ih (fun j => hvs j.castSucc) _) (S.smul_mem _ _ (hvs (Fin.last k)))

private theorem linComb_zero_coeffs {n k : Nat} (vs : Fin k → Vec n) :
    linComb (fun _ => 0) vs = vzero := by
  funext i; simp only [linComb, vzero]
  trans (finSum (fun _ : Fin k => (0 : Rat)))
  · apply finSum_congr; intro j; exact Rat.zero_mul _
  · exact finSum_zero

private theorem linComb_add_coeffs {n k : Nat} (a b : Fin k → Rat) (vs : Fin k → Vec n) :
    linComb (fun j => a j + b j) vs = vadd (linComb a vs) (linComb b vs) := by
  funext i; simp only [linComb, vadd]
  rw [← finSum_add]
  apply finSum_congr; intro j; exact Rat.add_mul _ _ _

private theorem linComb_smul_coeffs {n k : Nat} (c : Rat) (a : Fin k → Rat) (vs : Fin k → Vec n) :
    linComb (fun j => c * a j) vs = vsmul c (linComb a vs) := by
  funext i; simp only [linComb, vsmul]
  rw [← finSum_mul_left]
  apply finSum_congr; intro j; exact Rat.mul_assoc _ _ _

private theorem linComb_single {n k : Nat} (vs : Fin k → Vec n) (j0 : Fin k) :
    linComb (fun j => if j = j0 then 1 else 0) vs = vs j0 := by
  funext i; simp only [linComb]
  trans (finSum (fun j : Fin k => if j = j0 then vs j0 i else 0))
  · apply finSum_congr; intro j
    by_cases h : j = j0
    · subst h; simp [Rat.one_mul]
    · simp [h, Rat.zero_mul]
  · exact finSum_single j0 (vs j0 i)

private theorem linComb_linComb {n k m : Nat} (c : Fin m → Rat) (M : Fin m → Fin k → Rat)
    (vs : Fin k → Vec n) :
    linComb c (fun j => linComb (M j) vs) =
      linComb (fun t => finSum (fun j => c j * M j t)) vs := by
  funext i; simp only [linComb]
  trans (finSum (fun j : Fin m => finSum (fun t : Fin k => (c j * M j t) * vs t i)))
  · apply finSum_congr; intro j
    rw [← finSum_mul_left]
    apply finSum_congr; intro t; exact (Rat.mul_assoc _ _ _).symm
  · rw [finSum_comm]
    apply finSum_congr; intro t
    rw [← finSum_mul_right]

private theorem linComb_append {n a b : Nat} (c : Fin (a + b) → Rat)
    (us : Fin a → Vec n) (vs : Fin b → Vec n) :
    linComb c (appendVec us vs) =
      vadd (linComb (fun i : Fin a => c ⟨i.val, by omega⟩) us)
           (linComb (fun j : Fin b => c ⟨a + j.val, by omega⟩) vs) := by
  induction b with
  | zero =>
    funext t; simp only [linComb, vadd, finSum, Rat.add_zero]
    apply finSum_congr; intro i
    simp only [appendVec]
    rw [dif_pos (show i.val < a from i.isLt)]; rfl
  | succ b ih =>
    have hsplit : linComb c (appendVec us vs) =
        vadd (linComb (fun i : Fin (a + b) => c i.castSucc)
                      (appendVec us (fun j : Fin b => vs j.castSucc)))
             (vsmul (c (Fin.last (a + b))) (vs (Fin.last b))) := by
      funext t
      change finSum (fun i : Fin (a + b) => c i.castSucc * appendVec us vs i.castSucc t) +
             c (Fin.last (a + b)) * appendVec us vs (Fin.last (a + b)) t =
             finSum (fun i : Fin (a + b) => c i.castSucc * appendVec us (fun j : Fin b => vs j.castSucc) i t) +
             c (Fin.last (a + b)) * vs (Fin.last b) t
      refine congrArg₂ (· + ·) ?_ ?_
      · apply finSum_congr; intro i; congr 1
      · congr 1
        have hlast : appendVec us vs (Fin.last (a + b)) = vs (Fin.last b) := by
          simp only [appendVec, Fin.val_last]; rw [dif_neg (by omega)]; congr 1; exact Fin.ext (by dsimp; omega)
        rw [hlast]
    rw [hsplit, ih (fun i => c i.castSucc) (fun j => vs j.castSucc), vadd_assoc]
    congr 1

/-! ### Standard dot products on `ℚⁿ` and `Λ(ℚⁿ)` -/

private def vdot {n : Nat} (u v : Vec n) : Rat :=
  finSum (fun i : Fin n => u i * v i)

private theorem vdot_comm {n : Nat} (u v : Vec n) : vdot u v = vdot v u := by
  unfold vdot; apply finSum_congr; intro i; exact Rat.mul_comm _ _

private theorem vdot_zero_left {n : Nat} (v : Vec n) : vdot vzero v = 0 := by
  unfold vdot vzero
  trans (finSum (fun _ : Fin n => (0 : Rat)))
  · apply finSum_congr; intro i; exact Rat.zero_mul _
  · exact finSum_zero

private theorem vdot_zero_right {n : Nat} (u : Vec n) : vdot u vzero = 0 := by
  rw [vdot_comm]; exact vdot_zero_left u

private theorem vdot_add_left {n : Nat} (u1 u2 v : Vec n) :
    vdot (vadd u1 u2) v = vdot u1 v + vdot u2 v := by
  unfold vdot vadd; rw [← finSum_add]
  apply finSum_congr; intro i; exact Rat.add_mul _ _ _

private theorem vdot_add_right {n : Nat} (u v1 v2 : Vec n) :
    vdot u (vadd v1 v2) = vdot u v1 + vdot u v2 := by
  rw [vdot_comm, vdot_add_left, vdot_comm v1, vdot_comm v2]

private theorem vdot_smul_left {n : Nat} (c : Rat) (u v : Vec n) :
    vdot (vsmul c u) v = c * vdot u v := by
  unfold vdot vsmul; rw [← finSum_mul_left]
  apply finSum_congr; intro i; exact Rat.mul_assoc _ _ _

private theorem vdot_smul_right {n : Nat} (c : Rat) (u v : Vec n) :
    vdot u (vsmul c v) = c * vdot u v := by
  rw [vdot_comm, vdot_smul_left, vdot_comm]

private theorem vdot_linComb_left {n k : Nat} (c : Fin k → Rat) (vs : Fin k → Vec n) (w : Vec n) :
    vdot (linComb c vs) w = finSum (fun j => c j * vdot (vs j) w) := by
  induction k with
  | zero => exact vdot_zero_left w
  | succ k ih =>
    have hsplit : linComb c vs =
        vadd (linComb (fun j => c j.castSucc) (fun j => vs j.castSucc))
             (vsmul (c (Fin.last k)) (vs (Fin.last k))) := by
      funext i; rfl
    rw [hsplit, vdot_add_left, vdot_smul_left, ih]; rfl

private theorem vdot_linComb_right {n k : Nat} (w : Vec n) (c : Fin k → Rat) (vs : Fin k → Vec n) :
    vdot w (linComb c vs) = finSum (fun j => c j * vdot w (vs j)) := by
  rw [vdot_comm, vdot_linComb_left]
  apply finSum_congr; intro j; rw [vdot_comm]

private theorem rat_sq_eq_zero_iff (x : Rat) : x * x = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_cases hx : x = 0
    · exact hx
    · exfalso
      have h1 : x * x * x⁻¹ = 0 * x⁻¹ := congrArg (· * x⁻¹) h
      rw [Rat.mul_assoc, Rat.mul_inv_cancel x hx, Rat.mul_one, Rat.zero_mul] at h1
      exact hx h1
  · intro h; subst h; exact Rat.zero_mul 0

private theorem vdot_self_nonneg {n : Nat} (u : Vec n) : 0 ≤ vdot u u :=
  finSum_nonneg (fun i => u i * u i) (fun i => rat_sq_nonneg (u i))

private theorem vdot_self_eq_zero_iff {n : Nat} (u : Vec n) : vdot u u = 0 ↔ u = vzero := by
  constructor
  · intro h
    funext i
    have hi := finSum_eq_zero_of_nonneg (fun j => rat_sq_nonneg (u j)) h i
    exact (rat_sq_eq_zero_iff (u i)).mp hi
  · intro h; subst h; exact vdot_zero_left vzero

private theorem vdot_self_pos_of_ne_zero {n : Nat} {u : Vec n} (hu : u ≠ vzero) :
    0 < vdot u u := by
  have hle := vdot_self_nonneg u
  have hne : vdot u u ≠ 0 := fun h => hu ((vdot_self_eq_zero_iff u).mp h)
  exact Rat.lt_iff_le_and_ne.mpr ⟨hle, hne.symm⟩

private theorem extDot_zero_left {n : Nat} (β : Ext n) : extDot extZero β = 0 := by
  unfold extDot extZero
  trans (finSum (fun _ : Fin (2 ^ n) => (0 : Rat)))
  · apply finSum_congr; intro I; exact Rat.zero_mul _
  · exact finSum_zero

private theorem extDot_extOne {n : Nat} : extDot (extOne (n := n)) extOne = 1 := by
  unfold extDot extOne
  have h0 : (0 : Nat) < 2 ^ n := two_pow_pos n
  trans (finSum (fun I : Fin (2 ^ n) => if I = ⟨0, h0⟩ then (1 : Rat) else 0))
  · apply finSum_congr; intro I
    by_cases hI : I = ⟨0, h0⟩
    · subst hI; simp [Rat.mul_one]
    · have hne : (I.val == 0) = false := beq_eq_false_iff_ne.mpr (fun h => hI (Fin.ext h))
      simp [hI, hne, Rat.mul_zero]
  · exact finSum_single ⟨0, h0⟩ 1

private theorem extDot_self_nonneg {n : Nat} (α : Ext n) : 0 ≤ extDot α α :=
  finSum_nonneg (fun I => α I * α I) (fun I => rat_sq_nonneg (α I))

private theorem extDot_self_eq_zero_iff {n : Nat} (α : Ext n) :
    extDot α α = 0 ↔ α = extZero := by
  constructor
  · intro h
    funext I
    have hI := finSum_eq_zero_of_nonneg (fun J => rat_sq_nonneg (α J)) h I
    exact (rat_sq_eq_zero_iff (α I)).mp hI
  · intro h; subst h; exact extDot_zero_left extZero

/-! ### Adjointness of `wedge (extOfVec v)` and `contractVec v`, and norm of orthogonal blades -/

private def contractVec {n : Nat} (v : Vec n) (α : Ext n) : Ext n :=
  fun k => finSum (fun i : Fin n =>
    v i * contractMask ⟨2 ^ i.val, Nat.pow_lt_pow_right (by omega) i.isLt⟩ α k)

private theorem extDot_wedge_extBasis_left {n : Nat} (I : Fin (2 ^ n)) (α β : Ext n) :
    extDot (wedge (extBasis I) α) β = extDot α (contractMask I β) := by
  unfold extDot wedge contractMask
  trans (finSum (fun J : Fin (2 ^ n) =>
      finSum (fun K : Fin (2 ^ n) =>
        if disjointMask n I.val J.val && (I.val + J.val == K.val) then
          wedgeSign n I.val J.val * α J * β K
        else 0)))
  · rw [finSum_comm]
    apply finSum_congr; intro K
    rw [← finSum_mul_right]
    trans (finSum (fun a : Fin (2 ^ n) =>
      if a = I then
        finSum (fun J : Fin (2 ^ n) =>
          if disjointMask n I.val J.val && (I.val + J.val == K.val) then
            wedgeSign n I.val J.val * α J * β K
          else 0)
      else 0))
    · apply finSum_congr; intro a
      by_cases ha : a = I
      · subst ha; rw [if_pos rfl, ← finSum_mul_right]
        apply finSum_congr; intro J
        simp only [extBasis, if_true, Rat.mul_one]
        split <;> simp [Rat.zero_mul]
      · rw [if_neg ha]
        trans (finSum (fun _ : Fin (2 ^ n) => (0 : Rat)) * β K)
        · congr 1; apply finSum_congr; intro J
          simp only [extBasis, if_neg ha, Rat.mul_zero, Rat.zero_mul]
          split <;> rfl
        · rw [finSum_zero, Rat.zero_mul]
    · exact finSum_single I _
  · apply finSum_congr; intro J
    by_cases hd : (disjointMask n I.val J.val && decide (I.val + J.val < 2 ^ n)) = true
    · rw [dif_pos hd]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
      let K0 : Fin (2 ^ n) := ⟨I.val + J.val, hd.2⟩
      trans (finSum (fun K : Fin (2 ^ n) => if K = K0 then α J * (wedgeSign n I.val J.val * β K0) else 0))
      · apply finSum_congr; intro K
        by_cases hK : K = K0
        · subst hK
          have hcond : (disjointMask n I.val J.val && (I.val + J.val == K0.val)) = true := by
            simp [hd.1, K0]
          rw [if_pos hcond, if_pos rfl, Rat.mul_comm (wedgeSign n I.val J.val) (α J), Rat.mul_assoc]
        · have hne : (I.val + J.val == K.val) = false :=
            beq_eq_false_iff_ne.mpr (fun h => hK (Fin.ext h.symm))
          simp [hK, hne]
      · exact finSum_single K0 _
    · rw [dif_neg hd, Rat.mul_zero]
      trans (finSum (fun _ : Fin (2 ^ n) => (0 : Rat)))
      · apply finSum_congr; intro K
        have hfalse : (disjointMask n I.val J.val && (I.val + J.val == K.val)) = false := by
          cases h : disjointMask n I.val J.val && (I.val + J.val == K.val)
          · rfl
          · exfalso; apply hd
            simp only [Bool.and_eq_true, beq_iff_eq] at h
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨h.1, by omega⟩
        simp [hfalse]
      · exact finSum_zero

private theorem extOfVec_eq_sum_basis {n : Nat} (v : Vec n) :
    extOfVec v = fun k => finSum (fun i : Fin n =>
      extSmul (v i) (extBasis ⟨2 ^ i.val, Nat.pow_lt_pow_right (by omega) i.isLt⟩) k) := by
  funext k; simp only [extOfVec, extSmul, extBasis]
  apply finSum_congr; intro i
  by_cases h : k.val = 2 ^ i.val
  · have hfin : k = ⟨2 ^ i.val, Nat.pow_lt_pow_right (by omega) i.isLt⟩ := Fin.ext h
    simp [hfin, Rat.mul_one]
  · have hfin : k ≠ ⟨2 ^ i.val, Nat.pow_lt_pow_right (by omega) i.isLt⟩ :=
      fun he => h (congrArg Fin.val he)
    have hne : (k.val == 2 ^ i.val) = false := beq_eq_false_iff_ne.mpr h
    simp [hne, hfin, Rat.mul_zero]

private theorem extDot_wedge_extOfVec_left {n : Nat} (v : Vec n) (α β : Ext n) :
    extDot (wedge (extOfVec v) α) β = extDot α (contractVec v β) := by
  rw [extOfVec_eq_sum_basis v]
  rw [extSum_apply _ (fun x => wedge x α) (fun x y => wedge_add_left x y α) (wedge_zero_left α)]
  unfold extDot contractVec
  trans (finSum (fun i : Fin n =>
      v i * extDot (wedge (extBasis ⟨2 ^ i.val, Nat.pow_lt_pow_right (by omega) i.isLt⟩) α) β))
  · trans (finSum (fun I : Fin (2 ^ n) =>
        finSum (fun i : Fin n =>
          wedge (extSmul (v i) (extBasis ⟨2 ^ i.val, Nat.pow_lt_pow_right (by omega) i.isLt⟩)) α I * β I)))
    · apply finSum_congr; intro I; rw [← finSum_mul_right]
    · rw [finSum_comm]
      apply finSum_congr; intro i
      unfold extDot; rw [← finSum_mul_left]
      apply finSum_congr; intro I
      rw [wedge_smul_left]; simp only [extSmul, Rat.mul_assoc]
  · trans (finSum (fun i : Fin n =>
        finSum (fun I : Fin (2 ^ n) =>
          α I * (v i * contractMask ⟨2 ^ i.val, Nat.pow_lt_pow_right (by omega) i.isLt⟩ β I))))
    · apply finSum_congr; intro i
      rw [extDot_wedge_extBasis_left]
      unfold extDot; rw [← finSum_mul_left]
      apply finSum_congr; intro I
      rw [← Rat.mul_assoc, Rat.mul_comm (v i) (α I), Rat.mul_assoc]
    · rw [finSum_comm]
      apply finSum_congr; intro I; rw [← finSum_mul_left]

private theorem contractVec_wedge_extOfVec_left {n : Nat} (v : Vec n) (α : Ext n) :
    contractVec v (wedge (extOfVec v) α) =
      extAdd (extSmul (vdot v v) α) (extSmul (-1) (wedge (extOfVec v) (contractVec v α))) := by
  funext k; simp only [contractVec, extAdd, extSmul]
  have hstep : ∀ i : Fin n,
      contractMask ⟨2 ^ i.val, Nat.pow_lt_pow_right (by omega) i.isLt⟩ (wedge (extOfVec v) α) k =
        v i * α k + (-1) * wedge (extOfVec v)
          (contractMask ⟨2 ^ i.val, Nat.pow_lt_pow_right (by omega) i.isLt⟩ α) k := by
    intro i
    rw [contractMask_single_leibniz i (extOfVec_homogeneous v)]
    rw [contractMask_single_extOfVec i v, wedge_smul_left, wedge_one_left]
    simp [extAdd, extSmul]
  trans (finSum (fun i : Fin n =>
      (v i * v i) * α k +
      (-1) * (v i * wedge (extOfVec v)
        (contractMask ⟨2 ^ i.val, Nat.pow_lt_pow_right (by omega) i.isLt⟩ α) k)))
  · apply finSum_congr; intro i
    rw [hstep i, Rat.mul_add, ← Rat.mul_assoc]
    congr 1
    rw [← Rat.mul_assoc, Rat.mul_comm (v i) (-1), Rat.mul_assoc]
  · rw [finSum_add, finSum_mul_right, finSum_mul_left]
    congr 1
    congr 1
    have hsum : wedge (extOfVec v) (contractVec v α) =
        fun k' => finSum (fun i : Fin n =>
          wedge (extOfVec v)
            (extSmul (v i) (contractMask ⟨2 ^ i.val, Nat.pow_lt_pow_right (by omega) i.isLt⟩ α)) k') := by
      have hcv : contractVec v α = fun k' => finSum (fun i : Fin n =>
          extSmul (v i) (contractMask ⟨2 ^ i.val, Nat.pow_lt_pow_right (by omega) i.isLt⟩ α) k') := rfl
      rw [hcv]
      exact extSum_apply _ (wedge (extOfVec v)) (wedge_add_right _) (wedge_zero_right _)
    rw [hsum]
    apply finSum_congr; intro i
    rw [wedge_smul_right]; rfl

private theorem contractVec_wedgeFin_of_orth {n k : Nat} {v : Vec n} {us : Fin k → Vec n}
    (horth : ∀ j, vdot v (us j) = 0) :
    contractVec v (wedgeFin us) = extZero := by
  cases k with
  | zero =>
    funext m; simp only [contractVec, wedgeFin, extZero]
    trans (finSum (fun _ : Fin n => (0 : Rat)))
    · apply finSum_congr; intro i
      have h0 : contractMask ⟨2 ^ i.val, Nat.pow_lt_pow_right (by omega) i.isLt⟩ extOne m = 0 := by
        unfold contractMask extOne
        split
        · have hne : (2 ^ i.val + m.val == 0) = false := by
            have := two_pow_pos i.val
            exact beq_eq_false_iff_ne.mpr (by omega)
          simp [hne, Rat.mul_zero]
        · rfl
      rw [h0, Rat.mul_zero]
    · exact finSum_zero
  | succ k' =>
    funext m; simp only [contractVec, extZero]
    trans (finSum (fun i : Fin n =>
        finSum (fun j : Fin (k' + 1) =>
          v i * (((if j.val % 2 == 0 then 1 else -1) * us j i) *
            wedgeFin (removeVec us j) m))))
    · apply finSum_congr; intro i
      rw [contractMask_single_wedgeFin i us, ← finSum_mul_left]
      rfl
    · rw [finSum_comm]
      trans (finSum (fun _ : Fin (k' + 1) => (0 : Rat)))
      · apply finSum_congr; intro j
        trans (finSum (fun i : Fin n =>
            (v i * us j i) * ((if j.val % 2 == 0 then 1 else -1) * wedgeFin (removeVec us j) m)))
        · apply finSum_congr; intro i
          rw [← Rat.mul_assoc, ← Rat.mul_assoc, ← Rat.mul_assoc]
          congr 1
          rw [Rat.mul_assoc (v i), Rat.mul_comm _ (us j i), ← Rat.mul_assoc]
        · rw [finSum_mul_right]
          change vdot v (us j) * _ = 0
          rw [horth j, Rat.zero_mul]
      · exact finSum_zero

private theorem extDot_wedge_wedgeFin_orth {n k : Nat} {v : Vec n} {us : Fin k → Vec n}
    (horth : ∀ j, vdot v (us j) = 0) :
    extDot (wedge (wedgeFin us) (extOfVec v)) (wedge (wedgeFin us) (extOfVec v)) =
      vdot v v * extDot (wedgeFin us) (wedgeFin us) := by
  have hcomm := wedge_comm_hom (wedgeFin_homogeneous us) (extOfVec_homogeneous v)
  rw [hcomm, extDot_smul_left, extDot_smul_right, ← Rat.mul_assoc]
  have hsq : (if (k * 1) % 2 == 0 then (1 : Rat) else -1) *
      (if (k * 1) % 2 == 0 then (1 : Rat) else -1) = 1 := by
    split
    · exact Rat.one_mul 1
    · rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg, Rat.one_mul]
  rw [hsq, Rat.one_mul, extDot_wedge_extOfVec_left, contractVec_wedge_extOfVec_left,
      contractVec_wedgeFin_of_orth horth, wedge_zero_right, extSmul_zero, extAdd_zero,
      extDot_smul_right]

/-! ### Orthogonal tuples and Gram-Schmidt orthogonalization -/

private def Orthogonal {n k : Nat} (us : Fin k → Vec n) : Prop :=
  ∀ i j : Fin k, i ≠ j → vdot (us i) (us j) = 0

private theorem extDot_wedgeFin_pos_of_orth {n k : Nat} {us : Fin k → Vec n}
    (horth : Orthogonal us) (hnz : ∀ j, us j ≠ vzero) :
    0 < extDot (wedgeFin us) (wedgeFin us) := by
  induction k with
  | zero =>
    rw [wedgeFin, extDot_extOne]; decide
  | succ k ih =>
    simp only [wedgeFin]
    have horth' : Orthogonal (fun j : Fin k => us j.castSucc) := fun i j hij =>
      horth i.castSucc j.castSucc (fun h => hij (Fin.ext (by
        have := congrArg Fin.val h; simp only [Fin.val_castSucc] at this; exact this)))
    have hnz' : ∀ j : Fin k, us j.castSucc ≠ vzero := fun j => hnz j.castSucc
    have hlast : ∀ j : Fin k, vdot (us (Fin.last k)) (us j.castSucc) = 0 := fun j =>
      horth (Fin.last k) j.castSucc (fun h => by
        have := congrArg Fin.val h; simp only [Fin.val_last, Fin.val_castSucc] at this
        have := j.isLt; omega)
    rw [extDot_wedge_wedgeFin_orth hlast]
    exact Rat.mul_pos (vdot_self_pos_of_ne_zero (hnz (Fin.last k))) (ih horth' hnz')

private def gsCoeffs {n k : Nat} (gs : Fin k → Vec n) (v : Vec n) : Fin k → Rat :=
  fun j => if vdot (gs j) (gs j) == 0 then 0 else vdot v (gs j) / vdot (gs j) (gs j)

private def gramSchmidt {n : Nat} : ∀ {k : Nat}, (Fin k → Vec n) → (Fin k → Vec n)
  | 0, vs => vs
  | k + 1, vs =>
      let gs := gramSchmidt (fun j : Fin k => vs j.castSucc)
      let v' := vsub (vs (Fin.last k)) (linComb (gsCoeffs gs (vs (Fin.last k))) gs)
      fun j => if h : j.val < k then gs ⟨j.val, h⟩ else v'

private theorem gramSchmidt_props {n k : Nat} (vs : Fin k → Vec n) :
    Orthogonal (gramSchmidt vs) ∧
    wedgeFin (gramSchmidt vs) = wedgeFin vs ∧
    (∀ j : Fin k, ∃ c : Fin k → Rat, c j = 1 ∧ gramSchmidt vs j = linComb c vs) ∧
    (∀ j : Fin k, ∃ c : Fin k → Rat, vs j = linComb c (gramSchmidt vs)) := by
  induction k with
  | zero =>
    refine ⟨fun i => i.elim0, rfl, fun j => j.elim0, fun j => j.elim0⟩
  | succ k ih =>
    let vs' : Fin k → Vec n := fun j => vs j.castSucc
    obtain ⟨horth', hwedge', hgs_in_vs', hvs'_in_gs⟩ := ih vs'
    let gs := gramSchmidt vs'
    let cs := gsCoeffs gs (vs (Fin.last k))
    let v' := vsub (vs (Fin.last k)) (linComb cs gs)
    have hcast : ∀ j : Fin k, gramSchmidt vs j.castSucc = gs j := by
      intro j; simp only [gramSchmidt, Fin.val_castSucc, j.isLt, dite_true]; rfl
    have hlast_eq : gramSchmidt vs (Fin.last k) = v' := by
      simp only [gramSchmidt, Fin.val_last]
      have hnot : ¬ (k < k) := by omega
      rw [dif_neg hnot]
    have hv'_orth : ∀ j : Fin k, vdot v' (gs j) = 0 := by
      intro j
      simp only [v', vsub_eq_vadd_neg, vdot_add_left, vdot_smul_left, vdot_linComb_left]
      have hsum : finSum (fun t : Fin k => cs t * vdot (gs t) (gs j)) =
          cs j * vdot (gs j) (gs j) := by
        trans (finSum (fun t : Fin k => if t = j then cs j * vdot (gs j) (gs j) else 0))
        · apply finSum_congr; intro t
          by_cases ht : t = j
          · subst ht; rw [if_pos rfl]
          · rw [if_neg ht, horth' t j ht, Rat.mul_zero]
        · exact finSum_single j _
      rw [hsum]
      by_cases h0 : vdot (gs j) (gs j) = 0
      · have hgs0 : gs j = vzero := (vdot_self_eq_zero_iff (gs j)).mp h0
        rw [h0, Rat.mul_zero, Rat.mul_zero, Rat.add_zero, hgs0, vdot_zero_right]
      · have hbeq : (vdot (gs j) (gs j) == 0) = false := beq_eq_false_iff_ne.mpr h0
        have hcs : cs j = vdot (vs (Fin.last k)) (gs j) / vdot (gs j) (gs j) := by
          simp [cs, gsCoeffs, hbeq]
        rw [hcs, Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ h0, Rat.mul_one,
            Rat.neg_mul, Rat.one_mul, Rat.add_neg_cancel]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j hij
      by_cases hi : i = Fin.last k
      · subst hi
        have hjlt : j.val < k := by
          have := j.isLt; have : j.val ≠ k := fun h => hij (Fin.ext h.symm); omega
        have hj_eq : j = (⟨j.val, hjlt⟩ : Fin k).castSucc := Fin.ext rfl
        rw [hj_eq, hlast_eq, hcast]
        exact hv'_orth ⟨j.val, hjlt⟩
      · have hilt : i.val < k := by
          have := i.isLt; have : i.val ≠ k := fun h => hi (Fin.ext h); omega
        have hi_eq : i = (⟨i.val, hilt⟩ : Fin k).castSucc := Fin.ext rfl
        by_cases hj : j = Fin.last k
        · subst hj; rw [hi_eq, hlast_eq, hcast, vdot_comm]
          exact hv'_orth ⟨i.val, hilt⟩
        · have hjlt : j.val < k := by
            have := j.isLt; have : j.val ≠ k := fun h => hj (Fin.ext h); omega
          have hj_eq : j = (⟨j.val, hjlt⟩ : Fin k).castSucc := Fin.ext rfl
          rw [hi_eq, hj_eq, hcast, hcast]
          exact horth' ⟨i.val, hilt⟩ ⟨j.val, hjlt⟩ (fun h => hij (by rw [hi_eq, hj_eq, h]))
    · change wedge (wedgeFin (fun j : Fin k => gramSchmidt vs j.castSucc))
          (extOfVec (gramSchmidt vs (Fin.last k))) =
        wedge (wedgeFin vs') (extOfVec (vs (Fin.last k)))
      have hfun : (fun j : Fin k => gramSchmidt vs j.castSucc) = gs := funext hcast
      rw [hfun, hlast_eq]
      simp only [v', vsub_eq_vadd_neg]
      rw [extOfVec_vadd, extOfVec_vsmul, wedge_add_right, wedge_smul_right]
      have hkill : wedge (wedgeFin gs) (extOfVec (linComb cs gs)) = extZero :=
        wedge_extOfVec_linComb_zero (fun j => wedge_wedgeFin_self_mem gs j) cs
      rw [hkill, extSmul_zero, extAdd_zero, hwedge']
    · intro j
      by_cases hj : j = Fin.last k
      · subst hj; rw [hlast_eq]
        have hgs_mat : ∀ t : Fin k, ∃ M : Fin k → Rat, M t = 1 ∧ gs t = linComb M vs' := hgs_in_vs'
        let M : Fin k → Fin k → Rat := fun t => Classical.choose (hgs_mat t)
        have hM : ∀ t, gs t = linComb (M t) vs' := fun t => (Classical.choose_spec (hgs_mat t)).2
        refine ⟨fun i : Fin (k + 1) =>
            if h : i.val < k then -(finSum (fun t : Fin k => cs t * M t ⟨i.val, h⟩)) else 1, ?_, ?_⟩
        · simp only [Fin.val_last]
          have hnot : ¬ (k < k) := by omega
          rw [dif_neg hnot]
        · funext coord
          simp only [v', vsub_eq_vadd_neg, vadd, vsmul, linComb, finSum, Fin.val_last]
          have hnot : ¬ (k < k) := by omega
          rw [dif_neg hnot, Rat.one_mul, Rat.add_comm]
          congr 1
          have hlc : linComb cs gs coord =
              linComb (fun idx : Fin k => finSum (fun t : Fin k => cs t * M t idx)) vs' coord := by
            have h1 : linComb cs gs = linComb cs (fun t => linComb (M t) vs') := by
              congr 1; funext t; exact hM t
            rw [h1, linComb_linComb]
          change -1 * linComb cs gs coord = _
          rw [hlc]; simp only [linComb]
          rw [← finSum_mul_left]
          apply finSum_congr; intro i
          simp only [Fin.val_castSucc, i.isLt, dite_true, vs']
          rw [← Rat.mul_assoc, Rat.neg_mul, Rat.one_mul]
      · have hjlt : j.val < k := by
          have := j.isLt; have : j.val ≠ k := fun h => hj (Fin.ext h); omega
        have hj_eq : j = (⟨j.val, hjlt⟩ : Fin k).castSucc := Fin.ext rfl
        rw [hj_eq, hcast]
        obtain ⟨c, hcj, hc⟩ := hgs_in_vs' ⟨j.val, hjlt⟩
        refine ⟨fun i : Fin (k + 1) => if h : i.val < k then c ⟨i.val, h⟩ else 0, ?_, ?_⟩
        · simp only [Fin.val_castSucc, hjlt, dite_true]; exact hcj
        · change gramSchmidt vs' ⟨j.val, hjlt⟩ = _; rw [hc]; funext coord
          simp only [linComb, finSum, Fin.val_last]
          have hnot : ¬ (k < k) := by omega
          rw [dif_neg hnot, Rat.zero_mul, Rat.add_zero]
          apply finSum_congr; intro i
          simp only [Fin.val_castSucc, i.isLt, dite_true, vs']
    · intro j
      by_cases hj : j = Fin.last k
      · subst hj
        refine ⟨fun i : Fin (k + 1) => if h : i.val < k then cs ⟨i.val, h⟩ else 1, ?_⟩
        have h1 : vs (Fin.last k) = vadd (linComb cs gs) v' := by
          rw [vadd_comm]; exact (vadd_vsub_cancel _ _).symm
        rw [h1]; funext coord
        simp only [vadd, linComb, finSum, Fin.val_last, hlast_eq]
        have hnot : ¬ (k < k) := by omega
        rw [dif_neg hnot, Rat.one_mul]
        congr 1; apply finSum_congr; intro i
        simp only [Fin.val_castSucc, i.isLt, dite_true, hcast]
      · have hjlt : j.val < k := by
          have := j.isLt; have : j.val ≠ k := fun h => hj (Fin.ext h); omega
        have hj_eq : j = (⟨j.val, hjlt⟩ : Fin k).castSucc := Fin.ext rfl
        rw [hj_eq]
        obtain ⟨c, hc⟩ := hvs'_in_gs ⟨j.val, hjlt⟩
        refine ⟨fun i : Fin (k + 1) => if h : i.val < k then c ⟨i.val, h⟩ else 0, ?_⟩
        change vs' ⟨j.val, hjlt⟩ = _
        rw [hc]; funext coord
        simp only [linComb, finSum, Fin.val_last]
        have hnot : ¬ (k < k) := by omega
        rw [dif_neg hnot, Rat.zero_mul, Rat.add_zero]
        apply finSum_congr; intro i
        simp only [Fin.val_castSucc, i.isLt, dite_true, hcast]; rfl

private theorem wedgeFin_ne_zero_of_linIndep {n k : Nat} {vs : Fin k → Vec n}
    (hli : LinIndep vs) : wedgeFin vs ≠ extZero := by
  obtain ⟨horth, hwedge, hgs_in_vs, _⟩ := gramSchmidt_props vs
  have hnz : ∀ j : Fin k, gramSchmidt vs j ≠ vzero := by
    intro j hj0
    obtain ⟨c, hcj, hc⟩ := hgs_in_vs j
    rw [hj0] at hc
    have h0 := hli c hc.symm j
    rw [hcj] at h0
    exact (by decide : (1 : Rat) ≠ 0) h0
  rw [← hwedge]
  intro h0
  have hpos := extDot_wedgeFin_pos_of_orth horth hnz
  rw [h0, extDot_zero_left] at hpos
  exact Rat.lt_irrefl hpos

private theorem linIndep_le_dim {n k : Nat} {vs : Fin k → Vec n}
    (hli : LinIndep vs) : k ≤ n := by
  by_cases h : k ≤ n
  · exact h
  · exfalso
    apply wedgeFin_ne_zero_of_linIndep hli
    funext I
    have hpop : popcount n I.val ≤ n := popcount_le n I.val
    exact wedgeFin_homogeneous vs I (by omega)


/-! ### Elementary operations on `wedgeFin`, span invariance, and basis extension -/

private theorem wedgeFin_ext_last {n k : Nat} (us vs : Fin (k + 1) → Vec n)
    (hinit : ∀ j : Fin k, us j.castSucc = vs j.castSucc)
    (hlast : us (Fin.last k) = vs (Fin.last k)) :
    wedgeFin us = wedgeFin vs := by
  congr 1; funext j
  by_cases hj : j = Fin.last k
  · subst hj; exact hlast
  · have hjlt : j.val < k := by
      have := j.isLt; have : j.val ≠ k := fun h => hj (Fin.ext h); omega
    exact hinit ⟨j.val, hjlt⟩

private theorem wedgeFin_update_smul {n k : Nat} (vs : Fin k → Vec n) (j0 : Fin k) (c : Rat) :
    wedgeFin (fun j => if j = j0 then vsmul c (vs j0) else vs j) = extSmul c (wedgeFin vs) := by
  induction k with
  | zero => exact j0.elim0
  | succ k ih =>
    change wedge (wedgeFin (fun j : Fin k => if j.castSucc = j0 then vsmul c (vs j0) else vs j.castSucc))
      (extOfVec (if Fin.last k = j0 then vsmul c (vs j0) else vs (Fin.last k))) =
      extSmul c (wedge (wedgeFin (fun j : Fin k => vs j.castSucc)) (extOfVec (vs (Fin.last k))))
    by_cases hj0 : j0 = Fin.last k
    · subst hj0
      rw [if_pos rfl, extOfVec_vsmul, wedge_smul_right]
      congr 1; apply congrArg (fun x => wedge (wedgeFin x) (extOfVec (vs (Fin.last k))))
      funext j
      have hne : j.castSucc ≠ Fin.last k := fun h => by
        have := congrArg Fin.val h; simp only [Fin.val_castSucc, Fin.val_last] at this
        have := j.isLt; omega
      rw [if_neg hne]
    · have hjlt : j0.val < k := by
        have := j0.isLt; have : j0.val ≠ k := fun h => hj0 (Fin.ext h); omega
      let j0' : Fin k := ⟨j0.val, hjlt⟩
      have hne : Fin.last k ≠ j0 := fun h => hj0 h.symm
      rw [if_neg hne]
      have hfun : (fun j : Fin k => if j.castSucc = j0 then vsmul c (vs j0) else vs j.castSucc) =
          (fun j : Fin k => if j = j0' then vsmul c (vs j0'.castSucc) else vs j.castSucc) := by
        funext j
        by_cases hj : j = j0'
        · subst hj
          have h1 : j0'.castSucc = j0 := Fin.ext rfl
          rw [if_pos h1, if_pos rfl, h1]
        · have h1 : j.castSucc ≠ j0 := fun h => hj (Fin.ext (by
            have := congrArg Fin.val h; simp only [Fin.val_castSucc] at this; exact this))
          rw [if_neg h1, if_neg hj]
      rw [hfun, ih (fun j => vs j.castSucc) j0', wedge_smul_left]

private theorem wedgeFin_update_add {n k : Nat} (vs : Fin k → Vec n) (j0 : Fin k) (u w : Vec n)
    (hj0 : vs j0 = vadd u w) :
    wedgeFin vs =
      extAdd (wedgeFin (fun j => if j = j0 then u else vs j))
             (wedgeFin (fun j => if j = j0 then w else vs j)) := by
  induction k with
  | zero => exact j0.elim0
  | succ k ih =>
    by_cases hlast : j0 = Fin.last k
    · subst hlast
      change wedge (wedgeFin (fun j : Fin k => vs j.castSucc)) (extOfVec (vs (Fin.last k))) =
        extAdd
          (wedge (wedgeFin (fun j : Fin k => if j.castSucc = Fin.last k then u else vs j.castSucc))
            (extOfVec (if Fin.last k = Fin.last k then u else vs (Fin.last k))))
          (wedge (wedgeFin (fun j : Fin k => if j.castSucc = Fin.last k then w else vs j.castSucc))
            (extOfVec (if Fin.last k = Fin.last k then w else vs (Fin.last k))))
      have hne : ∀ j : Fin k, j.castSucc ≠ Fin.last k := fun j h => by
        have := congrArg Fin.val h; simp only [Fin.val_castSucc, Fin.val_last] at this
        have := j.isLt; omega
      have hfu : (fun j : Fin k => if j.castSucc = Fin.last k then u else vs j.castSucc) =
          (fun j : Fin k => vs j.castSucc) := funext (fun j => if_neg (hne j))
      have hfw : (fun j : Fin k => if j.castSucc = Fin.last k then w else vs j.castSucc) =
          (fun j : Fin k => vs j.castSucc) := funext (fun j => if_neg (hne j))
      rw [hfu, hfw, if_pos rfl, if_pos rfl, hj0, extOfVec_vadd, wedge_add_right]
    · have hjlt : j0.val < k := by
        have := j0.isLt; have : j0.val ≠ k := fun h => hlast (Fin.ext h); omega
      let j0' : Fin k := ⟨j0.val, hjlt⟩
      have hj0_eq : j0'.castSucc = j0 := Fin.ext rfl
      have hne : Fin.last k ≠ j0 := fun h => hlast h.symm
      change wedge (wedgeFin (fun j : Fin k => vs j.castSucc)) (extOfVec (vs (Fin.last k))) =
        extAdd
          (wedge (wedgeFin (fun j : Fin k => if j.castSucc = j0 then u else vs j.castSucc))
            (extOfVec (if Fin.last k = j0 then u else vs (Fin.last k))))
          (wedge (wedgeFin (fun j : Fin k => if j.castSucc = j0 then w else vs j.castSucc))
            (extOfVec (if Fin.last k = j0 then w else vs (Fin.last k))))
      rw [if_neg hne, if_neg hne]
      have hih := ih (fun j => vs j.castSucc) j0' (by rw [hj0_eq]; exact hj0)
      rw [hih, wedge_add_left]
      congr 2
      · congr 1; funext j
        by_cases hj : j = j0'
        · subst hj; rw [if_pos rfl, if_pos hj0_eq]
        · have h1 : j.castSucc ≠ j0 := fun h => hj (Fin.ext (by
            have := congrArg Fin.val h; simp only [Fin.val_castSucc] at this; exact this))
          rw [if_neg hj, if_neg h1]
      · congr 1; funext j
        by_cases hj : j = j0'
        · subst hj; rw [if_pos rfl, if_pos hj0_eq]
        · have h1 : j.castSucc ≠ j0 := fun h => hj (Fin.ext (by
            have := congrArg Fin.val h; simp only [Fin.val_castSucc] at this; exact this))
          rw [if_neg hj, if_neg h1]

private theorem wedgeFin_zero_of_eq {n k : Nat} (vs : Fin k → Vec n) {i j : Fin k}
    (hij : i ≠ j) (heq : vs i = vs j) : wedgeFin vs = extZero := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    change wedge (wedgeFin (fun t : Fin k => vs t.castSucc)) (extOfVec (vs (Fin.last k))) = extZero
    by_cases hi : i = Fin.last k
    · subst hi
      have hjlt : j.val < k := by
        have := j.isLt; have : j.val ≠ k := fun h => hij (Fin.ext h.symm); omega
      have hvs : vs (Fin.last k) = vs (⟨j.val, hjlt⟩ : Fin k).castSucc := heq
      rw [hvs]
      exact wedge_wedgeFin_self_mem (fun t : Fin k => vs t.castSucc) ⟨j.val, hjlt⟩
    · by_cases hj : j = Fin.last k
      · subst hj
        have hilt : i.val < k := by
          have := i.isLt; have : i.val ≠ k := fun h => hi (Fin.ext h); omega
        have hvs : vs (Fin.last k) = vs (⟨i.val, hilt⟩ : Fin k).castSucc := heq.symm
        rw [hvs]
        exact wedge_wedgeFin_self_mem (fun t : Fin k => vs t.castSucc) ⟨i.val, hilt⟩
      · have hilt : i.val < k := by
          have := i.isLt; have : i.val ≠ k := fun h => hi (Fin.ext h); omega
        have hjlt : j.val < k := by
          have := j.isLt; have : j.val ≠ k := fun h => hj (Fin.ext h); omega
        have h0 := ih (fun t => vs t.castSucc) (i := ⟨i.val, hilt⟩) (j := ⟨j.val, hjlt⟩)
          (fun h => hij (Fin.ext (by have := congrArg Fin.val h; exact this))) heq
        rw [h0, wedge_zero_left]

private theorem wedgeFin_add_smul {n k : Nat} (vs : Fin k → Vec n) {i0 j0 : Fin k}
    (hij : i0 ≠ j0) (c : Rat) :
    wedgeFin (fun j => if j = j0 then vadd (vs j0) (vsmul c (vs i0)) else vs j) = wedgeFin vs := by
  let ws : Fin k → Vec n := fun j => if j = j0 then vadd (vs j0) (vsmul c (vs i0)) else vs j
  have h1 := wedgeFin_update_add ws j0 (vs j0) (vsmul c (vs i0)) (by simp [ws])
  have hleft : (fun j => if j = j0 then vs j0 else ws j) = vs := by
    funext j; by_cases hj : j = j0
    · subst hj; simp
    · simp [ws, hj]
  have hright_fun : (fun j => if j = j0 then vsmul c (vs i0) else ws j) =
      (fun j => if j = j0 then vsmul c (vs i0) else vs j) := by
    funext j; by_cases hj : j = j0
    · subst hj; simp
    · simp [ws, hj]
  have hright0 : wedgeFin (fun j => if j = j0 then vsmul c (vs i0) else vs j) = extZero := by
    let us : Fin k → Vec n := fun j => if j = j0 then vs i0 else vs j
    have hsm := wedgeFin_update_smul us j0 c
    have hfun : (fun j => if j = j0 then vsmul c (us j0) else us j) =
        (fun j => if j = j0 then vsmul c (vs i0) else vs j) := by
      funext j; by_cases hj : j = j0
      · subst hj; simp [us]
      · simp [us, hj]
    rw [← hfun, hsm]
    have hdup : wedgeFin us = extZero :=
      wedgeFin_zero_of_eq us hij (by simp [us])
    rw [hdup, extSmul_zero]
  change wedgeFin ws = wedgeFin vs
  rw [h1, hleft, hright_fun, hright0, extAdd_zero]

private theorem wedgeFin_swap_last {n k : Nat} (vs : Fin (k + 1) → Vec n) (j0 : Fin (k + 1)) :
    ∃ s : Rat, (s = 1 ∨ s = -1) ∧
      wedgeFin (fun j =>
        if j = j0 then vs (Fin.last k)
        else if j = Fin.last k then vs j0
        else vs j) = extSmul s (wedgeFin vs) := by
  by_cases h : j0 = Fin.last k
  · subst h
    refine ⟨1, Or.inl rfl, ?_⟩
    rw [extSmul_one]; congr 1; funext j; split <;> simp_all
  · refine ⟨-1, Or.inr rfl, ?_⟩
    -- Standard 3-shear identity: (u, v) -> (u + v, v) -> (u + v, -u) -> (v, -u)
    let v1 : Fin (k + 1) → Vec n := fun j => if j = j0 then vadd (vs j0) (vs (Fin.last k)) else vs j
    have h1 : wedgeFin v1 = wedgeFin vs := by
      have hadd := wedgeFin_add_smul vs (i0 := Fin.last k) (j0 := j0) (fun heq => h heq.symm) 1
      have hfun : (fun j => if j = j0 then vadd (vs j0) (vsmul 1 (vs (Fin.last k))) else vs j) = v1 := by
        funext j; simp only [v1, vsmul_one]
      rw [← hfun]; exact hadd
    let v2 : Fin (k + 1) → Vec n :=
      fun j => if j = Fin.last k then vadd (v1 (Fin.last k)) (vsmul (-1) (v1 j0)) else v1 j
    have h2 : wedgeFin v2 = wedgeFin v1 :=
      wedgeFin_add_smul v1 (i0 := j0) (j0 := Fin.last k) h (-1)
    let v3 : Fin (k + 1) → Vec n :=
      fun j => if j = j0 then vadd (v2 j0) (vsmul 1 (v2 (Fin.last k))) else v2 j
    have h3 : wedgeFin v3 = wedgeFin v2 :=
      wedgeFin_add_smul v2 (i0 := Fin.last k) (j0 := j0) (fun heq => h heq.symm) 1
    let sw : Fin (k + 1) → Vec n := fun j =>
      if j = j0 then vs (Fin.last k)
      else if j = Fin.last k then vs j0
      else vs j
    have hv3_eq : v3 = (fun j => if j = Fin.last k then vsmul (-1) (sw (Fin.last k)) else sw j) := by
      funext j
      by_cases hj : j = j0
      · rw [hj]
        have hne : j0 ≠ Fin.last k := h
        simp only [v3, v2, v1, sw, if_pos rfl, if_neg hne, if_neg hne.symm, vsmul_one]
        funext coord; simp only [vadd, vsmul]
        rw [Rat.mul_add, Rat.neg_mul, Rat.one_mul, Rat.neg_mul, Rat.one_mul]
        have hcalc : ∀ a b : Rat, a + b + (b + (-a + -b)) = b := by
          intro a b
          rw [Rat.add_comm (-a) (-b), ← Rat.add_assoc b (-b), Rat.add_neg_cancel, Rat.zero_add,
              Rat.add_comm a b, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
        exact hcalc (vs j0 coord) (vs (Fin.last k) coord)
      · by_cases hjl : j = Fin.last k
        · rw [hjl]
          have hne : Fin.last k ≠ j0 := fun heq => h heq.symm
          simp only [v3, v2, v1, sw, if_true, if_neg hne, if_neg h]
          funext coord; simp only [vadd, vsmul]
          rw [Rat.mul_add, Rat.neg_mul, Rat.one_mul, Rat.neg_mul, Rat.one_mul,
              Rat.add_comm (-vs j0 coord), ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
        · simp only [v3, v2, v1, sw, if_neg hj, if_neg hjl]
    have hsm := wedgeFin_update_smul sw (Fin.last k) (-1)
    rw [← hv3_eq, h3, h2, h1] at hsm
    have hneg : extSmul (-1) (wedgeFin vs) = extSmul (-1) (extSmul (-1) (wedgeFin sw)) := by
      rw [← hsm]
    rw [extSmul_smul] at hneg
    have h11 : (-1 : Rat) * (-1) = 1 := by rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg, Rat.one_mul]
    rw [h11, extSmul_one] at hneg
    exact hneg.symm

private theorem wedgeFin_of_in_span {n k m : Nat} {vs : Fin k → Vec n} {ws : Fin m → Vec n}
    (hspan : ∀ j : Fin m, ∃ c : Fin k → Rat, ws j = linComb c vs) :
    (k < m → wedgeFin ws = extZero) ∧
    (m = k → ∃ c : Rat, wedgeFin ws = extSmul c (wedgeFin vs)) := by
  induction k generalizing m with
  | zero =>
    have hws0 : ∀ j : Fin m, ws j = vzero := by
      intro j; obtain ⟨c, hc⟩ := hspan j; rw [hc]; rfl
    constructor
    · intro hlt
      cases m with
      | zero => omega
      | succ m' =>
        change wedge (wedgeFin (fun j : Fin m' => ws j.castSucc)) (extOfVec (ws (Fin.last m'))) = extZero
        rw [hws0 (Fin.last m'), extOfVec_vzero, wedge_zero_right]
    · intro hmk; subst hmk
      exact ⟨1, by rw [wedgeFin, wedgeFin, extSmul_one]⟩
  | succ k ih =>
    let vs' : Fin k → Vec n := fun i => vs i.castSucc
    let M : Fin m → Fin (k + 1) → Rat := fun j => Classical.choose (hspan j)
    have hM : ∀ j, ws j = linComb (M j) vs := fun j => Classical.choose_spec (hspan j)
    have hdecomp : ∀ j : Fin m,
        ws j = vadd (linComb (fun i : Fin k => M j i.castSucc) vs')
                    (vsmul (M j (Fin.last k)) (vs (Fin.last k))) := by
      intro j; rw [hM j]; funext coord; rfl
    by_cases hall0 : ∀ j : Fin m, M j (Fin.last k) = 0
    · have hspan' : ∀ j : Fin m, ∃ c : Fin k → Rat, ws j = linComb c vs' := by
        intro j; refine ⟨fun i => M j i.castSucc, ?_⟩
        rw [hdecomp j, hall0 j, vsmul_zero_scalar, vadd_zero]
      constructor
      · intro hlt; exact (ih hspan').1 (by omega)
      · intro hmk; subst hmk
        exact ⟨0, by rw [(ih hspan').1 (by omega), extSmul_zero_scalar]⟩
    · have hex : ∃ j0 : Fin m, M j0 (Fin.last k) ≠ 0 :=
        Classical.not_forall.mp hall0
      obtain ⟨j0, hj0⟩ := hex
      cases m with
      | zero => exact j0.elim0
      | succ m' =>
        -- Swap j0 to Fin.last m'
        let ws1 : Fin (m' + 1) → Vec n := fun j =>
          if j = j0 then ws (Fin.last m')
          else if j = Fin.last m' then ws j0
          else ws j
        obtain ⟨s, hs, hsw⟩ := wedgeFin_swap_last ws j0
        have hws_from_ws1 : wedgeFin ws = extSmul s (wedgeFin ws1) := by
          rw [hsw, extSmul_smul]
          have hs2 : s * s = 1 := by
            rcases hs with rfl | rfl
            · exact Rat.one_mul 1
            · rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg, Rat.one_mul]
          rw [hs2, extSmul_one]
        let a : Rat := M j0 (Fin.last k)
        have ha : a ≠ 0 := hj0
        -- Define coefficient function M1 for ws1
        let M1 : Fin (m' + 1) → Fin (k + 1) → Rat := fun j =>
          if j = j0 then M (Fin.last m')
          else if j = Fin.last m' then M j0
          else M j
        have hM1 : ∀ j, ws1 j = linComb (M1 j) vs := by
          intro j; simp only [ws1, M1]
          split
          · exact hM (Fin.last m')
          · split
            · exact hM j0
            · exact hM j
        have hM1_last : M1 (Fin.last m') (Fin.last k) = a := by
          simp only [M1]
          by_cases hjl : Fin.last m' = j0
          · rw [hjl, if_pos rfl]
          · rw [if_neg hjl]; simp only [if_true]; rfl
        -- Eliminate last coordinate from indices 0..m'-1 by subtracting (M1 j last / a) • ws1 last
        -- We do this iteratively using a helper lemma on prefixes of length t ≤ m'
        have helim : ∀ t : Nat, t ≤ m' →
            let ws_t : Fin (m' + 1) → Vec n := fun j =>
              if j.val < t then
                vadd (ws1 j) (vsmul (-(M1 j (Fin.last k) / a)) (ws1 (Fin.last m')))
              else ws1 j
            wedgeFin ws_t = wedgeFin ws1 := by
          intro t
          induction t with
          | zero =>
            intro _; dsimp only; congr 1
          | succ t iht =>
            intro hle
            let prev : Fin (m' + 1) → Vec n := fun j =>
              if j.val < t then
                vadd (ws1 j) (vsmul (-(M1 j (Fin.last k) / a)) (ws1 (Fin.last m')))
              else ws1 j
            let jt : Fin (m' + 1) := ⟨t, by omega⟩
            have hne : Fin.last m' ≠ jt := fun h => by
              have := congrArg Fin.val h; simp only [Fin.val_last, jt] at this; omega
            have hstep := wedgeFin_add_smul prev hne (-(M1 jt (Fin.last k) / a))
            have hprev_jt : prev jt = ws1 jt := by
              simp only [prev, jt]; rw [if_neg (by omega)]
            have hprev_last : prev (Fin.last m') = ws1 (Fin.last m') := by
              simp only [prev, Fin.val_last]; rw [if_neg (by omega)]
            have heq_fun : (fun j : Fin (m' + 1) =>
                if j = jt then vadd (prev jt) (vsmul (-(M1 jt (Fin.last k) / a)) (prev (Fin.last m')))
                else prev j) =
                (fun j : Fin (m' + 1) =>
                  if j.val < t + 1 then
                    vadd (ws1 j) (vsmul (-(M1 j (Fin.last k) / a)) (ws1 (Fin.last m')))
                  else ws1 j) := by
              funext j
              by_cases hj : j = jt
              · rw [hj, if_pos rfl, if_pos (by dsimp [jt]; omega), hprev_jt, hprev_last]
              · have hne_val : j.val ≠ t := fun hv => hj (Fin.ext hv)
                rw [if_neg hj]
                by_cases hlt : j.val < t
                · simp only [prev, if_pos hlt, if_pos (by omega : j.val < t + 1)]
                · simp only [prev, if_neg hlt, if_neg (by omega : ¬ (j.val < t + 1))]
            dsimp only; rw [← heq_fun, hstep, iht (by omega)]
        let ws2 : Fin (m' + 1) → Vec n := fun j =>
          if j.val < m' then
            vadd (ws1 j) (vsmul (-(M1 j (Fin.last k) / a)) (ws1 (Fin.last m')))
          else ws1 j
        have hws2_eq : wedgeFin ws2 = wedgeFin ws1 := helim m' (Nat.le_refl m')
        have hws2_init_span : ∀ j : Fin m', ∃ c : Fin k → Rat, ws2 j.castSucc = linComb c vs' := by
          intro j
          refine ⟨fun i : Fin k => M1 j.castSucc i.castSucc + (-(M1 j.castSucc (Fin.last k) / a)) * M1 (Fin.last m') i.castSucc, ?_⟩
          simp only [ws2, Fin.val_castSucc, if_pos j.isLt]
          rw [hM1 j.castSucc, hM1 (Fin.last m'), ← linComb_smul_coeffs, ← linComb_add_coeffs]
          funext coord; simp only [linComb, finSum, vs']
          have hlast0 : (M1 j.castSucc (Fin.last k) + -(M1 j.castSucc (Fin.last k) / a) * M1 (Fin.last m') (Fin.last k)) = 0 := by
            rw [hM1_last, Rat.neg_mul, Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel a ha,
                Rat.mul_one, Rat.add_neg_cancel]
          rw [hlast0, Rat.zero_mul, Rat.add_zero]
        have hws2_last : ws2 (Fin.last m') =
            vadd (linComb (fun i : Fin k => M1 (Fin.last m') i.castSucc) vs')
                 (vsmul a (vs (Fin.last k))) := by
          simp only [ws2, Fin.val_last, if_neg (by omega : ¬ (m' < m'))]
          rw [hM1 (Fin.last m'), ← hM1_last]; funext coord; rfl
        have hih := ih hws2_init_span
        constructor
        · intro hlt
          rw [hws_from_ws1, ← hws2_eq]
          change extSmul s (wedge (wedgeFin (fun j : Fin m' => ws2 j.castSucc)) (extOfVec (ws2 (Fin.last m')))) = extZero
          rw [hih.1 (by omega), wedge_zero_left, extSmul_zero]
        · intro hmk
          have hm'k : m' = k := by omega
          obtain ⟨c', hc'⟩ := hih.2 hm'k
          refine ⟨s * (c' * a), ?_⟩
          rw [hws_from_ws1, ← hws2_eq]
          change extSmul s (wedge (wedgeFin (fun j : Fin m' => ws2 j.castSucc)) (extOfVec (ws2 (Fin.last m')))) = _
          rw [hc', hws2_last, extOfVec_vadd, extOfVec_vsmul, wedge_add_right,
              wedge_smul_left, wedge_smul_right, wedge_smul_left]
          have hkill : wedge (wedgeFin vs') (extOfVec (linComb (fun i : Fin k => M1 (Fin.last m') i.castSucc) vs')) = extZero :=
            wedge_extOfVec_linComb_zero (fun i => wedge_wedgeFin_self_mem vs' i) _
          rw [hkill, extSmul_zero, extZero_add, extSmul_smul, extSmul_smul]
          rw [Rat.mul_assoc, Rat.mul_comm a c']; rfl

private theorem basis_dim_eq {n k k' : Nat} {S : Subspace n}
    {vs : Fin k → Vec n} {ws : Fin k' → Vec n}
    (hvs : IsBasis S vs) (hws : IsBasis S ws) : k = k' := by
  have h1 : ∀ j : Fin k', ∃ c : Fin k → Rat, ws j = linComb c vs := fun j => by
    obtain ⟨c, hc⟩ := hvs.2.2 (ws j) (hws.1 j); exact ⟨c, hc.symm⟩
  have h2 : ∀ j : Fin k, ∃ c : Fin k' → Rat, vs j = linComb c ws := fun j => by
    obtain ⟨c, hc⟩ := hws.2.2 (vs j) (hvs.1 j); exact ⟨c, hc.symm⟩
  have hle1 : k' ≤ k := by
    by_cases h : k' ≤ k
    · exact h
    · exfalso; exact wedgeFin_ne_zero_of_linIndep hws.2.1 ((wedgeFin_of_in_span h1).1 (by omega))
  have hle2 : k ≤ k' := by
    by_cases h : k ≤ k'
    · exact h
    · exfalso; exact wedgeFin_ne_zero_of_linIndep hvs.2.1 ((wedgeFin_of_in_span h2).1 (by omega))
  omega

private theorem wedgeFin_basis_change {n k : Nat} {S : Subspace n}
    {vs ws : Fin k → Vec n} (hvs : IsBasis S vs) (hws : IsBasis S ws) :
    ∃ c : Rat, c ≠ 0 ∧ wedgeFin ws = extSmul c (wedgeFin vs) := by
  have h1 : ∀ j : Fin k, ∃ c : Fin k → Rat, ws j = linComb c vs := fun j => by
    obtain ⟨c, hc⟩ := hvs.2.2 (ws j) (hws.1 j); exact ⟨c, hc.symm⟩
  obtain ⟨c, hc⟩ := (wedgeFin_of_in_span h1).2 rfl
  refine ⟨c, ?_, hc⟩
  intro hc0
  rw [hc0, extSmul_zero_scalar] at hc
  exact wedgeFin_ne_zero_of_linIndep hws.2.1 hc

private theorem represents_of_any_basis {n k : Nat} {S : Subspace n} {α : Ext n}
    (hrep : Represents (k := k) α S) {ws : Fin k → Vec n} (hws : IsBasis S ws) :
    ∃ c : Rat, c ≠ 0 ∧ α = extSmul c (wedgeFin ws) := by
  obtain ⟨vs, c1, hc1, hvs, hα⟩ := hrep
  obtain ⟨c2, hc2, hchg⟩ := wedgeFin_basis_change hws hvs
  refine ⟨c1 * c2, ?_, ?_⟩
  · intro h0
    have h1 : (c1 * c2) * c2⁻¹ = 0 * c2⁻¹ := congrArg (· * c2⁻¹) h0
    rw [Rat.mul_assoc, Rat.mul_inv_cancel c2 hc2, Rat.mul_one, Rat.zero_mul] at h1
    exact hc1 h1
  · rw [hα, hchg, extSmul_smul]

private theorem represents_smul {n k : Nat} {S : Subspace n} {α : Ext n}
    (hrep : Represents (k := k) α S) {c : Rat} (hc : c ≠ 0) :
    Represents (k := k) (extSmul c α) S := by
  obtain ⟨vs, d, hd, hvs, hα⟩ := hrep
  refine ⟨vs, c * d, ?_, hvs, by rw [hα, extSmul_smul]⟩
  intro h0
  have h1 : (c * d) * d⁻¹ = 0 * d⁻¹ := congrArg (· * d⁻¹) h0
  rw [Rat.mul_assoc, Rat.mul_inv_cancel d hd, Rat.mul_one, Rat.zero_mul] at h1
  exact hc h1

/-! ### Basis extension, existence, sum basis, and orthogonal complement -/

private theorem linIndep_snoc {n k : Nat} {vs : Fin k → Vec n} (hli : LinIndep vs)
    {v : Vec n} (hnot : ∀ c : Fin k → Rat, linComb c vs ≠ v) :
    LinIndep (appendVec vs (fun _ : Fin 1 => v)) := by
  intro c hc
  rw [linComb_append] at hc
  let c1 : Fin k → Rat := fun i => c ⟨i.val, by omega⟩
  let a : Rat := c ⟨k, by omega⟩
  have hlc1 : linComb (fun j : Fin 1 => c ⟨k + j.val, by omega⟩) (fun _ : Fin 1 => v) = vsmul a v := by
    funext coord; simp only [linComb, finSum, Rat.zero_add, vsmul, a]; rfl
  rw [hlc1] at hc
  have ha0 : a = 0 := by
    by_cases ha : a = 0
    · exact ha
    · exfalso
      apply hnot (fun i => -(a⁻¹) * c1 i)
      funext coord
      have hcoord := congrFun hc coord
      simp only [vadd, vsmul, vzero] at hcoord
      have h1 : a * v coord = -(linComb c1 vs coord) := by
        have hadd := congrArg (· + -(linComb c1 vs coord)) hcoord
        rw [Rat.zero_add, Rat.add_comm (linComb c1 vs coord), Rat.add_assoc,
            Rat.add_neg_cancel, Rat.add_zero] at hadd
        exact hadd
      have h2 : a⁻¹ * (a * v coord) = a⁻¹ * -(linComb c1 vs coord) := congrArg (a⁻¹ * ·) h1
      rw [← Rat.mul_assoc, Rat.inv_mul_cancel a ha, Rat.one_mul] at h2
      rw [h2, linComb_smul_coeffs]; simp only [vsmul]
      rw [Rat.neg_mul, Rat.mul_neg]
  rw [ha0, vsmul_zero_scalar, vadd_zero] at hc
  have hc10 : ∀ i : Fin k, c1 i = 0 := hli c1 hc
  intro j
  by_cases hj : j.val < k
  · exact hc10 ⟨j.val, hj⟩
  · have hjk : j = ⟨k, by omega⟩ := Fin.ext (by dsimp; have := j.isLt; omega)
    rw [hjk]; exact ha0

private theorem extend_basis_aux {n : Nat} (S : Subspace n) :
    ∀ (d k : Nat) (us : Fin k → Vec n),
      n - k ≤ d → (∀ j, S.mem (us j)) → LinIndep us →
      ∃ (m : Nat) (ws : Fin m → Vec n), IsBasis S (appendVec us ws) := by
  intro d
  induction d with
  | zero =>
    intro k us hd hus hli
    refine ⟨0, Fin.elim0, ?_, ?_, ?_⟩
    · intro j; simp only [appendVec]; rw [dif_pos (show j.val < k from j.isLt)]; exact hus _
    · intro c hc j
      have hfun : linComb c (appendVec us Fin.elim0) = linComb c us := by
        funext coord; simp only [linComb]; apply finSum_congr; intro i
        simp only [appendVec]; rw [dif_pos (show i.val < k from i.isLt)]; rfl
      rw [hfun] at hc; exact hli c hc j
    · intro v hv
      by_cases hsp : ∃ c : Fin k → Rat, linComb c us = v
      · obtain ⟨c, hc⟩ := hsp
        refine ⟨c, ?_⟩
        rw [← hc]; funext coord; simp only [linComb]; apply finSum_congr; intro i
        simp only [appendVec]; rw [dif_pos (show i.val < k from i.isLt)]; rfl
      · exfalso
        have hnot : ∀ c : Fin k → Rat, linComb c us ≠ v := fun c hc => hsp ⟨c, hc⟩
        have hli' := linIndep_snoc hli hnot
        have hle := linIndep_le_dim hli'
        omega
  | succ d ih =>
    intro k us hd hus hli
    by_cases hsp : ∀ v, S.mem v → ∃ c : Fin k → Rat, linComb c us = v
    · refine ⟨0, Fin.elim0, ?_, ?_, ?_⟩
      · intro j; simp only [appendVec]; rw [dif_pos (show j.val < k from j.isLt)]; exact hus _
      · intro c hc j
        have hfun : linComb c (appendVec us Fin.elim0) = linComb c us := by
          funext coord; simp only [linComb]; apply finSum_congr; intro i
          simp only [appendVec]; rw [dif_pos (show i.val < k from i.isLt)]; rfl
        rw [hfun] at hc; exact hli c hc j
      · intro v hv
        obtain ⟨c, hc⟩ := hsp v hv
        refine ⟨c, ?_⟩
        rw [← hc]; funext coord; simp only [linComb]; apply finSum_congr; intro i
        simp only [appendVec]; rw [dif_pos (show i.val < k from i.isLt)]; rfl
    · have hex : ∃ v, S.mem v ∧ ∀ c : Fin k → Rat, linComb c us ≠ v := by
        obtain ⟨v, hv⟩ := Classical.not_forall.mp hsp
        have hv1 : S.mem v ∧ ¬ (∃ c : Fin k → Rat, linComb c us = v) := by
          by_cases hm : S.mem v
          · exact ⟨hm, fun h => hv (fun _ => h)⟩
          · exfalso; exact hv (fun hm' => absurd hm' hm)
        exact ⟨v, hv1.1, fun c hc => hv1.2 ⟨c, hc⟩⟩
      obtain ⟨v, hv, hnot⟩ := hex
      let us1 : Fin (k + 1) → Vec n := appendVec us (fun _ : Fin 1 => v)
      have hus1 : ∀ j : Fin (k + 1), S.mem (us1 j) := by
        intro j; simp only [us1, appendVec]; split
        · exact hus _
        · exact hv
      have hli1 : LinIndep us1 := linIndep_snoc hli hnot
      have hle1 : k + 1 ≤ n := linIndep_le_dim hli1
      obtain ⟨m, ws, hbas⟩ := ih (k + 1) us1 (by omega) hus1 hli1
      let ws' : Fin (1 + m) → Vec n := appendVec (fun _ : Fin 1 => v) ws
      refine ⟨1 + m, ws', ?_, ?_, ?_⟩
      · intro j
        have hmem := hbas.1 ⟨j.val, by omega⟩
        simp only [appendVec, us1, ws'] at hmem ⊢
        by_cases hj1 : j.val < k
        · rw [dif_pos hj1]; rw [dif_pos (by omega : j.val < k + 1), dif_pos hj1] at hmem; exact hmem
        · rw [dif_neg hj1]
          by_cases hj2 : j.val - k < 1
          · rw [dif_pos hj2]; exact hv
          · rw [dif_neg hj2]
            rw [dif_neg (by omega : ¬ (j.val < k + 1))] at hmem
            have heq : j.val - k - 1 = j.val - (k + 1) := by omega
            have hfin : (⟨j.val - k - 1, by omega⟩ : Fin m) = ⟨j.val - (k + 1), by omega⟩ := Fin.ext heq
            rw [hfin]; exact hmem
      · intro c hc
        have hlc : linComb (fun i : Fin (k + 1 + m) => c ⟨i.val, by omega⟩) (appendVec us1 ws) = vzero := by
          rw [← hc]; funext coord; simp only [linComb]
          -- Both sums have length k + (1 + m) = (k + 1) + m
          have hlen : k + (1 + m) = k + 1 + m := by omega
          have heq_sum : ∀ {a b : Nat} (h : a = b) (f : Fin a → Rat) (g : Fin b → Rat),
              (∀ (i : Fin a) (j : Fin b), i.val = j.val → f i = g j) →
              finSum f = finSum g := by
            intro a b h; subst h; intro f g hfg
            apply finSum_congr; intro i; exact hfg i i rfl
          apply heq_sum hlen.symm
          intro i j hij
          have hci : c ⟨i.val, by omega⟩ = c j := congrArg c (Fin.ext hij)
          rw [hci]; congr 1
          simp only [appendVec, us1, ws']
          by_cases hi1 : i.val < k
          · rw [dif_pos (by omega : i.val < k + 1), dif_pos hi1, dif_pos (by omega : j.val < k)]
            congr 1; exact Fin.ext hij
          · by_cases hi2 : i.val < k + 1
            · rw [dif_pos hi2, dif_neg hi1, dif_neg (by omega : ¬ (j.val < k)),
                  dif_pos (by omega : j.val - k < 1)]
            · rw [dif_neg hi2, dif_neg (by omega : ¬ (j.val < k)),
                  dif_neg (by omega : ¬ (j.val - k < 1))]
              congr 1; exact Fin.ext (by dsimp; omega)
        intro j
        exact hbas.2.1 (fun i => c ⟨i.val, by omega⟩) hlc ⟨j.val, by omega⟩
      · intro w hw
        obtain ⟨c, hc⟩ := hbas.2.2 w hw
        refine ⟨fun i : Fin (k + (1 + m)) => c ⟨i.val, by omega⟩, ?_⟩
        rw [← hc]; funext coord; simp only [linComb]
        have hlen : k + (1 + m) = k + 1 + m := by omega
        have heq_sum : ∀ {a b : Nat} (h : a = b) (f : Fin a → Rat) (g : Fin b → Rat),
            (∀ (i : Fin a) (j : Fin b), i.val = j.val → f i = g j) →
            finSum f = finSum g := by
          intro a b h; subst h; intro f g hfg
          apply finSum_congr; intro i; exact hfg i i rfl
        apply heq_sum hlen
        intro i j hij
        have hci : c ⟨i.val, by omega⟩ = c j := congrArg c (Fin.ext hij)
        rw [hci]; congr 1
        simp only [appendVec, us1, ws']
        by_cases hi1 : i.val < k
        · rw [dif_pos hi1, dif_pos (by omega : j.val < k + 1), dif_pos (by omega : j.val < k)]
          congr 1; exact Fin.ext hij
        · by_cases hi2 : i.val - k < 1
          · rw [dif_neg hi1, dif_pos hi2, dif_pos (by omega : j.val < k + 1),
                dif_neg (by omega : ¬ (j.val < k))]
          · rw [dif_neg hi1, dif_neg hi2, dif_neg (by omega : ¬ (j.val < k + 1))]
            congr 1; exact Fin.ext (by dsimp; omega)

private theorem extend_basis {n k : Nat} (S : Subspace n) {us : Fin k → Vec n}
    (hus : ∀ j, S.mem (us j)) (hli : LinIndep us) :
    ∃ (m : Nat) (ws : Fin m → Vec n), IsBasis S (appendVec us ws) :=
  extend_basis_aux S (n - k) k us (Nat.le_refl _) hus hli

private theorem exists_basis {n : Nat} (S : Subspace n) :
    ∃ (k : Nat) (vs : Fin k → Vec n), IsBasis S vs := by
  obtain ⟨m, ws, hbas⟩ := extend_basis S (us := Fin.elim0) (fun j => j.elim0) (fun _ _ j => j.elim0)
  exact ⟨0 + m, appendVec Fin.elim0 ws, hbas⟩

private theorem subspaceAdd_basis {n r a b : Nat} {S S' : Subspace n}
    {us : Fin r → Vec n} {vs : Fin a → Vec n} {ws : Fin b → Vec n}
    (hus : IsBasis (subspaceInter S S') us)
    (hS : IsBasis S (appendVec us vs))
    (hS' : IsBasis S' (appendVec us ws)) :
    IsBasis (subspaceAdd S S') (appendVec (appendVec us vs) ws) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j
    simp only [appendVec]
    split
    · refine ⟨appendVec us vs ⟨j.val, by assumption⟩, vzero, hS.1 _, S'.zero_mem, (vadd_zero _).symm⟩
    · refine ⟨vzero, ws ⟨j.val - (r + a), by omega⟩, S.zero_mem, ?_, (vzero_add _).symm⟩
      have hmem := hS'.1 ⟨r + (j.val - (r + a)), by omega⟩
      simp only [appendVec, show ¬ (r + (j.val - (r + a)) < r) by omega, dite_false] at hmem
      have hfin : (⟨r + (j.val - (r + a)) - r, by omega⟩ : Fin b) = ⟨j.val - (r + a), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [← hfin]; exact hmem
  · intro c hc
    rw [linComb_append] at hc
    let c1 : Fin (r + a) → Rat := fun i => c ⟨i.val, by omega⟩
    let c2 : Fin b → Rat := fun j => c ⟨r + a + j.val, by omega⟩
    let x : Vec n := linComb c2 ws
    have hxS' : S'.mem x := subspace_linComb_mem S' (fun j => by
      have hmem := hS'.1 ⟨r + j.val, by omega⟩
      simp only [appendVec, show ¬ (r + j.val < r) by omega, dite_false] at hmem
      have hfin : (⟨r + j.val - r, by omega⟩ : Fin b) = j := Fin.ext (by dsimp; omega)
      rw [← hfin]; exact hmem) c2
    have hxS : S.mem x := by
      have hneg : x = vsmul (-1) (linComb c1 (appendVec us vs)) := by
        funext coord
        have h0 := congrFun hc coord
        simp only [vadd, vzero] at h0
        have h1 := congrArg (· + -(linComb c1 (appendVec us vs) coord)) h0
        rw [Rat.zero_add, Rat.add_comm (linComb c1 (appendVec us vs) coord), Rat.add_assoc,
            Rat.add_neg_cancel, Rat.add_zero] at h1
        simp only [vsmul, Rat.neg_mul, Rat.one_mul]; exact h1
      rw [hneg]
      exact S.smul_mem (-1) _ (subspace_linComb_mem S hS.1 c1)
    obtain ⟨d, hd⟩ := hus.2.2 x ⟨hxS, hxS'⟩
    have hlc_zero : linComb (fun j : Fin (r + b) =>
        if h : j.val < r then -(d ⟨j.val, h⟩) else c2 ⟨j.val - r, by omega⟩) (appendVec us ws) = vzero := by
      rw [linComb_append]
      have hleft : linComb (fun i : Fin r =>
          if h : i.val < r then -(d ⟨i.val, h⟩) else c2 ⟨i.val - r, by omega⟩) us =
          vsmul (-1) (linComb d us) := by
        rw [← linComb_smul_coeffs]; congr 1; funext i
        rw [dif_pos i.isLt, Rat.neg_mul, Rat.one_mul]
      have hright : linComb (fun j : Fin b =>
          if h : r + j.val < r then -(d ⟨r + j.val, h⟩) else c2 ⟨r + j.val - r, by omega⟩) ws =
          linComb c2 ws := by
        congr 1; funext j
        rw [dif_neg (by omega)]
        congr 1; exact Fin.ext (by dsimp; omega)
      rw [hleft, hright, hd]
      funext coord; simp only [vadd, vsmul, vzero, x, Rat.neg_mul, Rat.one_mul, Rat.neg_add_cancel]
    have hc20 : ∀ j : Fin b, c2 j = 0 := by
      intro j
      have h0 := hS'.2.1 _ hlc_zero ⟨r + j.val, by omega⟩
      simp only [show ¬ (r + j.val < r) by omega, dite_false] at h0
      have hfin : (⟨r + j.val - r, by omega⟩ : Fin b) = j := Fin.ext (by dsimp; omega)
      rw [← hfin]; exact h0
    have hx0 : x = vzero := by
      have : c2 = fun _ => 0 := funext hc20
      simp only [x, this, linComb_zero_coeffs]
    rw [show linComb c2 ws = vzero from hx0, vadd_zero] at hc
    have hc10 : ∀ i : Fin (r + a), c1 i = 0 := hS.2.1 c1 hc
    intro j
    by_cases hj : j.val < r + a
    · exact hc10 ⟨j.val, hj⟩
    · have hj_eq : j = ⟨r + a + (j.val - (r + a)), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hj_eq]; exact hc20 ⟨j.val - (r + a), by omega⟩
  · rintro v ⟨u, w, hu, hw, rfl⟩
    obtain ⟨c1, hc1⟩ := hS.2.2 u hu
    obtain ⟨c2, hc2⟩ := hS'.2.2 w hw
    rw [linComb_append] at hc2
    -- Write linComb (c2_first) us in terms of appendVec us vs
    let d1 : Fin (r + a) → Rat := fun i =>
      if h : i.val < r then c1 i + c2 ⟨i.val, by omega⟩ else c1 i
    let d2 : Fin b → Rat := fun j => c2 ⟨r + j.val, by omega⟩
    refine ⟨fun j : Fin (r + a + b) =>
      if h : j.val < r + a then d1 ⟨j.val, h⟩ else d2 ⟨j.val - (r + a), by omega⟩, ?_⟩
    rw [linComb_append]
    have hleft : linComb (fun i : Fin (r + a) =>
        if h : i.val < r + a then d1 ⟨i.val, h⟩ else d2 ⟨i.val - (r + a), by omega⟩) (appendVec us vs) =
        vadd u (linComb (fun i : Fin r => c2 ⟨i.val, by omega⟩) us) := by
      have hfun : (fun i : Fin (r + a) =>
          if h : i.val < r + a then d1 ⟨i.val, h⟩ else d2 ⟨i.val - (r + a), by omega⟩) =
          (fun i : Fin (r + a) => c1 i + if h : i.val < r then c2 ⟨i.val, by omega⟩ else 0) := by
        funext i; rw [dif_pos i.isLt]; simp only [d1]
        split
        · rfl
        · exact (Rat.add_zero _).symm
      rw [hfun, linComb_add_coeffs, hc1]
      congr 1
      rw [linComb_append]
      have hzero : linComb (fun j : Fin a =>
          if h : r + j.val < r then c2 ⟨r + j.val, by omega⟩ else 0) vs = vzero := by
        have : (fun j : Fin a => if h : r + j.val < r then c2 ⟨r + j.val, by omega⟩ else 0) = fun _ => 0 := by
          funext j; rw [dif_neg (by omega)]
        rw [this, linComb_zero_coeffs]
      rw [hzero, vadd_zero]
      congr 1; funext i; rw [dif_pos i.isLt]
    have hright : linComb (fun j : Fin b =>
        if h : r + a + j.val < r + a then d1 ⟨r + a + j.val, h⟩ else d2 ⟨r + a + j.val - (r + a), by omega⟩) ws =
        linComb (fun j : Fin b => c2 ⟨r + j.val, by omega⟩) ws := by
      congr 1; funext j; rw [dif_neg (by omega)]; simp only [d2]
      congr 1; exact Fin.ext (by dsimp; omega)
    rw [hleft, hright, vadd_assoc, hc2]

/-! ### Orthogonal complement `subspacePerp` -/

private def subspacePerp {n : Nat} (S : Subspace n) : Subspace n where
  mem v := ∀ u, S.mem u → vdot u v = 0
  zero_mem _ _ := vdot_zero_right _
  add_mem _ _ h1 h2 u hu := by rw [vdot_add_right, h1 u hu, h2 u hu, Rat.add_zero]
  smul_mem c _ h u hu := by rw [vdot_smul_right, h u hu, Rat.mul_zero]

private theorem subspace_eq_of_mem_iff {n : Nat} {S T : Subspace n}
    (h : ∀ v, S.mem v ↔ T.mem v) : S = T := by
  cases S; cases T
  congr 1; funext v; exact propext (h v)

private theorem subspacePerp_decomp {n : Nat} (S : Subspace n) (x : Vec n) :
    ∃ u w : Vec n, S.mem u ∧ (subspacePerp S).mem w ∧ x = vadd u w := by
  obtain ⟨k, vs, hbas⟩ := exists_basis S
  let gs := gramSchmidt vs
  obtain ⟨horth, _, hgs_in_vs, hvs_in_gs⟩ := gramSchmidt_props vs
  have hgs_mem : ∀ j : Fin k, S.mem (gs j) := by
    intro j; obtain ⟨c, _, hc⟩ := hgs_in_vs j
    change S.mem (gramSchmidt vs j); rw [hc]; exact subspace_linComb_mem S hbas.1 c
  have hgs_nz : ∀ j : Fin k, gs j ≠ vzero := by
    intro j hj0; obtain ⟨c, hcj, hc⟩ := hgs_in_vs j
    change gramSchmidt vs j = vzero at hj0; rw [hj0] at hc
    have h0 := hbas.2.1 c hc.symm j
    rw [hcj] at h0; exact (by decide : (1 : Rat) ≠ 0) h0
  let cs := gsCoeffs gs x
  let u := linComb cs gs
  let w := vsub x u
  refine ⟨u, w, subspace_linComb_mem S hgs_mem cs, ?_, ?_⟩
  · intro y hy
    obtain ⟨c, rfl⟩ := hbas.2.2 y hy
    rw [vdot_linComb_left]
    trans (finSum (fun _ : Fin k => (0 : Rat)))
    · apply finSum_congr; intro j
      obtain ⟨d, hd⟩ := hvs_in_gs j
      rw [hd, vdot_linComb_left]
      have h0 : finSum (fun t : Fin k => d t * vdot (gs t) w) = 0 := by
        trans (finSum (fun _ : Fin k => (0 : Rat)))
        · apply finSum_congr; intro t
          have htw : vdot (gs t) w = 0 := by
            rw [vdot_comm]
            simp only [w, u, vsub_eq_vadd_neg, vdot_add_left, vdot_smul_left, vdot_linComb_left]
            have hsum : finSum (fun i : Fin k => cs i * vdot (gs i) (gs t)) =
                cs t * vdot (gs t) (gs t) := by
              trans (finSum (fun i : Fin k => if i = t then cs t * vdot (gs t) (gs t) else 0))
              · apply finSum_congr; intro i
                by_cases hi : i = t
                · subst hi; rw [if_pos rfl]
                · rw [if_neg hi, horth i t hi, Rat.mul_zero]
              · exact finSum_single t _
            rw [hsum]
            have hdnz : vdot (gs t) (gs t) ≠ 0 :=
              fun h0 => hgs_nz t ((vdot_self_eq_zero_iff (gs t)).mp h0)
            have hbeq : (vdot (gs t) (gs t) == 0) = false := beq_eq_false_iff_ne.mpr hdnz
            have hcs : cs t = vdot x (gs t) / vdot (gs t) (gs t) := by simp [cs, gsCoeffs, hbeq]
            rw [hcs, Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hdnz, Rat.mul_one,
                Rat.neg_mul, Rat.one_mul, Rat.add_neg_cancel]
          rw [htw, Rat.mul_zero]
        · exact finSum_zero
      rw [h0, Rat.mul_zero]
    · exact finSum_zero
  · rw [vadd_comm]; exact (vadd_vsub_cancel x u).symm

private theorem subspacePerp_perp {n : Nat} (S : Subspace n) :
    subspacePerp (subspacePerp S) = S := by
  apply subspace_eq_of_mem_iff; intro x
  constructor
  · intro hx
    obtain ⟨u, w, hu, hw, rfl⟩ := subspacePerp_decomp S x
    have hdot : vdot w (vadd u w) = 0 := hx w hw
    rw [vdot_add_right, vdot_comm w u, hw u hu, Rat.zero_add] at hdot
    have hw0 : w = vzero := (vdot_self_eq_zero_iff w).mp hdot
    rw [hw0, vadd_zero]; exact hu
  · intro hx w hw
    rw [vdot_comm]; exact hw x hx

private theorem subspacePerp_add {n : Nat} (S S' : Subspace n) :
    subspacePerp (subspaceAdd S S') = subspaceInter (subspacePerp S) (subspacePerp S') := by
  apply subspace_eq_of_mem_iff; intro v
  constructor
  · intro hv
    exact ⟨fun u hu => hv u ⟨u, vzero, hu, S'.zero_mem, (vadd_zero u).symm⟩,
           fun w hw => hv w ⟨vzero, w, S.zero_mem, hw, (vzero_add w).symm⟩⟩
  · rintro ⟨h1, h2⟩ _ ⟨u, w, hu, hw, rfl⟩
    rw [vdot_add_left, h1 u hu, h2 w hw, Rat.add_zero]

private theorem subspacePerp_inter {n : Nat} (S S' : Subspace n) :
    subspacePerp (subspaceInter S S') = subspaceAdd (subspacePerp S) (subspacePerp S') := by
  have h1 := subspacePerp_add (subspacePerp S) (subspacePerp S')
  rw [subspacePerp_perp S, subspacePerp_perp S'] at h1
  have h2 := congrArg subspacePerp h1
  rw [subspacePerp_perp] at h2
  exact h2.symm

private def stdBasis {n : Nat} : Fin n → Vec n :=
  fun i j => if i = j then 1 else 0

private def topSubspace (n : Nat) : Subspace n where
  mem _ := True
  zero_mem := trivial
  add_mem _ _ _ _ := trivial
  smul_mem _ _ _ := trivial

private theorem stdBasis_isBasis (n : Nat) : IsBasis (topSubspace n) (stdBasis (n := n)) := by
  refine ⟨fun _ => trivial, ?_, ?_⟩
  · intro c hc j
    have hcoord := congrFun hc j
    simp only [linComb, stdBasis, vzero] at hcoord
    have hsum : finSum (fun i : Fin n => c i * if i = j then 1 else 0) = c j := by
      trans (finSum (fun i : Fin n => if i = j then c j else 0))
      · apply finSum_congr; intro i
        by_cases hi : i = j
        · subst hi; simp [Rat.mul_one]
        · simp [hi, Rat.mul_zero]
      · exact finSum_single j (c j)
    rw [hsum] at hcoord; exact hcoord
  · intro v _
    refine ⟨v, ?_⟩
    funext j; simp only [linComb, stdBasis]
    trans (finSum (fun i : Fin n => if i = j then v j else 0))
    · apply finSum_congr; intro i
      by_cases hi : i = j
      · subst hi; simp [Rat.mul_one]
      · simp [hi, Rat.mul_zero]
    · exact finSum_single j (v j)

private theorem subspacePerp_dim {n k m : Nat} {S : Subspace n}
    {vs : Fin k → Vec n} {ws : Fin m → Vec n}
    (hvs : IsBasis S vs) (hws : IsBasis (subspacePerp S) ws) :
    k + m = n := by
  have htop : IsBasis (topSubspace n) (appendVec vs ws) := by
    refine ⟨fun _ => trivial, ?_, ?_⟩
    · intro c hc
      rw [linComb_append] at hc
      let c1 : Fin k → Rat := fun i => c ⟨i.val, by omega⟩
      let c2 : Fin m → Rat := fun j => c ⟨k + j.val, by omega⟩
      let u := linComb c1 vs
      let w := linComb c2 ws
      have hu : S.mem u := subspace_linComb_mem S hvs.1 c1
      have hw : (subspacePerp S).mem w := subspace_linComb_mem (subspacePerp S) hws.1 c2
      have hdot : vdot u (vadd u w) = 0 := by rw [hc, vdot_zero_right]
      rw [vdot_add_right, hw u hu, Rat.add_zero] at hdot
      have hu0 : u = vzero := (vdot_self_eq_zero_iff u).mp hdot
      have hw0 : w = vzero := by change vadd u w = vzero at hc; rw [hu0, vzero_add] at hc; exact hc
      have hc10 : ∀ i, c1 i = 0 := hvs.2.1 c1 hu0
      have hc20 : ∀ j, c2 j = 0 := hws.2.1 c2 hw0
      intro j
      by_cases hj : j.val < k
      · exact hc10 ⟨j.val, hj⟩
      · have hjeq : j = ⟨k + (j.val - k), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hjeq]; exact hc20 ⟨j.val - k, by omega⟩
    · intro x _
      obtain ⟨u, w, hu, hw, rfl⟩ := subspacePerp_decomp S x
      obtain ⟨c1, hc1⟩ := hvs.2.2 u hu
      obtain ⟨c2, hc2⟩ := hws.2.2 w hw
      refine ⟨fun j : Fin (k + m) =>
        if h : j.val < k then c1 ⟨j.val, h⟩ else c2 ⟨j.val - k, by omega⟩, ?_⟩
      rw [linComb_append]
      have h1 : linComb (fun i : Fin k => if h : i.val < k then c1 ⟨i.val, h⟩ else c2 ⟨i.val - k, by omega⟩) vs = u := by
        rw [← hc1]; congr 1; funext i; rw [dif_pos i.isLt]
      have h2 : linComb (fun j : Fin m => if h : k + j.val < k then c1 ⟨k + j.val, h⟩ else c2 ⟨k + j.val - k, by omega⟩) ws = w := by
        rw [← hc2]; congr 1; funext j; rw [dif_neg (by omega)]; congr 1; exact Fin.ext (by dsimp; omega)
      rw [h1, h2]
  exact basis_dim_eq htop (stdBasis_isBasis n)


/-! ## Section 5: Hodge star duality, `pluckerJoin`, `pluckerMeet`, and `OMA.solution` -/

private def topMask (n : Nat) : Fin (2 ^ n) :=
  ⟨2 ^ n - 1, by have := two_pow_pos n; omega⟩

private theorem hasBit_topMask (n i : Nat) (hi : i < n) : hasBit (2 ^ n - 1) i = true := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    have hpow : 2 ^ (n + 1) - 1 = 2 * (2 ^ n - 1) + 1 := by
      have := two_pow_pos n; rw [Nat.pow_succ]; omega
    cases i with
    | zero =>
      unfold hasBit; rw [Nat.pow_zero, Nat.div_one, hpow]
      have : (2 * (2 ^ n - 1) + 1) % 2 = 1 := by omega
      rw [this]; rfl
    | succ i' =>
      unfold hasBit
      rw [hpow, Nat.pow_succ, Nat.mul_comm (2 ^ i') 2, ← Nat.div_div_eq_div_mul]
      have hdiv2 : (2 * (2 ^ n - 1) + 1) / 2 = 2 ^ n - 1 := by omega
      rw [hdiv2]
      exact ih i' (by omega)

private theorem hasBit_complement {n m : Nat} (hm : m < 2 ^ n) (i : Nat) (hi : i < n) :
    hasBit (2 ^ n - 1 - m) i = !(hasBit m i) := by
  induction n generalizing m i with
  | zero => omega
  | succ n ih =>
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    have hdiv : m / 2 < 2 ^ n := by omega
    have hcomp_div : (2 ^ (n + 1) - 1 - m) / 2 = 2 ^ n - 1 - m / 2 := by
      have := two_pow_pos n; omega
    cases i with
    | zero =>
      unfold hasBit; rw [Nat.pow_zero, Nat.div_one, Nat.div_one]
      have hmod : (2 ^ (n + 1) - 1 - m) % 2 = 1 - m % 2 := by
        have := two_pow_pos n; omega
      rw [hmod]
      cases h : m % 2 with
      | zero => rfl
      | succ r =>
        have hr : r = 0 := by omega
        subst hr; rfl
    | succ i' =>
      unfold hasBit
      rw [Nat.pow_succ 2 i', Nat.mul_comm (2 ^ i') 2, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
          hcomp_div]
      exact ih hdiv i' (by omega)

private theorem complement_disjoint {n m : Nat} (hm : m < 2 ^ n) :
    disjointMask n (2 ^ n - 1 - m) m = true := by
  rw [disjointMask_iff]
  intro i hi
  rw [hasBit_complement hm i hi]
  cases hasBit m i <;> rfl

private theorem popcount_topMask (n : Nat) : popcount n (2 ^ n - 1) = n := by
  have hgen : ∀ k, k ≤ n → popcount k (2 ^ n - 1) = k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hle
      simp only [popcount, hasBit_topMask n k (by omega), ite_true, ih (by omega)]
  exact hgen n (Nat.le_refl n)

private theorem nat_eq_of_hasBit_eq (n : Nat) {a b : Nat} (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (h : ∀ i, i < n → hasBit a i = hasBit b i) : a = b := by
  induction n generalizing a b with
  | zero => simp at ha hb; omega
  | succ n ih =>
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    have hmod : a % 2 = b % 2 := by
      have h0 := h 0 (by omega)
      unfold hasBit at h0; rw [Nat.pow_zero, Nat.div_one, Nat.div_one] at h0
      cases ha2 : a % 2 with
      | zero =>
        rw [ha2] at h0
        cases hb2 : b % 2 with
        | zero => rfl
        | succ r =>
          have hr : r = 0 := by omega
          subst hr; rw [hb2] at h0; simp at h0
      | succ r =>
        have hr : r = 0 := by omega
        subst hr; rw [ha2] at h0
        cases hb2 : b % 2 with
        | zero => rw [hb2] at h0; simp at h0
        | succ r' => omega
    have hdiv : a / 2 = b / 2 := by
      apply ih (by omega) (by omega)
      intro i hi
      have hsi := h (i + 1) (by omega)
      unfold hasBit at hsi ⊢
      rw [Nat.pow_succ 2 i, Nat.mul_comm (2 ^ i) 2, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hsi
      exact hsi
    omega

private theorem eq_topMask_of_popcount_eq {n : Nat} {I : Fin (2 ^ n)}
    (hpop : popcount n I.val = n) : I = topMask n := by
  have hall : ∀ i, i < n → hasBit I.val i = true := by
    have hgen : ∀ k, k ≤ n → popcount k I.val = k → ∀ i, i < k → hasBit I.val i = true := by
      intro k
      induction k with
      | zero => intro _ _ i hi; omega
      | succ k ih =>
        intro hle hp i hi
        simp only [popcount] at hp
        have hple : popcount k I.val ≤ k := popcount_le k I.val
        have hbitk : hasBit I.val k = true := by
          cases hb : hasBit I.val k
          · rw [hb] at hp; simp at hp; omega
          · rfl
        have hpk : popcount k I.val = k := by rw [hbitk] at hp; simp at hp; omega
        by_cases hik : i = k
        · subst hik; exact hbitk
        · exact ih (by omega) hpk i (by omega)
    exact hgen n (Nat.le_refl n) hpop
  apply Fin.ext
  apply nat_eq_of_hasBit_eq n I.isLt (topMask n).isLt
  intro i hi
  simp only [topMask]; rw [hall i hi, hasBit_topMask n i hi]

private theorem popcount_complement {n m : Nat} (hm : m < 2 ^ n) :
    popcount n (2 ^ n - 1 - m) + popcount n m = n := by
  have hdisj := complement_disjoint hm
  have hadd : (2 ^ n - 1 - m) + m = 2 ^ n - 1 := by omega
  have hsum := popcount_add_of_disjoint (show 2 ^ n - 1 - m < 2 ^ n by omega) hm hdisj
  rw [hadd, popcount_topMask n] at hsum
  exact hsum.symm

private theorem extDot_hodgeStar {n : Nat} (α β : Ext n) :
    extDot (hodgeStar α) β = wedge α β (topMask n) := by
  unfold extDot hodgeStar wedge
  rw [finSum_comm]
  apply finSum_congr; intro J
  let C : Fin (2 ^ n) := ⟨2 ^ n - 1 - J.val, by have := two_pow_pos n; omega⟩
  have hdisj : disjointMask n C.val J.val = true := complement_disjoint J.isLt
  have hsum : C.val + J.val = (topMask n).val := by
    simp only [C, topMask]; have := J.isLt; omega
  trans (finSum (fun A : Fin (2 ^ n) =>
      if A = C then wedgeSign n C.val J.val * α C * β J else 0))
  · exact (finSum_single C (wedgeSign n C.val J.val * α C * β J)).symm
  · apply finSum_congr; intro A
    by_cases hA : A = C
    · subst hA
      have hcond : (disjointMask n C.val J.val && (C.val + J.val == (topMask n).val)) = true := by
        simp [hdisj, hsum]
      rw [if_pos rfl, if_pos hcond]
    · have hne : (A.val + J.val == (topMask n).val) = false := by
        apply beq_eq_false_iff_ne.mpr
        intro heq
        apply hA; apply Fin.ext
        simp only [topMask, C] at heq ⊢; omega
      rw [if_neg hA, if_neg (by simp [hne])]

private theorem hodgeStar_smul {n : Nat} (c : Rat) (α : Ext n) :
    hodgeStar (extSmul c α) = extSmul c (hodgeStar α) := by
  funext J; simp only [hodgeStar, extSmul]
  rw [← Rat.mul_assoc, Rat.mul_comm _ c, Rat.mul_assoc]

private theorem extDot_hodgeStar_self {n : Nat} (α : Ext n) :
    extDot (hodgeStar α) (hodgeStar α) = extDot α α := by
  unfold extDot hodgeStar
  -- Bijection J ↦ ⟨2^n - 1 - J.val, _⟩ on Fin (2^n)
  have hbij : ∀ (f : Fin (2 ^ n) → Rat),
      finSum (fun J : Fin (2 ^ n) => f ⟨2 ^ n - 1 - J.val, by have := two_pow_pos n; omega⟩) =
        finSum f := by
    intro f
    have hgen : ∀ (m : Nat) (g : Fin m → Rat),
        finSum (fun J : Fin m => g ⟨m - 1 - J.val, by omega⟩) = finSum g := by
      intro m
      induction m with
      | zero => intro g; rfl
      | succ m ih =>
        intro g
        -- Split off the last term J = Fin.last m (which maps to 0)
        simp only [finSum]
        have hlast_idx : (⟨m + 1 - 1 - (Fin.last m).val, by omega⟩ : Fin (m + 1)) = ⟨0, by omega⟩ :=
          Fin.ext (by simp)
        rw [hlast_idx]
        let g' : Fin m → Rat := fun i => g ⟨i.val + 1, by omega⟩
        have hstep : finSum (fun J : Fin m => g ⟨m + 1 - 1 - J.castSucc.val, by omega⟩) =
            finSum (fun J : Fin m => g' ⟨m - 1 - J.val, by omega⟩) := by
          apply finSum_congr; intro J
          simp only [g']; congr 1; apply Fin.ext; simp only [Fin.val_castSucc]; omega
        rw [hstep, ih g']
        -- Now prove finSum g' + g 0 = finSum g by induction on m
        have hshift : ∀ (k : Nat) (h : Fin (k + 1) → Rat),
            finSum (fun i : Fin k => h ⟨i.val + 1, by omega⟩) + h ⟨0, by omega⟩ = finSum h := by
          intro k
          induction k with
          | zero =>
            intro h; simp only [finSum, Rat.zero_add]; rfl
          | succ k ihk =>
            intro h
            change (finSum (fun i : Fin k => h ⟨i.val + 1, by omega⟩) + h ⟨k + 1, by omega⟩) +
                   h ⟨0, by omega⟩ =
                   finSum (fun i : Fin (k + 1) => h i.castSucc) + h (Fin.last (k + 1))
            rw [Rat.add_assoc, Rat.add_comm (h ⟨k + 1, by omega⟩) (h ⟨0, by omega⟩), ← Rat.add_assoc]
            congr 1
            exact ihk (fun i => h i.castSucc)
        exact hshift m g
    exact hgen (2 ^ n) f
  rw [← hbij (fun I => α I * α I)]
  apply finSum_congr; intro J
  have hsq : wedgeSign n (2 ^ n - 1 - J.val) J.val * wedgeSign n (2 ^ n - 1 - J.val) J.val = 1 := by
    unfold wedgeSign; split
    · exact Rat.one_mul 1
    · rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg, Rat.one_mul]
  let c := wedgeSign n (2 ^ n - 1 - J.val) J.val
  let a := α ⟨2 ^ n - 1 - J.val, by have := two_pow_pos n; omega⟩
  change (c * a) * (c * a) = a * a
  rw [Rat.mul_assoc c a, ← Rat.mul_assoc a c a, Rat.mul_comm a c, Rat.mul_assoc c a a,
      ← Rat.mul_assoc c c, hsq, Rat.one_mul]

private theorem extDot_self_of_homogeneous_top {n : Nat} {ω : Ext n}
    (hhom : IsHomogeneous n ω) :
    extDot ω ω = ω (topMask n) * ω (topMask n) := by
  unfold extDot
  trans (finSum (fun I : Fin (2 ^ n) => if I = topMask n then ω (topMask n) * ω (topMask n) else 0))
  · apply finSum_congr; intro I
    by_cases hI : I = topMask n
    · subst hI; rw [if_pos rfl]
    · rw [if_neg hI]
      have hpop : popcount n I.val ≠ n := fun hp => hI (eq_topMask_of_popcount_eq hp)
      rw [hhom I hpop, Rat.zero_mul]
  · exact finSum_single (topMask n) _

private theorem extDot_wedge_orth_blocks {n k m : Nat} {gs : Fin k → Vec n} {hs : Fin m → Vec n}
    (_horth_g : Orthogonal gs) (horth_h : Orthogonal hs)
    (horth_gh : ∀ i j, vdot (gs i) (hs j) = 0) :
    extDot (wedge (wedgeFin gs) (wedgeFin hs)) (wedge (wedgeFin gs) (wedgeFin hs)) =
      extDot (wedgeFin gs) (wedgeFin gs) * extDot (wedgeFin hs) (wedgeFin hs) := by
  induction m with
  | zero =>
    rw [wedgeFin, wedge_one_right, extDot_extOne, Rat.mul_one]
  | succ m ih =>
    let hs' : Fin m → Vec n := fun j => hs j.castSucc
    have horth_h' : Orthogonal hs' := fun i j hij =>
      horth_h i.castSucc j.castSucc (fun h => hij (Fin.ext (by
        have := congrArg Fin.val h; simp only [Fin.val_castSucc] at this; exact this)))
    have horth_gh' : ∀ i j, vdot (gs i) (hs' j) = 0 := fun i j => horth_gh i j.castSucc
    have hlast_h : ∀ j : Fin m, vdot (hs (Fin.last m)) (hs' j) = 0 := fun j =>
      horth_h (Fin.last m) j.castSucc (fun h => by
        have := congrArg Fin.val h; simp only [Fin.val_last, Fin.val_castSucc] at this
        have := j.isLt; omega)
    have hlast_app : ∀ j : Fin (k + m), vdot (hs (Fin.last m)) (appendVec gs hs' j) = 0 := by
      intro j; simp only [appendVec]; split
      · rw [vdot_comm]; exact horth_gh _ _
      · exact hlast_h _
    have hstep : wedge (wedgeFin gs) (wedgeFin hs) =
        wedge (wedgeFin (appendVec gs hs')) (extOfVec (hs (Fin.last m))) := by
      change wedge (wedgeFin gs) (wedge (wedgeFin hs') (extOfVec (hs (Fin.last m)))) = _
      rw [← wedge_assoc, wedgeFin_append]
    rw [hstep, extDot_wedge_wedgeFin_orth hlast_app, wedgeFin_append,
        ih horth_h' horth_gh']
    change _ = extDot (wedgeFin gs) (wedgeFin gs) *
      extDot (wedge (wedgeFin hs') (extOfVec (hs (Fin.last m))))
             (wedge (wedgeFin hs') (extOfVec (hs (Fin.last m))))
    rw [extDot_wedge_wedgeFin_orth hlast_h]
    rw [← Rat.mul_assoc, Rat.mul_comm (vdot (hs (Fin.last m)) (hs (Fin.last m))), Rat.mul_assoc]

private theorem hodgeStar_represents {n k : Nat} {S : Subspace n} {α : Ext n}
    (hrep : Represents (k := k) α S) :
    Represents (k := n - k) (hodgeStar α) (subspacePerp S) := by
  obtain ⟨vs, c0, hc0, hvs, hα⟩ := hrep
  obtain ⟨m, ws, hws⟩ := exists_basis (subspacePerp S)
  have hkm : k + m = n := subspacePerp_dim hvs hws
  have hmk : m = n - k := by omega
  subst hmk
  let gs := gramSchmidt vs
  let hs := gramSchmidt ws
  obtain ⟨horth_g, hwg, hgs_in_vs, _⟩ := gramSchmidt_props vs
  obtain ⟨horth_h, hwh, hhs_in_ws, _⟩ := gramSchmidt_props ws
  have hgs_mem : ∀ i : Fin k, S.mem (gs i) := by
    intro i; obtain ⟨c, _, hc⟩ := hgs_in_vs i
    change S.mem (gramSchmidt vs i); rw [hc]; exact subspace_linComb_mem S hvs.1 c
  have hhs_mem : ∀ j : Fin (n - k), (subspacePerp S).mem (hs j) := by
    intro j; obtain ⟨c, _, hc⟩ := hhs_in_ws j
    change (subspacePerp S).mem (gramSchmidt ws j); rw [hc]
    exact subspace_linComb_mem (subspacePerp S) hws.1 c
  have horth_gh : ∀ i j, vdot (gs i) (hs j) = 0 := fun i j => hhs_mem j (gs i) (hgs_mem i)
  let A := wedgeFin vs
  let B := wedgeFin ws
  have hA_nz : A ≠ extZero := wedgeFin_ne_zero_of_linIndep hvs.2.1
  have hB_nz : B ≠ extZero := wedgeFin_ne_zero_of_linIndep hws.2.1
  have hAA_nz : extDot A A ≠ 0 := fun h0 => hA_nz ((extDot_self_eq_zero_iff A).mp h0)
  have hBB_nz : extDot B B ≠ 0 := fun h0 => hB_nz ((extDot_self_eq_zero_iff B).mp h0)
  have htop_hom : IsHomogeneous n (wedge A B) := by
    have h1 := wedge_homogeneous (wedgeFin_homogeneous vs) (wedgeFin_homogeneous ws)
    rwa [hkm] at h1
  have hnorm_sq : (wedge A B (topMask n)) * (wedge A B (topMask n)) = extDot A A * extDot B B := by
    rw [← extDot_self_of_homogeneous_top htop_hom]
    simp only [A, B, ← hwg, ← hwh]
    exact extDot_wedge_orth_blocks horth_g horth_h horth_gh
  let d : Rat := extDot (hodgeStar A) B / extDot B B
  have hd_dot : extDot (hodgeStar A) B = wedge A B (topMask n) := extDot_hodgeStar A B
  have hdiff_zero : extDot (extAdd (hodgeStar A) (extSmul (-d) B))
                           (extAdd (hodgeStar A) (extSmul (-d) B)) = 0 := by
    rw [extDot_add_left, extDot_add_right, extDot_add_right,
        extDot_smul_left, extDot_smul_right, extDot_smul_left, extDot_smul_right,
        extDot_hodgeStar_self, extDot_comm B (hodgeStar A), hd_dot]
    have h1 : (-d) * wedge A B (topMask n) = -(extDot A A) := by
      simp only [d, hd_dot]
      rw [Rat.neg_mul, Rat.div_def, Rat.mul_comm _ (extDot B B)⁻¹, Rat.mul_assoc,
          hnorm_sq, Rat.mul_comm (extDot A A) (extDot B B), ← Rat.mul_assoc,
          Rat.inv_mul_cancel _ hBB_nz, Rat.one_mul]
    have h2 : (-d) * ((-d) * extDot B B) = extDot A A := by
      rw [← Rat.mul_assoc (-d), Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
      simp only [d, hd_dot, Rat.div_def]
      rw [Rat.mul_assoc (wedge A B (topMask n) * (extDot B B)⁻¹),
          Rat.mul_assoc (wedge A B (topMask n)) (extDot B B)⁻¹ (extDot B B),
          Rat.inv_mul_cancel _ hBB_nz, Rat.mul_one,
          Rat.mul_comm (wedge A B (topMask n)) (extDot B B)⁻¹,
          Rat.mul_assoc (extDot B B)⁻¹, hnorm_sq,
          Rat.mul_comm (extDot A A) (extDot B B), ← Rat.mul_assoc,
          Rat.inv_mul_cancel _ hBB_nz, Rat.one_mul]
    rw [h1, h2]
    rw [Rat.add_neg_cancel, Rat.zero_add, Rat.neg_add_cancel]
  have hstar_eq : hodgeStar A = extSmul d B := by
    have h0 := (extDot_self_eq_zero_iff _).mp hdiff_zero
    funext J
    have hJ := congrFun h0 J
    simp only [extAdd, extSmul, extZero] at hJ ⊢
    have hadd := congrArg (· + d * B J) hJ
    rw [Rat.zero_add, Rat.neg_mul, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at hadd
    exact hadd
  have hd_nz : d ≠ 0 := by
    intro hd0
    rw [hd0, extSmul_zero_scalar] at hstar_eq
    have h0 : extDot A A = 0 := by
      rw [← extDot_hodgeStar_self A, hstar_eq, extDot_zero_left]
    exact hAA_nz h0
  refine ⟨ws, c0 * d, ?_, hws, ?_⟩
  · intro h0
    have h1 : (c0 * d) * d⁻¹ = 0 * d⁻¹ := congrArg (· * d⁻¹) h0
    rw [Rat.mul_assoc, Rat.mul_inv_cancel d hd_nz, Rat.mul_one, Rat.zero_mul] at h1
    exact hc0 h1
  · rw [hα, hodgeStar_smul, hstar_eq, extSmul_smul]

/-! ### Specifications of `extIsZero`, `findJoinAt`, `pluckerJoinFrom`, and `pluckerJoin` -/

private theorem extIsZeroAux_iff {n : Nat} (α : Ext n) (m : Nat) :
    extIsZeroAux α m = true ↔ ∀ (I : Fin (2 ^ n)), I.val < m → α I = 0 := by
  induction m with
  | zero =>
    constructor
    · intro _ I hI; omega
    · intro _; rfl
  | succ m ih =>
    simp only [extIsZeroAux, Bool.and_eq_true]
    constructor
    · rintro ⟨hm, hrest⟩ I hI
      by_cases hIm : I.val = m
      · have hlt : m < 2 ^ n := by have := I.isLt; omega
        rw [dif_pos hlt] at hm
        have hfin : I = ⟨m, hlt⟩ := Fin.ext hIm
        rw [hfin]; exact beq_iff_eq.mp hm
      · exact ih.mp hrest I (by omega)
    · intro hall
      refine ⟨?_, ih.mpr (fun I hI => hall I (by omega))⟩
      by_cases hlt : m < 2 ^ n
      · rw [dif_pos hlt]; exact beq_iff_eq.mpr (hall ⟨m, hlt⟩ (by dsimp; omega))
      · rw [dif_neg hlt]

private theorem extIsZero_iff {n : Nat} (α : Ext n) :
    extIsZero α = true ↔ α = extZero := by
  unfold extIsZero
  rw [extIsZeroAux_iff]
  constructor
  · intro h; funext I; exact h I I.isLt
  · intro h I _; rw [h]; rfl

private theorem findJoinAt_none_iff {n : Nat} (α β : Ext n) (r m : Nat) :
    findJoinAt α β r m = none ↔
      ∀ I : Fin (2 ^ n), I.val < m → popcount n I.val = r →
        wedge α (contractMask I β) = extZero := by
  induction m with
  | zero =>
    constructor
    · intro _ I hI; omega
    · intro _; rfl
  | succ m ih =>
    simp only [findJoinAt]
    cases hrec : findJoinAt α β r m with
    | some γ =>
      constructor
      · intro h; cases h
      · intro hall
        exfalso
        have hnone := ih.mpr (fun I hI hp => hall I (by omega) hp)
        rw [hnone] at hrec; cases hrec
    | none =>
      have hprev := ih.mp hrec
      constructor
      · intro h I hI hp
        by_cases hIm : I.val = m
        · have hlt : m < 2 ^ n := by have := I.isLt; omega
          have hfin : I = ⟨m, hlt⟩ := Fin.ext hIm
          subst hfin
          rw [dif_pos hlt, if_pos (beq_iff_eq.mpr hp)] at h
          cases hz : extIsZero (wedge α (contractMask ⟨m, hlt⟩ β))
          · rw [hz] at h; cases h
          · exact (extIsZero_iff _).mp hz
        · exact hprev I (by omega) hp
      · intro hall
        by_cases hlt : m < 2 ^ n
        · rw [dif_pos hlt]
          by_cases hp : popcount n m = r
          · rw [if_pos (beq_iff_eq.mpr hp)]
            have hz : extIsZero (wedge α (contractMask ⟨m, hlt⟩ β)) = true :=
              (extIsZero_iff _).mpr (hall ⟨m, hlt⟩ (by dsimp; omega) hp)
            rw [if_pos hz]
          · rw [if_neg (by intro h; exact hp (beq_iff_eq.mp h))]
        · rw [dif_neg hlt]

private theorem findJoinAt_some_spec {n : Nat} (α β : Ext n) (r m : Nat) {γ : Ext n}
    (h : findJoinAt α β r m = some γ) :
    ∃ I : Fin (2 ^ n), I.val < m ∧ popcount n I.val = r ∧
      γ = wedge α (contractMask I β) ∧ γ ≠ extZero := by
  induction m with
  | zero => cases h
  | succ m ih =>
    simp only [findJoinAt] at h
    cases hrec : findJoinAt α β r m with
    | some γ' =>
      rw [hrec] at h
      have hEq : γ' = γ := Option.some.inj h
      subst hEq
      obtain ⟨I, hI, hp, hγ, hnz⟩ := ih hrec
      exact ⟨I, by omega, hp, hγ, hnz⟩
    | none =>
      rw [hrec] at h
      by_cases hlt : m < 2 ^ n
      · rw [dif_pos hlt] at h
        by_cases hp : (popcount n m == r) = true
        · rw [if_pos hp] at h
          cases hz : extIsZero (wedge α (contractMask ⟨m, hlt⟩ β))
          · rw [hz] at h
            have hEq : wedge α (contractMask ⟨m, hlt⟩ β) = γ := Option.some.inj h
            refine ⟨⟨m, hlt⟩, by dsimp; omega, beq_iff_eq.mp hp, hEq.symm, ?_⟩
            intro h0
            rw [← hEq] at h0
            have ht := (extIsZero_iff _).mpr h0
            rw [ht] at hz; cases hz
          · rw [hz] at h; cases h
        · rw [if_neg hp] at h; cases h
      · rw [dif_neg hlt] at h; cases h

private theorem pluckerJoinFrom_eq {n : Nat} (α β : Ext n) :
    ∀ (fuel start r : Nat) (γ : Ext n),
      start ≤ r → r < start + fuel →
      (∀ m, start ≤ m → m < r → findJoinAt α β m (2 ^ n) = none) →
      findJoinAt α β r (2 ^ n) = some γ →
      pluckerJoinFrom α β start fuel = γ := by
  intro fuel
  induction fuel with
  | zero => intro start r γ _ hlt _ _; omega
  | succ fuel ih =>
    intro start r γ hle hlt hnone hsome
    simp only [pluckerJoinFrom]
    by_cases hsr : start = r
    · subst hsr; rw [hsome]
    · rw [hnone start (Nat.le_refl start) (by omega)]
      exact ih (start + 1) r γ (by omega) (by omega)
        (fun m hm1 hm2 => hnone m (by omega) hm2) hsome

/-! ### Core Plücker Join theorem -/

private theorem pluckerJoin_main {n k k' : Nat} {S S' : Subspace n} {α β : Ext n}
    (hα : Represents (k := k) α S) (hβ : Represents (k := k') β S') :
    ∃ r : Nat,
      (∃ us : Fin r → Vec n, IsBasis (subspaceInter S S') us) ∧
      (∀ m < r, ∀ I : Fin (2 ^ n), popcount n I.val = m →
        wedge α (contractMask I β) = extZero) ∧
      (∀ I : Fin (2 ^ n), popcount n I.val = r →
        wedge α (contractMask I β) = extZero ∨
        Represents (k := k + k' - r) (wedge α (contractMask I β)) (subspaceAdd S S')) ∧
      Represents (k := k + k' - r) (pluckerJoin α β) (subspaceAdd S S') ∧
      (r = 0 → pluckerJoin α β = wedge α β) := by
  obtain ⟨r, us, hus⟩ := exists_basis (subspaceInter S S')
  obtain ⟨a, vs, hS⟩ := extend_basis S (fun j => (hus.1 j).1) hus.2.1
  obtain ⟨b, ws, hS'⟩ := extend_basis S' (fun j => (hus.1 j).2) hus.2.1
  have ⟨vs0, _, _, hvs0, _⟩ := hα
  have ⟨ws0, _, _, hws0, _⟩ := hβ
  have hk_eq : r + a = k := basis_dim_eq hS hvs0
  have hk'_eq : r + b = k' := basis_dim_eq hS' hws0
  have hsum_dim : r + a + b = k + k' - r := by omega
  have hr_le_n : r ≤ n := linIndep_le_dim hus.2.1
  -- Rewrite α and β in terms of the adapted bases
  have hS_k : IsBasis S (appendVec us vs) := hS
  have hS'_k' : IsBasis S' (appendVec us ws) := hS'
  have hα' : Represents (k := r + a) α S := by rw [hk_eq]; exact hα
  have hβ' : Represents (k := r + b) β S' := by rw [hk'_eq]; exact hβ
  obtain ⟨c1, hc1, hα_eq⟩ := represents_of_any_basis hα' hS_k
  obtain ⟨c2, hc2, hβ_eq⟩ := represents_of_any_basis hβ' hS'_k'
  have hkill : ∀ j : Fin r, wedge α (extOfVec (us j)) = extZero := by
    intro j
    rw [hα_eq, wedge_smul_left]
    have hmem : us j = appendVec us vs ⟨j.val, by omega⟩ := by
      simp only [appendVec, dif_pos j.isLt]
    rw [hmem, wedge_wedgeFin_self_mem, extSmul_zero]
  have hadd_bas : IsBasis (subspaceAdd S S') (appendVec (appendVec us vs) ws) :=
    subspaceAdd_basis hus hS hS'
  have hbase_rep : Represents (k := r + a + b) (wedge α (wedgeFin ws)) (subspaceAdd S S') := by
    refine ⟨appendVec (appendVec us vs) ws, c1, hc1, hadd_bas, ?_⟩
    rw [hα_eq, wedge_smul_left, ← wedgeFin_append]
  have hbase_rep_k : Represents (k := k + k' - r) (wedge α (wedgeFin ws)) (subspaceAdd S S') := by
    rw [← hsum_dim]; exact hbase_rep
  have hbase_nz : wedge α (wedgeFin ws) ≠ extZero := by
    rw [hα_eq, wedge_smul_left, ← wedgeFin_append]
    intro h0
    apply wedgeFin_ne_zero_of_linIndep hadd_bas.2.1
    have h1 := congrArg (extSmul c1⁻¹) h0
    rw [extSmul_smul, Rat.inv_mul_cancel c1 hc1, extSmul_one, extSmul_zero] at h1
    exact h1
  have hlt_zero : ∀ m < r, ∀ I : Fin (2 ^ n), popcount n I.val = m →
      wedge α (contractMask I β) = extZero := by
    intro m hm I hpop
    rw [hβ_eq, wedgeFin_append, contractMask_smul, wedge_smul_right]
    rw [(wedge_contractMask_prefix m α us (wedgeFin ws) I hkill hpop).1 hm, extSmul_zero]
  have heq_formula : ∀ I : Fin (2 ^ n), popcount n I.val = r →
      wedge α (contractMask I β) = extSmul (c2 * wedgeFin us I) (wedge α (wedgeFin ws)) := by
    intro I hpop
    rw [hβ_eq, wedgeFin_append, contractMask_smul, wedge_smul_right]
    rw [(wedge_contractMask_prefix r α us (wedgeFin ws) I hkill hpop).2 rfl, extSmul_smul]
  have heq_case : ∀ I : Fin (2 ^ n), popcount n I.val = r →
      wedge α (contractMask I β) = extZero ∨
      Represents (k := k + k' - r) (wedge α (contractMask I β)) (subspaceAdd S S') := by
    intro I hpop
    rw [heq_formula I hpop]
    by_cases h0 : c2 * wedgeFin us I = 0
    · left; rw [h0, extSmul_zero_scalar]
    · right; exact represents_smul hbase_rep_k h0
  -- There exists at least one I with popcount n I = r and wedge α (contractMask I β) ≠ extZero
  have hex_nz : ∃ I : Fin (2 ^ n), popcount n I.val = r ∧ wedge α (contractMask I β) ≠ extZero := by
    have hus_nz : wedgeFin us ≠ extZero := wedgeFin_ne_zero_of_linIndep hus.2.1
    have hexI : ∃ I : Fin (2 ^ n), wedgeFin us I ≠ 0 := by
      by_cases h : ∀ I, wedgeFin us I = 0
      · exfalso; exact hus_nz (funext h)
      · exact Classical.not_forall.mp h
    obtain ⟨I, hI⟩ := hexI
    have hpop : popcount n I.val = r := by
      by_cases hp : popcount n I.val = r
      · exact hp
      · exfalso; exact hI (wedgeFin_homogeneous us I hp)
    refine ⟨I, hpop, ?_⟩
    rw [heq_formula I hpop]
    intro h0
    have hcoeff_nz : c2 * wedgeFin us I ≠ 0 := by
      intro hc
      have h1 : c2⁻¹ * (c2 * wedgeFin us I) = c2⁻¹ * 0 := congrArg (c2⁻¹ * ·) hc
      rw [← Rat.mul_assoc, Rat.inv_mul_cancel c2 hc2, Rat.one_mul, Rat.mul_zero] at h1
      exact hI h1
    apply hbase_nz
    have h1 := congrArg (extSmul (c2 * wedgeFin us I)⁻¹) h0
    rw [extSmul_smul, Rat.inv_mul_cancel _ hcoeff_nz, extSmul_one, extSmul_zero] at h1
    exact h1
  have hfind_some : ∃ γ, findJoinAt α β r (2 ^ n) = some γ := by
    cases hf : findJoinAt α β r (2 ^ n) with
    | some γ => exact ⟨γ, rfl⟩
    | none =>
      exfalso
      obtain ⟨I, hpop, hnz⟩ := hex_nz
      exact hnz ((findJoinAt_none_iff α β r (2 ^ n)).mp hf I I.isLt hpop)
  obtain ⟨γ, hγ⟩ := hfind_some
  have hjoin_eq : pluckerJoin α β = γ := by
    unfold pluckerJoin
    apply pluckerJoinFrom_eq α β (n + 1) 0 r γ (Nat.zero_le r) (by omega)
    · intro m _ hm
      exact (findJoinAt_none_iff α β m (2 ^ n)).mpr (fun I _ hp => hlt_zero m hm I hp)
    · exact hγ
  obtain ⟨Iγ, _, hpopγ, hγ_eq, hγ_nz⟩ := findJoinAt_some_spec α β r (2 ^ n) hγ
  have hjoin_rep : Represents (k := k + k' - r) (pluckerJoin α β) (subspaceAdd S S') := by
    rw [hjoin_eq, hγ_eq]
    rcases heq_case Iγ hpopγ with h0 | hrep
    · exfalso; exact hγ_nz (by rw [hγ_eq, h0])
    · exact hrep
  refine ⟨r, ⟨us, hus⟩, hlt_zero, heq_case, hjoin_rep, ?_⟩
  intro hr0
  subst hr0
  have hIγ0 : Iγ = ⟨0, two_pow_pos n⟩ := Fin.ext ((popcount_eq_zero_iff Iγ.isLt).mp hpopγ)
  rw [hjoin_eq, hγ_eq, hIγ0, contractMask_zero_left]

/-! ### Final theorem matching `OMA.S_mo_303291.main` -/

private theorem main_proved :
    ∀ (n k k' : Nat) (S S' : Subspace n) (α β : Ext n),
      Represents (k := k) α S →
      Represents (k := k') β S' →
      ∃ r : Nat,
        (∀ m < r, ∀ I : Fin (2 ^ n), popcount n I.val = m →
          wedge α (contractMask I β) = extZero) ∧
        (∀ I : Fin (2 ^ n), popcount n I.val = r →
          wedge α (contractMask I β) = extZero ∨
          Represents (k := k + k' - r) (wedge α (contractMask I β)) (subspaceAdd S S')) ∧
        Represents (k := k + k' - r) (pluckerJoin α β) (subspaceAdd S S') ∧
        Represents (k := r) (pluckerMeet α β) (subspaceInter S S') ∧
        (r = 0 → pluckerJoin α β = wedge α β) := by
  intro n k k' S S' α β hα hβ
  obtain ⟨r, ⟨us, hus⟩, hlt, heq, hjoin, hr0⟩ := pluckerJoin_main hα hβ
  -- Prove pluckerMeet α β represents S ∩ S' via Hodge duality
  have hstar_α : Represents (k := n - k) (hodgeStar α) (subspacePerp S) :=
    hodgeStar_represents hα
  have hstar_β : Represents (k := n - k') (hodgeStar β) (subspacePerp S') :=
    hodgeStar_represents hβ
  obtain ⟨r', _, _, _, hjoin_perp, _⟩ := pluckerJoin_main hstar_α hstar_β
  rw [← subspacePerp_inter S S'] at hjoin_perp
  have hmeet_raw : Represents (k := n - (n - k + (n - k') - r'))
      (pluckerMeet α β) (subspacePerp (subspacePerp (subspaceInter S S'))) :=
    hodgeStar_represents hjoin_perp
  rw [subspacePerp_perp (subspaceInter S S')] at hmeet_raw
  have ⟨ws_meet, _, _, hbas_meet, _⟩ := hmeet_raw
  have hdim_meet : n - (n - k + (n - k') - r') = r := basis_dim_eq hbas_meet hus
  have hmeet : Represents (k := r) (pluckerMeet α β) (subspaceInter S S') := by
    rw [← hdim_meet]; exact hmeet_raw
  exact ⟨r, hlt, heq, hjoin, hmeet, hr0⟩

end OMA.P_mo_303291

theorem OMA.solution : type_of% @OMA.S_mo_303291.main :=
  OMA.P_mo_303291.main_proved
