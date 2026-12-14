import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H2.R1.H2.R1.H2.R1.H1.R1
-- Credit: @dr-jun
-- H2 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   closes [(3,3,true),(7,1,true),(13,2,true)] 19 4 (10^21) →     closes [(3,3,true),(7,1,true),(13,1,false)] 17 4 (10^21)

/-! Proof of step R1.H1.R2.H3.R1.H2.R2.H4.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2. -/

open Finset Nat

section Helpers

def allList {α : Type} (xs : List α) (f : α → Bool) : Bool :=
  xs.foldl (fun acc x => acc && f x) true

lemma allList_foldl_aux {α : Type} (xs : List α) (f : α → Bool) (b : Bool) :
    xs.foldl (fun acc x => acc && f x) b = true → b = true ∧ ∀ x ∈ xs, f x = true := by
  induction xs generalizing b with
  | nil => intro h; exact ⟨h, by simp⟩
  | cons a rest ih =>
    intro h
    dsimp only [List.foldl_cons] at h
    obtain ⟨hb, hrest⟩ := ih (b && f a) h
    have hb1 : b = true := (Bool.and_eq_true _ _ |>.mp hb).1
    have hfa : f a = true := (Bool.and_eq_true _ _ |>.mp hb).2
    refine ⟨hb1, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hfa
    · exact hrest x hx'

lemma allList_sound {α : Type} {xs : List α} {f : α → Bool}
    (h : allList xs f = true) : ∀ x ∈ xs, f x = true :=
  (allList_foldl_aux xs f true h).2

def allRangeFuel (fuel lo hi : ℕ) (f : ℕ → Bool) : Bool :=
  if hi ≤ lo then true
  else if lo + 1 ≥ hi then f lo
  else
    match fuel with
    | 0 => false
    | fuel + 1 =>
      let mid := (lo + hi) / 2
      allRangeFuel fuel lo mid f && allRangeFuel fuel mid hi f

lemma allRangeFuel_sound : ∀ fuel lo hi f, allRangeFuel fuel lo hi f = true →
    ∀ x, lo ≤ x → x < hi → f x = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi f h x hx1 hx2
    dsimp only [allRangeFuel] at h
    have hlt : ¬ (hi ≤ lo) := by omega
    simp only [hlt, ite_false] at h
    by_cases h1 : lo + 1 ≥ hi
    · simp only [h1, ite_true] at h
      have hxeq : x = lo := by omega
      subst hxeq; exact h
    · simp only [h1, ite_false] at h
      cases h
  | succ fuel ih =>
    intro lo hi f h x hx1 hx2
    dsimp only [allRangeFuel] at h
    have hlt : ¬ (hi ≤ lo) := by omega
    simp only [hlt, ite_false] at h
    by_cases h1 : lo + 1 ≥ hi
    · simp only [h1, ite_true] at h
      have hxeq : x = lo := by omega
      subst hxeq; exact h
    · simp only [h1, ite_false, Bool.and_eq_true] at h
      set mid := (lo + hi) / 2
      by_cases hxmid : x < mid
      · exact ih lo mid f h.1 x hx1 hxmid
      · exact ih mid hi f h.2 x (by omega) hx2

def ppSigma (p e : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (e + 1), p ^ i

lemma ppSigma_zero (p : ℕ) : ppSigma p 0 = 1 := by simp [ppSigma]

lemma ppSigma_succ_top (p e : ℕ) : ppSigma p (e + 1) = ppSigma p e + p ^ (e + 1) := by
  simp [ppSigma, Finset.sum_range_succ]

lemma ppSigma_succ (p e : ℕ) : ppSigma p (e + 1) = 1 + p * ppSigma p e := by
  induction e with
  | zero => simp [ppSigma]; ring
  | succ e ih =>
    calc ppSigma p (e + 1 + 1)
        = ppSigma p (e + 1) + p ^ (e + 1 + 1) := ppSigma_succ_top p (e + 1)
      _ = (1 + p * ppSigma p e) + p ^ (e + 1 + 1) := by rw [ih]
      _ = 1 + p * (ppSigma p e + p ^ (e + 1)) := by rw [Nat.pow_succ']; ring
      _ = 1 + p * ppSigma p (e + 1) := by rw [ppSigma_succ_top]

lemma pow_le_ppSigma (p e : ℕ) : p ^ e ≤ ppSigma p e := by
  rw [ppSigma]
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self e))

lemma ppSigma_mul_pred_add_one {p e : ℕ} (hp : 1 ≤ p) :
    (p - 1) * ppSigma p e + 1 = p ^ (e + 1) := by
  induction e with
  | zero => simp [ppSigma]; omega
  | succ e ih =>
    rw [ppSigma_succ_top, mul_add]
    have h1 : (p - 1) + 1 = p := by omega
    have hpow : (p - 1) * p ^ (e + 1) + p ^ (e + 1) = p ^ (e + 1 + 1) := by
      calc (p - 1) * p ^ (e + 1) + p ^ (e + 1)
          = ((p - 1) + 1) * p ^ (e + 1) := by ring
        _ = p * p ^ (e + 1) := by rw [h1]
        _ = p ^ (e + 1 + 1) := by rw [← Nat.pow_succ']
    omega

lemma ppSigma_mul_pred_lt {p e : ℕ} (hp : 1 ≤ p) :
    (p - 1) * ppSigma p e < p * p ^ e := by
  have := ppSigma_mul_pred_add_one hp (e := e)
  rw [Nat.pow_succ'] at this
  omega

lemma ppSigma_mul_bound_lt {P0 p e : ℕ} (hP0 : 2 ≤ P0) (hle : P0 ≤ p) :
    (P0 - 1) * ppSigma p e < P0 * p ^ e := by
  have hp1 : 1 ≤ p := by omega
  have h1 : (p - 1) * ppSigma p e < p * p ^ e := ppSigma_mul_pred_lt hp1
  have hP1 : 1 ≤ P0 := by omega
  have h2 : (P0 - 1) * p ≤ P0 * (p - 1) := by
    zify [hP1, hp1, hle]
    nlinarith
  have h3 : (P0 - 1) * ppSigma p e * (p - 1) < (P0 * p ^ e) * (p - 1) := by
    calc (P0 - 1) * ppSigma p e * (p - 1)
        = (P0 - 1) * ((p - 1) * ppSigma p e) := by ring
      _ < (P0 - 1) * (p * p ^ e) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
      _ = ((P0 - 1) * p) * p ^ e := by ring
      _ ≤ (P0 * (p - 1)) * p ^ e := Nat.mul_le_mul_right _ h2
      _ = (P0 * p ^ e) * (p - 1) := by ring
  exact Nat.lt_of_mul_lt_mul_right h3

lemma ppSigma_div_pow_anti {x y e : ℕ} (hxy : x ≤ y) :
    ppSigma y e * x ^ e ≤ ppSigma x e * y ^ e := by
  simp only [ppSigma, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hie : i ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hsplit : x ^ e = x ^ i * x ^ (e - i) := by rw [← pow_add, Nat.add_sub_cancel' hie]
  have hsplitY : y ^ e = y ^ i * y ^ (e - i) := by rw [← pow_add, Nat.add_sub_cancel' hie]
  rw [hsplit, hsplitY]
  have hpow : x ^ (e - i) ≤ y ^ (e - i) := Nat.pow_le_pow_left hxy (e - i)
  calc y ^ i * (x ^ i * x ^ (e - i))
      = (x ^ i * y ^ i) * x ^ (e - i) := by ring
    _ ≤ (x ^ i * y ^ i) * y ^ (e - i) := Nat.mul_le_mul_left _ hpow
    _ = x ^ i * (y ^ i * y ^ (e - i)) := by ring

lemma ppSigma_ge_one_add_inv {p e : ℕ} (he : 1 ≤ e) :
    (p + 1) * p ^ (e - 1) ≤ ppSigma p e := by
  cases e with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel]
    have hsub : ({k, k + 1} : Finset ℕ) ⊆ Finset.range (k + 2) := by
      intro i hi; rcases Finset.mem_insert.mp hi with rfl | hi
      · simp
      · simp_all
    have hne : k ≠ k + 1 := by omega
    calc (p + 1) * p ^ k = p ^ k + p ^ (k + 1) := by rw [Nat.pow_succ]; ring
      _ = ∑ i ∈ ({k, k + 1} : Finset ℕ), p ^ i := (Finset.sum_pair hne).symm
      _ ≤ ppSigma p (k + 1) := Finset.sum_le_sum_of_subset hsub

lemma ppSigma_ge_three_terms {p e : ℕ} (he : 2 ≤ e) :
    (p ^ 2 + p + 1) * p ^ (e - 2) ≤ ppSigma p e := by
  rcases Nat.exists_eq_add_of_le' he with ⟨k, rfl⟩
  simp only [Nat.add_sub_cancel_right]
  have hsub : ({k, k + 1, k + 2} : Finset ℕ) ⊆ Finset.range (k + 2 + 1) := by
    intro i hi; rcases Finset.mem_insert.mp hi with rfl | hi
    · simp
    · rcases Finset.mem_insert.mp hi with rfl | hi <;> simp_all
  have hsum : ∑ i ∈ ({k, k + 1, k + 2} : Finset ℕ), p ^ i = p ^ k + p ^ (k + 1) + p ^ (k + 2) := by
    rw [Finset.sum_insert (by simp), Finset.sum_pair (by omega)]; ring
  calc (p ^ 2 + p + 1) * p ^ k = p ^ k + p ^ (k + 1) + p ^ (k + 2) := by
        rw [Nat.pow_add, Nat.pow_add]; simp [pow_one, pow_two]; ring
    _ = ∑ i ∈ ({k, k + 1, k + 2} : Finset ℕ), p ^ i := hsum.symm
    _ ≤ ppSigma p (k + 2) := Finset.sum_le_sum_of_subset hsub

lemma ppSigma_sub_one_anti {x y e : ℕ} (hxy : x ≤ y) :
    (ppSigma y e - 1) * x ^ e ≤ (ppSigma x e - 1) * y ^ e := by
  have hx' : ppSigma x e - 1 = ∑ i ∈ Finset.Ico 1 (e + 1), x ^ i := by
    have hsplit : Finset.range (e + 1) = insert 0 (Finset.Ico 1 (e + 1)) := by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have hzero : 0 ∉ Finset.Ico 1 (e + 1) := by simp
    rw [ppSigma, hsplit, Finset.sum_insert hzero, pow_zero]
    omega
  have hy' : ppSigma y e - 1 = ∑ i ∈ Finset.Ico 1 (e + 1), y ^ i := by
    have hsplit : Finset.range (e + 1) = insert 0 (Finset.Ico 1 (e + 1)) := by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have hzero : 0 ∉ Finset.Ico 1 (e + 1) := by simp
    rw [ppSigma, hsplit, Finset.sum_insert hzero, pow_zero]
    omega
  rw [hx', hy', Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hie : i ≤ e := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hi).2
  have hsX : x ^ e = x ^ i * x ^ (e - i) := by rw [← pow_add, Nat.add_sub_cancel' hie]
  have hsY : y ^ e = y ^ i * y ^ (e - i) := by rw [← pow_add, Nat.add_sub_cancel' hie]
  rw [hsX, hsY]
  have hpow : x ^ (e - i) ≤ y ^ (e - i) := Nat.pow_le_pow_left hxy (e - i)
  calc y ^ i * (x ^ i * x ^ (e - i))
      = (x ^ i * y ^ i) * x ^ (e - i) := by ring
    _ ≤ (x ^ i * y ^ i) * y ^ (e - i) := Nat.mul_le_mul_left _ hpow
    _ = x ^ i * (y ^ i * y ^ (e - i)) := by ring

lemma sum_image_mul {P : Finset ℕ} {p : ℕ} (hp : 1 ≤ p) :
    ∑ d ∈ P.image (p * ·), d = p * ∑ d ∈ P, d := by
  rw [Finset.sum_image (fun _ _ _ _ h => Nat.mul_left_cancel hp h)]
  calc ∑ x ∈ P, (p * ·) x = ∑ x ∈ P, p * x := by rfl
    _ = p * ∑ x ∈ P, x := (Finset.mul_sum P (fun x => x) p).symm

def badLow : Finset ℕ := {2, 5, 6, 15, 18}

lemma not_mem_badLow_of_ge {x : ℕ} (hx : 19 ≤ x) : x ∉ badLow := by
  simp only [badLow, Finset.mem_insert, Finset.mem_singleton]; omega

def GoodP (P : Finset ℕ) (U : ℕ) : Prop :=
  100 ≤ U ∧ (∑ d ∈ P, d = U) ∧
    ∀ x ≤ U, x ∉ badLow → U - x ∉ badLow → ∃ T ⊆ P, ∑ d ∈ T, d = x

def fastPow2Go : ℕ → ℕ → ℕ
  | 0, _ => 1
  | fuel + 1, k =>
    if k == 0 then 1
    else
      let h := fastPow2Go fuel (k / 2)
      if k % 2 == 0 then h * h else 2 * h * h

def fastPow2 (k : ℕ) : ℕ := fastPow2Go 16 k

lemma fastPow2Go_eq : ∀ fuel k, k < 2 ^ fuel → fastPow2Go fuel k = 2 ^ k := by
  intro fuel
  induction fuel with
  | zero =>
    intro k hk
    have : k = 0 := by omega
    subst this; rfl
  | succ fuel ih =>
    intro k hk
    dsimp only [fastPow2Go]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hne : (k == 0) = false := beq_false_of_ne hk0
      simp only [hne, Bool.false_eq_true, ite_false]
      have hhalf : k / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ']
        omega
      rw [ih (k / 2) hhalf]
      by_cases heven : k % 2 = 0
      · have hmod : (k % 2 == 0) = true := beq_iff_eq.mpr heven
        simp only [hmod, ite_true]
        have hkdiv : k = k / 2 + k / 2 := by omega
        calc 2 ^ (k / 2) * 2 ^ (k / 2) = 2 ^ (k / 2 + k / 2) := (pow_add 2 _ _).symm
          _ = 2 ^ k := by rw [← hkdiv]
      · have hmod : (k % 2 == 0) = false := beq_false_of_ne heven
        simp only [hmod, Bool.false_eq_true, ite_false]
        have hkdiv : k = 1 + k / 2 + k / 2 := by omega
        calc 2 * 2 ^ (k / 2) * 2 ^ (k / 2) = 2 ^ 1 * (2 ^ (k / 2) * 2 ^ (k / 2)) := by ring
          _ = 2 ^ (1 + k / 2 + k / 2) := by rw [← pow_add, ← pow_add, add_assoc]
          _ = 2 ^ k := by rw [← hkdiv]

lemma fastPow2_eq {k : ℕ} (hk : k < 65536) : fastPow2 k = 2 ^ k :=
  fastPow2Go_eq 16 k (by omega)

lemma reach_step_bit (m d x : ℕ) (hd : d < 65536) :
    (m ||| (m * fastPow2 d)).testBit x = (m.testBit x || (decide (d ≤ x) && m.testBit (x - d))) := by
  rw [fastPow2_eq hd, ← Nat.shiftLeft_eq, Nat.testBit_lor, Nat.testBit_shiftLeft]

def foldReachR : List ℕ → ℕ
  | [] => 1
  | d :: ds => let m := foldReachR ds; m ||| (m * fastPow2 d)

lemma foldReachR_sound : ∀ ds : List ℕ, ds.Nodup → (∀ d ∈ ds, d < 65536) →
    ∀ x, (foldReachR ds).testBit x = true → ∃ T ⊆ ds.toFinset, ∑ a ∈ T, a = x := by
  intro ds
  induction ds with
  | nil =>
    intro _ _ x hx
    have hx0 : x = 0 := by
      by_contra hne
      have : (1 : ℕ).testBit x = false := by
        rw [← Nat.pow_zero 2, Nat.testBit_two_pow]
        simp [Ne.symm hne]
      simp [foldReachR, this] at hx
    exact ⟨∅, Subset.rfl, by simp [hx0]⟩
  | cons d rest ih =>
    intro hnd hlt x hx
    rw [List.nodup_cons] at hnd
    have hd65 : d < 65536 := hlt d (by simp)
    have hrest65 : ∀ a ∈ rest, a < 65536 := fun a ha => hlt a (by simp [ha])
    dsimp only [foldReachR] at hx
    rw [reach_step_bit _ _ _ hd65] at hx
    rcases Bool.or_eq_true _ _ |>.mp hx with hm | hshift
    · obtain ⟨T, hT, hsum⟩ := ih hnd.2 hrest65 x hm
      exact ⟨T, hT.trans (by simp), hsum⟩
    · have hle : d ≤ x := by
        by_contra hnot
        simp [hnot] at hshift
      have hm : (foldReachR rest).testBit (x - d) = true := by
        simpa [hle] using hshift
      obtain ⟨T, hT, hsum⟩ := ih hnd.2 hrest65 (x - d) hm
      have hdT : d ∉ T := fun hd => hnd.1 (List.mem_toFinset.mp (hT hd))
      refine ⟨insert d T, ?_, ?_⟩
      · intro z hz
        rcases mem_insert.mp hz with rfl | hzT
        · simp
        · exact List.mem_toFinset.mpr (List.mem_cons_of_mem d (List.mem_toFinset.mp (hT hzT)))
      · rw [sum_insert hdT, hsum]
        omega

lemma onesMask_testBit (n k : ℕ) (hn : n < 65536) (hk : k < n) :
    ((fastPow2 n) - 1).testBit k = true := by
  rw [fastPow2_eq hn]
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    rw [Nat.pow_succ'] at *
    have h2 : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by omega)
    have hsplit : 2 * 2 ^ n - 1 = 2 * (2 ^ n - 1) + 1 := by omega
    rw [hsplit]
    cases k with
    | zero => simp [Nat.testBit_zero]
    | succ k' =>
      rw [Nat.testBit_succ]
      have hdiv : (2 * (2 ^ n - 1) + 1) / 2 = 2 ^ n - 1 := by omega
      rw [hdiv]
      exact ih k' (by omega) (by omega)

def listS : List ℕ := [1, 3, 7, 9, 13, 21, 27, 39, 63, 91, 117]
def listB1 : List ℕ := [1, 3, 7, 9, 13, 21, 27, 39, 63, 91, 117, 189, 273, 351, 819]
def list189 : List ℕ := [1, 3, 7, 9, 21, 27, 63, 189]
def maskS : ℕ := foldReachR listS
def mask189 : ℕ := foldReachR list189

def badSMask : ℕ :=
  fastPow2 2 ||| fastPow2 5 ||| fastPow2 6 ||| fastPow2 15 ||| fastPow2 18 |||
  fastPow2 373 ||| fastPow2 376 ||| fastPow2 385 ||| fastPow2 386 ||| fastPow2 389

lemma maskS_xor_eq : maskS = ((fastPow2 392) - 1) ^^^ badSMask := by decide
lemma listS_nodup : listS.Nodup := by decide
lemma list189_nodup : list189.Nodup := by decide
lemma listB1_all_mem_bool : (listB1.all fun d => 0 < d && d < 2457 && 2457 % d == 0) = true := by decide
lemma list189_all_mem_bool : (list189.all fun d => 0 < d && 189 % d == 0) = true := by decide
lemma sum_listS : (∑ d ∈ listS.toFinset, d) = 391 := by decide
lemma sum_listB1 : (∑ d ∈ listB1.toFinset, d) = 2023 := by decide
lemma sum_list189 : (∑ d ∈ list189.toFinset, d) = 320 := by decide

lemma listB1_all_mem : ∀ d ∈ listB1, d ∈ (2457 : ℕ).properDivisors := by
  intro d hd
  have h := (List.all_eq_true.mp listB1_all_mem_bool) d hd
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h.2, h.1.2⟩

lemma list189_all_mem : ∀ d ∈ list189, d ∈ (189 : ℕ).divisors := by
  intro d hd
  have h := (List.all_eq_true.mp list189_all_mem_bool) d hd
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero h.2, by omega⟩

lemma testBit_fastPow2 (a x : ℕ) (ha : a < 65536) :
    (fastPow2 a).testBit x = decide (a = x) := by
  rw [fastPow2_eq ha, Nat.testBit_two_pow]

lemma badSMask_false (x : ℕ)
    (h1 : x ∉ badLow) (h2 : 391 - x ∉ badLow) :
    badSMask.testBit x = false := by
  simp only [badLow, Finset.mem_insert, Finset.mem_singleton, not_or] at h1 h2
  simp only [badSMask, Nat.testBit_lor]
  rw [testBit_fastPow2 2 x (by omega), testBit_fastPow2 5 x (by omega),
      testBit_fastPow2 6 x (by omega), testBit_fastPow2 15 x (by omega),
      testBit_fastPow2 18 x (by omega), testBit_fastPow2 373 x (by omega),
      testBit_fastPow2 376 x (by omega), testBit_fastPow2 385 x (by omega),
      testBit_fastPow2 386 x (by omega), testBit_fastPow2 389 x (by omega)]
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> omega

lemma goodP_S : GoodP listS.toFinset 391 := by
  refine ⟨by omega, sum_listS, ?_⟩
  intro x hx h1 h2
  have hbit : maskS.testBit x = true := by
    rw [maskS_xor_eq, Nat.testBit_xor]
    rw [onesMask_testBit 392 x (by omega) (by omega), badSMask_false x h1 h2]
    rfl
  have hlt : ∀ d ∈ listS, d < 65536 := fun d hd => by fin_cases hd <;> omega
  exact foldReachR_sound listS listS_nodup hlt x hbit

lemma goodP_insert {P : Finset ℕ} {U v : ℕ} (hP : GoodP P U) (hv : v ∉ P)
    (hv19 : 19 ≤ v) (hvU : v + 37 ≤ U) : GoodP (insert v P) (U + v) := by
  have hU100 := hP.1
  have hSum : ∑ d ∈ insert v P, d = U + v := by
    rw [Finset.sum_insert hv, hP.2.1]; omega
  refine ⟨by omega, hSum, ?_⟩
  intro x hx hx1 hx2
  by_cases hxLow : x ≤ U - 19
  · have hUx : U - x ∉ badLow := not_mem_badLow_of_ge (by omega)
    obtain ⟨T, hT, hTsum⟩ := hP.2.2 x (by omega) hx1 hUx
    exact ⟨T, hT.trans (Finset.subset_insert v P), hTsum⟩
  · by_cases hxMid : x ≤ U + v - 19
    · set a := x - v
      have ha19 : 19 ≤ a := by omega
      have haU : a ≤ U - 19 := by omega
      have haNot : a ∉ badLow := not_mem_badLow_of_ge ha19
      have hUaNot : U - a ∉ badLow := not_mem_badLow_of_ge (by omega)
      obtain ⟨T, hT, hTsum⟩ := hP.2.2 a (by omega) haNot hUaNot
      have hvT : v ∉ T := fun h => hv (hT h)
      refine ⟨insert v T, Finset.insert_subset_insert v hT, ?_⟩
      rw [Finset.sum_insert hvT, hTsum]; omega
    · set a := x - v
      have ha19 : 19 ≤ a := by omega
      have haU : a ≤ U := by omega
      have haNot : a ∉ badLow := not_mem_badLow_of_ge ha19
      have hUaNot : U - a ∉ badLow := by
        have : U - a = (U + v) - x := by omega
        rw [this]; exact hx2
      obtain ⟨T, hT, hTsum⟩ := hP.2.2 a haU haNot hUaNot
      have hvT : v ∉ T := fun h => hv (hT h)
      refine ⟨insert v T, Finset.insert_subset_insert v hT, ?_⟩
      rw [Finset.sum_insert hvT, hTsum]; omega

lemma sigma_189 : (∑ d ∈ (189 : ℕ).divisors, d) = 320 := by
  have h27 : Nat.Coprime (3 ^ 3) 7 := by decide
  have hs27 : (∑ d ∈ (3 ^ 3 : ℕ).divisors, d) = 40 := by
    rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 3)]; decide
  have hs7 : (∑ d ∈ (7 : ℕ).divisors, d) = 8 := by
    rw [(by decide : Nat.Prime 7).divisors]; decide
  rw [show (189 : ℕ) = 3 ^ 3 * 7 by norm_num, ← ArithmeticFunction.sigma_one_apply,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h27,
      ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply, hs27, hs7]
  norm_num

lemma sigma_2457 : (∑ d ∈ (2457 : ℕ).divisors, d) = 4480 := by
  have hcop : Nat.Coprime 189 13 := by decide
  have h189 : (∑ d ∈ (189 : ℕ).divisors, d) = 320 := sigma_189
  have hs13 : (∑ d ∈ (13 : ℕ).divisors, d) = 14 := by
    rw [(by decide : Nat.Prime 13).divisors]; decide
  rw [show (2457 : ℕ) = 189 * 13 by norm_num, ← ArithmeticFunction.sigma_one_apply,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
      ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply, h189, hs13]
  norm_num

lemma divs2457_eq : listB1.toFinset = (2457 : ℕ).properDivisors := by
  refine Nat.eq_properDivisors_of_subset_of_sum_eq_sum ?_ ?_
  · intro d hd
    exact listB1_all_mem d (List.mem_toFinset.mp hd)
  · have htot : (∑ d ∈ (2457 : ℕ).properDivisors, d) + 2457 = 4480 := by
      rw [← Nat.sum_divisors_eq_sum_properDivisors_add_self, sigma_2457]
    rw [sum_listB1]; omega

lemma listB1_eq_inserts :
    insert 819 (insert 351 (insert 273 (insert 189 listS.toFinset))) = (2457 : ℕ).properDivisors := by
  rw [← divs2457_eq]
  ext x
  simp [listB1, listS]
  tauto

lemma goodP_B1 : GoodP ((2457 : ℕ).properDivisors) 2023 := by
  have h1 := goodP_insert goodP_S (by decide : 189 ∉ listS.toFinset) (by omega) (by omega)
  have h2 := goodP_insert h1 (by decide : 273 ∉ insert 189 listS.toFinset) (by omega) (by omega)
  have h3 := goodP_insert h2 (by decide : 351 ∉ insert 273 (insert 189 listS.toFinset)) (by omega) (by omega)
  have h4 := goodP_insert h3 (by decide : 819 ∉ insert 351 (insert 273 (insert 189 listS.toFinset))) (by omega) (by omega)
  rw [listB1_eq_inserts] at h4
  simpa using h4

def small189At (x : ℕ) : Bool :=
  x == 2 || x == 5 || x == 6 || x == 15 || x == 18 ||
    (List.range 45).any fun b =>
      b != 2 && b != 5 && b != 6 && b != 15 && b != 18 &&
        13 * b ≤ x && mask189.testBit (x - 13 * b)

lemma small189_ok : allRangeFuel 11 0 581 small189At = true := by decide

def res13Check : Bool :=
  (List.range 13).all fun r =>
    (List.range 41).any fun a =>
      mask189.testBit a && (a % 13 == r)

lemma res13_ok : res13Check = true := by decide

lemma not_thirteen_dvd_list189 {d : ℕ} (hd : d ∈ list189) : ¬ 13 ∣ d := by
  fin_cases hd <;> decide

lemma disjoint_189_image13 (Q : Finset ℕ) :
    Disjoint list189.toFinset (Q.image (13 * ·)) := by
  rw [Finset.disjoint_left]
  intro d hd1 hd2
  rcases Finset.mem_image.mp hd2 with ⟨y, _, rfl⟩
  exact not_thirteen_dvd_list189 (List.mem_toFinset.mp hd1) ⟨y, rfl⟩

lemma goodP_step13 {P : Finset ℕ} {U : ℕ} (hP : GoodP P U) :
    GoodP (list189.toFinset ∪ P.image (13 * ·)) (320 + 13 * U) := by
  have hU100 := hP.1
  have hDisj := disjoint_189_image13 P
  have hSum : ∑ d ∈ list189.toFinset ∪ P.image (13 * ·), d = 320 + 13 * U := by
    rw [Finset.sum_union hDisj, sum_list189, sum_image_mul (by omega), hP.2.1]
  refine ⟨by omega, hSum, ?_⟩
  have hlt189 : ∀ d ∈ list189, d < 65536 := fun d hd => by
    have := list189_all_mem d hd
    have hle := Nat.divisor_le this
    omega
  have hSmall : ∀ x ≤ 580, x ∉ badLow →
      ∃ T ⊆ list189.toFinset ∪ P.image (13 * ·), ∑ d ∈ T, d = x := by
    intro x hx hxb
    have hHx := allRangeFuel_sound 11 0 581 small189At small189_ok x (by omega) (by omega)
    dsimp only [small189At] at hHx
    simp only [Bool.or_eq_true, beq_iff_eq] at hHx
    have hnot : ¬ (x = 2 ∨ x = 5 ∨ x = 6 ∨ x = 15 ∨ x = 18) := by
      simpa [badLow, Finset.mem_insert, Finset.mem_singleton] using hxb
    have hAny : ((List.range 45).any fun b =>
        b != 2 && b != 5 && b != 6 && b != 15 && b != 18 &&
          13 * b ≤ x && mask189.testBit (x - 13 * b)) = true := by
      rcases hHx with hbad | hok
      · exfalso
        rcases hbad with (((rfl | rfl) | rfl) | rfl) | rfl <;> exact hnot (by omega)
      · exact hok
    rw [List.any_eq_true] at hAny
    rcases hAny with ⟨b, hbRng, hbProp⟩
    rw [List.mem_range] at hbRng
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hbProp
    rcases hbProp with ⟨⟨⟨⟨⟨⟨hb2, hb5⟩, hb6⟩, hb15⟩, hb18⟩, h13b⟩, hbit⟩
    have hbNot : b ∉ badLow := by
      simp only [badLow, Finset.mem_insert, Finset.mem_singleton]; omega
    have hUbNot : U - b ∉ badLow := not_mem_badLow_of_ge (by omega)
    obtain ⟨Tb, hTbP, hTbsum⟩ := hP.2.2 b (by omega) hbNot hUbNot
    obtain ⟨Ta, hTa189, hTasum⟩ := foldReachR_sound list189 list189_nodup hlt189 (x - 13 * b) hbit
    refine ⟨Ta ∪ Tb.image (13 * ·), Finset.union_subset (hTa189.trans Finset.subset_union_left)
      ((Finset.image_subset_image hTbP).trans Finset.subset_union_right), ?_⟩
    rw [Finset.sum_union (Finset.disjoint_of_subset_left hTa189
      (Finset.disjoint_of_subset_right (Finset.image_subset_image hTbP) hDisj))]
    rw [hTasum, sum_image_mul (by omega), hTbsum]
    omega
  intro x hx hx1 hx2
  by_cases hxSmall : x ≤ 580
  · exact hSmall x hxSmall hx1
  · by_cases hxMid : x ≤ 13 * U - 247
    · have hRes := res13_ok
      simp only [res13Check, List.all_eq_true, List.mem_range] at hRes
      have hr := hRes (x % 13) (Nat.mod_lt x (by omega))
      rw [List.any_eq_true] at hr
      rcases hr with ⟨a, haRng, haProp⟩
      rw [List.mem_range] at haRng
      simp only [Bool.and_eq_true, beq_iff_eq] at haProp
      rcases haProp with ⟨hbit, hmod⟩
      set b := (x - a) / 13
      have hdvd : 13 ∣ x - a := by omega
      have hxb : x - a = 13 * b := (Nat.mul_div_cancel' hdvd).symm
      have hbLo : 19 ≤ b := by omega
      have hbHi : b ≤ U - 19 := by omega
      have hbNot : b ∉ badLow := not_mem_badLow_of_ge hbLo
      have hUbNot : U - b ∉ badLow := not_mem_badLow_of_ge (by omega)
      obtain ⟨Tb, hTbP, hTbsum⟩ := hP.2.2 b (by omega) hbNot hUbNot
      obtain ⟨Ta, hTa189, hTasum⟩ := foldReachR_sound list189 list189_nodup hlt189 a hbit
      refine ⟨Ta ∪ Tb.image (13 * ·), Finset.union_subset (hTa189.trans Finset.subset_union_left)
        ((Finset.image_subset_image hTbP).trans Finset.subset_union_right), ?_⟩
      rw [Finset.sum_union (Finset.disjoint_of_subset_left hTa189
        (Finset.disjoint_of_subset_right (Finset.image_subset_image hTbP) hDisj))]
      rw [hTasum, sum_image_mul (by omega), hTbsum]
      omega
    · set y := (320 + 13 * U) - x
      have hyLe : y ≤ 580 := by omega
      obtain ⟨Ty, hTy, hTysum⟩ := hSmall y hyLe hx2
      refine ⟨(list189.toFinset ∪ P.image (13 * ·)) \ Ty, Finset.sdiff_subset, ?_⟩
      have hsum_sdiff := Finset.sum_sdiff (f := fun d : ℕ => d) hTy
      rw [hTysum, hSum] at hsum_sdiff
      omega

lemma goodP_gap2 {Q : Finset ℕ} {S : ℕ} (hQ : GoodP Q S) (y : ℕ) (hy2 : 2 ≤ y) (hyS : y ≤ S) :
    ∃ b, b ≤ y ∧ y ≤ b + 2 ∧ ∃ T ⊆ Q, ∑ d ∈ T, d = b := by
  have h100 := hQ.1
  by_cases hy18 : y ≤ 18
  · let b := if y = 6 then 4 else if y = 2 ∨ y = 5 ∨ y = 15 ∨ y = 18 then y - 1 else y
    have hbNot : b ∉ badLow := by
      simp only [b, badLow, Finset.mem_insert, Finset.mem_singleton]
      split_ifs <;> omega
    have hSbNot : S - b ∉ badLow := by
      simp only [b, badLow, Finset.mem_insert, Finset.mem_singleton]
      split_ifs <;> omega
    obtain ⟨T, hTQ, hsum⟩ := hQ.2.2 b (by dsimp [b]; split_ifs <;> omega) hbNot hSbNot
    exact ⟨b, by dsimp [b]; split_ifs <;> omega, by dsimp [b]; split_ifs <;> omega, T, hTQ, hsum⟩
  · by_cases hyMid : y ≤ S - 19
    · have hyNot : y ∉ badLow := not_mem_badLow_of_ge (by omega)
      have hSyNot : S - y ∉ badLow := not_mem_badLow_of_ge (by omega)
      obtain ⟨T, hTQ, hsum⟩ := hQ.2.2 y hyS hyNot hSyNot
      exact ⟨y, le_rfl, by omega, T, hTQ, hsum⟩
    · let k := S - y
      let b := if k = 5 then y - 2 else if k = 2 ∨ k = 6 ∨ k = 15 ∨ k = 18 then y - 1 else y
      have hbNot : b ∉ badLow := not_mem_badLow_of_ge (by dsimp [b, k]; split_ifs <;> omega)
      have hSbNot : S - b ∉ badLow := by
        simp only [b, k, badLow, Finset.mem_insert, Finset.mem_singleton]
        split_ifs <;> omega
      obtain ⟨T, hTQ, hsum⟩ := hQ.2.2 b (by dsimp [b, k]; split_ifs <;> omega) hbNot hSbNot
      exact ⟨b, by dsimp [b, k]; split_ifs <;> omega, by dsimp [b, k]; split_ifs <;> omega, T, hTQ, hsum⟩

lemma goodP_mul_prime {P Q : Finset ℕ} {U S p : ℕ}
    (hP : GoodP P U) (hQ : GoodP Q S) (hDisj : Disjoint P (Q.image (p * ·)))
    (hp1 : 1 ≤ p) (hpU : 3 * p + 38 ≤ U) :
    GoodP (P ∪ Q.image (p * ·)) (U + p * S) := by
  have hU100 := hP.1
  have hS100 := hQ.1
  have hSum : ∑ d ∈ P ∪ Q.image (p * ·), d = U + p * S := by
    rw [Finset.sum_union hDisj, hP.2.1, sum_image_mul hp1, hQ.2.1]
  refine ⟨by omega, hSum, ?_⟩
  intro x hx hx1 hx2
  by_cases hxLow : x ≤ U - 19
  · have hxU : x ≤ U := by omega
    have hUxNot : U - x ∉ badLow := not_mem_badLow_of_ge (by omega)
    obtain ⟨Ta, hTa, hTasum⟩ := hP.2.2 x hxU hx1 hUxNot
    exact ⟨Ta, hTa.trans Finset.subset_union_left, hTasum⟩
  · by_cases hxMid : x ≤ p * S + 18
    · have hx19 : 19 ≤ x := by omega
      set y := (x - 19) / p
      have hyS : y < S := by
        rw [Nat.div_lt_iff_lt_mul hp1, Nat.mul_comm S p]
        omega
      have hpy_le : p * y ≤ x - 19 := Nat.mul_div_le (x - 19) p
      have hpy_lt : x - 19 < p * (y + 1) := by
        have := Nat.lt_mul_div_succ (x - 19) hp1
        simpa [y, Nat.mul_comm] using this
      obtain ⟨b, hb_le, hy_le_b2, Tb, hTbQ, hTbsum⟩ :
          ∃ b, b ≤ y ∧ y ≤ b + 2 ∧ ∃ Tb ⊆ Q, ∑ d ∈ Tb, d = b := by
        by_cases hy2 : 2 ≤ y
        · exact goodP_gap2 hQ y hy2 hyS.le
        · have hbNot : y ∉ badLow := by
            simp only [badLow, Finset.mem_insert, Finset.mem_singleton]; omega
          have hSbNot : S - y ∉ badLow := not_mem_badLow_of_ge (by omega)
          obtain ⟨Tb, hTb, hsum⟩ := hQ.2.2 y hyS.le hbNot hSbNot
          exact ⟨y, le_rfl, by omega, Tb, hTb, hsum⟩
      set a := x - p * b
      have hpb_le : p * b ≤ p * y := Nat.mul_le_mul_left p hb_le
      have ha19 : 19 ≤ a := by omega
      have ha_upper : a ≤ U - 19 := by
        have h1 : p * (y + 1) ≤ p * (b + 3) := Nat.mul_le_mul_left p (by omega)
        have h2 : p * (b + 3) = p * b + 3 * p := by ring
        omega
      have haNot : a ∉ badLow := not_mem_badLow_of_ge ha19
      have hUaNot : U - a ∉ badLow := not_mem_badLow_of_ge (by omega)
      obtain ⟨Ta, hTaP, hTasum⟩ := hP.2.2 a (by omega) haNot hUaNot
      refine ⟨Ta ∪ Tb.image (p * ·), Finset.union_subset (hTaP.trans Finset.subset_union_left)
        ((Finset.image_subset_image hTbQ).trans Finset.subset_union_right), ?_⟩
      rw [Finset.sum_union (Finset.disjoint_of_subset_left hTaP
        (Finset.disjoint_of_subset_right (Finset.image_subset_image hTbQ) hDisj))]
      rw [hTasum, sum_image_mul hp1, hTbsum]
      omega
    · have hxS : p * S + 19 ≤ x := by omega
      set a := x - p * S
      have ha19 : 19 ≤ a := by omega
      have haU : a ≤ U := by omega
      have haNot : a ∉ badLow := not_mem_badLow_of_ge ha19
      have hUaNot : U - a ∉ badLow := by
        have : U - a = (U + p * S) - x := by omega
        rw [this]; exact hx2
      obtain ⟨Ta, hTaP, hTasum⟩ := hP.2.2 a haU haNot hUaNot
      have hS0 : S ∉ badLow := not_mem_badLow_of_ge (by omega)
      have hSS : S - S ∉ badLow := by simp [badLow]
      obtain ⟨Tb, hTbQ, hTbsum⟩ := hQ.2.2 S le_rfl hS0 hSS
      refine ⟨Ta ∪ Tb.image (p * ·), Finset.union_subset (hTaP.trans Finset.subset_union_left)
        ((Finset.image_subset_image hTbQ).trans Finset.subset_union_right), ?_⟩
      rw [Finset.sum_union (Finset.disjoint_of_subset_left hTaP
        (Finset.disjoint_of_subset_right (Finset.image_subset_image hTbQ) hDisj))]
      rw [hTasum, sum_image_mul hp1, hTbsum]
      omega

def layer13 : ℕ → Finset ℕ
  | 0 => (2457 : ℕ).properDivisors
  | k + 1 => list189.toFinset ∪ (layer13 k).image (13 * ·)

lemma layer13_dvd_lt : ∀ k d, d ∈ layer13 k →
    d ∣ 189 * 13 ^ (k + 1) ∧ d < 189 * 13 ^ (k + 1) := by
  intro k
  induction k with
  | zero =>
    intro d hd
    have hmem : d ∈ (2457 : ℕ).properDivisors := by simpa [layer13] using hd
    simpa [Nat.pow_one] using Nat.mem_properDivisors.mp hmem
  | succ k ih =>
    intro d hd
    rw [layer13, Finset.mem_union] at hd
    rcases hd with hd189 | hdIm
    · have hmem := list189_all_mem d (List.mem_toFinset.mp hd189)
      have hdvd : d ∣ 189 := (Nat.mem_divisors.mp hmem).1
      have hle : d ≤ 189 := Nat.divisor_le hmem
      have hpow : 1 < 13 ^ (k + 2) := Nat.one_lt_pow (by omega) (by omega)
      refine ⟨hdvd.trans (dvd_mul_right _ _), ?_⟩
      calc d ≤ 189 := hle
        _ < 189 * 13 ^ (k + 2) := lt_mul_of_one_lt_right (by omega) hpow
    · rcases Finset.mem_image.mp hdIm with ⟨d', hd', rfl⟩
      obtain ⟨hdvd, hlt⟩ := ih d' hd'
      refine ⟨?_, ?_⟩
      · calc 13 * d' ∣ 13 * (189 * 13 ^ (k + 1)) := mul_dvd_mul_left 13 hdvd
          _ = 189 * 13 ^ (k + 1 + 1) := by rw [Nat.pow_succ']; ring
      · calc 13 * d' < 13 * (189 * 13 ^ (k + 1)) := Nat.mul_lt_mul_of_pos_left hlt (by omega)
          _ = 189 * 13 ^ (k + 1 + 1) := by rw [Nat.pow_succ']; ring

lemma layer13_goodP : ∀ k,
    GoodP (layer13 k) (320 * ppSigma 13 (k + 1) - 189 * 13 ^ (k + 1)) := by
  intro k
  induction k with
  | zero =>
    have hu : 320 * ppSigma 13 1 - 189 * 13 ^ 1 = 2023 := by
      have : ppSigma 13 1 = 14 := by decide
      rw [this]; norm_num
    rw [hu]
    exact goodP_B1
  | succ k ih =>
    have hpow : 189 * 13 ^ (k + 1) ≤ 320 * ppSigma 13 (k + 1) := by
      have := pow_le_ppSigma 13 (k + 1)
      nlinarith
    have hUeq : 320 + 13 * (320 * ppSigma 13 (k + 1) - 189 * 13 ^ (k + 1)) =
        320 * ppSigma 13 (k + 1 + 1) - 189 * 13 ^ (k + 1 + 1) := by
      rw [ppSigma_succ 13 (k + 1), Nat.pow_succ']
      zify [hpow]
      have hpow2 : 189 * (13 * 13 ^ (k + 1)) ≤ 320 * (1 + 13 * ppSigma 13 (k + 1)) := by
        zify; nlinarith
      omega
    rw [layer13, ← hUeq]
    exact goodP_step13 ih

def powLayer (P : Finset ℕ) (p : ℕ) : ℕ → Finset ℕ
  | 0 => P
  | k + 1 => P ∪ (powLayer P p k).image (p * ·)

lemma powLayer_dvd_lt {P : Finset ℕ} {m p : ℕ}
    (hp : p.Prime) (hP : ∀ d ∈ P, d ∣ m ∧ d < m) :
    ∀ k d, d ∈ powLayer P p k → d ∣ m * p ^ k ∧ d < m * p ^ k := by
  intro k
  induction k with
  | zero =>
    intro d hd
    simpa [powLayer] using hP d hd
  | succ k ih =>
    intro d hd
    rw [powLayer, Finset.mem_union] at hd
    rcases hd with hdP | hdIm
    · obtain ⟨hdvd, hlt⟩ := hP d hdP
      have hpow : 1 ≤ p ^ (k + 1) := Nat.one_le_pow _ _ hp.pos
      exact ⟨hdvd.trans (dvd_mul_right _ _), lt_of_lt_of_le hlt (Nat.le_mul_of_pos_right m hpow)⟩
    · rcases Finset.mem_image.mp hdIm with ⟨d', hd', rfl⟩
      obtain ⟨hdvd, hlt⟩ := ih d' hd'
      refine ⟨?_, ?_⟩
      · calc p * d' ∣ p * (m * p ^ k) := mul_dvd_mul_left p hdvd
          _ = m * p ^ (k + 1) := by rw [Nat.pow_succ']; ring
      · calc p * d' < p * (m * p ^ k) := Nat.mul_lt_mul_of_pos_left hlt hp.pos
          _ = m * p ^ (k + 1) := by rw [Nat.pow_succ']; ring

lemma powLayer_disjoint {P : Finset ℕ} {m p : ℕ}
    (hCop : Nat.Coprime m p) (hp : p.Prime)
    (hP : ∀ d ∈ P, d ∣ m ∧ d < m) :
    ∀ k, Disjoint P ((powLayer P p k).image (p * ·)) := by
  intro k
  rw [Finset.disjoint_left]
  intro d hdP hdIm
  rcases Finset.mem_image.mp hdIm with ⟨d', _, rfl⟩
  have hdvd : p ∣ m := (dvd_mul_right p d').trans (hP (p * d') hdP).1
  exact hp.not_dvd_one (hCop.symm.dvd_of_dvd_mul_right (by simpa using hdvd))

lemma powLayer_goodP {P : Finset ℕ} {m U p : ℕ}
    (hP : GoodP P U) (hCop : Nat.Coprime m p) (hp : p.Prime)
    (hPdvd : ∀ d ∈ P, d ∣ m ∧ d < m) (hpU : 3 * p + 38 ≤ U) :
    ∀ k, GoodP (powLayer P p k) (ppSigma p k * U) := by
  intro k
  induction k with
  | zero => simpa [powLayer, ppSigma_zero] using hP
  | succ k ih =>
    rw [powLayer, ppSigma_succ, add_mul, one_mul, mul_assoc]
    exact goodP_mul_prime hP ih (powLayer_disjoint hCop hp hPdvd k) hp.pos hpU

end Helpers

section Checker

def limit10_21 : ℕ := 1000000000000000000000

def ppPowSumGo (p : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, pw, acc => (pw, acc)
  | k + 1, pw, acc => ppPowSumGo p k (pw * p) (acc + pw * p)

def ppPowSum (p e : ℕ) : ℕ × ℕ := ppPowSumGo p e 1 1

lemma ppPowSumGo_eq (p : ℕ) :
    ∀ k e0, ppPowSumGo p k (p ^ e0) (ppSigma p e0) =
      (p ^ (e0 + k), ppSigma p (e0 + k)) := by
  intro k
  induction k with
  | zero => intro e0; rfl
  | succ k ih =>
    intro e0
    dsimp only [ppPowSumGo]
    have h1 : p ^ e0 * p = p ^ (e0 + 1) := by rw [pow_succ]
    have h2 : ppSigma p e0 + p ^ e0 * p = ppSigma p (e0 + 1) := by
      rw [h1, ppSigma_succ_top]
    rw [h1] at h2 ⊢
    rw [h2]
    have heq : (p ^ (e0 + 1 + k), ppSigma p (e0 + 1 + k)) =
        (p ^ (e0 + (k + 1)), ppSigma p (e0 + (k + 1))) := by congr 2 <;> omega
    exact (ih (e0 + 1)).trans heq

lemma ppPowSum_eq (p e : ℕ) : ppPowSum p e = (p ^ e, ppSigma p e) := by
  simpa [ppPowSum, ppSigma_zero] using ppPowSumGo_eq p e 0

lemma stopCond_mono {m6 s6 e7 x y : ℕ} (hs18 : 18 ≤ s6) (hx : 1 ≤ x) (hxy : x ≤ y)
    (hstop : s6 * ppSigma x e7 ≤ 2 * m6 * x ^ e7 + 18) :
    s6 * ppSigma y e7 ≤ 2 * m6 * y ^ e7 + 18 := by
  have hxpos : 0 < x ^ e7 := pow_pos hx e7
  have h1y : 1 ≤ ppSigma y e7 := by
    calc 1 = y ^ 0 := (pow_zero y).symm
      _ ≤ ppSigma y e7 := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.zero_lt_succ e7))
  have h1x : 1 ≤ ppSigma x e7 := by
    calc 1 = x ^ 0 := (pow_zero x).symm
      _ ≤ ppSigma x e7 := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.zero_lt_succ e7))
  have hpow : x ^ e7 ≤ y ^ e7 := Nat.pow_le_pow_left hxy e7
  have hsub := ppSigma_sub_one_anti (e := e7) hxy
  have hsy_mul : s6 * ppSigma y e7 = s6 * (ppSigma y e7 - 1) + s6 := by
    conv_lhs => rw [show ppSigma y e7 = (ppSigma y e7 - 1) + 1 by omega, mul_add, mul_one]
  have hsx_mul : s6 * ppSigma x e7 = s6 * (ppSigma x e7 - 1) + s6 := by
    conv_lhs => rw [show ppSigma x e7 = (ppSigma x e7 - 1) + 1 by omega, mul_add, mul_one]
  have hsplitY : s6 * ppSigma y e7 - 18 = (s6 - 18) + s6 * (ppSigma y e7 - 1) := by omega
  have hsplitX : s6 * ppSigma x e7 - 18 = (s6 - 18) + s6 * (ppSigma x e7 - 1) := by omega
  have hmul : (s6 * ppSigma y e7 - 18) * x ^ e7 ≤ (s6 * ppSigma x e7 - 18) * y ^ e7 := by
    rw [hsplitY, hsplitX, add_mul, add_mul]
    refine Nat.add_le_add (Nat.mul_le_mul_left _ hpow) ?_
    calc s6 * (ppSigma y e7 - 1) * x ^ e7
        = s6 * ((ppSigma y e7 - 1) * x ^ e7) := by ring
      _ ≤ s6 * ((ppSigma x e7 - 1) * y ^ e7) := Nat.mul_le_mul_left _ hsub
      _ = s6 * (ppSigma x e7 - 1) * y ^ e7 := by ring
  have hrhs : (s6 * ppSigma x e7 - 18) * y ^ e7 ≤ (2 * m6 * y ^ e7) * x ^ e7 := by
    have h2 : s6 * ppSigma x e7 - 18 ≤ 2 * m6 * x ^ e7 := by omega
    calc (s6 * ppSigma x e7 - 18) * y ^ e7
        ≤ (2 * m6 * x ^ e7) * y ^ e7 := Nat.mul_le_mul_right _ h2
      _ = (2 * m6 * y ^ e7) * x ^ e7 := by ring
  have hle : s6 * ppSigma y e7 - 18 ≤ 2 * m6 * y ^ e7 :=
    Nat.le_of_mul_le_mul_right (hmul.trans hrhs) hxpos
  omega

def stopCondE7 (m6 s6 e7 limit x : ℕ) : Bool :=
  if m6 * x * x ≥ limit then true
  else
    let (pw, sg) := ppPowSum x e7
    m6 * pw ≥ limit || s6 * sg ≤ 2 * m6 * pw + 18

lemma stopCondE7_mono {m6 s6 e7 limit x y : ℕ} (hs18 : 18 ≤ s6) (hx : 1 ≤ x) (hxy : x ≤ y)
    (h : stopCondE7 m6 s6 e7 limit x = true) : stopCondE7 m6 s6 e7 limit y = true := by
  dsimp only [stopCondE7] at h ⊢
  rw [ppPowSum_eq] at h ⊢
  by_cases h1 : m6 * y * y ≥ limit
  · simp [h1]
  · simp only [h1, ite_false]
    have h1x : ¬ (m6 * x * x ≥ limit) := by
      have hle : m6 * x * x ≤ m6 * y * y := Nat.mul_le_mul (Nat.mul_le_mul_left m6 hxy) hxy
      omega
    simp only [h1x, ite_false, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
    rcases h with hpw | hsg
    · left
      exact hpw.trans (Nat.mul_le_mul_left m6 (Nat.pow_le_pow_left hxy e7))
    · right
      exact stopCond_mono hs18 hx hxy hsg

def bsearchGo (m6 s6 e7 limit l r fuel : ℕ) : ℕ × ℕ :=
  match fuel with
  | 0 => (l, r)
  | fuel + 1 =>
    if l ≥ r then (l, r)
    else
      let mid := (l + r) / 2
      if stopCondE7 m6 s6 e7 limit mid then bsearchGo m6 s6 e7 limit l mid fuel
      else bsearchGo m6 s6 e7 limit (mid + 1) r fuel

lemma bsearchGo_inv (m6 s6 e7 limit lo hi : ℕ) (hlo1 : 1 ≤ lo) (hs18 : 18 ≤ s6) :
    ∀ fuel l r, lo ≤ l → l ≤ r → r ≤ hi + 1 →
      (∀ y, lo ≤ y → y < l → stopCondE7 m6 s6 e7 limit y = false) →
      (r ≤ hi → stopCondE7 m6 s6 e7 limit r = true) →
      let (l', r') := bsearchGo m6 s6 e7 limit l r fuel
      lo ≤ l' ∧ l' ≤ r' ∧ r' ≤ hi + 1 ∧
        (∀ y, lo ≤ y → y < l' → stopCondE7 m6 s6 e7 limit y = false) ∧
        (r' ≤ hi → stopCondE7 m6 s6 e7 limit r' = true) := by
  intro fuel
  induction fuel with
  | zero =>
    intro l r h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  | succ fuel ih =>
    intro l r h1 h2 h3 h4 h5
    dsimp only [bsearchGo]
    by_cases hlr : l ≥ r
    · simp only [hlr, ite_true]
      exact ⟨h1, h2, h3, h4, h5⟩
    · simp only [hlr, ite_false]
      set mid := (l + r) / 2
      by_cases hcond : stopCondE7 m6 s6 e7 limit mid = true
      · simp only [hcond, ite_true]
        exact ih l mid h1 (by omega) (by omega) h4 (fun _ => hcond)
      · have hcondF : stopCondE7 m6 s6 e7 limit mid = false := by
          cases hcb : stopCondE7 m6 s6 e7 limit mid <;> simp_all
        simp only [hcondF, Bool.false_eq_true, ite_false]
        refine ih (mid + 1) r (by omega) (by omega) h3 ?_ h5
        intro y hy1 hy2
        by_contra htrue
        have hyT : stopCondE7 m6 s6 e7 limit y = true := by
          cases hcy : stopCondE7 m6 s6 e7 limit y <;> simp_all
        have hmidT := stopCondE7_mono hs18 (by omega : 1 ≤ y) (by omega : y ≤ mid) hyT
        simp [hcondF] at hmidT

def bsearchE7Clean (m6 s6 e7 lo hi limit : ℕ) : Bool :=
  let (l, r) := bsearchGo m6 s6 e7 limit lo (hi + 1) 65
  if l != r then false
  else if l > hi then true
  else
    let (pw, sg) := ppPowSum l e7
    if m6 * pw ≥ limit then true
    else !(2 * m6 * pw + 1 ≤ s6 * sg && s6 * sg ≤ 2 * m6 * pw + 18)

lemma bsearchE7Clean_sound {m6 s6 e7 lo hi limit p7 : ℕ}
    (hlo1 : 1 ≤ lo) (hs18 : 18 ≤ s6) (he7 : 2 ≤ e7)
    (hlo : lo ≤ p7) (hhi : p7 ≤ hi)
    (hlim : m6 * p7 ^ e7 < limit) (hab : 2 * m6 * p7 ^ e7 < s6 * ppSigma p7 e7)
    (hok : bsearchE7Clean m6 s6 e7 lo hi limit = true) :
    2 * m6 * p7 ^ e7 + 18 < s6 * ppSigma p7 e7 := by
  dsimp only [bsearchE7Clean] at hok
  have hInv := bsearchGo_inv m6 s6 e7 limit lo hi hlo1 hs18 65 lo (hi + 1)
    le_rfl (by omega) le_rfl (fun _ hy1 hy2 => by omega) (fun h => by omega)
  rcases hres : bsearchGo m6 s6 e7 limit lo (hi + 1) 65 with ⟨l, r⟩
  dsimp only at hInv
  rw [hres] at hok hInv
  obtain ⟨hl_lo, hlr, hr_hi, hLoInv, hHiInv⟩ := hInv
  have hleq : l = r := by
    by_contra hne
    have : (l != r) = true := bne_iff_ne.mpr hne
    simp [this] at hok
  subst hleq
  have hne_false : (l != l) = false := by simp
  simp only [hne_false, Bool.false_eq_true, ite_false] at hok
  by_cases hp7_lt : p7 < l
  · have hF := hLoInv p7 hlo hp7_lt
    dsimp only [stopCondE7] at hF
    rw [ppPowSum_eq] at hF
    have hml2 : ¬ (m6 * p7 * p7 ≥ limit) := by
      have hp7pos : 1 ≤ p7 := hlo1.trans hlo
      have hsq : p7 * p7 ≤ p7 ^ e7 := by
        rcases Nat.exists_eq_add_of_le' he7 with ⟨k, rfl⟩
        calc p7 * p7 = p7 ^ 2 := (pow_two p7).symm
          _ ≤ p7 ^ (k + 2) := Nat.pow_le_pow_right hp7pos (by omega)
      have : m6 * p7 * p7 ≤ m6 * p7 ^ e7 := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left m6 hsq
      omega
    simp only [hml2, ite_false, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hF
    omega
  · have hl_le_p7 : l ≤ p7 := by omega
    have hl_le_hi : l ≤ hi := hl_le_p7.trans hhi
    have hgtF : ¬ (l > hi) := by omega
    simp only [hgtF, ite_false, ppPowSum_eq] at hok
    have hl_pos : 1 ≤ l := hlo1.trans hl_lo
    have hl_pow_le : l ^ e7 ≤ p7 ^ e7 := Nat.pow_le_pow_left hl_le_p7 e7
    have hml_lim : m6 * l ^ e7 < limit := lt_of_le_of_lt (Nat.mul_le_mul_left m6 hl_pow_le) hlim
    have hml_not : ¬ (m6 * l ^ e7 ≥ limit) := by omega
    simp only [hml_not, ite_false] at hok
    have hstop := hHiInv hl_le_hi
    dsimp only [stopCondE7] at hstop
    rw [ppPowSum_eq] at hstop
    have hml2 : ¬ (m6 * l * l ≥ limit) := by
      have hsq : l * l ≤ l ^ e7 := by
        rcases Nat.exists_eq_add_of_le' he7 with ⟨k, rfl⟩
        calc l * l = l ^ 2 := (pow_two l).symm
          _ ≤ l ^ (k + 2) := Nat.pow_le_pow_right hl_pos (by omega)
      have : m6 * l * l ≤ m6 * l ^ e7 := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left m6 hsq
      omega
    simp only [hml2, ite_false, Bool.or_eq_true, decide_eq_true_eq] at hstop
    have hle18 : s6 * ppSigma l e7 ≤ 2 * m6 * l ^ e7 + 18 := by
      rcases hstop with hbad | hok2
      · exfalso; exact hml_not hbad
      · exact hok2
    have hle0 : s6 * ppSigma l e7 ≤ 2 * m6 * l ^ e7 := by
      by_contra hgt
      have h1 : 2 * m6 * l ^ e7 + 1 ≤ s6 * ppSigma l e7 := by omega
      simp only [h1, hle18, decide_true, Bool.and_self, Bool.not_true] at hok
      cases hok
    have hanti := ppSigma_div_pow_anti (e := e7) hl_le_p7
    have hlpos : 0 < l ^ e7 := pow_pos hl_pos e7
    have hmul : s6 * ppSigma p7 e7 * l ^ e7 ≤ 2 * m6 * p7 ^ e7 * l ^ e7 := by
      calc s6 * ppSigma p7 e7 * l ^ e7
          = s6 * (ppSigma p7 e7 * l ^ e7) := by ring
        _ ≤ s6 * (ppSigma l e7 * p7 ^ e7) := Nat.mul_le_mul_left s6 hanti
        _ = (s6 * ppSigma l e7) * p7 ^ e7 := by ring
        _ ≤ (2 * m6 * l ^ e7) * p7 ^ e7 := Nat.mul_le_mul_right _ hle0
        _ = 2 * m6 * p7 ^ e7 * l ^ e7 := by ring
    have hcontra := Nat.le_of_mul_le_mul_right hmul hlpos
    omega

def checkE7LoopAux (m6 s6 p6 hi : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, e7, pwMin =>
    if m6 * pwMin ≥ limit10_21 then true
    else
      bsearchE7Clean m6 s6 e7 (p6 + 2) hi limit10_21 &&
        checkE7LoopAux m6 s6 p6 hi fuel (e7 + 1) (pwMin * (p6 + 2))

def checkE7Loop (m6 s6 p6 : ℕ) : Bool :=
  if s6 * (p6 + 2) ≤ 2 * m6 * (p6 + 1) then true
  else
    let d6 := 2 * m6 - s6
    let hi := min (2 * m6 / d6 + 1) (limit10_21 / (m6 * (p6 + 2)) + 1)
    checkE7LoopAux m6 s6 p6 hi 70 2 ((p6 + 2) * (p6 + 2))

lemma checkE7LoopAux_sound (m6 s6 p6 hi p7 e7 : ℕ)
    (hs18 : 18 ≤ s6) (he7 : 2 ≤ e7) (hlo : p6 + 2 ≤ p7) (hhi : p7 ≤ hi)
    (hlim : m6 * p7 ^ e7 < limit10_21) (hab : 2 * m6 * p7 ^ e7 < s6 * ppSigma p7 e7) :
    ∀ fuel e0, e0 ≤ e7 →
      checkE7LoopAux m6 s6 p6 hi fuel e0 ((p6 + 2) ^ e0) = true →
      2 * m6 * p7 ^ e7 + 18 < s6 * ppSigma p7 e7 := by
  intro fuel
  induction fuel with
  | zero =>
    intro e0 _ h
    simp [checkE7LoopAux] at h
  | succ fuel ih =>
    intro e0 he0 h
    dsimp only [checkE7LoopAux] at h
    have hpwMin : (p6 + 2) ^ e0 ≤ p7 ^ e7 := by
      calc (p6 + 2) ^ e0 ≤ (p6 + 2) ^ e7 := Nat.pow_le_pow_right (by omega) he0
        _ ≤ p7 ^ e7 := Nat.pow_le_pow_left hlo e7
    have hnot : ¬ (m6 * (p6 + 2) ^ e0 ≥ limit10_21) := by
      have : m6 * (p6 + 2) ^ e0 ≤ m6 * p7 ^ e7 := Nat.mul_le_mul_left m6 hpwMin
      omega
    simp only [hnot, ite_false, Bool.and_eq_true] at h
    by_cases hEq : e0 = e7
    · subst hEq
      exact bsearchE7Clean_sound (by omega) hs18 he7 hlo hhi hlim hab h.1
    · have hnext : (p6 + 2) ^ e0 * (p6 + 2) = (p6 + 2) ^ (e0 + 1) := by rw [pow_succ]
      rw [hnext] at h
      exact ih (e0 + 1) (by omega) h.2


lemma checkE7Loop_sound {m6 s6 p6 p7 e7 : ℕ}
    (hm6 : 1 ≤ m6) (hs18 : 18 ≤ s6) (hslt : s6 < 2 * m6)
    (he7 : 2 ≤ e7) (hp6 : 1 ≤ p6) (hp7 : p6 + 2 ≤ p7)
    (hlim : m6 * p7 ^ e7 < limit10_21) (hab : 2 * m6 * p7 ^ e7 < s6 * ppSigma p7 e7)
    (hok : checkE7Loop m6 s6 p6 = true) :
    2 * m6 * p7 ^ e7 + 18 < s6 * ppSigma p7 e7 := by
  dsimp only [checkE7Loop] at hok
  by_cases hkill : s6 * (p6 + 2) ≤ 2 * m6 * (p6 + 1)
  · exfalso
    have hbd := ppSigma_mul_bound_lt (P0 := p6 + 2) (e := e7) (by omega) hp7
    have hbd' : (p6 + 1) * ppSigma p7 e7 < (p6 + 2) * p7 ^ e7 := by simpa using hbd
    have hmul : s6 * ((p6 + 1) * ppSigma p7 e7) < (p6 + 1) * (2 * m6 * p7 ^ e7) := by
      calc s6 * ((p6 + 1) * ppSigma p7 e7)
          < s6 * ((p6 + 2) * p7 ^ e7) := Nat.mul_lt_mul_of_pos_left hbd' (by omega)
        _ = (s6 * (p6 + 2)) * p7 ^ e7 := by ring
        _ ≤ (2 * m6 * (p6 + 1)) * p7 ^ e7 := Nat.mul_le_mul_right _ hkill
        _ = (p6 + 1) * (2 * m6 * p7 ^ e7) := by ring
    have hmul2 : (p6 + 1) * (2 * m6 * p7 ^ e7) < (p6 + 1) * (s6 * ppSigma p7 e7) :=
      Nat.mul_lt_mul_of_pos_left hab (by omega)
    have : (p6 + 1) * (s6 * ppSigma p7 e7) < (p6 + 1) * (s6 * ppSigma p7 e7) := by
      calc (p6 + 1) * (s6 * ppSigma p7 e7) = s6 * ((p6 + 1) * ppSigma p7 e7) := by ring
        _ < (p6 + 1) * (2 * m6 * p7 ^ e7) := hmul
        _ < (p6 + 1) * (s6 * ppSigma p7 e7) := hmul2
    omega
  · simp only [hkill, ite_false] at hok
    set d6 := 2 * m6 - s6
    set hi := min (2 * m6 / d6 + 1) (limit10_21 / (m6 * (p6 + 2)) + 1)
    have hd6pos : 0 < d6 := by omega
    have hd6sum : d6 + s6 = 2 * m6 := by dsimp [d6]; omega
    have hp7_1 : p7 ≤ 2 * m6 / d6 + 1 := by
      have hp7pos : 3 ≤ p7 := by omega
      have hpp := ppSigma_mul_pred_lt (e := e7) (by omega : 1 ≤ p7)
      have h1 : 2 * m6 * (p7 - 1) * p7 ^ e7 < s6 * p7 * p7 ^ e7 := by
        calc 2 * m6 * (p7 - 1) * p7 ^ e7
            = (p7 - 1) * (2 * m6 * p7 ^ e7) := by ring
          _ < (p7 - 1) * (s6 * ppSigma p7 e7) := Nat.mul_lt_mul_of_pos_left hab (by omega)
          _ = s6 * ((p7 - 1) * ppSigma p7 e7) := by ring
          _ < s6 * (p7 * p7 ^ e7) := Nat.mul_lt_mul_of_pos_left hpp (by omega)
          _ = s6 * p7 * p7 ^ e7 := by ring
      have h2 : 2 * m6 * (p7 - 1) < s6 * p7 := Nat.lt_of_mul_lt_mul_right h1
      have h3 : d6 * p7 < 2 * m6 := by
        zify [show 1 ≤ p7 by omega, show s6 ≤ 2 * m6 by omega] at h2 hd6sum ⊢
        nlinarith
      have := Nat.lt_mul_div_succ (2 * m6) hd6pos
      by_contra hge
      have : d6 * (2 * m6 / d6 + 1) ≤ d6 * p7 := Nat.mul_le_mul_left d6 (by omega)
      omega
    have hp7_2 : p7 ≤ limit10_21 / (m6 * (p6 + 2)) + 1 := by
      have hsq : (p6 + 2) * p7 ≤ p7 ^ e7 := by
        rcases Nat.exists_eq_add_of_le' he7 with ⟨k, rfl⟩
        have h1 : p7 * p7 ≤ p7 ^ (k + 2) := by
          calc p7 * p7 = p7 ^ 2 := (pow_two p7).symm
            _ ≤ p7 ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
        nlinarith
      have hmlim : m6 * (p6 + 2) * p7 < limit10_21 := by
        have : m6 * (p6 + 2) * p7 ≤ m6 * p7 ^ e7 := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left m6 hsq
        omega
      have hmpos : 0 < m6 * (p6 + 2) := Nat.mul_pos hm6 (by omega)
      have := Nat.lt_mul_div_succ limit10_21 hmpos
      by_contra hge
      have h4 : m6 * (p6 + 2) * (limit10_21 / (m6 * (p6 + 2)) + 1) ≤ m6 * (p6 + 2) * p7 :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    have hhi : p7 ≤ hi := le_min hp7_1 hp7_2
    have hinit : (p6 + 2) ^ 2 = (p6 + 2) * (p6 + 2) := by ring
    rw [← hinit] at hok
    exact checkE7LoopAux_sound m6 s6 p6 hi p7 e7 hs18 he7 hp7 hhi hlim hab 70 2 he7 hok

def checkM6 (m6 s6 p6 evenCaseB : ℕ) : Bool :=
  let d6 := 2 * m6 - s6
  let g6 := Nat.gcd s6 (2 * m6)
  let okG := if evenCaseB == 1 then 6 % g6 == 0 else (2 % g6 == 0 || 6 % g6 == 0 || 18 % g6 == 0)
  if !okG then true
  else
    let okD6 := decide (10 ≤ d6)
    let a := (s6 - 1) / d6
    let b := (limit10_21 - 1) / m6
    let p7ub := min a b
    let ok1 := s6 > d6 * p7ub + 18
    okD6 && ok1 && checkE7Loop m6 s6 p6

lemma checkM6_sound {m6 s6 p6 evenCaseB p7 e7 : ℕ}
    (hm6 : 1 ≤ m6) (hs18 : 18 ≤ s6) (hslt : s6 < 2 * m6)
    (he7 : 1 ≤ e7) (hp6 : 1 ≤ p6) (hp7 : p6 + 2 ≤ p7)
    (hlim : m6 * p7 ^ e7 < limit10_21) (hab : 2 * m6 * p7 ^ e7 < s6 * ppSigma p7 e7)
    (hDelta : if evenCaseB = 1 then s6 * ppSigma p7 e7 - 2 * m6 * p7 ^ e7 = 6
              else s6 * ppSigma p7 e7 - 2 * m6 * p7 ^ e7 = 2 ∨
                   s6 * ppSigma p7 e7 - 2 * m6 * p7 ^ e7 = 6 ∨
                   s6 * ppSigma p7 e7 - 2 * m6 * p7 ^ e7 = 18)
    (hok : checkM6 m6 s6 p6 evenCaseB = true) :
    False := by
  dsimp only [checkM6] at hok
  set d6 := 2 * m6 - s6
  set g6 := Nat.gcd s6 (2 * m6)
  have hgDvd : g6 ∣ s6 * ppSigma p7 e7 - 2 * m6 * p7 ^ e7 :=
    Nat.dvd_sub (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)
  have hokG : (if evenCaseB == 1 then 6 % g6 == 0 else (2 % g6 == 0 || 6 % g6 == 0 || 18 % g6 == 0)) = true := by
    by_cases hc : evenCaseB = 1
    · simp only [hc, beq_self_eq_true, ite_true] at hDelta ⊢
      simp [Nat.mod_eq_zero_of_dvd (hDelta ▸ hgDvd)]
    · have hbeq : (evenCaseB == 1) = false := beq_false_of_ne hc
      simp only [hc, hbeq, ite_false, Bool.false_eq_true] at hDelta ⊢
      rcases hDelta with h2 | h6 | h18
      · simp [Nat.mod_eq_zero_of_dvd (h2 ▸ hgDvd)]
      · simp [Nat.mod_eq_zero_of_dvd (h6 ▸ hgDvd)]
      · simp [Nat.mod_eq_zero_of_dvd (h18 ▸ hgDvd)]
  simp only [hokG, Bool.not_true, Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨_, hok1⟩, hloop⟩
  have h18 : 2 * m6 * p7 ^ e7 + 18 < s6 * ppSigma p7 e7 := by
    rcases Nat.eq_or_lt_of_le he7 with rfl | he72
    · rw [pow_one] at hlim hab ⊢
      have hsg1 : ppSigma p7 1 = 1 + p7 := by simp [ppSigma, Finset.sum_range_succ]
      rw [hsg1] at hab ⊢
      have hd6pos : 0 < d6 := by omega
      have hd6sum : d6 + s6 = 2 * m6 := by dsimp [d6]; omega
      have hab' := hab
      rw [mul_add, mul_one, ← hd6sum, add_mul] at hab'
      have hdp7 : d6 * p7 < s6 := by omega
      have ha : p7 ≤ (s6 - 1) / d6 := (Nat.le_div_iff_mul_le hd6pos).mpr (by rw [Nat.mul_comm]; omega)
      have hb : p7 ≤ (limit10_21 - 1) / m6 := (Nat.le_div_iff_mul_le hm6).mpr (by rw [Nat.mul_comm]; omega)
      have hpub : p7 ≤ min ((s6 - 1) / d6) ((limit10_21 - 1) / m6) := le_min ha hb
      have hle : d6 * p7 ≤ d6 * min ((s6 - 1) / d6) ((limit10_21 - 1) / m6) :=
        Nat.mul_le_mul_left d6 hpub
      rw [mul_add, mul_one, ← hd6sum, add_mul]
      omega
    · exact checkE7Loop_sound hm6 hs18 hslt (by omega) hp6 hp7 hlim hab hloop
  by_cases hc : evenCaseB = 1 <;> simp [hc] at hDelta <;> omega

lemma checkM6_d6_ge_10 {m6 s6 p6 evenCaseB : ℕ}
    (hs4 : 4 ∣ s6) (hm6odd : Odd m6) (hslt : s6 < 2 * m6)
    (hok : checkM6 m6 s6 p6 evenCaseB = true) :
    10 ≤ 2 * m6 - s6 := by
  by_contra hlt
  dsimp only [checkM6] at hok
  set d6 := 2 * m6 - s6
  set g6 := Nat.gcd s6 (2 * m6)
  have hd_pos : 0 < d6 := by omega
  have hd_mod : d6 % 4 = 2 := by
    rcases hs4 with ⟨a, ha⟩
    rcases hm6odd with ⟨b, hb⟩
    omega
  have hd_26 : d6 = 2 ∨ d6 = 6 := by omega
  have hgDvd6 : g6 ∣ 6 := by
    have hgDvd : g6 ∣ d6 := Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    rcases hd_26 with h2 | h6
    · exact hgDvd.trans (by rw [h2]; decide)
    · exact h6 ▸ hgDvd
  have h6mod : 6 % g6 == 0 := by simp [Nat.mod_eq_zero_of_dvd hgDvd6]
  have hokG : (if evenCaseB == 1 then 6 % g6 == 0 else (2 % g6 == 0 || 6 % g6 == 0 || 18 % g6 == 0)) = true := by
    by_cases hc : evenCaseB == 1 <;> simp [hc, h6mod]
  simp only [hokG, Bool.not_true, Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq] at hok
  exact hlt hok.1.1

lemma ppSigma_mono_in_exp {p a b : ℕ} (hab : a ≤ b) :
    ppSigma p a * p ^ b ≤ ppSigma p b * p ^ a := by
  induction hab with
  | refl => exact le_rfl
  | @step k _ ih =>
    calc ppSigma p a * p ^ (k + 1)
        = (ppSigma p a * p ^ k) * p := by rw [pow_succ]; ring
      _ ≤ (ppSigma p k * p ^ a) * p := Nat.mul_le_mul_right p ih
      _ = (p * ppSigma p k) * p ^ a := by ring
      _ ≤ (1 + p * ppSigma p k) * p ^ a := Nat.mul_le_mul_right _ (by omega)
      _ = ppSigma p (k + 1) * p ^ a := by rw [ppSigma_succ]

lemma deficient_prefix_of_le {m s p a b : ℕ} (hp : 1 ≤ p) (hab : a ≤ b)
    (hlt : s * ppSigma p b < 2 * (m * p ^ b)) :
    s * ppSigma p a < 2 * (m * p ^ a) := by
  have hmono := ppSigma_mono_in_exp (p := p) hab
  have hpa : 0 < p ^ a := pow_pos hp a
  have hmul : s * ppSigma p a * p ^ b < 2 * (m * p ^ a) * p ^ b := by
    calc s * ppSigma p a * p ^ b
        = s * (ppSigma p a * p ^ b) := by ring
      _ ≤ s * (ppSigma p b * p ^ a) := Nat.mul_le_mul_left s hmono
      _ = (s * ppSigma p b) * p ^ a := by ring
      _ < (2 * (m * p ^ b)) * p ^ a := Nat.mul_lt_mul_of_pos_right hlt hpa
      _ = 2 * (m * p ^ a) * p ^ b := by ring
  exact Nat.lt_of_mul_lt_mul_right hmul

lemma ppSigma_add_two (p e : ℕ) :
    ppSigma p (e + 2) = ppSigma p e + p ^ e * p + p ^ e * (p * p) := by
  rw [ppSigma_succ_top, ppSigma_succ_top, pow_succ, pow_succ]
  ring

lemma p6_lt_of_sigma_bound {m5 s5 p6 e6 p7 e7 P : ℕ}
    (hP : 2 ≤ P) (hp7 : p6 + 2 ≤ p7)
    (hbd : s5 * P * (P + 2) < 2 * m5 * (P - 1) * (P + 1))
    (hab : 2 * m5 * p6 ^ e6 * p7 ^ e7 < s5 * ppSigma p6 e6 * ppSigma p7 e7) :
    p6 < P := by
  by_contra hge
  have hp6 : P ≤ p6 := by omega
  have hp7P : P + 2 ≤ p7 := by omega
  have hA := ppSigma_mul_bound_lt (e := e6) hP hp6
  have hB := ppSigma_mul_bound_lt (P0 := P + 2) (e := e7) (by omega) hp7P
  have hpp7pos : 0 < ppSigma p7 e7 :=
    lt_of_lt_of_le (pow_pos (by omega : 0 < p7) e7) (pow_le_ppSigma p7 e7)
  have hAB : ((P - 1) * (P + 1)) * (ppSigma p6 e6 * ppSigma p7 e7) <
      (P * (P + 2)) * (p6 ^ e6 * p7 ^ e7) := by
    calc ((P - 1) * (P + 1)) * (ppSigma p6 e6 * ppSigma p7 e7)
        = ((P - 1) * ppSigma p6 e6) * ((P + 1) * ppSigma p7 e7) := by ring
      _ < (P * p6 ^ e6) * ((P + 1) * ppSigma p7 e7) :=
          Nat.mul_lt_mul_of_pos_right hA (Nat.mul_pos (by omega) hpp7pos)
      _ ≤ (P * p6 ^ e6) * ((P + 2) * p7 ^ e7) := Nat.mul_le_mul_left _ hB.le
      _ = (P * (P + 2)) * (p6 ^ e6 * p7 ^ e7) := by ring
  have hs5pos : 0 < s5 := by
    by_contra hs0
    have : s5 = 0 := by omega
    subst this; omega
  have hcontra : 2 * m5 * ((P - 1) * (P + 1)) * (p6 ^ e6 * p7 ^ e7) <
      s5 * (P * (P + 2)) * (p6 ^ e6 * p7 ^ e7) := by
    calc 2 * m5 * ((P - 1) * (P + 1)) * (p6 ^ e6 * p7 ^ e7)
        = ((P - 1) * (P + 1)) * (2 * m5 * p6 ^ e6 * p7 ^ e7) := by ring
      _ < ((P - 1) * (P + 1)) * (s5 * ppSigma p6 e6 * ppSigma p7 e7) :=
          Nat.mul_lt_mul_of_pos_left hab (Nat.mul_pos (by omega) (by omega))
      _ = s5 * (((P - 1) * (P + 1)) * (ppSigma p6 e6 * ppSigma p7 e7)) := by ring
      _ < s5 * ((P * (P + 2)) * (p6 ^ e6 * p7 ^ e7)) := Nat.mul_lt_mul_of_pos_left hAB hs5pos
      _ = s5 * (P * (P + 2)) * (p6 ^ e6 * p7 ^ e7) := by ring
  have hlt2 := Nat.lt_of_mul_lt_mul_right hcontra
  have hbd' : s5 * (P * (P + 2)) < 2 * m5 * ((P - 1) * (P + 1)) := by nlinarith
  omega

def checkOneP6Aux (m5 s5 p6 evenCaseB : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pw6, sg6 =>
    let m6 := m5 * pw6
    let s6 := s5 * sg6
    if m6 * (p6 + 2) ≥ limit10_21 then true
    else if s6 ≥ 2 * m6 then true
    else checkM6 m6 s6 p6 evenCaseB && checkOneP6Aux m5 s5 p6 evenCaseB fuel (pw6 * p6) (sg6 + pw6 * p6)

def checkOneP6 (m5 s5 evenCaseB p6 : ℕ) : Bool :=
  checkOneP6Aux m5 s5 p6 evenCaseB 70 p6 (1 + p6)

lemma checkOneP6Aux_sound (m5 s5 p6 evenCaseB p7 e6 e7 : ℕ)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (hp6 : 1 ≤ p6) (hp7 : p6 + 2 ≤ p7)
    (hlim : m5 * p6 ^ e6 * p7 ^ e7 < limit10_21)
    (hs6_lt : s5 * ppSigma p6 e6 < 2 * (m5 * p6 ^ e6)) :
    ∀ fuel e0, 1 ≤ e0 → e0 ≤ e6 →
      checkOneP6Aux m5 s5 p6 evenCaseB fuel (p6 ^ e0) (ppSigma p6 e0) = true →
      checkM6 (m5 * p6 ^ e6) (s5 * ppSigma p6 e6) p6 evenCaseB = true := by
  intro fuel
  induction fuel with
  | zero => intro e0 _ _ h; simp [checkOneP6Aux] at h
  | succ fuel ih =>
    intro e0 he0 hle h
    dsimp only [checkOneP6Aux] at h
    have hpw : p6 ^ e0 ≤ p6 ^ e6 := Nat.pow_le_pow_right hp6 hle
    have hp7ge : p6 + 2 ≤ p7 ^ e7 := by
      calc p6 + 2 ≤ p7 := hp7
        _ = p7 ^ 1 := (pow_one p7).symm
        _ ≤ p7 ^ e7 := Nat.pow_le_pow_right (by omega) he7
    have hlim0 : ¬ (m5 * p6 ^ e0 * (p6 + 2) ≥ limit10_21) := by
      have : m5 * p6 ^ e0 * (p6 + 2) ≤ m5 * p6 ^ e6 * p7 ^ e7 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left m5 hpw) hp7ge
      omega
    have hs0_lt := deficient_prefix_of_le hp6 hle hs6_lt
    have hs0 : ¬ (s5 * ppSigma p6 e0 ≥ 2 * (m5 * p6 ^ e0)) := by omega
    simp only [hlim0, hs0, ite_false, Bool.and_eq_true] at h
    by_cases hEq : e0 = e6
    · subst hEq; exact h.1
    · have hnext1 : p6 ^ e0 * p6 = p6 ^ (e0 + 1) := by rw [pow_succ]
      have hnext2 : ppSigma p6 e0 + p6 ^ (e0 + 1) = ppSigma p6 (e0 + 1) := (ppSigma_succ_top p6 e0).symm
      rw [hnext1, hnext2] at h
      exact ih (e0 + 1) (by omega) (by omega) h.2

lemma checkOneP6_sound {m5 s5 evenCaseB p6 p7 e6 e7 : ℕ}
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (hp6 : 1 ≤ p6) (hp7 : p6 + 2 ≤ p7)
    (hlim : m5 * p6 ^ e6 * p7 ^ e7 < limit10_21)
    (hs6_lt : s5 * ppSigma p6 e6 < 2 * (m5 * p6 ^ e6))
    (hok : checkOneP6 m5 s5 evenCaseB p6 = true) :
    checkM6 (m5 * p6 ^ e6) (s5 * ppSigma p6 e6) p6 evenCaseB = true := by
  dsimp only [checkOneP6] at hok
  have hinit : checkOneP6Aux m5 s5 p6 evenCaseB 70 p6 (1 + p6) =
      checkOneP6Aux m5 s5 p6 evenCaseB 70 (p6 ^ 1) (ppSigma p6 1) := by
    rw [pow_one, ppSigma_succ, ppSigma_zero, mul_one]
  rw [hinit] at hok
  exact checkOneP6Aux_sound m5 s5 p6 evenCaseB p7 e6 e7 he6 he7 hp6 hp7 hlim hs6_lt 70 1 le_rfl he6 hok

def res30 : List ℕ := [1, 7, 11, 13, 17, 19, 23, 29]

lemma res30_complete : ∀ r ∈ List.range 30, r % 2 ≠ 0 → r % 3 ≠ 0 → r % 5 ≠ 0 → r ∈ res30 := by decide

lemma quad_mono {m5 s5 d5 x y : ℕ} (hm5 : 1 ≤ m5) (_hx : 1 ≤ x) (hxy : x ≤ y)
    (h1 : 2 * s5 * x + 2 * m5 ≤ d5 * x * x) :
    2 * s5 * y + 2 * m5 ≤ d5 * y * y := by
  have hx2 : 2 * s5 * x < d5 * x * x := by omega
  have hlin : 2 * s5 < d5 * x := by
    by_contra hle
    have : d5 * x * x ≤ 2 * s5 * x := Nat.mul_le_mul_right x (by omega)
    omega
  zify [hm5, hxy] at h1 hlin ⊢
  have hsub1 : (0 : ℤ) ≤ (↑d5 * ↑x - 2 * ↑s5) * (↑y - ↑x) :=
    mul_nonneg (by omega) (by omega)
  have hsub2 : (0 : ℤ) ≤ ↑d5 * (↑y - ↑x) * ↑y :=
    mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
  ring_nf at hsub1 hsub2
  linarith [hsub1, hsub2, h1]

def checkBlock30 (m5 s5 p5 d5 evenCaseB k : ℕ) : Bool :=
  let base := 30 * k
  if d5 * base * base ≥ 2 * s5 * base + 2 * m5 || m5 * base * (base + 2) ≥ limit10_21 then true
  else
    allList res30 fun r =>
      let p6 := base + r
      if p6 ≤ p5 then true
      else if d5 * p6 ≤ s5 then true
      else if p6 % 7 == 0 || p6 % 11 == 0 || p6 % 13 == 0 then true
      else if d5 * p6 * p6 ≥ 2 * s5 * p6 + 2 * m5 || m5 * p6 * (p6 + 2) ≥ limit10_21 then true
      else checkOneP6 m5 s5 evenCaseB p6

lemma prime_not_dvd_small {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (hlt : q < p) : p % q ≠ 0 := by
  intro hmod
  have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero hmod
  rcases hp.eq_one_or_self_of_dvd q hdvd with rfl | rfl
  · exact hq.ne_one rfl
  · omega

lemma checkBlock30_sound {m5 s5 p5 d5 evenCaseB p6 e6 p7 e7 : ℕ}
    (hm5 : 1 ≤ m5) (hp5 : 13 ≤ p5) (hp6gt : p5 < p6) (hp6p : p6.Prime) (hp7 : p6 + 2 ≤ p7)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7)
    (hsd : s5 < d5 * p6) (hquad : d5 * p6 * p6 < 2 * s5 * p6 + 2 * m5)
    (hlim : m5 * p6 ^ e6 * p7 ^ e7 < limit10_21)
    (hok : checkBlock30 m5 s5 p5 d5 evenCaseB (p6 / 30) = true) :
    checkOneP6 m5 s5 evenCaseB p6 = true := by
  dsimp only [checkBlock30] at hok
  set base := 30 * (p6 / 30)
  have hbase_le : base ≤ p6 := Nat.mul_div_le p6 30
  have hlimBase : ¬ (m5 * base * (base + 2) ≥ limit10_21) := by
    have h1 : m5 * base * (base + 2) ≤ m5 * p6 * (p6 + 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left m5 hbase_le) (by omega)
    have h2 : p6 * (p6 + 2) ≤ p6 ^ e6 * p7 ^ e7 := by
      have hp6e : p6 ≤ p6 ^ e6 := by
        calc p6 = p6 ^ 1 := (pow_one p6).symm
          _ ≤ p6 ^ e6 := Nat.pow_le_pow_right (by omega) he6
      have hp7e : p6 + 2 ≤ p7 ^ e7 := by
        calc p6 + 2 ≤ p7 := hp7
          _ = p7 ^ 1 := (pow_one p7).symm
          _ ≤ p7 ^ e7 := Nat.pow_le_pow_right (by omega) he7
      exact Nat.mul_le_mul hp6e hp7e
    have h3 : m5 * p6 * (p6 + 2) ≤ m5 * p6 ^ e6 * p7 ^ e7 := by
      calc m5 * p6 * (p6 + 2) = m5 * (p6 * (p6 + 2)) := Nat.mul_assoc _ _ _
        _ ≤ m5 * (p6 ^ e6 * p7 ^ e7) := Nat.mul_le_mul_left m5 h2
        _ = m5 * p6 ^ e6 * p7 ^ e7 := (Nat.mul_assoc _ _ _).symm
    omega
  have hquadBase : ¬ (d5 * base * base ≥ 2 * s5 * base + 2 * m5) := by
    by_cases hb0 : base = 0
    · rw [hb0]; simp; omega
    · intro hge
      have := quad_mono hm5 (by omega : 1 ≤ base) hbase_le hge
      omega
  have hStopF : (d5 * base * base ≥ 2 * s5 * base + 2 * m5 || m5 * base * (base + 2) ≥ limit10_21) = false := by
    simp [hquadBase, hlimBase]
  simp only [hStopF, Bool.false_eq_true, ite_false] at hok
  have hr2 : (p6 % 30) % 2 ≠ 0 := by
    have := prime_not_dvd_small Nat.prime_two hp6p (by omega)
    omega
  have hr3 : (p6 % 30) % 3 ≠ 0 := by
    have := prime_not_dvd_small Nat.prime_three hp6p (by omega)
    omega
  have hr5 : (p6 % 30) % 5 ≠ 0 := by
    have := prime_not_dvd_small Nat.prime_five hp6p (by omega)
    omega
  have hrMem : p6 % 30 ∈ res30 :=
    res30_complete (p6 % 30) (List.mem_range.mpr (Nat.mod_lt p6 (by omega))) hr2 hr3 hr5
  have hstep := allList_sound hok (p6 % 30) hrMem
  have hp6eq : base + p6 % 30 = p6 := Nat.div_add_mod p6 30
  rw [hp6eq] at hstep
  have h7 : p6 % 7 ≠ 0 := prime_not_dvd_small (by decide : Nat.Prime 7) hp6p (by omega)
  have h11 : p6 % 11 ≠ 0 := prime_not_dvd_small (by decide : Nat.Prime 11) hp6p (by omega)
  have h13 : p6 % 13 ≠ 0 := prime_not_dvd_small (by decide : Nat.Prime 13) hp6p (by omega)
  have hNotLE : ¬ (p6 ≤ p5) := by omega
  have hNotD : ¬ (d5 * p6 ≤ s5) := by omega
  have hNotMod : (p6 % 7 == 0 || p6 % 11 == 0 || p6 % 13 == 0) = false := by
    simp [h7, h11, h13]
  have hlimP6 : ¬ (m5 * p6 * (p6 + 2) ≥ limit10_21) := by
    have h2 : p6 * (p6 + 2) ≤ p6 ^ e6 * p7 ^ e7 := by
      have hp6e : p6 ≤ p6 ^ e6 := by
        calc p6 = p6 ^ 1 := (pow_one p6).symm
          _ ≤ p6 ^ e6 := Nat.pow_le_pow_right (by omega) he6
      have hp7e : p6 + 2 ≤ p7 ^ e7 := by
        calc p6 + 2 ≤ p7 := hp7
          _ = p7 ^ 1 := (pow_one p7).symm
          _ ≤ p7 ^ e7 := Nat.pow_le_pow_right (by omega) he7
      exact Nat.mul_le_mul hp6e hp7e
    have h3 : m5 * p6 * (p6 + 2) ≤ m5 * p6 ^ e6 * p7 ^ e7 := by
      calc m5 * p6 * (p6 + 2) = m5 * (p6 * (p6 + 2)) := Nat.mul_assoc _ _ _
        _ ≤ m5 * (p6 ^ e6 * p7 ^ e7) := Nat.mul_le_mul_left m5 h2
        _ = m5 * p6 ^ e6 * p7 ^ e7 := (Nat.mul_assoc _ _ _).symm
    omega
  have hStopP6 : (d5 * p6 * p6 ≥ 2 * s5 * p6 + 2 * m5 || m5 * p6 * (p6 + 2) ≥ limit10_21) = false := by
    simp [show ¬ (d5 * p6 * p6 ≥ 2 * s5 * p6 + 2 * m5) by omega, hlimP6]
  simpa [hNotLE, hNotD, hNotMod, hStopP6] using hstep

def checkRange30 (m5 s5 p5 d5 evenCaseB : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, lo, hi => if hi ≤ lo then true else false
  | fuel + 1, lo, hi =>
    if hi ≤ lo then true
    else
      let loBase := 30 * lo
      if lo > 0 && (d5 * loBase * loBase ≥ 2 * s5 * loBase + 2 * m5 || m5 * loBase * (loBase + 2) ≥ limit10_21) then true
      else if lo + 1 ≥ hi then checkBlock30 m5 s5 p5 d5 evenCaseB lo
      else
        let mid := (lo + hi) / 2
        checkRange30 m5 s5 p5 d5 evenCaseB fuel lo mid &&
        checkRange30 m5 s5 p5 d5 evenCaseB fuel mid hi

lemma checkRange30_sound (m5 s5 p5 d5 evenCaseB p6 e6 p7 e7 : ℕ)
    (hm5 : 1 ≤ m5) (hp6 : 1 ≤ p6) (hp7 : p6 + 2 ≤ p7)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7)
    (hquad : d5 * p6 * p6 < 2 * s5 * p6 + 2 * m5)
    (hlim : m5 * p6 ^ e6 * p7 ^ e7 < limit10_21) :
    ∀ fuel lo hi, lo ≤ p6 / 30 → p6 / 30 < hi →
      checkRange30 m5 s5 p5 d5 evenCaseB fuel lo hi = true →
      checkBlock30 m5 s5 p5 d5 evenCaseB (p6 / 30) = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi hlo hhi h
    dsimp only [checkRange30] at h
    have : ¬ (hi ≤ lo) := by omega
    simp [this] at h
  | succ fuel ih =>
    intro lo hi hlo hhi h
    dsimp only [checkRange30] at h
    have hnotLe : ¬ (hi ≤ lo) := by omega
    simp only [hnotLe, ite_false] at h
    have hEarly : (lo > 0 && (d5 * (30 * lo) * (30 * lo) ≥ 2 * s5 * (30 * lo) + 2 * m5 ||
        m5 * (30 * lo) * (30 * lo + 2) ≥ limit10_21)) = false := by
      by_cases hlo0 : lo > 0
      · have hleP6 : 30 * lo ≤ p6 := by
          calc 30 * lo ≤ 30 * (p6 / 30) := Nat.mul_le_mul_left 30 hlo
            _ ≤ p6 := Nat.mul_div_le p6 30
        have hq : ¬ (d5 * (30 * lo) * (30 * lo) ≥ 2 * s5 * (30 * lo) + 2 * m5) := by
          intro hge
          have := quad_mono hm5 (by omega : 1 ≤ 30 * lo) hleP6 hge
          omega
        have hl : ¬ (m5 * (30 * lo) * (30 * lo + 2) ≥ limit10_21) := by
          have h1 : m5 * (30 * lo) * (30 * lo + 2) ≤ m5 * p6 * (p6 + 2) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left m5 hleP6) (by omega)
          have hp6e : p6 ≤ p6 ^ e6 := by
            calc p6 = p6 ^ 1 := (pow_one p6).symm
              _ ≤ p6 ^ e6 := Nat.pow_le_pow_right hp6 he6
          have hp7e : p6 + 2 ≤ p7 ^ e7 := by
            calc p6 + 2 ≤ p7 := hp7
              _ = p7 ^ 1 := (pow_one p7).symm
              _ ≤ p7 ^ e7 := Nat.pow_le_pow_right (by omega) he7
          have h2 : m5 * p6 * (p6 + 2) ≤ m5 * p6 ^ e6 * p7 ^ e7 := by
            calc m5 * p6 * (p6 + 2) = m5 * (p6 * (p6 + 2)) := Nat.mul_assoc _ _ _
              _ ≤ m5 * (p6 ^ e6 * p7 ^ e7) := Nat.mul_le_mul_left m5 (Nat.mul_le_mul hp6e hp7e)
              _ = m5 * p6 ^ e6 * p7 ^ e7 := (Nat.mul_assoc _ _ _).symm
          omega
        simp [hlo0, hq, hl]
      · simp [hlo0]
    simp only [hEarly, Bool.false_eq_true, ite_false] at h
    by_cases h1 : lo + 1 ≥ hi
    · simp only [h1, ite_true] at h
      have hkeq : p6 / 30 = lo := by omega
      rwa [hkeq]
    · simp only [h1, ite_false, Bool.and_eq_true] at h
      set mid := (lo + hi) / 2
      by_cases hk : p6 / 30 < mid
      · exact ih lo mid hlo hk h.1
      · exact ih mid hi (by omega) hhi h.2

def checkM5 (m5 s5 p5 evenCaseB : ℕ) : Bool :=
  decide (s5 * 16020 * 16022 < 2 * m5 * 16019 * 16021) &&
    let d5 := 2 * m5 - s5
    let g5 := Nat.gcd s5 (2 * m5)
    let okG := if evenCaseB == 1 then 6 % g5 == 0 else (2 % g5 == 0 || 6 % g5 == 0 || 18 % g5 == 0)
    if !okG then true
    else
      let loK := max (p5 / 30) ((s5 / d5) / 30)
      let hiK := min 534 ((2 * s5 / d5 + 1) / 30 + 1)
      checkRange30 m5 s5 p5 d5 evenCaseB 10 loK hiK

lemma checkM5_p6_lt {m5 s5 p5 evenCaseB p6 e6 p7 e7 : ℕ}
    (hp7 : p6 + 2 ≤ p7)
    (hab : 2 * m5 * p6 ^ e6 * p7 ^ e7 < s5 * ppSigma p6 e6 * ppSigma p7 e7)
    (hok : checkM5 m5 s5 p5 evenCaseB = true) :
    p6 < 16020 := by
  dsimp only [checkM5] at hok
  rw [Bool.and_eq_true, decide_eq_true_eq] at hok
  have hbd : s5 * 16020 * (16020 + 2) < 2 * m5 * (16020 - 1) * (16020 + 1) := by nlinarith
  exact p6_lt_of_sigma_bound (P := 16020) (by omega) hp7 hbd hab

lemma quad_lt_of_sigma {m5 s5 d5 p6 e6 p7 e7 : ℕ}
    (hslt : s5 < 2 * m5) (hd5 : d5 = 2 * m5 - s5)
    (hp6 : 1 ≤ p6) (hp7 : p6 + 2 ≤ p7)
    (hab : 2 * m5 * p6 ^ e6 * p7 ^ e7 < s5 * ppSigma p6 e6 * ppSigma p7 e7) :
    d5 * p6 * p6 < 2 * s5 * p6 + 2 * m5 := by
  have hA := ppSigma_mul_pred_lt (e := e6) hp6
  have hB := ppSigma_mul_bound_lt (P0 := p6 + 2) (e := e7) (by omega) hp7
  have hpp7pos : 0 < ppSigma p7 e7 :=
    lt_of_lt_of_le (pow_pos (by omega : 0 < p7) e7) (pow_le_ppSigma p7 e7)
  have hAB : ((p6 - 1) * (p6 + 1)) * (ppSigma p6 e6 * ppSigma p7 e7) <
      (p6 * (p6 + 2)) * (p6 ^ e6 * p7 ^ e7) := by
    calc ((p6 - 1) * (p6 + 1)) * (ppSigma p6 e6 * ppSigma p7 e7)
        = ((p6 - 1) * ppSigma p6 e6) * ((p6 + 1) * ppSigma p7 e7) := by ring
      _ < (p6 * p6 ^ e6) * ((p6 + 1) * ppSigma p7 e7) :=
          Nat.mul_lt_mul_of_pos_right hA (Nat.mul_pos (by omega) hpp7pos)
      _ ≤ (p6 * p6 ^ e6) * ((p6 + 2) * p7 ^ e7) := Nat.mul_le_mul_left _ hB.le
      _ = (p6 * (p6 + 2)) * (p6 ^ e6 * p7 ^ e7) := by ring
  have hs5pos : 0 < s5 := by
    by_contra hs0
    have : s5 = 0 := by omega
    subst this; omega
  by_cases hp1 : p6 = 1
  · subst hp1; omega
  have hpp : 0 < (p6 - 1) * (p6 + 1) := Nat.mul_pos (by omega) (by omega)
  have hprod : 2 * m5 * ((p6 - 1) * (p6 + 1)) * (p6 ^ e6 * p7 ^ e7) <
      s5 * (p6 * (p6 + 2)) * (p6 ^ e6 * p7 ^ e7) := by
    calc 2 * m5 * ((p6 - 1) * (p6 + 1)) * (p6 ^ e6 * p7 ^ e7)
        = ((p6 - 1) * (p6 + 1)) * (2 * m5 * p6 ^ e6 * p7 ^ e7) := by ring
      _ < ((p6 - 1) * (p6 + 1)) * (s5 * ppSigma p6 e6 * ppSigma p7 e7) :=
          Nat.mul_lt_mul_of_pos_left hab hpp
      _ = s5 * (((p6 - 1) * (p6 + 1)) * (ppSigma p6 e6 * ppSigma p7 e7)) := by ring
      _ < s5 * ((p6 * (p6 + 2)) * (p6 ^ e6 * p7 ^ e7)) := Nat.mul_lt_mul_of_pos_left hAB hs5pos
      _ = s5 * (p6 * (p6 + 2)) * (p6 ^ e6 * p7 ^ e7) := by ring
  have hlt := Nat.lt_of_mul_lt_mul_right hprod
  zify [hp6, show s5 ≤ 2 * m5 by omega] at hlt hd5 ⊢
  have hd5z : 2 * (m5 : ℤ) = ↑d5 + ↑s5 := by omega
  have hexp1 : (↑d5 : ℤ) * (↑p6 * ↑p6) + ↑s5 * (↑p6 * ↑p6) - 2 * ↑m5 =
      2 * ↑m5 * ((↑p6 - 1) * (↑p6 + 1)) := by rw [hd5z]; ring
  have hexp2 : (↑s5 : ℤ) * (↑p6 * ↑p6) + 2 * ↑s5 * ↑p6 = ↑s5 * (↑p6 * (↑p6 + 2)) := by ring
  linarith

lemma p6_le_two_s5_div_d5 {m5 s5 d5 p6 : ℕ}
    (hslt : s5 < 2 * m5) (hd5 : d5 = 2 * m5 - s5)
    (hp6 : 1 ≤ p6) (_hsd : s5 < d5 * p6)
    (hquad : d5 * p6 * p6 < 2 * s5 * p6 + 2 * m5) :
    p6 ≤ 2 * s5 / d5 + 1 := by
  have hdpos : 0 < d5 := by omega
  by_contra hge
  have hp6ge : 2 * s5 / d5 + 2 ≤ p6 := by omega
  have hq : 2 * s5 < d5 * (2 * s5 / d5 + 1) := Nat.lt_mul_div_succ (2 * s5) hdpos
  have h1 : 2 * s5 + 1 ≤ d5 * (p6 - 1) := by
    have : d5 * (2 * s5 / d5 + 1) ≤ d5 * (p6 - 1) := Nat.mul_le_mul_left d5 (by omega)
    omega
  have h2 : 2 * m5 ≤ d5 * p6 := by
    have : d5 * p6 = d5 * (p6 - 1) + d5 := by
      calc d5 * p6 = d5 * ((p6 - 1) + 1) := by rw [Nat.sub_add_cancel hp6]
        _ = d5 * (p6 - 1) + d5 := by ring
    omega
  have h3 : (2 * s5 + 1) * p6 ≤ d5 * (p6 - 1) * p6 := Nat.mul_le_mul_right p6 h1
  rw [add_mul, one_mul] at h3
  have h4 : d5 * p6 * p6 = d5 * (p6 - 1) * p6 + d5 * p6 := by
    calc d5 * p6 * p6 = d5 * ((p6 - 1) + 1) * p6 := by rw [Nat.sub_add_cancel hp6]
      _ = d5 * (p6 - 1) * p6 + d5 * p6 := by ring
  omega

lemma checkM5_to_checkM6 {m5 s5 p5 evenCaseB p6 e6 p7 e7 : ℕ}
    (hm5 : 1 ≤ m5) (hp5 : 13 ≤ p5) (hslt : s5 < 2 * m5)
    (hp6gt : p5 < p6) (hp6p : p6.Prime) (hp7 : p6 + 2 ≤ p7)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7)
    (hsd : s5 * (1 + p6) < 2 * (m5 * p6))
    (hs6_lt : s5 * ppSigma p6 e6 < 2 * (m5 * p6 ^ e6))
    (hlim : m5 * p6 ^ e6 * p7 ^ e7 < limit10_21)
    (hab : 2 * m5 * p6 ^ e6 * p7 ^ e7 < s5 * ppSigma p6 e6 * ppSigma p7 e7)
    (hG5 : (if evenCaseB == 1 then 6 % Nat.gcd s5 (2 * m5) == 0
            else (2 % Nat.gcd s5 (2 * m5) == 0 || 6 % Nat.gcd s5 (2 * m5) == 0 || 18 % Nat.gcd s5 (2 * m5) == 0)) = true)
    (hok : checkM5 m5 s5 p5 evenCaseB = true) :
    checkM6 (m5 * p6 ^ e6) (s5 * ppSigma p6 e6) p6 evenCaseB = true := by
  have hp6_16020 := checkM5_p6_lt hp7 hab hok
  dsimp only [checkM5] at hok
  rw [Bool.and_eq_true] at hok
  have hrange := hok.2
  simp only [hG5, Bool.not_true, Bool.false_eq_true, ite_false] at hrange
  set d5 := 2 * m5 - s5
  have hd5sum : d5 + s5 = 2 * m5 := by dsimp [d5]; omega
  have hsd' : s5 < d5 * p6 := by
    have hsd1 := hsd
    rw [mul_add, mul_one, ← Nat.mul_assoc 2 m5 p6, ← hd5sum, add_mul] at hsd1
    omega
  have hquad := quad_lt_of_sigma (hslt := hslt) (hd5 := rfl) (by omega) hp7 hab
  have hp6ub := p6_le_two_s5_div_d5 hslt rfl (by omega) hsd' hquad
  have hlo1 : p5 / 30 ≤ p6 / 30 := Nat.div_le_div_right hp6gt.le
  have hlo2 : (s5 / d5) / 30 ≤ p6 / 30 :=
    Nat.div_le_div_right (Nat.div_le_of_le_mul hsd'.le)
  have hlo : max (p5 / 30) ((s5 / d5) / 30) ≤ p6 / 30 := max_le hlo1 hlo2
  have hhi1 : p6 / 30 < 534 := by omega
  have hhi2 : p6 / 30 < (2 * s5 / d5 + 1) / 30 + 1 :=
    calc p6 / 30 ≤ (2 * s5 / d5 + 1) / 30 := Nat.div_le_div_right hp6ub
      _ < (2 * s5 / d5 + 1) / 30 + 1 := Nat.lt_succ_self _
  have hhi : p6 / 30 < min 534 ((2 * s5 / d5 + 1) / 30 + 1) := lt_min hhi1 hhi2
  have hblk := checkRange30_sound m5 s5 p5 d5 evenCaseB p6 e6 p7 e7 hm5 (by omega) hp7 he6 he7 hquad hlim
    10 _ _ hlo hhi hrange
  have hone := checkBlock30_sound hm5 hp5 hp6gt hp6p hp7 he6 he7 hsd' hquad hlim hblk
  exact checkOneP6_sound he6 he7 (by omega) hp7 hlim hs6_lt hone

def checkE5Aux (m4 s4 p5 evenCaseB : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pw5, sg5 =>
    let m5 := m4 * pw5
    let s5 := s4 * sg5
    if m5 * (p5 + 2) * (p5 + 4) ≥ limit10_21 then true
    else if s5 ≥ 2 * m5 then true
    else checkM5 m5 s5 p5 evenCaseB && checkE5Aux m4 s4 p5 evenCaseB fuel (pw5 * p5) (sg5 + pw5 * p5)

lemma checkE5Aux_sound (m4 s4 p5 evenCaseB p6 e5 e6 p7 e7 : ℕ)
    (he5 : 1 ≤ e5) (hp5 : 1 ≤ p5) (hp6 : p5 + 2 ≤ p6) (hp7 : p6 + 2 ≤ p7)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7)
    (hlim : m4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 < limit10_21)
    (hs5_lt : s4 * ppSigma p5 e5 < 2 * (m4 * p5 ^ e5)) :
    ∀ fuel e0, 1 ≤ e0 → e0 ≤ e5 →
      checkE5Aux m4 s4 p5 evenCaseB fuel (p5 ^ e0) (ppSigma p5 e0) = true →
      checkM5 (m4 * p5 ^ e5) (s4 * ppSigma p5 e5) p5 evenCaseB = true := by
  intro fuel
  induction fuel with
  | zero => intro e0 _ _ h; simp [checkE5Aux] at h
  | succ fuel ih =>
    intro e0 he0 hle h
    dsimp only [checkE5Aux] at h
    have hpw : p5 ^ e0 ≤ p5 ^ e5 := Nat.pow_le_pow_right hp5 hle
    have hp6e : p5 + 2 ≤ p6 ^ e6 := by
      calc p5 + 2 ≤ p6 := hp6
        _ = p6 ^ 1 := (pow_one p6).symm
        _ ≤ p6 ^ e6 := Nat.pow_le_pow_right (by omega) he6
    have hp7e : p5 + 4 ≤ p7 ^ e7 := by
      calc p5 + 4 ≤ p6 + 2 := by omega
        _ ≤ p7 := hp7
        _ = p7 ^ 1 := (pow_one p7).symm
        _ ≤ p7 ^ e7 := Nat.pow_le_pow_right (by omega) he7
    have hlim0 : ¬ (m4 * p5 ^ e0 * (p5 + 2) * (p5 + 4) ≥ limit10_21) := by
      have h1 : m4 * p5 ^ e0 * (p5 + 2) * (p5 + 4) ≤ m4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left m4 hpw) hp6e) hp7e
      omega
    have hs0_lt := deficient_prefix_of_le hp5 hle hs5_lt
    have hs0 : ¬ (s4 * ppSigma p5 e0 ≥ 2 * (m4 * p5 ^ e0)) := by omega
    simp only [hlim0, hs0, ite_false, Bool.and_eq_true] at h
    by_cases hEq : e0 = e5
    · subst hEq; exact h.1
    · have hnext1 : p5 ^ e0 * p5 = p5 ^ (e0 + 1) := by rw [pow_succ]
      have hnext2 : ppSigma p5 e0 + p5 ^ (e0 + 1) = ppSigma p5 (e0 + 1) := (ppSigma_succ_top p5 e0).symm
      rw [hnext1, hnext2] at h
      exact ih (e0 + 1) (by omega) (by omega) h.2

def checkE4Aux (m3 s3 p4 p5 e3 : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel + 1, e4, pw4, sg4 =>
    let m4 := m3 * pw4
    let s4 := s3 * sg4
    if m4 * p5 * (p5 + 2) * (p5 + 4) ≥ limit10_21 then true
    else
      let ok4 :=
        if e3 == 2 && p4 == 17 && e4 % 2 == 1 then true
        else if e3 == 2 && p4 != 17 then true
        else
          let evenCaseB := if e3 == 2 then 1 else 0
          checkE5Aux m4 s4 p5 evenCaseB 70 p5 (1 + p5)
      ok4 && checkE4Aux m3 s3 p4 p5 e3 fuel (e4 + 1) (pw4 * p4) (sg4 + pw4 * p4)

lemma checkE4Aux_sound (m3 s3 p4 p5 e3 e4 e5 p6 e6 p7 e7 : ℕ)
    (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6) (he7 : 1 ≤ e7)
    (hp4 : 1 ≤ p4) (hp5 : p4 + 2 ≤ p5) (hp6 : p5 + 2 ≤ p6) (hp7 : p6 + 2 ≤ p7)
    (hlim : m3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 < limit10_21)
    (hs5_lt : s3 * ppSigma p4 e4 * ppSigma p5 e5 < 2 * (m3 * p4 ^ e4 * p5 ^ e5))
    (hnotSkip1 : ¬ (e3 = 2 ∧ p4 = 17 ∧ e4 % 2 = 1))
    (hnotSkip2 : ¬ (e3 = 2 ∧ p4 ≠ 17)) :
    ∀ fuel e0, 1 ≤ e0 → e0 ≤ e4 →
      checkE4Aux m3 s3 p4 p5 e3 fuel e0 (p4 ^ e0) (ppSigma p4 e0) = true →
      checkM5 (m3 * p4 ^ e4 * p5 ^ e5) (s3 * ppSigma p4 e4 * ppSigma p5 e5) p5 (if e3 == 2 then 1 else 0) = true := by
  intro fuel
  induction fuel with
  | zero => intro e0 _ _ h; simp [checkE4Aux] at h
  | succ fuel ih =>
    intro e0 he0 hle h
    dsimp only [checkE4Aux] at h
    have hpw : p4 ^ e0 ≤ p4 ^ e4 := Nat.pow_le_pow_right hp4 hle
    have hp5e : p5 ≤ p5 ^ e5 := by
      calc p5 = p5 ^ 1 := (pow_one p5).symm
        _ ≤ p5 ^ e5 := Nat.pow_le_pow_right (by omega) he5
    have hp6e : p5 + 2 ≤ p6 ^ e6 := by
      calc p5 + 2 ≤ p6 := hp6
        _ = p6 ^ 1 := (pow_one p6).symm
        _ ≤ p6 ^ e6 := Nat.pow_le_pow_right (by omega) he6
    have hp7e : p5 + 4 ≤ p7 ^ e7 := by
      calc p5 + 4 ≤ p6 + 2 := by omega
        _ ≤ p7 := hp7
        _ = p7 ^ 1 := (pow_one p7).symm
        _ ≤ p7 ^ e7 := Nat.pow_le_pow_right (by omega) he7
    have hlim0 : ¬ (m3 * p4 ^ e0 * p5 * (p5 + 2) * (p5 + 4) ≥ limit10_21) := by
      have h1 : m3 * p4 ^ e0 * p5 * (p5 + 2) * (p5 + 4) ≤ m3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left m3 hpw) hp5e) hp6e) hp7e
      omega
    simp only [hlim0, ite_false, Bool.and_eq_true] at h
    by_cases hEq : e0 = e4
    · subst hEq
      have h5 := h.1
      have hsk1 : ¬ (((e3 == 2) = true ∧ (p4 == 17) = true) ∧ (e0 % 2 == 1) = true) := by
        simp only [beq_iff_eq]
        exact fun ⟨⟨h1, h2⟩, h3⟩ => hnotSkip1 ⟨h1, h2, h3⟩
      have hsk2 : ¬ ((e3 == 2) = true ∧ (p4 != 17) = true) := by
        simp only [beq_iff_eq, bne_iff_ne]
        exact fun ⟨h1, h2⟩ => hnotSkip2 ⟨h1, h2⟩
      rw [if_neg hsk1, if_neg hsk2] at h5
      have hinit : checkE5Aux (m3 * p4 ^ e0) (s3 * ppSigma p4 e0) p5 (if e3 == 2 then 1 else 0) 70 p5 (1 + p5) =
          checkE5Aux (m3 * p4 ^ e0) (s3 * ppSigma p4 e0) p5 (if e3 == 2 then 1 else 0) 70 (p5 ^ 1) (ppSigma p5 1) := by
        rw [pow_one, ppSigma_succ, ppSigma_zero, mul_one]
      rw [hinit] at h5
      exact checkE5Aux_sound (m3 * p4 ^ e0) (s3 * ppSigma p4 e0) p5 (if e3 == 2 then 1 else 0)
        p6 e5 e6 p7 e7 he5 (by omega) hp6 hp7 he6 he7 hlim hs5_lt 70 1 le_rfl he5 h5
    · have hnext1 : p4 ^ e0 * p4 = p4 ^ (e0 + 1) := by rw [pow_succ]
      have hnext2 : ppSigma p4 e0 + p4 ^ (e0 + 1) = ppSigma p4 (e0 + 1) := (ppSigma_succ_top p4 e0).symm
      rw [hnext1, hnext2] at h
      exact ih (e0 + 1) (by omega) (by omega) h.2

def checkE3Aux (p4 p5 : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel + 1, e3, pw3, sg3 =>
    let m3 := 189 * pw3
    let s3 := 320 * sg3
    if m3 * p4 * p5 * (p5 + 2) * (p5 + 4) ≥ limit10_21 then true
    else checkE4Aux m3 s3 p4 p5 e3 70 1 p4 (1 + p4) &&
      checkE3Aux p4 p5 fuel (e3 + 2) (pw3 * 169) (sg3 + pw3 * 13 + pw3 * 169)

lemma checkE3Aux_sound (p4 p5 e3 e4 e5 p6 e6 p7 e7 : ℕ)
    (he3_even : Even e3) (he3 : 2 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6) (he7 : 1 ≤ e7)
    (hp4 : 1 ≤ p4) (hp5 : p4 + 2 ≤ p5) (hp6 : p5 + 2 ≤ p6) (hp7 : p6 + 2 ≤ p7)
    (hlim : 189 * 13 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 < limit10_21)
    (hs5_lt : 320 * ppSigma 13 e3 * ppSigma p4 e4 * ppSigma p5 e5 < 2 * (189 * 13 ^ e3 * p4 ^ e4 * p5 ^ e5))
    (hnotSkip1 : ¬ (e3 = 2 ∧ p4 = 17 ∧ e4 % 2 = 1))
    (hnotSkip2 : ¬ (e3 = 2 ∧ p4 ≠ 17)) :
    ∀ fuel e0, Even e0 → 2 ≤ e0 → e0 ≤ e3 →
      checkE3Aux p4 p5 fuel e0 (13 ^ e0) (ppSigma 13 e0) = true →
      checkM5 (189 * 13 ^ e3 * p4 ^ e4 * p5 ^ e5)
        (320 * ppSigma 13 e3 * ppSigma p4 e4 * ppSigma p5 e5) p5 (if e3 == 2 then 1 else 0) = true := by
  intro fuel
  induction fuel with
  | zero => intro e0 _ _ _ h; simp [checkE3Aux] at h
  | succ fuel ih =>
    intro e0 he0ev he02 hle h
    dsimp only [checkE3Aux] at h
    have hpw : 13 ^ e0 ≤ 13 ^ e3 := Nat.pow_le_pow_right (by omega) hle
    have hp4e : p4 ≤ p4 ^ e4 := by
      calc p4 = p4 ^ 1 := (pow_one p4).symm
        _ ≤ p4 ^ e4 := Nat.pow_le_pow_right hp4 he4
    have hp5e : p5 ≤ p5 ^ e5 := by
      calc p5 = p5 ^ 1 := (pow_one p5).symm
        _ ≤ p5 ^ e5 := Nat.pow_le_pow_right (by omega) he5
    have hp6e : p5 + 2 ≤ p6 ^ e6 := by
      calc p5 + 2 ≤ p6 := hp6
        _ = p6 ^ 1 := (pow_one p6).symm
        _ ≤ p6 ^ e6 := Nat.pow_le_pow_right (by omega) he6
    have hp7e : p5 + 4 ≤ p7 ^ e7 := by
      calc p5 + 4 ≤ p6 + 2 := by omega
        _ ≤ p7 := hp7
        _ = p7 ^ 1 := (pow_one p7).symm
        _ ≤ p7 ^ e7 := Nat.pow_le_pow_right (by omega) he7
    have hlim0 : ¬ (189 * 13 ^ e0 * p4 * p5 * (p5 + 2) * (p5 + 4) ≥ limit10_21) := by
      have h1 : 189 * 13 ^ e0 * p4 * p5 * (p5 + 2) * (p5 + 4) ≤
          189 * 13 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul_left 189 hpw) hp4e) hp5e) hp6e) hp7e
      omega
    simp only [hlim0, ite_false, Bool.and_eq_true] at h
    by_cases hEq : e0 = e3
    · subst hEq
      have h4 := h.1
      have hinit : checkE4Aux (189 * 13 ^ e0) (320 * ppSigma 13 e0) p4 p5 e0 70 1 p4 (1 + p4) =
          checkE4Aux (189 * 13 ^ e0) (320 * ppSigma 13 e0) p4 p5 e0 70 1 (p4 ^ 1) (ppSigma p4 1) := by
        rw [pow_one, ppSigma_succ, ppSigma_zero, mul_one]
      rw [hinit] at h4
      exact checkE4Aux_sound (189 * 13 ^ e0) (320 * ppSigma 13 e0) p4 p5 e0 e4 e5 p6 e6 p7 e7
        he4 he5 he6 he7 hp4 hp5 hp6 hp7 hlim hs5_lt hnotSkip1 hnotSkip2 70 1 le_rfl he4 h4
    · have hlt2 : e0 + 2 ≤ e3 := by
        rcases he0ev with ⟨k, rfl⟩
        rcases he3_even with ⟨m, rfl⟩
        omega
      have hnext1 : 13 ^ e0 * 169 = 13 ^ (e0 + 2) := by rw [pow_add]; norm_num
      have hnext2 : ppSigma 13 e0 + 13 ^ e0 * 13 + 13 ^ (e0 + 2) = ppSigma 13 (e0 + 2) := by
        rw [← hnext1]; simpa using (ppSigma_add_two 13 e0).symm
      rw [hnext1, hnext2] at h
      have hev2 : Even (e0 + 2) := by
        rcases he0ev with ⟨k, rfl⟩
        exact ⟨k + 1, by ring⟩
      exact ih (e0 + 2) hev2 (by omega) hlt2 h.2

def checkP4P5List (p4 : ℕ) (p5s : List ℕ) : Bool :=
  allList p5s fun p5 =>
    if p5 ≤ p4 then true
    else checkE3Aux p4 p5 35 2 169 183

lemma checkP4P5List_sound {p4 : ℕ} {p5s : List ℕ}
    (hok : checkP4P5List p4 p5s = true)
    {p5 e3 e4 e5 p6 e6 p7 e7 : ℕ} (hp5mem : p5 ∈ p5s)
    (he3_even : Even e3) (he3 : 2 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6) (he7 : 1 ≤ e7)
    (hp4 : 1 ≤ p4) (hp5 : p4 + 2 ≤ p5) (hp6 : p5 + 2 ≤ p6) (hp7 : p6 + 2 ≤ p7)
    (hlim : 189 * 13 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 < limit10_21)
    (hs5_lt : 320 * ppSigma 13 e3 * ppSigma p4 e4 * ppSigma p5 e5 < 2 * (189 * 13 ^ e3 * p4 ^ e4 * p5 ^ e5))
    (hnotSkip1 : ¬ (e3 = 2 ∧ p4 = 17 ∧ e4 % 2 = 1))
    (hnotSkip2 : ¬ (e3 = 2 ∧ p4 ≠ 17)) :
    checkM5 (189 * 13 ^ e3 * p4 ^ e4 * p5 ^ e5)
      (320 * ppSigma 13 e3 * ppSigma p4 e4 * ppSigma p5 e5) p5 (if e3 == 2 then 1 else 0) = true := by
  have h5 := allList_sound hok p5 hp5mem
  have hgt : ¬ (p5 ≤ p4) := by omega
  simp only [hgt, ite_false] at h5
  have hp13 : (169 : ℕ) = 13 ^ 2 := by norm_num
  have hs13 : (183 : ℕ) = ppSigma 13 2 := by decide
  rw [hp13, hs13] at h5
  exact checkE3Aux_sound p4 p5 e3 e4 e5 p6 e6 p7 e7 he3_even he3 he4 he5 he6 he7
    hp4 hp5 hp6 hp7 hlim hs5_lt hnotSkip1 hnotSkip2 35 2 ⟨1, rfl⟩ le_rfl he3 h5

end Checker
-- Continuation of Checker + Bounds + OMA.solution

lemma ppSigma_odd_dvd_one_add {p : ℕ} : ∀ k, (1 + p) ∣ ppSigma p (2 * k + 1) := by
  intro k
  induction k with
  | zero =>
    have : ppSigma p 1 = 1 + p := by rw [ppSigma_succ, ppSigma_zero]; ring
    simpa using dvd_of_eq this.symm
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, ppSigma_add_two]
    have hsplit : p ^ (2 * k + 1) * p + p ^ (2 * k + 1) * (p * p) =
        (p ^ (2 * k + 1) * p) * (1 + p) := by ring
    rw [Nat.add_assoc, hsplit]
    exact dvd_add ih (dvd_mul_left _ _)

def checkP6BdE5 (m4 s4 p5 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pw5, sg5 =>
    let m5 := m4 * pw5
    let s5 := s4 * sg5
    if m5 * (p5 + 2) * (p5 + 4) ≥ limit10_21 then true
    else if s5 ≥ 2 * m5 then true
    else decide (s5 * 25000 * 25002 < 2 * m5 * 24999 * 25001) &&
      checkP6BdE5 m4 s4 p5 fuel (pw5 * p5) (sg5 + pw5 * p5)

lemma checkP6BdE5_sound (m4 s4 p5 p6 e5 e6 p7 e7 : ℕ)
    (he5 : 1 ≤ e5) (hp5 : 1 ≤ p5) (hp6 : p5 + 2 ≤ p6) (hp7 : p6 + 2 ≤ p7)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7)
    (hlim : m4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 < limit10_21)
    (hs5_lt : s4 * ppSigma p5 e5 < 2 * (m4 * p5 ^ e5))
    (hab : 2 * (m4 * p5 ^ e5) * p6 ^ e6 * p7 ^ e7 < s4 * ppSigma p5 e5 * ppSigma p6 e6 * ppSigma p7 e7) :
    ∀ fuel e0, 1 ≤ e0 → e0 ≤ e5 →
      checkP6BdE5 m4 s4 p5 fuel (p5 ^ e0) (ppSigma p5 e0) = true → p6 < 25000 := by
  intro fuel
  induction fuel with
  | zero => intro e0 _ _ h; simp [checkP6BdE5] at h
  | succ fuel ih =>
    intro e0 he0 hle h
    dsimp only [checkP6BdE5] at h
    have hpw : p5 ^ e0 ≤ p5 ^ e5 := Nat.pow_le_pow_right hp5 hle
    have hp6e : p5 + 2 ≤ p6 ^ e6 := by
      calc p5 + 2 ≤ p6 := hp6
        _ = p6 ^ 1 := (pow_one p6).symm
        _ ≤ p6 ^ e6 := Nat.pow_le_pow_right (by omega) he6
    have hp7e : p5 + 4 ≤ p7 ^ e7 := by
      calc p5 + 4 ≤ p6 + 2 := by omega
        _ ≤ p7 := hp7
        _ = p7 ^ 1 := (pow_one p7).symm
        _ ≤ p7 ^ e7 := Nat.pow_le_pow_right (by omega) he7
    have hlim0 : ¬ (m4 * p5 ^ e0 * (p5 + 2) * (p5 + 4) ≥ limit10_21) := by
      have : m4 * p5 ^ e0 * (p5 + 2) * (p5 + 4) ≤ m4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left m4 hpw) hp6e) hp7e
      omega
    have hs0_lt := deficient_prefix_of_le hp5 hle hs5_lt
    have hs0 : ¬ (s4 * ppSigma p5 e0 ≥ 2 * (m4 * p5 ^ e0)) := by omega
    simp only [hlim0, hs0, ite_false, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hEq : e0 = e5
    · subst hEq
      have hbd : s4 * ppSigma p5 e0 * 25000 * (25000 + 2) <
          2 * (m4 * p5 ^ e0) * (25000 - 1) * (25000 + 1) := by nlinarith [h.1]
      have hab' : 2 * (m4 * p5 ^ e0) * p6 ^ e6 * p7 ^ e7 <
          (s4 * ppSigma p5 e0) * ppSigma p6 e6 * ppSigma p7 e7 := by nlinarith
      exact p6_lt_of_sigma_bound (P := 25000) (by omega) hp7 hbd hab'
    · have hnext1 : p5 ^ e0 * p5 = p5 ^ (e0 + 1) := by rw [pow_succ]
      have hnext2 : ppSigma p5 e0 + p5 ^ (e0 + 1) = ppSigma p5 (e0 + 1) := (ppSigma_succ_top p5 e0).symm
      rw [hnext1, hnext2] at h
      exact ih (e0 + 1) (by omega) (by omega) h.2

def checkP6BdE4 (m3 s3 p4 p5 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pw4, sg4 =>
    let m4 := m3 * pw4
    let s4 := s3 * sg4
    if m4 * p5 * (p5 + 2) * (p5 + 4) ≥ limit10_21 then true
    else checkP6BdE5 m4 s4 p5 70 p5 (1 + p5) &&
      checkP6BdE4 m3 s3 p4 p5 fuel (pw4 * p4) (sg4 + pw4 * p4)

lemma checkP6BdE4_sound (m3 s3 p4 p5 e4 e5 p6 e6 p7 e7 : ℕ)
    (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6) (he7 : 1 ≤ e7)
    (hp4 : 1 ≤ p4) (hp5 : p4 + 2 ≤ p5) (hp6 : p5 + 2 ≤ p6) (hp7 : p6 + 2 ≤ p7)
    (hlim : m3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 < limit10_21)
    (hs5_lt : s3 * ppSigma p4 e4 * ppSigma p5 e5 < 2 * (m3 * p4 ^ e4 * p5 ^ e5))
    (hab : 2 * (m3 * p4 ^ e4 * p5 ^ e5) * p6 ^ e6 * p7 ^ e7 <
        s3 * ppSigma p4 e4 * ppSigma p5 e5 * ppSigma p6 e6 * ppSigma p7 e7) :
    ∀ fuel e0, 1 ≤ e0 → e0 ≤ e4 →
      checkP6BdE4 m3 s3 p4 p5 fuel (p4 ^ e0) (ppSigma p4 e0) = true → p6 < 25000 := by
  intro fuel
  induction fuel with
  | zero => intro e0 _ _ h; simp [checkP6BdE4] at h
  | succ fuel ih =>
    intro e0 he0 hle h
    dsimp only [checkP6BdE4] at h
    have hpw : p4 ^ e0 ≤ p4 ^ e4 := Nat.pow_le_pow_right hp4 hle
    have hp5e : p5 ≤ p5 ^ e5 := by
      calc p5 = p5 ^ 1 := (pow_one p5).symm
        _ ≤ p5 ^ e5 := Nat.pow_le_pow_right (by omega) he5
    have hp6e : p5 + 2 ≤ p6 ^ e6 := by
      calc p5 + 2 ≤ p6 := hp6
        _ = p6 ^ 1 := (pow_one p6).symm
        _ ≤ p6 ^ e6 := Nat.pow_le_pow_right (by omega) he6
    have hp7e : p5 + 4 ≤ p7 ^ e7 := by
      calc p5 + 4 ≤ p6 + 2 := by omega
        _ ≤ p7 := hp7
        _ = p7 ^ 1 := (pow_one p7).symm
        _ ≤ p7 ^ e7 := Nat.pow_le_pow_right (by omega) he7
    have hlim0 : ¬ (m3 * p4 ^ e0 * p5 * (p5 + 2) * (p5 + 4) ≥ limit10_21) := by
      have : m3 * p4 ^ e0 * p5 * (p5 + 2) * (p5 + 4) ≤ m3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left m3 hpw) hp5e) hp6e) hp7e
      omega
    simp only [hlim0, ite_false, Bool.and_eq_true] at h
    by_cases hEq : e0 = e4
    · subst hEq
      have h5 := h.1
      have hinit : checkP6BdE5 (m3 * p4 ^ e0) (s3 * ppSigma p4 e0) p5 70 p5 (1 + p5) =
          checkP6BdE5 (m3 * p4 ^ e0) (s3 * ppSigma p4 e0) p5 70 (p5 ^ 1) (ppSigma p5 1) := by
        rw [pow_one, ppSigma_succ, ppSigma_zero, mul_one]
      rw [hinit] at h5
      have hs5' : s3 * ppSigma p4 e0 * ppSigma p5 e5 < 2 * (m3 * p4 ^ e0 * p5 ^ e5) := hs5_lt
      exact checkP6BdE5_sound (m3 * p4 ^ e0) (s3 * ppSigma p4 e0) p5 p6 e5 e6 p7 e7
        he5 (by omega) hp6 hp7 he6 he7 hlim hs5' hab 70 1 le_rfl he5 h5
    · have hnext1 : p4 ^ e0 * p4 = p4 ^ (e0 + 1) := by rw [pow_succ]
      have hnext2 : ppSigma p4 e0 + p4 ^ (e0 + 1) = ppSigma p4 (e0 + 1) := (ppSigma_succ_top p4 e0).symm
      rw [hnext1, hnext2] at h
      exact ih (e0 + 1) (by omega) (by omega) h.2

def checkP6BdE3 (p4 p5 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pw3, sg3 =>
    let m3 := 189 * pw3
    let s3 := 320 * sg3
    if m3 * p4 * p5 * (p5 + 2) * (p5 + 4) ≥ limit10_21 then true
    else checkP6BdE4 m3 s3 p4 p5 70 p4 (1 + p4) &&
      checkP6BdE3 p4 p5 fuel (pw3 * 169) (sg3 + pw3 * 13 + pw3 * 169)

lemma checkP6BdE3_sound (p4 p5 e3 e4 e5 p6 e6 p7 e7 : ℕ)
    (he3_odd : Odd e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6) (he7 : 1 ≤ e7)
    (hp4 : 1 ≤ p4) (hp5 : p4 + 2 ≤ p5) (hp6 : p5 + 2 ≤ p6) (hp7 : p6 + 2 ≤ p7)
    (hlim : 189 * 13 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 < limit10_21)
    (hs5_lt : 320 * ppSigma 13 e3 * ppSigma p4 e4 * ppSigma p5 e5 < 2 * (189 * 13 ^ e3 * p4 ^ e4 * p5 ^ e5))
    (hab : 2 * (189 * 13 ^ e3 * p4 ^ e4 * p5 ^ e5) * p6 ^ e6 * p7 ^ e7 <
        320 * ppSigma 13 e3 * ppSigma p4 e4 * ppSigma p5 e5 * ppSigma p6 e6 * ppSigma p7 e7) :
    ∀ fuel e0, Odd e0 → e0 ≤ e3 →
      checkP6BdE3 p4 p5 fuel (13 ^ e0) (ppSigma 13 e0) = true → p6 < 25000 := by
  intro fuel
  induction fuel with
  | zero => intro e0 _ _ h; simp [checkP6BdE3] at h
  | succ fuel ih =>
    intro e0 he0odd hle h
    dsimp only [checkP6BdE3] at h
    have hpw : 13 ^ e0 ≤ 13 ^ e3 := Nat.pow_le_pow_right (by omega) hle
    have hp4e : p4 ≤ p4 ^ e4 := by
      calc p4 = p4 ^ 1 := (pow_one p4).symm
        _ ≤ p4 ^ e4 := Nat.pow_le_pow_right hp4 he4
    have hp5e : p5 ≤ p5 ^ e5 := by
      calc p5 = p5 ^ 1 := (pow_one p5).symm
        _ ≤ p5 ^ e5 := Nat.pow_le_pow_right (by omega) he5
    have hp6e : p5 + 2 ≤ p6 ^ e6 := by
      calc p5 + 2 ≤ p6 := hp6
        _ = p6 ^ 1 := (pow_one p6).symm
        _ ≤ p6 ^ e6 := Nat.pow_le_pow_right (by omega) he6
    have hp7e : p5 + 4 ≤ p7 ^ e7 := by
      calc p5 + 4 ≤ p6 + 2 := by omega
        _ ≤ p7 := hp7
        _ = p7 ^ 1 := (pow_one p7).symm
        _ ≤ p7 ^ e7 := Nat.pow_le_pow_right (by omega) he7
    have hlim0 : ¬ (189 * 13 ^ e0 * p4 * p5 * (p5 + 2) * (p5 + 4) ≥ limit10_21) := by
      have : 189 * 13 ^ e0 * p4 * p5 * (p5 + 2) * (p5 + 4) ≤
          189 * 13 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul_left 189 hpw) hp4e) hp5e) hp6e) hp7e
      omega
    simp only [hlim0, ite_false, Bool.and_eq_true] at h
    by_cases hEq : e0 = e3
    · subst hEq
      have h4 := h.1
      have hinit : checkP6BdE4 (189 * 13 ^ e0) (320 * ppSigma 13 e0) p4 p5 70 p4 (1 + p4) =
          checkP6BdE4 (189 * 13 ^ e0) (320 * ppSigma 13 e0) p4 p5 70 (p4 ^ 1) (ppSigma p4 1) := by
        rw [pow_one, ppSigma_succ, ppSigma_zero, mul_one]
      rw [hinit] at h4
      exact checkP6BdE4_sound (189 * 13 ^ e0) (320 * ppSigma 13 e0) p4 p5 e4 e5 p6 e6 p7 e7
        he4 he5 he6 he7 hp4 hp5 hp6 hp7 hlim hs5_lt hab 70 1 le_rfl he4 h4
    · have hlt2 : e0 + 2 ≤ e3 := by
        rcases he0odd with ⟨k, rfl⟩
        rcases he3_odd with ⟨m, rfl⟩
        omega
      have hnext1 : 13 ^ e0 * 169 = 13 ^ (e0 + 2) := by rw [pow_add]; norm_num
      have hnext2 : ppSigma 13 e0 + 13 ^ e0 * 13 + 13 ^ (e0 + 2) = ppSigma 13 (e0 + 2) := by
        rw [← hnext1]; simpa using (ppSigma_add_two 13 e0).symm
      rw [hnext1, hnext2] at h
      have hodd2 : Odd (e0 + 2) := by
        rcases he0odd with ⟨k, rfl⟩
        exact ⟨k + 1, by ring⟩
      exact ih (e0 + 2) hodd2 hlt2 h.2

def allP4List : List ℕ := [17, 19, 23, 29, 31, 37, 41]
def allP5List : List ℕ := [19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109]

def checkOddP6Bd : Bool :=
  allList allP4List fun p4 =>
    allList allP5List fun p5 =>
      if p5 ≤ p4 then true
      else checkP6BdE3 p4 p5 35 13 14 &&
           checkP6BdE4 (189 * 169) (320 * 183) p4 p5 70 p4 (1 + p4)

lemma checkOddP6Bd_sound {p4 p5 e3 e4 e5 p6 e6 p7 e7 : ℕ}
    (hok : checkOddP6Bd = true)
    (hp4mem : p4 ∈ allP4List) (hp5mem : p5 ∈ allP5List)
    (he3 : 1 ≤ e3) (he3_cond : Odd e3 ∨ e3 = 2)
    (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6) (he7 : 1 ≤ e7)
    (hp4 : 1 ≤ p4) (hp5 : p4 + 2 ≤ p5) (hp6 : p5 + 2 ≤ p6) (hp7 : p6 + 2 ≤ p7)
    (hlim : 189 * 13 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 < limit10_21)
    (hs5_lt : 320 * ppSigma 13 e3 * ppSigma p4 e4 * ppSigma p5 e5 < 2 * (189 * 13 ^ e3 * p4 ^ e4 * p5 ^ e5))
    (hab : 2 * (189 * 13 ^ e3 * p4 ^ e4 * p5 ^ e5) * p6 ^ e6 * p7 ^ e7 <
        320 * ppSigma 13 e3 * ppSigma p4 e4 * ppSigma p5 e5 * ppSigma p6 e6 * ppSigma p7 e7) :
    p6 < 25000 := by
  have h1 := allList_sound (allList_sound hok p4 hp4mem) p5 hp5mem
  have hgt : ¬ (p5 ≤ p4) := by omega
  simp only [hgt, ite_false, Bool.and_eq_true] at h1
  rcases he3_cond with he3_odd | rfl
  · have hp13 : (13 : ℕ) = 13 ^ 1 := (pow_one 13).symm
    have hs13 : (14 : ℕ) = ppSigma 13 1 := by decide
    have h3 := h1.1
    rw [hp13, hs13] at h3
    exact checkP6BdE3_sound p4 p5 e3 e4 e5 p6 e6 p7 e7 he3_odd he4 he5 he6 he7
      hp4 hp5 hp6 hp7 hlim hs5_lt hab 35 1 ⟨0, by ring⟩ he3 h3
  · have h4 := h1.2
    have hinit : checkP6BdE4 (189 * 169) (320 * 183) p4 p5 70 p4 (1 + p4) =
        checkP6BdE4 (189 * 13 ^ 2) (320 * ppSigma 13 2) p4 p5 70 (p4 ^ 1) (ppSigma p4 1) := by
      rw [show (189 * 169 : ℕ) = 189 * 13 ^ 2 by norm_num,
          show (320 * 183 : ℕ) = 320 * ppSigma 13 2 by decide,
          pow_one, ppSigma_succ p4 0, ppSigma_zero p4, mul_one]
    rw [hinit] at h4
    exact checkP6BdE4_sound (189 * 13 ^ 2) (320 * ppSigma 13 2) p4 p5 e4 e5 p6 e6 p7 e7
      he4 he5 he6 he7 hp4 hp5 hp6 hp7 hlim hs5_lt hab 70 1 le_rfl he4 h4

section Bounds

lemma primes_43_59 : ∀ x < 59, 43 < x → x.Prime → x = 47 ∨ x = 53 := by decide
lemma primes_113_131 : ∀ x < 131, 113 < x → x.Prime → x = 127 := by decide
lemma all_primes_17_41 : ∀ p ≤ 41, 17 ≤ p → p.Prime → p ∈ allP4List := by decide
lemma all_primes_19_109 : ∀ p ≤ 109, 19 ≤ p → p.Prime → p ∈ allP5List := by decide

lemma bound_p4_le_41 {e3 e4 e5 e6 e7 p4 p5 p6 p7 : ℕ}
    (hp4p : p4.Prime) (hp5p : p5.Prime) (hp6p : p6.Prime) (hp7p : p7.Prime)
    (hp45 : p4 < p5) (hp56 : p5 < p6) (hp67 : p6 < p7)
    (hab : 2 * (189 * 13 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) <
        320 * ppSigma 13 e3 * ppSigma p4 e4 * ppSigma p5 e5 * ppSigma p6 e6 * ppSigma p7 e7) :
    p4 ≤ 41 := by
  by_contra hgt
  have hp4_43 : 43 ≤ p4 := by
    have : 42 ≤ p4 := by omega
    by_cases h42 : p4 = 42
    · subst h42; exact absurd hp4p (by decide)
    · omega
  have hge58 : ∀ x, 43 < x → x.Prime → 47 ≤ x := by
    intro x hx hxp
    by_cases hx59 : x < 59
    · rcases primes_43_59 x hx59 hx hxp with rfl | rfl <;> omega
    · omega
  have hp5_47 : 47 ≤ p5 := hge58 p5 (by omega) hp5p
  have hp6_53 : 53 ≤ p6 := by
    by_cases hx59 : p6 < 59
    · rcases primes_43_59 p6 (by omega) (by omega) hp6p with h | h <;> omega
    · omega
  have hp7_59 : 59 ≤ p7 := by
    by_cases hx59 : p7 < 59
    · rcases primes_43_59 p7 hx59 (by omega) hp7p with h | h <;> omega
    · omega
  have h3 := ppSigma_mul_pred_lt (p := 13) (e := e3) (by omega)
  have h4 := ppSigma_mul_bound_lt (P0 := 43) (e := e4) (by omega) hp4_43
  have h5 := ppSigma_mul_bound_lt (P0 := 47) (e := e5) (by omega) hp5_47
  have h6 := ppSigma_mul_bound_lt (P0 := 53) (e := e6) (by omega) hp6_53
  have h7 := ppSigma_mul_bound_lt (P0 := 59) (e := e7) (by omega) hp7_59
  have hmul : (12 * 42 * 46 * 52 * 58) * (320 * ppSigma 13 e3 * ppSigma p4 e4 * ppSigma p5 e5 * ppSigma p6 e6 * ppSigma p7 e7) <
      (13 * 43 * 47 * 53 * 59 * 320) * (13 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) := by
    calc (12 * 42 * 46 * 52 * 58) * (320 * ppSigma 13 e3 * ppSigma p4 e4 * ppSigma p5 e5 * ppSigma p6 e6 * ppSigma p7 e7)
        = 320 * ((12 * ppSigma 13 e3) * (42 * ppSigma p4 e4) * (46 * ppSigma p5 e5) * (52 * ppSigma p6 e6) * (58 * ppSigma p7 e7)) := by ring
      _ < 320 * ((13 * 13 ^ e3) * (43 * p4 ^ e4) * (47 * p5 ^ e5) * (53 * p6 ^ e6) * (59 * p7 ^ e7)) := by
          gcongr
      _ = (13 * 43 * 47 * 53 * 59 * 320) * (13 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) := by ring
  have hc : 13 * 43 * 47 * 53 * 59 * 320 < 2 * 189 * (12 * 42 * 46 * 52 * 58) := by norm_num
  have hpos : 1 ≤ 13 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 := by
    have : 0 < 13 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 := by positivity
    omega
  nlinarith

lemma bound_p5_le_109 {e3 e4 e5 e6 e7 p4 p5 p6 p7 : ℕ}
    (hp4_17 : 17 ≤ p4) (hp5p : p5.Prime) (hp6p : p6.Prime) (hp7p : p7.Prime)
    (hp56 : p5 < p6) (hp67 : p6 < p7)
    (hab : 2 * (189 * 13 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) <
        320 * ppSigma 13 e3 * ppSigma p4 e4 * ppSigma p5 e5 * ppSigma p6 e6 * ppSigma p7 e7) :
    p5 ≤ 109 := by
  by_contra hgt
  have hp5_113 : 113 ≤ p5 := by
    have h110 : ∀ x ≤ 112, 110 ≤ x → ¬ x.Prime := by decide
    by_cases hlt : p5 ≤ 112
    · exact absurd hp5p (h110 p5 hlt (by omega))
    · omega
  have hp6_127 : 127 ≤ p6 := by
    by_cases hx131 : p6 < 131
    · have := primes_113_131 p6 hx131 (by omega) hp6p
      omega
    · omega
  have hp7_131 : 131 ≤ p7 := by
    by_cases hx131 : p7 < 131
    · have := primes_113_131 p7 hx131 (by omega) hp7p
      omega
    · omega
  have h3 := ppSigma_mul_pred_lt (p := 13) (e := e3) (by omega)
  have h4 := ppSigma_mul_bound_lt (P0 := 17) (e := e4) (by omega) hp4_17
  have h5 := ppSigma_mul_bound_lt (P0 := 113) (e := e5) (by omega) hp5_113
  have h6 := ppSigma_mul_bound_lt (P0 := 127) (e := e6) (by omega) hp6_127
  have h7 := ppSigma_mul_bound_lt (P0 := 131) (e := e7) (by omega) hp7_131
  have hmul : (12 * 16 * 112 * 126 * 130) *
      (320 * ppSigma 13 e3 * ppSigma p4 e4 * ppSigma p5 e5 * ppSigma p6 e6 * ppSigma p7 e7) <
      (13 * 17 * 113 * 127 * 131 * 320) * (13 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) := by
    calc (12 * 16 * 112 * 126 * 130) *
          (320 * ppSigma 13 e3 * ppSigma p4 e4 * ppSigma p5 e5 * ppSigma p6 e6 * ppSigma p7 e7)
        = 320 * ((12 * ppSigma 13 e3) * (16 * ppSigma p4 e4) * (112 * ppSigma p5 e5) *
            (126 * ppSigma p6 e6) * (130 * ppSigma p7 e7)) := by ring
      _ < 320 * ((13 * 13 ^ e3) * (17 * p4 ^ e4) * (113 * p5 ^ e5) * (127 * p6 ^ e6) * (131 * p7 ^ e7)) := by
          gcongr
      _ = (13 * 17 * 113 * 127 * 131 * 320) * (13 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) := by ring
  have hc : 13 * 17 * 113 * 127 * 131 * 320 < 2 * 189 * (12 * 16 * 112 * 126 * 130) := by norm_num
  have hpos : 1 ≤ 13 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 := by
    have : 0 < 13 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 := by positivity
    omega
  nlinarith

lemma not_17_le23 {e3 e4 e5 p5 : ℕ}
    (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (hp5pos : 1 ≤ p5) (hp5le : p5 ≤ 23)
    (hs5_lt : 320 * ppSigma 13 e3 * ppSigma 17 e4 * ppSigma p5 e5 < 2 * (189 * 13 ^ e3 * 17 ^ e4 * p5 ^ e5)) :
    False := by
  have h3 := ppSigma_ge_one_add_inv (p := 13) he3
  have h4 := ppSigma_ge_one_add_inv (p := 17) he4
  have h5 := ppSigma_ge_one_add_inv (p := p5) he5
  have h5' : 24 * p5 ^ e5 ≤ 23 * ppSigma p5 e5 := by
    have hpow : p5 ^ e5 = p5 * p5 ^ (e5 - 1) := by
      have : e5 = (e5 - 1) + 1 := (Nat.sub_add_cancel he5).symm
      calc p5 ^ e5 = p5 ^ ((e5 - 1) + 1) := by rw [← this]
        _ = p5 * p5 ^ (e5 - 1) := by rw [Nat.pow_succ']
    have hmul : 24 * p5 ≤ 23 * (p5 + 1) := by omega
    calc 24 * p5 ^ e5 = (24 * p5) * p5 ^ (e5 - 1) := by rw [hpow]; ring
      _ ≤ (23 * (p5 + 1)) * p5 ^ (e5 - 1) := Nat.mul_le_mul_right _ hmul
      _ = 23 * ((p5 + 1) * p5 ^ (e5 - 1)) := by ring
      _ ≤ 23 * ppSigma p5 e5 := Nat.mul_le_mul_left 23 h5
  have hs34 : (320 * 14 * 18 * 24) * (13 ^ (e3 - 1) * 17 ^ (e4 - 1) * p5 ^ e5) ≤
      23 * (320 * ppSigma 13 e3 * ppSigma 17 e4 * ppSigma p5 e5) := by
    calc (320 * 14 * 18 * 24) * (13 ^ (e3 - 1) * 17 ^ (e4 - 1) * p5 ^ e5)
        = 320 * (14 * 13 ^ (e3 - 1)) * (18 * 17 ^ (e4 - 1)) * (24 * p5 ^ e5) := by ring
      _ ≤ 320 * ppSigma 13 e3 * ppSigma 17 e4 * (23 * ppSigma p5 e5) := by gcongr
      _ = 23 * (320 * ppSigma 13 e3 * ppSigma 17 e4 * ppSigma p5 e5) := by ring
  have hm : 2 * (189 * 13 ^ e3 * 17 ^ e4 * p5 ^ e5) =
      (2 * 189 * 13 * 17) * (13 ^ (e3 - 1) * 17 ^ (e4 - 1) * p5 ^ e5) := by
    have he3' : e3 = (e3 - 1) + 1 := (Nat.sub_add_cancel he3).symm
    have he4' : e4 = (e4 - 1) + 1 := (Nat.sub_add_cancel he4).symm
    have h13 : 13 ^ e3 = 13 * 13 ^ (e3 - 1) := by
      conv_lhs => rw [he3', Nat.pow_succ']
    have h17 : 17 ^ e4 = 17 * 17 ^ (e4 - 1) := by
      conv_lhs => rw [he4', Nat.pow_succ']
    rw [h13, h17]; ring
  have hc : 23 * (2 * 189 * 13 * 17) ≤ 320 * 14 * 18 * 24 := by norm_num
  have hpos : 0 < 13 ^ (e3 - 1) * 17 ^ (e4 - 1) * p5 ^ e5 := by positivity
  nlinarith

lemma u3_and_ratio {e3 : ℕ} (he3 : 1 ≤ e3) :
    2023 ≤ 320 * ppSigma 13 e3 - 189 * 13 ^ e3 ∧
    20 * (189 * 13 ^ e3) ≤ 11 * (320 * ppSigma 13 e3) ∧
    4480 ≤ 320 * ppSigma 13 e3 := by
  have h3 := ppSigma_ge_one_add_inv (p := 13) he3
  have he3' : 13 ^ e3 = 13 * 13 ^ (e3 - 1) := by
    have hsub : e3 = (e3 - 1) + 1 := (Nat.sub_add_cancel he3).symm
    conv_lhs => rw [hsub, Nat.pow_succ']
  have hpos : 1 ≤ 13 ^ (e3 - 1) := Nat.one_le_pow _ _ (by omega)
  have h1 : 2023 * 13 ^ (e3 - 1) ≤ 320 * ppSigma 13 e3 - 189 * 13 ^ e3 := by
    have ha : 320 * (14 * 13 ^ (e3 - 1)) ≤ 320 * ppSigma 13 e3 := Nat.mul_le_mul_left 320 h3
    rw [he3']
    omega
  have h2 : 20 * (189 * 13 ^ e3) ≤ 11 * (320 * ppSigma 13 e3) := by
    have ha : 320 * (14 * 13 ^ (e3 - 1)) ≤ 320 * ppSigma 13 e3 := Nat.mul_le_mul_left 320 h3
    rw [he3']
    nlinarith
  have h4 : 4480 ≤ 320 * ppSigma 13 e3 := by
    have ha : 320 * (14 * 13 ^ (e3 - 1)) ≤ 320 * ppSigma 13 e3 := Nat.mul_le_mul_left 320 h3
    nlinarith
  exact ⟨by nlinarith, h2, h4⟩

lemma u6_bound_3_p7 {m6 s6 U6 p7 e7 : ℕ}
    (h1 : 20 * m6 ≤ 11 * s6) (h2 : 45 * s6 ≤ 100 * U6) (h3 : 58560 ≤ s6)
    (hd6 : 10 ≤ 2 * m6 - s6) (hslt : s6 < 2 * m6)
    (hp7 : 2 ≤ p7)
    (hab : 2 * m6 * p7 ^ e7 < s6 * ppSigma p7 e7) :
    3 * p7 + 38 ≤ U6 := by
  have hpp := ppSigma_mul_pred_lt (e := e7) (by omega : 1 ≤ p7)
  have hp7pos : 0 < p7 ^ e7 := pow_pos (by omega : 0 < p7) e7
  have hmul : 2 * m6 * (p7 - 1) * p7 ^ e7 < s6 * p7 * p7 ^ e7 := by
    calc 2 * m6 * (p7 - 1) * p7 ^ e7 = (p7 - 1) * (2 * m6 * p7 ^ e7) := by ring
      _ < (p7 - 1) * (s6 * ppSigma p7 e7) := Nat.mul_lt_mul_of_pos_left hab (by omega)
      _ = s6 * ((p7 - 1) * ppSigma p7 e7) := by ring
      _ < s6 * (p7 * p7 ^ e7) := Nat.mul_lt_mul_of_pos_left hpp (by omega)
      _ = s6 * p7 * p7 ^ e7 := by ring
  have hlt : 2 * m6 * (p7 - 1) < s6 * p7 := Nat.lt_of_mul_lt_mul_right hmul
  have hd_p7 : (2 * m6 - s6) * p7 < 2 * m6 := by
    zify [show 1 ≤ p7 by omega, show s6 ≤ 2 * m6 by omega] at hlt ⊢
    nlinarith
  have h10a : 10 * p7 ≤ (2 * m6 - s6) * p7 := Nat.mul_le_mul_right p7 hd6
  have h10 : 10 * p7 < 2 * m6 := lt_of_le_of_lt h10a hd_p7
  omega

lemma u7_sub_delta_ge_19 {m3 s3 p4 e4 p5 e5 p6 e6 p7 e7 : ℕ}
    (hm3 : 2457 ≤ m3) (hm3lt : m3 ≤ s3)
    (hp4 : 17 ≤ p4) (hp5 : 19 ≤ p5) (hp6 : 23 ≤ p6) (hp7 : 29 ≤ p7)
    (h2m7 : 2 * (m3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) ≤
      s3 * ppSigma p4 e4 * ppSigma p5 e5 * ppSigma p6 e6 * ppSigma p7 e7) :
    let P4 := ppSigma p4 e4
    let P5 := ppSigma p5 e5
    let P6 := ppSigma p6 e6
    let P7 := ppSigma p7 e7
    let m7 := m3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7
    let s7 := s3 * P4 * P5 * P6 * P7
    let U7 := (s3 - m3) * P4 * P5 * P6 * P7
    (s7 - 2 * m7) + 19 ≤ U7 := by
  intro P4 P5 P6 P7 m7 s7 U7
  have h4 := ppSigma_mul_bound_lt (P0 := 17) (e := e4) (by omega) hp4
  have h5 := ppSigma_mul_bound_lt (P0 := 19) (e := e5) (by omega) hp5
  have h6 := ppSigma_mul_bound_lt (P0 := 23) (e := e6) (by omega) hp6
  have h7 := ppSigma_mul_bound_lt (P0 := 29) (e := e7) (by omega) hp7
  have hmul : (16 * 18 * 22 * 28) * (m3 * P4 * P5 * P6 * P7) <
      (17 * 19 * 23 * 29) * m7 := by
    calc (16 * 18 * 22 * 28) * (m3 * P4 * P5 * P6 * P7)
        = m3 * ((16 * P4) * (18 * P5) * (22 * P6) * (28 * P7)) := by ring
      _ < m3 * ((17 * p4 ^ e4) * (19 * p5 ^ e5) * (23 * p6 ^ e6) * (29 * p7 ^ e7)) := by
          gcongr
      _ = (17 * 19 * 23 * 29) * m7 := by dsimp [m7]; ring
  have hm7ge : 2457 ≤ m7 := by
    have h4p : 1 ≤ p4 ^ e4 := Nat.one_le_pow _ _ (by omega)
    have h5p : 1 ≤ p5 ^ e5 := Nat.one_le_pow _ _ (by omega)
    have h6p : 1 ≤ p6 ^ e6 := Nat.one_le_pow _ _ (by omega)
    have h7p : 1 ≤ p7 ^ e7 := Nat.one_le_pow _ _ (by omega)
    have hpow : 1 ≤ p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 := by
      simpa using Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h4p h5p) h6p) h7p
    dsimp [m7]
    calc 2457 ≤ m3 * 1 := by omega
      _ ≤ m3 * (p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) := Nat.mul_le_mul_left m3 hpow
      _ = m3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 := by ring
  have hs7u7 : U7 + m3 * P4 * P5 * P6 * P7 = s7 := by
    dsimp [s7, U7]
    calc (s3 - m3) * P4 * P5 * P6 * P7 + m3 * P4 * P5 * P6 * P7
        = ((s3 - m3) + m3) * (P4 * P5 * P6 * P7) := by ring
      _ = s3 * (P4 * P5 * P6 * P7) := by rw [Nat.sub_add_cancel hm3lt]
      _ = s3 * P4 * P5 * P6 * P7 := by ring
  have hc : 19 * (16 * 18 * 22 * 28) ≤ (2 * (16 * 18 * 22 * 28) - 17 * 19 * 23 * 29) * 2457 := by norm_num
  have hc2 : 19 * (16 * 18 * 22 * 28) + 17 * 19 * 23 * 29 * m7 ≤ 2 * (16 * 18 * 22 * 28) * m7 := by
    have hm := Nat.mul_le_mul_left (2 * (16 * 18 * 22 * 28) - 17 * 19 * 23 * 29) hm7ge
    have hsub : 17 * 19 * 23 * 29 ≤ 2 * (16 * 18 * 22 * 28) := by norm_num
    rw [Nat.sub_mul] at hm
    have hle : 17 * 19 * 23 * 29 * m7 ≤ 2 * (16 * 18 * 22 * 28) * m7 := Nat.mul_le_mul_right m7 hsub
    omega
  have hfinal : (16 * 18 * 22 * 28) * (m3 * P4 * P5 * P6 * P7 + 19) < (16 * 18 * 22 * 28) * (2 * m7) := by
    calc (16 * 18 * 22 * 28) * (m3 * P4 * P5 * P6 * P7 + 19)
        = (16 * 18 * 22 * 28) * (m3 * P4 * P5 * P6 * P7) + 19 * (16 * 18 * 22 * 28) := by ring
      _ < 17 * 19 * 23 * 29 * m7 + 19 * (16 * 18 * 22 * 28) := Nat.add_lt_add_right hmul _
      _ ≤ 2 * (16 * 18 * 22 * 28) * m7 := by omega
      _ = (16 * 18 * 22 * 28) * (2 * m7) := by ring
  have hlt := Nat.lt_of_mul_lt_mul_left hfinal
  have h2m7' : 2 * m7 ≤ s7 := by
    dsimp only [m7, s7, P4, P5, P6, P7]
    exact h2m7
  omega

end Bounds


section MainProof

lemma checkOddP6Bd_ok : checkOddP6Bd = true := by decide
lemma check_17_37 : checkP4P5List 17 [29,31,37] = true := by decide
lemma check_17_41 : checkP4P5List 17 [41,43,47] = true := by decide
lemma check_17_53 : checkP4P5List 17 [53,59,61,67,71,73] = true := by decide
lemma check_17_79 : checkP4P5List 17 [79,83,89,97,101,103,107,109] = true := by decide
lemma check_19_23 : checkP4P5List 19 [23] = true := by decide
lemma check_19_29 : checkP4P5List 19 [29] = true := by decide
lemma check_19_31 : checkP4P5List 19 [31] = true := by decide
lemma check_19_37 : checkP4P5List 19 [37,41,43,47,53,59,61,67,71,73] = true := by decide
lemma check_19_79 : checkP4P5List 19 [79,83,89,97,101,103,107,109] = true := by decide
lemma check_23 : checkP4P5List 23 [29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109] = true := by decide
lemma check_29 : checkP4P5List 29 [31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109] = true := by decide
lemma check_31 : checkP4P5List 31 [37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109] = true := by decide
lemma check_37 : checkP4P5List 37 [41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109] = true := by decide
lemma check_41 : checkP4P5List 41 [43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109] = true := by decide

lemma check_all_p4p5 {p4 p5 e3 e4 e5 p6 e6 p7 e7 : ℕ}
    (hp4 : p4 ∈ allP4List) (hp5 : p5 ∈ allP5List) (hp45 : p4 + 2 ≤ p5)
    (hp4_not17_le23 : p4 = 17 → 29 ≤ p5)
    (he3_even : Even e3) (he3 : 2 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6) (he7 : 1 ≤ e7)
    (hp6 : p5 + 2 ≤ p6) (hp7 : p6 + 2 ≤ p7)
    (hlim : 189 * 13 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 < limit10_21)
    (hs5_lt : 320 * ppSigma 13 e3 * ppSigma p4 e4 * ppSigma p5 e5 < 2 * (189 * 13 ^ e3 * p4 ^ e4 * p5 ^ e5))
    (hnotSkip1 : ¬ (e3 = 2 ∧ p4 = 17 ∧ e4 % 2 = 1))
    (hnotSkip2 : ¬ (e3 = 2 ∧ p4 ≠ 17)) :
    checkM5 (189 * 13 ^ e3 * p4 ^ e4 * p5 ^ e5)
      (320 * ppSigma 13 e3 * ppSigma p4 e4 * ppSigma p5 e5) p5 (if e3 == 2 then 1 else 0) = true := by
  have hp4_1 : 1 ≤ p4 := by
    simp only [allP4List, List.mem_cons, List.not_mem_nil, or_false] at hp4
    omega
  simp only [allP4List, List.mem_cons, List.not_mem_nil, or_false] at hp4
  rcases hp4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h29 := hp4_not17_le23 rfl
    have hcov : ∀ p ∈ allP5List, 29 ≤ p → p ∈ [29,31,37] ∨ p ∈ [41,43,47] ∨
        p ∈ [53,59,61,67,71,73] ∨ p ∈ [79,83,89,97,101,103,107,109] := by decide
    rcases hcov p5 hp5 h29 with hm | hm | hm | hm
    · exact checkP4P5List_sound check_17_37 hm he3_even he3 he4 he5 he6 he7 hp4_1 hp45 hp6 hp7 hlim hs5_lt hnotSkip1 hnotSkip2
    · exact checkP4P5List_sound check_17_41 hm he3_even he3 he4 he5 he6 he7 hp4_1 hp45 hp6 hp7 hlim hs5_lt hnotSkip1 hnotSkip2
    · exact checkP4P5List_sound check_17_53 hm he3_even he3 he4 he5 he6 he7 hp4_1 hp45 hp6 hp7 hlim hs5_lt hnotSkip1 hnotSkip2
    · exact checkP4P5List_sound check_17_79 hm he3_even he3 he4 he5 he6 he7 hp4_1 hp45 hp6 hp7 hlim hs5_lt hnotSkip1 hnotSkip2
  · have hcov : ∀ p ∈ allP5List, 21 ≤ p → p ∈ [23] ∨ p ∈ [29] ∨ p ∈ [31] ∨
        p ∈ [37,41,43,47,53,59,61,67,71,73] ∨ p ∈ [79,83,89,97,101,103,107,109] := by decide
    rcases hcov p5 hp5 hp45 with hm | hm | hm | hm | hm
    · exact checkP4P5List_sound check_19_23 hm he3_even he3 he4 he5 he6 he7 hp4_1 hp45 hp6 hp7 hlim hs5_lt hnotSkip1 hnotSkip2
    · exact checkP4P5List_sound check_19_29 hm he3_even he3 he4 he5 he6 he7 hp4_1 hp45 hp6 hp7 hlim hs5_lt hnotSkip1 hnotSkip2
    · exact checkP4P5List_sound check_19_31 hm he3_even he3 he4 he5 he6 he7 hp4_1 hp45 hp6 hp7 hlim hs5_lt hnotSkip1 hnotSkip2
    · exact checkP4P5List_sound check_19_37 hm he3_even he3 he4 he5 he6 he7 hp4_1 hp45 hp6 hp7 hlim hs5_lt hnotSkip1 hnotSkip2
    · exact checkP4P5List_sound check_19_79 hm he3_even he3 he4 he5 he6 he7 hp4_1 hp45 hp6 hp7 hlim hs5_lt hnotSkip1 hnotSkip2
  · have hcov : ∀ p ∈ allP5List, 25 ≤ p →
        p ∈ [29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109] := by decide
    exact checkP4P5List_sound check_23 (hcov p5 hp5 hp45) he3_even he3 he4 he5 he6 he7 hp4_1 hp45 hp6 hp7 hlim hs5_lt hnotSkip1 hnotSkip2
  · have hcov : ∀ p ∈ allP5List, 31 ≤ p →
        p ∈ [31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109] := by decide
    exact checkP4P5List_sound check_29 (hcov p5 hp5 hp45) he3_even he3 he4 he5 he6 he7 hp4_1 hp45 hp6 hp7 hlim hs5_lt hnotSkip1 hnotSkip2
  · have hcov : ∀ p ∈ allP5List, 33 ≤ p →
        p ∈ [37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109] := by decide
    exact checkP4P5List_sound check_31 (hcov p5 hp5 hp45) he3_even he3 he4 he5 he6 he7 hp4_1 hp45 hp6 hp7 hlim hs5_lt hnotSkip1 hnotSkip2
  · have hcov : ∀ p ∈ allP5List, 39 ≤ p →
        p ∈ [41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109] := by decide
    exact checkP4P5List_sound check_37 (hcov p5 hp5 hp45) he3_even he3 he4 he5 he6 he7 hp4_1 hp45 hp6 hp7 hlim hs5_lt hnotSkip1 hnotSkip2
  · have hcov : ∀ p ∈ allP5List, 43 ≤ p →
        p ∈ [43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109] := by decide
    exact checkP4P5List_sound check_41 (hcov p5 hp5 hp45) he3_even he3 he4 he5 he6 he7 hp4_1 hp45 hp6 hp7 hlim hs5_lt hnotSkip1 hnotSkip2

lemma coprime_prime_lt {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) : Nat.Coprime p q :=
  hp.coprime_iff_not_dvd.mpr fun hd => by
    rcases hq.eq_one_or_self_of_dvd p hd with rfl | rfl
    · exact hp.ne_one rfl
    · omega

lemma coprime_189_pow13 {p : ℕ} (hp : p.Prime) (hp17 : 17 ≤ p) (e3 : ℕ) :
    Nat.Coprime (189 * 13 ^ e3) p := by
  have hc3 : Nat.Coprime 3 p := coprime_prime_lt Nat.prime_three hp (by omega)
  have hc7 : Nat.Coprime 7 p := coprime_prime_lt (by decide : Nat.Prime 7) hp (by omega)
  have hc13 : Nat.Coprime 13 p := coprime_prime_lt (by decide : Nat.Prime 13) hp (by omega)
  rw [show (189 : ℕ) = 3 ^ 3 * 7 by norm_num]
  exact ((hc3.pow_left 3).mul_left hc7).mul_left (hc13.pow_left e3)

lemma sigma_mul_prime_pow {m s p e : ℕ}
    (hm : ArithmeticFunction.sigma 1 m = s) (hp : p.Prime) (hcop : Nat.Coprime m p) :
    ArithmeticFunction.sigma 1 (m * p ^ e) = s * ppSigma p e := by
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_right e),
      hm, ArithmeticFunction.sigma_one_apply_prime_pow hp]
  rfl

lemma deficient_sigma_lt {d : ℕ} (_hd0 : 0 < d) (hd : d.Deficient) :
    ArithmeticFunction.sigma 1 d < 2 * d := by
  have h1 : ∑ x ∈ d.properDivisors, x < d := by
    simpa [Nat.Deficient] using hd
  rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

lemma abundant_two_mul_lt_sigma {n : ℕ} (hn : n.Abundant) :
    2 * n < ArithmeticFunction.sigma 1 n := by
  have h1 : n < ∑ x ∈ n.properDivisors, x := by
    simpa [Nat.Abundant] using hn
  rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

lemma pseudoperfect_of_sub_sigma {n : ℕ} {T : Finset ℕ} (hn0 : 0 < n)
    (hT : T ⊆ n.properDivisors) (hsum : ∑ d ∈ T, d = ArithmeticFunction.sigma 1 n - 2 * n)
    (hab : 2 * n ≤ ArithmeticFunction.sigma 1 n) : n.Pseudoperfect := by
  refine ⟨hn0, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hs := Finset.sum_sdiff (f := fun d : ℕ => d) hT
  have htot : (∑ d ∈ n.properDivisors, d) + n = ArithmeticFunction.sigma 1 n := by
    rw [← Nat.sum_divisors_eq_sum_properDivisors_add_self, ArithmeticFunction.sigma_one_apply]
  omega

lemma main_hd6_ge_10 {e3 p4 e4 p5 e5 p6 e6 p7 e7 : ℕ}
    (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6) (he7 : 1 ≤ e7)
    (hp4p : p4.Prime) (hp4_17 : 17 ≤ p4) (hp45 : p4 + 2 ≤ p5)
    (_hp5p : p5.Prime) (hp56 : p5 + 2 ≤ p6) (hp6p : p6.Prime) (hp67 : p6 + 2 ≤ p7)
    (hp4mem : p4 ∈ allP4List) (hp5mem : p5 ∈ allP5List)
    (hp4_not17_le23 : p4 = 17 → 29 ≤ p5)
    (hEarly : ¬ (e3 = 2 ∧ 19 ≤ p4))
    (hlim : 189 * 13 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 < limit10_21)
    (hs5_lt : 320 * ppSigma 13 e3 * ppSigma p4 e4 * ppSigma p5 e5 < 2 * (189 * 13 ^ e3 * p4 ^ e4 * p5 ^ e5))
    (hs56_lt : (320 * ppSigma 13 e3 * ppSigma p4 e4 * ppSigma p5 e5) * (1 + p6) <
      2 * ((189 * 13 ^ e3 * p4 ^ e4 * p5 ^ e5) * p6))
    (hs6_lt : 320 * ppSigma 13 e3 * ppSigma p4 e4 * ppSigma p5 e5 * ppSigma p6 e6 <
      2 * (189 * 13 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6))
    (hab5 : 2 * (189 * 13 ^ e3 * p4 ^ e4 * p5 ^ e5) * p6 ^ e6 * p7 ^ e7 <
      (320 * ppSigma 13 e3 * ppSigma p4 e4 * ppSigma p5 e5) * ppSigma p6 e6 * ppSigma p7 e7)
    (hm5pos : 0 < 189 * 13 ^ e3 * p4 ^ e4 * p5 ^ e5)
    (hm6odd : Odd (189 * 13 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6))
    (hs6_4 : 4 ∣ 320 * ppSigma 13 e3 * ppSigma p4 e4 * ppSigma p5 e5 * ppSigma p6 e6)
    (hs6_18 : 18 ≤ 320 * ppSigma 13 e3 * ppSigma p4 e4 * ppSigma p5 e5 * ppSigma p6 e6) :
    10 ≤ 2 * (189 * 13 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) -
      320 * ppSigma 13 e3 * ppSigma p4 e4 * ppSigma p5 e5 * ppSigma p6 e6 := by
  set m3 := 189 * 13 ^ e3
  set m4 := m3 * p4 ^ e4
  set m5 := m4 * p5 ^ e5
  set m6 := m5 * p6 ^ e6
  set s3 := 320 * ppSigma 13 e3
  set s4 := s3 * ppSigma p4 e4
  set s5 := s4 * ppSigma p5 e5
  set s6 := s5 * ppSigma p6 e6
  by_cases he3_odd : Odd e3
  · rcases he3_odd with ⟨k, rfl⟩
    have h14 : 14 ∣ ppSigma 13 (2 * k + 1) := ppSigma_odd_dvd_one_add k
    have h7s3 : 7 ∣ s3 := dvd_mul_of_dvd_right ((by decide : 7 ∣ 14).trans h14) _
    have h7s6 : 7 ∣ s6 := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h7s3 _) _) _
    have h7m3 : 7 ∣ m3 := dvd_mul_of_dvd_left (by decide : 7 ∣ 189) _
    have h7m6 : 7 ∣ m6 := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h7m3 _) _) _
    have h7d : 7 ∣ 2 * m6 - s6 := Nat.dvd_sub (dvd_mul_of_dvd_right h7m6 2) h7s6
    rcases h7d with ⟨a, ha⟩
    rcases hs6_4 with ⟨b, hb⟩
    rcases hm6odd with ⟨c, hc⟩
    omega
  · by_cases hc217 : e3 = 2 ∧ p4 = 17 ∧ Odd e4
    · rcases hc217 with ⟨rfl, rfl, ⟨k, rfl⟩⟩
      have h3pp : 3 ∣ ppSigma 13 2 := by decide
      have h9pp : 9 ∣ ppSigma 17 (2 * k + 1) :=
        (by decide : 9 ∣ 18).trans (ppSigma_odd_dvd_one_add (p := 17) k)
      have h27s4 : 27 ∣ s4 := by
        dsimp [s4]
        calc 27 = 3 * 9 := by norm_num
          _ ∣ ppSigma 13 2 * ppSigma 17 (2 * k + 1) := mul_dvd_mul h3pp h9pp
          _ ∣ (320 * ppSigma 13 2) * ppSigma 17 (2 * k + 1) := by
              rw [mul_assoc 320]; exact dvd_mul_left _ _
      have h27s6 : 27 ∣ s6 := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h27s4 _) _
      have h27m3 : 27 ∣ m3 := dvd_mul_of_dvd_left (by decide : 27 ∣ 189) _
      have h27m6 : 27 ∣ m6 := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h27m3 _) _) _
      have h27d : 27 ∣ 2 * m6 - s6 := Nat.dvd_sub (dvd_mul_of_dvd_right h27m6 2) h27s6
      rcases h27d with ⟨a, ha⟩
      omega
    · have he3_even : Even e3 := Nat.not_odd_iff_even.mp he3_odd
      have he3_2 : 2 ≤ e3 := by
        rcases he3_even with ⟨k, rfl⟩
        omega
      have hnotSkip1 : ¬ (e3 = 2 ∧ p4 = 17 ∧ e4 % 2 = 1) := by
        rintro ⟨h1, h2, h3⟩
        exact hc217 ⟨h1, h2, Nat.odd_iff.mpr h3⟩
      have hnotSkip2 : ¬ (e3 = 2 ∧ p4 ≠ 17) := by
        rintro ⟨h1, h2⟩
        exact hEarly ⟨h1, by
          have h18 : p4 ≠ 18 := fun h => (by decide : ¬ Nat.Prime 18) (h ▸ hp4p)
          omega⟩
      have hm5ok := check_all_p4p5 hp4mem hp5mem hp45 hp4_not17_le23 he3_even he3_2
        he4 he5 he6 he7 hp56 hp67 hlim hs5_lt hnotSkip1 hnotSkip2
      by_contra hlt10
      have hd_pos : 0 < 2 * m6 - s6 := by omega
      have hd_mod : (2 * m6 - s6) % 4 = 2 := by
        rcases hs6_4 with ⟨a, ha⟩
        rcases hm6odd with ⟨b, hb⟩
        omega
      have hd_26 : 2 * m6 - s6 = 2 ∨ 2 * m6 - s6 = 6 := by omega
      set g5 := Nat.gcd s5 (2 * m5)
      have hg5Dvd : g5 ∣ 6 := by
        have h1 : g5 ∣ s6 := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
        have h2 : g5 ∣ 2 * m6 := by
          rw [show 2 * m6 = (2 * m5) * p6 ^ e6 by dsimp [m6]; ring]
          exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
        have hd := Nat.dvd_sub h2 h1
        rcases hd_26 with h2' | h6'
        · exact hd.trans (by rw [h2']; decide)
        · exact h6' ▸ hd
      have h6g5 : 6 % g5 == 0 := by simp [Nat.mod_eq_zero_of_dvd hg5Dvd]
      have hG5 : (if (if e3 == 2 then 1 else 0) == 1 then 6 % g5 == 0 else (2 % g5 == 0 || 6 % g5 == 0 || 18 % g5 == 0)) = true := by
        by_cases hc : e3 = 2 <;> simp [hc, h6g5]
      have hm6ok := checkM5_to_checkM6 hm5pos (by omega) hs5_lt (by omega) hp6p hp67 he6 he7
        hs56_lt hs6_lt hlim hab5 hG5 hm5ok
      have h10 := checkM6_d6_ge_10 hs6_4 hm6odd hs6_lt hm6ok
      omega

lemma main_hDelta_not_bad {e3 p4 e4 p5 e5 p6 e6 p7 e7 n : ℕ}
    (hn_eq : n = 189 * 13 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7)
    (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6) (he7 : 1 ≤ e7)
    (hp4p : p4.Prime) (hp4_17 : 17 ≤ p4) (hp45 : p4 + 2 ≤ p5)
    (hp5p : p5.Prime) (hp56 : p5 + 2 ≤ p6) (hp6p : p6.Prime) (hp67 : p6 + 2 ≤ p7) (hp7p : p7.Prime)
    (hp4mem : p4 ∈ allP4List) (hp5mem : p5 ∈ allP5List)
    (hp4_not17_le23 : p4 = 17 → 29 ≤ p5)
    (hEarly : ¬ (e3 = 2 ∧ 19 ≤ p4))
    (hnLim : 189 * 13 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 < limit10_21)
    (hs5_lt : 320 * ppSigma 13 e3 * ppSigma p4 e4 * ppSigma p5 e5 <
      2 * (189 * 13 ^ e3 * p4 ^ e4 * p5 ^ e5))
    (hs56_lt : (320 * ppSigma 13 e3 * ppSigma p4 e4 * ppSigma p5 e5) * (1 + p6) <
      2 * ((189 * 13 ^ e3 * p4 ^ e4 * p5 ^ e5) * p6))
    (hs6_lt : 320 * ppSigma 13 e3 * ppSigma p4 e4 * ppSigma p5 e5 * ppSigma p6 e6 <
      2 * (189 * 13 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6))
    (hab : 2 * (189 * 13 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) <
      320 * ppSigma 13 e3 * ppSigma p4 e4 * ppSigma p5 e5 * ppSigma p6 e6 * ppSigma p7 e7)
    (hab5 : 2 * (189 * 13 ^ e3 * p4 ^ e4 * p5 ^ e5) * p6 ^ e6 * p7 ^ e7 <
      (320 * ppSigma 13 e3 * ppSigma p4 e4 * ppSigma p5 e5) * ppSigma p6 e6 * ppSigma p7 e7)
    (hab6 : 2 * (189 * 13 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) * p7 ^ e7 <
      (320 * ppSigma 13 e3 * ppSigma p4 e4 * ppSigma p5 e5 * ppSigma p6 e6) * ppSigma p7 e7)
    (hσ7 : ArithmeticFunction.sigma 1 (189 * 13 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) =
      320 * ppSigma 13 e3 * ppSigma p4 e4 * ppSigma p5 e5 * ppSigma p6 e6 * ppSigma p7 e7)
    (hnWeird : n.Weird)
    (hm5pos : 0 < 189 * 13 ^ e3 * p4 ^ e4 * p5 ^ e5)
    (hm6pos : 0 < 189 * 13 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6)
    (hm7odd : Odd (189 * 13 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7))
    (hs7_4 : 4 ∣ 320 * ppSigma 13 e3 * ppSigma p4 e4 * ppSigma p5 e5 * ppSigma p6 e6 * ppSigma p7 e7)
    (hs6_18 : 18 ≤ 320 * ppSigma 13 e3 * ppSigma p4 e4 * ppSigma p5 e5 * ppSigma p6 e6) :
    320 * ppSigma 13 e3 * ppSigma p4 e4 * ppSigma p5 e5 * ppSigma p6 e6 * ppSigma p7 e7 -
      2 * (189 * 13 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) ∉ badLow := by
  set m3 := 189 * 13 ^ e3
  set m4 := m3 * p4 ^ e4
  set m5 := m4 * p5 ^ e5
  set m6 := m5 * p6 ^ e6
  set m7 := m6 * p7 ^ e7
  set s3 := 320 * ppSigma 13 e3
  set s4 := s3 * ppSigma p4 e4
  set s5 := s4 * ppSigma p5 e5
  set s6 := s5 * ppSigma p6 e6
  set s7 := s6 * ppSigma p7 e7
  set Delta := s7 - 2 * m7
  by_contra hBad
  simp only [badLow, Finset.mem_insert, Finset.mem_singleton] at hBad
  have hDelta_mod : Delta % 4 = 2 := by
    rcases hs7_4 with ⟨a, ha⟩
    rcases hm7odd with ⟨b, hb⟩
    omega
  have h2618 : Delta = 2 ∨ Delta = 6 ∨ Delta = 18 := by omega
  by_cases he3_odd : Odd e3
  · rcases he3_odd with ⟨k, rfl⟩
    have h14 : 14 ∣ ppSigma 13 (2 * k + 1) := ppSigma_odd_dvd_one_add k
    have h7s3 : 7 ∣ s3 := dvd_mul_of_dvd_right ((by decide : 7 ∣ 14).trans h14) _
    have h7s7 : 7 ∣ s7 := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h7s3 _) _) _) _
    have h7m3 : 7 ∣ m3 := dvd_mul_of_dvd_left (by decide : 7 ∣ 189) _
    have h7m7 : 7 ∣ m7 := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h7m3 _) _) _) _
    have h7D : 7 ∣ Delta := Nat.dvd_sub h7s7 (dvd_mul_of_dvd_right h7m7 2)
    rcases h7D with ⟨a, ha⟩
    rcases h2618 with hD | hD | hD <;> omega
  · by_cases hc217 : e3 = 2 ∧ p4 = 17 ∧ Odd e4
    · rcases hc217 with ⟨rfl, rfl, ⟨k, rfl⟩⟩
      have h3pp : 3 ∣ ppSigma 13 2 := by decide
      have h9pp : 9 ∣ ppSigma 17 (2 * k + 1) :=
        (by decide : 9 ∣ 18).trans (ppSigma_odd_dvd_one_add (p := 17) k)
      have h27s4 : 27 ∣ s4 := by
        dsimp [s4]
        calc 27 = 3 * 9 := by norm_num
          _ ∣ ppSigma 13 2 * ppSigma 17 (2 * k + 1) := mul_dvd_mul h3pp h9pp
          _ ∣ (320 * ppSigma 13 2) * ppSigma 17 (2 * k + 1) := by
              rw [mul_assoc 320]; exact dvd_mul_left _ _
      have h27s7 : 27 ∣ s7 := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h27s4 _) _) _
      have h27m3 : 27 ∣ m3 := dvd_mul_of_dvd_left (by decide : 27 ∣ 189) _
      have h27m7 : 27 ∣ m7 := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h27m3 _) _) _) _
      have h27D : 27 ∣ Delta := Nat.dvd_sub h27s7 (dvd_mul_of_dvd_right h27m7 2)
      rcases h27D with ⟨a, ha⟩
      omega
    · have he3_even : Even e3 := Nat.not_odd_iff_even.mp he3_odd
      have he3_2 : 2 ≤ e3 := by
        rcases he3_even with ⟨k, rfl⟩
        omega
      have hnotSkip1 : ¬ (e3 = 2 ∧ p4 = 17 ∧ e4 % 2 = 1) := by
        rintro ⟨h1, h2, h3⟩
        exact hc217 ⟨h1, h2, Nat.odd_iff.mpr h3⟩
      have hnotSkip2 : ¬ (e3 = 2 ∧ p4 ≠ 17) := by
        rintro ⟨h1, h2⟩
        exact hEarly ⟨h1, by
          have h18 : p4 ≠ 18 := fun h => (by decide : ¬ Nat.Prime 18) (h ▸ hp4p)
          omega⟩
      have hm5ok := check_all_p4p5 hp4mem hp5mem hp45 hp4_not17_le23 he3_even he3_2
        he4 he5 he6 he7 hp56 hp67 hnLim hs5_lt hnotSkip1 hnotSkip2
      set g5 := Nat.gcd s5 (2 * m5)
      have hg5Dvd : g5 ∣ Delta := by
        have h1 : g5 ∣ s7 :=
          dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _) _
        have h2 : g5 ∣ 2 * m7 := by
          rw [show 2 * m7 = (2 * m5) * (p6 ^ e6 * p7 ^ e7) by dsimp [m7, m6]; ring]
          exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
        exact Nat.dvd_sub h1 h2
      by_cases he3_eq2 : e3 = 2
      · have hp4_17 : p4 = 17 := by
          by_contra hne; exact hnotSkip2 ⟨he3_eq2, hne⟩
        have hDnot2 : Delta ≠ 2 := by
          have h3s3 : 3 ∣ s3 := by
            have : 3 ∣ ppSigma 13 e3 := by rw [he3_eq2]; decide
            exact dvd_mul_of_dvd_right this _
          have h3s7 : 3 ∣ s7 := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h3s3 _) _) _) _
          have h3m3 : 3 ∣ m3 := dvd_mul_of_dvd_left (by decide : 3 ∣ 189) _
          have h3m7 : 3 ∣ m7 := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h3m3 _) _) _) _
          have h3D : 3 ∣ Delta := Nat.dvd_sub h3s7 (dvd_mul_of_dvd_right h3m7 2)
          intro h2; rw [h2] at h3D; omega
        have hDnot18 : Delta ≠ 18 := by
          intro h18
          have hm3_ge : 2457 ≤ m3 := by
            have : 13 ≤ 13 ^ e3 := by
              calc 13 = 13 ^ 1 := (pow_one 13).symm
                _ ≤ 13 ^ e3 := Nat.pow_le_pow_right (by omega) he3
            calc 2457 = 189 * 13 := by norm_num
              _ ≤ 189 * 13 ^ e3 := Nat.mul_le_mul_left 189 this
          have hm7_ge : 2457 ≤ m7 := by
            have h4p : 1 ≤ p4 ^ e4 := Nat.one_le_pow _ _ hp4p.pos
            have h5p : 1 ≤ p5 ^ e5 := Nat.one_le_pow _ _ hp5p.pos
            have h6p : 1 ≤ p6 ^ e6 := Nat.one_le_pow _ _ hp6p.pos
            have h7p : 1 ≤ p7 ^ e7 := Nat.one_le_pow _ _ hp7p.pos
            have hpow : 1 ≤ p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h4p h5p) h6p) h7p
            calc 2457 ≤ m3 * 1 := by omega
              _ ≤ m3 * (p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) := Nat.mul_le_mul_left m3 hpow
              _ = m7 := by dsimp [m7, m6, m5, m4]; ring
          have h1mem : 1 ∈ n.properDivisors := by
            rw [Nat.mem_properDivisors, hn_eq]
            exact ⟨one_dvd m7, by omega⟩
          have h17mem : 17 ∈ n.properDivisors := by
            rw [Nat.mem_properDivisors, hn_eq]
            have hp4pow : p4 ^ e4 = 17 * 17 ^ (e4 - 1) := by
              have h : e4 = (e4 - 1) + 1 := (Nat.sub_add_cancel he4).symm
              rw [hp4_17]; conv_lhs => rw [h, Nat.pow_succ']
            refine ⟨⟨m3 * 17 ^ (e4 - 1) * p5 ^ e5 * p6 ^ e6 * p7 ^ e7, ?_⟩, ?_⟩
            · dsimp [m7, m6, m5, m4]; rw [hp4pow]; ring
            · omega
          have hsub : ({1, 17} : Finset ℕ) ⊆ n.properDivisors := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx
            · exact h1mem
            · rw [Finset.mem_singleton.mp hx]; exact h17mem
          have hsum18 : ∑ d ∈ ({1, 17} : Finset ℕ), d = Delta := by
            rw [Finset.sum_pair (by omega), h18]
          have hab_n : 2 * n ≤ ArithmeticFunction.sigma 1 n := by
            rw [hn_eq, hσ7]; exact hab.le
          have hpseudo := pseudoperfect_of_sub_sigma (by omega) hsub
            (by rw [hn_eq, hσ7]; exact hsum18) hab_n
          exact hnWeird.2 hpseudo
        have hD6 : Delta = 6 := by omega
        have hG5 : (if (if e3 == 2 then 1 else 0) == 1 then 6 % g5 == 0 else (2 % g5 == 0 || 6 % g5 == 0 || 18 % g5 == 0)) = true := by
          simp [he3_eq2, Nat.mod_eq_zero_of_dvd (hD6 ▸ hg5Dvd)]
        have hm6ok := checkM5_to_checkM6 hm5pos (by omega) hs5_lt (by omega) hp6p hp67 he6 he7
          hs56_lt hs6_lt hnLim hab5 hG5 hm5ok
        have hDeltaEq : s6 * ppSigma p7 e7 - 2 * m6 * p7 ^ e7 = Delta := by
          dsimp [Delta, s7, m7]
          rw [Nat.mul_assoc 2]
        have hDeltaCond : if (if e3 == 2 then 1 else 0) = 1 then s6 * ppSigma p7 e7 - 2 * m6 * p7 ^ e7 = 6
            else s6 * ppSigma p7 e7 - 2 * m6 * p7 ^ e7 = 2 ∨
              s6 * ppSigma p7 e7 - 2 * m6 * p7 ^ e7 = 6 ∨
              s6 * ppSigma p7 e7 - 2 * m6 * p7 ^ e7 = 18 := by
          rw [hDeltaEq]
          simp only [he3_eq2, beq_self_eq_true, ite_true]
          exact hD6
        exact checkM6_sound hm6pos hs6_18 hs6_lt he7 hp6p.pos hp67 hnLim hab6 hDeltaCond hm6ok
      · have hG5 : (if (if e3 == 2 then 1 else 0) == 1 then 6 % g5 == 0 else (2 % g5 == 0 || 6 % g5 == 0 || 18 % g5 == 0)) = true := by
          have hbeq : (e3 == 2) = false := beq_false_of_ne he3_eq2
          simp only [hbeq]
          rcases h2618 with h2 | h6 | h18
          · simp [Nat.mod_eq_zero_of_dvd (h2 ▸ hg5Dvd)]
          · simp [Nat.mod_eq_zero_of_dvd (h6 ▸ hg5Dvd)]
          · simp [Nat.mod_eq_zero_of_dvd (h18 ▸ hg5Dvd)]
        have hm6ok := checkM5_to_checkM6 hm5pos (by omega) hs5_lt (by omega) hp6p hp67 he6 he7
          hs56_lt hs6_lt hnLim hab5 hG5 hm5ok
        have hDeltaEq : s6 * ppSigma p7 e7 - 2 * m6 * p7 ^ e7 = Delta := by
          dsimp [Delta, s7, m7]
          rw [Nat.mul_assoc 2]
        have hDeltaCond : if (if e3 == 2 then 1 else 0) = 1 then s6 * ppSigma p7 e7 - 2 * m6 * p7 ^ e7 = 6
            else s6 * ppSigma p7 e7 - 2 * m6 * p7 ^ e7 = 2 ∨
              s6 * ppSigma p7 e7 - 2 * m6 * p7 ^ e7 = 6 ∨
              s6 * ppSigma p7 e7 - 2 * m6 * p7 ^ e7 = 18 := by
          rw [hDeltaEq]
          have hbeq : (e3 == 2) = false := beq_false_of_ne he3_eq2
          simp only [hbeq]
          simpa using h2618
        exact checkM6_sound hm6pos hs6_18 hs6_lt he7 hp6p.pos hp67 hnLim hab6 hDeltaCond hm6ok

end MainProof

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro hHyp xs ys ⟨hFor, hFold, hLen⟩ ⟨_, hPair⟩ n hnLt hnWeird hnDivDef
  rcases List.forall₂_cons_left_iff.mp hFor with ⟨x1, xs1, hx1, hFor1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hFor1 with ⟨x2, xs2, hx2, hFor2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hFor2 with ⟨x3, xs3, hx3, hFor3, rfl⟩
  have hxs3 : xs3 = [] := List.forall₂_nil_left_iff.mp hFor3
  subst hxs3
  rcases x1 with ⟨p1, e1⟩
  rcases x2 with ⟨p2, e2⟩
  rcases x3 with ⟨p3, e3⟩
  dsimp only at hx1 hx2 hx3
  have hp1 : p1 = 3 := hx1.2.1.symm
  have he1 : e1 = 3 := (hx1.2.2.2 rfl).symm
  have hp2 : p2 = 7 := hx2.2.1.symm
  have he2 : e2 = 1 := (hx2.2.2.2 rfl).symm
  have hp3 : p3 = 13 := hx3.2.1.symm
  have he3 : 1 ≤ e3 := hx3.2.2.1
  subst hp1; subst he1; subst hp2; subst he2; subst hp3
  rcases ys with _ | ⟨⟨p4, e4⟩, _ | ⟨⟨p5, e5⟩, _ | ⟨⟨p6, e6⟩, _ | ⟨⟨p7, e7⟩, _ | ys'⟩⟩⟩⟩ <;>
    try (simp only [List.length_nil, List.length_cons] at hLen; omega)
  dsimp only [List.foldr] at hFold
  rcases hFold with ⟨hp4_17, _, hp4p, hp4odd, he4,
    hp45, _, hp5p, hp5odd, he5,
    hp56, _, hp6p, hp6odd, he6,
    hp67, _, hp7p, hp7odd, he7, _⟩
  by_cases hEarly : e3 = 2 ∧ 19 ≤ p4
  · exfalso
    rcases hEarly with ⟨rfl, hp4_19⟩
    refine hHyp [(3, 3), (7, 1), (13, 2)] [(p4, e4), (p5, e5), (p6, e6), (p7, e7)] ?_ ?_ hnLt hnWeird hnDivDef
    · refine ⟨?_, ?_, rfl⟩
      · refine List.Forall₂.cons ⟨by decide, rfl, le_rfl, fun _ => rfl⟩ ?_
        refine List.Forall₂.cons ⟨by decide, rfl, le_rfl, fun _ => rfl⟩ ?_
        refine List.Forall₂.cons ⟨by decide, rfl, le_rfl, fun _ => rfl⟩ List.Forall₂.nil
      · dsimp only [List.foldr]
        exact ⟨hp4_19, by omega, hp4p, hp4odd, he4,
          hp45, by omega, hp5p, hp5odd, he5,
          hp56, by omega, hp6p, hp6odd, he6,
          hp67, by omega, hp7p, hp7odd, he7, trivial⟩
    · refine ⟨?_, hPair⟩
      intro x hx
      rcases List.mem_append.mp hx with hx' | hy'
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
        rcases hx' with rfl | rfl | rfl <;> decide
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy'
        rcases hy' with rfl | rfl | rfl | rfl <;> assumption
  · set m3 := 189 * 13 ^ e3
    set m4 := m3 * p4 ^ e4
    set m5 := m4 * p5 ^ e5
    set m6 := m5 * p6 ^ e6
    set m7 := m6 * p7 ^ e7
    have hn_eq : n = m7 := by
      dsimp [n, m7, m6, m5, m4, m3]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      ring
    have hnLim : m7 < limit10_21 := by
      have : limit10_21 = 10 ^ 21 := by norm_num [limit10_21]
      omega
    have hm3pos : 0 < m3 := Nat.mul_pos (by omega) (pow_pos (by omega) e3)
    have hm4pos : 0 < m4 := Nat.mul_pos hm3pos (pow_pos hp4p.pos e4)
    have hm5pos : 0 < m5 := Nat.mul_pos hm4pos (pow_pos hp5p.pos e5)
    have hm6pos : 0 < m6 := Nat.mul_pos hm5pos (pow_pos hp6p.pos e6)
    have hm7pos : 0 < m7 := Nat.mul_pos hm6pos (pow_pos hp7p.pos e7)
    have hcop34 : Nat.Coprime m3 p4 := coprime_189_pow13 hp4p hp4_17 e3
    have hcop45 : Nat.Coprime m4 p5 :=
      (coprime_189_pow13 hp5p (by omega) e3).mul_left
        ((coprime_prime_lt hp4p hp5p (by omega)).pow_left e4)
    have hcop56 : Nat.Coprime m5 p6 :=
      ((coprime_189_pow13 hp6p (by omega) e3).mul_left
        ((coprime_prime_lt hp4p hp6p (by omega)).pow_left e4)).mul_left
        ((coprime_prime_lt hp5p hp6p (by omega)).pow_left e5)
    have hcop67 : Nat.Coprime m6 p7 :=
      (((coprime_189_pow13 hp7p (by omega) e3).mul_left
        ((coprime_prime_lt hp4p hp7p (by omega)).pow_left e4)).mul_left
        ((coprime_prime_lt hp5p hp7p (by omega)).pow_left e5)).mul_left
        ((coprime_prime_lt hp6p hp7p (by omega)).pow_left e6)
    have hσ189 : ArithmeticFunction.sigma 1 189 = 320 := by
      rw [ArithmeticFunction.sigma_one_apply, sigma_189]
    have hσ3 : ArithmeticFunction.sigma 1 m3 = 320 * ppSigma 13 e3 :=
      sigma_mul_prime_pow hσ189 (by decide : Nat.Prime 13) (by decide : Nat.Coprime 189 13)
    set s3 := 320 * ppSigma 13 e3
    set s4 := s3 * ppSigma p4 e4
    set s5 := s4 * ppSigma p5 e5
    set s6 := s5 * ppSigma p6 e6
    set s7 := s6 * ppSigma p7 e7
    have hσ4 : ArithmeticFunction.sigma 1 m4 = s4 := sigma_mul_prime_pow hσ3 hp4p hcop34
    have hσ5 : ArithmeticFunction.sigma 1 m5 = s5 := sigma_mul_prime_pow hσ4 hp5p hcop45
    have hσ6 : ArithmeticFunction.sigma 1 m6 = s6 := sigma_mul_prime_pow hσ5 hp6p hcop56
    have hσ7 : ArithmeticFunction.sigma 1 m7 = s7 := sigma_mul_prime_pow hσ6 hp7p hcop67
    have hab : 2 * m7 < s7 := by
      rw [← hσ7, ← hn_eq]
      exact abundant_two_mul_lt_sigma hnWeird.1
    have hab6 : 2 * m6 * p7 ^ e7 < s6 * ppSigma p7 e7 := by
      calc 2 * m6 * p7 ^ e7 = 2 * m7 := by dsimp [m7]; ring
        _ < s7 := hab
        _ = s6 * ppSigma p7 e7 := rfl
    have hab5 : 2 * m5 * p6 ^ e6 * p7 ^ e7 < s5 * ppSigma p6 e6 * ppSigma p7 e7 := by
      calc 2 * m5 * p6 ^ e6 * p7 ^ e7 = 2 * m7 := by dsimp [m7, m6]; ring
        _ < s7 := hab
        _ = s5 * ppSigma p6 e6 * ppSigma p7 e7 := rfl
    have habRaw : 2 * (189 * 13 ^ e3 * p4 ^ e4 * p5 ^ e5) * p6 ^ e6 * p7 ^ e7 <
        320 * ppSigma 13 e3 * ppSigma p4 e4 * ppSigma p5 e5 * ppSigma p6 e6 * ppSigma p7 e7 := by
      calc 2 * (189 * 13 ^ e3 * p4 ^ e4 * p5 ^ e5) * p6 ^ e6 * p7 ^ e7
          = 2 * m7 := by dsimp [m7, m6, m5, m4, m3]; ring
        _ < s7 := hab
        _ = 320 * ppSigma 13 e3 * ppSigma p4 e4 * ppSigma p5 e5 * ppSigma p6 e6 * ppSigma p7 e7 := rfl
    have hab_n : 2 * n ≤ ArithmeticFunction.sigma 1 n := by
      rw [hn_eq, hσ7]
      exact hab.le
    have hp4_le_41 : p4 ≤ 41 :=
      bound_p4_le_41 hp4p hp5p hp6p hp7p (by omega) (by omega) (by omega) hab
    have hp5_le_109 : p5 ≤ 109 :=
      bound_p5_le_109 hp4_17 hp5p hp6p hp7p (by omega) (by omega) hab
    have hp4mem : p4 ∈ allP4List := all_primes_17_41 p4 hp4_le_41 hp4_17 hp4p
    have hp5mem : p5 ∈ allP5List := all_primes_19_109 p5 hp5_le_109 (by omega) hp5p
    have hm5mem : m5 ∈ n.properDivisors := by
      rw [Nat.mem_properDivisors, hn_eq]
      refine ⟨⟨p6 ^ e6 * p7 ^ e7, by dsimp [m7, m6]; ring⟩, ?_⟩
      have h1 : 1 < p6 ^ e6 * p7 ^ e7 := by
        have hp6_1 : 1 ≤ p6 ^ e6 := Nat.one_le_pow _ _ hp6p.pos
        have hp7_1 : 1 < p7 ^ e7 := Nat.one_lt_pow (by omega) (by omega)
        exact lt_of_lt_of_le hp7_1 (Nat.le_mul_of_pos_left _ (by omega))
      calc m5 < m5 * (p6 ^ e6 * p7 ^ e7) := lt_mul_of_one_lt_right hm5pos h1
        _ = m7 := by dsimp [m7, m6]; ring
    have hs5_lt : s5 < 2 * m5 := by
      rw [← hσ5]
      exact deficient_sigma_lt hm5pos (hnDivDef m5 hm5mem)
    have hm5p6mem : m5 * p6 ∈ n.properDivisors := by
      rw [Nat.mem_properDivisors, hn_eq]
      have hp6pow : p6 ^ e6 = p6 * p6 ^ (e6 - 1) := by
        have h : e6 = (e6 - 1) + 1 := (Nat.sub_add_cancel he6).symm
        conv_lhs => rw [h, Nat.pow_succ']
      refine ⟨⟨p6 ^ (e6 - 1) * p7 ^ e7, by dsimp [m7, m6]; rw [hp6pow]; ring⟩, ?_⟩
      have h1 : 1 < p6 ^ (e6 - 1) * p7 ^ e7 := by
        have hp6_1 : 1 ≤ p6 ^ (e6 - 1) := Nat.one_le_pow _ _ hp6p.pos
        have hp7_1 : 1 < p7 ^ e7 := Nat.one_lt_pow (by omega) (by omega)
        exact lt_of_lt_of_le hp7_1 (Nat.le_mul_of_pos_left _ (by omega))
      calc m5 * p6 < (m5 * p6) * (p6 ^ (e6 - 1) * p7 ^ e7) :=
            lt_mul_of_one_lt_right (Nat.mul_pos hm5pos hp6p.pos) h1
        _ = m7 := by dsimp [m7, m6]; rw [hp6pow]; ring
    have hs56_lt : s5 * (1 + p6) < 2 * (m5 * p6) := by
      have hσ56 : ArithmeticFunction.sigma 1 (m5 * p6 ^ 1) = s5 * ppSigma p6 1 :=
        sigma_mul_prime_pow hσ5 hp6p hcop56
      have hp1 : ppSigma p6 1 = 1 + p6 := by rw [ppSigma_succ, ppSigma_zero]; ring
      rw [pow_one, hp1] at hσ56
      rw [← hσ56]
      exact deficient_sigma_lt (Nat.mul_pos hm5pos hp6p.pos) (hnDivDef (m5 * p6) hm5p6mem)
    have hm6mem : m6 ∈ n.properDivisors := by
      rw [Nat.mem_properDivisors, hn_eq]
      refine ⟨⟨p7 ^ e7, rfl⟩, ?_⟩
      exact lt_mul_of_one_lt_right hm6pos (Nat.one_lt_pow (by omega) (by omega))
    have hs6_lt : s6 < 2 * m6 := by
      rw [← hσ6]
      exact deficient_sigma_lt hm6pos (hnDivDef m6 hm6mem)
    have hp4_not17_le23 : p4 = 17 → 29 ≤ p5 := by
      intro h17
      subst h17
      by_contra hlt29
      have hle23 : p5 ≤ 23 := by
        have h24 : ∀ x ∈ List.range 29, 24 ≤ x → ¬ x.Prime := by decide
        by_cases h24ge : 24 ≤ p5
        · exact absurd hp5p (h24 p5 (List.mem_range.mpr (by omega)) h24ge)
        · omega
      exact not_17_le23 he3 he4 he5 hp5p.pos hle23 hs5_lt
    have hm3odd : Odd m3 := by
      dsimp [m3]
      exact (by decide : Odd 189).mul ((by decide : Odd 13).pow)
    have hm4odd : Odd m4 := hm3odd.mul (hp4odd.pow)
    have hm5odd : Odd m5 := hm4odd.mul (hp5odd.pow)
    have hm6odd : Odd m6 := hm5odd.mul (hp6odd.pow)
    have hm7odd : Odd m7 := hm6odd.mul (hp7odd.pow)
    have hs3_4 : 4 ∣ s3 := dvd_mul_of_dvd_left (by decide : 4 ∣ 320) _
    have hs4_4 : 4 ∣ s4 := dvd_mul_of_dvd_left hs3_4 _
    have hs5_4 : 4 ∣ s5 := dvd_mul_of_dvd_left hs4_4 _
    have hs6_4 : 4 ∣ s6 := dvd_mul_of_dvd_left hs5_4 _
    have hs7_4 : 4 ∣ s7 := dvd_mul_of_dvd_left hs6_4 _
    have hs3_18 : 18 ≤ s3 := by
      have := (u3_and_ratio he3).2.2
      omega
    have hs6_58560 : 58560 ≤ s6 := by
      have h4480 := (u3_and_ratio he3).2.2
      have h4 : 18 ≤ ppSigma p4 e4 := by
        calc 18 ≤ 1 + p4 := by omega
          _ = ppSigma p4 1 := by rw [ppSigma_succ, ppSigma_zero]; ring
          _ ≤ ppSigma p4 e4 := by simp only [ppSigma]; exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      have h5 : 20 ≤ ppSigma p5 e5 := by
        calc 20 ≤ 1 + p5 := by omega
          _ = ppSigma p5 1 := by rw [ppSigma_succ, ppSigma_zero]; ring
          _ ≤ ppSigma p5 e5 := by simp only [ppSigma]; exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      have h6 : 1 ≤ ppSigma p6 e6 :=
        le_trans (Nat.one_le_pow _ _ hp6p.pos) (pow_le_ppSigma p6 e6)
      calc 58560 ≤ 4480 * 18 * 20 * 1 := by norm_num
        _ ≤ s3 * ppSigma p4 e4 * ppSigma p5 e5 * ppSigma p6 e6 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h4480 h4) h5) h6
    have hs6_18 : 18 ≤ s6 := by omega
    have hp6_le_25000 : p6 ≤ 25000 := by
      by_cases he3_odd : Odd e3
      · have := checkOddP6Bd_sound checkOddP6Bd_ok hp4mem hp5mem he3 (Or.inl he3_odd)
          he4 he5 he6 he7 hp4p.pos hp45 hp56 hp67 hnLim hs5_lt habRaw
        omega
      · have he3_even : Even e3 := Nat.not_odd_iff_even.mp he3_odd
        by_cases he3_2 : e3 = 2
        · have := checkOddP6Bd_sound checkOddP6Bd_ok hp4mem hp5mem he3 (Or.inr he3_2)
            he4 he5 he6 he7 hp4p.pos hp45 hp56 hp67 hnLim hs5_lt habRaw
          omega
        · have he3_4 : 2 ≤ e3 := by
            rcases he3_even with ⟨k, rfl⟩
            omega
          have hnotSkip1 : ¬ (e3 = 2 ∧ p4 = 17 ∧ e4 % 2 = 1) := fun h => he3_2 h.1
          have hnotSkip2 : ¬ (e3 = 2 ∧ p4 ≠ 17) := fun h => he3_2 h.1
          have hm5ok := check_all_p4p5 hp4mem hp5mem hp45 hp4_not17_le23 he3_even he3_4
            he4 he5 he6 he7 hp56 hp67 hnLim hs5_lt hnotSkip1 hnotSkip2
          have h16020 := checkM5_p6_lt hp67 hab5 hm5ok
          omega
    have hd6_ge_10 : 10 ≤ 2 * m6 - s6 :=
      main_hd6_ge_10 he3 he4 he5 he6 he7 hp4p hp4_17 hp45 hp5p hp56 hp6p hp67 hp4mem hp5mem
        hp4_not17_le23 hEarly hnLim hs5_lt hs56_lt hs6_lt hab5 hm5pos hm6odd hs6_4 hs6_18
    -- Construct GoodP tower D3 -> D4 -> D5 -> D6 -> D7
    set D3 := layer13 (e3 - 1)
    set U3 := s3 - m3
    have hD3_dvd : ∀ d ∈ D3, d ∣ m3 ∧ d < m3 := by
      have he3' : (e3 - 1) + 1 = e3 := Nat.sub_add_cancel he3
      intro d hd
      have := layer13_dvd_lt (e3 - 1) d hd
      rwa [he3'] at this
    have hD3_good : GoodP D3 U3 := by
      have he3' : (e3 - 1) + 1 = e3 := Nat.sub_add_cancel he3
      have := layer13_goodP (e3 - 1)
      rwa [he3'] at this
    have hU3_2023 : 2023 ≤ U3 := (u3_and_ratio he3).1
    set D4 := powLayer D3 p4 e4
    set U4 := ppSigma p4 e4 * U3
    have hp4U3 : 3 * p4 + 38 ≤ U3 := by omega
    have hD4_dvd : ∀ d ∈ D4, d ∣ m4 ∧ d < m4 := powLayer_dvd_lt hp4p hD3_dvd e4
    have hD4_good : GoodP D4 U4 := powLayer_goodP hD3_good hcop34 hp4p hD3_dvd hp4U3 e4
    have hU4_ge : 36414 ≤ U4 := by
      have hpp : 18 ≤ ppSigma p4 e4 := by
        calc 18 ≤ 1 + p4 := by omega
          _ = ppSigma p4 1 := by rw [ppSigma_succ, ppSigma_zero]; ring
          _ ≤ ppSigma p4 e4 := by simp only [ppSigma]; exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      calc 36414 = 18 * 2023 := by norm_num
        _ ≤ ppSigma p4 e4 * U3 := Nat.mul_le_mul hpp hU3_2023
    set D5 := powLayer D4 p5 e5
    set U5 := ppSigma p5 e5 * U4
    have hp5U4 : 3 * p5 + 38 ≤ U4 := by omega
    have hD5_dvd : ∀ d ∈ D5, d ∣ m5 ∧ d < m5 := powLayer_dvd_lt hp5p hD4_dvd e5
    have hD5_good : GoodP D5 U5 := powLayer_goodP hD4_good hcop45 hp5p hD4_dvd hp5U4 e5
    have hU5_ge : 728280 ≤ U5 := by
      have hpp : 20 ≤ ppSigma p5 e5 := by
        calc 20 ≤ 1 + p5 := by omega
          _ = ppSigma p5 1 := by rw [ppSigma_succ, ppSigma_zero]; ring
          _ ≤ ppSigma p5 e5 := by simp only [ppSigma]; exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      calc 728280 = 20 * 36414 := by norm_num
        _ ≤ ppSigma p5 e5 * U4 := Nat.mul_le_mul hpp hU4_ge
    set D6 := powLayer D5 p6 e6
    set U6 := ppSigma p6 e6 * U5
    have hp6U5 : 3 * p6 + 38 ≤ U5 := by omega
    have hD6_dvd : ∀ d ∈ D6, d ∣ m6 ∧ d < m6 := powLayer_dvd_lt hp6p hD5_dvd e6
    have hD6_good : GoodP D6 U6 := powLayer_goodP hD5_good hcop56 hp6p hD5_dvd hp6U5 e6
    have hrat3 : 20 * m3 ≤ 11 * s3 := (u3_and_ratio he3).2.1
    have hm6_11_20 : 20 * m6 ≤ 11 * s6 := by
      have hpp4 : p4 ^ e4 ≤ ppSigma p4 e4 := pow_le_ppSigma p4 e4
      have hpp5 : p5 ^ e5 ≤ ppSigma p5 e5 := pow_le_ppSigma p5 e5
      have hpp6 : p6 ^ e6 ≤ ppSigma p6 e6 := pow_le_ppSigma p6 e6
      dsimp [m6, m5, m4, s6, s5, s4]
      calc 20 * (m3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6)
          = (20 * m3) * (p4 ^ e4 * p5 ^ e5 * p6 ^ e6) := by ring
        _ ≤ (11 * s3) * (ppSigma p4 e4 * ppSigma p5 e5 * ppSigma p6 e6) := by gcongr
        _ = 11 * (s3 * ppSigma p4 e4 * ppSigma p5 e5 * ppSigma p6 e6) := by ring
    have hs6_U6 : 45 * s6 ≤ 100 * U6 := by
      have hm3s3 : m3 ≤ s3 := by omega
      have h1 : 45 * s3 ≤ 100 * (s3 - m3) := by omega
      have hU6eq : U6 = (s3 - m3) * (ppSigma p4 e4 * ppSigma p5 e5 * ppSigma p6 e6) := by
        dsimp [U6, U5, U4, U3]; ring
      rw [hU6eq]
      dsimp [s6, s5, s4]
      calc 45 * (s3 * ppSigma p4 e4 * ppSigma p5 e5 * ppSigma p6 e6)
          = (45 * s3) * (ppSigma p4 e4 * ppSigma p5 e5 * ppSigma p6 e6) := by ring
        _ ≤ (100 * (s3 - m3)) * (ppSigma p4 e4 * ppSigma p5 e5 * ppSigma p6 e6) :=
            Nat.mul_le_mul_right _ h1
        _ = 100 * ((s3 - m3) * (ppSigma p4 e4 * ppSigma p5 e5 * ppSigma p6 e6)) := by ring
    have hp7U6 : 3 * p7 + 38 ≤ U6 :=
      u6_bound_3_p7 hm6_11_20 hs6_U6 hs6_58560 hd6_ge_10 hs6_lt hp7p.two_le hab6
    set D7 := powLayer D6 p7 e7
    set U7 := ppSigma p7 e7 * U6
    have hD7_dvd : ∀ d ∈ D7, d ∣ m7 ∧ d < m7 := powLayer_dvd_lt hp7p hD6_dvd e7
    have hD7_sub : D7 ⊆ n.properDivisors := by
      intro d hd
      rw [Nat.mem_properDivisors, hn_eq]
      exact hD7_dvd d hd
    have hD7_good : GoodP D7 U7 := powLayer_goodP hD6_good hcop67 hp7p hD6_dvd hp7U6 e7
    set Delta := s7 - 2 * m7
    have hm3_2457 : 2457 ≤ m3 := by
      have : 13 ≤ 13 ^ e3 := by
        calc 13 = 13 ^ 1 := (pow_one 13).symm
          _ ≤ 13 ^ e3 := Nat.pow_le_pow_right (by omega) he3
      calc 2457 = 189 * 13 := by norm_num
        _ ≤ 189 * 13 ^ e3 := Nat.mul_le_mul_left 189 this
    have hm3_le_s3 : m3 ≤ s3 := by omega
    have hU7eq : U7 = (s3 - m3) * ppSigma p4 e4 * ppSigma p5 e5 * ppSigma p6 e6 * ppSigma p7 e7 := by
      dsimp [U7, U6, U5, U4, U3]; ring
    have hU7_delta : Delta + 19 ≤ U7 := by
      have hp5_23 : 23 ≤ p5 := by
        by_cases h17 : p4 = 17
        · exact le_trans (by norm_num) (hp4_not17_le23 h17)
        · have hnot21 : ¬ Nat.Prime 21 := by decide
          rcases hp4odd with ⟨k4, hk4⟩
          rcases hp5odd with ⟨k5, hk5⟩
          have hp5_21 : 21 ≤ p5 := by omega
          have hp5_ne21 : p5 ≠ 21 := fun h => hnot21 (h ▸ hp5p)
          omega
      have hp6_29 : 29 ≤ p6 := by
        have hnot25 : ¬ Nat.Prime 25 := by decide
        have hnot27 : ¬ Nat.Prime 27 := by decide
        rcases hp5odd with ⟨k5, hk5⟩
        rcases hp6odd with ⟨k6, hk6⟩
        have hp6_25 : 25 ≤ p6 := by omega
        have hp6_ne25 : p6 ≠ 25 := fun h => hnot25 (h ▸ hp6p)
        have hp6_ne27 : p6 ≠ 27 := fun h => hnot27 (h ▸ hp6p)
        omega
      rw [hU7eq]
      exact u7_sub_delta_ge_19 hm3_2457 hm3_le_s3 hp4_17 (le_trans (by norm_num) hp5_23)
        (le_trans (by norm_num) hp6_29) (le_trans hp6_29 (le_trans (Nat.le_add_right p6 2) hp67)) hab.le
    have hDelta_not_bad : Delta ∉ badLow :=
      main_hDelta_not_bad hn_eq he3 he4 he5 he6 he7 hp4p hp4_17 hp45 hp5p hp56 hp6p hp67 hp7p
        hp4mem hp5mem hp4_not17_le23 hEarly hnLim hs5_lt hs56_lt hs6_lt hab hab5 hab6 hσ7
        hnWeird hm5pos hm6pos hm7odd hs7_4 hs6_18
    have hU7_not_bad : U7 - Delta ∉ badLow :=
      not_mem_badLow_of_ge (Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact hU7_delta))
    obtain ⟨T, hTD7, hTsum⟩ :=
      hD7_good.2.2 Delta (le_trans (Nat.le_add_right Delta 19) hU7_delta) hDelta_not_bad hU7_not_bad
    have hpseudo := pseudoperfect_of_sub_sigma (by rw [hn_eq]; exact hm7pos) (hTD7.trans hD7_sub)
      (by rw [hn_eq, hσ7]; exact hTsum) hab_n
    exact hnWeird.2 hpseudo
