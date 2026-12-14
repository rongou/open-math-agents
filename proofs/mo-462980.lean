import OMAStatements.S_mo_462980
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic

namespace OMA.Mo462980

open OMA.S_mo_462980

private theorem binom_choose : ∀ n k, binom n k = Nat.choose n k
  | _, 0 => by simp [binom]
  | 0, _ + 1 => by simp [binom]
  | n + 1, k + 1 => by
      simp [binom, Nat.choose_succ_succ, binom_choose n k, binom_choose n (k + 1)]

private theorem natSum_range (n : ℕ) (f : ℕ → ℕ) :
    natSum n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [natSum]
  | succ n ih => simp [natSum, Finset.sum_range_succ, ih]

private theorem memo_poly (N k m : ℕ) (hk : k ≤ N) : keelMemo N k m = keelPoly k m := by
  induction N generalizing k with
  | zero =>
      have : k = 0 := by omega
      subst k
      rfl
  | succ N ih =>
      by_cases h : k = N + 1
      · subst k
        rfl
      · simpa only [keelMemo, if_neg h] using ih k (by omega)

private theorem conv_sum (n m : ℕ) :
    keelConv n m = ∑ i ∈ Finset.range (n - 3),
      n.choose (i + 2) * ∑ r ∈ Finset.range (m + 1),
        keelPoly (i + 3) r * keelPoly (n - (i + 2) + 1) (m - r) := by
  simp only [keelConv, keelConvWith, natSum_range, binom_choose]

private theorem poly_three (m : ℕ) : keelPoly 3 m = if m = 0 then 1 else 0 := by
  simp [keelPoly, keelMemo, keelStep]

private theorem poly_zero (n : ℕ) : keelPoly n 0 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      conv_lhs => simp only [keelPoly, keelMemo, ↓reduceIte]
      by_cases hn : n < 3
      · simp [keelStep, hn]
      · simpa only [keelStep, if_neg hn, memo_poly n n 0 le_rfl] using ih

private theorem poly_step (n m : ℕ) (hn : 3 ≤ n) :
    keelPoly (n + 1) (m + 1) = keelPoly n (m + 1) + keelPoly n m + keelConv n m / 2 := by
  have hc : keelConvWith (keelMemo n) n m = keelConv n m := by
    simp only [keelConv, keelConvWith, natSum_range]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [memo_poly n (i + 3) r (by omega), memo_poly n (n - (i + 2) + 1) (m - r) (by omega)]
  conv_lhs => simp only [keelPoly, keelMemo, ↓reduceIte]
  rw [keelStep, if_neg (by omega : ¬ n < 3), memo_poly n n _ le_rfl, memo_poly n n _ le_rfl, hc]

private theorem betti_even (m n : ℕ) : bettiM0 (2 * m) n = keelPoly n m := by
  simp [bettiM0]

private theorem central_even (k : ℕ) (hk : 1 ≤ k) : 2 ∣ (2 * k).choose k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, Nat.choose_succ_succ]
  have hs : (2 * j + 1).choose (j + 1) = (2 * j + 1).choose j := by
    simpa only [show 2 * j + 1 - j = j + 1 by omega] using
      (Nat.choose_symm (n := 2 * j + 1) (k := j) (by omega))
  rw [hs, ← two_mul]
  exact dvd_mul_right 2 _

private theorem sum_even (K : ℕ) (f : ℕ → ℕ)
    (hs : ∀ i < K, f (K - 1 - i) = f i)
    (hm : K % 2 = 1 → 2 ∣ f (K / 2)) : 2 ∣ ∑ i ∈ Finset.range K, f i := by
  let k := K / 2
  let e := K % 2
  have he : K = (k + e) + k := by dsimp [k, e]; omega
  have ht : (∑ i ∈ Finset.range k, f (k + e + i)) = ∑ i ∈ Finset.range k, f i := by
    rw [← Finset.sum_range_reflect (fun i => f (k + e + i)) k]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [show k + e + (k - 1 - i) = K - 1 - i by omega, hs i (by omega)]
  have hsplit : (∑ i ∈ Finset.range K, f i) =
      (∑ i ∈ Finset.range (k + e), f i) + ∑ i ∈ Finset.range k, f i := by
    conv_lhs => rw [he, Finset.sum_range_add, ht]
  rw [hsplit]
  rcases (show e = 0 ∨ e = 1 by dsimp [e]; omega) with hz | ho
  · rw [hz, add_zero, ← two_mul]
    exact dvd_mul_right 2 _
  · rw [ho, Finset.sum_range_succ, add_right_comm, ← two_mul]
    exact dvd_add (dvd_mul_right 2 _) (hm ho)

private theorem conv_even (n m : ℕ) (hn : 3 ≤ n) : 2 ∣ keelConv n m := by
  rw [conv_sum]
  refine sum_even (n - 3) _ ?_ ?_
  · intro i hi
    have hc : n.choose (n - 3 - 1 - i + 2) = n.choose (i + 2) := by
      rw [show n - 3 - 1 - i + 2 = n - (i + 2) by omega, Nat.choose_symm (by omega)]
    rw [hc]
    congr 1
    rw [← Finset.sum_range_reflect
      (fun r => keelPoly (i + 3) r * keelPoly (n - (i + 2) + 1) (m - r)) (m + 1)]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' := Finset.mem_range.mp hr
    rw [show n - 3 - 1 - i + 3 = n - (i + 2) + 1 by omega,
      show n - (n - 3 - 1 - i + 2) + 1 = i + 3 by omega,
      show m + 1 - 1 - r = m - r by omega, show m - (m - r) = r by omega, mul_comm]
  · intro ho
    refine dvd_mul_of_dvd_left ?_ _
    exact (show 2 ∣ n.choose ((n - 3) / 2 + 2) by
      have he : n = 2 * ((n - 3) / 2 + 2) := by omega
      nth_rw 1 [he]
      exact central_even ((n - 3) / 2 + 2) (by omega))

private theorem conv_rectangle (A B : ℕ → ℕ) (a b m : ℕ)
    (ha : ∀ x, a < x → A x = 0) (hb : ∀ y, b < y → B y = 0) :
    (∑ r ∈ Finset.range (m + 1), A r * B (m - r)) =
      ∑ x ∈ Finset.range (a + 1), ∑ y ∈ Finset.range (b + 1),
        if x + y = m then A x * B y else 0 := by
  let f (x : ℕ) := if x ≤ m then A x * B (m - x) else 0
  have hf (x : ℕ) :
      (∑ y ∈ Finset.range (b + 1), if x + y = m then A x * B y else 0) = f x := by
    by_cases hx : x ≤ m
    · simp only [f, if_pos hx]
      by_cases hy : m - x ≤ b
      · rw [Finset.sum_eq_single (m - x)]
        · rw [if_pos (by omega)]
        · intro y _ hne
          rw [if_neg (by omega)]
        · intro hmem
          exact (hmem (Finset.mem_range.mpr (by omega))).elim
      · rw [hb _ (by omega), mul_zero]
        refine Finset.sum_eq_zero fun y hym => ?_
        have hym' := Finset.mem_range.mp hym
        rw [if_neg (by omega)]
    · simp only [f, if_neg hx]
      exact Finset.sum_eq_zero fun y _ => if_neg (by omega)
  simp_rw [hf]
  calc
    _ = ∑ r ∈ Finset.range (m + 1), f r := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr' := Finset.mem_range.mp hr
      simp only [f, if_pos (by omega : r ≤ m)]
    _ = ∑ r ∈ Finset.range (max a m + 1), f r := by
      apply Finset.sum_subset
      · intro r hr
        have hr' := Finset.mem_range.mp hr
        exact Finset.mem_range.mpr (by omega)
      · intro r _ hr
        have hr' : ¬ r < m + 1 := fun h => hr (Finset.mem_range.mpr h)
        simp only [f, if_neg (by omega : ¬ r ≤ m)]
    _ = ∑ r ∈ Finset.range (a + 1), f r := by
      symm
      apply Finset.sum_subset
      · intro r hr
        have hr' := Finset.mem_range.mp hr
        exact Finset.mem_range.mpr (by omega)
      · intro r _ hr
        have hr' : ¬ r < a + 1 := fun h => hr (Finset.mem_range.mpr h)
        simp [f, ha r (by omega)]

private theorem conv_mirror (A B : ℕ → ℕ) (a b m : ℕ)
    (ha : ∀ x, a < x → A x = 0) (hsa : ∀ x ≤ a, A x = A (a - x))
    (hb : ∀ y, b < y → B y = 0) (hsb : ∀ y ≤ b, B y = B (b - y))
    (hm : m ≤ a + b) :
    (∑ r ∈ Finset.range (m + 1), A r * B (m - r)) =
      ∑ r ∈ Finset.range (a + b - m + 1), A r * B (a + b - m - r) := by
  rw [conv_rectangle A B a b m ha hb, conv_rectangle A B a b (a + b - m) ha hb]
  conv_lhs =>
    rw [← Finset.sum_range_reflect (fun x => ∑ y ∈ Finset.range (b + 1),
      if x + y = m then A x * B y else 0) (a + 1)]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' := Finset.mem_range.mp hx
  simp only [Nat.add_sub_cancel]
  conv_lhs =>
    rw [← Finset.sum_range_reflect (fun y =>
      if a - x + y = m then A (a - x) * B y else 0) (b + 1)]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hy' := Finset.mem_range.mp hy
  rw [Nat.add_sub_cancel, ← hsa x (by omega), ← hsb y (by omega)]
  have he : (a - x + (b - y) = m) ↔ x + y = a + b - m := by omega
  simp only [he]

private theorem poly_dual (n : ℕ) (hn : 3 ≤ n) :
    (∀ m, n - 3 < m → keelPoly n m = 0) ∧
    (∀ m, m ≤ n - 3 → keelPoly n m = keelPoly n (n - 3 - m)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases h : n = 3
      · subst n
        exact ⟨fun m hm => by rw [poly_three, if_neg (by omega)],
          fun m hm => by
            have : m = 0 := by omega
            subst m
            rfl⟩
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have hk : 3 ≤ k := by omega
      obtain ⟨hkv, hks⟩ := ih k (by omega) hk
      have hcv (m : ℕ) (hm : k - 3 ≤ m) : keelConv k m = 0 := by
        rw [conv_sum]
        refine Finset.sum_eq_zero fun i hi => ?_
        have hi' := Finset.mem_range.mp hi
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun r _ => ?_)
        by_cases hr : i < r
        · rw [(ih (i + 3) (by omega) (by omega)).1 r (by omega), zero_mul]
        · rw [(ih (k - (i + 2) + 1) (by omega) (by omega)).1 (m - r) (by omega), mul_zero]
      have htop : keelPoly (k + 1) (k + 1 - 3) = 1 := by
        rw [show k + 1 - 3 = k - 3 + 1 by omega, poly_step k _ hk,
          hkv _ (by omega), hks (k - 3) le_rfl, Nat.sub_self, poly_zero, hcv _ le_rfl]
      refine ⟨fun m hm => ?_, fun m hm => ?_⟩
      · obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
        rw [poly_step k r hk, hkv _ (by omega), hkv r (by omega), hcv r (by omega)]
      · by_cases h0 : m = 0
        · rw [h0, Nat.sub_zero, poly_zero, htop]
        by_cases ht : m = k + 1 - 3
        · rw [ht, Nat.sub_self, poly_zero, htop]
        obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
        let s := k - 4 - r
        have hcs : keelConv k r = keelConv k s := by
          simp only [conv_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi' := Finset.mem_range.mp hi
          congr 1
          let j := k - (i + 2) + 1
          have ha := ih (i + 3) (by omega) (by omega)
          have hb := ih j (by dsimp [j]; omega) (by dsimp [j]; omega)
          have ha' : i + 3 - 3 = i := by omega
          have he : i + (j - 3) - r = s := by dsimp [s, j]; omega
          have hm' : r ≤ i + (j - 3) := by dsimp [j]; omega
          rw [ha'] at ha
          simpa only [he] using conv_mirror (keelPoly (i + 3)) (keelPoly j)
            i (j - 3) r ha.1 ha.2 hb.1 hb.2 hm'
        have hs : k + 1 - 3 - (r + 1) = s + 1 := by dsimp [s]; omega
        have h1 : k - 3 - (r + 1) = s := by dsimp [s]; omega
        have h2 : k - 3 - r = s + 1 := by dsimp [s]; omega
        rw [hs, poly_step k r hk, poly_step k s hk,
          hks (r + 1) (by omega), hks r (by omega), h1, h2, hcs, add_comm (keelPoly k s)]

private theorem middle_sum (f : ℕ → ℕ) (n : ℕ) (hn : 3 ≤ n) :
    (∑ j ∈ Finset.range (n + 1), f j) =
      f 0 + f 1 + (∑ i ∈ Finset.range (n - 3), f (i + 2)) + f (n - 1) + f n := by
  calc
    _ = (∑ j ∈ Finset.range (2 + (n - 3)), f j) + f (n - 1) + f n := by
      conv_lhs =>
        rw [show n + 1 = ((n - 1) + 1) + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ,
          show n - 1 = 2 + (n - 3) by omega]
      rw [show 2 + (n - 3) = n - 1 by omega,
        show n - 1 + 1 = n by omega]
    _ = _ := by
      rw [Finset.sum_range_add]
      simp [Finset.sum_range_succ, add_comm 2]

private theorem two_pow_step (n : ℕ) (hn : 1 ≤ n) :
    2 ^ n = 2 * 2 ^ (n - 1) := by
  calc
    2 ^ n = 2 ^ ((n - 1) + 1) := congrArg (fun t : ℕ => 2 ^ t) (by omega)
    _ = _ := by rw [pow_succ, mul_comm]

private theorem nat_le_two_pow (n : ℕ) (hn : 1 ≤ n) : n ≤ 2 ^ (n - 1) := by
  induction n with
  | zero => omega
  | succ n ih =>
      change n + 1 ≤ 2 ^ n
      by_cases h : n = 0
      · simp [h]
      have h₁ := ih (by omega)
      have h₂ := two_pow_step n (by omega)
      omega

private theorem poly_one_add (n : ℕ) (hn : 3 ≤ n) :
    keelPoly n 1 + n.choose 2 + 1 = 2 ^ (n - 1) := by
  induction n with
  | zero => omega
  | succ n ih =>
      by_cases he : n = 2
      · subst n
        decide
      have hn' : 3 ≤ n := by omega
      have hsum := middle_sum (fun j => n.choose j) n hn'
      have hchoose : n.choose (n - 1) = n := by
        simpa only [Nat.choose_one_right] using (Nat.choose_symm (n := n) (k := 1) (by omega))
      rw [Nat.sum_range_choose, Nat.choose_zero_right, Nat.choose_one_right,
        hchoose, Nat.choose_self] at hsum
      have hconv : keelConv n 0 = ∑ i ∈ Finset.range (n - 3), n.choose (i + 2) := by
        simp [conv_sum, poly_zero]
      rw [← hconv] at hsum
      have hp := two_pow_step n (by omega)
      have hih := ih hn'
      rw [poly_step n 0 hn', poly_zero, Nat.choose_succ_succ, Nat.choose_one_right]
      change keelPoly n 1 + 1 + keelConv n 0 / 2 + (n + n.choose 2) + 1 = 2 ^ n
      omega

private theorem poly_one (n : ℕ) (hn : 3 ≤ n) :
    keelPoly n 1 = 2 ^ (n - 1) - binom n 2 - 1 := by
  have h := poly_one_add n hn
  rw [binom_choose]
  omega

private theorem poly_lower_shift (k i : ℕ) (hk : 3 ≤ k) :
    keelPoly k 1 ≤ keelPoly (k + i) (i + 1) := by
  induction i with
  | zero => simp
  | succ i ih =>
      rw [show k + (i + 1) = (k + i) + 1 by omega, poly_step (k + i) (i + 1) (by omega)]
      omega

private theorem betti_lower (m n : ℕ) (hm : 1 ≤ m) (hn : m + 2 ≤ n) :
    bettiM0 2 (n - (m - 1)) ≤ bettiM0 (2 * m) n := by
  rw [show bettiM0 2 (n - (m - 1)) = keelPoly (n - (m - 1)) 1 from betti_even 1 _,
    betti_even]
  simpa only [show n - (m - 1) + (m - 1) = n by omega, show m - 1 + 1 = m by omega] using
    poly_lower_shift (n - (m - 1)) (m - 1) (by omega)

private theorem power_le_desc (m k : ℕ) (hk : k ≤ m) : m ^ k ≤ (2 * m).descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, Nat.descFactorial_succ, mul_comm (m ^ k) m]
      exact Nat.mul_le_mul (by omega) (ih (by omega))

private theorem exists_pow_lt (C d : ℕ) : ∃ n ≥ 3, C * n ^ d < 2 ^ n := by
  let k := d + 1
  let F := k.factorial
  let m := k + F * C * 2 ^ d + 3
  have hm : F * C * 2 ^ d < m := by dsimp only [m]; omega
  refine ⟨2 * m, by dsimp only [m]; omega, ?_⟩
  have hd := power_le_desc m k (by dsimp only [m]; omega)
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hd
  apply Nat.lt_of_mul_lt_mul_left (a := F)
  calc
    F * (C * (2 * m) ^ d) = (F * C * 2 ^ d) * m ^ d := by rw [mul_pow]; ring
    _ < m * m ^ d := Nat.mul_lt_mul_of_pos_right hm (Nat.pow_pos (by dsimp only [m]; omega))
    _ = m ^ k := by simp only [k, pow_succ, mul_comm]
    _ ≤ F * (2 * m).choose k := hd
    _ ≤ F * 2 ^ (2 * m) := Nat.mul_le_mul_left F (Nat.choose_le_two_pow _ _)

private theorem poly_one_not_bounded : ¬ IsPolyBounded (fun n => keelPoly n 1) := by
  rintro ⟨C, d, hC⟩
  let D := max d 2
  obtain ⟨n, hn, hlt⟩ := exists_pow_lt (2 * (C + 1 + 1)) D
  have hP : keelPoly n 1 ≤ C * n ^ D :=
    (hC n hn).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by omega) (le_max_left d 2)))
  have hB : n.choose 2 ≤ n ^ D :=
    (Nat.choose_le_pow n 2).trans (Nat.pow_le_pow_right (by omega) (le_max_right d 2))
  have h1 : 1 ≤ n ^ D := Nat.one_le_pow _ _ (by omega)
  have he := poly_one_add n hn
  have hstep := two_pow_step n (by omega)
  have hbig : 2 * (keelPoly n 1 + n.choose 2 + 1) ≤ 2 * (C + 1 + 1) * n ^ D := by
    calc
      _ ≤ 2 * (C * n ^ D + n ^ D + n ^ D) := by gcongr
      _ = _ := by ring
  omega

private theorem poly_exp (m : ℕ) : ∃ C, ∀ n, 3 ≤ n → keelPoly n m ≤ C * (m + 1) ^ n := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
      cases m with
      | zero => exact ⟨1, fun n _ => by simp [poly_zero]⟩
      | succ m =>
          classical
          let D (r : ℕ) := if hr : r < m + 1 then Classical.choose (ih r hr) * (r + 1) else 0
          have hD (r : ℕ) (hr : r ≤ m) (t : ℕ) (ht : 2 ≤ t) :
              keelPoly (t + 1) r ≤ D r * (r + 1) ^ t := by
            have hr' : r < m + 1 := by omega
            rw [show D r = Classical.choose (ih r hr') * (r + 1) by simp only [D, dif_pos hr'],
              mul_assoc, mul_comm (r + 1), ← pow_succ]
            exact Classical.choose_spec (ih r hr') (t + 1) (by omega)
          let W (r : ℕ) := D r * D (m - r)
          let S := ∑ r ∈ Finset.range (m + 1), W r
          let C := D m + S
          refine ⟨C, fun n hn => ?_⟩
          induction n with
          | zero => omega
          | succ n ihn =>
              by_cases hn' : 3 ≤ n
              · have hp : keelPoly n m ≤ D m * (m + 2) ^ n := by
                  calc
                    _ ≤ D m * (m + 1) ^ (n - 1) := by
                      simpa only [show n - 1 + 1 = n by omega] using
                        hD m le_rfl (n - 1) (by omega)
                    _ ≤ _ := by
                      gcongr <;> omega
                have hconv : keelConv n m ≤ S * (m + 2) ^ n := by
                  let F (r j : ℕ) := (r + 1) ^ j * (m - r + 1) ^ (n - j) * n.choose j
                  rw [conv_sum]
                  calc
                    _ ≤ ∑ i ∈ Finset.range (n - 3), ∑ r ∈ Finset.range (m + 1),
                        W r * F r (i + 2) := by
                      refine Finset.sum_le_sum fun i hi => ?_
                      have hi' := Finset.mem_range.mp hi
                      rw [Finset.mul_sum]
                      refine Finset.sum_le_sum fun r hr => ?_
                      have hr' := Finset.mem_range.mp hr
                      have ha := hD r (by omega) (i + 2) (by omega)
                      have hb := hD (m - r) (by omega) (n - (i + 2)) (by omega)
                      calc
                        _ ≤ n.choose (i + 2) *
                            ((D r * (r + 1) ^ (i + 2)) *
                              (D (m - r) * (m - r + 1) ^ (n - (i + 2)))) := by gcongr
                        _ = _ := by dsimp only [F, W]; ring
                    _ = ∑ r ∈ Finset.range (m + 1), W r * ∑ i ∈ Finset.range (n - 3), F r (i + 2) := by
                      rw [Finset.sum_comm]
                      simp_rw [Finset.mul_sum]
                    _ ≤ ∑ r ∈ Finset.range (m + 1), W r * (m + 2) ^ n := by
                      refine Finset.sum_le_sum fun r hr => Nat.mul_le_mul_left _ ?_
                      have hr' := Finset.mem_range.mp hr
                      have hbin := add_pow (r + 1) (m - r + 1) n
                      rw [show r + 1 + (m - r + 1) = m + 2 by omega] at hbin
                      have h := middle_sum (F r) n hn'
                      change (m + 2) ^ n = (∑ j ∈ Finset.range (n + 1), F r j) at hbin
                      omega
                    _ = _ := by rw [← Finset.sum_mul]
                rw [poly_step n m hn']
                change _ ≤ C * (m + 2) ^ (n + 1)
                calc
                  _ ≤ C * (m + 2) ^ n + D m * (m + 2) ^ n + S * (m + 2) ^ n := by
                    exact Nat.add_le_add (Nat.add_le_add (ihn hn') hp)
                      ((Nat.div_le_self _ _).trans hconv)
                  _ = (2 * C) * (m + 2) ^ n := by dsimp only [C]; ring
                  _ ≤ ((m + 2) * C) * (m + 2) ^ n := by gcongr; omega
                  _ = _ := by rw [pow_succ]; ring
              · have he : n + 1 = 3 := by omega
                rw [he, poly_three, if_neg (by omega)]
                exact Nat.zero_le _

private theorem genus_formula (g n : ℕ) (hg : 3 ≤ g) (hn : 1 ≤ n) :
    arbarelloCornalbaB2 g n = 2 + n + boundaryDivisorCount g n := by
  obtain ⟨j, rfl⟩ : ∃ j, g = j + 3 := ⟨g - 3, by omega⟩
  let a := 2 ^ (n - 1)
  have hp : 2 ^ n = 2 * a := two_pow_step n hn
  have ha : n ≤ a := nat_le_two_pow n hn
  have hb : 2 + n + (2 * a - n - 1) = 1 + 2 * a := by omega
  simp only [arbarelloCornalbaB2, boundaryDivisorCount, hp]
  by_cases he : (j + 3) % 2 = 0
  · have hc : j + 3 + 1 = 2 + 2 * ((j + 3 - 1) / 2) + 1 := by omega
    rw [if_pos he, ← add_assoc, ← add_assoc, hb, hc]
    change 1 + (2 + 2 * ((j + 3 - 1) / 2) + 1) * a =
      1 + 2 * a + (j + 3 - 1) / 2 * (2 * a) + a
    ring
  · have hc : j + 3 + 1 = 2 + 2 * ((j + 3 - 1) / 2) := by omega
    rw [if_neg he, add_zero, ← add_assoc, hb, hc]
    change 1 + (2 + 2 * ((j + 3 - 1) / 2)) * a =
      1 + 2 * a + (j + 3 - 1) / 2 * (2 * a)
    ring

private theorem genus_lower (g n : ℕ) (hn : 3 ≤ n) :
    keelPoly n 1 ≤ arbarelloCornalbaB2 g n := by
  have hp := two_pow_step n (by omega)
  have ha := nat_le_two_pow n (by omega)
  rw [poly_one n hn]
  rcases g with _ | _ | _ | j
  · rfl
  · simp only [arbarelloCornalbaB2]
    omega
  · simp only [arbarelloCornalbaB2]
    omega
  · change _ ≤ 1 + (j + 3 + 1) * 2 ^ (n - 1)
    have hb : 2 ^ (n - 1) ≤ (j + 3 + 1) * 2 ^ (n - 1) := by
      calc
        _ = 1 * 2 ^ (n - 1) := (one_mul _).symm
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    omega

end OMA.Mo462980

open OMA.S_mo_462980 OMA.Mo462980 in
theorem OMA.solution : type_of% @OMA.S_mo_462980.main := by
  refine ⟨⟨conv_even, ?_, ?_, ?_⟩, ⟨?_, ?_, betti_lower⟩,
    ⟨?_, ?_⟩, ⟨poly_exp, ?_⟩, ⟨genus_formula, ?_, ?_⟩⟩
  · intro n _
    simp [bettiM0, poly_zero]
  · decide
  · intro n hn
    exact (betti_even 1 n).trans (poly_one n hn)
  · intro j
    constructor
    · intro hz
      by_contra ho
      have he : j % 2 = 0 := by omega
      have hs := hz (j / 2 + 3) (by omega)
      simp only [bettiM0, if_pos he] at hs
      rw [(poly_dual (j / 2 + 3) (by omega)).2 (j / 2) (by omega),
        show j / 2 + 3 - 3 - j / 2 = 0 by omega, poly_zero] at hs
      omega
    · intro ho n _
      simp [bettiM0, ho]
  · intro j
    constructor
    · rintro ⟨C, d, hC⟩
      by_contra hj
      have he : j % 2 = 0 := by omega
      obtain ⟨m, rfl⟩ : ∃ m, j = 2 * m := ⟨j / 2, by omega⟩
      have hm : 1 ≤ m := by omega
      apply poly_one_not_bounded
      refine ⟨C * (m + 1) ^ d, d, fun k hk => ?_⟩
      have hs := betti_lower m (k + (m - 1)) hm (by omega)
      rw [show k + (m - 1) - (m - 1) = k by omega,
        show bettiM0 2 k = keelPoly k 1 from betti_even 1 k] at hs
      have ht : k + (m - 1) ≤ (m + 1) * k := by
        have hmk : m ≤ m * k := by
          calc
            _ = m * 1 := (mul_one _).symm
            _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
        rw [Nat.add_mul, one_mul]
        omega
      calc
        _ ≤ bettiM0 (2 * m) (k + (m - 1)) := hs
        _ ≤ C * (k + (m - 1)) ^ d := hC _ (by omega)
        _ ≤ C * ((m + 1) * k) ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _)
        _ = _ := by rw [mul_pow, mul_assoc]
    · rintro (rfl | ho)
      · exact ⟨1, 0, fun n _ => by simp [bettiM0, poly_zero]⟩
      · exact ⟨0, 0, fun n _ => by simp [bettiM0, ho]⟩
  · exact fun n m hn hm => (poly_dual n hn).1 m hm
  · exact fun n m hn hm => (poly_dual n hn).2 m hm
  · intro j
    by_cases he : j % 2 = 0
    · obtain ⟨C, hC⟩ := poly_exp (j / 2)
      exact ⟨C, j / 2 + 1, by omega, fun n hn => by
        simpa only [bettiM0, if_pos he] using hC n hn⟩
    · exact ⟨0, 1, le_rfl, fun n _ => by simp [bettiM0, he]⟩
  · intro g
    rintro ⟨C, d, hC⟩
    exact poly_one_not_bounded ⟨C, d, fun n hn => (genus_lower g n hn).trans (hC n hn)⟩
  · intro c k hc _
    constructor
    · intro hz
      have he := hz (k + 3) (by omega)
      change c * binom (k + 3) k = 0 at he
      rw [binom_choose] at he
      exact (Nat.ne_of_gt (Nat.mul_pos (by omega) (Nat.choose_pos (by omega)))) he
    · refine ⟨c, k, fun n _ => ?_⟩
      change c * binom n k ≤ c * n ^ k
      rw [binom_choose]
      exact Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _)
