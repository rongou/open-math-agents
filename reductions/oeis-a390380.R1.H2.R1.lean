import OMAReductions.R_oeis_a390380_R1
import Mathlib

/-! Every integer from 6564 through one million is represented. A minimal larger
exception is either squarefree or the product
of one odd prime square and a coprime squarefree kernel from an explicit list.
The finite witness computation and the descent are both checked in Lean. -/
namespace OMA.R_oeis_a390380_R1_H2_R1

open OMA.S_oeis_a390380

private def Represents (n : ℤ) : Prop :=
  ∃ x y z : ℤ, x ^ 2 ≤ n ∧ y ^ 2 ≤ n ∧ z ^ 2 ≤ n ∧ x ^ 2 + y ^ 2 - z ^ 2 = n

theorem of_small_square (d m : ℕ) (hd : 3 ≤ d)
    (hs : d ^ 2 ≤ m) (hlarge : 6563 < d ^ 2 * m) :
    Represents ((d : ℤ) ^ 2 * m) := by
  let r : ℤ := m.sqrt
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hds : (d : ℤ) ≤ r := by dsimp [r]; exact_mod_cast (Nat.le_sqrt'.mpr hs)
  have hr : r ^ 2 ≤ (m : ℤ) := by dsimp [r]; exact_mod_cast Nat.sqrt_le' m
  have hr' : (m : ℤ) < (r + 1) ^ 2 := by dsimp [r]; exact_mod_cast (show m < (m.sqrt + 1)^2 from Nat.lt_succ_sqrt' m)
  have hd' : (3 : ℤ) ≤ d := by exact_mod_cast hd
  have h5 : 5 ≤ r ∨ (4 : ℤ) ≤ d := by
    by_contra! small
    have d3 : (d : ℤ) = 3 := by omega
    have hm25 : (m : ℤ) < 25 := by nlinarith [mul_nonneg (show 0 ≤ 4-r by omega) (show 0 ≤ 6+r by omega)]
    have ht : (6563 : ℤ) < (d : ℤ)^2 * m := by exact_mod_cast hlarge
    rw [d3] at ht
    nlinarith
  let c : ℤ := (r - m + (d : ℤ) ^ 2) % 2
  let b : ℤ := r - c
  let t : ℤ := m - b ^ 2
  have hc : c = 0 ∨ c = 1 := Int.emod_two_eq_zero_or_one _
  have hb : 0 ≤ b ∧ b ≤ r := by dsimp [b]; omega
  have ht : 0 ≤ t ∧ t ≤ 4*r := by
    rcases hc with hc | hc <;> dsimp [t,b] <;> rw [hc] <;> constructor <;> nlinarith
  have hp : (t - (d : ℤ)^2) % 2 = 0 := by
    have hbp : b % 2 = ((m : ℤ) - (d : ℤ)^2) % 2 := by dsimp [b,c]; omega
    have hsquare : b ^ 2 % 2 = b % 2 := by
      rw [pow_two, Int.mul_emod]
      rcases Int.emod_two_eq_zero_or_one b with v | v <;> rw [v] <;> decide
    dsimp [t]
    omega
  obtain ⟨z,hz⟩ := Int.dvd_of_emod_eq_zero hp
  let y := z + (d : ℤ) ^ 2
  have hy : 2*y = t + (d : ℤ)^2 := by dsimp [y]; omega
  have hbnd : (d : ℤ)^2 + 4*r ≤ 2*(d : ℤ)*r := by
    by_cases h : (d : ℤ) = 3
    · have hr5 : 5 ≤ r := by omega
      rw [h]
      nlinarith
    · have h4 : 4 ≤ (d : ℤ) := by omega
      nlinarith [mul_nonneg (sub_nonneg.mpr hds) (show 0 ≤ (d : ℤ) by omega),
        mul_nonneg (sub_nonneg.mpr h4) hr0]
  have hprod : (d : ℤ)^2 * r^2 ≤ (d : ℤ)^2*m :=
    mul_le_mul_of_nonneg_left hr (sq_nonneg _)
  have hy0 : 0 ≤ y := by nlinarith [sq_nonneg (d : ℤ)]
  have hyd : y ≤ (d : ℤ)*r := by nlinarith
  have hysq : y^2 ≤ (d : ℤ)^2*m := by
    nlinarith [mul_self_le_mul_self hy0 hyd]
  refine ⟨d*b, y, z, ?_, hysq, ?_, ?_⟩
  · have hb2 : b^2 ≤ r^2 := by nlinarith [mul_self_le_mul_self hb.1 hb.2]
    nlinarith [mul_le_mul_of_nonneg_left hb2 (sq_nonneg (d : ℤ))]
  · have hz1 : 0 ≤ y-z := by dsimp [y]; nlinarith [sq_nonneg (d : ℤ)]
    have hz2 : 0 ≤ y+z := by dsimp [y]; omega
    nlinarith [mul_nonneg hz1 hz2]
  · dsimp [y]
    have hdesc : (d : ℤ)^2 * (t - (d : ℤ)^2) = (d : ℤ)^2 * (2*z) := by rw [hz]
    dsimp [t] at hdesc
    nlinarith

/-- The 77 nonnegative exceptions listed through 6563 in A390380. -/
private def smallKernels : List ℕ := [
  3, 6, 11, 15, 22, 27, 35, 38, 42, 55, 59, 66, 78, 83, 87, 95, 110, 118,
  123, 131, 143, 150, 187, 210, 222, 227, 255, 262, 266, 278, 299, 303, 323,
  326, 395, 402, 447, 483, 502, 551, 563, 590, 618, 635, 678, 735, 755, 838,
  843, 867, 902, 930, 942, 1003, 1007, 1034, 1091, 1162, 1190, 1295, 1326,
  1482, 1523, 1770, 1790, 2067, 2103, 2407, 2483, 2598, 2782, 3422, 3495,
  4686, 5447, 5727, 6563]

private def masks : ℕ → ℕ × ℕ × ℕ
  | 0 => (1,1,1)
  | x+1 =>
    let s := masks x
    let row := 1 ||| (s.1 <<< (2*x+1))
    let diff := row ||| s.2.1
    (row, diff, (diff <<< (x+1)^2) ||| s.2.2)

private def RowSound (x bits : ℕ) : Prop :=
  ∀ j, bits.testBit j = true → ∃ z ≤ x, j + z^2 = x^2

private def DiffSound (x bits : ℕ) : Prop :=
  ∀ j, bits.testBit j = true → ∃ y ≤ x, ∃ z ≤ y, j + z^2 = y^2

private def RepSound (bits : ℕ) : Prop := ∀ n, bits.testBit n = true → Represents n

private theorem representations {x d n : ℕ} (hd : DiffSound x d)
    (h : (d <<< x^2).testBit n = true) : Represents n := by
  simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨y,hy,z,hz,he⟩ := hd _ h.2
  have hzy := Nat.pow_le_pow_left hz 2
  have hyx := Nat.pow_le_pow_left hy 2
  have heq : x^2+y^2 = n+z^2 := by omega
  refine ⟨x,y,z,?_,?_,?_,?_⟩
  · exact_mod_cast h.1
  · exact_mod_cast hyx.trans h.1
  · exact_mod_cast hzy.trans (hyx.trans h.1)
  · have heq' : (x : ℤ)^2+(y : ℤ)^2 = (n : ℤ)+(z : ℤ)^2 := by exact_mod_cast heq
    omega

private theorem masks_sound (x : ℕ) : RowSound x (masks x).1 ∧
    DiffSound x (masks x).2.1 ∧ RepSound (masks x).2.2 := by
  induction x with
  | zero =>
    simp only [masks, RowSound, DiffSound, RepSound, Nat.testBit_one_eq_true_iff_self_eq_zero]
    refine ⟨?_, ?_, ?_⟩
    · rintro j rfl
      exact ⟨0, by decide, by decide⟩
    · rintro j rfl
      exact ⟨0, by decide, 0, by decide, by decide⟩
    · rintro j rfl
      exact ⟨0,0,0,by decide,by decide,by decide,by decide⟩
  | succ x ih =>
    obtain ⟨hr,hd,hp⟩ := ih
    have row : RowSound (x+1) (masks (x+1)).1 := by
      intro j h
      simp only [masks, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_one_eq_true_iff_self_eq_zero,
        Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with rfl | ⟨hj, hb⟩
      · exact ⟨x+1, le_rfl, by simp⟩
      · obtain ⟨z,hz,he⟩ := hr _ hb
        refine ⟨z,by omega,?_⟩
        have hx : (x+1)^2 = x^2 + (2*x+1) := by ring
        omega
    have diff : DiffSound (x+1) (masks (x+1)).2.1 := by
      intro j h
      change (((masks (x+1)).1 ||| (masks x).2.1).testBit j = true) at h
      simp only [Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · exact ⟨x+1,le_rfl,row j h⟩
      · obtain ⟨y,hy,hz⟩ := hd _ h
        exact ⟨y,by omega,hz⟩
    refine ⟨row,diff,?_⟩
    intro n h
    change ((((masks (x+1)).2.1 <<< (x+1)^2) ||| (masks x).2.2).testBit n = true) at h
    simp only [Nat.testBit_or, Bool.or_eq_true] at h
    exact h.elim (representations diff) (hp n)

private def listMask : List ℕ → ℕ
  | [] => 0
  | h :: t => 2^h ||| listMask t

private theorem listMask_sound {l : List ℕ} {n : ℕ}
    (h : (listMask l).testBit n = true) : n ∈ l := by
  induction l with
  | nil => simp [listMask] at h
  | cons a t ih =>
    simp only [listMask, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
      decide_eq_true_eq] at h
    rcases h with rfl | h
    · simp
    · exact List.mem_cons_of_mem a (ih h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem coverage :
    (2^1000001-1) &&& ((masks 1000).2.2 ||| listMask smallKernels) = 2^1000001-1 := by
  decide +kernel

theorem bounded_classification {n : ℕ} (hn : n ≤ 1000000) :
    Represents n ∨ n ∈ smallKernels := by
  have ht := congrArg (fun m : ℕ => m.testBit n) coverage
  have hlt : n < 1000001 := by omega
  simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one,
    Nat.testBit_or, hlt, decide_true, Bool.true_and, Bool.or_eq_true] at ht
  exact ht.imp ((masks_sound 1000).2.2 _) listMask_sound

private theorem kernel_le {n : ℕ} (hn : n ∈ smallKernels) : n ≤ 6563 := by
  have hall : smallKernels.all (fun k => decide (k ≤ 6563)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hall n hn)

/-- Explicit witnesses for the finite cases where the large prime divides the kernel. -/
private def witnesses : List (ℕ × ℕ × ℕ) := [
  (1498, 64, 3),
  (3420, 342, 341),
  (2119, 1005, 1002),
  (2317, 1375, 1374),
  (1758, 170, 169),
  (2943, 123, 122),
  (1570, 148, 147),
  (1343, 465, 464),
  (3150, 674, 673),
  (5623, 4187, 4186),
  (13358, 8692, 8691),
  (1433, 151, 150),
  (2559, 1315, 1312),
  (3200, 958, 957),
  (2937, 443, 406),
  (4148, 110, 57),
  (12129, 3739, 3738),
  (8158, 5580, 5579),
  (1231, 451, 450),
  (4817, 1137, 1130),
  (1868, 1010, 1009),
  (1672, 880, 861),
  (1511, 493, 492),
  (36036, 1638, 1637),
  (2829, 889, 888),
  (1330, 398, 393),
  (59436, 2286, 2285),
  (2481, 1003, 1000),
  (7573, 1531, 1530),
  (2408, 90, 19),
  (32146, 25494, 25493),
  (1422, 1102, 1101),
  (4072, 320, 319),
  (9516, 1086, 1073),
  (22067, 2337, 2306),
  (5643, 3835, 3834),
  (1693, 157, 114),
  (3451, 1291, 1290),
  (13774, 8490, 8489),
  (4859, 1227, 1222),
  (30922, 442, 291),
  (1740, 992, 991),
  (6280, 1068, 1061),
  (531684, 9846, 9845)]

private def witnessed (n : ℕ) : Bool := witnesses.any fun t =>
  decide (t.1^2 ≤ n ∧ t.2.1^2 ≤ n ∧ t.2.2^2 ≤ n ∧ t.1^2+t.2.1^2=n+t.2.2^2)

private theorem witnessed_sound {n : ℕ} (h : witnessed n = true) : Represents n := by
  obtain ⟨⟨x,y,z⟩, _, he⟩ := List.any_eq_true.mp h
  simp only [decide_eq_true_eq] at he
  obtain ⟨hx,hy,hz,he⟩ := he
  refine ⟨x,y,z,?_,?_,?_,?_⟩
  · exact_mod_cast hx
  · exact_mod_cast hy
  · exact_mod_cast hz
  · have : (x : ℤ)^2+(y : ℤ)^2=(n : ℤ)+(z : ℤ)^2 := by exact_mod_cast he
    omega

private def factors : List (List ℕ) := [
  [3], [2, 3], [11], [3, 5], [2, 11], [3, 3, 3], [5, 7],
  [2, 19], [2, 3, 7], [5, 11], [59], [2, 3, 11], [2, 3, 13], [83],
  [3, 29], [5, 19], [2, 5, 11], [2, 59], [3, 41], [131], [11, 13],
  [2, 3, 5, 5], [11, 17], [2, 3, 5, 7], [2, 3, 37], [227], [3, 5, 17], [2, 131],
  [2, 7, 19], [2, 139], [13, 23], [3, 101], [17, 19], [2, 163], [5, 79],
  [2, 3, 67], [3, 149], [3, 7, 23], [2, 251], [19, 29], [563], [2, 5, 59],
  [2, 3, 103], [5, 127], [2, 3, 113], [3, 5, 7, 7], [5, 151], [2, 419], [3, 281],
  [3, 17, 17], [2, 11, 41], [2, 3, 5, 31], [2, 3, 157], [17, 59], [19, 53], [2, 11, 47],
  [1091], [2, 7, 83], [2, 5, 7, 17], [5, 7, 37], [2, 3, 13, 17], [2, 3, 13, 19], [1523],
  [2, 3, 5, 59], [2, 5, 179], [3, 13, 53], [3, 701], [29, 83], [13, 191], [2, 3, 433],
  [2, 13, 107], [2, 29, 59], [3, 5, 233], [2, 3, 11, 71], [13, 419], [3, 23, 83], [6563]]

private def kernelPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 47, 53, 59, 67, 71, 79, 83, 101, 103, 107, 113, 127, 131, 139, 149, 151, 157, 163, 179, 191, 227, 233, 251, 281, 419, 433, 563, 701, 1091, 1523, 6563]

private theorem kernel_prime {q : ℕ} (h : q ∈ kernelPrimes) : q.Prime := by
  simp only [kernelPrimes, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem shared_prime {m p : ℕ} (hm : m ∈ smallKernels)
    (hp : p.Prime) (hd : p ∣ m) (hl : 1000000 < p^2*m) : Represents ((p : ℤ)^2*m) := by
  have prod_map : smallKernels = factors.map List.prod := by decide +kernel
  rw [prod_map] at hm
  obtain ⟨l,hlm,rfl⟩ := List.mem_map.mp hm
  obtain ⟨q,hq,hdq⟩ := (Nat.prime_iff.mp hp).dvd_prod_iff.mp hd
  have all : factors.all (fun f => f.all (fun q => decide (q ∈ kernelPrimes) &&
      (!decide (1000000 < q^2*f.prod) || witnessed (q^2*f.prod)))) = true := by decide +kernel
  have hit := List.all_eq_true.mp (List.all_eq_true.mp all l hlm) q hq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hit
  have he : p = q := (Nat.dvd_prime (kernel_prime hit.1)).mp hdq |>.resolve_left hp.ne_one
  subst q
  have hw : witnessed (p^2*l.prod) = true := by simpa [hl] using hit.2
  exact_mod_cast witnessed_sound hw

private theorem of_four (m : ℕ) (hm : 6563 < 4*m) : Represents (4*(m : ℤ)) := by
  let r : ℤ := m.sqrt
  have hr : r^2 ≤ (m : ℤ) := by dsimp [r]; exact_mod_cast Nat.sqrt_le' m
  have hr' : (m : ℤ) < (r+1)^2 := by
    dsimp [r]
    exact_mod_cast (show m < (m.sqrt+1)^2 from Nat.lt_succ_sqrt' m)
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hm' : (6563 : ℤ) < 4*m := by exact_mod_cast hm
  let t : ℤ := m-r^2
  have ht : 0 ≤ t ∧ t ≤ 2*r := by dsimp [t]; constructor <;> nlinarith
  have he : (m : ℤ) = r^2+t := by dsimp [t]; ring
  have hy : (t+1)^2 ≤ 4*m := by
    by_cases h : t = 2*r
    · rw [h] at he ⊢
      have : 1 ≤ r := by
        by_contra! h
        have : r = 0 := by omega
        rw [this] at he
        nlinarith
      nlinarith
    · have hlt : t+1 ≤ 2*r := by omega
      nlinarith [mul_self_le_mul_self (show 0 ≤ t+1 by omega) hlt]
  refine ⟨2*r,t+1,t-1,?_,hy,?_,?_⟩ <;> nlinarith

private theorem lift_square {m : ℕ} (p : ℕ) (h : Represents m) :
    Represents ((p : ℤ)^2*m) := by
  obtain ⟨x,y,z,hx,hy,hz,he⟩ := h
  refine ⟨p*x,p*y,p*z,?_,?_,?_,?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hx (sq_nonneg (p : ℤ))]
  · nlinarith [mul_le_mul_of_nonneg_left hy (sq_nonneg (p : ℤ))]
  · nlinarith [mul_le_mul_of_nonneg_left hz (sq_nonneg (p : ℤ))]
  · rw [← he]
    ring

private theorem repeated_kernel {p m : ℕ} (hm : ¬ Squarefree m) (hpos : 0 < m)
    (hs : m < p^2) (hl : 6563 < p^2*m) : Represents ((p : ℤ)^2*m) := by
  rw [Nat.squarefree_iff_prime_squarefree] at hm
  push Not at hm
  obtain ⟨q,hq,k,hk⟩ := hm
  have he : m = q^2*k := by simpa [pow_two] using hk
  have hkpos : 0 < k := by
    by_contra! h
    simp [show k = 0 by omega] at he
    omega
  have hqle : q^2 ≤ m := he ▸ Nat.le_mul_of_pos_right _ hkpos
  have hple : p^2 ≤ p^2*k := Nat.le_mul_of_pos_right _ hkpos
  have hfac : p^2*m = q^2*(p^2*k) := by rw [he]; ring
  rw [← Nat.cast_pow, ← Nat.cast_mul, hfac, Nat.cast_mul, Nat.cast_pow]
  rw [hfac] at hl
  by_cases ht : q = 2
  · subst q
    exact of_four _ (by norm_num at hl; exact hl)
  · have hq2 := hq.two_le
    exact of_small_square q _ (by omega) (by omega) hl

private theorem descend (h₁ : ∀ n : ℕ, 1000000 < n → Squarefree n → Represents n)
    (h₂ : ∀ m ∈ smallKernels, Squarefree m → ∀ p : ℕ, p.Prime → ¬ p ∣ m → 3 ≤ p → m < p^2 →
      1000000 < p^2*m → Represents ((p : ℤ)^2*m)) (n : ℕ) :
    6563 < n → Represents n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hbnd : n ≤ 1000000
    · rcases bounded_classification hbnd with h | h
      · exact h
      · have := kernel_le h
        omega
    by_cases hf : Squarefree n
    · exact h₁ n (by omega) hf
    rw [Nat.squarefree_iff_prime_squarefree] at hf
    push Not at hf
    obtain ⟨p,hp,m,hm⟩ := hf
    have he : n = p^2*m := by simpa [pow_two] using hm
    have hmpos : 0 < m := by
      by_contra! hz
      simp [show m=0 by omega] at he
      omega
    have hp2 := hp.two_le
    have hsm : m < n := by
      rw [he]
      have hs : 1 < p^2 := by nlinarith [Nat.mul_self_le_mul_self hp2]
      simpa using Nat.mul_lt_mul_of_pos_right hs hmpos
    have hlarge : 6563 < p^2*m := he ▸ hn
    have hmillion : 1000000 < p^2*m := by omega
    rw [he, Nat.cast_mul, Nat.cast_pow]
    by_cases hbig : 6563 < m
    · exact lift_square p (ih m hsm hbig)
    rcases bounded_classification (by omega : m ≤ 1000000) with h | h
    · exact lift_square p h
    by_cases ht : p = 2
    · subst p
      exact of_four m (by norm_num at hlarge; exact hlarge)
    by_cases hsq : p^2 ≤ m
    · exact of_small_square p m (by omega) hsq hlarge
    by_cases hmf : Squarefree m
    · by_cases hdivide : p ∣ m
      · exact shared_prime h hp hdivide hmillion
      · exact h₂ m h hmf p hp hdivide (by omega) (by omega) hmillion
    · exact repeated_kernel hmf hmpos (by omega) hlarge

/-- Every squarefree integer above one million has a bounded representation. -/
def H1 : Prop := ∀ n : ℕ, 1000000 < n → Squarefree n →
  ∃ x y z : ℤ, x^2 ≤ (n : ℤ) ∧ y^2 ≤ (n : ℤ) ∧ z^2 ≤ (n : ℤ) ∧ x^2+y^2-z^2 = (n : ℤ)

/-- For the squarefree entries of the list, test an odd prime square larger than
the kernel, coprime to it, and with product greater than one million. -/
def H2 : Prop := ∀ m ∈ ([
  3, 6, 11, 15, 22, 27, 35, 38, 42, 55, 59, 66, 78, 83, 87, 95, 110, 118,
  123, 131, 143, 150, 187, 210, 222, 227, 255, 262, 266, 278, 299, 303, 323,
  326, 395, 402, 447, 483, 502, 551, 563, 590, 618, 635, 678, 735, 755, 838,
  843, 867, 902, 930, 942, 1003, 1007, 1034, 1091, 1162, 1190, 1295, 1326,
  1482, 1523, 1770, 1790, 2067, 2103, 2407, 2483, 2598, 2782, 3422, 3495,
  4686, 5447, 5727, 6563] : List ℕ), Squarefree m → ∀ p : ℕ, p.Prime → ¬ p ∣ m → 3 ≤ p → m < p^2 →
  1000000 < p^2*m → 
  let k := (p : ℤ)^2*m
  ∃ x y z : ℤ, x^2 ≤ k ∧ y^2 ≤ k ∧ z^2 ≤ k ∧ x^2+y^2-z^2 = k

theorem main : H1 → H2 → OMA.R_oeis_a390380_R1.H2 := by
  intro h₁ h₂ k hk
  by_contra! h
  have hk0 : 0 ≤ k := by omega
  have hn : 6563 < k.toNat := by omega
  have rep := descend h₁ h₂ k.toNat hn
  rw [Int.toNat_of_nonneg hk0] at rep
  exact hk rep

theorem necessity (h : OMA.R_oeis_a390380_R1.H2) : H1 ∧ H2 := by
  have rep (n : ℕ) (hn : 6563 < n) : Represents n := by
    classical
    by_contra! hno
    have he : (n : ℤ) ∈ exceptions := hno
    have := h _ he
    omega
  refine ⟨fun n hn _ => rep n (by omega), ?_⟩
  intro m _ _ p _ _ _ _ hn
  exact_mod_cast rep (p^2*m) (by omega)

end OMA.R_oeis_a390380_R1_H2_R1
