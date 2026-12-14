import OMAReductions.R_oeis_a087708_R1_H3_R1

-- Reduction oeis-a087708.R1.H3.R1.H2.R1 of oeis-a087708.R1.H3.R1.H2 (n % 81 = 49).
-- 9 steps of 3-adic lifting eliminate 19,171 / 19,683 classes mod 3^13 (97.399%),
-- leaving 512 classes split across H1..H4 (128 classes each).

namespace OMA.R_oeis_a087708_R1_H3_R1_H2_R1

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n % 81 = 49 → n / 81 % 9 = 0 →
  (0x40004000004000000040000040005000000000000100000800000000000008000a00100a00000020000020000204000000000028020140000000000004000040828040000005000805000000a00000000001025008000000000100a00000141000000000204140200000040000000000005200000000000028040000008800000000000a08000000020000000000000300000000000001000000004140000000000044000000805000000000000128000000000000800000100a08100000000020a00000140200000000004029020000000000140000028040028000000805040800008000000000000a0100500000000000810000100000100000014020014000400000000000004000020000000000002 : ℕ).testBit (n / 729 % 2187) = true →
  ∃ k : ℕ, (OMA.S_oeis_a087708.iter n k).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087708.iter n k

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → n % 81 = 49 → n / 81 % 9 = 1 →
  (0x00000000004000020000000000000200028004028000000800000800008100000000000a00805000000000000100001020a01000000140020140000028000000000040940200000000004028000005040000000008105008000001000000000000148000000000000a0100000022000000000002820000000080000000000000c000000000000040000000105000000000001100000020140000000000004a00000000000020000004028204000000000828000005008000000000100a40800000000005000000a01000a00000020141020000200000000000028040140000000000204000040000040000005008005000100000000000001000008000000000000a0002000002000000020000020002800 : ℕ).testBit (n / 729 % 2187) = true →
  ∃ k : ℕ, (OMA.S_oeis_a087708.iter n k).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087708.iter n k

def H3 : Prop := ∀ n : ℕ, 1 ≤ n → n % 81 = 49 → n / 81 % 9 = 4 →
  (0x00000140200140004000000000000040000200000000000028000800000800000008000008000a00000000000020000100000000000001000140020140000004000004000040800000000005004028000000000000800008105008000000a00100a00000140000000000204a01000000000020140000028200000000040828040000008000000000000a40000000000005008000001100000000000141000000004000000000000060000000000000200000000828000000000008800000100a00000000000025000000000000100000020141020000000004140000028040000000000805204000000000028000005008005000000100a08100001000000000000140200a0000000000102000020000020 : ℕ).testBit (n / 729 % 2187) = true →
  ∃ k : ℕ, (OMA.S_oeis_a087708.iter n k).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087708.iter n k

def H4 : Prop := ∀ n : ℕ, 1 ≤ n → n % 81 = 49 → n / 81 % 9 = 6 →
  (0x000020000204000000000028020140000000000004000040828040000005000805000000a00000000001025008000000000100a00000141000000000204140200000040000000000005200000000000028040000008800000000000a08000000020000000000000300000000000001000000004140000000000044000000805000000000000128000000000000800000100a08100000000020a00000140200000000004029020000000000140000028040028000000805040800008000000000000a01005000000000008100001000001000000140200140004000000000000040000200000000000028000800000800000008000008000a000000000000200001000000000000010001400201400000040 : ℕ).testBit (n / 729 % 2187) = true →
  ∃ k : ℕ, (OMA.S_oeis_a087708.iter n k).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087708.iter n k

lemma g_add (y s : ℕ) :
    (fun y : ℕ => (5 * y + 2) / 3) (y + 3 * s) = (fun y : ℕ => (5 * y + 2) / 3) y + 5 * s := by
  show (5 * (y + 3 * s) + 2) / 3 = (5 * y + 2) / 3 + 5 * s
  omega

lemma g_iter_add (j : ℕ) : ∀ y t : ℕ,
    (fun y : ℕ => (5 * y + 2) / 3)^[j] (y + 3 ^ (j + 1) * t) =
      (fun y : ℕ => (5 * y + 2) / 3)^[j] y + 3 * 5 ^ j * t := by
  induction j with
  | zero => intro y t; simp
  | succ j ih =>
    intro y t
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      show 3 ^ (j + 1 + 1) * t = 3 * (3 ^ (j + 1) * t) by ring]
    have e := g_add y (3 ^ (j + 1) * t)
    simp only at e ⊢
    rw [e, show 5 * (3 ^ (j + 1) * t) = 3 ^ (j + 1) * (5 * t) by ring, ih]
    ring

lemma g_iter_ge (j : ℕ) : ∀ y : ℕ, y ≤ (fun y : ℕ => (5 * y + 2) / 3)^[j] y := by
  induction j with
  | zero => intro y; simp
  | succ j ih =>
    intro y
    rw [Function.iterate_succ_apply]
    exact (show y ≤ (5 * y + 2) / 3 by omega).trans (ih _)

lemma iter_mod_pow (j n : ℕ) :
    (fun y : ℕ => (5 * y + 2) / 3)^[j] n % 3 =
      (fun y : ℕ => (5 * y + 2) / 3)^[j] (n % 3 ^ (j + 1)) % 3 := by
  have hd : n = n % 3 ^ (j + 1) + 3 ^ (j + 1) * (n / 3 ^ (j + 1)) := by
    have h := (Nat.div_add_mod n (3 ^ (j + 1))).symm
    omega
  conv_lhs => rw [hd]
  rw [g_iter_add, show 3 * 5 ^ j * (n / 3 ^ (j + 1)) = (5 ^ j * (n / 3 ^ (j + 1))) * 3 by ring,
    Nat.add_mul_mod_self_right]

lemma iter_eq_of_nonzero (n : ℕ) : ∀ j : ℕ,
    (∀ i < j, (fun y : ℕ => (5 * y + 2) / 3)^[i] n % 3 ≠ 0) →
    OMA.S_oeis_a087708.iter n (j + 1) =
      5 / 3 * (((fun y : ℕ => (5 * y + 2) / 3)^[j] n : ℕ) : ℚ) := by
  intro j
  induction j with
  | zero =>
    intro _
    simpa using OMA.R_oeis_a087708_R1.it1 n
  | succ j ih =>
    intro hne
    have hne_prev : ∀ i < j, (fun y : ℕ => (5 * y + 2) / 3)^[i] n % 3 ≠ 0 :=
      fun i hi => hne i (Nat.lt_succ_of_lt hi)
    have hj_ne : (fun y : ℕ => (5 * y + 2) / 3)^[j] n % 3 ≠ 0 :=
      hne j (Nat.lt_succ_self j)
    have hprev := ih hne_prev
    set y := (fun y : ℕ => (5 * y + 2) / 3)^[j] n
    set c := (5 * y + 2) / 3
    have hc_lo : 3 * c < 5 * y + 3 := by omega
    have hc_hi : 5 * y < 3 * c := by omega
    have h1 : ((c : ℤ) : ℚ) - 1 < 5 / 3 * (y : ℚ) := by
      have hq : (3 * c : ℚ) < 5 * (y : ℚ) + 3 := by exact_mod_cast hc_lo
      simp only [Int.cast_natCast]
      linarith
    have h2 : 5 / 3 * (y : ℚ) ≤ ((c : ℤ) : ℚ) := by
      have hq : 5 * (y : ℚ) < (3 * c : ℚ) := by exact_mod_cast hc_hi
      simp only [Int.cast_natCast]
      linarith
    have hnext := OMA.R_oeis_a087708_R1.it_next n (j + 1) (5 / 3 * (y : ℚ)) (c : ℤ) hprev h1 h2
    rw [Function.iterate_succ_apply', hnext, Int.cast_natCast]

lemma reach (n j : ℕ) (hn : 1 ≤ n)
    (hne : ∀ i < j, (fun y : ℕ => (5 * y + 2) / 3)^[i] n % 3 ≠ 0)
    (hz : (fun y : ℕ => (5 * y + 2) / 3)^[j] n % 3 = 0) :
    ∃ k : ℕ, (OMA.S_oeis_a087708.iter n k).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087708.iter n k := by
  obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero hz
  have hge := g_iter_ge j n
  have hit := iter_eq_of_nonzero n j hne
  rw [hc] at hit hge
  have hx : OMA.S_oeis_a087708.iter n (j + 1) = (((5 * c : ℕ) : ℤ) : ℚ) := by
    rw [hit]
    push_cast
    ring
  exact OMA.R_oeis_a087708_R1.fin_int n (j + 1) ((5 * c : ℕ) : ℤ) hx (by omega)

lemma step_lift (k : ℕ) (L : List ℕ) (n : ℕ)
    (hm : n % 3 ^ (4 + k) ∈ L)
    (hne : (fun y : ℕ => (5 * y + 2) / 3)^[4 + k] n % 3 ≠ 0) :
    n % 3 ^ (5 + k) ∈ L.flatMap (fun r => [r, r + 3 ^ (4 + k), r + 2 * 3 ^ (4 + k)].filter
      (fun x => decide ((fun y : ℕ => (5 * y + 2) / 3)^[4 + k] x % 3 ≠ 0))) := by
  rw [List.mem_flatMap]
  refine ⟨n % 3 ^ (4 + k), hm, List.mem_filter.mpr ⟨?_, ?_⟩⟩
  · have hpow : 3 ^ (5 + k) = 3 * 3 ^ (4 + k) := by
      rw [show 5 + k = (4 + k) + 1 by omega, pow_succ']
    have h1 : n = 3 ^ (4 + k) * (n / 3 ^ (4 + k)) + n % 3 ^ (4 + k) := (Nat.div_add_mod n _).symm
    have h2 : n / 3 ^ (4 + k) = 3 * (n / 3 ^ (4 + k) / 3) + n / 3 ^ (4 + k) % 3 := (Nat.div_add_mod _ 3).symm
    have hpos : 0 < 3 ^ (4 + k) := pow_pos (by decide) (4 + k)
    have hlt_r : n % 3 ^ (4 + k) < 3 ^ (4 + k) := Nat.mod_lt n hpos
    have hlt_d : n / 3 ^ (4 + k) % 3 < 3 := Nat.mod_lt _ (by decide)
    have hlt : n % 3 ^ (4 + k) + n / 3 ^ (4 + k) % 3 * 3 ^ (4 + k) < 3 ^ (5 + k) := by
      rw [hpow]
      nlinarith
    have heq : n = 3 ^ (5 + k) * (n / 3 ^ (4 + k) / 3) +
        (n % 3 ^ (4 + k) + n / 3 ^ (4 + k) % 3 * 3 ^ (4 + k)) := by
      rw [hpow]
      nlinarith [h1, h2]
    have hmod : n % 3 ^ (5 + k) = n % 3 ^ (4 + k) + n / 3 ^ (4 + k) % 3 * 3 ^ (4 + k) := by
      conv_lhs => rw [heq]
      rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt]
    rw [hmod]
    rcases show n / 3 ^ (4 + k) % 3 = 0 ∨ n / 3 ^ (4 + k) % 3 = 1 ∨ n / 3 ^ (4 + k) % 3 = 2 by omega with
      hd | hd | hd <;> simp [hd]
  · simp only [decide_eq_true_eq]
    rw [show 5 + k = (4 + k) + 1 by omega, ← iter_mod_pow (4 + k) n]
    exact hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
lemma surv_in_masks :
    (([0, 1, 2, 3, 4, 5, 6, 7, 8] : List ℕ).foldl (fun L k => L.flatMap (fun r => [r, r + 3 ^ (4 + k), r + 2 * 3 ^ (4 + k)].filter
      (fun x => decide ((fun y : ℕ => (5 * y + 2) / 3)^[4 + k] x % 3 ≠ 0))))
      ([49] : List ℕ)).all (fun r =>
      (r / 81 % 9 == 0 && (0x40004000004000000040000040005000000000000100000800000000000008000a00100a00000020000020000204000000000028020140000000000004000040828040000005000805000000a00000000001025008000000000100a00000141000000000204140200000040000000000005200000000000028040000008800000000000a08000000020000000000000300000000000001000000004140000000000044000000805000000000000128000000000000800000100a08100000000020a00000140200000000004029020000000000140000028040028000000805040800008000000000000a0100500000000000810000100000100000014020014000400000000000004000020000000000002 : ℕ).testBit (r / 729 % 2187)) ||
      (r / 81 % 9 == 1 && (0x00000000004000020000000000000200028004028000000800000800008100000000000a00805000000000000100001020a01000000140020140000028000000000040940200000000004028000005040000000008105008000001000000000000148000000000000a0100000022000000000002820000000080000000000000c000000000000040000000105000000000001100000020140000000000004a00000000000020000004028204000000000828000005008000000000100a40800000000005000000a01000a00000020141020000200000000000028040140000000000204000040000040000005008005000100000000000001000008000000000000a0002000002000000020000020002800 : ℕ).testBit (r / 729 % 2187)) ||
      (r / 81 % 9 == 4 && (0x00000140200140004000000000000040000200000000000028000800000800000008000008000a00000000000020000100000000000001000140020140000004000004000040800000000005004028000000000000800008105008000000a00100a00000140000000000204a01000000000020140000028200000000040828040000008000000000000a40000000000005008000001100000000000141000000004000000000000060000000000000200000000828000000000008800000100a00000000000025000000000000100000020141020000000004140000028040000000000805204000000000028000005008005000000100a08100001000000000000140200a0000000000102000020000020 : ℕ).testBit (r / 729 % 2187)) ||
      (r / 81 % 9 == 6 && (0x000020000204000000000028020140000000000004000040828040000005000805000000a00000000001025008000000000100a00000141000000000204140200000040000000000005200000000000028040000008800000000000a08000000020000000000000300000000000001000000004140000000000044000000805000000000000128000000000000800000100a08100000000020a00000140200000000004029020000000000140000028040028000000805040800008000000000000a01005000000000008100001000001000000140200140004000000000000040000200000000000028000800000800000008000008000a000000000000200001000000000000010001400201400000040 : ℕ).testBit (r / 729 % 2187))) = true := by
  decide +kernel

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a087708_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 n hn hr
  have c0 : (fun y : ℕ => (5 * y + 2) / 3)^[0] n % 3 ≠ 0 := by
    simp; omega
  have c1 : (fun y : ℕ => (5 * y + 2) / 3)^[1] n % 3 ≠ 0 := by
    rw [iter_mod_pow 1 n, show n % 3 ^ 2 = 4 by omega]
    decide
  have c2 : (fun y : ℕ => (5 * y + 2) / 3)^[2] n % 3 ≠ 0 := by
    rw [iter_mod_pow 2 n, show n % 3 ^ 3 = 22 by omega]
    decide
  have c3 : (fun y : ℕ => (5 * y + 2) / 3)^[3] n % 3 ≠ 0 := by
    rw [iter_mod_pow 3 n, show n % 3 ^ 4 = 49 by omega]
    decide
  by_cases c4 : (fun y : ℕ => (5 * y + 2) / 3)^[4] n % 3 = 0
  · exact reach n 4 hn (fun i hi => by interval_cases i <;> assumption) c4
  by_cases c5 : (fun y : ℕ => (5 * y + 2) / 3)^[5] n % 3 = 0
  · exact reach n 5 hn (fun i hi => by interval_cases i <;> assumption) c5
  by_cases c6 : (fun y : ℕ => (5 * y + 2) / 3)^[6] n % 3 = 0
  · exact reach n 6 hn (fun i hi => by interval_cases i <;> assumption) c6
  by_cases c7 : (fun y : ℕ => (5 * y + 2) / 3)^[7] n % 3 = 0
  · exact reach n 7 hn (fun i hi => by interval_cases i <;> assumption) c7
  by_cases c8 : (fun y : ℕ => (5 * y + 2) / 3)^[8] n % 3 = 0
  · exact reach n 8 hn (fun i hi => by interval_cases i <;> assumption) c8
  by_cases c9 : (fun y : ℕ => (5 * y + 2) / 3)^[9] n % 3 = 0
  · exact reach n 9 hn (fun i hi => by interval_cases i <;> assumption) c9
  by_cases c10 : (fun y : ℕ => (5 * y + 2) / 3)^[10] n % 3 = 0
  · exact reach n 10 hn (fun i hi => by interval_cases i <;> assumption) c10
  by_cases c11 : (fun y : ℕ => (5 * y + 2) / 3)^[11] n % 3 = 0
  · exact reach n 11 hn (fun i hi => by interval_cases i <;> assumption) c11
  by_cases c12 : (fun y : ℕ => (5 * y + 2) / 3)^[12] n % 3 = 0
  · exact reach n 12 hn (fun i hi => by interval_cases i <;> assumption) c12
  have m0 : n % 3 ^ 4 ∈ ([49] : List ℕ) := by
    simpa [show (3 ^ 4 : ℕ) = 81 by norm_num] using hr
  have m1 := step_lift 0 _ n m0 c4
  have m2 := step_lift 1 _ n m1 c5
  have m3 := step_lift 2 _ n m2 c6
  have m4 := step_lift 3 _ n m3 c7
  have m5 := step_lift 4 _ n m4 c8
  have m6 := step_lift 5 _ n m5 c9
  have m7 := step_lift 6 _ n m6 c10
  have m8 := step_lift 7 _ n m7 c11
  have m9 := step_lift 8 _ n m8 c12
  have m13 : n % 1594323 ∈ (([0, 1, 2, 3, 4, 5, 6, 7, 8] : List ℕ).foldl (fun L k => L.flatMap (fun r => [r, r + 3 ^ (4 + k), r + 2 * 3 ^ (4 + k)].filter
      (fun x => decide ((fun y : ℕ => (5 * y + 2) / 3)^[4 + k] x % 3 ≠ 0))))
      ([49] : List ℕ)) := by
    rw [show (1594323 : ℕ) = 3 ^ (5 + 8) by norm_num]
    exact m9
  have hb := List.all_eq_true.mp surv_in_masks (n % 1594323) m13
  have hd1 : (n % 1594323) / 81 % 9 = n / 81 % 9 := by omega
  have hd2 : (n % 1594323) / 729 % 2187 = n / 729 % 2187 := by omega
  rw [hd1, hd2] at hb
  rcases Bool.or_eq_true_iff.mp hb with h123 | h4b
  · rcases Bool.or_eq_true_iff.mp h123 with h12 | h3b
    · rcases Bool.or_eq_true_iff.mp h12 with h1b | h2b
      · exact h1 n hn hr (beq_iff_eq.mp (Bool.and_eq_true_iff.mp h1b).1) (Bool.and_eq_true_iff.mp h1b).2
      · exact h2 n hn hr (beq_iff_eq.mp (Bool.and_eq_true_iff.mp h2b).1) (Bool.and_eq_true_iff.mp h2b).2
    · exact h3 n hn hr (beq_iff_eq.mp (Bool.and_eq_true_iff.mp h3b).1) (Bool.and_eq_true_iff.mp h3b).2
  · exact h4 n hn hr (beq_iff_eq.mp (Bool.and_eq_true_iff.mp h4b).1) (Bool.and_eq_true_iff.mp h4b).2

end OMA.R_oeis_a087708_R1_H3_R1_H2_R1
