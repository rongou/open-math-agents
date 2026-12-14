import OMAStatements.S_oeis_a234388

/-!
The first clause fails at `n = 5962`, the counterexample reported by Jason Yuen
in OEIS A234399. For each `1 ≤ m < 5962`, take `k = 5962 - m` and certify the
compositeness of `2^k * (2^φ(m) - 1) + 1` with a proper divisor or base-2 Fermat test.
-/

namespace OMA.OeisA234388

private def factorProduct : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: fs => p ^ e * factorProduct fs

private def totientProduct : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: fs => p ^ (e - 1) * (p - 1) * totientProduct fs

private def checkFactors : List (ℕ × ℕ) → Bool
  | [] => true
  | (p, e) :: fs =>
    decide (2 ≤ p) && (p.minFac == p) && decide (0 < e) &&
      decide (p.Coprime (factorProduct fs)) && checkFactors fs

private theorem totientProduct_eq (fs : List (ℕ × ℕ)) (h : checkFactors fs = true) :
    (factorProduct fs).totient = totientProduct fs := by
  induction fs with
  | nil => exact Nat.totient_one
  | cons pe fs ih =>
    obtain ⟨p, e⟩ := pe
    have ⟨hp, he, hc, hfs⟩ :
        (2 ≤ p ∧ p.minFac = p) ∧ 0 < e ∧ p.Coprime (factorProduct fs) ∧
          checkFactors fs = true := by
      simpa only [checkFactors, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
        and_assoc] using h
    change (p ^ e * factorProduct fs).totient = _
    rw [Nat.totient_mul (hc.pow_left e), Nat.totient_prime_pow (Nat.prime_def_minFac.mpr hp) he,
      ih hfs]
    rfl

private def candidate (k t : ℕ) : ℕ := 2 ^ k * (2 ^ t - 1) + 1

/-- Process the binary digit one by squaring and doubling the residue. -/
private def sqd (N : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | i + 1, r => match 2 * (r * r) % N with
    | 0 => 0
    | s + 1 => sqd N i (s + 1)

/-- Process the binary digit zero by squaring the residue. -/
private def sq (N : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | i + 1, r => match r * r % N with
    | 0 => 0
    | s + 1 => sq N i (s + 1)

private theorem sqd_succ (N i r : ℕ) :
    sqd N (i + 1) r = sqd N i (2 * (r * r) % N) := by
  have hz : ∀ j, sqd N j 0 = 0 := by
    intro j
    cases j <;> simp [sqd]
  rw [sqd]
  cases 2 * (r * r) % N with
  | zero => exact (hz i).symm
  | succ s => rfl

private theorem sq_succ (N i r : ℕ) :
    sq N (i + 1) r = sq N i (r * r % N) := by
  have hz : ∀ j, sq N j 0 = 0 := by
    intro j
    cases j <;> simp [sq]
  rw [sq]
  cases r * r % N with
  | zero => exact (hz i).symm
  | succ s => rfl

private theorem sqd_spec (N i r : ℕ) :
    sqd N i r ≡ r ^ (2 ^ i) * 2 ^ (2 ^ i - 1) [MOD N] := by
  induction i generalizing r with
  | zero => simp [sqd, Nat.ModEq]
  | succ i ih =>
    rw [sqd_succ]
    have step := (Nat.mod_modEq (2 * (r * r)) N).pow (2 ^ i)
      |>.mul_right (2 ^ (2 ^ i - 1))
    refine (ih _).trans (step.trans ?_)
    have ha : 2 ^ i + (2 ^ i - 1) = 2 ^ (i + 1) - 1 := by
      have := pow_pos (by decide : 0 < (2 : ℕ)) i
      rw [pow_succ]
      omega
    rw [mul_pow, mul_pow, mul_right_comm, ← pow_add 2, ha, mul_comm, ← pow_add r,
      pow_succ 2, Nat.mul_two]

private theorem sq_spec (N i r : ℕ) : sq N i r ≡ r ^ (2 ^ i) [MOD N] := by
  induction i generalizing r with
  | zero => simp [sq, Nat.ModEq]
  | succ i ih =>
    rw [sq_succ]
    refine (ih _).trans (((Nat.mod_modEq (r * r) N).pow (2 ^ i)).trans ?_)
    rw [mul_pow, ← pow_add, pow_succ, Nat.mul_two]

private theorem sq_lt {N : ℕ} (hN : 0 < N) (i : ℕ) {r : ℕ} (hr : r < N) :
    sq N i r < N := by
  induction i generalizing r with
  | zero => exact hr
  | succ i ih =>
    rw [sq_succ]
    exact ih (Nat.mod_lt _ hN)

private theorem sqd_lt {N : ℕ} (hN : 0 < N) (i : ℕ) {r : ℕ} (hr : r < N) :
    sqd N i r < N := by
  induction i generalizing r with
  | zero => exact hr
  | succ i ih =>
    rw [sqd_succ]
    exact ih (Nat.mod_lt _ hN)

/-- The exponent `N - 1` has `t` ones followed by `k` zeros in binary. -/
private theorem fermatResidue_spec (N k t : ℕ) :
    sq N k (sqd N t 1) ≡ 2 ^ (2 ^ k * (2 ^ t - 1)) [MOD N] := by
  have first := sqd_spec N t 1
  simp only [one_pow, one_mul] at first
  exact (sq_spec N k _).trans
    (by simpa only [← pow_mul, mul_comm (2 ^ t - 1)] using first.pow (2 ^ k))

private abbrev FermatFails (k t : ℕ) : Prop :=
  let N := candidate k t
  (sq N k (sqd N t 1) == 1) = false

private theorem fermatFails_sound {k t : ℕ} (hN : 2 < candidate k t)
    (h : FermatFails k t) : ¬ (candidate k t).Prime := by
  intro hp
  let N := candidate k t
  change 2 < N at hN
  change N.Prime at hp
  have hc : Nat.Coprime 2 N := (hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) hN)).symm
  have hf := Nat.ModEq.pow_card_sub_one_eq_one hp hc
  have hsub : N - 1 = 2 ^ k * (2 ^ t - 1) := by simp [N, candidate]
  rw [hsub] at hf
  have hmod := (fermatResidue_spec N k t).trans hf
  change _ % N = 1 % N at hmod
  have hlt : sq N k (sqd N t 1) < N :=
    sq_lt (by omega) k (sqd_lt (by omega) t (by omega))
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : 1 < N)] at hmod
  change (sq N k (sqd N t 1) == 1) = false at h
  simp [hmod] at h

private def checkDivisor (N d : ℕ) : Bool :=
  decide (1 < d) && decide (d < N) && (N % d == 0)

private theorem checkDivisor_sound {N d : ℕ} (h : checkDivisor N d = true) : ¬ N.Prime := by
  have ⟨hd1, hdN, hdiv⟩ : 1 < d ∧ d < N ∧ N % d = 0 := by
    simpa only [checkDivisor, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] using h
  intro hp
  rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hdiv) with h1 | h2 <;> omega

/-- A row gives the prime powers of `m`, its totient, and a divisor or a zero. -/
private abbrev Row := List (ℕ × ℕ) × ℕ × ℕ

private def checkRow (m : ℕ) (row : Row) : Bool :=
  let (fs, t, d) := row
  let N := candidate (5962 - m) t
  (factorProduct fs == m) && (totientProduct fs == t) && checkFactors fs &&
    (if d = 0 then decide (2 < N) else checkDivisor N d)

private def checkBlock : ℕ → List Row → Bool
  | _, [] => true
  | m, row :: rows => checkRow m row && checkBlock (m + 1) rows

private def FermatRows : ℕ → List Row → Prop
  | _, [] => True
  | m, (_, t, d) :: rows =>
    if d = 0 then FermatFails (5962 - m) t ∧ FermatRows (m + 1) rows
    else FermatRows (m + 1) rows

private def CompositeOn (lo hi : ℕ) : Prop :=
  ∀ m, lo ≤ m → m < hi → ¬ (candidate (5962 - m) m.totient).Prime

private theorem checkBlock_sound (lo : ℕ) (rows : List Row)
    (h : checkBlock lo rows = true) (hf : FermatRows lo rows) :
    CompositeOn lo (lo + rows.length) := by
  induction rows generalizing lo with
  | nil =>
    intro m hm hm'
    simp at hm'
    omega
  | cons row rows ih =>
    obtain ⟨fs, t, d⟩ := row
    intro m hm hm'
    simp only [checkBlock, Bool.and_eq_true] at h
    simp only [List.length_cons] at hm'
    have htail : FermatRows (lo + 1) rows := by
      by_cases hd : d = 0
      · simp only [FermatRows, if_pos hd] at hf
        exact hf.2
      · simpa only [FermatRows, if_neg hd] using hf
    by_cases heq : m = lo
    · subst m
      have ⟨hmul, ht, hc, hw⟩ :
          factorProduct fs = lo ∧ totientProduct fs = t ∧ checkFactors fs = true ∧
            (if d = 0 then decide (2 < candidate (5962 - lo) t)
              else checkDivisor (candidate (5962 - lo) t) d) = true := by
        simpa only [checkRow, Bool.and_eq_true, beq_iff_eq, and_assoc] using h.1
      rw [← hmul, totientProduct_eq fs hc, ht, hmul]
      by_cases hd : d = 0
      · simp only [FermatRows, if_pos hd] at hf
        exact fermatFails_sound (of_decide_eq_true (by simpa only [if_pos hd] using hw)) hf.1
      · exact checkDivisor_sound (d := d) (by simpa only [if_neg hd] using hw)
    · exact ih (lo + 1) h.2 htail m (by omega) (by omega)

private theorem CompositeOn.append {a b c : ℕ} (hab : CompositeOn a b) (hbc : CompositeOn b c) :
    CompositeOn a c := by
  intro m ha hc
  by_cases hb : m < b
  · exact hab m ha hb
  · exact hbc m (by omega) hc


/- Each row at offset `i` gives the certificate for `m = lo + i`. -/

set_option maxRecDepth 100000 in
private def w21 : FermatFails 5941 12 := by decide +kernel

set_option maxRecDepth 100000 in
private def w36 : FermatFails 5926 12 := by decide +kernel

set_option maxRecDepth 100000 in
private def w46 : FermatFails 5916 22 := by decide +kernel

set_option maxRecDepth 100000 in
private def w72 : FermatFails 5890 24 := by decide +kernel

set_option maxRecDepth 100000 in
private def w74 : FermatFails 5888 36 := by decide +kernel

set_option maxRecDepth 100000 in
private def w76 : FermatFails 5886 36 := by decide +kernel

set_option maxRecDepth 100000 in
private def w84 : FermatFails 5878 24 := by decide +kernel

private def rows00 : List Row := [
  ([], 1, 3),
  ([(2, 1)], 1, 257),
  ([(3, 1)], 2, 5),
  ([(2, 2)], 2, 103),
  ([(5, 1)], 4, 13),
  ([(2, 1), (3, 1)], 2, 7),
  ([(7, 1)], 6, 5),
  ([(2, 3)], 4, 859),
  ([(3, 2)], 6, 19),
  ([(2, 1), (5, 1)], 4, 47),
  ([(11, 1)], 10, 5),
  ([(2, 2), (3, 1)], 4, 3391),
  ([(13, 1)], 12, 373),
  ([(2, 1), (7, 1)], 6, 827),
  ([(3, 1), (5, 1)], 8, 7),
  ([(2, 4)], 8, 19),
  ([(17, 1)], 16, 13),
  ([(2, 1), (3, 2)], 6, 127),
  ([(19, 1)], 18, 5),
  ([(2, 2), (5, 1)], 8, 769),
  ([(3, 1), (7, 1)], 12, 0),
  ([(2, 1), (11, 1)], 10, 1555817),
  ([(23, 1)], 22, 5),
  ([(2, 3), (3, 1)], 8, 7),
  ([(5, 2)], 20, 127),
  ([(2, 1), (13, 1)], 12, 3761),
  ([(3, 3)], 18, 5),
  ([(2, 2), (7, 1)], 12, 8539),
  ([(29, 1)], 28, 13),
  ([(2, 1), (3, 1), (5, 1)], 8, 7),
  ([(31, 1)], 30, 5),
  ([(2, 5)], 16, 139987),
  ([(3, 1), (11, 1)], 20, 7),
  ([(2, 1), (17, 1)], 16, 137),
  ([(5, 1), (7, 1)], 24, 11939),
  ([(2, 2), (3, 2)], 12, 0),
  ([(37, 1)], 36, 23),
  ([(2, 1), (19, 1)], 18, 11),
  ([(3, 1), (13, 1)], 24, 11),
  ([(2, 3), (5, 1)], 16, 11),
  ([(41, 1)], 40, 13),
  ([(2, 1), (3, 1), (7, 1)], 12, 229),
  ([(43, 1)], 42, 5),
  ([(2, 2), (11, 1)], 20, 19),
  ([(3, 2), (5, 1)], 24, 19),
  ([(2, 1), (23, 1)], 22, 0),
  ([(47, 1)], 46, 5),
  ([(2, 4), (3, 1)], 16, 29),
  ([(7, 2)], 42, 107069),
  ([(2, 1), (5, 2)], 20, 23),
  ([(3, 1), (17, 1)], 32, 7),
  ([(2, 2), (13, 1)], 24, 64499),
  ([(53, 1)], 52, 13),
  ([(2, 1), (3, 3)], 18, 50077),
  ([(5, 1), (11, 1)], 40, 13879),
  ([(2, 3), (7, 1)], 24, 31),
  ([(3, 1), (19, 1)], 36, 862387),
  ([(2, 1), (29, 1)], 28, 11),
  ([(59, 1)], 58, 5),
  ([(2, 2), (3, 1), (5, 1)], 16, 11),
  ([(61, 1)], 60, 234341),
  ([(2, 1), (31, 1)], 30, 2239),
  ([(3, 2), (7, 1)], 36, 107),
  ([(2, 6)], 32, 122029),
  ([(5, 1), (13, 1)], 48, 12421),
  ([(2, 1), (3, 1), (11, 1)], 20, 7),
  ([(67, 1)], 66, 5),
  ([(2, 2), (17, 1)], 32, 103),
  ([(3, 1), (23, 1)], 44, 7),
  ([(2, 1), (5, 1), (7, 1)], 24, 149),
  ([(71, 1)], 70, 5),
  ([(2, 3), (3, 2)], 24, 0),
  ([(73, 1)], 72, 78347),
  ([(2, 1), (37, 1)], 36, 0),
  ([(3, 1), (5, 2)], 40, 257),
  ([(2, 2), (19, 1)], 36, 0),
  ([(7, 1), (11, 1)], 60, 439763),
  ([(2, 1), (3, 1), (13, 1)], 24, 61),
  ([(79, 1)], 78, 5),
  ([(2, 4), (5, 1)], 32, 4261),
  ([(3, 4)], 54, 31),
  ([(2, 1), (41, 1)], 40, 173),
  ([(83, 1)], 82, 5),
  ([(2, 2), (3, 1), (7, 1)], 24, 0),
  ([(5, 1), (17, 1)], 64, 8191),
  ([(2, 1), (43, 1)], 42, 10607),
  ([(3, 1), (29, 1)], 56, 7),
  ([(2, 3), (11, 1)], 40, 16741),
  ([(89, 1)], 88, 13),
  ([(2, 1), (3, 2), (5, 1)], 24, 2957),
  ([(7, 1), (13, 1)], 72, 257),
  ([(2, 2), (23, 1)], 44, 181),
  ([(3, 1), (31, 1)], 60, 2113),
  ([(2, 1), (47, 1)], 46, 7433),
  ([(5, 1), (19, 1)], 72, 11),
  ([(2, 5), (3, 1)], 32, 7),
  ([(97, 1)], 96, 67),
  ([(2, 1), (7, 2)], 42, 40771),
  ([(3, 2), (11, 1)], 60, 17),
  ([(2, 2), (5, 2)], 40, 675739)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem block00 : CompositeOn 1 101 :=
  checkBlock_sound 1 rows00 (by decide +kernel)
    ⟨w21, w36, w46, w72, w74, w76, w84, True.intro⟩

set_option maxRecDepth 100000 in
private def w106 : FermatFails 5856 52 := by decide +kernel

set_option maxRecDepth 100000 in
private def w109 : FermatFails 5853 108 := by decide +kernel

set_option maxRecDepth 100000 in
private def w121 : FermatFails 5841 110 := by decide +kernel

set_option maxRecDepth 100000 in
private def w128 : FermatFails 5834 64 := by decide +kernel

set_option maxRecDepth 100000 in
private def w140 : FermatFails 5822 48 := by decide +kernel

set_option maxRecDepth 100000 in
private def w148 : FermatFails 5814 72 := by decide +kernel

set_option maxRecDepth 100000 in
private def w154 : FermatFails 5808 60 := by decide +kernel

set_option maxRecDepth 100000 in
private def w157 : FermatFails 5805 156 := by decide +kernel

set_option maxRecDepth 100000 in
private def w162 : FermatFails 5800 54 := by decide +kernel

set_option maxRecDepth 100000 in
private def w180 : FermatFails 5782 48 := by decide +kernel

set_option maxRecDepth 100000 in
private def w181 : FermatFails 5781 180 := by decide +kernel

set_option maxRecDepth 100000 in
private def w183 : FermatFails 5779 120 := by decide +kernel

set_option maxRecDepth 100000 in
private def w190 : FermatFails 5772 72 := by decide +kernel

set_option maxRecDepth 100000 in
private def w192 : FermatFails 5770 64 := by decide +kernel

set_option maxRecDepth 100000 in
private def w193 : FermatFails 5769 192 := by decide +kernel

set_option maxRecDepth 100000 in
private def w195 : FermatFails 5767 96 := by decide +kernel

private def rows01 : List Row := [
  ([(101, 1)], 100, 13),
  ([(2, 1), (3, 1), (17, 1)], 32, 7),
  ([(103, 1)], 102, 5),
  ([(2, 3), (13, 1)], 48, 54419),
  ([(3, 1), (5, 1), (7, 1)], 48, 17107),
  ([(2, 1), (53, 1)], 52, 0),
  ([(107, 1)], 106, 5),
  ([(2, 2), (3, 3)], 36, 373),
  ([(109, 1)], 108, 0),
  ([(2, 1), (5, 1), (11, 1)], 40, 449),
  ([(3, 1), (37, 1)], 72, 78497),
  ([(2, 4), (7, 1)], 48, 516319),
  ([(113, 1)], 112, 13),
  ([(2, 1), (3, 1), (19, 1)], 36, 23),
  ([(5, 1), (23, 1)], 88, 37),
  ([(2, 2), (29, 1)], 56, 19),
  ([(3, 2), (13, 1)], 72, 9679),
  ([(2, 1), (59, 1)], 58, 11),
  ([(7, 1), (17, 1)], 96, 373),
  ([(2, 3), (3, 1), (5, 1)], 32, 7),
  ([(11, 2)], 110, 0),
  ([(2, 1), (61, 1)], 60, 5573),
  ([(3, 1), (41, 1)], 80, 7),
  ([(2, 2), (31, 1)], 60, 83),
  ([(5, 3)], 100, 13),
  ([(2, 1), (3, 2), (7, 1)], 36, 461191),
  ([(127, 1)], 126, 5),
  ([(2, 7)], 64, 0),
  ([(3, 1), (43, 1)], 84, 11),
  ([(2, 1), (5, 1), (13, 1)], 48, 127),
  ([(131, 1)], 130, 5),
  ([(2, 2), (3, 1), (11, 1)], 40, 19),
  ([(7, 1), (19, 1)], 108, 29),
  ([(2, 1), (67, 1)], 66, 3559),
  ([(3, 3), (5, 1)], 72, 11),
  ([(2, 3), (17, 1)], 64, 31),
  ([(137, 1)], 136, 13),
  ([(2, 1), (3, 1), (23, 1)], 44, 7),
  ([(139, 1)], 138, 5),
  ([(2, 2), (5, 1), (7, 1)], 48, 0),
  ([(3, 1), (47, 1)], 92, 7),
  ([(2, 1), (71, 1)], 70, 167),
  ([(11, 1), (13, 1)], 120, 6353),
  ([(2, 4), (3, 2)], 48, 127),
  ([(5, 1), (29, 1)], 112, 11),
  ([(2, 1), (73, 1)], 72, 3637),
  ([(3, 1), (7, 2)], 84, 17),
  ([(2, 2), (37, 1)], 72, 0),
  ([(149, 1)], 148, 13),
  ([(2, 1), (3, 1), (5, 2)], 40, 19),
  ([(151, 1)], 150, 5),
  ([(2, 3), (19, 1)], 72, 23),
  ([(3, 2), (17, 1)], 96, 19),
  ([(2, 1), (7, 1), (11, 1)], 60, 0),
  ([(5, 1), (31, 1)], 120, 97),
  ([(2, 2), (3, 1), (13, 1)], 48, 19),
  ([(157, 1)], 156, 0),
  ([(2, 1), (79, 1)], 78, 11),
  ([(3, 1), (53, 1)], 104, 7),
  ([(2, 5), (5, 1)], 64, 23),
  ([(7, 1), (23, 1)], 132, 2111),
  ([(2, 1), (3, 4)], 54, 0),
  ([(163, 1)], 162, 5),
  ([(2, 2), (41, 1)], 80, 419),
  ([(3, 1), (5, 1), (11, 1)], 80, 7),
  ([(2, 1), (83, 1)], 82, 61121),
  ([(167, 1)], 166, 5),
  ([(2, 3), (3, 1), (7, 1)], 48, 11),
  ([(13, 2)], 156, 32369),
  ([(2, 1), (5, 1), (17, 1)], 64, 23497),
  ([(3, 2), (19, 1)], 108, 17),
  ([(2, 2), (43, 1)], 84, 61043),
  ([(173, 1)], 172, 13),
  ([(2, 1), (3, 1), (29, 1)], 56, 7),
  ([(5, 2), (7, 1)], 120, 23),
  ([(2, 4), (11, 1)], 80, 137),
  ([(3, 1), (59, 1)], 116, 7),
  ([(2, 1), (89, 1)], 88, 11),
  ([(179, 1)], 178, 5),
  ([(2, 2), (3, 2), (5, 1)], 48, 0),
  ([(181, 1)], 180, 0),
  ([(2, 1), (7, 1), (13, 1)], 72, 83),
  ([(3, 1), (61, 1)], 120, 0),
  ([(2, 3), (23, 1)], 88, 36629),
  ([(5, 1), (37, 1)], 144, 5501),
  ([(2, 1), (3, 1), (31, 1)], 60, 53),
  ([(11, 1), (17, 1)], 160, 37),
  ([(2, 2), (47, 1)], 92, 19),
  ([(3, 3), (7, 1)], 108, 29),
  ([(2, 1), (5, 1), (19, 1)], 72, 0),
  ([(191, 1)], 190, 5),
  ([(2, 6), (3, 1)], 64, 0),
  ([(193, 1)], 192, 0),
  ([(2, 1), (97, 1)], 96, 47),
  ([(3, 1), (5, 1), (13, 1)], 96, 0),
  ([(2, 2), (7, 2)], 84, 31),
  ([(197, 1)], 196, 13),
  ([(2, 1), (3, 2), (11, 1)], 60, 15199),
  ([(199, 1)], 198, 5),
  ([(2, 3), (5, 2)], 80, 79)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem block01 : CompositeOn 101 201 :=
  checkBlock_sound 101 rows01 (by decide +kernel)
    ⟨w106, w109, w121, w128, w140, w148, w154, w157, w162, w180, w181, w183, w190, w192, w193,
     w195, True.intro⟩

set_option maxRecDepth 100000 in
private def w201 : FermatFails 5761 132 := by decide +kernel

set_option maxRecDepth 100000 in
private def w208 : FermatFails 5754 96 := by decide +kernel

set_option maxRecDepth 100000 in
private def w226 : FermatFails 5736 112 := by decide +kernel

set_option maxRecDepth 100000 in
private def w228 : FermatFails 5734 72 := by decide +kernel

set_option maxRecDepth 100000 in
private def w231 : FermatFails 5731 120 := by decide +kernel

set_option maxRecDepth 100000 in
private def w236 : FermatFails 5726 116 := by decide +kernel

set_option maxRecDepth 100000 in
private def w247 : FermatFails 5715 216 := by decide +kernel

set_option maxRecDepth 100000 in
private def w266 : FermatFails 5696 108 := by decide +kernel

set_option maxRecDepth 100000 in
private def w276 : FermatFails 5686 88 := by decide +kernel

set_option maxRecDepth 100000 in
private def w285 : FermatFails 5677 144 := by decide +kernel

set_option maxRecDepth 100000 in
private def w286 : FermatFails 5676 120 := by decide +kernel

private def rows02 : List Row := [
  ([(3, 1), (67, 1)], 132, 0),
  ([(2, 1), (101, 1)], 100, 666437),
  ([(7, 1), (29, 1)], 168, 97),
  ([(2, 2), (3, 1), (17, 1)], 64, 23),
  ([(5, 1), (41, 1)], 160, 4937),
  ([(2, 1), (103, 1)], 102, 6367),
  ([(3, 2), (23, 1)], 132, 19),
  ([(2, 4), (13, 1)], 96, 0),
  ([(11, 1), (19, 1)], 180, 14251),
  ([(2, 1), (3, 1), (5, 1), (7, 1)], 48, 19),
  ([(211, 1)], 210, 5),
  ([(2, 2), (53, 1)], 104, 7897283),
  ([(3, 1), (71, 1)], 140, 7),
  ([(2, 1), (107, 1)], 106, 2801),
  ([(5, 1), (43, 1)], 168, 4057),
  ([(2, 3), (3, 3)], 72, 29),
  ([(7, 1), (31, 1)], 180, 5635141),
  ([(2, 1), (109, 1)], 108, 11),
  ([(3, 1), (73, 1)], 144, 11),
  ([(2, 2), (5, 1), (11, 1)], 80, 47),
  ([(13, 1), (17, 1)], 192, 1823),
  ([(2, 1), (3, 1), (37, 1)], 72, 67),
  ([(223, 1)], 222, 5),
  ([(2, 5), (7, 1)], 96, 96731),
  ([(3, 2), (5, 2)], 120, 677),
  ([(2, 1), (113, 1)], 112, 0),
  ([(227, 1)], 226, 5),
  ([(2, 2), (3, 1), (19, 1)], 72, 0),
  ([(229, 1)], 228, 47),
  ([(2, 1), (5, 1), (23, 1)], 88, 1117),
  ([(3, 1), (7, 1), (11, 1)], 120, 0),
  ([(2, 3), (29, 1)], 112, 167),
  ([(233, 1)], 232, 13),
  ([(2, 1), (3, 2), (13, 1)], 72, 307),
  ([(5, 1), (47, 1)], 184, 257),
  ([(2, 2), (59, 1)], 116, 0),
  ([(3, 1), (79, 1)], 156, 163),
  ([(2, 1), (7, 1), (17, 1)], 96, 11447),
  ([(239, 1)], 238, 5),
  ([(2, 4), (3, 1), (5, 1)], 64, 137),
  ([(241, 1)], 240, 223),
  ([(2, 1), (11, 2)], 110, 19),
  ([(3, 5)], 162, 5),
  ([(2, 2), (61, 1)], 120, 7541),
  ([(5, 1), (7, 2)], 168, 221659),
  ([(2, 1), (3, 1), (41, 1)], 80, 7),
  ([(13, 1), (19, 1)], 216, 0),
  ([(2, 3), (31, 1)], 120, 709),
  ([(3, 1), (83, 1)], 164, 7),
  ([(2, 1), (5, 3)], 100, 37),
  ([(251, 1)], 250, 5),
  ([(2, 2), (3, 2), (7, 1)], 72, 114043),
  ([(11, 1), (23, 1)], 220, 113),
  ([(2, 1), (127, 1)], 126, 523),
  ([(3, 1), (5, 1), (17, 1)], 128, 7),
  ([(2, 8)], 128, 67523),
  ([(257, 1)], 256, 13),
  ([(2, 1), (3, 1), (43, 1)], 84, 61),
  ([(7, 1), (37, 1)], 216, 83),
  ([(2, 2), (5, 1), (13, 1)], 96, 11),
  ([(3, 2), (29, 1)], 168, 19),
  ([(2, 1), (131, 1)], 130, 137),
  ([(263, 1)], 262, 5),
  ([(2, 3), (3, 1), (11, 1)], 80, 7),
  ([(5, 1), (53, 1)], 208, 27527),
  ([(2, 1), (7, 1), (19, 1)], 108, 0),
  ([(3, 1), (89, 1)], 176, 7),
  ([(2, 2), (67, 1)], 132, 2699),
  ([(269, 1)], 268, 13),
  ([(2, 1), (3, 3), (5, 1)], 72, 1367),
  ([(271, 1)], 270, 5),
  ([(2, 4), (17, 1)], 128, 29),
  ([(3, 1), (7, 1), (13, 1)], 144, 263),
  ([(2, 1), (137, 1)], 136, 199),
  ([(5, 2), (11, 1)], 200, 6299),
  ([(2, 2), (3, 1), (23, 1)], 88, 0),
  ([(277, 1)], 276, 1553),
  ([(2, 1), (139, 1)], 138, 11),
  ([(3, 2), (31, 1)], 180, 7687),
  ([(2, 3), (5, 1), (7, 1)], 96, 11),
  ([(281, 1)], 280, 13),
  ([(2, 1), (3, 1), (47, 1)], 92, 7),
  ([(283, 1)], 282, 5),
  ([(2, 2), (71, 1)], 140, 307),
  ([(3, 1), (5, 1), (19, 1)], 144, 0),
  ([(2, 1), (11, 1), (13, 1)], 120, 0),
  ([(7, 1), (41, 1)], 240, 59),
  ([(2, 5), (3, 2)], 96, 227),
  ([(17, 2)], 272, 41),
  ([(2, 1), (5, 1), (29, 1)], 112, 47),
  ([(3, 1), (97, 1)], 192, 3911),
  ([(2, 2), (73, 1)], 144, 739),
  ([(293, 1)], 292, 13),
  ([(2, 1), (3, 1), (7, 2)], 84, 827),
  ([(5, 1), (59, 1)], 232, 11),
  ([(2, 3), (37, 1)], 144, 31),
  ([(3, 3), (11, 1)], 180, 2129),
  ([(2, 1), (149, 1)], 148, 11),
  ([(13, 1), (23, 1)], 264, 11),
  ([(2, 2), (3, 1), (5, 2)], 80, 7)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem block02 : CompositeOn 201 301 :=
  checkBlock_sound 201 rows02 (by decide +kernel)
    ⟨w201, w208, w226, w228, w231, w236, w247, w266, w276, w285, w286, True.intro⟩

set_option maxRecDepth 100000 in
private def w302 : FermatFails 5660 150 := by decide +kernel

set_option maxRecDepth 100000 in
private def w313 : FermatFails 5649 312 := by decide +kernel

set_option maxRecDepth 100000 in
private def w319 : FermatFails 5643 280 := by decide +kernel

set_option maxRecDepth 100000 in
private def w323 : FermatFails 5639 288 := by decide +kernel

set_option maxRecDepth 100000 in
private def w324 : FermatFails 5638 108 := by decide +kernel

set_option maxRecDepth 100000 in
private def w327 : FermatFails 5635 216 := by decide +kernel

set_option maxRecDepth 100000 in
private def w336 : FermatFails 5626 96 := by decide +kernel

set_option maxRecDepth 100000 in
private def w349 : FermatFails 5613 348 := by decide +kernel

set_option maxRecDepth 100000 in
private def w362 : FermatFails 5600 180 := by decide +kernel

set_option maxRecDepth 100000 in
private def w388 : FermatFails 5574 192 := by decide +kernel

set_option maxRecDepth 100000 in
private def w391 : FermatFails 5571 352 := by decide +kernel

set_option maxRecDepth 100000 in
private def w392 : FermatFails 5570 168 := by decide +kernel

set_option maxRecDepth 100000 in
private def w399 : FermatFails 5563 216 := by decide +kernel

private def rows03 : List Row := [
  ([(7, 1), (43, 1)], 252, 71),
  ([(2, 1), (151, 1)], 150, 0),
  ([(3, 1), (101, 1)], 200, 7),
  ([(2, 4), (19, 1)], 144, 229),
  ([(5, 1), (61, 1)], 240, 181),
  ([(2, 1), (3, 2), (17, 1)], 96, 15937),
  ([(307, 1)], 306, 5),
  ([(2, 2), (7, 1), (11, 1)], 120, 47),
  ([(3, 1), (103, 1)], 204, 11),
  ([(2, 1), (5, 1), (31, 1)], 120, 2383),
  ([(311, 1)], 310, 5),
  ([(2, 3), (3, 1), (13, 1)], 96, 667519),
  ([(313, 1)], 312, 0),
  ([(2, 1), (157, 1)], 156, 16231),
  ([(3, 2), (5, 1), (7, 1)], 144, 1747),
  ([(2, 2), (79, 1)], 156, 2663),
  ([(317, 1)], 316, 13),
  ([(2, 1), (3, 1), (53, 1)], 104, 7),
  ([(11, 1), (29, 1)], 280, 0),
  ([(2, 6), (5, 1)], 128, 179),
  ([(3, 1), (107, 1)], 212, 7),
  ([(2, 1), (7, 1), (23, 1)], 132, 107),
  ([(17, 1), (19, 1)], 288, 0),
  ([(2, 2), (3, 4)], 108, 0),
  ([(5, 2), (13, 1)], 240, 23),
  ([(2, 1), (163, 1)], 162, 4111),
  ([(3, 1), (109, 1)], 216, 0),
  ([(2, 3), (41, 1)], 160, 23),
  ([(7, 1), (47, 1)], 276, 29),
  ([(2, 1), (3, 1), (5, 1), (11, 1)], 80, 7),
  ([(331, 1)], 330, 5),
  ([(2, 2), (83, 1)], 164, 19),
  ([(3, 2), (37, 1)], 216, 127),
  ([(2, 1), (167, 1)], 166, 593),
  ([(5, 1), (67, 1)], 264, 47),
  ([(2, 4), (3, 1), (7, 1)], 96, 0),
  ([(337, 1)], 336, 1171),
  ([(2, 1), (13, 2)], 156, 37),
  ([(3, 1), (113, 1)], 224, 7),
  ([(2, 2), (5, 1), (17, 1)], 128, 1612927),
  ([(11, 1), (31, 1)], 300, 9181),
  ([(2, 1), (3, 2), (19, 1)], 108, 347),
  ([(7, 3)], 294, 5),
  ([(2, 3), (43, 1)], 168, 37),
  ([(3, 1), (5, 1), (23, 1)], 176, 7),
  ([(2, 1), (173, 1)], 172, 1163),
  ([(347, 1)], 346, 5),
  ([(2, 2), (3, 1), (29, 1)], 112, 19),
  ([(349, 1)], 348, 0),
  ([(2, 1), (5, 2), (7, 1)], 120, 404273),
  ([(3, 3), (13, 1)], 216, 353),
  ([(2, 5), (11, 1)], 160, 79),
  ([(353, 1)], 352, 13),
  ([(2, 1), (3, 1), (59, 1)], 116, 7),
  ([(5, 1), (71, 1)], 280, 47),
  ([(2, 2), (89, 1)], 176, 6203),
  ([(3, 1), (7, 1), (17, 1)], 192, 29),
  ([(2, 1), (179, 1)], 178, 11),
  ([(359, 1)], 358, 5),
  ([(2, 3), (3, 2), (5, 1)], 96, 11),
  ([(19, 2)], 342, 127),
  ([(2, 1), (181, 1)], 180, 0),
  ([(3, 1), (11, 2)], 220, 17),
  ([(2, 2), (7, 1), (13, 1)], 144, 233),
  ([(5, 1), (73, 1)], 288, 1783),
  ([(2, 1), (3, 1), (61, 1)], 120, 409),
  ([(367, 1)], 366, 5),
  ([(2, 4), (23, 1)], 176, 29),
  ([(3, 2), (41, 1)], 240, 19),
  ([(2, 1), (5, 1), (37, 1)], 144, 1997),
  ([(7, 1), (53, 1)], 312, 7354877),
  ([(2, 2), (3, 1), (31, 1)], 120, 19),
  ([(373, 1)], 372, 478967),
  ([(2, 1), (11, 1), (17, 1)], 160, 29),
  ([(3, 1), (5, 3)], 200, 7),
  ([(2, 3), (47, 1)], 184, 31),
  ([(13, 1), (29, 1)], 336, 59),
  ([(2, 1), (3, 3), (7, 1)], 108, 11),
  ([(379, 1)], 378, 5),
  ([(2, 2), (5, 1), (19, 1)], 144, 229),
  ([(3, 1), (127, 1)], 252, 14389),
  ([(2, 1), (191, 1)], 190, 2111),
  ([(383, 1)], 382, 5),
  ([(2, 7), (3, 1)], 128, 7),
  ([(5, 1), (7, 1), (11, 1)], 240, 103),
  ([(2, 1), (193, 1)], 192, 401),
  ([(3, 2), (43, 1)], 252, 17),
  ([(2, 2), (97, 1)], 192, 0),
  ([(389, 1)], 388, 13),
  ([(2, 1), (3, 1), (5, 1), (13, 1)], 96, 11),
  ([(17, 1), (23, 1)], 352, 0),
  ([(2, 3), (7, 2)], 168, 0),
  ([(3, 1), (131, 1)], 260, 7),
  ([(2, 1), (197, 1)], 196, 83),
  ([(5, 1), (79, 1)], 312, 11),
  ([(2, 2), (3, 2), (11, 1)], 120, 29),
  ([(397, 1)], 396, 3917),
  ([(2, 1), (199, 1)], 198, 11),
  ([(3, 1), (7, 1), (19, 1)], 216, 0),
  ([(2, 4), (5, 2)], 160, 1601)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem block03 : CompositeOn 301 401 :=
  checkBlock_sound 301 rows03 (by decide +kernel)
    ⟨w302, w313, w319, w323, w324, w327, w336, w349, w362, w388, w391, w392, w399, True.intro⟩

set_option maxRecDepth 100000 in
private def w403 : FermatFails 5559 360 := by decide +kernel

set_option maxRecDepth 100000 in
private def w409 : FermatFails 5553 408 := by decide +kernel

set_option maxRecDepth 100000 in
private def w414 : FermatFails 5548 132 := by decide +kernel

set_option maxRecDepth 100000 in
private def w421 : FermatFails 5541 420 := by decide +kernel

set_option maxRecDepth 100000 in
private def w429 : FermatFails 5533 240 := by decide +kernel

set_option maxRecDepth 100000 in
private def w432 : FermatFails 5530 144 := by decide +kernel

set_option maxRecDepth 100000 in
private def w437 : FermatFails 5525 396 := by decide +kernel

set_option maxRecDepth 100000 in
private def w451 : FermatFails 5511 400 := by decide +kernel

set_option maxRecDepth 100000 in
private def w454 : FermatFails 5508 226 := by decide +kernel

set_option maxRecDepth 100000 in
private def w457 : FermatFails 5505 456 := by decide +kernel

set_option maxRecDepth 100000 in
private def w464 : FermatFails 5498 224 := by decide +kernel

set_option maxRecDepth 100000 in
private def w465 : FermatFails 5497 240 := by decide +kernel

set_option maxRecDepth 100000 in
private def w468 : FermatFails 5494 144 := by decide +kernel

set_option maxRecDepth 100000 in
private def w482 : FermatFails 5480 240 := by decide +kernel

set_option maxRecDepth 100000 in
private def w490 : FermatFails 5472 168 := by decide +kernel

set_option maxRecDepth 100000 in
private def w497 : FermatFails 5465 420 := by decide +kernel

private def rows04 : List Row := [
  ([(401, 1)], 400, 13),
  ([(2, 1), (3, 1), (67, 1)], 132, 29),
  ([(13, 1), (31, 1)], 360, 0),
  ([(2, 2), (101, 1)], 200, 19),
  ([(3, 4), (5, 1)], 216, 40823),
  ([(2, 1), (7, 1), (29, 1)], 168, 2087),
  ([(11, 1), (37, 1)], 360, 691),
  ([(2, 3), (3, 1), (17, 1)], 128, 7),
  ([(409, 1)], 408, 0),
  ([(2, 1), (5, 1), (41, 1)], 160, 127),
  ([(3, 1), (137, 1)], 272, 7),
  ([(2, 2), (103, 1)], 204, 179),
  ([(7, 1), (59, 1)], 348, 130621),
  ([(2, 1), (3, 2), (23, 1)], 132, 0),
  ([(5, 1), (83, 1)], 328, 2351),
  ([(2, 5), (13, 1)], 192, 59),
  ([(3, 1), (139, 1)], 276, 227),
  ([(2, 1), (11, 1), (19, 1)], 180, 1399),
  ([(419, 1)], 418, 5),
  ([(2, 2), (3, 1), (5, 1), (7, 1)], 96, 11),
  ([(421, 1)], 420, 0),
  ([(2, 1), (211, 1)], 210, 521),
  ([(3, 2), (47, 1)], 276, 19),
  ([(2, 3), (53, 1)], 208, 70853),
  ([(5, 2), (17, 1)], 320, 19),
  ([(2, 1), (3, 1), (71, 1)], 140, 7),
  ([(7, 1), (61, 1)], 360, 67),
  ([(2, 2), (107, 1)], 212, 3307),
  ([(3, 1), (11, 1), (13, 1)], 240, 0),
  ([(2, 1), (5, 1), (43, 1)], 168, 67),
  ([(431, 1)], 430, 5),
  ([(2, 4), (3, 3)], 144, 0),
  ([(433, 1)], 432, 23),
  ([(2, 1), (7, 1), (31, 1)], 180, 1229),
  ([(3, 1), (5, 1), (29, 1)], 224, 7),
  ([(2, 2), (109, 1)], 216, 839),
  ([(19, 1), (23, 1)], 396, 0),
  ([(2, 1), (3, 1), (73, 1)], 144, 61),
  ([(439, 1)], 438, 5),
  ([(2, 3), (5, 1), (11, 1)], 160, 167),
  ([(3, 2), (7, 2)], 252, 47),
  ([(2, 1), (13, 1), (17, 1)], 192, 37019),
  ([(443, 1)], 442, 5),
  ([(2, 2), (3, 1), (37, 1)], 144, 167),
  ([(5, 1), (89, 1)], 352, 11),
  ([(2, 1), (223, 1)], 222, 271),
  ([(3, 1), (149, 1)], 296, 7),
  ([(2, 6), (7, 1)], 192, 1151),
  ([(449, 1)], 448, 13),
  ([(2, 1), (3, 2), (5, 2)], 120, 23),
  ([(11, 1), (41, 1)], 400, 0),
  ([(2, 2), (113, 1)], 224, 83),
  ([(3, 1), (151, 1)], 300, 53),
  ([(2, 1), (227, 1)], 226, 0),
  ([(5, 1), (7, 1), (13, 1)], 288, 71),
  ([(2, 3), (3, 1), (19, 1)], 144, 31),
  ([(457, 1)], 456, 0),
  ([(2, 1), (229, 1)], 228, 11),
  ([(3, 3), (17, 1)], 288, 641),
  ([(2, 2), (5, 1), (23, 1)], 176, 11),
  ([(461, 1)], 460, 13),
  ([(2, 1), (3, 1), (7, 1), (11, 1)], 120, 19),
  ([(463, 1)], 462, 5),
  ([(2, 4), (29, 1)], 224, 0),
  ([(3, 1), (5, 1), (31, 1)], 240, 0),
  ([(2, 1), (233, 1)], 232, 919),
  ([(467, 1)], 466, 5),
  ([(2, 2), (3, 2), (13, 1)], 144, 0),
  ([(7, 1), (67, 1)], 396, 47),
  ([(2, 1), (5, 1), (47, 1)], 184, 787),
  ([(3, 1), (157, 1)], 312, 859),
  ([(2, 3), (59, 1)], 232, 217219),
  ([(11, 1), (43, 1)], 420, 73523),
  ([(2, 1), (3, 1), (79, 1)], 156, 181),
  ([(5, 2), (19, 1)], 360, 257),
  ([(2, 2), (7, 1), (17, 1)], 192, 47),
  ([(3, 2), (53, 1)], 312, 19),
  ([(2, 1), (239, 1)], 238, 11),
  ([(479, 1)], 478, 5),
  ([(2, 5), (3, 1), (5, 1)], 128, 7),
  ([(13, 1), (37, 1)], 432, 197),
  ([(2, 1), (241, 1)], 240, 0),
  ([(3, 1), (7, 1), (23, 1)], 264, 821741),
  ([(2, 2), (11, 2)], 220, 179),
  ([(5, 1), (97, 1)], 384, 199),
  ([(2, 1), (3, 5)], 162, 367),
  ([(487, 1)], 486, 5),
  ([(2, 3), (61, 1)], 240, 37),
  ([(3, 1), (163, 1)], 324, 11),
  ([(2, 1), (5, 1), (7, 2)], 168, 0),
  ([(491, 1)], 490, 5),
  ([(2, 2), (3, 1), (41, 1)], 160, 1583861),
  ([(17, 1), (29, 1)], 448, 181283),
  ([(2, 1), (13, 1), (19, 1)], 216, 127),
  ([(3, 2), (5, 1), (11, 1)], 240, 19),
  ([(2, 4), (31, 1)], 240, 29),
  ([(7, 1), (71, 1)], 420, 0),
  ([(2, 1), (3, 1), (83, 1)], 164, 7),
  ([(499, 1)], 498, 5),
  ([(2, 2), (5, 3)], 200, 131)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem block04 : CompositeOn 401 501 :=
  checkBlock_sound 401 rows04 (by decide +kernel)
    ⟨w403, w409, w414, w421, w429, w432, w437, w451, w454, w457, w464, w465, w468, w482, w490,
     w497, True.intro⟩

set_option maxRecDepth 100000 in
private def w506 : FermatFails 5456 220 := by decide +kernel

set_option maxRecDepth 100000 in
private def w511 : FermatFails 5451 432 := by decide +kernel

set_option maxRecDepth 100000 in
private def w525 : FermatFails 5437 240 := by decide +kernel

set_option maxRecDepth 100000 in
private def w532 : FermatFails 5430 216 := by decide +kernel

set_option maxRecDepth 100000 in
private def w535 : FermatFails 5427 424 := by decide +kernel

set_option maxRecDepth 100000 in
private def w541 : FermatFails 5421 540 := by decide +kernel

set_option maxRecDepth 100000 in
private def w556 : FermatFails 5406 276 := by decide +kernel

set_option maxRecDepth 100000 in
private def w560 : FermatFails 5402 192 := by decide +kernel

set_option maxRecDepth 100000 in
private def w566 : FermatFails 5396 282 := by decide +kernel

set_option maxRecDepth 100000 in
private def w572 : FermatFails 5390 240 := by decide +kernel

set_option maxRecDepth 100000 in
private def w577 : FermatFails 5385 576 := by decide +kernel

set_option maxRecDepth 100000 in
private def w580 : FermatFails 5382 224 := by decide +kernel

set_option maxRecDepth 100000 in
private def w584 : FermatFails 5378 288 := by decide +kernel

set_option maxRecDepth 100000 in
private def w586 : FermatFails 5376 292 := by decide +kernel

set_option maxRecDepth 100000 in
private def w590 : FermatFails 5372 232 := by decide +kernel

set_option maxRecDepth 100000 in
private def w596 : FermatFails 5366 296 := by decide +kernel

private def rows05 : List Row := [
  ([(3, 1), (167, 1)], 332, 7),
  ([(2, 1), (251, 1)], 250, 2063),
  ([(503, 1)], 502, 5),
  ([(2, 3), (3, 2), (7, 1)], 144, 251),
  ([(5, 1), (101, 1)], 400, 67),
  ([(2, 1), (11, 1), (23, 1)], 220, 0),
  ([(3, 1), (13, 2)], 312, 257),
  ([(2, 2), (127, 1)], 252, 1499),
  ([(509, 1)], 508, 13),
  ([(2, 1), (3, 1), (5, 1), (17, 1)], 128, 7),
  ([(7, 1), (73, 1)], 432, 0),
  ([(2, 9)], 256, 431),
  ([(3, 3), (19, 1)], 324, 67),
  ([(2, 1), (257, 1)], 256, 3348893),
  ([(5, 1), (103, 1)], 408, 1231),
  ([(2, 2), (3, 1), (43, 1)], 168, 15887),
  ([(11, 1), (47, 1)], 460, 157),
  ([(2, 1), (7, 1), (37, 1)], 216, 1291),
  ([(3, 1), (173, 1)], 344, 7),
  ([(2, 3), (5, 1), (13, 1)], 192, 269),
  ([(521, 1)], 520, 13),
  ([(2, 1), (3, 2), (29, 1)], 168, 1723),
  ([(523, 1)], 522, 5),
  ([(2, 2), (131, 1)], 260, 47),
  ([(3, 1), (5, 2), (7, 1)], 240, 0),
  ([(2, 1), (263, 1)], 262, 10193),
  ([(17, 1), (31, 1)], 480, 353),
  ([(2, 4), (3, 1), (11, 1)], 160, 52267),
  ([(23, 2)], 506, 503),
  ([(2, 1), (5, 1), (53, 1)], 208, 67),
  ([(3, 2), (59, 1)], 348, 17),
  ([(2, 2), (7, 1), (19, 1)], 216, 0),
  ([(13, 1), (41, 1)], 480, 337039),
  ([(2, 1), (3, 1), (89, 1)], 176, 7),
  ([(5, 1), (107, 1)], 424, 0),
  ([(2, 3), (67, 1)], 264, 31),
  ([(3, 1), (179, 1)], 356, 7),
  ([(2, 1), (269, 1)], 268, 11),
  ([(7, 2), (11, 1)], 420, 17),
  ([(2, 2), (3, 3), (5, 1)], 144, 2689),
  ([(541, 1)], 540, 0),
  ([(2, 1), (271, 1)], 270, 107),
  ([(3, 1), (181, 1)], 360, 22277),
  ([(2, 5), (17, 1)], 256, 141497),
  ([(5, 1), (109, 1)], 432, 11),
  ([(2, 1), (3, 1), (7, 1), (13, 1)], 144, 31),
  ([(547, 1)], 546, 5),
  ([(2, 2), (137, 1)], 272, 19),
  ([(3, 2), (61, 1)], 360, 107),
  ([(2, 1), (5, 2), (11, 1)], 200, 71),
  ([(19, 1), (29, 1)], 504, 31),
  ([(2, 3), (3, 1), (23, 1)], 176, 7),
  ([(7, 1), (79, 1)], 468, 61),
  ([(2, 1), (277, 1)], 276, 709),
  ([(3, 1), (5, 1), (37, 1)], 288, 3727),
  ([(2, 2), (139, 1)], 276, 0),
  ([(557, 1)], 556, 13),
  ([(2, 1), (3, 2), (31, 1)], 180, 5417),
  ([(13, 1), (43, 1)], 504, 11),
  ([(2, 4), (5, 1), (7, 1)], 192, 0),
  ([(3, 1), (11, 1), (17, 1)], 320, 7),
  ([(2, 1), (281, 1)], 280, 47),
  ([(563, 1)], 562, 5),
  ([(2, 2), (3, 1), (47, 1)], 184, 19),
  ([(5, 1), (113, 1)], 448, 47),
  ([(2, 1), (283, 1)], 282, 0),
  ([(3, 4), (7, 1)], 324, 2767771),
  ([(2, 3), (71, 1)], 280, 2459),
  ([(569, 1)], 568, 13),
  ([(2, 1), (3, 1), (5, 1), (19, 1)], 144, 131),
  ([(571, 1)], 570, 5),
  ([(2, 2), (11, 1), (13, 1)], 240, 0),
  ([(3, 1), (191, 1)], 380, 7),
  ([(2, 1), (7, 1), (41, 1)], 240, 223),
  ([(5, 2), (23, 1)], 440, 223),
  ([(2, 6), (3, 2)], 192, 13537),
  ([(577, 1)], 576, 0),
  ([(2, 1), (17, 2)], 272, 127),
  ([(3, 1), (193, 1)], 384, 11),
  ([(2, 2), (5, 1), (29, 1)], 224, 0),
  ([(7, 1), (83, 1)], 492, 271),
  ([(2, 1), (3, 1), (97, 1)], 192, 5355257),
  ([(11, 1), (53, 1)], 520, 37),
  ([(2, 3), (73, 1)], 288, 0),
  ([(3, 2), (5, 1), (13, 1)], 288, 18617),
  ([(2, 1), (293, 1)], 292, 0),
  ([(587, 1)], 586, 5),
  ([(2, 2), (3, 1), (7, 2)], 168, 11),
  ([(19, 1), (31, 1)], 540, 2957),
  ([(2, 1), (5, 1), (59, 1)], 232, 0),
  ([(3, 1), (197, 1)], 392, 7),
  ([(2, 4), (37, 1)], 288, 29),
  ([(593, 1)], 592, 13),
  ([(2, 1), (3, 3), (11, 1)], 180, 211),
  ([(5, 1), (7, 1), (17, 1)], 384, 83),
  ([(2, 2), (149, 1)], 296, 0),
  ([(3, 1), (199, 1)], 396, 1128287),
  ([(2, 1), (13, 1), (23, 1)], 264, 191),
  ([(599, 1)], 598, 5),
  ([(2, 3), (3, 1), (5, 2)], 160, 61)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem block05 : CompositeOn 501 601 :=
  checkBlock_sound 501 rows05 (by decide +kernel)
    ⟨w506, w511, w525, w532, w535, w541, w556, w560, w566, w572, w577, w580, w584, w586, w590,
     w596, True.intro⟩

set_option maxRecDepth 100000 in
private def w605 : FermatFails 5357 440 := by decide +kernel

set_option maxRecDepth 100000 in
private def w611 : FermatFails 5351 552 := by decide +kernel

set_option maxRecDepth 100000 in
private def w616 : FermatFails 5346 240 := by decide +kernel

set_option maxRecDepth 100000 in
private def w626 : FermatFails 5336 312 := by decide +kernel

set_option maxRecDepth 100000 in
private def w627 : FermatFails 5335 360 := by decide +kernel

set_option maxRecDepth 100000 in
private def w630 : FermatFails 5332 144 := by decide +kernel

set_option maxRecDepth 100000 in
private def w633 : FermatFails 5329 420 := by decide +kernel

set_option maxRecDepth 100000 in
private def w657 : FermatFails 5305 432 := by decide +kernel

set_option maxRecDepth 100000 in
private def w666 : FermatFails 5296 216 := by decide +kernel

set_option maxRecDepth 100000 in
private def w676 : FermatFails 5286 312 := by decide +kernel

set_option maxRecDepth 100000 in
private def w688 : FermatFails 5274 336 := by decide +kernel

private def rows06 : List Row := [
  ([(601, 1)], 600, 53),
  ([(2, 1), (7, 1), (43, 1)], 252, 47),
  ([(3, 2), (67, 1)], 396, 17),
  ([(2, 2), (151, 1)], 300, 3449),
  ([(5, 1), (11, 2)], 440, 0),
  ([(2, 1), (3, 1), (101, 1)], 200, 7),
  ([(607, 1)], 606, 5),
  ([(2, 5), (19, 1)], 288, 11),
  ([(3, 1), (7, 1), (29, 1)], 336, 59),
  ([(2, 1), (5, 1), (61, 1)], 240, 751),
  ([(13, 1), (47, 1)], 552, 0),
  ([(2, 2), (3, 2), (17, 1)], 192, 389),
  ([(613, 1)], 612, 200227),
  ([(2, 1), (307, 1)], 306, 1091),
  ([(3, 1), (5, 1), (41, 1)], 320, 7),
  ([(2, 3), (7, 1), (11, 1)], 240, 0),
  ([(617, 1)], 616, 13),
  ([(2, 1), (3, 1), (103, 1)], 204, 59),
  ([(619, 1)], 618, 5),
  ([(2, 2), (5, 1), (31, 1)], 240, 883),
  ([(3, 3), (23, 1)], 396, 1867),
  ([(2, 1), (311, 1)], 310, 379),
  ([(7, 1), (89, 1)], 528, 163),
  ([(2, 4), (3, 1), (13, 1)], 192, 19),
  ([(5, 4)], 500, 53),
  ([(2, 1), (313, 1)], 312, 0),
  ([(3, 1), (11, 1), (19, 1)], 360, 0),
  ([(2, 2), (157, 1)], 312, 431),
  ([(17, 1), (37, 1)], 576, 8629),
  ([(2, 1), (3, 2), (5, 1), (7, 1)], 144, 0),
  ([(631, 1)], 630, 5),
  ([(2, 3), (79, 1)], 312, 37),
  ([(3, 1), (211, 1)], 420, 0),
  ([(2, 1), (317, 1)], 316, 12569),
  ([(5, 1), (127, 1)], 504, 97),
  ([(2, 2), (3, 1), (53, 1)], 208, 106867),
  ([(7, 2), (13, 1)], 504, 1842523),
  ([(2, 1), (11, 1), (29, 1)], 280, 139),
  ([(3, 2), (71, 1)], 420, 19),
  ([(2, 7), (5, 1)], 256, 11),
  ([(641, 1)], 640, 13),
  ([(2, 1), (3, 1), (107, 1)], 212, 7),
  ([(643, 1)], 642, 5),
  ([(2, 2), (7, 1), (23, 1)], 264, 53),
  ([(3, 1), (5, 1), (43, 1)], 336, 2031593),
  ([(2, 1), (17, 1), (19, 1)], 288, 137),
  ([(647, 1)], 646, 5),
  ([(2, 3), (3, 4)], 216, 127),
  ([(11, 1), (59, 1)], 580, 167),
  ([(2, 1), (5, 2), (13, 1)], 240, 229),
  ([(3, 1), (7, 1), (31, 1)], 360, 257),
  ([(2, 2), (163, 1)], 324, 1531),
  ([(653, 1)], 652, 13),
  ([(2, 1), (3, 1), (109, 1)], 216, 29),
  ([(5, 1), (131, 1)], 520, 37),
  ([(2, 4), (41, 1)], 320, 4049),
  ([(3, 2), (73, 1)], 432, 0),
  ([(2, 1), (7, 1), (47, 1)], 276, 83),
  ([(659, 1)], 658, 5),
  ([(2, 2), (3, 1), (5, 1), (11, 1)], 160, 61),
  ([(661, 1)], 660, 1699),
  ([(2, 1), (331, 1)], 330, 173),
  ([(3, 1), (13, 1), (17, 1)], 384, 271),
  ([(2, 3), (83, 1)], 328, 269),
  ([(5, 1), (7, 1), (19, 1)], 432, 11),
  ([(2, 1), (3, 2), (37, 1)], 216, 0),
  ([(23, 1), (29, 1)], 616, 257),
  ([(2, 2), (167, 1)], 332, 1205669),
  ([(3, 1), (223, 1)], 444, 11),
  ([(2, 1), (5, 1), (67, 1)], 264, 599),
  ([(11, 1), (61, 1)], 600, 271),
  ([(2, 5), (3, 1), (7, 1)], 192, 16069),
  ([(673, 1)], 672, 3876787),
  ([(2, 1), (337, 1)], 336, 55819),
  ([(3, 3), (5, 2)], 360, 227),
  ([(2, 2), (13, 2)], 312, 0),
  ([(677, 1)], 676, 13),
  ([(2, 1), (3, 1), (113, 1)], 224, 7),
  ([(7, 1), (97, 1)], 576, 1181),
  ([(2, 3), (5, 1), (17, 1)], 256, 11),
  ([(3, 1), (227, 1)], 452, 7),
  ([(2, 1), (11, 1), (31, 1)], 300, 29),
  ([(683, 1)], 682, 5),
  ([(2, 2), (3, 2), (19, 1)], 216, 61),
  ([(5, 1), (137, 1)], 544, 347),
  ([(2, 1), (7, 3)], 294, 31),
  ([(3, 1), (229, 1)], 456, 4861),
  ([(2, 4), (43, 1)], 336, 0),
  ([(13, 1), (53, 1)], 624, 11),
  ([(2, 1), (3, 1), (5, 1), (23, 1)], 176, 7),
  ([(691, 1)], 690, 5),
  ([(2, 2), (173, 1)], 344, 19),
  ([(3, 2), (7, 1), (11, 1)], 360, 29),
  ([(2, 1), (347, 1)], 346, 8263),
  ([(5, 1), (139, 1)], 552, 11),
  ([(2, 3), (3, 1), (29, 1)], 224, 7),
  ([(17, 1), (41, 1)], 640, 293),
  ([(2, 1), (349, 1)], 348, 11),
  ([(3, 1), (233, 1)], 464, 7),
  ([(2, 2), (5, 2), (7, 1)], 240, 439)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem block06 : CompositeOn 601 701 :=
  checkBlock_sound 601 rows06 (by decide +kernel)
    ⟨w605, w611, w616, w626, w627, w630, w633, w657, w666, w676, w688, True.intro⟩

set_option maxRecDepth 100000 in
private def w702 : FermatFails 5260 216 := by decide +kernel

set_option maxRecDepth 100000 in
private def w706 : FermatFails 5256 352 := by decide +kernel

set_option maxRecDepth 100000 in
private def w707 : FermatFails 5255 600 := by decide +kernel

set_option maxRecDepth 100000 in
private def w708 : FermatFails 5254 232 := by decide +kernel

set_option maxRecDepth 100000 in
private def w710 : FermatFails 5252 280 := by decide +kernel

set_option maxRecDepth 100000 in
private def w713 : FermatFails 5249 660 := by decide +kernel

set_option maxRecDepth 100000 in
private def w716 : FermatFails 5246 356 := by decide +kernel

set_option maxRecDepth 100000 in
private def w720 : FermatFails 5242 192 := by decide +kernel

set_option maxRecDepth 100000 in
private def w722 : FermatFails 5240 342 := by decide +kernel

set_option maxRecDepth 100000 in
private def w742 : FermatFails 5220 312 := by decide +kernel

set_option maxRecDepth 100000 in
private def w754 : FermatFails 5208 336 := by decide +kernel

set_option maxRecDepth 100000 in
private def w756 : FermatFails 5206 216 := by decide +kernel

set_option maxRecDepth 100000 in
private def w767 : FermatFails 5195 696 := by decide +kernel

set_option maxRecDepth 100000 in
private def w770 : FermatFails 5192 240 := by decide +kernel

set_option maxRecDepth 100000 in
private def w783 : FermatFails 5179 504 := by decide +kernel

set_option maxRecDepth 100000 in
private def w792 : FermatFails 5170 240 := by decide +kernel

set_option maxRecDepth 100000 in
private def w796 : FermatFails 5166 396 := by decide +kernel

set_option maxRecDepth 100000 in
private def w798 : FermatFails 5164 216 := by decide +kernel

private def rows07 : List Row := [
  ([(701, 1)], 700, 13),
  ([(2, 1), (3, 3), (13, 1)], 216, 0),
  ([(19, 1), (37, 1)], 648, 23),
  ([(2, 6), (11, 1)], 320, 394453),
  ([(3, 1), (5, 1), (47, 1)], 368, 7),
  ([(2, 1), (353, 1)], 352, 0),
  ([(7, 1), (101, 1)], 600, 0),
  ([(2, 2), (3, 1), (59, 1)], 232, 0),
  ([(709, 1)], 708, 467),
  ([(2, 1), (5, 1), (71, 1)], 280, 0),
  ([(3, 2), (79, 1)], 468, 59),
  ([(2, 3), (89, 1)], 352, 4943),
  ([(23, 1), (31, 1)], 660, 0),
  ([(2, 1), (3, 1), (7, 1), (17, 1)], 192, 19),
  ([(5, 1), (11, 1), (13, 1)], 480, 641),
  ([(2, 2), (179, 1)], 356, 0),
  ([(3, 1), (239, 1)], 476, 7),
  ([(2, 1), (359, 1)], 358, 11),
  ([(719, 1)], 718, 5),
  ([(2, 4), (3, 2), (5, 1)], 192, 0),
  ([(7, 1), (103, 1)], 612, 29),
  ([(2, 1), (19, 2)], 342, 0),
  ([(3, 1), (241, 1)], 480, 163),
  ([(2, 2), (181, 1)], 360, 3461),
  ([(5, 2), (29, 1)], 560, 23),
  ([(2, 1), (3, 1), (11, 2)], 220, 19),
  ([(727, 1)], 726, 5),
  ([(2, 3), (7, 1), (13, 1)], 288, 11),
  ([(3, 6)], 486, 1195723),
  ([(2, 1), (5, 1), (73, 1)], 288, 163),
  ([(17, 1), (43, 1)], 672, 79),
  ([(2, 2), (3, 1), (61, 1)], 240, 23),
  ([(733, 1)], 732, 558167),
  ([(2, 1), (367, 1)], 366, 764947),
  ([(3, 1), (5, 1), (7, 2)], 336, 23),
  ([(2, 5), (23, 1)], 352, 139),
  ([(11, 1), (67, 1)], 660, 136327),
  ([(2, 1), (3, 2), (41, 1)], 240, 1997),
  ([(739, 1)], 738, 5),
  ([(2, 2), (5, 1), (37, 1)], 288, 293),
  ([(3, 1), (13, 1), (19, 1)], 432, 23),
  ([(2, 1), (7, 1), (53, 1)], 312, 0),
  ([(743, 1)], 742, 5),
  ([(2, 3), (3, 1), (31, 1)], 240, 377527),
  ([(5, 1), (149, 1)], 592, 11),
  ([(2, 1), (373, 1)], 372, 47),
  ([(3, 2), (83, 1)], 492, 17),
  ([(2, 2), (11, 1), (17, 1)], 320, 1895713),
  ([(7, 1), (107, 1)], 636, 419),
  ([(2, 1), (3, 1), (5, 3)], 200, 7),
  ([(751, 1)], 750, 5),
  ([(2, 4), (47, 1)], 368, 229),
  ([(3, 1), (251, 1)], 500, 7),
  ([(2, 1), (13, 1), (29, 1)], 336, 0),
  ([(5, 1), (151, 1)], 600, 1112273),
  ([(2, 2), (3, 3), (7, 1)], 216, 0),
  ([(757, 1)], 756, 53),
  ([(2, 1), (379, 1)], 378, 11),
  ([(3, 1), (11, 1), (23, 1)], 440, 7),
  ([(2, 3), (5, 1), (19, 1)], 288, 29),
  ([(761, 1)], 760, 13),
  ([(2, 1), (3, 1), (127, 1)], 252, 1303),
  ([(7, 1), (109, 1)], 648, 257),
  ([(2, 2), (191, 1)], 380, 19),
  ([(3, 2), (5, 1), (17, 1)], 384, 19),
  ([(2, 1), (383, 1)], 382, 64187),
  ([(13, 1), (59, 1)], 696, 0),
  ([(2, 8), (3, 1)], 256, 4691),
  ([(769, 1)], 768, 5083061),
  ([(2, 1), (5, 1), (7, 1), (11, 1)], 240, 0),
  ([(3, 1), (257, 1)], 512, 7),
  ([(2, 2), (193, 1)], 384, 27733),
  ([(773, 1)], 772, 13),
  ([(2, 1), (3, 2), (43, 1)], 252, 463),
  ([(5, 2), (31, 1)], 600, 2003),
  ([(2, 3), (97, 1)], 384, 31),
  ([(3, 1), (7, 1), (37, 1)], 432, 26017),
  ([(2, 1), (389, 1)], 388, 11),
  ([(19, 1), (41, 1)], 720, 193),
  ([(2, 2), (3, 1), (5, 1), (13, 1)], 192, 467),
  ([(11, 1), (71, 1)], 700, 2467),
  ([(2, 1), (17, 1), (23, 1)], 352, 19417),
  ([(3, 3), (29, 1)], 504, 0),
  ([(2, 4), (7, 2)], 336, 137),
  ([(5, 1), (157, 1)], 624, 1373),
  ([(2, 1), (3, 1), (131, 1)], 260, 7),
  ([(787, 1)], 786, 5),
  ([(2, 2), (197, 1)], 392, 769),
  ([(3, 1), (263, 1)], 524, 7),
  ([(2, 1), (5, 1), (79, 1)], 312, 5231),
  ([(7, 1), (113, 1)], 672, 47),
  ([(2, 3), (3, 2), (11, 1)], 240, 0),
  ([(13, 1), (61, 1)], 720, 563),
  ([(2, 1), (397, 1)], 396, 20479),
  ([(3, 1), (5, 1), (53, 1)], 416, 7),
  ([(2, 2), (199, 1)], 396, 0),
  ([(797, 1)], 796, 13),
  ([(2, 1), (3, 1), (7, 1), (19, 1)], 216, 0),
  ([(17, 1), (47, 1)], 736, 37),
  ([(2, 5), (5, 2)], 320, 7444729)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem block07 : CompositeOn 701 801 :=
  checkBlock_sound 701 rows07 (by decide +kernel)
    ⟨w702, w706, w707, w708, w710, w713, w716, w720, w722, w742, w754, w756, w767, w770, w783,
     w792, w796, w798, True.intro⟩

set_option maxRecDepth 100000 in
private def w814 : FermatFails 5148 360 := by decide +kernel

set_option maxRecDepth 100000 in
private def w824 : FermatFails 5138 408 := by decide +kernel

set_option maxRecDepth 100000 in
private def w826 : FermatFails 5136 348 := by decide +kernel

set_option maxRecDepth 100000 in
private def w828 : FermatFails 5134 264 := by decide +kernel

set_option maxRecDepth 100000 in
private def w831 : FermatFails 5131 552 := by decide +kernel

set_option maxRecDepth 100000 in
private def w832 : FermatFails 5130 384 := by decide +kernel

set_option maxRecDepth 100000 in
private def w834 : FermatFails 5128 276 := by decide +kernel

set_option maxRecDepth 100000 in
private def w841 : FermatFails 5121 812 := by decide +kernel

set_option maxRecDepth 100000 in
private def w844 : FermatFails 5118 420 := by decide +kernel

set_option maxRecDepth 100000 in
private def w853 : FermatFails 5109 852 := by decide +kernel

set_option maxRecDepth 100000 in
private def w862 : FermatFails 5100 430 := by decide +kernel

set_option maxRecDepth 100000 in
private def w864 : FermatFails 5098 288 := by decide +kernel

set_option maxRecDepth 100000 in
private def w868 : FermatFails 5094 360 := by decide +kernel

set_option maxRecDepth 100000 in
private def w872 : FermatFails 5090 432 := by decide +kernel

set_option maxRecDepth 100000 in
private def w874 : FermatFails 5088 396 := by decide +kernel

set_option maxRecDepth 100000 in
private def w877 : FermatFails 5085 876 := by decide +kernel

set_option maxRecDepth 100000 in
private def w899 : FermatFails 5063 840 := by decide +kernel

private def rows08 : List Row := [
  ([(3, 2), (89, 1)], 528, 19),
  ([(2, 1), (401, 1)], 400, 354479),
  ([(11, 1), (73, 1)], 720, 751),
  ([(2, 2), (3, 1), (67, 1)], 264, 19),
  ([(5, 1), (7, 1), (23, 1)], 528, 29),
  ([(2, 1), (13, 1), (31, 1)], 360, 30911),
  ([(3, 1), (269, 1)], 536, 7),
  ([(2, 3), (101, 1)], 400, 269),
  ([(809, 1)], 808, 13),
  ([(2, 1), (3, 4), (5, 1)], 216, 11),
  ([(811, 1)], 810, 5),
  ([(2, 2), (7, 1), (29, 1)], 336, 23),
  ([(3, 1), (271, 1)], 540, 521),
  ([(2, 1), (11, 1), (37, 1)], 360, 0),
  ([(5, 1), (163, 1)], 648, 47),
  ([(2, 4), (3, 1), (17, 1)], 256, 19),
  ([(19, 1), (43, 1)], 756, 11069),
  ([(2, 1), (409, 1)], 408, 11),
  ([(3, 2), (7, 1), (13, 1)], 432, 851761),
  ([(2, 2), (5, 1), (41, 1)], 320, 274751),
  ([(821, 1)], 820, 13),
  ([(2, 1), (3, 1), (137, 1)], 272, 7),
  ([(823, 1)], 822, 5),
  ([(2, 3), (103, 1)], 408, 0),
  ([(3, 1), (5, 2), (11, 1)], 400, 1091),
  ([(2, 1), (7, 1), (59, 1)], 348, 0),
  ([(827, 1)], 826, 5),
  ([(2, 2), (3, 2), (23, 1)], 264, 0),
  ([(829, 1)], 828, 23),
  ([(2, 1), (5, 1), (83, 1)], 328, 127),
  ([(3, 1), (277, 1)], 552, 0),
  ([(2, 6), (13, 1)], 384, 0),
  ([(7, 2), (17, 1)], 672, 53161),
  ([(2, 1), (3, 1), (139, 1)], 276, 0),
  ([(5, 1), (167, 1)], 664, 37),
  ([(2, 2), (11, 1), (19, 1)], 360, 239),
  ([(3, 3), (31, 1)], 540, 647),
  ([(2, 1), (419, 1)], 418, 11),
  ([(839, 1)], 838, 5),
  ([(2, 3), (3, 1), (5, 1), (7, 1)], 192, 19),
  ([(29, 2)], 812, 0),
  ([(2, 1), (421, 1)], 420, 521),
  ([(3, 1), (281, 1)], 560, 7),
  ([(2, 2), (211, 1)], 420, 0),
  ([(5, 1), (13, 2)], 624, 812807),
  ([(2, 1), (3, 2), (47, 1)], 276, 307),
  ([(7, 1), (11, 2)], 660, 3709),
  ([(2, 4), (53, 1)], 416, 269),
  ([(3, 1), (283, 1)], 564, 11),
  ([(2, 1), (5, 2), (17, 1)], 320, 47),
  ([(23, 1), (37, 1)], 792, 1759),
  ([(2, 2), (3, 1), (71, 1)], 280, 2861),
  ([(853, 1)], 852, 0),
  ([(2, 1), (7, 1), (61, 1)], 360, 6701),
  ([(3, 2), (5, 1), (19, 1)], 432, 11),
  ([(2, 3), (107, 1)], 424, 23),
  ([(857, 1)], 856, 13),
  ([(2, 1), (3, 1), (11, 1), (13, 1)], 240, 523),
  ([(859, 1)], 858, 5),
  ([(2, 2), (5, 1), (43, 1)], 336, 11),
  ([(3, 1), (7, 1), (41, 1)], 480, 199),
  ([(2, 1), (431, 1)], 430, 0),
  ([(863, 1)], 862, 5),
  ([(2, 5), (3, 3)], 288, 0),
  ([(5, 1), (173, 1)], 688, 8191),
  ([(2, 1), (433, 1)], 432, 139123),
  ([(3, 1), (17, 2)], 544, 6257),
  ([(2, 2), (7, 1), (31, 1)], 360, 0),
  ([(11, 1), (79, 1)], 780, 113),
  ([(2, 1), (3, 1), (5, 1), (29, 1)], 224, 7),
  ([(13, 1), (67, 1)], 792, 131),
  ([(2, 3), (109, 1)], 432, 0),
  ([(3, 2), (97, 1)], 576, 911),
  ([(2, 1), (19, 1), (23, 1)], 396, 0),
  ([(5, 3), (7, 1)], 600, 97),
  ([(2, 2), (3, 1), (73, 1)], 288, 431),
  ([(877, 1)], 876, 0),
  ([(2, 1), (439, 1)], 438, 11),
  ([(3, 1), (293, 1)], 584, 7),
  ([(2, 4), (5, 1), (11, 1)], 320, 3944131),
  ([(881, 1)], 880, 13),
  ([(2, 1), (3, 2), (7, 2)], 252, 163),
  ([(883, 1)], 882, 5),
  ([(2, 2), (13, 1), (17, 1)], 384, 37),
  ([(3, 1), (5, 1), (59, 1)], 464, 7),
  ([(2, 1), (443, 1)], 442, 83),
  ([(887, 1)], 886, 5),
  ([(2, 3), (3, 1), (37, 1)], 288, 11),
  ([(7, 1), (127, 1)], 756, 67),
  ([(2, 1), (5, 1), (89, 1)], 352, 7177),
  ([(3, 4), (11, 1)], 540, 17),
  ([(2, 2), (223, 1)], 444, 47),
  ([(19, 1), (47, 1)], 828, 967),
  ([(2, 1), (3, 1), (149, 1)], 296, 7),
  ([(5, 1), (179, 1)], 712, 11),
  ([(2, 7), (7, 1)], 384, 31),
  ([(3, 1), (13, 1), (23, 1)], 528, 113),
  ([(2, 1), (449, 1)], 448, 11),
  ([(29, 1), (31, 1)], 840, 0),
  ([(2, 2), (3, 2), (5, 2)], 240, 33613)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem block08 : CompositeOn 801 901 :=
  checkBlock_sound 801 rows08 (by decide +kernel)
    ⟨w814, w824, w826, w828, w831, w832, w834, w841, w844, w853, w862, w864, w868, w872, w874,
     w877, w899, True.intro⟩

set_option maxRecDepth 100000 in
private def w914 : FermatFails 5048 456 := by decide +kernel

set_option maxRecDepth 100000 in
private def w922 : FermatFails 5040 460 := by decide +kernel

set_option maxRecDepth 100000 in
private def w924 : FermatFails 5038 240 := by decide +kernel

set_option maxRecDepth 100000 in
private def w938 : FermatFails 5024 396 := by decide +kernel

set_option maxRecDepth 100000 in
private def w952 : FermatFails 5010 384 := by decide +kernel

set_option maxRecDepth 100000 in
private def w959 : FermatFails 5003 816 := by decide +kernel

set_option maxRecDepth 100000 in
private def w964 : FermatFails 4998 480 := by decide +kernel

set_option maxRecDepth 100000 in
private def w968 : FermatFails 4994 440 := by decide +kernel

set_option maxRecDepth 100000 in
private def w969 : FermatFails 4993 576 := by decide +kernel

set_option maxRecDepth 100000 in
private def w974 : FermatFails 4988 486 := by decide +kernel

set_option maxRecDepth 100000 in
private def w981 : FermatFails 4981 648 := by decide +kernel

set_option maxRecDepth 100000 in
private def w982 : FermatFails 4980 490 := by decide +kernel

set_option maxRecDepth 100000 in
private def w988 : FermatFails 4974 432 := by decide +kernel

set_option maxRecDepth 100000 in
private def w990 : FermatFails 4972 240 := by decide +kernel

set_option maxRecDepth 100000 in
private def w992 : FermatFails 4970 480 := by decide +kernel

private def rows09 : List Row := [
  ([(17, 1), (53, 1)], 832, 1433),
  ([(2, 1), (11, 1), (41, 1)], 400, 743),
  ([(3, 1), (7, 1), (43, 1)], 504, 661),
  ([(2, 3), (113, 1)], 448, 67),
  ([(5, 1), (181, 1)], 720, 509),
  ([(2, 1), (3, 1), (151, 1)], 300, 23),
  ([(907, 1)], 906, 5),
  ([(2, 2), (227, 1)], 452, 19),
  ([(3, 2), (101, 1)], 600, 19),
  ([(2, 1), (5, 1), (7, 1), (13, 1)], 288, 71),
  ([(911, 1)], 910, 5),
  ([(2, 4), (3, 1), (19, 1)], 288, 131071),
  ([(11, 1), (83, 1)], 820, 811),
  ([(2, 1), (457, 1)], 456, 0),
  ([(3, 1), (5, 1), (61, 1)], 480, 113),
  ([(2, 2), (229, 1)], 456, 3391),
  ([(7, 1), (131, 1)], 780, 29),
  ([(2, 1), (3, 3), (17, 1)], 288, 11),
  ([(919, 1)], 918, 5),
  ([(2, 3), (5, 1), (23, 1)], 352, 9547),
  ([(3, 1), (307, 1)], 612, 53),
  ([(2, 1), (461, 1)], 460, 0),
  ([(13, 1), (71, 1)], 840, 97),
  ([(2, 2), (3, 1), (7, 1), (11, 1)], 240, 0),
  ([(5, 2), (37, 1)], 720, 3347),
  ([(2, 1), (463, 1)], 462, 593),
  ([(3, 2), (103, 1)], 612, 367),
  ([(2, 5), (29, 1)], 448, 11),
  ([(929, 1)], 928, 13),
  ([(2, 1), (3, 1), (5, 1), (31, 1)], 240, 23),
  ([(7, 2), (19, 1)], 756, 17),
  ([(2, 2), (233, 1)], 464, 373),
  ([(3, 1), (311, 1)], 620, 7),
  ([(2, 1), (467, 1)], 466, 1993),
  ([(5, 1), (11, 1), (17, 1)], 640, 19),
  ([(2, 3), (3, 2), (13, 1)], 288, 107),
  ([(937, 1)], 936, 10831),
  ([(2, 1), (7, 1), (67, 1)], 396, 0),
  ([(3, 1), (313, 1)], 624, 11),
  ([(2, 2), (5, 1), (47, 1)], 368, 643),
  ([(941, 1)], 940, 13),
  ([(2, 1), (3, 1), (157, 1)], 312, 367),
  ([(23, 1), (41, 1)], 880, 37),
  ([(2, 4), (59, 1)], 464, 29),
  ([(3, 3), (5, 1), (7, 1)], 432, 11),
  ([(2, 1), (11, 1), (43, 1)], 420, 1360687),
  ([(947, 1)], 946, 5),
  ([(2, 2), (3, 1), (79, 1)], 312, 439),
  ([(13, 1), (73, 1)], 864, 11),
  ([(2, 1), (5, 2), (19, 1)], 360, 1279),
  ([(3, 1), (317, 1)], 632, 7),
  ([(2, 3), (7, 1), (17, 1)], 384, 0),
  ([(953, 1)], 952, 13),
  ([(2, 1), (3, 2), (53, 1)], 312, 3729877),
  ([(5, 1), (191, 1)], 760, 101),
  ([(2, 2), (239, 1)], 476, 3343),
  ([(3, 1), (11, 1), (29, 1)], 560, 7),
  ([(2, 1), (479, 1)], 478, 11),
  ([(7, 1), (137, 1)], 816, 0),
  ([(2, 6), (3, 1), (5, 1)], 256, 11),
  ([(31, 2)], 930, 14747),
  ([(2, 1), (13, 1), (37, 1)], 432, 3671),
  ([(3, 2), (107, 1)], 636, 17),
  ([(2, 2), (241, 1)], 480, 0),
  ([(5, 1), (193, 1)], 768, 173),
  ([(2, 1), (3, 1), (7, 1), (23, 1)], 264, 19),
  ([(967, 1)], 966, 5),
  ([(2, 3), (11, 2)], 440, 0),
  ([(3, 1), (17, 1), (19, 1)], 576, 0),
  ([(2, 1), (5, 1), (97, 1)], 384, 127),
  ([(971, 1)], 970, 5),
  ([(2, 2), (3, 5)], 324, 29),
  ([(7, 1), (139, 1)], 828, 61),
  ([(2, 1), (487, 1)], 486, 0),
  ([(3, 1), (5, 2), (13, 1)], 480, 37181),
  ([(2, 4), (61, 1)], 480, 346169),
  ([(977, 1)], 976, 13),
  ([(2, 1), (3, 1), (163, 1)], 324, 61),
  ([(11, 1), (89, 1)], 880, 37),
  ([(2, 2), (5, 1), (7, 2)], 336, 11),
  ([(3, 2), (109, 1)], 648, 0),
  ([(2, 1), (491, 1)], 490, 0),
  ([(983, 1)], 982, 5),
  ([(2, 3), (3, 1), (41, 1)], 320, 7),
  ([(5, 1), (197, 1)], 784, 5997647),
  ([(2, 1), (17, 1), (29, 1)], 448, 107),
  ([(3, 1), (7, 1), (47, 1)], 552, 257),
  ([(2, 2), (13, 1), (19, 1)], 432, 0),
  ([(23, 1), (43, 1)], 924, 11),
  ([(2, 1), (3, 2), (5, 1), (11, 1)], 240, 0),
  ([(991, 1)], 990, 5),
  ([(2, 5), (31, 1)], 480, 0),
  ([(3, 1), (331, 1)], 660, 311),
  ([(2, 1), (7, 1), (71, 1)], 420, 607),
  ([(5, 1), (199, 1)], 792, 11),
  ([(2, 2), (3, 1), (83, 1)], 328, 19),
  ([(997, 1)], 996, 233),
  ([(2, 1), (499, 1)], 498, 11),
  ([(3, 3), (37, 1)], 648, 47),
  ([(2, 3), (5, 3)], 400, 311)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem block09 : CompositeOn 901 1001 :=
  checkBlock_sound 901 rows09 (by decide +kernel)
    ⟨w914, w922, w924, w938, w952, w959, w964, w968, w969, w974, w981, w982, w988, w990, w992,
     True.intro⟩

set_option maxRecDepth 100000 in
private def w1001 : FermatFails 4961 720 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1004 : FermatFails 4958 500 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1011 : FermatFails 4951 672 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1022 : FermatFails 4940 432 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1028 : FermatFails 4934 512 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1043 : FermatFails 4919 888 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1050 : FermatFails 4912 240 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1054 : FermatFails 4908 480 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1058 : FermatFails 4904 506 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1062 : FermatFails 4900 348 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1066 : FermatFails 4896 480 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1068 : FermatFails 4894 352 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1071 : FermatFails 4891 576 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1073 : FermatFails 4889 1008 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1092 : FermatFails 4870 288 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1094 : FermatFails 4868 546 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1095 : FermatFails 4867 576 := by decide +kernel

private def rows10 : List Row := [
  ([(7, 1), (11, 1), (13, 1)], 720, 0),
  ([(2, 1), (3, 1), (167, 1)], 332, 7),
  ([(17, 1), (59, 1)], 928, 71),
  ([(2, 2), (251, 1)], 500, 0),
  ([(3, 1), (5, 1), (67, 1)], 528, 59),
  ([(2, 1), (503, 1)], 502, 173),
  ([(19, 1), (53, 1)], 936, 1487),
  ([(2, 4), (3, 2), (7, 1)], 288, 11),
  ([(1009, 1)], 1008, 163),
  ([(2, 1), (5, 1), (101, 1)], 400, 73477),
  ([(3, 1), (337, 1)], 672, 0),
  ([(2, 2), (11, 1), (23, 1)], 440, 127),
  ([(1013, 1)], 1012, 13),
  ([(2, 1), (3, 1), (13, 2)], 312, 173),
  ([(5, 1), (7, 1), (29, 1)], 672, 11),
  ([(2, 3), (127, 1)], 504, 31),
  ([(3, 2), (113, 1)], 672, 19),
  ([(2, 1), (509, 1)], 508, 11),
  ([(1019, 1)], 1018, 5),
  ([(2, 2), (3, 1), (5, 1), (17, 1)], 256, 11),
  ([(1021, 1)], 1020, 67),
  ([(2, 1), (7, 1), (73, 1)], 432, 0),
  ([(3, 1), (11, 1), (31, 1)], 600, 71),
  ([(2, 10)], 512, 19),
  ([(5, 2), (41, 1)], 800, 13217),
  ([(2, 1), (3, 3), (19, 1)], 324, 31),
  ([(13, 1), (79, 1)], 936, 24247),
  ([(2, 2), (257, 1)], 512, 0),
  ([(3, 1), (7, 3)], 588, 181),
  ([(2, 1), (5, 1), (103, 1)], 408, 83),
  ([(1031, 1)], 1030, 5),
  ([(2, 3), (3, 1), (43, 1)], 336, 23),
  ([(1033, 1)], 1032, 28111),
  ([(2, 1), (11, 1), (47, 1)], 460, 2311),
  ([(3, 2), (5, 1), (23, 1)], 528, 19),
  ([(2, 2), (7, 1), (37, 1)], 432, 191),
  ([(17, 1), (61, 1)], 960, 102317),
  ([(2, 1), (3, 1), (173, 1)], 344, 7),
  ([(1039, 1)], 1038, 5),
  ([(2, 4), (5, 1), (13, 1)], 384, 127),
  ([(3, 1), (347, 1)], 692, 7),
  ([(2, 1), (521, 1)], 520, 9619),
  ([(7, 1), (149, 1)], 888, 0),
  ([(2, 2), (3, 2), (29, 1)], 336, 61),
  ([(5, 1), (11, 1), (19, 1)], 720, 25409),
  ([(2, 1), (523, 1)], 522, 4813),
  ([(3, 1), (349, 1)], 696, 1327),
  ([(2, 3), (131, 1)], 520, 4969),
  ([(1049, 1)], 1048, 13),
  ([(2, 1), (3, 1), (5, 2), (7, 1)], 240, 0),
  ([(1051, 1)], 1050, 5),
  ([(2, 2), (263, 1)], 524, 19),
  ([(3, 4), (13, 1)], 648, 14543),
  ([(2, 1), (17, 1), (31, 1)], 480, 0),
  ([(5, 1), (211, 1)], 840, 181),
  ([(2, 5), (3, 1), (11, 1)], 320, 7),
  ([(7, 1), (151, 1)], 900, 1619),
  ([(2, 1), (23, 2)], 506, 0),
  ([(3, 1), (353, 1)], 704, 7),
  ([(2, 2), (5, 1), (53, 1)], 416, 11),
  ([(1061, 1)], 1060, 13),
  ([(2, 1), (3, 2), (59, 1)], 348, 0),
  ([(1063, 1)], 1062, 5),
  ([(2, 3), (7, 1), (19, 1)], 432, 505459),
  ([(3, 1), (5, 1), (71, 1)], 560, 7),
  ([(2, 1), (13, 1), (41, 1)], 480, 0),
  ([(11, 1), (97, 1)], 960, 53),
  ([(2, 2), (3, 1), (89, 1)], 352, 0),
  ([(1069, 1)], 1068, 53),
  ([(2, 1), (5, 1), (107, 1)], 424, 53),
  ([(3, 2), (7, 1), (17, 1)], 576, 0),
  ([(2, 4), (67, 1)], 528, 137),
  ([(29, 1), (37, 1)], 1008, 0),
  ([(2, 1), (3, 1), (179, 1)], 356, 7),
  ([(5, 2), (43, 1)], 840, 293),
  ([(2, 2), (269, 1)], 536, 47),
  ([(3, 1), (359, 1)], 716, 7),
  ([(2, 1), (7, 2), (11, 1)], 420, 433),
  ([(13, 1), (83, 1)], 984, 11),
  ([(2, 3), (3, 3), (5, 1)], 288, 59),
  ([(23, 1), (47, 1)], 1012, 13477),
  ([(2, 1), (541, 1)], 540, 593),
  ([(3, 1), (19, 2)], 684, 17),
  ([(2, 2), (271, 1)], 540, 106373),
  ([(5, 1), (7, 1), (31, 1)], 720, 11369),
  ([(2, 1), (3, 1), (181, 1)], 360, 3851),
  ([(1087, 1)], 1086, 5),
  ([(2, 6), (17, 1)], 512, 53),
  ([(3, 2), (11, 2)], 660, 1319389),
  ([(2, 1), (5, 1), (109, 1)], 432, 67),
  ([(1091, 1)], 1090, 5),
  ([(2, 2), (3, 1), (7, 1), (13, 1)], 288, 0),
  ([(1093, 1)], 1092, 23),
  ([(2, 1), (547, 1)], 546, 0),
  ([(3, 1), (5, 1), (73, 1)], 576, 0),
  ([(2, 3), (137, 1)], 544, 31),
  ([(1097, 1)], 1096, 13),
  ([(2, 1), (3, 2), (61, 1)], 360, 20887),
  ([(7, 1), (157, 1)], 936, 59),
  ([(2, 2), (5, 2), (11, 1)], 400, 233)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem block10 : CompositeOn 1001 1101 :=
  checkBlock_sound 1001 rows10 (by decide +kernel)
    ⟨w1001, w1004, w1011, w1022, w1028, w1043, w1050, w1054, w1058, w1062, w1066, w1068, w1071,
     w1073, w1092, w1094, w1095, True.intro⟩

set_option maxRecDepth 100000 in
private def w1104 : FermatFails 4858 352 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1105 : FermatFails 4857 768 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1111 : FermatFails 4851 1000 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1113 : FermatFails 4849 624 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1117 : FermatFails 4845 1116 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1137 : FermatFails 4825 756 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1140 : FermatFails 4822 288 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1143 : FermatFails 4819 756 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1159 : FermatFails 4803 1080 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1160 : FermatFails 4802 448 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1166 : FermatFails 4796 520 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1175 : FermatFails 4787 920 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1180 : FermatFails 4782 464 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1185 : FermatFails 4777 624 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1190 : FermatFails 4772 384 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1199 : FermatFails 4763 1080 := by decide +kernel

private def rows11 : List Row := [
  ([(3, 1), (367, 1)], 732, 571),
  ([(2, 1), (19, 1), (29, 1)], 504, 11047),
  ([(1103, 1)], 1102, 5),
  ([(2, 4), (3, 1), (23, 1)], 352, 0),
  ([(5, 1), (13, 1), (17, 1)], 768, 0),
  ([(2, 1), (7, 1), (79, 1)], 468, 149),
  ([(3, 3), (41, 1)], 720, 67),
  ([(2, 2), (277, 1)], 552, 83),
  ([(1109, 1)], 1108, 13),
  ([(2, 1), (3, 1), (5, 1), (37, 1)], 288, 42821),
  ([(11, 1), (101, 1)], 1000, 0),
  ([(2, 3), (139, 1)], 552, 1231),
  ([(3, 1), (7, 1), (53, 1)], 624, 0),
  ([(2, 1), (557, 1)], 556, 47),
  ([(5, 1), (223, 1)], 888, 83),
  ([(2, 2), (3, 2), (31, 1)], 360, 419),
  ([(1117, 1)], 1116, 0),
  ([(2, 1), (13, 1), (43, 1)], 504, 389),
  ([(3, 1), (373, 1)], 744, 11),
  ([(2, 5), (5, 1), (7, 1)], 384, 677),
  ([(19, 1), (59, 1)], 1044, 23),
  ([(2, 1), (3, 1), (11, 1), (17, 1)], 320, 7),
  ([(1123, 1)], 1122, 5),
  ([(2, 2), (281, 1)], 560, 19),
  ([(3, 2), (5, 3)], 600, 19),
  ([(2, 1), (563, 1)], 562, 311),
  ([(7, 2), (23, 1)], 924, 17099),
  ([(2, 3), (3, 1), (47, 1)], 368, 7),
  ([(1129, 1)], 1128, 59),
  ([(2, 1), (5, 1), (113, 1)], 448, 821),
  ([(3, 1), (13, 1), (29, 1)], 672, 5939),
  ([(2, 2), (283, 1)], 564, 1873),
  ([(11, 1), (103, 1)], 1020, 83),
  ([(2, 1), (3, 4), (7, 1)], 324, 4003),
  ([(5, 1), (227, 1)], 904, 647441),
  ([(2, 4), (71, 1)], 560, 2351),
  ([(3, 1), (379, 1)], 756, 0),
  ([(2, 1), (569, 1)], 568, 11),
  ([(17, 1), (67, 1)], 1056, 29573),
  ([(2, 2), (3, 1), (5, 1), (19, 1)], 288, 0),
  ([(7, 1), (163, 1)], 972, 1873),
  ([(2, 1), (571, 1)], 570, 163),
  ([(3, 2), (127, 1)], 756, 0),
  ([(2, 3), (11, 1), (13, 1)], 480, 197),
  ([(5, 1), (229, 1)], 912, 11),
  ([(2, 1), (3, 1), (191, 1)], 380, 7),
  ([(31, 1), (37, 1)], 1080, 257),
  ([(2, 2), (7, 1), (41, 1)], 480, 26879),
  ([(3, 1), (383, 1)], 764, 7),
  ([(2, 1), (5, 2), (23, 1)], 440, 19),
  ([(1151, 1)], 1150, 5),
  ([(2, 7), (3, 2)], 384, 127),
  ([(1153, 1)], 1152, 67),
  ([(2, 1), (577, 1)], 576, 1361),
  ([(3, 1), (5, 1), (7, 1), (11, 1)], 480, 9811),
  ([(2, 2), (17, 2)], 544, 31),
  ([(13, 1), (89, 1)], 1056, 8429),
  ([(2, 1), (3, 1), (193, 1)], 384, 29),
  ([(19, 1), (61, 1)], 1080, 0),
  ([(2, 3), (5, 1), (29, 1)], 448, 0),
  ([(3, 3), (43, 1)], 756, 538823),
  ([(2, 1), (7, 1), (83, 1)], 492, 11807),
  ([(1163, 1)], 1162, 5),
  ([(2, 2), (3, 1), (97, 1)], 384, 44537),
  ([(5, 1), (233, 1)], 928, 67),
  ([(2, 1), (11, 1), (53, 1)], 520, 0),
  ([(3, 1), (389, 1)], 776, 7),
  ([(2, 4), (73, 1)], 576, 29),
  ([(7, 1), (167, 1)], 996, 335641),
  ([(2, 1), (3, 2), (5, 1), (13, 1)], 288, 197),
  ([(1171, 1)], 1170, 5),
  ([(2, 2), (293, 1)], 584, 181),
  ([(3, 1), (17, 1), (23, 1)], 704, 7),
  ([(2, 1), (587, 1)], 586, 1291),
  ([(5, 2), (47, 1)], 920, 0),
  ([(2, 3), (3, 1), (7, 2)], 336, 281),
  ([(11, 1), (107, 1)], 1060, 113),
  ([(2, 1), (19, 1), (31, 1)], 540, 39113),
  ([(3, 2), (131, 1)], 780, 17),
  ([(2, 2), (5, 1), (59, 1)], 464, 0),
  ([(1181, 1)], 1180, 13),
  ([(2, 1), (3, 1), (197, 1)], 392, 7),
  ([(7, 1), (13, 2)], 936, 2351),
  ([(2, 5), (37, 1)], 576, 67),
  ([(3, 1), (5, 1), (79, 1)], 624, 0),
  ([(2, 1), (593, 1)], 592, 401),
  ([(1187, 1)], 1186, 5),
  ([(2, 2), (3, 3), (11, 1)], 360, 863),
  ([(29, 1), (41, 1)], 1120, 997),
  ([(2, 1), (5, 1), (7, 1), (17, 1)], 384, 0),
  ([(3, 1), (397, 1)], 792, 1123),
  ([(2, 3), (149, 1)], 592, 6640393),
  ([(1193, 1)], 1192, 13),
  ([(2, 1), (3, 1), (199, 1)], 396, 207199),
  ([(5, 1), (239, 1)], 952, 11),
  ([(2, 2), (13, 1), (23, 1)], 528, 29789),
  ([(3, 2), (7, 1), (19, 1)], 648, 219277),
  ([(2, 1), (599, 1)], 598, 11),
  ([(11, 1), (109, 1)], 1080, 0),
  ([(2, 4), (3, 1), (5, 2)], 320, 7)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem block11 : CompositeOn 1101 1201 :=
  checkBlock_sound 1101 rows11 (by decide +kernel)
    ⟨w1104, w1105, w1111, w1113, w1117, w1137, w1140, w1143, w1159, w1160, w1166, w1175, w1180,
     w1185, w1190, w1199, True.intro⟩

set_option maxRecDepth 100000 in
private def w1201 : FermatFails 4761 1200 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1206 : FermatFails 4756 396 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1209 : FermatFails 4753 720 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1213 : FermatFails 4749 1212 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1228 : FermatFails 4734 612 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1234 : FermatFails 4728 616 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1235 : FermatFails 4727 864 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1237 : FermatFails 4725 1236 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1239 : FermatFails 4723 696 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1240 : FermatFails 4722 480 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1242 : FermatFails 4720 396 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1248 : FermatFails 4714 384 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1252 : FermatFails 4710 624 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1253 : FermatFails 4709 1068 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1275 : FermatFails 4687 640 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1280 : FermatFails 4682 512 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1284 : FermatFails 4678 424 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1285 : FermatFails 4677 1024 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1297 : FermatFails 4665 1296 := by decide +kernel

private def rows12 : List Row := [
  ([(1201, 1)], 1200, 0),
  ([(2, 1), (601, 1)], 600, 2377),
  ([(3, 1), (401, 1)], 800, 7),
  ([(2, 2), (7, 1), (43, 1)], 504, 1237),
  ([(5, 1), (241, 1)], 960, 181),
  ([(2, 1), (3, 2), (67, 1)], 396, 0),
  ([(17, 1), (71, 1)], 1120, 8081),
  ([(2, 3), (151, 1)], 600, 23),
  ([(3, 1), (13, 1), (31, 1)], 720, 0),
  ([(2, 1), (5, 1), (11, 2)], 440, 463),
  ([(7, 1), (173, 1)], 1032, 97),
  ([(2, 2), (3, 1), (101, 1)], 400, 19),
  ([(1213, 1)], 1212, 0),
  ([(2, 1), (607, 1)], 606, 83),
  ([(3, 5), (5, 1)], 648, 29),
  ([(2, 6), (19, 1)], 576, 53),
  ([(1217, 1)], 1216, 13),
  ([(2, 1), (3, 1), (7, 1), (29, 1)], 336, 19),
  ([(23, 1), (53, 1)], 1144, 11),
  ([(2, 2), (5, 1), (61, 1)], 480, 173),
  ([(3, 1), (11, 1), (37, 1)], 720, 71),
  ([(2, 1), (13, 1), (47, 1)], 552, 127),
  ([(1223, 1)], 1222, 5),
  ([(2, 3), (3, 2), (17, 1)], 384, 9649),
  ([(5, 2), (7, 2)], 840, 317),
  ([(2, 1), (613, 1)], 612, 2629591),
  ([(3, 1), (409, 1)], 816, 15107),
  ([(2, 2), (307, 1)], 612, 0),
  ([(1229, 1)], 1228, 13),
  ([(2, 1), (3, 1), (5, 1), (41, 1)], 320, 7),
  ([(1231, 1)], 1230, 5),
  ([(2, 4), (7, 1), (11, 1)], 480, 79),
  ([(3, 2), (137, 1)], 816, 19),
  ([(2, 1), (617, 1)], 616, 0),
  ([(5, 1), (13, 1), (19, 1)], 864, 0),
  ([(2, 2), (3, 1), (103, 1)], 408, 19),
  ([(1237, 1)], 1236, 0),
  ([(2, 1), (619, 1)], 618, 11),
  ([(3, 1), (7, 1), (59, 1)], 696, 0),
  ([(2, 3), (5, 1), (31, 1)], 480, 0),
  ([(17, 1), (73, 1)], 1152, 34583),
  ([(2, 1), (3, 3), (23, 1)], 396, 0),
  ([(11, 1), (113, 1)], 1120, 1547947),
  ([(2, 2), (311, 1)], 620, 719),
  ([(3, 1), (5, 1), (83, 1)], 656, 7),
  ([(2, 1), (7, 1), (89, 1)], 528, 47),
  ([(29, 1), (43, 1)], 1176, 79),
  ([(2, 5), (3, 1), (13, 1)], 384, 0),
  ([(1249, 1)], 1248, 3637793),
  ([(2, 1), (5, 4)], 500, 61),
  ([(3, 2), (139, 1)], 828, 17),
  ([(2, 2), (313, 1)], 624, 0),
  ([(7, 1), (179, 1)], 1068, 0),
  ([(2, 1), (3, 1), (11, 1), (19, 1)], 360, 923371),
  ([(5, 1), (251, 1)], 1000, 47),
  ([(2, 3), (157, 1)], 624, 31),
  ([(3, 1), (419, 1)], 836, 7),
  ([(2, 1), (17, 1), (37, 1)], 576, 59),
  ([(1259, 1)], 1258, 5),
  ([(2, 2), (3, 2), (5, 1), (7, 1)], 288, 71),
  ([(13, 1), (97, 1)], 1152, 1409),
  ([(2, 1), (631, 1)], 630, 11261),
  ([(3, 1), (421, 1)], 840, 233),
  ([(2, 4), (79, 1)], 624, 29),
  ([(5, 1), (11, 1), (23, 1)], 880, 13),
  ([(2, 1), (3, 1), (211, 1)], 420, 5779),
  ([(7, 1), (181, 1)], 1080, 62131),
  ([(2, 2), (317, 1)], 632, 19),
  ([(3, 3), (47, 1)], 828, 23),
  ([(2, 1), (5, 1), (127, 1)], 504, 71),
  ([(31, 1), (41, 1)], 1200, 613),
  ([(2, 3), (3, 1), (53, 1)], 416, 7),
  ([(19, 1), (67, 1)], 1188, 61),
  ([(2, 1), (7, 2), (13, 1)], 504, 137),
  ([(3, 1), (5, 2), (17, 1)], 640, 0),
  ([(2, 2), (11, 1), (29, 1)], 560, 64303),
  ([(1277, 1)], 1276, 13),
  ([(2, 1), (3, 2), (71, 1)], 420, 2557),
  ([(1279, 1)], 1278, 5),
  ([(2, 8), (5, 1)], 512, 0),
  ([(3, 1), (7, 1), (61, 1)], 720, 2113),
  ([(2, 1), (641, 1)], 640, 19333),
  ([(1283, 1)], 1282, 5),
  ([(2, 2), (3, 1), (107, 1)], 424, 0),
  ([(5, 1), (257, 1)], 1024, 0),
  ([(2, 1), (643, 1)], 642, 877),
  ([(3, 2), (11, 1), (13, 1)], 720, 96167),
  ([(2, 3), (7, 1), (23, 1)], 528, 11),
  ([(1289, 1)], 1288, 13),
  ([(2, 1), (3, 1), (5, 1), (43, 1)], 336, 11),
  ([(1291, 1)], 1290, 5),
  ([(2, 2), (17, 1), (19, 1)], 576, 15451),
  ([(3, 1), (431, 1)], 860, 7),
  ([(2, 1), (647, 1)], 646, 2879),
  ([(5, 1), (7, 1), (37, 1)], 864, 181),
  ([(2, 4), (3, 4)], 432, 1439),
  ([(1297, 1)], 1296, 0),
  ([(2, 1), (11, 1), (59, 1)], 580, 29),
  ([(3, 1), (433, 1)], 864, 11),
  ([(2, 2), (5, 2), (13, 1)], 480, 7335971)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem block12 : CompositeOn 1201 1301 :=
  checkBlock_sound 1201 rows12 (by decide +kernel)
    ⟨w1201, w1206, w1209, w1213, w1228, w1234, w1235, w1237, w1239, w1240, w1242, w1248, w1252,
     w1253, w1275, w1280, w1284, w1285, w1297, True.intro⟩

set_option maxRecDepth 100000 in
private def w1308 : FermatFails 4654 432 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1309 : FermatFails 4653 960 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1312 : FermatFails 4650 640 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1313 : FermatFails 4649 1200 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1314 : FermatFails 4648 432 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1315 : FermatFails 4647 1048 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1324 : FermatFails 4638 660 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1328 : FermatFails 4634 656 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1330 : FermatFails 4632 432 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1340 : FermatFails 4622 528 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1350 : FermatFails 4612 360 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1360 : FermatFails 4602 512 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1366 : FermatFails 4596 682 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1371 : FermatFails 4591 912 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1374 : FermatFails 4588 456 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1379 : FermatFails 4583 1176 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1391 : FermatFails 4571 1272 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1392 : FermatFails 4570 448 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1395 : FermatFails 4567 720 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1396 : FermatFails 4566 696 := by decide +kernel

private def rows13 : List Row := [
  ([(1301, 1)], 1300, 13),
  ([(2, 1), (3, 1), (7, 1), (31, 1)], 360, 8788387),
  ([(1303, 1)], 1302, 5),
  ([(2, 3), (163, 1)], 648, 421),
  ([(3, 2), (5, 1), (29, 1)], 672, 11),
  ([(2, 1), (653, 1)], 652, 2141),
  ([(1307, 1)], 1306, 5),
  ([(2, 2), (3, 1), (109, 1)], 432, 0),
  ([(7, 1), (11, 1), (17, 1)], 960, 0),
  ([(2, 1), (5, 1), (131, 1)], 520, 643),
  ([(3, 1), (19, 1), (23, 1)], 792, 62533),
  ([(2, 5), (41, 1)], 640, 0),
  ([(13, 1), (101, 1)], 1200, 0),
  ([(2, 1), (3, 2), (73, 1)], 432, 0),
  ([(5, 1), (263, 1)], 1048, 0),
  ([(2, 2), (7, 1), (47, 1)], 552, 401),
  ([(3, 1), (439, 1)], 876, 1223),
  ([(2, 1), (659, 1)], 658, 11),
  ([(1319, 1)], 1318, 5),
  ([(2, 3), (3, 1), (5, 1), (11, 1)], 320, 7),
  ([(1321, 1)], 1320, 3499),
  ([(2, 1), (661, 1)], 660, 3027407),
  ([(3, 3), (7, 2)], 756, 17),
  ([(2, 2), (331, 1)], 660, 0),
  ([(5, 2), (53, 1)], 1040, 19),
  ([(2, 1), (3, 1), (13, 1), (17, 1)], 384, 29),
  ([(1327, 1)], 1326, 5),
  ([(2, 4), (83, 1)], 656, 0),
  ([(3, 1), (443, 1)], 884, 7),
  ([(2, 1), (5, 1), (7, 1), (19, 1)], 432, 0),
  ([(11, 3)], 1210, 5),
  ([(2, 2), (3, 2), (37, 1)], 432, 6637),
  ([(31, 1), (43, 1)], 1260, 8191),
  ([(2, 1), (23, 1), (29, 1)], 616, 79),
  ([(3, 1), (5, 1), (89, 1)], 704, 7),
  ([(2, 3), (167, 1)], 664, 31),
  ([(7, 1), (191, 1)], 1140, 1409),
  ([(2, 1), (3, 1), (223, 1)], 444, 61),
  ([(13, 1), (103, 1)], 1224, 11),
  ([(2, 2), (5, 1), (67, 1)], 528, 0),
  ([(3, 2), (149, 1)], 888, 19),
  ([(2, 1), (11, 1), (61, 1)], 600, 79),
  ([(17, 1), (79, 1)], 1248, 937),
  ([(2, 6), (3, 1), (7, 1)], 384, 265987),
  ([(5, 1), (269, 1)], 1072, 11),
  ([(2, 1), (673, 1)], 672, 269),
  ([(3, 1), (449, 1)], 896, 7),
  ([(2, 2), (337, 1)], 672, 29303),
  ([(19, 1), (71, 1)], 1260, 79),
  ([(2, 1), (3, 3), (5, 2)], 360, 0),
  ([(7, 1), (193, 1)], 1152, 67),
  ([(2, 3), (13, 2)], 624, 139),
  ([(3, 1), (11, 1), (41, 1)], 800, 7),
  ([(2, 1), (677, 1)], 676, 857),
  ([(5, 1), (271, 1)], 1080, 97),
  ([(2, 2), (3, 1), (113, 1)], 448, 167),
  ([(23, 1), (59, 1)], 1276, 3719),
  ([(2, 1), (7, 1), (97, 1)], 576, 2789),
  ([(3, 2), (151, 1)], 900, 23),
  ([(2, 4), (5, 1), (17, 1)], 512, 0),
  ([(1361, 1)], 1360, 13),
  ([(2, 1), (3, 1), (227, 1)], 452, 7),
  ([(29, 1), (47, 1)], 1288, 4720231),
  ([(2, 2), (11, 1), (31, 1)], 600, 298651),
  ([(3, 1), (5, 1), (7, 1), (13, 1)], 576, 22691),
  ([(2, 1), (683, 1)], 682, 0),
  ([(1367, 1)], 1366, 5),
  ([(2, 3), (3, 2), (19, 1)], 432, 23),
  ([(37, 2)], 1332, 41),
  ([(2, 1), (5, 1), (137, 1)], 544, 293),
  ([(3, 1), (457, 1)], 912, 0),
  ([(2, 2), (7, 3)], 588, 877609),
  ([(1373, 1)], 1372, 13),
  ([(2, 1), (3, 1), (229, 1)], 456, 0),
  ([(5, 3), (11, 1)], 1000, 53),
  ([(2, 5), (43, 1)], 672, 5557037),
  ([(3, 4), (17, 1)], 864, 13523),
  ([(2, 1), (13, 1), (53, 1)], 624, 557),
  ([(7, 1), (197, 1)], 1176, 0),
  ([(2, 2), (3, 1), (5, 1), (23, 1)], 352, 215693),
  ([(1381, 1)], 1380, 53),
  ([(2, 1), (691, 1)], 690, 77527),
  ([(3, 1), (461, 1)], 920, 7),
  ([(2, 3), (173, 1)], 688, 23),
  ([(5, 1), (277, 1)], 1104, 3319),
  ([(2, 1), (3, 2), (7, 1), (11, 1)], 360, 301141),
  ([(19, 1), (73, 1)], 1296, 359),
  ([(2, 2), (347, 1)], 692, 1913),
  ([(3, 1), (463, 1)], 924, 11),
  ([(2, 1), (5, 1), (139, 1)], 552, 127),
  ([(13, 1), (107, 1)], 1272, 0),
  ([(2, 4), (3, 1), (29, 1)], 448, 0),
  ([(7, 1), (199, 1)], 1188, 61),
  ([(2, 1), (17, 1), (41, 1)], 640, 277429),
  ([(3, 2), (5, 1), (31, 1)], 720, 0),
  ([(2, 2), (349, 1)], 696, 0),
  ([(11, 1), (127, 1)], 1260, 1259),
  ([(2, 1), (3, 1), (233, 1)], 464, 7),
  ([(1399, 1)], 1398, 5),
  ([(2, 3), (5, 2), (7, 1)], 480, 7109)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem block13 : CompositeOn 1301 1401 :=
  checkBlock_sound 1301 rows13 (by decide +kernel)
    ⟨w1308, w1309, w1312, w1313, w1314, w1315, w1324, w1328, w1330, w1340, w1350, w1360, w1366,
     w1371, w1374, w1379, w1391, w1392, w1395, w1396, True.intro⟩

set_option maxRecDepth 100000 in
private def w1402 : FermatFails 4560 700 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1405 : FermatFails 4557 1120 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1406 : FermatFails 4556 648 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1414 : FermatFails 4548 600 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1415 : FermatFails 4547 1128 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1420 : FermatFails 4542 560 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1424 : FermatFails 4538 704 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1426 : FermatFails 4536 660 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1443 : FermatFails 4519 864 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1445 : FermatFails 4517 1088 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1446 : FermatFails 4516 480 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1448 : FermatFails 4514 720 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1450 : FermatFails 4512 560 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1465 : FermatFails 4497 1168 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1477 : FermatFails 4485 1260 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1490 : FermatFails 4472 592 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1491 : FermatFails 4471 840 := by decide +kernel

private def rows14 : List Row := [
  ([(3, 1), (467, 1)], 932, 7),
  ([(2, 1), (701, 1)], 700, 0),
  ([(23, 1), (61, 1)], 1320, 97),
  ([(2, 2), (3, 3), (13, 1)], 432, 4673),
  ([(5, 1), (281, 1)], 1120, 0),
  ([(2, 1), (19, 1), (37, 1)], 648, 0),
  ([(3, 1), (7, 1), (67, 1)], 792, 223),
  ([(2, 7), (11, 1)], 640, 1741),
  ([(1409, 1)], 1408, 13),
  ([(2, 1), (3, 1), (5, 1), (47, 1)], 368, 7),
  ([(17, 1), (83, 1)], 1312, 37),
  ([(2, 2), (353, 1)], 704, 19),
  ([(3, 2), (157, 1)], 936, 463),
  ([(2, 1), (7, 1), (101, 1)], 600, 0),
  ([(5, 1), (283, 1)], 1128, 0),
  ([(2, 3), (3, 1), (59, 1)], 464, 7),
  ([(13, 1), (109, 1)], 1296, 5839),
  ([(2, 1), (709, 1)], 708, 11),
  ([(3, 1), (11, 1), (43, 1)], 840, 257),
  ([(2, 2), (5, 1), (71, 1)], 560, 0),
  ([(7, 2), (29, 1)], 1176, 829),
  ([(2, 1), (3, 2), (79, 1)], 468, 39887),
  ([(1423, 1)], 1422, 5),
  ([(2, 4), (89, 1)], 704, 0),
  ([(3, 1), (5, 2), (19, 1)], 720, 127),
  ([(2, 1), (23, 1), (31, 1)], 660, 0),
  ([(1427, 1)], 1426, 5),
  ([(2, 2), (3, 1), (7, 1), (17, 1)], 384, 7691),
  ([(1429, 1)], 1428, 887),
  ([(2, 1), (5, 1), (11, 1), (13, 1)], 480, 443),
  ([(3, 3), (53, 1)], 936, 17117),
  ([(2, 3), (179, 1)], 712, 67),
  ([(1433, 1)], 1432, 13),
  ([(2, 1), (3, 1), (239, 1)], 476, 7),
  ([(5, 1), (7, 1), (41, 1)], 960, 9283),
  ([(2, 2), (359, 1)], 716, 83),
  ([(3, 1), (479, 1)], 956, 7),
  ([(2, 1), (719, 1)], 718, 11),
  ([(1439, 1)], 1438, 5),
  ([(2, 5), (3, 2), (5, 1)], 384, 23),
  ([(11, 1), (131, 1)], 1300, 1093),
  ([(2, 1), (7, 1), (103, 1)], 612, 4987),
  ([(3, 1), (13, 1), (37, 1)], 864, 0),
  ([(2, 2), (19, 2)], 684, 247193),
  ([(5, 1), (17, 2)], 1088, 0),
  ([(2, 1), (3, 1), (241, 1)], 480, 0),
  ([(1447, 1)], 1446, 5),
  ([(2, 3), (181, 1)], 720, 0),
  ([(3, 2), (7, 1), (23, 1)], 792, 41),
  ([(2, 1), (5, 2), (29, 1)], 560, 0),
  ([(1451, 1)], 1450, 5),
  ([(2, 2), (3, 1), (11, 2)], 440, 7),
  ([(1453, 1)], 1452, 3491),
  ([(2, 1), (727, 1)], 726, 33721),
  ([(3, 1), (5, 1), (97, 1)], 768, 33151),
  ([(2, 4), (7, 1), (13, 1)], 576, 3049),
  ([(31, 1), (47, 1)], 1380, 2113),
  ([(2, 1), (3, 6)], 486, 1051),
  ([(1459, 1)], 1458, 5),
  ([(2, 2), (5, 1), (73, 1)], 576, 11),
  ([(3, 1), (487, 1)], 972, 17107),
  ([(2, 1), (17, 1), (43, 1)], 672, 823),
  ([(7, 1), (11, 1), (19, 1)], 1080, 59),
  ([(2, 3), (3, 1), (61, 1)], 480, 1559),
  ([(5, 1), (293, 1)], 1168, 0),
  ([(2, 1), (733, 1)], 732, 163),
  ([(3, 2), (163, 1)], 972, 17),
  ([(2, 2), (367, 1)], 732, 4001),
  ([(13, 1), (113, 1)], 1344, 11),
  ([(2, 1), (3, 1), (5, 1), (7, 2)], 336, 11),
  ([(1471, 1)], 1470, 5),
  ([(2, 6), (23, 1)], 704, 7253),
  ([(3, 1), (491, 1)], 980, 7),
  ([(2, 1), (11, 1), (67, 1)], 660, 113657),
  ([(5, 2), (59, 1)], 1160, 107),
  ([(2, 2), (3, 2), (41, 1)], 480, 2237),
  ([(7, 1), (211, 1)], 1260, 0),
  ([(2, 1), (739, 1)], 738, 11),
  ([(3, 1), (17, 1), (29, 1)], 896, 7),
  ([(2, 3), (5, 1), (37, 1)], 576, 11),
  ([(1481, 1)], 1480, 13),
  ([(2, 1), (3, 1), (13, 1), (19, 1)], 432, 809),
  ([(1483, 1)], 1482, 5),
  ([(2, 2), (7, 1), (53, 1)], 624, 199),
  ([(3, 3), (5, 1), (11, 1)], 720, 5639),
  ([(2, 1), (743, 1)], 742, 137),
  ([(1487, 1)], 1486, 5),
  ([(2, 4), (3, 1), (31, 1)], 480, 19),
  ([(1489, 1)], 1488, 23),
  ([(2, 1), (5, 1), (149, 1)], 592, 0),
  ([(3, 1), (7, 1), (71, 1)], 840, 0),
  ([(2, 2), (373, 1)], 744, 6569),
  ([(1493, 1)], 1492, 13),
  ([(2, 1), (3, 2), (83, 1)], 492, 2459),
  ([(5, 1), (13, 1), (23, 1)], 1056, 127),
  ([(2, 3), (11, 1), (17, 1)], 640, 25247),
  ([(3, 1), (499, 1)], 996, 1171),
  ([(2, 1), (7, 1), (107, 1)], 636, 628783),
  ([(1499, 1)], 1498, 5),
  ([(2, 2), (3, 1), (5, 3)], 400, 19)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem block14 : CompositeOn 1401 1501 :=
  checkBlock_sound 1401 rows14 (by decide +kernel)
    ⟨w1402, w1405, w1406, w1414, w1415, w1420, w1424, w1426, w1443, w1445, w1446, w1448, w1450,
     w1465, w1477, w1490, w1491, True.intro⟩

set_option maxRecDepth 100000 in
private def w1504 : FermatFails 4458 736 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1505 : FermatFails 4457 1008 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1508 : FermatFails 4454 672 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1510 : FermatFails 4452 600 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1514 : FermatFails 4448 756 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1521 : FermatFails 4441 936 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1526 : FermatFails 4436 648 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1529 : FermatFails 4433 1380 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1534 : FermatFails 4428 696 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1540 : FermatFails 4422 480 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1550 : FermatFails 4412 600 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1560 : FermatFails 4402 384 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1570 : FermatFails 4392 624 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1572 : FermatFails 4390 520 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1584 : FermatFails 4378 480 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1600 : FermatFails 4362 640 := by decide +kernel

private def rows15 : List Row := [
  ([(19, 1), (79, 1)], 1404, 31),
  ([(2, 1), (751, 1)], 750, 823),
  ([(3, 2), (167, 1)], 996, 19),
  ([(2, 5), (47, 1)], 736, 0),
  ([(5, 1), (7, 1), (43, 1)], 1008, 0),
  ([(2, 1), (3, 1), (251, 1)], 500, 7),
  ([(11, 1), (137, 1)], 1360, 3833),
  ([(2, 2), (13, 1), (29, 1)], 672, 0),
  ([(3, 1), (503, 1)], 1004, 7),
  ([(2, 1), (5, 1), (151, 1)], 600, 0),
  ([(1511, 1)], 1510, 5),
  ([(2, 3), (3, 3), (7, 1)], 432, 719),
  ([(17, 1), (89, 1)], 1408, 863),
  ([(2, 1), (757, 1)], 756, 0),
  ([(3, 1), (5, 1), (101, 1)], 800, 7),
  ([(2, 2), (379, 1)], 756, 1867),
  ([(37, 1), (41, 1)], 1440, 23),
  ([(2, 1), (3, 1), (11, 1), (23, 1)], 440, 7),
  ([(7, 2), (31, 1)], 1260, 17599),
  ([(2, 4), (5, 1), (19, 1)], 576, 11),
  ([(3, 2), (13, 2)], 936, 0),
  ([(2, 1), (761, 1)], 760, 5701),
  ([(1523, 1)], 1522, 5),
  ([(2, 2), (3, 1), (127, 1)], 504, 23),
  ([(5, 2), (61, 1)], 1200, 947),
  ([(2, 1), (7, 1), (109, 1)], 648, 0),
  ([(3, 1), (509, 1)], 1016, 7),
  ([(2, 3), (191, 1)], 760, 359),
  ([(11, 1), (139, 1)], 1380, 0),
  ([(2, 1), (3, 2), (5, 1), (17, 1)], 384, 127),
  ([(1531, 1)], 1530, 5),
  ([(2, 2), (383, 1)], 764, 181),
  ([(3, 1), (7, 1), (73, 1)], 864, 29),
  ([(2, 1), (13, 1), (59, 1)], 696, 0),
  ([(5, 1), (307, 1)], 1224, 139),
  ([(2, 9), (3, 1)], 512, 7),
  ([(29, 1), (53, 1)], 1456, 919),
  ([(2, 1), (769, 1)], 768, 11),
  ([(3, 4), (19, 1)], 972, 17),
  ([(2, 2), (5, 1), (7, 1), (11, 1)], 480, 0),
  ([(23, 1), (67, 1)], 1452, 113),
  ([(2, 1), (3, 1), (257, 1)], 512, 7),
  ([(1543, 1)], 1542, 5),
  ([(2, 3), (193, 1)], 768, 271),
  ([(3, 1), (5, 1), (103, 1)], 816, 7500707),
  ([(2, 1), (773, 1)], 772, 809),
  ([(7, 1), (13, 1), (17, 1)], 1152, 45763),
  ([(2, 2), (3, 2), (43, 1)], 504, 22541),
  ([(1549, 1)], 1548, 67),
  ([(2, 1), (5, 2), (31, 1)], 600, 0),
  ([(3, 1), (11, 1), (47, 1)], 920, 7),
  ([(2, 4), (97, 1)], 768, 23321),
  ([(1553, 1)], 1552, 13),
  ([(2, 1), (3, 1), (7, 1), (37, 1)], 432, 1913),
  ([(5, 1), (311, 1)], 1240, 37),
  ([(2, 2), (389, 1)], 776, 19),
  ([(3, 2), (173, 1)], 1032, 19),
  ([(2, 1), (19, 1), (41, 1)], 720, 127),
  ([(1559, 1)], 1558, 5),
  ([(2, 3), (3, 1), (5, 1), (13, 1)], 384, 0),
  ([(7, 1), (223, 1)], 1332, 53),
  ([(2, 1), (11, 1), (71, 1)], 700, 131),
  ([(3, 1), (521, 1)], 1040, 7),
  ([(2, 2), (17, 1), (23, 1)], 704, 4261),
  ([(5, 1), (313, 1)], 1248, 2713),
  ([(2, 1), (3, 3), (29, 1)], 504, 31),
  ([(1567, 1)], 1566, 5),
  ([(2, 5), (7, 2)], 672, 37),
  ([(3, 1), (523, 1)], 1044, 11),
  ([(2, 1), (5, 1), (157, 1)], 624, 0),
  ([(1571, 1)], 1570, 5),
  ([(2, 2), (3, 1), (131, 1)], 520, 0),
  ([(11, 2), (13, 1)], 1320, 1156801),
  ([(2, 1), (787, 1)], 786, 47),
  ([(3, 2), (5, 2), (7, 1)], 720, 3823),
  ([(2, 3), (197, 1)], 784, 31),
  ([(19, 1), (83, 1)], 1476, 237883),
  ([(2, 1), (3, 1), (263, 1)], 524, 7),
  ([(1579, 1)], 1578, 5),
  ([(2, 2), (5, 1), (79, 1)], 624, 1340327),
  ([(3, 1), (17, 1), (31, 1)], 960, 349),
  ([(2, 1), (7, 1), (113, 1)], 672, 521),
  ([(1583, 1)], 1582, 5),
  ([(2, 4), (3, 2), (11, 1)], 480, 0),
  ([(5, 1), (317, 1)], 1264, 45641),
  ([(2, 1), (13, 1), (61, 1)], 720, 127),
  ([(3, 1), (23, 2)], 1012, 17),
  ([(2, 2), (397, 1)], 792, 1117),
  ([(7, 1), (227, 1)], 1356, 91771),
  ([(2, 1), (3, 1), (5, 1), (53, 1)], 416, 7),
  ([(37, 1), (43, 1)], 1512, 357169),
  ([(2, 3), (199, 1)], 792, 103),
  ([(3, 3), (59, 1)], 1044, 107),
  ([(2, 1), (797, 1)], 796, 863),
  ([(5, 1), (11, 1), (29, 1)], 1120, 139),
  ([(2, 2), (3, 1), (7, 1), (19, 1)], 432, 3559),
  ([(1597, 1)], 1596, 89329),
  ([(2, 1), (17, 1), (47, 1)], 736, 647),
  ([(3, 1), (13, 1), (41, 1)], 960, 23),
  ([(2, 6), (5, 2)], 640, 0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem block15 : CompositeOn 1501 1601 :=
  checkBlock_sound 1501 rows15 (by decide +kernel)
    ⟨w1504, w1505, w1508, w1510, w1514, w1521, w1526, w1529, w1534, w1540, w1550, w1560, w1570,
     w1572, w1584, w1600, True.intro⟩

set_option maxRecDepth 100000 in
private def w1631 : FermatFails 4331 1392 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1636 : FermatFails 4326 816 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1651 : FermatFails 4311 1512 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1654 : FermatFails 4308 826 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1664 : FermatFails 4298 768 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1685 : FermatFails 4277 1344 := by decide +kernel

private def rows16 : List Row := [
  ([(1601, 1)], 1600, 13),
  ([(2, 1), (3, 2), (89, 1)], 528, 1151),
  ([(7, 1), (229, 1)], 1368, 8756401),
  ([(2, 2), (401, 1)], 800, 14669),
  ([(3, 1), (5, 1), (107, 1)], 848, 7),
  ([(2, 1), (11, 1), (73, 1)], 720, 29),
  ([(1607, 1)], 1606, 5),
  ([(2, 3), (3, 1), (67, 1)], 528, 11),
  ([(1609, 1)], 1608, 47),
  ([(2, 1), (5, 1), (7, 1), (23, 1)], 528, 821),
  ([(3, 2), (179, 1)], 1068, 17),
  ([(2, 2), (13, 1), (31, 1)], 720, 4669177),
  ([(1613, 1)], 1612, 13),
  ([(2, 1), (3, 1), (269, 1)], 536, 7),
  ([(5, 1), (17, 1), (19, 1)], 1152, 11),
  ([(2, 4), (101, 1)], 800, 29),
  ([(3, 1), (7, 2), (11, 1)], 840, 7853),
  ([(2, 1), (809, 1)], 808, 11),
  ([(1619, 1)], 1618, 5),
  ([(2, 2), (3, 4), (5, 1)], 432, 227),
  ([(1621, 1)], 1620, 23),
  ([(2, 1), (811, 1)], 810, 137),
  ([(3, 1), (541, 1)], 1080, 677),
  ([(2, 3), (7, 1), (29, 1)], 672, 6397),
  ([(5, 3), (13, 1)], 1200, 113),
  ([(2, 1), (3, 1), (271, 1)], 540, 4391),
  ([(1627, 1)], 1626, 5),
  ([(2, 2), (11, 1), (37, 1)], 720, 47),
  ([(3, 2), (181, 1)], 1080, 103),
  ([(2, 1), (5, 1), (163, 1)], 648, 347771),
  ([(7, 1), (233, 1)], 1392, 0),
  ([(2, 5), (3, 1), (17, 1)], 512, 7),
  ([(23, 1), (71, 1)], 1540, 55987),
  ([(2, 1), (19, 1), (43, 1)], 756, 829),
  ([(3, 1), (5, 1), (109, 1)], 864, 139),
  ([(2, 2), (409, 1)], 816, 0),
  ([(1637, 1)], 1636, 13),
  ([(2, 1), (3, 2), (7, 1), (13, 1)], 432, 115061),
  ([(11, 1), (149, 1)], 1480, 53),
  ([(2, 3), (5, 1), (41, 1)], 640, 103),
  ([(3, 1), (547, 1)], 1092, 3037),
  ([(2, 1), (821, 1)], 820, 4679),
  ([(31, 1), (53, 1)], 1560, 97),
  ([(2, 2), (3, 1), (137, 1)], 544, 19),
  ([(5, 1), (7, 1), (47, 1)], 1104, 8191),
  ([(2, 1), (823, 1)], 822, 2717147),
  ([(3, 3), (61, 1)], 1080, 317),
  ([(2, 4), (103, 1)], 816, 131),
  ([(17, 1), (97, 1)], 1536, 431),
  ([(2, 1), (3, 1), (5, 2), (11, 1)], 400, 264487),
  ([(13, 1), (127, 1)], 1512, 0),
  ([(2, 2), (7, 1), (59, 1)], 696, 365419),
  ([(3, 1), (19, 1), (29, 1)], 1008, 181),
  ([(2, 1), (827, 1)], 826, 0),
  ([(5, 1), (331, 1)], 1320, 347),
  ([(2, 3), (3, 2), (23, 1)], 528, 45361),
  ([(1657, 1)], 1656, 163),
  ([(2, 1), (829, 1)], 828, 11),
  ([(3, 1), (7, 1), (79, 1)], 936, 257),
  ([(2, 2), (5, 1), (83, 1)], 656, 11),
  ([(11, 1), (151, 1)], 1500, 157),
  ([(2, 1), (3, 1), (277, 1)], 552, 29),
  ([(1663, 1)], 1662, 5),
  ([(2, 7), (13, 1)], 768, 0),
  ([(3, 2), (5, 1), (37, 1)], 864, 53),
  ([(2, 1), (7, 2), (17, 1)], 672, 71),
  ([(1667, 1)], 1666, 5),
  ([(2, 2), (3, 1), (139, 1)], 552, 19),
  ([(1669, 1)], 1668, 39953),
  ([(2, 1), (5, 1), (167, 1)], 664, 47),
  ([(3, 1), (557, 1)], 1112, 7),
  ([(2, 3), (11, 1), (19, 1)], 720, 24517),
  ([(7, 1), (239, 1)], 1428, 11069),
  ([(2, 1), (3, 3), (31, 1)], 540, 593),
  ([(5, 2), (67, 1)], 1320, 257),
  ([(2, 2), (419, 1)], 836, 373),
  ([(3, 1), (13, 1), (43, 1)], 1008, 1451),
  ([(2, 1), (839, 1)], 838, 11),
  ([(23, 1), (73, 1)], 1584, 11),
  ([(2, 4), (3, 1), (5, 1), (7, 1)], 384, 17881),
  ([(41, 2)], 1640, 104579),
  ([(2, 1), (29, 2)], 812, 19),
  ([(3, 2), (11, 1), (17, 1)], 960, 19),
  ([(2, 2), (421, 1)], 840, 5531),
  ([(5, 1), (337, 1)], 1344, 0),
  ([(2, 1), (3, 1), (281, 1)], 560, 7),
  ([(7, 1), (241, 1)], 1440, 2137),
  ([(2, 3), (211, 1)], 840, 3779),
  ([(3, 1), (563, 1)], 1124, 7),
  ([(2, 1), (5, 1), (13, 2)], 624, 32363),
  ([(19, 1), (89, 1)], 1584, 31),
  ([(2, 2), (3, 2), (47, 1)], 552, 2609),
  ([(1693, 1)], 1692, 53),
  ([(2, 1), (7, 1), (11, 2)], 660, 4339),
  ([(3, 1), (5, 1), (113, 1)], 896, 7),
  ([(2, 5), (53, 1)], 832, 179),
  ([(1697, 1)], 1696, 13),
  ([(2, 1), (3, 1), (283, 1)], 564, 23),
  ([(1699, 1)], 1698, 5),
  ([(2, 2), (5, 2), (17, 1)], 640, 709)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem block16 : CompositeOn 1601 1701 :=
  checkBlock_sound 1601 rows16 (by decide +kernel)
    ⟨w1631, w1636, w1651, w1654, w1664, w1685, True.intro⟩

set_option maxRecDepth 100000 in
private def w1701 : FermatFails 4261 972 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1703 : FermatFails 4259 1560 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1708 : FermatFails 4254 720 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1710 : FermatFails 4252 432 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1724 : FermatFails 4238 860 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1738 : FermatFails 4224 780 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1741 : FermatFails 4221 1740 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1744 : FermatFails 4218 864 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1746 : FermatFails 4216 576 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1748 : FermatFails 4214 792 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1754 : FermatFails 4208 876 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1756 : FermatFails 4206 876 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1765 : FermatFails 4197 1408 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1767 : FermatFails 4195 1080 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1774 : FermatFails 4188 886 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1778 : FermatFails 4184 756 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1780 : FermatFails 4182 704 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1785 : FermatFails 4177 768 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1791 : FermatFails 4171 1188 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1799 : FermatFails 4163 1536 := by decide +kernel

private def rows17 : List Row := [
  ([(3, 5), (7, 1)], 972, 0),
  ([(2, 1), (23, 1), (37, 1)], 792, 3049),
  ([(13, 1), (131, 1)], 1560, 0),
  ([(2, 3), (3, 1), (71, 1)], 560, 7),
  ([(5, 1), (11, 1), (31, 1)], 1200, 9887),
  ([(2, 1), (853, 1)], 852, 83),
  ([(3, 1), (569, 1)], 1136, 7),
  ([(2, 2), (7, 1), (61, 1)], 720, 0),
  ([(1709, 1)], 1708, 13),
  ([(2, 1), (3, 2), (5, 1), (19, 1)], 432, 0),
  ([(29, 1), (59, 1)], 1624, 31),
  ([(2, 4), (107, 1)], 848, 29),
  ([(3, 1), (571, 1)], 1140, 92867),
  ([(2, 1), (857, 1)], 856, 64853),
  ([(5, 1), (7, 3)], 1176, 23),
  ([(2, 2), (3, 1), (11, 1), (13, 1)], 480, 47),
  ([(17, 1), (101, 1)], 1600, 67),
  ([(2, 1), (859, 1)], 858, 11),
  ([(3, 2), (191, 1)], 1140, 19),
  ([(2, 3), (5, 1), (43, 1)], 672, 63331),
  ([(1721, 1)], 1720, 13),
  ([(2, 1), (3, 1), (7, 1), (41, 1)], 480, 19),
  ([(1723, 1)], 1722, 5),
  ([(2, 2), (431, 1)], 860, 0),
  ([(3, 1), (5, 2), (23, 1)], 880, 19),
  ([(2, 1), (863, 1)], 862, 9120691),
  ([(11, 1), (157, 1)], 1560, 10859),
  ([(2, 6), (3, 3)], 576, 29),
  ([(7, 1), (13, 1), (19, 1)], 1296, 2879),
  ([(2, 1), (5, 1), (173, 1)], 688, 701),
  ([(3, 1), (577, 1)], 1152, 221453),
  ([(2, 2), (433, 1)], 864, 1237),
  ([(1733, 1)], 1732, 13),
  ([(2, 1), (3, 1), (17, 2)], 544, 19),
  ([(5, 1), (347, 1)], 1384, 37),
  ([(2, 3), (7, 1), (31, 1)], 720, 983),
  ([(3, 2), (193, 1)], 1152, 97429),
  ([(2, 1), (11, 1), (79, 1)], 780, 0),
  ([(37, 1), (47, 1)], 1656, 97),
  ([(2, 2), (3, 1), (5, 1), (29, 1)], 448, 16369),
  ([(1741, 1)], 1740, 0),
  ([(2, 1), (13, 1), (67, 1)], 792, 59),
  ([(3, 1), (7, 1), (83, 1)], 984, 372847),
  ([(2, 4), (109, 1)], 864, 0),
  ([(5, 1), (349, 1)], 1392, 11),
  ([(2, 1), (3, 2), (97, 1)], 576, 0),
  ([(1747, 1)], 1746, 5),
  ([(2, 2), (19, 1), (23, 1)], 792, 0),
  ([(3, 1), (11, 1), (53, 1)], 1040, 7),
  ([(2, 1), (5, 3), (7, 1)], 600, 422287),
  ([(17, 1), (103, 1)], 1632, 163169),
  ([(2, 3), (3, 1), (73, 1)], 576, 23),
  ([(1753, 1)], 1752, 23),
  ([(2, 1), (877, 1)], 876, 0),
  ([(3, 3), (5, 1), (13, 1)], 864, 1583),
  ([(2, 2), (439, 1)], 876, 0),
  ([(7, 1), (251, 1)], 1500, 47),
  ([(2, 1), (3, 1), (293, 1)], 584, 7),
  ([(1759, 1)], 1758, 5),
  ([(2, 5), (5, 1), (11, 1)], 640, 66791),
  ([(3, 1), (587, 1)], 1172, 7),
  ([(2, 1), (881, 1)], 880, 432287),
  ([(41, 1), (43, 1)], 1680, 10253),
  ([(2, 2), (3, 2), (7, 2)], 504, 1699),
  ([(5, 1), (353, 1)], 1408, 0),
  ([(2, 1), (883, 1)], 882, 4493),
  ([(3, 1), (19, 1), (31, 1)], 1080, 0),
  ([(2, 3), (13, 1), (17, 1)], 768, 11),
  ([(29, 1), (61, 1)], 1680, 83),
  ([(2, 1), (3, 1), (5, 1), (59, 1)], 464, 7),
  ([(7, 1), (11, 1), (23, 1)], 1320, 101),
  ([(2, 2), (443, 1)], 884, 19),
  ([(3, 2), (197, 1)], 1176, 19),
  ([(2, 1), (887, 1)], 886, 0),
  ([(5, 2), (71, 1)], 1400, 19),
  ([(2, 4), (3, 1), (37, 1)], 576, 1726199),
  ([(1777, 1)], 1776, 112403),
  ([(2, 1), (7, 1), (127, 1)], 756, 0),
  ([(3, 1), (593, 1)], 1184, 7),
  ([(2, 2), (5, 1), (89, 1)], 704, 0),
  ([(13, 1), (137, 1)], 1632, 239),
  ([(2, 1), (3, 4), (11, 1)], 540, 1997),
  ([(1783, 1)], 1782, 5),
  ([(2, 3), (223, 1)], 888, 37),
  ([(3, 1), (5, 1), (7, 1), (17, 1)], 768, 0),
  ([(2, 1), (19, 1), (47, 1)], 828, 23),
  ([(1787, 1)], 1786, 5),
  ([(2, 2), (3, 1), (149, 1)], 592, 23),
  ([(1789, 1)], 1788, 1997),
  ([(2, 1), (5, 1), (179, 1)], 712, 2851),
  ([(3, 2), (199, 1)], 1188, 0),
  ([(2, 8), (7, 1)], 768, 743),
  ([(11, 1), (163, 1)], 1620, 113),
  ([(2, 1), (3, 1), (13, 1), (23, 1)], 528, 409),
  ([(5, 1), (359, 1)], 1432, 11),
  ([(2, 2), (449, 1)], 896, 560719),
  ([(3, 1), (599, 1)], 1196, 7),
  ([(2, 1), (29, 1), (31, 1)], 840, 53),
  ([(7, 1), (257, 1)], 1536, 0),
  ([(2, 3), (3, 2), (5, 2)], 480, 1087)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem block17 : CompositeOn 1701 1801 :=
  checkBlock_sound 1701 rows17 (by decide +kernel)
    ⟨w1701, w1703, w1708, w1710, w1724, w1738, w1741, w1744, w1746, w1748, w1754, w1756, w1765,
     w1767, w1774, w1778, w1780, w1785, w1791, w1799, True.intro⟩

set_option maxRecDepth 100000 in
private def w1801 : FermatFails 4161 1800 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1804 : FermatFails 4158 800 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1807 : FermatFails 4155 1656 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1818 : FermatFails 4144 600 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1822 : FermatFails 4140 910 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1826 : FermatFails 4136 820 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1829 : FermatFails 4133 1740 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1833 : FermatFails 4129 1104 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1836 : FermatFails 4126 576 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1837 : FermatFails 4125 1660 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1840 : FermatFails 4122 704 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1841 : FermatFails 4121 1572 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1850 : FermatFails 4112 720 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1852 : FermatFails 4110 924 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1856 : FermatFails 4106 896 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1861 : FermatFails 4101 1860 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1864 : FermatFails 4098 928 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1865 : FermatFails 4097 1488 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1868 : FermatFails 4094 932 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1900 : FermatFails 4062 720 := by decide +kernel

private def rows18 : List Row := [
  ([(1801, 1)], 1800, 0),
  ([(2, 1), (17, 1), (53, 1)], 832, 29),
  ([(3, 1), (601, 1)], 1200, 65537),
  ([(2, 2), (11, 1), (41, 1)], 800, 0),
  ([(5, 1), (19, 2)], 1368, 137),
  ([(2, 1), (3, 1), (7, 1), (43, 1)], 504, 31),
  ([(13, 1), (139, 1)], 1656, 0),
  ([(2, 4), (113, 1)], 896, 137),
  ([(3, 3), (67, 1)], 1188, 2539),
  ([(2, 1), (5, 1), (181, 1)], 720, 127),
  ([(1811, 1)], 1810, 5),
  ([(2, 2), (3, 1), (151, 1)], 600, 9055589),
  ([(7, 2), (37, 1)], 1512, 59),
  ([(2, 1), (907, 1)], 906, 107),
  ([(3, 1), (5, 1), (11, 2)], 880, 19),
  ([(2, 3), (227, 1)], 904, 31),
  ([(23, 1), (79, 1)], 1716, 15031),
  ([(2, 1), (3, 2), (101, 1)], 600, 0),
  ([(17, 1), (107, 1)], 1696, 239),
  ([(2, 2), (5, 1), (7, 1), (13, 1)], 576, 11),
  ([(3, 1), (607, 1)], 1212, 2917),
  ([(2, 1), (911, 1)], 910, 0),
  ([(1823, 1)], 1822, 5),
  ([(2, 5), (3, 1), (19, 1)], 576, 61),
  ([(5, 2), (73, 1)], 1440, 23),
  ([(2, 1), (11, 1), (83, 1)], 820, 0),
  ([(3, 2), (7, 1), (29, 1)], 1008, 41),
  ([(2, 2), (457, 1)], 912, 859),
  ([(31, 1), (59, 1)], 1740, 0),
  ([(2, 1), (3, 1), (5, 1), (61, 1)], 480, 19),
  ([(1831, 1)], 1830, 5),
  ([(2, 3), (229, 1)], 912, 107),
  ([(3, 1), (13, 1), (47, 1)], 1104, 0),
  ([(2, 1), (7, 1), (131, 1)], 780, 1283),
  ([(5, 1), (367, 1)], 1464, 97),
  ([(2, 2), (3, 3), (17, 1)], 576, 0),
  ([(11, 1), (167, 1)], 1660, 0),
  ([(2, 1), (919, 1)], 918, 11),
  ([(3, 1), (613, 1)], 1224, 11),
  ([(2, 4), (5, 1), (23, 1)], 704, 0),
  ([(7, 1), (263, 1)], 1572, 0),
  ([(2, 1), (3, 1), (307, 1)], 612, 317),
  ([(19, 1), (97, 1)], 1728, 53),
  ([(2, 2), (461, 1)], 920, 19),
  ([(3, 2), (5, 1), (41, 1)], 960, 19),
  ([(2, 1), (13, 1), (71, 1)], 840, 924281),
  ([(1847, 1)], 1846, 5),
  ([(2, 3), (3, 1), (7, 1), (11, 1)], 480, 19),
  ([(43, 2)], 1806, 317399),
  ([(2, 1), (5, 2), (37, 1)], 720, 0),
  ([(3, 1), (617, 1)], 1232, 7),
  ([(2, 2), (463, 1)], 924, 0),
  ([(17, 1), (109, 1)], 1728, 271),
  ([(2, 1), (3, 2), (103, 1)], 612, 7549),
  ([(5, 1), (7, 1), (53, 1)], 1248, 111641),
  ([(2, 6), (29, 1)], 896, 0),
  ([(3, 1), (619, 1)], 1236, 53),
  ([(2, 1), (929, 1)], 928, 11),
  ([(11, 1), (13, 2)], 1560, 127),
  ([(2, 2), (3, 1), (5, 1), (31, 1)], 480, 83),
  ([(1861, 1)], 1860, 0),
  ([(2, 1), (7, 2), (19, 1)], 756, 55631),
  ([(3, 4), (23, 1)], 1188, 3217),
  ([(2, 3), (233, 1)], 928, 0),
  ([(5, 1), (373, 1)], 1488, 0),
  ([(2, 1), (3, 1), (311, 1)], 620, 7),
  ([(1867, 1)], 1866, 5),
  ([(2, 2), (467, 1)], 932, 0),
  ([(3, 1), (7, 1), (89, 1)], 1056, 102203),
  ([(2, 1), (5, 1), (11, 1), (17, 1)], 640, 37),
  ([(1871, 1)], 1870, 5),
  ([(2, 4), (3, 2), (13, 1)], 576, 2467),
  ([(1873, 1)], 1872, 373),
  ([(2, 1), (937, 1)], 936, 11617),
  ([(3, 1), (5, 4)], 1000, 431),
  ([(2, 2), (7, 1), (67, 1)], 792, 7537),
  ([(1877, 1)], 1876, 13),
  ([(2, 1), (3, 1), (313, 1)], 624, 61),
  ([(1879, 1)], 1878, 5),
  ([(2, 3), (5, 1), (47, 1)], 736, 11),
  ([(3, 2), (11, 1), (19, 1)], 1080, 3527),
  ([(2, 1), (941, 1)], 940, 269),
  ([(7, 1), (269, 1)], 1608, 97),
  ([(2, 2), (3, 1), (157, 1)], 624, 19),
  ([(5, 1), (13, 1), (29, 1)], 1344, 4889),
  ([(2, 1), (23, 1), (41, 1)], 880, 79),
  ([(3, 1), (17, 1), (37, 1)], 1152, 29),
  ([(2, 5), (59, 1)], 928, 11),
  ([(1889, 1)], 1888, 13),
  ([(2, 1), (3, 3), (5, 1), (7, 1)], 432, 79),
  ([(31, 1), (61, 1)], 1800, 956759),
  ([(2, 2), (11, 1), (43, 1)], 840, 173357),
  ([(3, 1), (631, 1)], 1260, 2953),
  ([(2, 1), (947, 1)], 946, 137),
  ([(5, 1), (379, 1)], 1512, 11),
  ([(2, 3), (3, 1), (79, 1)], 624, 31),
  ([(7, 1), (271, 1)], 1620, 29),
  ([(2, 1), (13, 1), (73, 1)], 864, 47),
  ([(3, 2), (211, 1)], 1260, 17),
  ([(2, 2), (5, 2), (19, 1)], 720, 0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem block18 : CompositeOn 1801 1901 :=
  checkBlock_sound 1801 rows18 (by decide +kernel)
    ⟨w1801, w1804, w1807, w1818, w1822, w1826, w1829, w1833, w1836, w1837, w1840, w1841, w1850,
     w1852, w1856, w1861, w1864, w1865, w1868, w1900, True.intro⟩

set_option maxRecDepth 100000 in
private def w1903 : FermatFails 4059 1720 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1911 : FermatFails 4051 1008 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1918 : FermatFails 4044 816 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1921 : FermatFails 4041 1792 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1930 : FermatFails 4032 768 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1936 : FermatFails 4026 880 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1938 : FermatFails 4024 576 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1943 : FermatFails 4019 1848 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1953 : FermatFails 4009 1080 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1955 : FermatFails 4007 1408 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1956 : FermatFails 4006 648 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1958 : FermatFails 4004 880 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1966 : FermatFails 3996 982 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1980 : FermatFails 3982 480 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1985 : FermatFails 3977 1584 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1986 : FermatFails 3976 660 := by decide +kernel

set_option maxRecDepth 100000 in
private def w1991 : FermatFails 3971 1800 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2000 : FermatFails 3962 800 := by decide +kernel

private def rows19 : List Row := [
  ([(1901, 1)], 1900, 13),
  ([(2, 1), (3, 1), (317, 1)], 632, 7),
  ([(11, 1), (173, 1)], 1720, 0),
  ([(2, 4), (7, 1), (17, 1)], 768, 18131),
  ([(3, 1), (5, 1), (127, 1)], 1008, 659),
  ([(2, 1), (953, 1)], 952, 1277),
  ([(1907, 1)], 1906, 5),
  ([(2, 2), (3, 2), (53, 1)], 624, 29),
  ([(23, 1), (83, 1)], 1804, 11),
  ([(2, 1), (5, 1), (191, 1)], 760, 11149),
  ([(3, 1), (7, 2), (13, 1)], 1008, 0),
  ([(2, 3), (239, 1)], 952, 23),
  ([(1913, 1)], 1912, 13),
  ([(2, 1), (3, 1), (11, 1), (29, 1)], 560, 7),
  ([(5, 1), (383, 1)], 1528, 37),
  ([(2, 2), (479, 1)], 956, 19),
  ([(3, 3), (71, 1)], 1260, 4159),
  ([(2, 1), (7, 1), (137, 1)], 816, 0),
  ([(19, 1), (101, 1)], 1800, 541),
  ([(2, 7), (3, 1), (5, 1)], 512, 7),
  ([(17, 1), (113, 1)], 1792, 0),
  ([(2, 1), (31, 2)], 930, 127),
  ([(3, 1), (641, 1)], 1280, 7),
  ([(2, 2), (13, 1), (37, 1)], 864, 83),
  ([(5, 2), (7, 1), (11, 1)], 1200, 29),
  ([(2, 1), (3, 2), (107, 1)], 636, 467),
  ([(41, 1), (47, 1)], 1840, 419231),
  ([(2, 3), (241, 1)], 960, 37),
  ([(3, 1), (643, 1)], 1284, 11),
  ([(2, 1), (5, 1), (193, 1)], 768, 0),
  ([(1931, 1)], 1930, 5),
  ([(2, 2), (3, 1), (7, 1), (23, 1)], 528, 36073),
  ([(1933, 1)], 1932, 6783241),
  ([(2, 1), (967, 1)], 966, 3761),
  ([(3, 2), (5, 1), (43, 1)], 1008, 101),
  ([(2, 4), (11, 2)], 880, 0),
  ([(13, 1), (149, 1)], 1776, 167),
  ([(2, 1), (3, 1), (17, 1), (19, 1)], 576, 0),
  ([(7, 1), (277, 1)], 1656, 5869),
  ([(2, 2), (5, 1), (97, 1)], 768, 59),
  ([(3, 1), (647, 1)], 1292, 7),
  ([(2, 1), (971, 1)], 970, 47),
  ([(29, 1), (67, 1)], 1848, 0),
  ([(2, 3), (3, 5)], 648, 1381727),
  ([(5, 1), (389, 1)], 1552, 11),
  ([(2, 1), (7, 1), (139, 1)], 828, 197383),
  ([(3, 1), (11, 1), (59, 1)], 1160, 7),
  ([(2, 2), (487, 1)], 972, 5407),
  ([(1949, 1)], 1948, 13),
  ([(2, 1), (3, 1), (5, 2), (13, 1)], 480, 71),
  ([(1951, 1)], 1950, 5),
  ([(2, 5), (61, 1)], 960, 131),
  ([(3, 2), (7, 1), (31, 1)], 1080, 0),
  ([(2, 1), (977, 1)], 976, 84653),
  ([(5, 1), (17, 1), (23, 1)], 1408, 0),
  ([(2, 2), (3, 1), (163, 1)], 648, 0),
  ([(19, 1), (103, 1)], 1836, 23),
  ([(2, 1), (11, 1), (89, 1)], 880, 0),
  ([(3, 1), (653, 1)], 1304, 7),
  ([(2, 3), (5, 1), (7, 2)], 672, 2398181),
  ([(37, 1), (53, 1)], 1872, 113),
  ([(2, 1), (3, 2), (109, 1)], 648, 2141),
  ([(13, 1), (151, 1)], 1800, 257),
  ([(2, 2), (491, 1)], 980, 15383),
  ([(3, 1), (5, 1), (131, 1)], 1040, 7),
  ([(2, 1), (983, 1)], 982, 0),
  ([(7, 1), (281, 1)], 1680, 487),
  ([(2, 4), (3, 1), (41, 1)], 640, 16477),
  ([(11, 1), (179, 1)], 1780, 105883),
  ([(2, 1), (5, 1), (197, 1)], 784, 71),
  ([(3, 3), (73, 1)], 1296, 47),
  ([(2, 2), (17, 1), (29, 1)], 896, 757),
  ([(1973, 1)], 1972, 13),
  ([(2, 1), (3, 1), (7, 1), (47, 1)], 552, 19),
  ([(5, 2), (79, 1)], 1560, 23),
  ([(2, 3), (13, 1), (19, 1)], 864, 31),
  ([(3, 1), (659, 1)], 1316, 7),
  ([(2, 1), (23, 1), (43, 1)], 924, 911),
  ([(1979, 1)], 1978, 5),
  ([(2, 2), (3, 2), (5, 1), (11, 1)], 480, 0),
  ([(7, 1), (283, 1)], 1692, 83),
  ([(2, 1), (991, 1)], 990, 521),
  ([(3, 1), (661, 1)], 1320, 149),
  ([(2, 6), (31, 1)], 960, 23),
  ([(5, 1), (397, 1)], 1584, 0),
  ([(2, 1), (3, 1), (331, 1)], 660, 0),
  ([(1987, 1)], 1986, 5),
  ([(2, 2), (7, 1), (71, 1)], 840, 233),
  ([(3, 2), (13, 1), (17, 1)], 1152, 41),
  ([(2, 1), (5, 1), (199, 1)], 792, 617),
  ([(11, 1), (181, 1)], 1800, 0),
  ([(2, 3), (3, 1), (83, 1)], 656, 7),
  ([(1993, 1)], 1992, 1709),
  ([(2, 1), (997, 1)], 996, 9391),
  ([(3, 1), (5, 1), (7, 1), (19, 1)], 864, 103),
  ([(2, 2), (499, 1)], 996, 47),
  ([(1997, 1)], 1996, 13),
  ([(2, 1), (3, 3), (37, 1)], 648, 11),
  ([(1999, 1)], 1998, 5),
  ([(2, 4), (5, 3)], 800, 0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem block19 : CompositeOn 1901 2001 :=
  checkBlock_sound 1901 rows19 (by decide +kernel)
    ⟨w1903, w1911, w1918, w1921, w1930, w1936, w1938, w1943, w1953, w1955, w1956, w1958, w1966,
     w1980, w1985, w1986, w1991, w2000, True.intro⟩

set_option maxRecDepth 100000 in
private def w2002 : FermatFails 3960 720 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2004 : FermatFails 3958 664 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2006 : FermatFails 3956 928 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2010 : FermatFails 3952 528 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2013 : FermatFails 3949 1200 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2014 : FermatFails 3948 936 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2015 : FermatFails 3947 1440 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2024 : FermatFails 3938 880 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2025 : FermatFails 3937 1080 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2029 : FermatFails 3933 2028 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2032 : FermatFails 3930 1008 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2035 : FermatFails 3927 1440 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2036 : FermatFails 3926 1016 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2037 : FermatFails 3925 1152 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2042 : FermatFails 3920 1020 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2047 : FermatFails 3915 1936 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2052 : FermatFails 3910 648 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2053 : FermatFails 3909 2052 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2062 : FermatFails 3900 1030 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2064 : FermatFails 3898 672 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2074 : FermatFails 3888 960 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2079 : FermatFails 3883 1080 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2080 : FermatFails 3882 768 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2086 : FermatFails 3876 888 := by decide +kernel

private def rows20 : List Row := [
  ([(3, 1), (23, 1), (29, 1)], 1232, 7),
  ([(2, 1), (7, 1), (11, 1), (13, 1)], 720, 0),
  ([(2003, 1)], 2002, 5),
  ([(2, 2), (3, 1), (167, 1)], 664, 0),
  ([(5, 1), (401, 1)], 1600, 379),
  ([(2, 1), (17, 1), (59, 1)], 928, 0),
  ([(3, 2), (223, 1)], 1332, 4903),
  ([(2, 3), (251, 1)], 1000, 9221),
  ([(7, 2), (41, 1)], 1680, 8543527),
  ([(2, 1), (3, 1), (5, 1), (67, 1)], 528, 0),
  ([(2011, 1)], 2010, 5),
  ([(2, 2), (503, 1)], 1004, 63607),
  ([(3, 1), (11, 1), (61, 1)], 1200, 0),
  ([(2, 1), (19, 1), (53, 1)], 936, 0),
  ([(5, 1), (13, 1), (31, 1)], 1440, 0),
  ([(2, 5), (3, 2), (7, 1)], 576, 23),
  ([(2017, 1)], 2016, 23),
  ([(2, 1), (1009, 1)], 1008, 11),
  ([(3, 1), (673, 1)], 1344, 11),
  ([(2, 2), (5, 1), (101, 1)], 800, 1487),
  ([(43, 1), (47, 1)], 1932, 1361),
  ([(2, 1), (3, 1), (337, 1)], 672, 44533),
  ([(7, 1), (17, 2)], 1632, 53),
  ([(2, 3), (11, 1), (23, 1)], 880, 0),
  ([(3, 4), (5, 2)], 1080, 0),
  ([(2, 1), (1013, 1)], 1012, 107),
  ([(2027, 1)], 2026, 5),
  ([(2, 2), (3, 1), (13, 2)], 624, 19),
  ([(2029, 1)], 2028, 0),
  ([(2, 1), (5, 1), (7, 1), (29, 1)], 672, 1193),
  ([(3, 1), (677, 1)], 1352, 7),
  ([(2, 4), (127, 1)], 1008, 0),
  ([(19, 1), (107, 1)], 1908, 9174937),
  ([(2, 1), (3, 2), (113, 1)], 672, 131),
  ([(5, 1), (11, 1), (37, 1)], 1440, 0),
  ([(2, 2), (509, 1)], 1016, 0),
  ([(3, 1), (7, 1), (97, 1)], 1152, 0),
  ([(2, 1), (1019, 1)], 1018, 11),
  ([(2039, 1)], 2038, 5),
  ([(2, 3), (3, 1), (5, 1), (17, 1)], 512, 7),
  ([(13, 1), (157, 1)], 1872, 239),
  ([(2, 1), (1021, 1)], 1020, 0),
  ([(3, 2), (227, 1)], 1356, 17),
  ([(2, 2), (7, 1), (73, 1)], 864, 23),
  ([(5, 1), (409, 1)], 1632, 11),
  ([(2, 1), (3, 1), (11, 1), (31, 1)], 600, 617),
  ([(23, 1), (89, 1)], 1936, 0),
  ([(2, 11)], 1024, 6143),
  ([(3, 1), (683, 1)], 1364, 7),
  ([(2, 1), (5, 2), (41, 1)], 800, 19),
  ([(7, 1), (293, 1)], 1752, 38609),
  ([(2, 2), (3, 3), (19, 1)], 648, 0),
  ([(2053, 1)], 2052, 0),
  ([(2, 1), (13, 1), (79, 1)], 936, 167),
  ([(3, 1), (5, 1), (137, 1)], 1088, 7),
  ([(2, 3), (257, 1)], 1024, 31),
  ([(11, 2), (17, 1)], 1760, 529747),
  ([(2, 1), (3, 1), (7, 3)], 588, 11),
  ([(29, 1), (71, 1)], 1960, 37),
  ([(2, 2), (5, 1), (103, 1)], 816, 11),
  ([(3, 2), (229, 1)], 1368, 149),
  ([(2, 1), (1031, 1)], 1030, 0),
  ([(2063, 1)], 2062, 5),
  ([(2, 4), (3, 1), (43, 1)], 672, 0),
  ([(5, 1), (7, 1), (59, 1)], 1392, 11),
  ([(2, 1), (1033, 1)], 1032, 271),
  ([(3, 1), (13, 1), (53, 1)], 1248, 41),
  ([(2, 2), (11, 1), (47, 1)], 920, 4259),
  ([(2069, 1)], 2068, 13),
  ([(2, 1), (3, 2), (5, 1), (23, 1)], 528, 373),
  ([(19, 1), (109, 1)], 1944, 31),
  ([(2, 3), (7, 1), (37, 1)], 864, 59),
  ([(3, 1), (691, 1)], 1380, 2113),
  ([(2, 1), (17, 1), (61, 1)], 960, 0),
  ([(5, 2), (83, 1)], 1640, 257),
  ([(2, 2), (3, 1), (173, 1)], 688, 19),
  ([(31, 1), (67, 1)], 1980, 83),
  ([(2, 1), (1039, 1)], 1038, 11),
  ([(3, 3), (7, 1), (11, 1)], 1080, 0),
  ([(2, 5), (5, 1), (13, 1)], 768, 0),
  ([(2081, 1)], 2080, 13),
  ([(2, 1), (3, 1), (347, 1)], 692, 7),
  ([(2083, 1)], 2082, 5),
  ([(2, 2), (521, 1)], 1040, 758501),
  ([(3, 1), (5, 1), (139, 1)], 1104, 83),
  ([(2, 1), (7, 1), (149, 1)], 888, 0),
  ([(2087, 1)], 2086, 5),
  ([(2, 3), (3, 2), (29, 1)], 672, 103),
  ([(2089, 1)], 2088, 11953),
  ([(2, 1), (5, 1), (11, 1), (19, 1)], 720, 127),
  ([(3, 1), (17, 1), (41, 1)], 1280, 7),
  ([(2, 2), (523, 1)], 1044, 83),
  ([(7, 1), (13, 1), (23, 1)], 1584, 463),
  ([(2, 1), (3, 1), (349, 1)], 696, 23),
  ([(5, 1), (419, 1)], 1672, 11),
  ([(2, 4), (131, 1)], 1040, 22441),
  ([(3, 2), (233, 1)], 1392, 19),
  ([(2, 1), (1049, 1)], 1048, 11),
  ([(2099, 1)], 2098, 5),
  ([(2, 2), (3, 1), (5, 2), (7, 1)], 480, 19)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem block20 : CompositeOn 2001 2101 :=
  checkBlock_sound 2001 rows20 (by decide +kernel)
    ⟨w2002, w2004, w2006, w2010, w2013, w2014, w2015, w2024, w2025, w2029, w2032, w2035, w2036,
     w2037, w2042, w2047, w2052, w2053, w2062, w2064, w2074, w2079, w2080, w2086, True.intro⟩

set_option maxRecDepth 100000 in
private def w2106 : FermatFails 3856 648 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2122 : FermatFails 3840 1060 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2137 : FermatFails 3825 2136 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2142 : FermatFails 3820 576 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2147 : FermatFails 3815 2016 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2149 : FermatFails 3813 1836 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2150 : FermatFails 3812 840 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2164 : FermatFails 3798 1080 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2174 : FermatFails 3788 1086 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2186 : FermatFails 3776 1092 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2188 : FermatFails 3774 1092 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2189 : FermatFails 3773 1980 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2193 : FermatFails 3769 1344 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2196 : FermatFails 3766 720 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2200 : FermatFails 3762 800 := by decide +kernel

private def rows21 : List Row := [
  ([(11, 1), (191, 1)], 1900, 113),
  ([(2, 1), (1051, 1)], 1050, 491),
  ([(3, 1), (701, 1)], 1400, 7),
  ([(2, 3), (263, 1)], 1048, 726601),
  ([(5, 1), (421, 1)], 1680, 181),
  ([(2, 1), (3, 4), (13, 1)], 648, 0),
  ([(7, 2), (43, 1)], 1764, 17),
  ([(2, 2), (17, 1), (31, 1)], 960, 37),
  ([(3, 1), (19, 1), (37, 1)], 1296, 47),
  ([(2, 1), (5, 1), (211, 1)], 840, 53),
  ([(2111, 1)], 2110, 5),
  ([(2, 6), (3, 1), (11, 1)], 640, 19717),
  ([(2113, 1)], 2112, 1076513),
  ([(2, 1), (7, 1), (151, 1)], 900, 293),
  ([(3, 2), (5, 1), (47, 1)], 1104, 19),
  ([(2, 2), (23, 2)], 1012, 877),
  ([(29, 1), (73, 1)], 2016, 53),
  ([(2, 1), (3, 1), (353, 1)], 704, 7),
  ([(13, 1), (163, 1)], 1944, 11),
  ([(2, 3), (5, 1), (53, 1)], 832, 317),
  ([(3, 1), (7, 1), (101, 1)], 1200, 29),
  ([(2, 1), (1061, 1)], 1060, 0),
  ([(11, 1), (193, 1)], 1920, 2113),
  ([(2, 2), (3, 2), (59, 1)], 696, 61),
  ([(5, 3), (17, 1)], 1600, 71),
  ([(2, 1), (1063, 1)], 1062, 47),
  ([(3, 1), (709, 1)], 1416, 571),
  ([(2, 4), (7, 1), (19, 1)], 864, 47),
  ([(2129, 1)], 2128, 13),
  ([(2, 1), (3, 1), (5, 1), (71, 1)], 560, 7),
  ([(2131, 1)], 2130, 5),
  ([(2, 2), (13, 1), (41, 1)], 960, 29),
  ([(3, 3), (79, 1)], 1404, 51593),
  ([(2, 1), (11, 1), (97, 1)], 960, 8237),
  ([(5, 1), (7, 1), (61, 1)], 1440, 139),
  ([(2, 3), (3, 1), (89, 1)], 704, 7),
  ([(2137, 1)], 2136, 0),
  ([(2, 1), (1069, 1)], 1068, 11),
  ([(3, 1), (23, 1), (31, 1)], 1320, 29),
  ([(2, 2), (5, 1), (107, 1)], 848, 173),
  ([(2141, 1)], 2140, 13),
  ([(2, 1), (3, 2), (7, 1), (17, 1)], 576, 0),
  ([(2143, 1)], 2142, 5),
  ([(2, 5), (67, 1)], 1056, 29567),
  ([(3, 1), (5, 1), (11, 1), (13, 1)], 960, 137),
  ([(2, 1), (29, 1), (37, 1)], 1008, 6871),
  ([(19, 1), (113, 1)], 2016, 0),
  ([(2, 2), (3, 1), (179, 1)], 712, 157739),
  ([(7, 1), (307, 1)], 1836, 0),
  ([(2, 1), (5, 2), (43, 1)], 840, 0),
  ([(3, 2), (239, 1)], 1428, 19),
  ([(2, 3), (269, 1)], 1072, 16127),
  ([(2153, 1)], 2152, 13),
  ([(2, 1), (3, 1), (359, 1)], 716, 7),
  ([(5, 1), (431, 1)], 1720, 67),
  ([(2, 2), (7, 2), (11, 1)], 840, 5987),
  ([(3, 1), (719, 1)], 1436, 7),
  ([(2, 1), (13, 1), (83, 1)], 984, 199),
  ([(17, 1), (127, 1)], 2016, 58057),
  ([(2, 4), (3, 3), (5, 1)], 576, 11),
  ([(2161, 1)], 2160, 47),
  ([(2, 1), (23, 1), (47, 1)], 1012, 563),
  ([(3, 1), (7, 1), (103, 1)], 1224, 41759),
  ([(2, 2), (541, 1)], 1080, 0),
  ([(5, 1), (433, 1)], 1728, 8191),
  ([(2, 1), (3, 1), (19, 2)], 684, 31),
  ([(11, 1), (197, 1)], 1960, 37),
  ([(2, 3), (271, 1)], 1080, 349),
  ([(3, 2), (241, 1)], 1440, 12263),
  ([(2, 1), (5, 1), (7, 1), (31, 1)], 720, 930173),
  ([(13, 1), (167, 1)], 1992, 97),
  ([(2, 2), (3, 1), (181, 1)], 720, 107),
  ([(41, 1), (53, 1)], 2080, 67),
  ([(2, 1), (1087, 1)], 1086, 0),
  ([(3, 1), (5, 2), (29, 1)], 1120, 197),
  ([(2, 7), (17, 1)], 1024, 29),
  ([(7, 1), (311, 1)], 1860, 139),
  ([(2, 1), (3, 2), (11, 2)], 660, 1154473),
  ([(2179, 1)], 2178, 5),
  ([(2, 2), (5, 1), (109, 1)], 864, 1993),
  ([(3, 1), (727, 1)], 1452, 163),
  ([(2, 1), (1091, 1)], 1090, 259387),
  ([(37, 1), (59, 1)], 2088, 1457921),
  ([(2, 3), (3, 1), (7, 1), (13, 1)], 576, 61),
  ([(5, 1), (19, 1), (23, 1)], 1584, 2549),
  ([(2, 1), (1093, 1)], 1092, 0),
  ([(3, 7)], 1458, 5),
  ([(2, 2), (547, 1)], 1092, 0),
  ([(11, 1), (199, 1)], 1980, 0),
  ([(2, 1), (3, 1), (5, 1), (73, 1)], 576, 11),
  ([(7, 1), (313, 1)], 1872, 31193),
  ([(2, 4), (137, 1)], 1088, 293),
  ([(3, 1), (17, 1), (43, 1)], 1344, 0),
  ([(2, 1), (1097, 1)], 1096, 336929),
  ([(5, 1), (439, 1)], 1752, 11),
  ([(2, 2), (3, 2), (61, 1)], 720, 0),
  ([(13, 3)], 2028, 5191943),
  ([(2, 1), (7, 1), (157, 1)], 936, 1051),
  ([(3, 1), (733, 1)], 1464, 11),
  ([(2, 3), (5, 2), (11, 1)], 800, 0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem block21 : CompositeOn 2101 2201 :=
  checkBlock_sound 2101 rows21 (by decide +kernel)
    ⟨w2106, w2122, w2137, w2142, w2147, w2149, w2150, w2164, w2174, w2186, w2188, w2189, w2193,
     w2196, w2200, True.intro⟩

set_option maxRecDepth 100000 in
private def w2201 : FermatFails 3761 2100 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2204 : FermatFails 3758 1008 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2205 : FermatFails 3757 1008 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2206 : FermatFails 3756 1102 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2217 : FermatFails 3745 1476 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2223 : FermatFails 3739 1296 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2227 : FermatFails 3735 2080 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2228 : FermatFails 3734 1112 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2233 : FermatFails 3729 1680 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2240 : FermatFails 3722 768 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2246 : FermatFails 3716 1122 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2248 : FermatFails 3714 1120 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2257 : FermatFails 3705 2160 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2263 : FermatFails 3699 2160 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2265 : FermatFails 3697 1200 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2269 : FermatFails 3693 2268 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2271 : FermatFails 3691 1512 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2284 : FermatFails 3678 1140 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2286 : FermatFails 3676 756 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2289 : FermatFails 3673 1296 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2294 : FermatFails 3668 1080 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2296 : FermatFails 3666 960 := by decide +kernel

private def rows22 : List Row := [
  ([(31, 1), (71, 1)], 2100, 0),
  ([(2, 1), (3, 1), (367, 1)], 732, 67),
  ([(2203, 1)], 2202, 5),
  ([(2, 2), (19, 1), (29, 1)], 1008, 0),
  ([(3, 2), (5, 1), (7, 2)], 1008, 0),
  ([(2, 1), (1103, 1)], 1102, 0),
  ([(2207, 1)], 2206, 5),
  ([(2, 5), (3, 1), (23, 1)], 704, 7),
  ([(47, 2)], 2162, 23),
  ([(2, 1), (5, 1), (13, 1), (17, 1)], 768, 37),
  ([(3, 1), (11, 1), (67, 1)], 1320, 3417251),
  ([(2, 2), (7, 1), (79, 1)], 936, 173),
  ([(2213, 1)], 2212, 13),
  ([(2, 1), (3, 3), (41, 1)], 720, 2441431),
  ([(5, 1), (443, 1)], 1768, 71059),
  ([(2, 3), (277, 1)], 1104, 31),
  ([(3, 1), (739, 1)], 1476, 0),
  ([(2, 1), (1109, 1)], 1108, 11),
  ([(7, 1), (317, 1)], 1896, 97),
  ([(2, 2), (3, 1), (5, 1), (37, 1)], 576, 11),
  ([(2221, 1)], 2220, 2213),
  ([(2, 1), (11, 1), (101, 1)], 1000, 29),
  ([(3, 2), (13, 1), (19, 1)], 1296, 0),
  ([(2, 4), (139, 1)], 1104, 103),
  ([(5, 2), (89, 1)], 1760, 19),
  ([(2, 1), (3, 1), (7, 1), (53, 1)], 624, 19),
  ([(17, 1), (131, 1)], 2080, 0),
  ([(2, 2), (557, 1)], 1112, 0),
  ([(3, 1), (743, 1)], 1484, 7),
  ([(2, 1), (5, 1), (223, 1)], 888, 127),
  ([(23, 1), (97, 1)], 2112, 13873),
  ([(2, 3), (3, 2), (31, 1)], 720, 53),
  ([(7, 1), (11, 1), (29, 1)], 1680, 0),
  ([(2, 1), (1117, 1)], 1116, 516449),
  ([(3, 1), (5, 1), (149, 1)], 1184, 7),
  ([(2, 2), (13, 1), (43, 1)], 1008, 199),
  ([(2237, 1)], 2236, 13),
  ([(2, 1), (3, 1), (373, 1)], 744, 61),
  ([(2239, 1)], 2238, 5),
  ([(2, 6), (5, 1), (7, 1)], 768, 0),
  ([(3, 3), (83, 1)], 1476, 47),
  ([(2, 1), (19, 1), (59, 1)], 1044, 23831),
  ([(2243, 1)], 2242, 5),
  ([(2, 2), (3, 1), (11, 1), (17, 1)], 640, 449),
  ([(5, 1), (449, 1)], 1792, 11),
  ([(2, 1), (1123, 1)], 1122, 0),
  ([(3, 1), (7, 1), (107, 1)], 1272, 199),
  ([(2, 3), (281, 1)], 1120, 0),
  ([(13, 1), (173, 1)], 2064, 11),
  ([(2, 1), (3, 2), (5, 3)], 600, 9721),
  ([(2251, 1)], 2250, 5),
  ([(2, 2), (563, 1)], 1124, 181),
  ([(3, 1), (751, 1)], 1500, 1574569),
  ([(2, 1), (7, 2), (23, 1)], 924, 797),
  ([(5, 1), (11, 1), (41, 1)], 1600, 4201),
  ([(2, 4), (3, 1), (47, 1)], 736, 181),
  ([(37, 1), (61, 1)], 2160, 0),
  ([(2, 1), (1129, 1)], 1128, 11),
  ([(3, 2), (251, 1)], 1500, 17),
  ([(2, 2), (5, 1), (113, 1)], 896, 11),
  ([(7, 1), (17, 1), (19, 1)], 1728, 5323),
  ([(2, 1), (3, 1), (13, 1), (29, 1)], 672, 3209),
  ([(31, 1), (73, 1)], 2160, 0),
  ([(2, 3), (283, 1)], 1128, 23),
  ([(3, 1), (5, 1), (151, 1)], 1200, 0),
  ([(2, 1), (11, 1), (103, 1)], 1020, 4217),
  ([(2267, 1)], 2266, 5),
  ([(2, 2), (3, 4), (7, 1)], 648, 11),
  ([(2269, 1)], 2268, 0),
  ([(2, 1), (5, 1), (227, 1)], 904, 188197),
  ([(3, 1), (757, 1)], 1512, 0),
  ([(2, 5), (71, 1)], 1120, 23),
  ([(2273, 1)], 2272, 13),
  ([(2, 1), (3, 1), (379, 1)], 756, 2069),
  ([(5, 2), (7, 1), (13, 1)], 1440, 311),
  ([(2, 2), (569, 1)], 1136, 19),
  ([(3, 2), (11, 1), (23, 1)], 1320, 19),
  ([(2, 1), (17, 1), (67, 1)], 1056, 29),
  ([(43, 1), (53, 1)], 2184, 11),
  ([(2, 3), (3, 1), (5, 1), (19, 1)], 576, 11),
  ([(2281, 1)], 2280, 23),
  ([(2, 1), (7, 1), (163, 1)], 972, 2957),
  ([(3, 1), (761, 1)], 1520, 7),
  ([(2, 2), (571, 1)], 1140, 0),
  ([(5, 1), (457, 1)], 1824, 1499),
  ([(2, 1), (3, 2), (127, 1)], 756, 0),
  ([(2287, 1)], 2286, 5),
  ([(2, 4), (11, 1), (13, 1)], 960, 37),
  ([(3, 1), (7, 1), (109, 1)], 1296, 0),
  ([(2, 1), (5, 1), (229, 1)], 912, 149),
  ([(29, 1), (79, 1)], 2184, 31),
  ([(2, 2), (3, 1), (191, 1)], 760, 19),
  ([(2293, 1)], 2292, 23857),
  ([(2, 1), (31, 1), (37, 1)], 1080, 0),
  ([(3, 3), (5, 1), (17, 1)], 1152, 11),
  ([(2, 3), (7, 1), (41, 1)], 960, 0),
  ([(2297, 1)], 2296, 13),
  ([(2, 1), (3, 1), (383, 1)], 764, 7),
  ([(11, 2), (19, 1)], 1980, 17),
  ([(2, 2), (5, 2), (23, 1)], 880, 204667)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem block22 : CompositeOn 2201 2301 :=
  checkBlock_sound 2201 rows22 (by decide +kernel)
    ⟨w2201, w2204, w2205, w2206, w2217, w2223, w2227, w2228, w2233, w2240, w2246, w2248, w2257,
     w2263, w2265, w2269, w2271, w2284, w2286, w2289, w2294, w2296, True.intro⟩

set_option maxRecDepth 100000 in
private def w2312 : FermatFails 3650 1088 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2326 : FermatFails 3636 1162 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2335 : FermatFails 3627 1864 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2344 : FermatFails 3618 1168 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2345 : FermatFails 3617 1584 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2353 : FermatFails 3609 2160 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2365 : FermatFails 3597 1680 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2366 : FermatFails 3596 936 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2374 : FermatFails 3588 1186 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2378 : FermatFails 3584 1120 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2394 : FermatFails 3568 648 := by decide +kernel

private def rows23 : List Row := [
  ([(3, 1), (13, 1), (59, 1)], 1392, 997),
  ([(2, 1), (1151, 1)], 1150, 137),
  ([(7, 2), (47, 1)], 1932, 167),
  ([(2, 8), (3, 2)], 768, 84551),
  ([(5, 1), (461, 1)], 1840, 1021),
  ([(2, 1), (1153, 1)], 1152, 6907),
  ([(3, 1), (769, 1)], 1536, 233),
  ([(2, 2), (577, 1)], 1152, 1223),
  ([(2309, 1)], 2308, 13),
  ([(2, 1), (3, 1), (5, 1), (7, 1), (11, 1)], 480, 15361),
  ([(2311, 1)], 2310, 5),
  ([(2, 3), (17, 2)], 1088, 0),
  ([(3, 2), (257, 1)], 1536, 19),
  ([(2, 1), (13, 1), (89, 1)], 1056, 83),
  ([(5, 1), (463, 1)], 1848, 97),
  ([(2, 2), (3, 1), (193, 1)], 768, 19),
  ([(7, 1), (331, 1)], 1980, 59),
  ([(2, 1), (19, 1), (61, 1)], 1080, 67),
  ([(3, 1), (773, 1)], 1544, 7),
  ([(2, 4), (5, 1), (29, 1)], 896, 11),
  ([(11, 1), (211, 1)], 2100, 167),
  ([(2, 1), (3, 3), (43, 1)], 756, 149),
  ([(23, 1), (101, 1)], 2200, 491),
  ([(2, 2), (7, 1), (83, 1)], 984, 421),
  ([(3, 1), (5, 2), (31, 1)], 1200, 113),
  ([(2, 1), (1163, 1)], 1162, 0),
  ([(13, 1), (179, 1)], 2136, 1814179),
  ([(2, 3), (3, 1), (97, 1)], 768, 11),
  ([(17, 1), (137, 1)], 2176, 1697),
  ([(2, 1), (5, 1), (233, 1)], 928, 5711),
  ([(3, 2), (7, 1), (37, 1)], 1296, 109913),
  ([(2, 2), (11, 1), (53, 1)], 1040, 47),
  ([(2333, 1)], 2332, 13),
  ([(2, 1), (3, 1), (389, 1)], 776, 7),
  ([(5, 1), (467, 1)], 1864, 0),
  ([(2, 5), (73, 1)], 1152, 7433),
  ([(3, 1), (19, 1), (41, 1)], 1440, 277),
  ([(2, 1), (7, 1), (167, 1)], 996, 761),
  ([(2339, 1)], 2338, 5),
  ([(2, 2), (3, 2), (5, 1), (13, 1)], 576, 11),
  ([(2341, 1)], 2340, 67),
  ([(2, 1), (1171, 1)], 1170, 523),
  ([(3, 1), (11, 1), (71, 1)], 1400, 7),
  ([(2, 3), (293, 1)], 1168, 0),
  ([(5, 1), (7, 1), (67, 1)], 1584, 0),
  ([(2, 1), (3, 1), (17, 1), (23, 1)], 704, 7),
  ([(2347, 1)], 2346, 5),
  ([(2, 2), (587, 1)], 1172, 19),
  ([(3, 4), (29, 1)], 1512, 41),
  ([(2, 1), (5, 2), (47, 1)], 920, 103),
  ([(2351, 1)], 2350, 5),
  ([(2, 4), (3, 1), (7, 2)], 672, 263),
  ([(13, 1), (181, 1)], 2160, 0),
  ([(2, 1), (11, 1), (107, 1)], 1060, 239),
  ([(3, 1), (5, 1), (157, 1)], 1248, 4207883),
  ([(2, 2), (19, 1), (31, 1)], 1080, 877),
  ([(2357, 1)], 2356, 13),
  ([(2, 1), (3, 2), (131, 1)], 780, 1867),
  ([(7, 1), (337, 1)], 2016, 47869),
  ([(2, 3), (5, 1), (59, 1)], 928, 12071),
  ([(3, 1), (787, 1)], 1572, 853),
  ([(2, 1), (1181, 1)], 1180, 83),
  ([(17, 1), (139, 1)], 2208, 71),
  ([(2, 2), (3, 1), (197, 1)], 784, 466423),
  ([(5, 1), (11, 1), (43, 1)], 1680, 0),
  ([(2, 1), (7, 1), (13, 2)], 936, 0),
  ([(3, 2), (263, 1)], 1572, 19),
  ([(2, 6), (37, 1)], 1152, 677),
  ([(23, 1), (103, 1)], 2244, 11),
  ([(2, 1), (3, 1), (5, 1), (79, 1)], 624, 19),
  ([(2371, 1)], 2370, 5),
  ([(2, 2), (593, 1)], 1184, 36629),
  ([(3, 1), (7, 1), (113, 1)], 1344, 2633),
  ([(2, 1), (1187, 1)], 1186, 0),
  ([(5, 3), (19, 1)], 1800, 353),
  ([(2, 3), (3, 3), (11, 1)], 720, 71),
  ([(2377, 1)], 2376, 51043),
  ([(2, 1), (29, 1), (41, 1)], 1120, 0),
  ([(3, 1), (13, 1), (61, 1)], 1440, 317),
  ([(2, 2), (5, 1), (7, 1), (17, 1)], 768, 83),
  ([(2381, 1)], 2380, 13),
  ([(2, 1), (3, 1), (397, 1)], 792, 2819),
  ([(2383, 1)], 2382, 5),
  ([(2, 4), (149, 1)], 1184, 29),
  ([(3, 2), (5, 1), (53, 1)], 1248, 19),
  ([(2, 1), (1193, 1)], 1192, 401),
  ([(7, 1), (11, 1), (31, 1)], 1800, 59),
  ([(2, 2), (3, 1), (199, 1)], 792, 83),
  ([(2389, 1)], 2388, 233),
  ([(2, 1), (5, 1), (239, 1)], 952, 1893329),
  ([(3, 1), (797, 1)], 1592, 7),
  ([(2, 3), (13, 1), (23, 1)], 1056, 503),
  ([(2393, 1)], 2392, 13),
  ([(2, 1), (3, 2), (7, 1), (19, 1)], 648, 0),
  ([(5, 1), (479, 1)], 1912, 11),
  ([(2, 2), (599, 1)], 1196, 607),
  ([(3, 1), (17, 1), (47, 1)], 1472, 7),
  ([(2, 1), (11, 1), (109, 1)], 1080, 131),
  ([(2399, 1)], 2398, 5),
  ([(2, 5), (3, 1), (5, 2)], 640, 61)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem block23 : CompositeOn 2301 2401 :=
  checkBlock_sound 2301 rows23 (by decide +kernel)
    ⟨w2312, w2326, w2335, w2344, w2345, w2353, w2365, w2366, w2374, w2378, w2394, True.intro⟩

set_option maxRecDepth 100000 in
private def w2403 : FermatFails 3559 1584 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2404 : FermatFails 3558 1200 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2426 : FermatFails 3536 1212 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2433 : FermatFails 3529 1620 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2434 : FermatFails 3528 1216 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2438 : FermatFails 3524 1144 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2445 : FermatFails 3517 1296 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2449 : FermatFails 3513 2340 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2454 : FermatFails 3508 816 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2468 : FermatFails 3494 1232 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2474 : FermatFails 3488 1236 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2476 : FermatFails 3486 1236 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2480 : FermatFails 3482 960 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2483 : FermatFails 3479 2280 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2484 : FermatFails 3478 792 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2486 : FermatFails 3476 1120 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2494 : FermatFails 3468 1176 := by decide +kernel

private def rows24 : List Row := [
  ([(7, 4)], 2058, 3371),
  ([(2, 1), (1201, 1)], 1200, 47),
  ([(3, 3), (89, 1)], 1584, 0),
  ([(2, 2), (601, 1)], 1200, 0),
  ([(5, 1), (13, 1), (37, 1)], 1728, 127),
  ([(2, 1), (3, 1), (401, 1)], 800, 7),
  ([(29, 1), (83, 1)], 2296, 1185469),
  ([(2, 3), (7, 1), (43, 1)], 1008, 11),
  ([(3, 1), (11, 1), (73, 1)], 1440, 53),
  ([(2, 1), (5, 1), (241, 1)], 960, 67),
  ([(2411, 1)], 2410, 5),
  ([(2, 2), (3, 2), (67, 1)], 792, 29),
  ([(19, 1), (127, 1)], 2268, 61),
  ([(2, 1), (17, 1), (71, 1)], 1120, 1759),
  ([(3, 1), (5, 1), (7, 1), (23, 1)], 1056, 10559),
  ([(2, 4), (151, 1)], 1200, 1033),
  ([(2417, 1)], 2416, 13),
  ([(2, 1), (3, 1), (13, 1), (31, 1)], 720, 29),
  ([(41, 1), (59, 1)], 2320, 23),
  ([(2, 2), (5, 1), (11, 2)], 880, 83),
  ([(3, 2), (269, 1)], 1608, 19),
  ([(2, 1), (7, 1), (173, 1)], 1032, 43649),
  ([(2423, 1)], 2422, 5),
  ([(2, 3), (3, 1), (101, 1)], 800, 7),
  ([(5, 2), (97, 1)], 1920, 223),
  ([(2, 1), (1213, 1)], 1212, 0),
  ([(3, 1), (809, 1)], 1616, 7),
  ([(2, 2), (607, 1)], 1212, 307337),
  ([(7, 1), (347, 1)], 2076, 75653),
  ([(2, 1), (3, 5), (5, 1)], 648, 23),
  ([(11, 1), (13, 1), (17, 1)], 1920, 2113),
  ([(2, 7), (19, 1)], 1152, 116189),
  ([(3, 1), (811, 1)], 1620, 0),
  ([(2, 1), (1217, 1)], 1216, 0),
  ([(5, 1), (487, 1)], 1944, 50527),
  ([(2, 2), (3, 1), (7, 1), (29, 1)], 672, 71),
  ([(2437, 1)], 2436, 47),
  ([(2, 1), (23, 1), (53, 1)], 1144, 0),
  ([(3, 2), (271, 1)], 1620, 2406997),
  ([(2, 3), (5, 1), (61, 1)], 960, 29),
  ([(2441, 1)], 2440, 13),
  ([(2, 1), (3, 1), (11, 1), (37, 1)], 720, 4704659),
  ([(7, 1), (349, 1)], 2088, 257),
  ([(2, 2), (13, 1), (47, 1)], 1104, 289369),
  ([(3, 1), (5, 1), (163, 1)], 1296, 0),
  ([(2, 1), (1223, 1)], 1222, 9337),
  ([(2447, 1)], 2446, 5),
  ([(2, 4), (3, 2), (17, 1)], 768, 11),
  ([(31, 1), (79, 1)], 2340, 0),
  ([(2, 1), (5, 2), (7, 2)], 840, 138647),
  ([(3, 1), (19, 1), (43, 1)], 1512, 59),
  ([(2, 2), (613, 1)], 1224, 941),
  ([(11, 1), (223, 1)], 2220, 339049),
  ([(2, 1), (3, 1), (409, 1)], 816, 0),
  ([(5, 1), (491, 1)], 1960, 37),
  ([(2, 3), (307, 1)], 1224, 31),
  ([(3, 3), (7, 1), (13, 1)], 1296, 432251),
  ([(2, 1), (1229, 1)], 1228, 11),
  ([(2459, 1)], 2458, 5),
  ([(2, 2), (3, 1), (5, 1), (41, 1)], 640, 61),
  ([(23, 1), (107, 1)], 2332, 191),
  ([(2, 1), (1231, 1)], 1230, 5317757),
  ([(3, 1), (821, 1)], 1640, 7),
  ([(2, 5), (7, 1), (11, 1)], 960, 47),
  ([(5, 1), (17, 1), (29, 1)], 1792, 11),
  ([(2, 1), (3, 2), (137, 1)], 816, 3371),
  ([(2467, 1)], 2466, 5),
  ([(2, 2), (617, 1)], 1232, 0),
  ([(3, 1), (823, 1)], 1644, 11),
  ([(2, 1), (5, 1), (13, 1), (19, 1)], 864, 3927377),
  ([(7, 1), (353, 1)], 2112, 271),
  ([(2, 3), (3, 1), (103, 1)], 816, 101),
  ([(2473, 1)], 2472, 53),
  ([(2, 1), (1237, 1)], 1236, 0),
  ([(3, 2), (5, 2), (11, 1)], 1200, 65537),
  ([(2, 2), (619, 1)], 1236, 0),
  ([(2477, 1)], 2476, 13),
  ([(2, 1), (3, 1), (7, 1), (59, 1)], 696, 19),
  ([(37, 1), (67, 1)], 2376, 47),
  ([(2, 4), (5, 1), (31, 1)], 960, 0),
  ([(3, 1), (827, 1)], 1652, 7),
  ([(2, 1), (17, 1), (73, 1)], 1152, 139),
  ([(13, 1), (191, 1)], 2280, 0),
  ([(2, 2), (3, 3), (23, 1)], 792, 0),
  ([(5, 1), (7, 1), (71, 1)], 1680, 2411),
  ([(2, 1), (11, 1), (113, 1)], 1120, 0),
  ([(3, 1), (829, 1)], 1656, 239),
  ([(2, 3), (311, 1)], 1240, 67),
  ([(19, 1), (131, 1)], 2340, 15727),
  ([(2, 1), (3, 1), (5, 1), (83, 1)], 656, 7),
  ([(47, 1), (53, 1)], 2392, 37),
  ([(2, 2), (7, 1), (89, 1)], 1056, 1427),
  ([(3, 2), (277, 1)], 1656, 157),
  ([(2, 1), (29, 1), (43, 1)], 1176, 0),
  ([(5, 1), (499, 1)], 1992, 11),
  ([(2, 6), (3, 1), (13, 1)], 768, 19),
  ([(11, 1), (227, 1)], 2260, 283),
  ([(2, 1), (1249, 1)], 1248, 11),
  ([(3, 1), (7, 2), (17, 1)], 1344, 11),
  ([(2, 2), (5, 4)], 1000, 827)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem block24 : CompositeOn 2401 2501 :=
  checkBlock_sound 2401 rows24 (by decide +kernel)
    ⟨w2403, w2404, w2426, w2433, w2434, w2438, w2445, w2449, w2454, w2468, w2474, w2476, w2480,
     w2483, w2484, w2486, w2494, True.intro⟩

set_option maxRecDepth 100000 in
private def w2501 : FermatFails 3461 2400 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2506 : FermatFails 3456 1068 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2513 : FermatFails 3449 2148 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2537 : FermatFails 3425 2436 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2540 : FermatFails 3422 1008 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2541 : FermatFails 3421 1320 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2542 : FermatFails 3420 1200 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2550 : FermatFails 3412 640 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2553 : FermatFails 3409 1584 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2554 : FermatFails 3408 1276 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2556 : FermatFails 3406 840 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2562 : FermatFails 3400 720 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2572 : FermatFails 3390 1284 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2573 : FermatFails 3389 2460 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2575 : FermatFails 3387 2040 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2577 : FermatFails 3385 1716 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2593 : FermatFails 3369 2592 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2594 : FermatFails 3368 1296 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2596 : FermatFails 3366 1160 := by decide +kernel

private def rows25 : List Row := [
  ([(41, 1), (61, 1)], 2400, 0),
  ([(2, 1), (3, 2), (139, 1)], 828, 223),
  ([(2503, 1)], 2502, 5),
  ([(2, 3), (313, 1)], 1248, 37),
  ([(3, 1), (5, 1), (167, 1)], 1328, 7),
  ([(2, 1), (7, 1), (179, 1)], 1068, 0),
  ([(23, 1), (109, 1)], 2376, 97),
  ([(2, 2), (3, 1), (11, 1), (19, 1)], 720, 173),
  ([(13, 1), (193, 1)], 2304, 11),
  ([(2, 1), (5, 1), (251, 1)], 1000, 67),
  ([(3, 4), (31, 1)], 1620, 8539),
  ([(2, 4), (157, 1)], 1248, 29),
  ([(7, 1), (359, 1)], 2148, 0),
  ([(2, 1), (3, 1), (419, 1)], 836, 7),
  ([(5, 1), (503, 1)], 2008, 258437),
  ([(2, 2), (17, 1), (37, 1)], 1152, 401),
  ([(3, 1), (839, 1)], 1676, 7),
  ([(2, 1), (1259, 1)], 1258, 11),
  ([(11, 1), (229, 1)], 2280, 179719),
  ([(2, 3), (3, 2), (5, 1), (7, 1)], 576, 11),
  ([(2521, 1)], 2520, 59),
  ([(2, 1), (13, 1), (97, 1)], 1152, 107),
  ([(3, 1), (29, 2)], 1624, 131),
  ([(2, 2), (631, 1)], 1260, 1117),
  ([(5, 2), (101, 1)], 2000, 23),
  ([(2, 1), (3, 1), (421, 1)], 840, 53),
  ([(7, 1), (19, 2)], 2052, 719),
  ([(2, 5), (79, 1)], 1248, 11),
  ([(3, 2), (281, 1)], 1680, 19),
  ([(2, 1), (5, 1), (11, 1), (23, 1)], 880, 937),
  ([(2531, 1)], 2530, 5),
  ([(2, 2), (3, 1), (211, 1)], 840, 19),
  ([(17, 1), (149, 1)], 2368, 991),
  ([(2, 1), (7, 1), (181, 1)], 1080, 47),
  ([(3, 1), (5, 1), (13, 2)], 1248, 2543),
  ([(2, 3), (317, 1)], 1264, 31),
  ([(43, 1), (59, 1)], 2436, 0),
  ([(2, 1), (3, 3), (47, 1)], 828, 11),
  ([(2539, 1)], 2538, 5),
  ([(2, 2), (5, 1), (127, 1)], 1008, 0),
  ([(3, 1), (7, 1), (11, 2)], 1320, 0),
  ([(2, 1), (31, 1), (41, 1)], 1200, 0),
  ([(2543, 1)], 2542, 5),
  ([(2, 4), (3, 1), (53, 1)], 832, 19),
  ([(5, 1), (509, 1)], 2032, 11),
  ([(2, 1), (19, 1), (67, 1)], 1188, 71),
  ([(3, 2), (283, 1)], 1692, 17),
  ([(2, 2), (7, 2), (13, 1)], 1008, 11),
  ([(2549, 1)], 2548, 13),
  ([(2, 1), (3, 1), (5, 2), (17, 1)], 640, 0),
  ([(2551, 1)], 2550, 5),
  ([(2, 3), (11, 1), (29, 1)], 1120, 83),
  ([(3, 1), (23, 1), (37, 1)], 1584, 0),
  ([(2, 1), (1277, 1)], 1276, 0),
  ([(5, 1), (7, 1), (73, 1)], 1728, 4357),
  ([(2, 2), (3, 2), (71, 1)], 840, 0),
  ([(2557, 1)], 2556, 30319),
  ([(2, 1), (1279, 1)], 1278, 11),
  ([(3, 1), (853, 1)], 1704, 11),
  ([(2, 9), (5, 1)], 1024, 1409),
  ([(13, 1), (197, 1)], 2352, 131),
  ([(2, 1), (3, 1), (7, 1), (61, 1)], 720, 0),
  ([(11, 1), (233, 1)], 2320, 37),
  ([(2, 2), (641, 1)], 1280, 19),
  ([(3, 3), (5, 1), (19, 1)], 1296, 2582999),
  ([(2, 1), (1283, 1)], 1282, 303689),
  ([(17, 1), (151, 1)], 2400, 2609),
  ([(2, 3), (3, 1), (107, 1)], 848, 7),
  ([(7, 1), (367, 1)], 2196, 277),
  ([(2, 1), (5, 1), (257, 1)], 1024, 1665263),
  ([(3, 1), (857, 1)], 1712, 7),
  ([(2, 2), (643, 1)], 1284, 0),
  ([(31, 1), (83, 1)], 2460, 0),
  ([(2, 1), (3, 2), (11, 1), (13, 1)], 720, 2351),
  ([(5, 2), (103, 1)], 2040, 0),
  ([(2, 4), (7, 1), (23, 1)], 1056, 3391),
  ([(3, 1), (859, 1)], 1716, 0),
  ([(2, 1), (1289, 1)], 1288, 11),
  ([(2579, 1)], 2578, 5),
  ([(2, 2), (3, 1), (5, 1), (43, 1)], 672, 197),
  ([(29, 1), (89, 1)], 2464, 31),
  ([(2, 1), (1291, 1)], 1290, 10949),
  ([(3, 2), (7, 1), (41, 1)], 1440, 32783),
  ([(2, 3), (17, 1), (19, 1)], 1152, 79),
  ([(5, 1), (11, 1), (47, 1)], 1840, 13),
  ([(2, 1), (3, 1), (431, 1)], 860, 7),
  ([(13, 1), (199, 1)], 2376, 257),
  ([(2, 2), (647, 1)], 1292, 827),
  ([(3, 1), (863, 1)], 1724, 7),
  ([(2, 1), (5, 1), (7, 1), (37, 1)], 864, 11593),
  ([(2591, 1)], 2590, 5),
  ([(2, 5), (3, 4)], 864, 571),
  ([(2593, 1)], 2592, 0),
  ([(2, 1), (1297, 1)], 1296, 0),
  ([(3, 1), (5, 1), (173, 1)], 1376, 7),
  ([(2, 2), (11, 1), (59, 1)], 1160, 0),
  ([(7, 2), (53, 1)], 2184, 163),
  ([(2, 1), (3, 1), (433, 1)], 864, 61),
  ([(23, 1), (113, 1)], 2464, 11),
  ([(2, 3), (5, 2), (13, 1)], 960, 23)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem block25 : CompositeOn 2501 2601 :=
  checkBlock_sound 2501 rows25 (by decide +kernel)
    ⟨w2501, w2506, w2513, w2537, w2540, w2541, w2542, w2550, w2553, w2554, w2556, w2562, w2572,
     w2573, w2575, w2577, w2593, w2594, w2596, True.intro⟩

set_option maxRecDepth 100000 in
private def w2604 : FermatFails 3358 720 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2605 : FermatFails 3357 2080 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2611 : FermatFails 3351 2232 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2619 : FermatFails 3343 1728 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2620 : FermatFails 3342 1040 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2624 : FermatFails 3338 1280 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2639 : FermatFails 3323 2016 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2654 : FermatFails 3308 1326 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2665 : FermatFails 3297 1920 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2672 : FermatFails 3290 1328 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2689 : FermatFails 3273 2688 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2695 : FermatFails 3267 1680 := by decide +kernel

private def rows26 : List Row := [
  ([(3, 2), (17, 2)], 1632, 2393),
  ([(2, 1), (1301, 1)], 1300, 1138409),
  ([(19, 1), (137, 1)], 2448, 193),
  ([(2, 2), (3, 1), (7, 1), (31, 1)], 720, 0),
  ([(5, 1), (521, 1)], 2080, 0),
  ([(2, 1), (1303, 1)], 1302, 271),
  ([(3, 1), (11, 1), (79, 1)], 1560, 15361),
  ([(2, 4), (163, 1)], 1296, 29),
  ([(2609, 1)], 2608, 13),
  ([(2, 1), (3, 2), (5, 1), (29, 1)], 672, 12413),
  ([(7, 1), (373, 1)], 2232, 0),
  ([(2, 2), (653, 1)], 1304, 181),
  ([(3, 1), (13, 1), (67, 1)], 1584, 47),
  ([(2, 1), (1307, 1)], 1306, 1741),
  ([(5, 1), (523, 1)], 2088, 1753),
  ([(2, 3), (3, 1), (109, 1)], 864, 23),
  ([(2617, 1)], 2616, 373),
  ([(2, 1), (7, 1), (11, 1), (17, 1)], 960, 1471),
  ([(3, 3), (97, 1)], 1728, 0),
  ([(2, 2), (5, 1), (131, 1)], 1040, 0),
  ([(2621, 1)], 2620, 13),
  ([(2, 1), (3, 1), (19, 1), (23, 1)], 792, 379),
  ([(43, 1), (61, 1)], 2520, 1699),
  ([(2, 6), (41, 1)], 1280, 0),
  ([(3, 1), (5, 3), (7, 1)], 1200, 29),
  ([(2, 1), (13, 1), (101, 1)], 1200, 107),
  ([(37, 1), (71, 1)], 2520, 53),
  ([(2, 2), (3, 2), (73, 1)], 864, 105401),
  ([(11, 1), (239, 1)], 2380, 421),
  ([(2, 1), (5, 1), (263, 1)], 1048, 53),
  ([(3, 1), (877, 1)], 1752, 2069),
  ([(2, 3), (7, 1), (47, 1)], 1104, 23),
  ([(2633, 1)], 2632, 13),
  ([(2, 1), (3, 1), (439, 1)], 876, 181),
  ([(5, 1), (17, 1), (31, 1)], 1920, 47),
  ([(2, 2), (659, 1)], 1316, 19),
  ([(3, 2), (293, 1)], 1752, 19),
  ([(2, 1), (1319, 1)], 1318, 11),
  ([(7, 1), (13, 1), (29, 1)], 2016, 0),
  ([(2, 4), (3, 1), (5, 1), (11, 1)], 640, 61),
  ([(19, 1), (139, 1)], 2484, 31),
  ([(2, 1), (1321, 1)], 1320, 9949),
  ([(3, 1), (881, 1)], 1760, 7),
  ([(2, 2), (661, 1)], 1320, 773),
  ([(5, 1), (23, 2)], 2024, 83),
  ([(2, 1), (3, 3), (7, 2)], 756, 281),
  ([(2647, 1)], 2646, 5),
  ([(2, 3), (331, 1)], 1320, 37),
  ([(3, 1), (883, 1)], 1764, 11),
  ([(2, 1), (5, 2), (53, 1)], 1040, 59),
  ([(11, 1), (241, 1)], 2400, 439),
  ([(2, 2), (3, 1), (13, 1), (17, 1)], 768, 6229),
  ([(7, 1), (379, 1)], 2268, 53),
  ([(2, 1), (1327, 1)], 1326, 0),
  ([(3, 2), (5, 1), (59, 1)], 1392, 11),
  ([(2, 5), (83, 1)], 1312, 51241),
  ([(2657, 1)], 2656, 13),
  ([(2, 1), (3, 1), (443, 1)], 884, 7),
  ([(2659, 1)], 2658, 5),
  ([(2, 2), (5, 1), (7, 1), (19, 1)], 864, 23),
  ([(3, 1), (887, 1)], 1772, 7),
  ([(2, 1), (11, 3)], 1210, 124823),
  ([(2663, 1)], 2662, 5),
  ([(2, 3), (3, 2), (37, 1)], 864, 67),
  ([(5, 1), (13, 1), (41, 1)], 1920, 0),
  ([(2, 1), (31, 1), (43, 1)], 1260, 66841),
  ([(3, 1), (7, 1), (127, 1)], 1512, 257),
  ([(2, 2), (23, 1), (29, 1)], 1232, 83227),
  ([(17, 1), (157, 1)], 2496, 1213),
  ([(2, 1), (3, 1), (5, 1), (89, 1)], 704, 7),
  ([(2671, 1)], 2670, 5),
  ([(2, 4), (167, 1)], 1328, 0),
  ([(3, 5), (11, 1)], 1620, 173),
  ([(2, 1), (7, 1), (191, 1)], 1140, 55817),
  ([(5, 2), (107, 1)], 2120, 19),
  ([(2, 2), (3, 1), (223, 1)], 888, 283511),
  ([(2677, 1)], 2676, 23),
  ([(2, 1), (13, 1), (103, 1)], 1224, 127),
  ([(3, 1), (19, 1), (47, 1)], 1656, 113),
  ([(2, 3), (5, 1), (67, 1)], 1056, 11),
  ([(7, 1), (383, 1)], 2292, 29),
  ([(2, 1), (3, 2), (149, 1)], 888, 307),
  ([(2683, 1)], 2682, 5),
  ([(2, 2), (11, 1), (61, 1)], 1200, 164191),
  ([(3, 1), (5, 1), (179, 1)], 1424, 7),
  ([(2, 1), (17, 1), (79, 1)], 1248, 163),
  ([(2687, 1)], 2686, 5),
  ([(2, 7), (3, 1), (7, 1)], 768, 11),
  ([(2689, 1)], 2688, 0),
  ([(2, 1), (5, 1), (269, 1)], 1072, 234977),
  ([(3, 2), (13, 1), (23, 1)], 1584, 31),
  ([(2, 2), (673, 1)], 1344, 431),
  ([(2693, 1)], 2692, 13),
  ([(2, 1), (3, 1), (449, 1)], 896, 7),
  ([(5, 1), (7, 2), (11, 1)], 1680, 0),
  ([(2, 3), (337, 1)], 1344, 31),
  ([(3, 1), (29, 1), (31, 1)], 1680, 227569),
  ([(2, 1), (19, 1), (71, 1)], 1260, 8191),
  ([(2699, 1)], 2698, 5),
  ([(2, 2), (3, 3), (5, 2)], 720, 53)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem block26 : CompositeOn 2601 2701 :=
  checkBlock_sound 2601 rows26 (by decide +kernel)
    ⟨w2604, w2605, w2611, w2619, w2620, w2624, w2639, w2654, w2665, w2672, w2689, w2695,
     True.intro⟩

set_option maxRecDepth 100000 in
private def w2705 : FermatFails 3257 2160 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2714 : FermatFails 3248 1276 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2715 : FermatFails 3247 1440 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2717 : FermatFails 3245 2160 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2718 : FermatFails 3244 900 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2721 : FermatFails 3241 1812 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2722 : FermatFails 3240 1360 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2737 : FermatFails 3225 2112 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2738 : FermatFails 3224 1332 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2746 : FermatFails 3216 1372 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2747 : FermatFails 3215 2640 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2749 : FermatFails 3213 2748 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2759 : FermatFails 3203 2640 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2769 : FermatFails 3193 1680 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2773 : FermatFails 3189 2668 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2780 : FermatFails 3182 1104 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2782 : FermatFails 3180 1272 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2788 : FermatFails 3174 1280 := by decide +kernel

private def rows27 : List Row := [
  ([(37, 1), (73, 1)], 2592, 157),
  ([(2, 1), (7, 1), (193, 1)], 1152, 229),
  ([(3, 1), (17, 1), (53, 1)], 1664, 7),
  ([(2, 4), (13, 2)], 1248, 6661),
  ([(5, 1), (541, 1)], 2160, 0),
  ([(2, 1), (3, 1), (11, 1), (41, 1)], 800, 7),
  ([(2707, 1)], 2706, 5),
  ([(2, 2), (677, 1)], 1352, 19),
  ([(3, 2), (7, 1), (43, 1)], 1512, 41),
  ([(2, 1), (5, 1), (271, 1)], 1080, 2909),
  ([(2711, 1)], 2710, 5),
  ([(2, 3), (3, 1), (113, 1)], 896, 7),
  ([(2713, 1)], 2712, 47),
  ([(2, 1), (23, 1), (59, 1)], 1276, 0),
  ([(3, 1), (5, 1), (181, 1)], 1440, 0),
  ([(2, 2), (7, 1), (97, 1)], 1152, 401),
  ([(11, 1), (13, 1), (19, 1)], 2160, 0),
  ([(2, 1), (3, 2), (151, 1)], 900, 0),
  ([(2719, 1)], 2718, 5),
  ([(2, 5), (5, 1), (17, 1)], 1024, 61),
  ([(3, 1), (907, 1)], 1812, 0),
  ([(2, 1), (1361, 1)], 1360, 0),
  ([(7, 1), (389, 1)], 2328, 47),
  ([(2, 2), (3, 1), (227, 1)], 904, 19),
  ([(5, 2), (109, 1)], 2160, 172853),
  ([(2, 1), (29, 1), (47, 1)], 1288, 103),
  ([(3, 3), (101, 1)], 1800, 353),
  ([(2, 3), (11, 1), (31, 1)], 1200, 148301),
  ([(2729, 1)], 2728, 13),
  ([(2, 1), (3, 1), (5, 1), (7, 1), (13, 1)], 576, 11),
  ([(2731, 1)], 2730, 5),
  ([(2, 2), (683, 1)], 1364, 47),
  ([(3, 1), (911, 1)], 1820, 7),
  ([(2, 1), (1367, 1)], 1366, 7757),
  ([(5, 1), (547, 1)], 2184, 983),
  ([(2, 4), (3, 2), (19, 1)], 864, 31),
  ([(7, 1), (17, 1), (23, 1)], 2112, 0),
  ([(2, 1), (37, 2)], 1332, 0),
  ([(3, 1), (11, 1), (83, 1)], 1640, 7),
  ([(2, 2), (5, 1), (137, 1)], 1088, 149),
  ([(2741, 1)], 2740, 13),
  ([(2, 1), (3, 1), (457, 1)], 912, 1489),
  ([(13, 1), (211, 1)], 2520, 1123),
  ([(2, 3), (7, 3)], 1176, 135173),
  ([(3, 2), (5, 1), (61, 1)], 1440, 101),
  ([(2, 1), (1373, 1)], 1372, 0),
  ([(41, 1), (67, 1)], 2640, 0),
  ([(2, 2), (3, 1), (229, 1)], 912, 19),
  ([(2749, 1)], 2748, 0),
  ([(2, 1), (5, 3), (11, 1)], 1000, 47),
  ([(3, 1), (7, 1), (131, 1)], 1560, 49009),
  ([(2, 6), (43, 1)], 1344, 53),
  ([(2753, 1)], 2752, 13),
  ([(2, 1), (3, 4), (17, 1)], 864, 4729),
  ([(5, 1), (19, 1), (29, 1)], 2016, 263),
  ([(2, 2), (13, 1), (53, 1)], 1248, 37),
  ([(3, 1), (919, 1)], 1836, 13441),
  ([(2, 1), (7, 1), (197, 1)], 1176, 809),
  ([(31, 1), (89, 1)], 2640, 0),
  ([(2, 3), (3, 1), (5, 1), (23, 1)], 704, 7),
  ([(11, 1), (251, 1)], 2500, 4721),
  ([(2, 1), (1381, 1)], 1380, 163),
  ([(3, 2), (307, 1)], 1836, 17),
  ([(2, 2), (691, 1)], 1380, 367),
  ([(5, 1), (7, 1), (79, 1)], 1872, 11),
  ([(2, 1), (3, 1), (461, 1)], 920, 7),
  ([(2767, 1)], 2766, 5),
  ([(2, 4), (173, 1)], 1376, 269),
  ([(3, 1), (13, 1), (71, 1)], 1680, 0),
  ([(2, 1), (5, 1), (277, 1)], 1104, 241931),
  ([(17, 1), (163, 1)], 2592, 40709),
  ([(2, 2), (3, 2), (7, 1), (11, 1)], 720, 31547),
  ([(47, 1), (59, 1)], 2668, 0),
  ([(2, 1), (19, 1), (73, 1)], 1296, 1284737),
  ([(3, 1), (5, 2), (37, 1)], 1440, 373),
  ([(2, 3), (347, 1)], 1384, 31),
  ([(2777, 1)], 2776, 13),
  ([(2, 1), (3, 1), (463, 1)], 924, 61),
  ([(7, 1), (397, 1)], 2376, 257),
  ([(2, 2), (5, 1), (139, 1)], 1104, 0),
  ([(3, 3), (103, 1)], 1836, 6661),
  ([(2, 1), (13, 1), (107, 1)], 1272, 0),
  ([(11, 2), (23, 1)], 2420, 373),
  ([(2, 5), (3, 1), (29, 1)], 896, 7),
  ([(5, 1), (557, 1)], 2224, 1783),
  ([(2, 1), (7, 1), (199, 1)], 1188, 1123517),
  ([(3, 1), (929, 1)], 1856, 7),
  ([(2, 2), (17, 1), (41, 1)], 1280, 0),
  ([(2789, 1)], 2788, 13),
  ([(2, 1), (3, 2), (5, 1), (31, 1)], 720, 127),
  ([(2791, 1)], 2790, 5),
  ([(2, 3), (349, 1)], 1392, 23),
  ([(3, 1), (7, 2), (19, 1)], 1512, 10631),
  ([(2, 1), (11, 1), (127, 1)], 1260, 83579),
  ([(5, 1), (13, 1), (43, 1)], 2016, 2543),
  ([(2, 2), (3, 1), (233, 1)], 928, 161233),
  ([(2797, 1)], 2796, 46727),
  ([(2, 1), (1399, 1)], 1398, 11),
  ([(3, 2), (311, 1)], 1860, 19),
  ([(2, 4), (5, 2), (7, 1)], 960, 1601)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem block27 : CompositeOn 2701 2801 :=
  checkBlock_sound 2701 rows27 (by decide +kernel)
    ⟨w2705, w2714, w2715, w2717, w2718, w2721, w2722, w2737, w2738, w2746, w2747, w2749, w2759,
     w2769, w2773, w2780, w2782, w2788, True.intro⟩

set_option maxRecDepth 100000 in
private def w2804 : FermatFails 3158 1400 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2813 : FermatFails 3149 2688 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2814 : FermatFails 3148 792 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2825 : FermatFails 3137 2240 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2826 : FermatFails 3136 936 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2827 : FermatFails 3135 2560 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2832 : FermatFails 3130 928 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2836 : FermatFails 3126 1416 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2866 : FermatFails 3096 1432 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2870 : FermatFails 3092 960 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2876 : FermatFails 3086 1436 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2880 : FermatFails 3082 768 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2894 : FermatFails 3068 1446 := by decide +kernel

private def rows28 : List Row := [
  ([(2801, 1)], 2800, 13),
  ([(2, 1), (3, 1), (467, 1)], 932, 7),
  ([(2803, 1)], 2802, 5),
  ([(2, 2), (701, 1)], 1400, 0),
  ([(3, 1), (5, 1), (11, 1), (17, 1)], 1280, 7),
  ([(2, 1), (23, 1), (61, 1)], 1320, 1381),
  ([(7, 1), (401, 1)], 2400, 1709),
  ([(2, 3), (3, 3), (13, 1)], 864, 269),
  ([(53, 2)], 2756, 103),
  ([(2, 1), (5, 1), (281, 1)], 1120, 1733),
  ([(3, 1), (937, 1)], 1872, 571),
  ([(2, 2), (19, 1), (37, 1)], 1296, 1163),
  ([(29, 1), (97, 1)], 2688, 0),
  ([(2, 1), (3, 1), (7, 1), (67, 1)], 792, 0),
  ([(5, 1), (563, 1)], 2248, 37),
  ([(2, 8), (11, 1)], 1280, 19),
  ([(3, 2), (313, 1)], 1872, 59497),
  ([(2, 1), (1409, 1)], 1408, 11),
  ([(2819, 1)], 2818, 5),
  ([(2, 2), (3, 1), (5, 1), (47, 1)], 736, 11),
  ([(7, 1), (13, 1), (31, 1)], 2160, 307),
  ([(2, 1), (17, 1), (83, 1)], 1312, 283),
  ([(3, 1), (941, 1)], 1880, 7),
  ([(2, 3), (353, 1)], 1408, 141689),
  ([(5, 2), (113, 1)], 2240, 0),
  ([(2, 1), (3, 2), (157, 1)], 936, 0),
  ([(11, 1), (257, 1)], 2560, 0),
  ([(2, 2), (7, 1), (101, 1)], 1200, 53),
  ([(3, 1), (23, 1), (41, 1)], 1760, 7),
  ([(2, 1), (5, 1), (283, 1)], 1128, 293),
  ([(19, 1), (149, 1)], 2664, 31),
  ([(2, 4), (3, 1), (59, 1)], 928, 0),
  ([(2833, 1)], 2832, 4306193),
  ([(2, 1), (13, 1), (109, 1)], 1296, 4705759),
  ([(3, 4), (5, 1), (7, 1)], 1296, 59),
  ([(2, 2), (709, 1)], 1416, 0),
  ([(2837, 1)], 2836, 13),
  ([(2, 1), (3, 1), (11, 1), (43, 1)], 840, 19),
  ([(17, 1), (167, 1)], 2656, 67),
  ([(2, 3), (5, 1), (71, 1)], 1120, 191353),
  ([(3, 1), (947, 1)], 1892, 7),
  ([(2, 1), (7, 2), (29, 1)], 1176, 1148377),
  ([(2843, 1)], 2842, 5),
  ([(2, 2), (3, 2), (79, 1)], 936, 61),
  ([(5, 1), (569, 1)], 2272, 11),
  ([(2, 1), (1423, 1)], 1422, 137),
  ([(3, 1), (13, 1), (73, 1)], 1728, 41),
  ([(2, 5), (89, 1)], 1408, 11),
  ([(7, 1), (11, 1), (37, 1)], 2160, 1719667),
  ([(2, 1), (3, 1), (5, 2), (19, 1)], 720, 41549),
  ([(2851, 1)], 2850, 5),
  ([(2, 2), (23, 1), (31, 1)], 1320, 1447),
  ([(3, 2), (317, 1)], 1896, 19),
  ([(2, 1), (1427, 1)], 1426, 83),
  ([(5, 1), (571, 1)], 2280, 181),
  ([(2, 3), (3, 1), (7, 1), (17, 1)], 768, 19),
  ([(2857, 1)], 2856, 1051),
  ([(2, 1), (1429, 1)], 1428, 11),
  ([(3, 1), (953, 1)], 1904, 7),
  ([(2, 2), (5, 1), (11, 1), (13, 1)], 960, 29),
  ([(2861, 1)], 2860, 13),
  ([(2, 1), (3, 3), (53, 1)], 936, 1087),
  ([(7, 1), (409, 1)], 2448, 149),
  ([(2, 4), (179, 1)], 1424, 4093),
  ([(3, 1), (5, 1), (191, 1)], 1520, 7),
  ([(2, 1), (1433, 1)], 1432, 0),
  ([(47, 1), (61, 1)], 2760, 156437),
  ([(2, 2), (3, 1), (239, 1)], 952, 463),
  ([(19, 1), (151, 1)], 2700, 226337),
  ([(2, 1), (5, 1), (7, 1), (41, 1)], 960, 0),
  ([(3, 2), (11, 1), (29, 1)], 1680, 19),
  ([(2, 3), (359, 1)], 1432, 7499),
  ([(13, 2), (17, 1)], 2496, 295973),
  ([(2, 1), (3, 1), (479, 1)], 956, 7),
  ([(5, 3), (23, 1)], 2200, 257),
  ([(2, 2), (719, 1)], 1436, 0),
  ([(3, 1), (7, 1), (137, 1)], 1632, 431),
  ([(2, 1), (1439, 1)], 1438, 11),
  ([(2879, 1)], 2878, 5),
  ([(2, 6), (3, 2), (5, 1)], 768, 0),
  ([(43, 1), (67, 1)], 2772, 647),
  ([(2, 1), (11, 1), (131, 1)], 1300, 857),
  ([(3, 1), (31, 2)], 1860, 17),
  ([(2, 2), (7, 1), (103, 1)], 1224, 47),
  ([(5, 1), (577, 1)], 2304, 47),
  ([(2, 1), (3, 1), (13, 1), (37, 1)], 864, 31),
  ([(2887, 1)], 2886, 5),
  ([(2, 3), (19, 2)], 1368, 11),
  ([(3, 3), (107, 1)], 1908, 67),
  ([(2, 1), (5, 1), (17, 2)], 1088, 139),
  ([(7, 2), (59, 1)], 2436, 17),
  ([(2, 2), (3, 1), (241, 1)], 960, 919),
  ([(11, 1), (263, 1)], 2620, 521),
  ([(2, 1), (1447, 1)], 1446, 0),
  ([(3, 1), (5, 1), (193, 1)], 1536, 619),
  ([(2, 4), (181, 1)], 1440, 137),
  ([(2897, 1)], 2896, 13),
  ([(2, 1), (3, 2), (7, 1), (23, 1)], 792, 1601),
  ([(13, 1), (223, 1)], 2664, 11),
  ([(2, 2), (5, 2), (29, 1)], 1120, 7477)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem block28 : CompositeOn 2801 2901 :=
  checkBlock_sound 2801 rows28 (by decide +kernel)
    ⟨w2804, w2813, w2814, w2825, w2826, w2827, w2832, w2836, w2866, w2870, w2876, w2880, w2894,
     True.intro⟩

set_option maxRecDepth 100000 in
private def w2902 : FermatFails 3060 1450 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2906 : FermatFails 3056 1452 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2908 : FermatFails 3054 1452 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2917 : FermatFails 3045 2916 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2920 : FermatFails 3042 1152 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2924 : FermatFails 3038 1344 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2926 : FermatFails 3036 1080 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2928 : FermatFails 3034 960 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2929 : FermatFails 3033 2800 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2940 : FermatFails 3022 672 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2942 : FermatFails 3020 1470 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2966 : FermatFails 2996 1482 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2974 : FermatFails 2988 1486 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2977 : FermatFails 2985 2736 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2981 : FermatFails 2981 2700 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2988 : FermatFails 2974 984 := by decide +kernel

set_option maxRecDepth 100000 in
private def w2997 : FermatFails 2965 1944 := by decide +kernel

private def rows29 : List Row := [
  ([(3, 1), (967, 1)], 1932, 5477),
  ([(2, 1), (1451, 1)], 1450, 0),
  ([(2903, 1)], 2902, 5),
  ([(2, 3), (3, 1), (11, 2)], 880, 11503),
  ([(5, 1), (7, 1), (83, 1)], 1968, 71),
  ([(2, 1), (1453, 1)], 1452, 0),
  ([(3, 2), (17, 1), (19, 1)], 1728, 41),
  ([(2, 2), (727, 1)], 1452, 0),
  ([(2909, 1)], 2908, 13),
  ([(2, 1), (3, 1), (5, 1), (97, 1)], 768, 19),
  ([(41, 1), (71, 1)], 2800, 12409),
  ([(2, 5), (7, 1), (13, 1)], 1152, 77023),
  ([(3, 1), (971, 1)], 1940, 7),
  ([(2, 1), (31, 1), (47, 1)], 1380, 853),
  ([(5, 1), (11, 1), (53, 1)], 2080, 19),
  ([(2, 2), (3, 6)], 972, 127),
  ([(2917, 1)], 2916, 0),
  ([(2, 1), (1459, 1)], 1458, 11),
  ([(3, 1), (7, 1), (139, 1)], 1656, 39227),
  ([(2, 3), (5, 1), (73, 1)], 1152, 0),
  ([(23, 1), (127, 1)], 2772, 293),
  ([(2, 1), (3, 1), (487, 1)], 972, 29),
  ([(37, 1), (79, 1)], 2808, 257),
  ([(2, 2), (17, 1), (43, 1)], 1344, 0),
  ([(3, 2), (5, 2), (13, 1)], 1440, 23),
  ([(2, 1), (7, 1), (11, 1), (19, 1)], 1080, 0),
  ([(2927, 1)], 2926, 5),
  ([(2, 4), (3, 1), (61, 1)], 960, 0),
  ([(29, 1), (101, 1)], 2800, 0),
  ([(2, 1), (5, 1), (293, 1)], 1168, 127),
  ([(3, 1), (977, 1)], 1952, 7),
  ([(2, 2), (733, 1)], 1464, 6007),
  ([(7, 1), (419, 1)], 2508, 1949),
  ([(2, 1), (3, 2), (163, 1)], 972, 11399),
  ([(5, 1), (587, 1)], 2344, 9491),
  ([(2, 3), (367, 1)], 1464, 31),
  ([(3, 1), (11, 1), (89, 1)], 1760, 7),
  ([(2, 1), (13, 1), (113, 1)], 1344, 732041),
  ([(2939, 1)], 2938, 5),
  ([(2, 2), (3, 1), (5, 1), (7, 2)], 672, 0),
  ([(17, 1), (173, 1)], 2752, 599),
  ([(2, 1), (1471, 1)], 1470, 0),
  ([(3, 3), (109, 1)], 1944, 227),
  ([(2, 7), (23, 1)], 1408, 29),
  ([(5, 1), (19, 1), (31, 1)], 2160, 439),
  ([(2, 1), (3, 1), (491, 1)], 980, 7),
  ([(7, 1), (421, 1)], 2520, 36809),
  ([(2, 2), (11, 1), (67, 1)], 1320, 55697),
  ([(3, 1), (983, 1)], 1964, 7),
  ([(2, 1), (5, 2), (59, 1)], 1160, 19),
  ([(13, 1), (227, 1)], 2712, 9601),
  ([(2, 3), (3, 2), (41, 1)], 960, 23),
  ([(2953, 1)], 2952, 163),
  ([(2, 1), (7, 1), (211, 1)], 1260, 83),
  ([(3, 1), (5, 1), (197, 1)], 1568, 7),
  ([(2, 2), (739, 1)], 1476, 3767),
  ([(2957, 1)], 2956, 13),
  ([(2, 1), (3, 1), (17, 1), (29, 1)], 896, 7),
  ([(11, 1), (269, 1)], 2680, 37),
  ([(2, 4), (5, 1), (37, 1)], 1152, 137),
  ([(3, 2), (7, 1), (47, 1)], 1656, 157),
  ([(2, 1), (1481, 1)], 1480, 1522387),
  ([(2963, 1)], 2962, 5),
  ([(2, 2), (3, 1), (13, 1), (19, 1)], 864, 103),
  ([(5, 1), (593, 1)], 2368, 1181),
  ([(2, 1), (1483, 1)], 1482, 0),
  ([(3, 1), (23, 1), (43, 1)], 1848, 41),
  ([(2, 3), (7, 1), (53, 1)], 1248, 11),
  ([(2969, 1)], 2968, 13),
  ([(2, 1), (3, 3), (5, 1), (11, 1)], 720, 131),
  ([(2971, 1)], 2970, 5),
  ([(2, 2), (743, 1)], 1484, 181),
  ([(3, 1), (991, 1)], 1980, 44729),
  ([(2, 1), (1487, 1)], 1486, 0),
  ([(5, 2), (7, 1), (17, 1)], 1920, 701),
  ([(2, 5), (3, 1), (31, 1)], 960, 1307),
  ([(13, 1), (229, 1)], 2736, 0),
  ([(2, 1), (1489, 1)], 1488, 11),
  ([(3, 2), (331, 1)], 1980, 17),
  ([(2, 2), (5, 1), (149, 1)], 1184, 47),
  ([(11, 1), (271, 1)], 2700, 0),
  ([(2, 1), (3, 1), (7, 1), (71, 1)], 840, 19),
  ([(19, 1), (157, 1)], 2808, 709),
  ([(2, 3), (373, 1)], 1488, 421),
  ([(3, 1), (5, 1), (199, 1)], 1584, 1019),
  ([(2, 1), (1493, 1)], 1492, 311),
  ([(29, 1), (103, 1)], 2856, 97),
  ([(2, 2), (3, 2), (83, 1)], 984, 0),
  ([(7, 2), (61, 1)], 2520, 547),
  ([(2, 1), (5, 1), (13, 1), (23, 1)], 1056, 11),
  ([(3, 1), (997, 1)], 1992, 373),
  ([(2, 4), (11, 1), (17, 1)], 1280, 1213),
  ([(41, 1), (73, 1)], 2880, 3833),
  ([(2, 1), (3, 1), (499, 1)], 996, 53),
  ([(5, 1), (599, 1)], 2392, 11),
  ([(2, 2), (7, 1), (107, 1)], 1272, 347),
  ([(3, 4), (37, 1)], 1944, 0),
  ([(2, 1), (1499, 1)], 1498, 11),
  ([(2999, 1)], 2998, 5),
  ([(2, 3), (3, 1), (5, 3)], 800, 7)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem block29 : CompositeOn 2901 3001 :=
  checkBlock_sound 2901 rows29 (by decide +kernel)
    ⟨w2902, w2906, w2908, w2917, w2920, w2924, w2926, w2928, w2929, w2940, w2942, w2966, w2974,
     w2977, w2981, w2988, w2997, True.intro⟩

set_option maxRecDepth 100000 in
private def w3010 : FermatFails 2952 1008 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3012 : FermatFails 2950 1000 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3026 : FermatFails 2936 1408 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3044 : FermatFails 2918 1520 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3047 : FermatFails 2915 2760 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3049 : FermatFails 2913 3048 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3060 : FermatFails 2902 768 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3061 : FermatFails 2901 3060 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3078 : FermatFails 2884 972 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3085 : FermatFails 2877 2464 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3088 : FermatFails 2874 1536 := by decide +kernel

private def rows30 : List Row := [
  ([(3001, 1)], 3000, 67),
  ([(2, 1), (19, 1), (79, 1)], 1404, 1571),
  ([(3, 1), (7, 1), (11, 1), (13, 1)], 1440, 48409),
  ([(2, 2), (751, 1)], 1500, 1873),
  ([(5, 1), (601, 1)], 2400, 181),
  ([(2, 1), (3, 2), (167, 1)], 996, 263),
  ([(31, 1), (97, 1)], 2880, 383),
  ([(2, 6), (47, 1)], 1472, 181),
  ([(3, 1), (17, 1), (59, 1)], 1856, 7),
  ([(2, 1), (5, 1), (7, 1), (43, 1)], 1008, 0),
  ([(3011, 1)], 3010, 5),
  ([(2, 2), (3, 1), (251, 1)], 1000, 0),
  ([(23, 1), (131, 1)], 2860, 313),
  ([(2, 1), (11, 1), (137, 1)], 1360, 209441),
  ([(3, 2), (5, 1), (67, 1)], 1584, 349),
  ([(2, 3), (13, 1), (29, 1)], 1344, 31),
  ([(7, 1), (431, 1)], 2580, 53),
  ([(2, 1), (3, 1), (503, 1)], 1004, 7),
  ([(3019, 1)], 3018, 5),
  ([(2, 2), (5, 1), (151, 1)], 1200, 103),
  ([(3, 1), (19, 1), (53, 1)], 1872, 229),
  ([(2, 1), (1511, 1)], 1510, 521),
  ([(3023, 1)], 3022, 5),
  ([(2, 4), (3, 3), (7, 1)], 864, 3889),
  ([(5, 2), (11, 2)], 2200, 1060349),
  ([(2, 1), (17, 1), (89, 1)], 1408, 0),
  ([(3, 1), (1009, 1)], 2016, 2039),
  ([(2, 2), (757, 1)], 1512, 347),
  ([(13, 1), (233, 1)], 2784, 11),
  ([(2, 1), (3, 1), (5, 1), (101, 1)], 800, 7),
  ([(7, 1), (433, 1)], 2592, 530251),
  ([(2, 3), (379, 1)], 1512, 1888213),
  ([(3, 2), (337, 1)], 2016, 1944323),
  ([(2, 1), (37, 1), (41, 1)], 1440, 87671),
  ([(5, 1), (607, 1)], 2424, 97),
  ([(2, 2), (3, 1), (11, 1), (23, 1)], 880, 223),
  ([(3037, 1)], 3036, 2969059),
  ([(2, 1), (7, 2), (31, 1)], 1260, 5879),
  ([(3, 1), (1013, 1)], 2024, 7),
  ([(2, 5), (5, 1), (19, 1)], 1152, 761),
  ([(3041, 1)], 3040, 13),
  ([(2, 1), (3, 2), (13, 2)], 936, 29),
  ([(17, 1), (179, 1)], 2848, 1433),
  ([(2, 2), (761, 1)], 1520, 0),
  ([(3, 1), (5, 1), (7, 1), (29, 1)], 1344, 281),
  ([(2, 1), (1523, 1)], 1522, 47),
  ([(11, 1), (277, 1)], 2760, 0),
  ([(2, 3), (3, 1), (127, 1)], 1008, 11),
  ([(3049, 1)], 3048, 0),
  ([(2, 1), (5, 2), (61, 1)], 1200, 107),
  ([(3, 3), (113, 1)], 2016, 23),
  ([(2, 2), (7, 1), (109, 1)], 1296, 47),
  ([(43, 1), (71, 1)], 2940, 809),
  ([(2, 1), (3, 1), (509, 1)], 1016, 7),
  ([(5, 1), (13, 1), (47, 1)], 2208, 83857),
  ([(2, 4), (191, 1)], 1520, 29),
  ([(3, 1), (1019, 1)], 2036, 7),
  ([(2, 1), (11, 1), (139, 1)], 1380, 79),
  ([(7, 1), (19, 1), (23, 1)], 2376, 63799),
  ([(2, 2), (3, 2), (5, 1), (17, 1)], 768, 0),
  ([(3061, 1)], 3060, 0),
  ([(2, 1), (1531, 1)], 1530, 3761),
  ([(3, 1), (1021, 1)], 2040, 3889631),
  ([(2, 3), (383, 1)], 1528, 438769),
  ([(5, 1), (613, 1)], 2448, 2663),
  ([(2, 1), (3, 1), (7, 1), (73, 1)], 864, 31),
  ([(3067, 1)], 3066, 5),
  ([(2, 2), (13, 1), (59, 1)], 1392, 9923),
  ([(3, 2), (11, 1), (31, 1)], 1800, 53),
  ([(2, 1), (5, 1), (307, 1)], 1224, 67),
  ([(37, 1), (83, 1)], 2952, 317),
  ([(2, 10), (3, 1)], 1024, 29),
  ([(7, 1), (439, 1)], 2628, 29),
  ([(2, 1), (29, 1), (53, 1)], 1456, 399241),
  ([(3, 1), (5, 2), (41, 1)], 1600, 19),
  ([(2, 2), (769, 1)], 1536, 83),
  ([(17, 1), (181, 1)], 2880, 10687),
  ([(2, 1), (3, 4), (19, 1)], 972, 0),
  ([(3079, 1)], 3078, 5),
  ([(2, 3), (5, 1), (7, 1), (11, 1)], 960, 37),
  ([(3, 1), (13, 1), (79, 1)], 1872, 59),
  ([(2, 1), (23, 1), (67, 1)], 1452, 53327),
  ([(3083, 1)], 3082, 5),
  ([(2, 2), (3, 1), (257, 1)], 1024, 43627),
  ([(5, 1), (617, 1)], 2464, 0),
  ([(2, 1), (1543, 1)], 1542, 107),
  ([(3, 2), (7, 3)], 1764, 607),
  ([(2, 4), (193, 1)], 1536, 0),
  ([(3089, 1)], 3088, 13),
  ([(2, 1), (3, 1), (5, 1), (103, 1)], 816, 11),
  ([(11, 1), (281, 1)], 2800, 2113),
  ([(2, 2), (773, 1)], 1544, 769),
  ([(3, 1), (1031, 1)], 2060, 7),
  ([(2, 1), (7, 1), (13, 1), (17, 1)], 1152, 2617),
  ([(5, 1), (619, 1)], 2472, 11),
  ([(2, 3), (3, 2), (43, 1)], 1008, 6353),
  ([(19, 1), (163, 1)], 2916, 2099),
  ([(2, 1), (1549, 1)], 1548, 11),
  ([(3, 1), (1033, 1)], 2064, 11),
  ([(2, 2), (5, 2), (31, 1)], 1200, 173)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem block30 : CompositeOn 3001 3101 :=
  checkBlock_sound 3001 rows30 (by decide +kernel)
    ⟨w3010, w3012, w3026, w3044, w3047, w3049, w3060, w3061, w3078, w3085, w3088, True.intro⟩

set_option maxRecDepth 100000 in
private def w3107 : FermatFails 2855 2856 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3109 : FermatFails 2853 3108 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3117 : FermatFails 2845 2076 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3127 : FermatFails 2835 3016 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3132 : FermatFails 2830 1008 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3133 : FermatFails 2829 2880 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3135 : FermatFails 2827 1440 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3140 : FermatFails 2822 1248 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3142 : FermatFails 2820 1570 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3150 : FermatFails 2812 720 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3165 : FermatFails 2797 1680 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3172 : FermatFails 2790 1440 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3197 : FermatFails 2765 3036 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3200 : FermatFails 2762 1280 := by decide +kernel

private def rows31 : List Row := [
  ([(7, 1), (443, 1)], 2652, 419),
  ([(2, 1), (3, 1), (11, 1), (47, 1)], 920, 7),
  ([(29, 1), (107, 1)], 2968, 37),
  ([(2, 5), (97, 1)], 1536, 383),
  ([(3, 3), (5, 1), (23, 1)], 1584, 6997),
  ([(2, 1), (1553, 1)], 1552, 16871),
  ([(13, 1), (239, 1)], 2856, 0),
  ([(2, 2), (3, 1), (7, 1), (37, 1)], 864, 3201409),
  ([(3109, 1)], 3108, 0),
  ([(2, 1), (5, 1), (311, 1)], 1240, 839),
  ([(3, 1), (17, 1), (61, 1)], 1920, 23),
  ([(2, 3), (389, 1)], 1552, 120103),
  ([(11, 1), (283, 1)], 2820, 228103),
  ([(2, 1), (3, 2), (173, 1)], 1032, 563),
  ([(5, 1), (7, 1), (89, 1)], 2112, 11),
  ([(2, 2), (19, 1), (41, 1)], 1440, 104729),
  ([(3, 1), (1039, 1)], 2076, 0),
  ([(2, 1), (1559, 1)], 1558, 11),
  ([(3119, 1)], 3118, 5),
  ([(2, 4), (3, 1), (5, 1), (13, 1)], 768, 6904901),
  ([(3121, 1)], 3120, 385859),
  ([(2, 1), (7, 1), (223, 1)], 1332, 8741),
  ([(3, 2), (347, 1)], 2076, 17),
  ([(2, 2), (11, 1), (71, 1)], 1400, 21179),
  ([(5, 5)], 2500, 13),
  ([(2, 1), (3, 1), (521, 1)], 1040, 7),
  ([(53, 1), (59, 1)], 3016, 0),
  ([(2, 3), (17, 1), (23, 1)], 1408, 11),
  ([(3, 1), (7, 1), (149, 1)], 1776, 2113),
  ([(2, 1), (5, 1), (313, 1)], 1248, 198083),
  ([(31, 1), (101, 1)], 3000, 97),
  ([(2, 2), (3, 3), (29, 1)], 1008, 0),
  ([(13, 1), (241, 1)], 2880, 0),
  ([(2, 1), (1567, 1)], 1566, 1344509),
  ([(3, 1), (5, 1), (11, 1), (19, 1)], 1440, 0),
  ([(2, 6), (7, 2)], 1344, 31),
  ([(3137, 1)], 3136, 13),
  ([(2, 1), (3, 1), (523, 1)], 1044, 61),
  ([(43, 1), (73, 1)], 3024, 11),
  ([(2, 2), (5, 1), (157, 1)], 1248, 0),
  ([(3, 2), (349, 1)], 2088, 23),
  ([(2, 1), (1571, 1)], 1570, 0),
  ([(7, 1), (449, 1)], 2688, 139),
  ([(2, 3), (3, 1), (131, 1)], 1040, 7),
  ([(5, 1), (17, 1), (37, 1)], 2304, 24029),
  ([(2, 1), (11, 2), (13, 1)], 1320, 2459),
  ([(3, 1), (1049, 1)], 2096, 7),
  ([(2, 2), (787, 1)], 1572, 443),
  ([(47, 1), (67, 1)], 3036, 743),
  ([(2, 1), (3, 2), (5, 2), (7, 1)], 720, 0),
  ([(23, 1), (137, 1)], 2992, 503),
  ([(2, 4), (197, 1)], 1568, 419),
  ([(3, 1), (1051, 1)], 2100, 163),
  ([(2, 1), (19, 1), (83, 1)], 1476, 127),
  ([(5, 1), (631, 1)], 2520, 364129),
  ([(2, 2), (3, 1), (263, 1)], 1048, 19),
  ([(7, 1), (11, 1), (41, 1)], 2400, 587),
  ([(2, 1), (1579, 1)], 1578, 11),
  ([(3, 5), (13, 1)], 1944, 11),
  ([(2, 3), (5, 1), (79, 1)], 1248, 563),
  ([(29, 1), (109, 1)], 3024, 31),
  ([(2, 1), (3, 1), (17, 1), (31, 1)], 960, 59),
  ([(3163, 1)], 3162, 5),
  ([(2, 2), (7, 1), (113, 1)], 1344, 191),
  ([(3, 1), (5, 1), (211, 1)], 1680, 0),
  ([(2, 1), (1583, 1)], 1582, 1520989),
  ([(3167, 1)], 3166, 5),
  ([(2, 5), (3, 2), (11, 1)], 960, 29),
  ([(3169, 1)], 3168, 54917),
  ([(2, 1), (5, 1), (317, 1)], 1264, 67),
  ([(3, 1), (7, 1), (151, 1)], 1800, 39313),
  ([(2, 2), (13, 1), (61, 1)], 1440, 0),
  ([(19, 1), (167, 1)], 2988, 47),
  ([(2, 1), (3, 1), (23, 2)], 1012, 19),
  ([(5, 2), (127, 1)], 2520, 179),
  ([(2, 3), (397, 1)], 1584, 31),
  ([(3, 2), (353, 1)], 2112, 19),
  ([(2, 1), (7, 1), (227, 1)], 1356, 47),
  ([(11, 1), (17, 2)], 2720, 53),
  ([(2, 2), (3, 1), (5, 1), (53, 1)], 832, 2540261),
  ([(3181, 1)], 3180, 9342353),
  ([(2, 1), (37, 1), (43, 1)], 1512, 3401449),
  ([(3, 1), (1061, 1)], 2120, 7),
  ([(2, 4), (199, 1)], 1584, 29),
  ([(5, 1), (7, 2), (13, 1)], 2016, 2791),
  ([(2, 1), (3, 3), (59, 1)], 1044, 31),
  ([(3187, 1)], 3186, 5),
  ([(2, 2), (797, 1)], 1592, 92413),
  ([(3, 1), (1063, 1)], 2124, 11),
  ([(2, 1), (5, 1), (11, 1), (29, 1)], 1120, 269473),
  ([(3191, 1)], 3190, 5),
  ([(2, 3), (3, 1), (7, 1), (19, 1)], 864, 67),
  ([(31, 1), (103, 1)], 3060, 1154563),
  ([(2, 1), (1597, 1)], 1596, 599087),
  ([(3, 2), (5, 1), (71, 1)], 1680, 19),
  ([(2, 2), (17, 1), (47, 1)], 1472, 23),
  ([(23, 1), (139, 1)], 3036, 0),
  ([(2, 1), (3, 1), (13, 1), (41, 1)], 960, 919),
  ([(7, 1), (457, 1)], 2736, 67),
  ([(2, 7), (5, 2)], 1280, 0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem block31 : CompositeOn 3101 3201 :=
  checkBlock_sound 3101 rows31 (by decide +kernel)
    ⟨w3107, w3109, w3117, w3127, w3132, w3133, w3135, w3140, w3142, w3150, w3165, w3172, w3197,
     w3200, True.intro⟩

set_option maxRecDepth 100000 in
private def w3201 : FermatFails 2761 1920 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3208 : FermatFails 2754 1600 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3212 : FermatFails 2750 1440 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3213 : FermatFails 2749 1728 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3214 : FermatFails 2748 1606 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3223 : FermatFails 2739 2920 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3226 : FermatFails 2736 1612 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3239 : FermatFails 2723 3120 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3242 : FermatFails 2720 1620 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3246 : FermatFails 2716 1080 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3252 : FermatFails 2710 1080 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3256 : FermatFails 2706 1440 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3258 : FermatFails 2704 1080 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3266 : FermatFails 2696 1540 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3274 : FermatFails 2688 1636 := by decide +kernel

private def rows32 : List Row := [
  ([(3, 1), (11, 1), (97, 1)], 1920, 0),
  ([(2, 1), (1601, 1)], 1600, 367),
  ([(3203, 1)], 3202, 5),
  ([(2, 2), (3, 2), (89, 1)], 1056, 61),
  ([(5, 1), (641, 1)], 2560, 8191),
  ([(2, 1), (7, 1), (229, 1)], 1368, 250703),
  ([(3, 1), (1069, 1)], 2136, 3187),
  ([(2, 3), (401, 1)], 1600, 0),
  ([(3209, 1)], 3208, 13),
  ([(2, 1), (3, 1), (5, 1), (107, 1)], 848, 7),
  ([(13, 2), (19, 1)], 2808, 257),
  ([(2, 2), (11, 1), (73, 1)], 1440, 0),
  ([(3, 3), (7, 1), (17, 1)], 1728, 0),
  ([(2, 1), (1607, 1)], 1606, 0),
  ([(5, 1), (643, 1)], 2568, 32429),
  ([(2, 4), (3, 1), (67, 1)], 1056, 19),
  ([(3217, 1)], 3216, 59),
  ([(2, 1), (1609, 1)], 1608, 11),
  ([(3, 1), (29, 1), (37, 1)], 2016, 3217),
  ([(2, 2), (5, 1), (7, 1), (23, 1)], 1056, 11),
  ([(3221, 1)], 3220, 13),
  ([(2, 1), (3, 2), (179, 1)], 1068, 277157),
  ([(11, 1), (293, 1)], 2920, 0),
  ([(2, 3), (13, 1), (31, 1)], 1440, 1031),
  ([(3, 1), (5, 2), (43, 1)], 1680, 1021),
  ([(2, 1), (1613, 1)], 1612, 0),
  ([(7, 1), (461, 1)], 2760, 97),
  ([(2, 2), (3, 1), (269, 1)], 1072, 449),
  ([(3229, 1)], 3228, 3697),
  ([(2, 1), (5, 1), (17, 1), (19, 1)], 1152, 1301),
  ([(3, 2), (359, 1)], 2148, 19),
  ([(2, 5), (101, 1)], 1600, 47),
  ([(53, 1), (61, 1)], 3120, 6277),
  ([(2, 1), (3, 1), (7, 2), (11, 1)], 840, 19),
  ([(5, 1), (647, 1)], 2584, 2351),
  ([(2, 2), (809, 1)], 1616, 3853),
  ([(3, 1), (13, 1), (83, 1)], 1968, 811),
  ([(2, 1), (1619, 1)], 1618, 11),
  ([(41, 1), (79, 1)], 3120, 0),
  ([(2, 3), (3, 4), (5, 1)], 864, 389),
  ([(7, 1), (463, 1)], 2772, 71),
  ([(2, 1), (1621, 1)], 1620, 0),
  ([(3, 1), (23, 1), (47, 1)], 2024, 7),
  ([(2, 2), (811, 1)], 1620, 739),
  ([(5, 1), (11, 1), (59, 1)], 2320, 13),
  ([(2, 1), (3, 1), (541, 1)], 1080, 0),
  ([(17, 1), (191, 1)], 3040, 37),
  ([(2, 4), (7, 1), (29, 1)], 1344, 137),
  ([(3, 2), (19, 2)], 2052, 41),
  ([(2, 1), (5, 3), (13, 1)], 1200, 17977),
  ([(3251, 1)], 3250, 5),
  ([(2, 2), (3, 1), (271, 1)], 1080, 0),
  ([(3253, 1)], 3252, 53),
  ([(2, 1), (1627, 1)], 1626, 137),
  ([(3, 1), (5, 1), (7, 1), (31, 1)], 1440, 23),
  ([(2, 3), (11, 1), (37, 1)], 1440, 0),
  ([(3257, 1)], 3256, 13),
  ([(2, 1), (3, 2), (181, 1)], 1080, 0),
  ([(3259, 1)], 3258, 5),
  ([(2, 2), (5, 1), (163, 1)], 1296, 11),
  ([(3, 1), (1087, 1)], 2172, 53),
  ([(2, 1), (7, 1), (233, 1)], 1392, 3911),
  ([(13, 1), (251, 1)], 3000, 1923917),
  ([(2, 6), (3, 1), (17, 1)], 1024, 1409),
  ([(5, 1), (653, 1)], 2608, 1287491),
  ([(2, 1), (23, 1), (71, 1)], 1540, 0),
  ([(3, 3), (11, 2)], 1980, 17),
  ([(2, 2), (19, 1), (43, 1)], 1512, 229),
  ([(7, 1), (467, 1)], 2796, 29),
  ([(2, 1), (3, 1), (5, 1), (109, 1)], 864, 103),
  ([(3271, 1)], 3270, 5),
  ([(2, 3), (409, 1)], 1632, 308467),
  ([(3, 1), (1091, 1)], 2180, 7),
  ([(2, 1), (1637, 1)], 1636, 0),
  ([(5, 2), (131, 1)], 2600, 257),
  ([(2, 2), (3, 2), (7, 1), (13, 1)], 864, 23),
  ([(29, 1), (113, 1)], 3136, 199),
  ([(2, 1), (11, 1), (149, 1)], 1480, 3799897),
  ([(3, 1), (1093, 1)], 2184, 11),
  ([(2, 4), (5, 1), (41, 1)], 1280, 103),
  ([(17, 1), (193, 1)], 3072, 3769),
  ([(2, 1), (3, 1), (547, 1)], 1092, 23),
  ([(7, 2), (67, 1)], 2772, 17),
  ([(2, 2), (821, 1)], 1640, 19),
  ([(3, 2), (5, 1), (73, 1)], 1728, 83),
  ([(2, 1), (31, 1), (53, 1)], 1560, 29),
  ([(19, 1), (173, 1)], 3096, 3217),
  ([(2, 3), (3, 1), (137, 1)], 1088, 7),
  ([(11, 1), (13, 1), (23, 1)], 2640, 10651),
  ([(2, 1), (5, 1), (7, 1), (47, 1)], 1104, 38767),
  ([(3, 1), (1097, 1)], 2192, 7),
  ([(2, 2), (823, 1)], 1644, 653),
  ([(37, 1), (89, 1)], 3168, 83),
  ([(2, 1), (3, 3), (61, 1)], 1080, 809),
  ([(5, 1), (659, 1)], 2632, 11),
  ([(2, 5), (103, 1)], 1632, 67),
  ([(3, 1), (7, 1), (157, 1)], 1872, 29),
  ([(2, 1), (17, 1), (97, 1)], 1536, 647),
  ([(3299, 1)], 3298, 5),
  ([(2, 2), (3, 1), (5, 2), (11, 1)], 800, 7)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem block32 : CompositeOn 3201 3301 :=
  checkBlock_sound 3201 rows32 (by decide +kernel)
    ⟨w3201, w3208, w3212, w3213, w3214, w3223, w3226, w3239, w3242, w3246, w3252, w3256, w3258,
     w3266, w3274, True.intro⟩

set_option maxRecDepth 100000 in
private def w3301 : FermatFails 2661 3300 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3302 : FermatFails 2660 1512 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3303 : FermatFails 2659 2196 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3305 : FermatFails 2657 2640 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3308 : FermatFails 2654 1652 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3311 : FermatFails 2651 2520 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3322 : FermatFails 2640 1500 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3326 : FermatFails 2636 1662 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3330 : FermatFails 2632 864 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3332 : FermatFails 2630 1344 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3337 : FermatFails 2625 3220 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3340 : FermatFails 2622 1328 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3341 : FermatFails 2621 3072 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3345 : FermatFails 2617 1776 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3346 : FermatFails 2616 1428 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3348 : FermatFails 2614 1080 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3353 : FermatFails 2609 2868 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3364 : FermatFails 2598 1624 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3365 : FermatFails 2597 2688 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3366 : FermatFails 2596 960 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3388 : FermatFails 2574 1320 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3394 : FermatFails 2568 1696 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3400 : FermatFails 2562 1280 := by decide +kernel

private def rows33 : List Row := [
  ([(3301, 1)], 3300, 0),
  ([(2, 1), (13, 1), (127, 1)], 1512, 0),
  ([(3, 2), (367, 1)], 2196, 0),
  ([(2, 3), (7, 1), (59, 1)], 1392, 17203),
  ([(5, 1), (661, 1)], 2640, 0),
  ([(2, 1), (3, 1), (19, 1), (29, 1)], 1008, 229),
  ([(3307, 1)], 3306, 5),
  ([(2, 2), (827, 1)], 1652, 0),
  ([(3, 1), (1103, 1)], 2204, 7),
  ([(2, 1), (5, 1), (331, 1)], 1320, 167),
  ([(7, 1), (11, 1), (43, 1)], 2520, 0),
  ([(2, 4), (3, 2), (23, 1)], 1056, 79423),
  ([(3313, 1)], 3312, 479),
  ([(2, 1), (1657, 1)], 1656, 12541),
  ([(3, 1), (5, 1), (13, 1), (17, 1)], 1536, 2129),
  ([(2, 2), (829, 1)], 1656, 4079),
  ([(31, 1), (107, 1)], 3180, 428231),
  ([(2, 1), (3, 1), (7, 1), (79, 1)], 936, 241739),
  ([(3319, 1)], 3318, 5),
  ([(2, 3), (5, 1), (83, 1)], 1312, 272191),
  ([(3, 4), (41, 1)], 2160, 281),
  ([(2, 1), (11, 1), (151, 1)], 1500, 0),
  ([(3323, 1)], 3322, 5),
  ([(2, 2), (3, 1), (277, 1)], 1104, 389),
  ([(5, 2), (7, 1), (19, 1)], 2160, 23),
  ([(2, 1), (1663, 1)], 1662, 0),
  ([(3, 1), (1109, 1)], 2216, 7),
  ([(2, 8), (13, 1)], 1536, 119159),
  ([(3329, 1)], 3328, 13),
  ([(2, 1), (3, 2), (5, 1), (37, 1)], 864, 0),
  ([(3331, 1)], 3330, 5),
  ([(2, 2), (7, 2), (17, 1)], 1344, 0),
  ([(3, 1), (11, 1), (101, 1)], 2000, 7),
  ([(2, 1), (1667, 1)], 1666, 1163),
  ([(5, 1), (23, 1), (29, 1)], 2464, 71),
  ([(2, 3), (3, 1), (139, 1)], 1104, 23),
  ([(47, 1), (71, 1)], 3220, 0),
  ([(2, 1), (1669, 1)], 1668, 11),
  ([(3, 2), (7, 1), (53, 1)], 1872, 65537),
  ([(2, 2), (5, 1), (167, 1)], 1328, 0),
  ([(13, 1), (257, 1)], 3072, 0),
  ([(2, 1), (3, 1), (557, 1)], 1112, 7),
  ([(3343, 1)], 3342, 5),
  ([(2, 4), (11, 1), (19, 1)], 1440, 67153),
  ([(3, 1), (5, 1), (223, 1)], 1776, 0),
  ([(2, 1), (7, 1), (239, 1)], 1428, 0),
  ([(3347, 1)], 3346, 5),
  ([(2, 2), (3, 3), (31, 1)], 1080, 0),
  ([(17, 1), (197, 1)], 3136, 28081),
  ([(2, 1), (5, 2), (67, 1)], 1320, 71),
  ([(3, 1), (1117, 1)], 2232, 233),
  ([(2, 3), (419, 1)], 1672, 24043),
  ([(7, 1), (479, 1)], 2868, 0),
  ([(2, 1), (3, 1), (13, 1), (43, 1)], 1008, 155707),
  ([(5, 1), (11, 1), (61, 1)], 2400, 131),
  ([(2, 2), (839, 1)], 1676, 19),
  ([(3, 2), (373, 1)], 2232, 127),
  ([(2, 1), (23, 1), (73, 1)], 1584, 281),
  ([(3359, 1)], 3358, 5),
  ([(2, 5), (3, 1), (5, 1), (7, 1)], 768, 19),
  ([(3361, 1)], 3360, 373),
  ([(2, 1), (41, 2)], 1640, 97),
  ([(3, 1), (19, 1), (59, 1)], 2088, 5119),
  ([(2, 2), (29, 2)], 1624, 0),
  ([(5, 1), (673, 1)], 2688, 0),
  ([(2, 1), (3, 2), (11, 1), (17, 1)], 960, 0),
  ([(7, 1), (13, 1), (37, 1)], 2592, 1026481),
  ([(2, 3), (421, 1)], 1680, 37),
  ([(3, 1), (1123, 1)], 2244, 11),
  ([(2, 1), (5, 1), (337, 1)], 1344, 71),
  ([(3371, 1)], 3370, 5),
  ([(2, 2), (3, 1), (281, 1)], 1120, 19),
  ([(3373, 1)], 3372, 6466627),
  ([(2, 1), (7, 1), (241, 1)], 1440, 142159),
  ([(3, 3), (5, 3)], 1800, 2837),
  ([(2, 4), (211, 1)], 1680, 7603),
  ([(11, 1), (307, 1)], 3060, 157),
  ([(2, 1), (3, 1), (563, 1)], 1124, 7),
  ([(31, 1), (109, 1)], 3240, 131),
  ([(2, 2), (5, 1), (13, 2)], 1248, 29),
  ([(3, 1), (7, 2), (23, 1)], 1848, 359),
  ([(2, 1), (19, 1), (89, 1)], 1584, 1487),
  ([(17, 1), (199, 1)], 3168, 71),
  ([(2, 3), (3, 2), (47, 1)], 1104, 769),
  ([(5, 1), (677, 1)], 2704, 347),
  ([(2, 1), (1693, 1)], 1692, 523),
  ([(3, 1), (1129, 1)], 2256, 389),
  ([(2, 2), (7, 1), (11, 2)], 1320, 0),
  ([(3389, 1)], 3388, 13),
  ([(2, 1), (3, 1), (5, 1), (113, 1)], 896, 7),
  ([(3391, 1)], 3390, 5),
  ([(2, 6), (53, 1)], 1664, 23),
  ([(3, 2), (13, 1), (29, 1)], 2016, 32173),
  ([(2, 1), (1697, 1)], 1696, 0),
  ([(5, 1), (7, 1), (97, 1)], 2304, 137),
  ([(2, 2), (3, 1), (283, 1)], 1128, 19),
  ([(43, 1), (79, 1)], 3276, 367),
  ([(2, 1), (1699, 1)], 1698, 11),
  ([(3, 1), (11, 1), (103, 1)], 2040, 22963),
  ([(2, 3), (5, 2), (17, 1)], 1280, 0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem block33 : CompositeOn 3301 3401 :=
  checkBlock_sound 3301 rows33 (by decide +kernel)
    ⟨w3301, w3302, w3303, w3305, w3308, w3311, w3322, w3326, w3330, w3332, w3337, w3340, w3341,
     w3345, w3346, w3348, w3353, w3364, w3365, w3366, w3388, w3394, w3400, True.intro⟩

set_option maxRecDepth 100000 in
private def w3409 : FermatFails 2553 2916 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3412 : FermatFails 2550 1704 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3429 : FermatFails 2533 2268 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3436 : FermatFails 2526 1716 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3437 : FermatFails 2525 2940 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3446 : FermatFails 2516 1722 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3452 : FermatFails 2510 1724 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3464 : FermatFails 2498 1728 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3466 : FermatFails 2496 1732 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3474 : FermatFails 2488 1152 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3481 : FermatFails 2481 3422 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3487 : FermatFails 2475 3160 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3494 : FermatFails 2468 1746 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3497 : FermatFails 2465 3216 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3500 : FermatFails 2462 1200 := by decide +kernel

private def rows34 : List Row := [
  ([(19, 1), (179, 1)], 3204, 31),
  ([(2, 1), (3, 5), (7, 1)], 972, 23),
  ([(41, 1), (83, 1)], 3280, 19301),
  ([(2, 2), (23, 1), (37, 1)], 1584, 3677),
  ([(3, 1), (5, 1), (227, 1)], 1808, 7),
  ([(2, 1), (13, 1), (131, 1)], 1560, 59),
  ([(3407, 1)], 3406, 5),
  ([(2, 4), (3, 1), (71, 1)], 1120, 19),
  ([(7, 1), (487, 1)], 2916, 0),
  ([(2, 1), (5, 1), (11, 1), (31, 1)], 1200, 857),
  ([(3, 2), (379, 1)], 2268, 17),
  ([(2, 2), (853, 1)], 1704, 0),
  ([(3413, 1)], 3412, 13),
  ([(2, 1), (3, 1), (569, 1)], 1136, 7),
  ([(5, 1), (683, 1)], 2728, 25183),
  ([(2, 3), (7, 1), (61, 1)], 1440, 419),
  ([(3, 1), (17, 1), (67, 1)], 2112, 103),
  ([(2, 1), (1709, 1)], 1708, 11),
  ([(13, 1), (263, 1)], 3144, 11),
  ([(2, 2), (3, 2), (5, 1), (19, 1)], 864, 233),
  ([(11, 1), (311, 1)], 3100, 163),
  ([(2, 1), (29, 1), (59, 1)], 1624, 68219),
  ([(3, 1), (7, 1), (163, 1)], 1944, 18757),
  ([(2, 5), (107, 1)], 1696, 167),
  ([(5, 2), (137, 1)], 2720, 23),
  ([(2, 1), (3, 1), (571, 1)], 1140, 29),
  ([(23, 1), (149, 1)], 3256, 37),
  ([(2, 2), (857, 1)], 1712, 19),
  ([(3, 3), (127, 1)], 2268, 0),
  ([(2, 1), (5, 1), (7, 3)], 1176, 11),
  ([(47, 1), (73, 1)], 3312, 8179),
  ([(2, 3), (3, 1), (11, 1), (13, 1)], 960, 6799517),
  ([(3433, 1)], 3432, 233),
  ([(2, 1), (17, 1), (101, 1)], 1600, 1667629),
  ([(3, 1), (5, 1), (229, 1)], 1824, 113),
  ([(2, 2), (859, 1)], 1716, 0),
  ([(7, 1), (491, 1)], 2940, 0),
  ([(2, 1), (3, 2), (191, 1)], 1140, 1973),
  ([(19, 1), (181, 1)], 3240, 53),
  ([(2, 4), (5, 1), (43, 1)], 1344, 67),
  ([(3, 1), (31, 1), (37, 1)], 2160, 83),
  ([(2, 1), (1721, 1)], 1720, 199),
  ([(11, 1), (313, 1)], 3120, 107791),
  ([(2, 2), (3, 1), (7, 1), (41, 1)], 960, 158231),
  ([(5, 1), (13, 1), (53, 1)], 2496, 67),
  ([(2, 1), (1723, 1)], 1722, 0),
  ([(3, 2), (383, 1)], 2292, 19),
  ([(2, 3), (431, 1)], 1720, 2393),
  ([(3449, 1)], 3448, 13),
  ([(2, 1), (3, 1), (5, 2), (23, 1)], 880, 193),
  ([(7, 1), (17, 1), (29, 1)], 2688, 467),
  ([(2, 2), (863, 1)], 1724, 0),
  ([(3, 1), (1151, 1)], 2300, 7),
  ([(2, 1), (11, 1), (157, 1)], 1560, 29),
  ([(5, 1), (691, 1)], 2760, 101),
  ([(2, 7), (3, 3)], 1152, 373),
  ([(3457, 1)], 3456, 1709),
  ([(2, 1), (7, 1), (13, 1), (19, 1)], 1296, 11369),
  ([(3, 1), (1153, 1)], 2304, 11),
  ([(2, 2), (5, 1), (173, 1)], 1376, 11),
  ([(3461, 1)], 3460, 13),
  ([(2, 1), (3, 1), (577, 1)], 1152, 53),
  ([(3463, 1)], 3462, 5),
  ([(2, 3), (433, 1)], 1728, 0),
  ([(3, 2), (5, 1), (7, 1), (11, 1)], 1440, 2267),
  ([(2, 1), (1733, 1)], 1732, 0),
  ([(3467, 1)], 3466, 5),
  ([(2, 2), (3, 1), (17, 2)], 1088, 7),
  ([(3469, 1)], 3468, 23),
  ([(2, 1), (5, 1), (347, 1)], 1384, 449),
  ([(3, 1), (13, 1), (89, 1)], 2112, 1297),
  ([(2, 4), (7, 1), (31, 1)], 1440, 263),
  ([(23, 1), (151, 1)], 3300, 113),
  ([(2, 1), (3, 2), (193, 1)], 1152, 0),
  ([(5, 2), (139, 1)], 2760, 23),
  ([(2, 2), (11, 1), (79, 1)], 1560, 127),
  ([(3, 1), (19, 1), (61, 1)], 2160, 8353),
  ([(2, 1), (37, 1), (47, 1)], 1656, 26863),
  ([(7, 2), (71, 1)], 2940, 797),
  ([(2, 3), (3, 1), (5, 1), (29, 1)], 896, 7),
  ([(59, 2)], 3422, 0),
  ([(2, 1), (1741, 1)], 1740, 947),
  ([(3, 4), (43, 1)], 2268, 17),
  ([(2, 2), (13, 1), (67, 1)], 1584, 71),
  ([(5, 1), (17, 1), (41, 1)], 2560, 13),
  ([(2, 1), (3, 1), (7, 1), (83, 1)], 984, 19),
  ([(11, 1), (317, 1)], 3160, 0),
  ([(2, 5), (109, 1)], 1728, 11),
  ([(3, 1), (1163, 1)], 2324, 7),
  ([(2, 1), (5, 1), (349, 1)], 1392, 83),
  ([(3491, 1)], 3490, 5),
  ([(2, 2), (3, 2), (97, 1)], 1152, 8297909),
  ([(7, 1), (499, 1)], 2988, 61),
  ([(2, 1), (1747, 1)], 1746, 0),
  ([(3, 1), (5, 1), (233, 1)], 1856, 7),
  ([(2, 3), (19, 1), (23, 1)], 1584, 31),
  ([(13, 1), (269, 1)], 3216, 0),
  ([(2, 1), (3, 1), (11, 1), (53, 1)], 1040, 7),
  ([(3499, 1)], 3498, 5),
  ([(2, 2), (5, 3), (7, 1)], 1200, 0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem block34 : CompositeOn 3401 3501 :=
  checkBlock_sound 3401 rows34 (by decide +kernel)
    ⟨w3409, w3412, w3429, w3436, w3437, w3446, w3452, w3464, w3466, w3474, w3481, w3487, w3494,
     w3497, w3500, True.intro⟩

set_option maxRecDepth 100000 in
private def w3502 : FermatFails 2460 1632 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3503 : FermatFails 2459 3360 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3507 : FermatFails 2455 1992 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3509 : FermatFails 2453 3080 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3510 : FermatFails 2452 864 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3513 : FermatFails 2449 2340 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3514 : FermatFails 2448 1500 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3524 : FermatFails 2438 1760 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3526 : FermatFails 2436 1680 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3532 : FermatFails 2430 1764 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3534 : FermatFails 2428 1080 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3536 : FermatFails 2426 1536 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3565 : FermatFails 2397 2640 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3573 : FermatFails 2389 2376 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3582 : FermatFails 2380 1188 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3589 : FermatFails 2373 3456 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3592 : FermatFails 2370 1792 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3596 : FermatFails 2366 1680 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3597 : FermatFails 2365 2160 := by decide +kernel

private def rows35 : List Row := [
  ([(3, 2), (389, 1)], 2328, 19),
  ([(2, 1), (17, 1), (103, 1)], 1632, 0),
  ([(31, 1), (113, 1)], 3360, 0),
  ([(2, 4), (3, 1), (73, 1)], 1152, 137),
  ([(5, 1), (701, 1)], 2800, 197),
  ([(2, 1), (1753, 1)], 1752, 47),
  ([(3, 1), (7, 1), (167, 1)], 1992, 0),
  ([(2, 2), (877, 1)], 1752, 419),
  ([(11, 2), (29, 1)], 3080, 0),
  ([(2, 1), (3, 3), (5, 1), (13, 1)], 864, 0),
  ([(3511, 1)], 3510, 5),
  ([(2, 3), (439, 1)], 1752, 37),
  ([(3, 1), (1171, 1)], 2340, 0),
  ([(2, 1), (7, 1), (251, 1)], 1500, 0),
  ([(5, 1), (19, 1), (37, 1)], 2592, 11),
  ([(2, 2), (3, 1), (293, 1)], 1168, 55333),
  ([(3517, 1)], 3516, 23831),
  ([(2, 1), (1759, 1)], 1758, 11),
  ([(3, 2), (17, 1), (23, 1)], 2112, 19),
  ([(2, 6), (5, 1), (11, 1)], 1280, 6829),
  ([(7, 1), (503, 1)], 3012, 1447),
  ([(2, 1), (3, 1), (587, 1)], 1172, 7),
  ([(13, 1), (271, 1)], 3240, 3019),
  ([(2, 2), (881, 1)], 1760, 0),
  ([(3, 1), (5, 2), (47, 1)], 1840, 127),
  ([(2, 1), (41, 1), (43, 1)], 1680, 0),
  ([(3527, 1)], 3526, 5),
  ([(2, 3), (3, 2), (7, 2)], 1008, 11),
  ([(3529, 1)], 3528, 67),
  ([(2, 1), (5, 1), (353, 1)], 1408, 617),
  ([(3, 1), (11, 1), (107, 1)], 2120, 7),
  ([(2, 2), (883, 1)], 1764, 0),
  ([(3533, 1)], 3532, 13),
  ([(2, 1), (3, 1), (19, 1), (31, 1)], 1080, 0),
  ([(5, 1), (7, 1), (101, 1)], 2400, 47),
  ([(2, 4), (13, 1), (17, 1)], 1536, 0),
  ([(3, 3), (131, 1)], 2340, 6217),
  ([(2, 1), (29, 1), (61, 1)], 1680, 1283173),
  ([(3539, 1)], 3538, 5),
  ([(2, 2), (3, 1), (5, 1), (59, 1)], 928, 501229),
  ([(3541, 1)], 3540, 47),
  ([(2, 1), (7, 1), (11, 1), (23, 1)], 1320, 131),
  ([(3, 1), (1181, 1)], 2360, 7),
  ([(2, 3), (443, 1)], 1768, 67),
  ([(5, 1), (709, 1)], 2832, 11),
  ([(2, 1), (3, 2), (197, 1)], 1176, 463),
  ([(3547, 1)], 3546, 5),
  ([(2, 2), (887, 1)], 1772, 307),
  ([(3, 1), (7, 1), (13, 2)], 1872, 29),
  ([(2, 1), (5, 2), (71, 1)], 1400, 2141),
  ([(53, 1), (67, 1)], 3432, 47),
  ([(2, 5), (3, 1), (37, 1)], 1152, 11941),
  ([(11, 1), (17, 1), (19, 1)], 2880, 431),
  ([(2, 1), (1777, 1)], 1776, 3691),
  ([(3, 2), (5, 1), (79, 1)], 1872, 11),
  ([(2, 2), (7, 1), (127, 1)], 1512, 53),
  ([(3557, 1)], 3556, 13),
  ([(2, 1), (3, 1), (593, 1)], 1184, 7),
  ([(3559, 1)], 3558, 5),
  ([(2, 3), (5, 1), (89, 1)], 1408, 29),
  ([(3, 1), (1187, 1)], 2372, 7),
  ([(2, 1), (13, 1), (137, 1)], 1632, 1283),
  ([(7, 1), (509, 1)], 3048, 97),
  ([(2, 2), (3, 4), (11, 1)], 1080, 191),
  ([(5, 1), (23, 1), (31, 1)], 2640, 0),
  ([(2, 1), (1783, 1)], 1782, 587),
  ([(3, 1), (29, 1), (41, 1)], 2240, 7),
  ([(2, 4), (223, 1)], 1776, 6701),
  ([(43, 1), (83, 1)], 3444, 11),
  ([(2, 1), (3, 1), (5, 1), (7, 1), (17, 1)], 768, 23),
  ([(3571, 1)], 3570, 5),
  ([(2, 2), (19, 1), (47, 1)], 1656, 664693),
  ([(3, 2), (397, 1)], 2376, 0),
  ([(2, 1), (1787, 1)], 1786, 4397),
  ([(5, 2), (11, 1), (13, 1)], 2400, 9560389),
  ([(2, 3), (3, 1), (149, 1)], 1184, 7),
  ([(7, 2), (73, 1)], 3024, 67),
  ([(2, 1), (1789, 1)], 1788, 11),
  ([(3, 1), (1193, 1)], 2384, 7),
  ([(2, 2), (5, 1), (179, 1)], 1424, 28277),
  ([(3581, 1)], 3580, 13),
  ([(2, 1), (3, 2), (199, 1)], 1188, 0),
  ([(3583, 1)], 3582, 5),
  ([(2, 9), (7, 1)], 1536, 37),
  ([(3, 1), (5, 1), (239, 1)], 1904, 7),
  ([(2, 1), (11, 1), (163, 1)], 1620, 211),
  ([(17, 1), (211, 1)], 3360, 79),
  ([(2, 2), (3, 1), (13, 1), (23, 1)], 1056, 127),
  ([(37, 1), (97, 1)], 3456, 0),
  ([(2, 1), (5, 1), (359, 1)], 1432, 2767),
  ([(3, 3), (7, 1), (19, 1)], 1944, 31),
  ([(2, 3), (449, 1)], 1792, 0),
  ([(3593, 1)], 3592, 13),
  ([(2, 1), (3, 1), (599, 1)], 1196, 7),
  ([(5, 1), (719, 1)], 2872, 11),
  ([(2, 2), (29, 1), (31, 1)], 1680, 0),
  ([(3, 1), (11, 1), (109, 1)], 2160, 0),
  ([(2, 1), (7, 1), (257, 1)], 1536, 10321),
  ([(59, 1), (61, 1)], 3480, 13967),
  ([(2, 4), (3, 2), (5, 2)], 960, 491)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem block35 : CompositeOn 3501 3601 :=
  checkBlock_sound 3501 rows35 (by decide +kernel)
    ⟨w3502, w3503, w3507, w3509, w3510, w3513, w3514, w3524, w3526, w3532, w3534, w3536, w3565,
     w3573, w3582, w3589, w3592, w3596, w3597, True.intro⟩

set_option maxRecDepth 100000 in
private def w3601 : FermatFails 2361 3312 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3612 : FermatFails 2350 1008 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3620 : FermatFails 2342 1440 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3638 : FermatFails 2324 1696 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3654 : FermatFails 2308 1008 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3663 : FermatFails 2299 2160 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3664 : FermatFails 2298 1824 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3665 : FermatFails 2297 2928 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3668 : FermatFails 2294 1560 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3680 : FermatFails 2282 1408 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3681 : FermatFails 2281 2448 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3685 : FermatFails 2277 2640 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3690 : FermatFails 2272 960 := by decide +kernel

private def rows36 : List Row := [
  ([(13, 1), (277, 1)], 3312, 0),
  ([(2, 1), (1801, 1)], 1800, 1399),
  ([(3, 1), (1201, 1)], 2400, 4861),
  ([(2, 2), (17, 1), (53, 1)], 1664, 47),
  ([(5, 1), (7, 1), (103, 1)], 2448, 227),
  ([(2, 1), (3, 1), (601, 1)], 1200, 911),
  ([(3607, 1)], 3606, 5),
  ([(2, 3), (11, 1), (41, 1)], 1600, 346399),
  ([(3, 2), (401, 1)], 2400, 19),
  ([(2, 1), (5, 1), (19, 2)], 1368, 139),
  ([(23, 1), (157, 1)], 3432, 97),
  ([(2, 2), (3, 1), (7, 1), (43, 1)], 1008, 0),
  ([(3613, 1)], 3612, 5387),
  ([(2, 1), (13, 1), (139, 1)], 1656, 271),
  ([(3, 1), (5, 1), (241, 1)], 1920, 59),
  ([(2, 5), (113, 1)], 1792, 461),
  ([(3617, 1)], 3616, 13),
  ([(2, 1), (3, 3), (67, 1)], 1188, 11),
  ([(7, 1), (11, 1), (47, 1)], 2760, 27449),
  ([(2, 2), (5, 1), (181, 1)], 1440, 0),
  ([(3, 1), (17, 1), (71, 1)], 2240, 7),
  ([(2, 1), (1811, 1)], 1810, 41687),
  ([(3623, 1)], 3622, 5),
  ([(2, 3), (3, 1), (151, 1)], 1200, 179),
  ([(5, 3), (29, 1)], 2800, 9133),
  ([(2, 1), (7, 2), (37, 1)], 1512, 71),
  ([(3, 2), (13, 1), (31, 1)], 2160, 107),
  ([(2, 2), (907, 1)], 1812, 3391),
  ([(19, 1), (191, 1)], 3420, 23),
  ([(2, 1), (3, 1), (5, 1), (11, 2)], 880, 29),
  ([(3631, 1)], 3630, 5),
  ([(2, 4), (227, 1)], 1808, 29),
  ([(3, 1), (7, 1), (173, 1)], 2064, 199),
  ([(2, 1), (23, 1), (79, 1)], 1716, 163),
  ([(5, 1), (727, 1)], 2904, 4451599),
  ([(2, 2), (3, 2), (101, 1)], 1200, 9551),
  ([(3637, 1)], 3636, 1951),
  ([(2, 1), (17, 1), (107, 1)], 1696, 0),
  ([(3, 1), (1213, 1)], 2424, 11),
  ([(2, 3), (5, 1), (7, 1), (13, 1)], 1152, 137),
  ([(11, 1), (331, 1)], 3300, 113),
  ([(2, 1), (3, 1), (607, 1)], 1212, 1927259),
  ([(3643, 1)], 3642, 5),
  ([(2, 2), (911, 1)], 1820, 19),
  ([(3, 6), (5, 1)], 1944, 383),
  ([(2, 1), (1823, 1)], 1822, 379),
  ([(7, 1), (521, 1)], 3120, 49603),
  ([(2, 6), (3, 1), (19, 1)], 1152, 2767),
  ([(41, 1), (89, 1)], 3520, 607),
  ([(2, 1), (5, 2), (73, 1)], 1440, 265423),
  ([(3, 1), (1217, 1)], 2432, 7),
  ([(2, 2), (11, 1), (83, 1)], 1640, 47),
  ([(13, 1), (281, 1)], 3360, 5197),
  ([(2, 1), (3, 2), (7, 1), (29, 1)], 1008, 0),
  ([(5, 1), (17, 1), (43, 1)], 2688, 23),
  ([(2, 3), (457, 1)], 1824, 31),
  ([(3, 1), (23, 1), (53, 1)], 2288, 7),
  ([(2, 1), (31, 1), (59, 1)], 1740, 358607),
  ([(3659, 1)], 3658, 5),
  ([(2, 2), (3, 1), (5, 1), (61, 1)], 960, 47),
  ([(7, 1), (523, 1)], 3132, 29),
  ([(2, 1), (1831, 1)], 1830, 137),
  ([(3, 2), (11, 1), (37, 1)], 2160, 0),
  ([(2, 4), (229, 1)], 1824, 0),
  ([(5, 1), (733, 1)], 2928, 0),
  ([(2, 1), (3, 1), (13, 1), (47, 1)], 1104, 23),
  ([(19, 1), (193, 1)], 3456, 53),
  ([(2, 2), (7, 1), (131, 1)], 1560, 0),
  ([(3, 1), (1223, 1)], 2444, 7),
  ([(2, 1), (5, 1), (367, 1)], 1464, 53),
  ([(3671, 1)], 3670, 5),
  ([(2, 3), (3, 3), (17, 1)], 1152, 59),
  ([(3673, 1)], 3672, 11047),
  ([(2, 1), (11, 1), (167, 1)], 1660, 139),
  ([(3, 1), (5, 2), (7, 2)], 1680, 349),
  ([(2, 2), (919, 1)], 1836, 2659),
  ([(3677, 1)], 3676, 13),
  ([(2, 1), (3, 1), (613, 1)], 1224, 23),
  ([(13, 1), (283, 1)], 3384, 11),
  ([(2, 5), (5, 1), (23, 1)], 1408, 0),
  ([(3, 2), (409, 1)], 2448, 0),
  ([(2, 1), (7, 1), (263, 1)], 1572, 223),
  ([(29, 1), (127, 1)], 3528, 701),
  ([(2, 2), (3, 1), (307, 1)], 1224, 2347),
  ([(5, 1), (11, 1), (67, 1)], 2640, 0),
  ([(2, 1), (19, 1), (97, 1)], 1728, 127),
  ([(3, 1), (1229, 1)], 2456, 7),
  ([(2, 3), (461, 1)], 1840, 19751),
  ([(7, 1), (17, 1), (31, 1)], 2880, 29),
  ([(2, 1), (3, 2), (5, 1), (41, 1)], 960, 0),
  ([(3691, 1)], 3690, 5),
  ([(2, 2), (13, 1), (71, 1)], 1680, 37),
  ([(3, 1), (1231, 1)], 2460, 209887),
  ([(2, 1), (1847, 1)], 1846, 11443),
  ([(5, 1), (739, 1)], 2952, 11),
  ([(2, 4), (3, 1), (7, 1), (11, 1)], 960, 149),
  ([(3697, 1)], 3696, 22783),
  ([(2, 1), (43, 2)], 1806, 211),
  ([(3, 3), (137, 1)], 2448, 3001),
  ([(2, 2), (5, 2), (37, 1)], 1440, 197)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem block36 : CompositeOn 3601 3701 :=
  checkBlock_sound 3601 rows36 (by decide +kernel)
    ⟨w3601, w3612, w3620, w3638, w3654, w3663, w3664, w3665, w3668, w3680, w3681, w3685, w3690,
     True.intro⟩

set_option maxRecDepth 100000 in
private def w3703 : FermatFails 2259 3036 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3705 : FermatFails 2257 1728 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3708 : FermatFails 2254 1224 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3711 : FermatFails 2251 2472 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3717 : FermatFails 2245 2088 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3726 : FermatFails 2236 1188 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3740 : FermatFails 2222 1280 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3742 : FermatFails 2220 1870 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3753 : FermatFails 2209 2484 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3757 : FermatFails 2205 3264 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3760 : FermatFails 2202 1472 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3790 : FermatFails 2172 1512 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3794 : FermatFails 2168 1620 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3796 : FermatFails 2166 1728 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3799 : FermatFails 2163 3640 := by decide +kernel

private def rows37 : List Row := [
  ([(3701, 1)], 3700, 13),
  ([(2, 1), (3, 1), (617, 1)], 1232, 7),
  ([(7, 1), (23, 2)], 3036, 0),
  ([(2, 3), (463, 1)], 1848, 271),
  ([(3, 1), (5, 1), (13, 1), (19, 1)], 1728, 0),
  ([(2, 1), (17, 1), (109, 1)], 1728, 29),
  ([(11, 1), (337, 1)], 3360, 2939),
  ([(2, 2), (3, 2), (103, 1)], 1224, 0),
  ([(3709, 1)], 3708, 359),
  ([(2, 1), (5, 1), (7, 1), (53, 1)], 1248, 4007657),
  ([(3, 1), (1237, 1)], 2472, 0),
  ([(2, 7), (29, 1)], 1792, 1019),
  ([(47, 1), (79, 1)], 3588, 107),
  ([(2, 1), (3, 1), (619, 1)], 1236, 181),
  ([(5, 1), (743, 1)], 2968, 37),
  ([(2, 2), (929, 1)], 1856, 19),
  ([(3, 2), (7, 1), (59, 1)], 2088, 0),
  ([(2, 1), (11, 1), (13, 2)], 1560, 103333),
  ([(3719, 1)], 3718, 5),
  ([(2, 3), (3, 1), (5, 1), (31, 1)], 960, 307),
  ([(61, 2)], 3660, 127),
  ([(2, 1), (1861, 1)], 1860, 107),
  ([(3, 1), (17, 1), (73, 1)], 2304, 79),
  ([(2, 2), (7, 2), (19, 1)], 1512, 229),
  ([(5, 2), (149, 1)], 2960, 15559),
  ([(2, 1), (3, 4), (23, 1)], 1188, 0),
  ([(3727, 1)], 3726, 5),
  ([(2, 4), (233, 1)], 1856, 29),
  ([(3, 1), (11, 1), (113, 1)], 2240, 7),
  ([(2, 1), (5, 1), (373, 1)], 1488, 67),
  ([(7, 1), (13, 1), (41, 1)], 2880, 3779),
  ([(2, 2), (3, 1), (311, 1)], 1240, 1087),
  ([(3733, 1)], 3732, 23),
  ([(2, 1), (1867, 1)], 1866, 163),
  ([(3, 2), (5, 1), (83, 1)], 1968, 19),
  ([(2, 3), (467, 1)], 1864, 31),
  ([(37, 1), (101, 1)], 3600, 5843),
  ([(2, 1), (3, 1), (7, 1), (89, 1)], 1056, 19),
  ([(3739, 1)], 3738, 5),
  ([(2, 2), (5, 1), (11, 1), (17, 1)], 1280, 0),
  ([(3, 1), (29, 1), (43, 1)], 2352, 887),
  ([(2, 1), (1871, 1)], 1870, 0),
  ([(19, 1), (197, 1)], 3528, 1373),
  ([(2, 5), (3, 2), (13, 1)], 1152, 859),
  ([(5, 1), (7, 1), (107, 1)], 2544, 29),
  ([(2, 1), (1873, 1)], 1872, 593),
  ([(3, 1), (1249, 1)], 2496, 5101),
  ([(2, 2), (937, 1)], 1872, 1483),
  ([(23, 1), (163, 1)], 3564, 11),
  ([(2, 1), (3, 1), (5, 4)], 1000, 23),
  ([(11, 2), (31, 1)], 3300, 103),
  ([(2, 3), (7, 1), (67, 1)], 1584, 28001),
  ([(3, 3), (139, 1)], 2484, 0),
  ([(2, 1), (1877, 1)], 1876, 1291),
  ([(5, 1), (751, 1)], 3000, 97),
  ([(2, 2), (3, 1), (313, 1)], 1248, 5119),
  ([(13, 1), (17, 2)], 3264, 0),
  ([(2, 1), (1879, 1)], 1878, 11),
  ([(3, 1), (7, 1), (179, 1)], 2136, 27211),
  ([(2, 4), (5, 1), (47, 1)], 1472, 0),
  ([(3761, 1)], 3760, 13),
  ([(2, 1), (3, 2), (11, 1), (19, 1)], 1080, 56473),
  ([(53, 1), (71, 1)], 3640, 3313),
  ([(2, 2), (941, 1)], 1880, 6899),
  ([(3, 1), (5, 1), (251, 1)], 2000, 7),
  ([(2, 1), (7, 1), (269, 1)], 1608, 229),
  ([(3767, 1)], 3766, 5),
  ([(2, 3), (3, 1), (157, 1)], 1248, 11),
  ([(3769, 1)], 3768, 1553),
  ([(2, 1), (5, 1), (13, 1), (29, 1)], 1344, 67),
  ([(3, 2), (419, 1)], 2508, 17),
  ([(2, 2), (23, 1), (41, 1)], 1760, 167),
  ([(7, 3), (11, 1)], 2940, 53),
  ([(2, 1), (3, 1), (17, 1), (37, 1)], 1152, 53),
  ([(5, 2), (151, 1)], 3000, 57037),
  ([(2, 6), (59, 1)], 1856, 1453),
  ([(3, 1), (1259, 1)], 2516, 7),
  ([(2, 1), (1889, 1)], 1888, 11),
  ([(3779, 1)], 3778, 5),
  ([(2, 2), (3, 3), (5, 1), (7, 1)], 864, 103),
  ([(19, 1), (199, 1)], 3564, 31),
  ([(2, 1), (31, 1), (61, 1)], 1800, 79),
  ([(3, 1), (13, 1), (97, 1)], 2304, 4168943),
  ([(2, 3), (11, 1), (43, 1)], 1680, 3511),
  ([(5, 1), (757, 1)], 3024, 47),
  ([(2, 1), (3, 1), (631, 1)], 1260, 67),
  ([(7, 1), (541, 1)], 3240, 257),
  ([(2, 2), (947, 1)], 1892, 19),
  ([(3, 2), (421, 1)], 2520, 1291),
  ([(2, 1), (5, 1), (379, 1)], 1512, 0),
  ([(17, 1), (223, 1)], 3552, 911),
  ([(2, 4), (3, 1), (79, 1)], 1248, 3313),
  ([(3793, 1)], 3792, 67),
  ([(2, 1), (7, 1), (271, 1)], 1620, 0),
  ([(3, 1), (5, 1), (11, 1), (23, 1)], 1760, 7),
  ([(2, 2), (13, 1), (73, 1)], 1728, 0),
  ([(3797, 1)], 3796, 13),
  ([(2, 1), (3, 2), (211, 1)], 1260, 151847),
  ([(29, 1), (131, 1)], 3640, 0),
  ([(2, 3), (5, 2), (19, 1)], 1440, 542063)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem block37 : CompositeOn 3701 3801 :=
  checkBlock_sound 3701 rows37 (by decide +kernel)
    ⟨w3703, w3705, w3708, w3711, w3717, w3726, w3740, w3742, w3753, w3757, w3760, w3790, w3794,
     w3796, w3799, True.intro⟩

set_option maxRecDepth 100000 in
private def w3802 : FermatFails 2160 1900 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3806 : FermatFails 2156 1720 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3810 : FermatFails 2152 1008 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3813 : FermatFails 2149 2400 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3816 : FermatFails 2146 1248 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3817 : FermatFails 2145 3460 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3824 : FermatFails 2138 1904 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3829 : FermatFails 2133 3276 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3834 : FermatFails 2128 1260 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3843 : FermatFails 2119 2160 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3844 : FermatFails 2118 1860 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3861 : FermatFails 2101 2160 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3862 : FermatFails 2100 1930 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3865 : FermatFails 2097 3088 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3868 : FermatFails 2094 1932 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3872 : FermatFails 2090 1760 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3874 : FermatFails 2088 1776 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3878 : FermatFails 2084 1656 := by decide +kernel

private def rows38 : List Row := [
  ([(3, 1), (7, 1), (181, 1)], 2160, 1789),
  ([(2, 1), (1901, 1)], 1900, 0),
  ([(3803, 1)], 3802, 5),
  ([(2, 2), (3, 1), (317, 1)], 1264, 19),
  ([(5, 1), (761, 1)], 3040, 47),
  ([(2, 1), (11, 1), (173, 1)], 1720, 0),
  ([(3, 4), (47, 1)], 2484, 1470611),
  ([(2, 5), (7, 1), (17, 1)], 1536, 191),
  ([(13, 1), (293, 1)], 3504, 11),
  ([(2, 1), (3, 1), (5, 1), (127, 1)], 1008, 0),
  ([(37, 1), (103, 1)], 3672, 1597),
  ([(2, 2), (953, 1)], 1904, 48593),
  ([(3, 1), (31, 1), (41, 1)], 2400, 0),
  ([(2, 1), (1907, 1)], 1906, 1061),
  ([(5, 1), (7, 1), (109, 1)], 2592, 11),
  ([(2, 3), (3, 2), (53, 1)], 1248, 0),
  ([(11, 1), (347, 1)], 3460, 0),
  ([(2, 1), (23, 1), (83, 1)], 1804, 570233),
  ([(3, 1), (19, 1), (67, 1)], 2376, 257),
  ([(2, 2), (5, 1), (191, 1)], 1520, 13259),
  ([(3821, 1)], 3820, 13),
  ([(2, 1), (3, 1), (7, 2), (13, 1)], 1008, 99907),
  ([(3823, 1)], 3822, 5),
  ([(2, 4), (239, 1)], 1904, 0),
  ([(3, 2), (5, 2), (17, 1)], 1920, 367),
  ([(2, 1), (1913, 1)], 1912, 30467),
  ([(43, 1), (89, 1)], 3696, 1487),
  ([(2, 2), (3, 1), (11, 1), (29, 1)], 1120, 5573),
  ([(7, 1), (547, 1)], 3276, 0),
  ([(2, 1), (5, 1), (383, 1)], 1528, 67),
  ([(3, 1), (1277, 1)], 2552, 7),
  ([(2, 3), (479, 1)], 1912, 647),
  ([(3833, 1)], 3832, 13),
  ([(2, 1), (3, 3), (71, 1)], 1260, 0),
  ([(5, 1), (13, 1), (59, 1)], 2784, 719),
  ([(2, 2), (7, 1), (137, 1)], 1632, 1753),
  ([(3, 1), (1279, 1)], 2556, 571),
  ([(2, 1), (19, 1), (101, 1)], 1800, 26393),
  ([(11, 1), (349, 1)], 3480, 83),
  ([(2, 8), (3, 1), (5, 1)], 1024, 1063),
  ([(23, 1), (167, 1)], 3652, 7639),
  ([(2, 1), (17, 1), (113, 1)], 1792, 179),
  ([(3, 2), (7, 1), (61, 1)], 2160, 0),
  ([(2, 2), (31, 2)], 1860, 0),
  ([(5, 1), (769, 1)], 3072, 11),
  ([(2, 1), (3, 1), (641, 1)], 1280, 7),
  ([(3847, 1)], 3846, 5),
  ([(2, 3), (13, 1), (37, 1)], 1728, 11),
  ([(3, 1), (1283, 1)], 2564, 7),
  ([(2, 1), (5, 2), (7, 1), (11, 1)], 1200, 50159),
  ([(3851, 1)], 3850, 5),
  ([(2, 2), (3, 2), (107, 1)], 1272, 10949),
  ([(3853, 1)], 3852, 1805483),
  ([(2, 1), (41, 1), (47, 1)], 1840, 23),
  ([(3, 1), (5, 1), (257, 1)], 2048, 7),
  ([(2, 4), (241, 1)], 1920, 29),
  ([(7, 1), (19, 1), (29, 1)], 3024, 277),
  ([(2, 1), (3, 1), (643, 1)], 1284, 61),
  ([(17, 1), (227, 1)], 3616, 37),
  ([(2, 2), (5, 1), (193, 1)], 1536, 11),
  ([(3, 3), (11, 1), (13, 1)], 2160, 0),
  ([(2, 1), (1931, 1)], 1930, 0),
  ([(3863, 1)], 3862, 5),
  ([(2, 3), (3, 1), (7, 1), (23, 1)], 1056, 19),
  ([(5, 1), (773, 1)], 3088, 0),
  ([(2, 1), (1933, 1)], 1932, 173),
  ([(3, 1), (1289, 1)], 2576, 7),
  ([(2, 2), (967, 1)], 1932, 0),
  ([(53, 1), (73, 1)], 3744, 11),
  ([(2, 1), (3, 2), (5, 1), (43, 1)], 1008, 137),
  ([(7, 2), (79, 1)], 3276, 43481),
  ([(2, 5), (11, 2)], 1760, 0),
  ([(3, 1), (1291, 1)], 2580, 233),
  ([(2, 1), (13, 1), (149, 1)], 1776, 0),
  ([(5, 3), (31, 1)], 3000, 29),
  ([(2, 2), (3, 1), (17, 1), (19, 1)], 1152, 733),
  ([(3877, 1)], 3876, 53),
  ([(2, 1), (7, 1), (277, 1)], 1656, 0),
  ([(3, 2), (431, 1)], 2580, 19),
  ([(2, 3), (5, 1), (97, 1)], 1536, 11),
  ([(3881, 1)], 3880, 13),
  ([(2, 1), (3, 1), (647, 1)], 1292, 7),
  ([(11, 1), (353, 1)], 3520, 811),
  ([(2, 2), (971, 1)], 1940, 33149),
  ([(3, 1), (5, 1), (7, 1), (37, 1)], 1728, 7933),
  ([(2, 1), (29, 1), (67, 1)], 1848, 6629747),
  ([(13, 2), (23, 1)], 3432, 191),
  ([(2, 4), (3, 5)], 1296, 5417),
  ([(3889, 1)], 3888, 108991),
  ([(2, 1), (5, 1), (389, 1)], 1552, 9863537),
  ([(3, 1), (1297, 1)], 2592, 227),
  ([(2, 2), (7, 1), (139, 1)], 1656, 23),
  ([(17, 1), (229, 1)], 3648, 1297),
  ([(2, 1), (3, 1), (11, 1), (59, 1)], 1160, 7),
  ([(5, 1), (19, 1), (41, 1)], 2880, 53),
  ([(2, 3), (487, 1)], 1944, 31),
  ([(3, 2), (433, 1)], 2592, 157),
  ([(2, 1), (1949, 1)], 1948, 11),
  ([(7, 1), (557, 1)], 3336, 97),
  ([(2, 2), (3, 1), (5, 2), (13, 1)], 960, 317)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem block38 : CompositeOn 3801 3901 :=
  checkBlock_sound 3801 rows38 (by decide +kernel)
    ⟨w3802, w3806, w3810, w3813, w3816, w3817, w3824, w3829, w3834, w3843, w3844, w3861, w3862,
     w3865, w3868, w3872, w3874, w3878, True.intro⟩

set_option maxRecDepth 100000 in
private def w3901 : FermatFails 2061 3772 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3906 : FermatFails 2056 1080 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3922 : FermatFails 2040 1872 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3934 : FermatFails 2028 1680 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3937 : FermatFails 2025 3780 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3940 : FermatFails 2022 1568 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3944 : FermatFails 2018 1792 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3976 : FermatFails 1986 1680 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3980 : FermatFails 1982 1584 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3984 : FermatFails 1978 1312 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3988 : FermatFails 1974 1992 := by decide +kernel

set_option maxRecDepth 100000 in
private def w3990 : FermatFails 1972 864 := by decide +kernel

private def rows39 : List Row := [
  ([(47, 1), (83, 1)], 3772, 0),
  ([(2, 1), (1951, 1)], 1950, 17047),
  ([(3, 1), (1301, 1)], 2600, 7),
  ([(2, 6), (61, 1)], 1920, 131071),
  ([(5, 1), (11, 1), (71, 1)], 2800, 13),
  ([(2, 1), (3, 2), (7, 1), (31, 1)], 1080, 0),
  ([(3907, 1)], 3906, 5),
  ([(2, 2), (977, 1)], 1952, 373),
  ([(3, 1), (1303, 1)], 2604, 11),
  ([(2, 1), (5, 1), (17, 1), (23, 1)], 1408, 3529),
  ([(3911, 1)], 3910, 5),
  ([(2, 3), (3, 1), (163, 1)], 1296, 1249),
  ([(7, 1), (13, 1), (43, 1)], 3024, 3463),
  ([(2, 1), (19, 1), (103, 1)], 1836, 1277),
  ([(3, 3), (5, 1), (29, 1)], 2016, 641),
  ([(2, 2), (11, 1), (89, 1)], 1760, 103),
  ([(3917, 1)], 3916, 13),
  ([(2, 1), (3, 1), (653, 1)], 1304, 7),
  ([(3919, 1)], 3918, 5),
  ([(2, 4), (5, 1), (7, 2)], 1344, 83),
  ([(3, 1), (1307, 1)], 2612, 7),
  ([(2, 1), (37, 1), (53, 1)], 1872, 0),
  ([(3923, 1)], 3922, 5),
  ([(2, 2), (3, 2), (109, 1)], 1296, 29),
  ([(5, 2), (157, 1)], 3120, 3911),
  ([(2, 1), (13, 1), (151, 1)], 1800, 4723),
  ([(3, 1), (7, 1), (11, 1), (17, 1)], 1920, 107),
  ([(2, 3), (491, 1)], 1960, 919),
  ([(3929, 1)], 3928, 13),
  ([(2, 1), (3, 1), (5, 1), (131, 1)], 1040, 7),
  ([(3931, 1)], 3930, 5),
  ([(2, 2), (983, 1)], 1964, 19),
  ([(3, 2), (19, 1), (23, 1)], 2376, 617),
  ([(2, 1), (7, 1), (281, 1)], 1680, 0),
  ([(5, 1), (787, 1)], 3144, 1213),
  ([(2, 5), (3, 1), (41, 1)], 1280, 7),
  ([(31, 1), (127, 1)], 3780, 0),
  ([(2, 1), (11, 1), (179, 1)], 1780, 85411),
  ([(3, 1), (13, 1), (101, 1)], 2400, 1229),
  ([(2, 2), (5, 1), (197, 1)], 1568, 0),
  ([(7, 1), (563, 1)], 3372, 59),
  ([(2, 1), (3, 3), (73, 1)], 1296, 53),
  ([(3943, 1)], 3942, 5),
  ([(2, 3), (17, 1), (29, 1)], 1792, 0),
  ([(3, 1), (5, 1), (263, 1)], 2096, 7),
  ([(2, 1), (1973, 1)], 1972, 334931),
  ([(3947, 1)], 3946, 5),
  ([(2, 2), (3, 1), (7, 1), (47, 1)], 1104, 4523),
  ([(11, 1), (359, 1)], 3580, 113),
  ([(2, 1), (5, 2), (79, 1)], 1560, 1693),
  ([(3, 2), (439, 1)], 2628, 22963),
  ([(2, 4), (13, 1), (19, 1)], 1728, 67),
  ([(59, 1), (67, 1)], 3828, 53),
  ([(2, 1), (3, 1), (659, 1)], 1316, 7),
  ([(5, 1), (7, 1), (113, 1)], 2688, 103),
  ([(2, 2), (23, 1), (43, 1)], 1848, 727),
  ([(3, 1), (1319, 1)], 2636, 7),
  ([(2, 1), (1979, 1)], 1978, 11),
  ([(37, 1), (107, 1)], 3816, 23),
  ([(2, 3), (3, 2), (5, 1), (11, 1)], 960, 373),
  ([(17, 1), (233, 1)], 3712, 67),
  ([(2, 1), (7, 1), (283, 1)], 1692, 239),
  ([(3, 1), (1321, 1)], 2640, 6059639),
  ([(2, 2), (991, 1)], 1980, 336769),
  ([(5, 1), (13, 1), (61, 1)], 2880, 47),
  ([(2, 1), (3, 1), (661, 1)], 1320, 1033),
  ([(3967, 1)], 3966, 5),
  ([(2, 7), (31, 1)], 1920, 29),
  ([(3, 4), (7, 2)], 2268, 149),
  ([(2, 1), (5, 1), (397, 1)], 1584, 47),
  ([(11, 1), (19, 2)], 3420, 17),
  ([(2, 2), (3, 1), (331, 1)], 1320, 431),
  ([(29, 1), (137, 1)], 3808, 2879),
  ([(2, 1), (1987, 1)], 1986, 67559),
  ([(3, 1), (5, 2), (53, 1)], 2080, 193),
  ([(2, 3), (7, 1), (71, 1)], 1680, 0),
  ([(41, 1), (97, 1)], 3840, 7699),
  ([(2, 1), (3, 2), (13, 1), (17, 1)], 1152, 22091),
  ([(23, 1), (173, 1)], 3784, 11),
  ([(2, 2), (5, 1), (199, 1)], 1584, 0),
  ([(3, 1), (1327, 1)], 2652, 6261557),
  ([(2, 1), (11, 1), (181, 1)], 1800, 479),
  ([(7, 1), (569, 1)], 3408, 1181),
  ([(2, 4), (3, 1), (83, 1)], 1312, 0),
  ([(5, 1), (797, 1)], 3184, 83),
  ([(2, 1), (1993, 1)], 1992, 401),
  ([(3, 2), (443, 1)], 2652, 17),
  ([(2, 2), (997, 1)], 1992, 0),
  ([(3989, 1)], 3988, 13),
  ([(2, 1), (3, 1), (5, 1), (7, 1), (19, 1)], 864, 0),
  ([(13, 1), (307, 1)], 3672, 138661),
  ([(2, 3), (499, 1)], 1992, 1277),
  ([(3, 1), (11, 3)], 2420, 7),
  ([(2, 1), (1997, 1)], 1996, 2633),
  ([(5, 1), (17, 1), (47, 1)], 2944, 19),
  ([(2, 2), (3, 3), (37, 1)], 1296, 131),
  ([(7, 1), (571, 1)], 3420, 57787),
  ([(2, 1), (1999, 1)], 1998, 11),
  ([(3, 1), (31, 1), (43, 1)], 2520, 642077),
  ([(2, 5), (5, 3)], 1600, 523)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem block39 : CompositeOn 3901 4001 :=
  checkBlock_sound 3901 rows39 (by decide +kernel)
    ⟨w3901, w3906, w3922, w3934, w3937, w3940, w3944, w3976, w3980, w3984, w3988, w3990,
     True.intro⟩

set_option maxRecDepth 100000 in
private def w4004 : FermatFails 1958 1440 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4006 : FermatFails 1956 2002 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4010 : FermatFails 1952 1600 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4012 : FermatFails 1950 1856 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4021 : FermatFails 1941 4020 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4028 : FermatFails 1934 1872 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4029 : FermatFails 1933 2496 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4032 : FermatFails 1930 1152 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4037 : FermatFails 1925 3660 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4039 : FermatFails 1923 3456 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4048 : FermatFails 1914 1760 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4050 : FermatFails 1912 1080 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4056 : FermatFails 1906 1248 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4066 : FermatFails 1896 1908 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4090 : FermatFails 1872 1632 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4100 : FermatFails 1862 1600 := by decide +kernel

private def rows40 : List Row := [
  ([(4001, 1)], 4000, 13),
  ([(2, 1), (3, 1), (23, 1), (29, 1)], 1232, 7),
  ([(4003, 1)], 4002, 5),
  ([(2, 2), (7, 1), (11, 1), (13, 1)], 1440, 0),
  ([(3, 2), (5, 1), (89, 1)], 2112, 11),
  ([(2, 1), (2003, 1)], 2002, 0),
  ([(4007, 1)], 4006, 5),
  ([(2, 3), (3, 1), (167, 1)], 1328, 7),
  ([(19, 1), (211, 1)], 3780, 12143),
  ([(2, 1), (5, 1), (401, 1)], 1600, 0),
  ([(3, 1), (7, 1), (191, 1)], 2280, 257),
  ([(2, 2), (17, 1), (59, 1)], 1856, 0),
  ([(4013, 1)], 4012, 13),
  ([(2, 1), (3, 2), (223, 1)], 1332, 8658371),
  ([(5, 1), (11, 1), (73, 1)], 2880, 1213),
  ([(2, 4), (251, 1)], 2000, 2251),
  ([(3, 1), (13, 1), (103, 1)], 2448, 4729),
  ([(2, 1), (7, 2), (41, 1)], 1680, 6329),
  ([(4019, 1)], 4018, 5),
  ([(2, 2), (3, 1), (5, 1), (67, 1)], 1056, 11),
  ([(4021, 1)], 4020, 0),
  ([(2, 1), (2011, 1)], 2010, 2423),
  ([(3, 3), (149, 1)], 2664, 113),
  ([(2, 3), (503, 1)], 2008, 23),
  ([(5, 2), (7, 1), (23, 1)], 2640, 14549),
  ([(2, 1), (3, 1), (11, 1), (61, 1)], 1200, 19),
  ([(4027, 1)], 4026, 5),
  ([(2, 2), (19, 1), (53, 1)], 1872, 0),
  ([(3, 1), (17, 1), (79, 1)], 2496, 0),
  ([(2, 1), (5, 1), (13, 1), (31, 1)], 1440, 223),
  ([(29, 1), (139, 1)], 3864, 31),
  ([(2, 6), (3, 2), (7, 1)], 1152, 0),
  ([(37, 1), (109, 1)], 3888, 61),
  ([(2, 1), (2017, 1)], 2016, 6547),
  ([(3, 1), (5, 1), (269, 1)], 2144, 7),
  ([(2, 2), (1009, 1)], 2016, 775087),
  ([(11, 1), (367, 1)], 3660, 0),
  ([(2, 1), (3, 1), (673, 1)], 1344, 61),
  ([(7, 1), (577, 1)], 3456, 0),
  ([(2, 3), (5, 1), (101, 1)], 1600, 190633),
  ([(3, 2), (449, 1)], 2688, 19),
  ([(2, 1), (43, 1), (47, 1)], 1932, 3083),
  ([(13, 1), (311, 1)], 3720, 97),
  ([(2, 2), (3, 1), (337, 1)], 1344, 19),
  ([(5, 1), (809, 1)], 3232, 11),
  ([(2, 1), (7, 1), (17, 2)], 1632, 37),
  ([(3, 1), (19, 1), (71, 1)], 2520, 1447),
  ([(2, 4), (11, 1), (23, 1)], 1760, 0),
  ([(4049, 1)], 4048, 13),
  ([(2, 1), (3, 4), (5, 2)], 1080, 0),
  ([(4051, 1)], 4050, 5),
  ([(2, 2), (1013, 1)], 2024, 181),
  ([(3, 1), (7, 1), (193, 1)], 2304, 2113),
  ([(2, 1), (2027, 1)], 2026, 60679),
  ([(5, 1), (811, 1)], 3240, 1091),
  ([(2, 3), (3, 1), (13, 2)], 1248, 0),
  ([(4057, 1)], 4056, 67),
  ([(2, 1), (2029, 1)], 2028, 11),
  ([(3, 2), (11, 1), (41, 1)], 2400, 19),
  ([(2, 2), (5, 1), (7, 1), (29, 1)], 1344, 383),
  ([(31, 1), (131, 1)], 3900, 1289),
  ([(2, 1), (3, 1), (677, 1)], 1352, 7),
  ([(17, 1), (239, 1)], 3808, 8017),
  ([(2, 5), (127, 1)], 2016, 1831),
  ([(3, 1), (5, 1), (271, 1)], 2160, 80677),
  ([(2, 1), (19, 1), (107, 1)], 1908, 0),
  ([(7, 2), (83, 1)], 3444, 17),
  ([(2, 2), (3, 2), (113, 1)], 1344, 431),
  ([(13, 1), (313, 1)], 3744, 11),
  ([(2, 1), (5, 1), (11, 1), (37, 1)], 1440, 3701),
  ([(3, 1), (23, 1), (59, 1)], 2552, 7),
  ([(2, 3), (509, 1)], 2032, 67),
  ([(4073, 1)], 4072, 13),
  ([(2, 1), (3, 1), (7, 1), (97, 1)], 1152, 5807),
  ([(5, 2), (163, 1)], 3240, 257),
  ([(2, 2), (1019, 1)], 2036, 19),
  ([(3, 3), (151, 1)], 2700, 67),
  ([(2, 1), (2039, 1)], 2038, 11),
  ([(4079, 1)], 4078, 5),
  ([(2, 4), (3, 1), (5, 1), (17, 1)], 1024, 29),
  ([(7, 1), (11, 1), (53, 1)], 3120, 239),
  ([(2, 1), (13, 1), (157, 1)], 1872, 4473361),
  ([(3, 1), (1361, 1)], 2720, 7),
  ([(2, 2), (1021, 1)], 2040, 400331),
  ([(5, 1), (19, 1), (43, 1)], 3024, 1493),
  ([(2, 1), (3, 2), (227, 1)], 1356, 2804531),
  ([(61, 1), (67, 1)], 3960, 157),
  ([(2, 3), (7, 1), (73, 1)], 1728, 11),
  ([(3, 1), (29, 1), (47, 1)], 2576, 7),
  ([(2, 1), (5, 1), (409, 1)], 1632, 0),
  ([(4091, 1)], 4090, 5),
  ([(2, 2), (3, 1), (11, 1), (31, 1)], 1200, 2689),
  ([(4093, 1)], 4092, 47),
  ([(2, 1), (23, 1), (89, 1)], 1936, 503),
  ([(3, 2), (5, 1), (7, 1), (13, 1)], 1728, 10729),
  ([(2, 12)], 2048, 223),
  ([(17, 1), (241, 1)], 3840, 61987),
  ([(2, 1), (3, 1), (683, 1)], 1364, 7),
  ([(4099, 1)], 4098, 5),
  ([(2, 2), (5, 2), (41, 1)], 1600, 0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem block40 : CompositeOn 4001 4101 :=
  checkBlock_sound 4001 rows40 (by decide +kernel)
    ⟨w4004, w4006, w4010, w4012, w4021, w4028, w4029, w4032, w4037, w4039, w4048, w4050, w4056,
     w4066, w4090, w4100, True.intro⟩

set_option maxRecDepth 100000 in
private def w4103 : FermatFails 1859 3720 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4118 : FermatFails 1844 1960 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4121 : FermatFails 1841 3792 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4124 : FermatFails 1838 2060 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4128 : FermatFails 1834 1344 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4130 : FermatFails 1832 1392 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4131 : FermatFails 1831 2592 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4141 : FermatFails 1821 4000 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4142 : FermatFails 1820 1944 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4147 : FermatFails 1815 3360 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4151 : FermatFails 1811 3552 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4163 : FermatFails 1799 3960 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4165 : FermatFails 1797 2688 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4169 : FermatFails 1793 3780 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4170 : FermatFails 1792 1104 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4174 : FermatFails 1788 2086 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4177 : FermatFails 1785 4176 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4188 : FermatFails 1774 1392 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4191 : FermatFails 1771 2520 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4194 : FermatFails 1768 1392 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4196 : FermatFails 1766 2096 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4199 : FermatFails 1763 3456 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4200 : FermatFails 1762 960 := by decide +kernel

private def rows41 : List Row := [
  ([(3, 1), (1367, 1)], 2732, 7),
  ([(2, 1), (7, 1), (293, 1)], 1752, 83),
  ([(11, 1), (373, 1)], 3720, 0),
  ([(2, 3), (3, 3), (19, 1)], 1296, 61),
  ([(5, 1), (821, 1)], 3280, 2423),
  ([(2, 1), (2053, 1)], 2052, 101537),
  ([(3, 1), (37, 2)], 2664, 113),
  ([(2, 2), (13, 1), (79, 1)], 1872, 103),
  ([(7, 1), (587, 1)], 3516, 53),
  ([(2, 1), (3, 1), (5, 1), (137, 1)], 1088, 7),
  ([(4111, 1)], 4110, 5),
  ([(2, 4), (257, 1)], 2048, 179),
  ([(3, 2), (457, 1)], 2736, 127),
  ([(2, 1), (11, 2), (17, 1)], 1760, 154423),
  ([(5, 1), (823, 1)], 3288, 1021),
  ([(2, 2), (3, 1), (7, 3)], 1176, 281),
  ([(23, 1), (179, 1)], 3916, 113),
  ([(2, 1), (29, 1), (71, 1)], 1960, 0),
  ([(3, 1), (1373, 1)], 2744, 7),
  ([(2, 3), (5, 1), (103, 1)], 1632, 29),
  ([(13, 1), (317, 1)], 3792, 0),
  ([(2, 1), (3, 2), (229, 1)], 1368, 12899),
  ([(7, 1), (19, 1), (31, 1)], 3240, 23),
  ([(2, 2), (1031, 1)], 2060, 0),
  ([(3, 1), (5, 3), (11, 1)], 2000, 7),
  ([(2, 1), (2063, 1)], 2062, 167),
  ([(4127, 1)], 4126, 5),
  ([(2, 5), (3, 1), (43, 1)], 1344, 0),
  ([(4129, 1)], 4128, 23),
  ([(2, 1), (5, 1), (7, 1), (59, 1)], 1392, 0),
  ([(3, 5), (17, 1)], 2592, 0),
  ([(2, 2), (1033, 1)], 2064, 14969),
  ([(4133, 1)], 4132, 13),
  ([(2, 1), (3, 1), (13, 1), (53, 1)], 1248, 70783),
  ([(5, 1), (827, 1)], 3304, 67),
  ([(2, 3), (11, 1), (47, 1)], 1840, 13789),
  ([(3, 1), (7, 1), (197, 1)], 2352, 619),
  ([(2, 1), (2069, 1)], 2068, 11),
  ([(4139, 1)], 4138, 5),
  ([(2, 2), (3, 2), (5, 1), (23, 1)], 1056, 11),
  ([(41, 1), (101, 1)], 4000, 0),
  ([(2, 1), (19, 1), (109, 1)], 1944, 0),
  ([(3, 1), (1381, 1)], 2760, 53419),
  ([(2, 4), (7, 1), (37, 1)], 1728, 191),
  ([(5, 1), (829, 1)], 3312, 11),
  ([(2, 1), (3, 1), (691, 1)], 1380, 229),
  ([(11, 1), (13, 1), (29, 1)], 3360, 0),
  ([(2, 2), (17, 1), (61, 1)], 1920, 244939),
  ([(3, 2), (461, 1)], 2760, 19),
  ([(2, 1), (5, 2), (83, 1)], 1640, 12659),
  ([(7, 1), (593, 1)], 3552, 0),
  ([(2, 3), (3, 1), (173, 1)], 1376, 7),
  ([(4153, 1)], 4152, 2207),
  ([(2, 1), (31, 1), (67, 1)], 1980, 29),
  ([(3, 1), (5, 1), (277, 1)], 2208, 2591),
  ([(2, 2), (1039, 1)], 2076, 10193),
  ([(4157, 1)], 4156, 13),
  ([(2, 1), (3, 3), (7, 1), (11, 1)], 1080, 883),
  ([(4159, 1)], 4158, 5),
  ([(2, 6), (5, 1), (13, 1)], 1536, 11),
  ([(3, 1), (19, 1), (73, 1)], 2592, 3911),
  ([(2, 1), (2081, 1)], 2080, 3761),
  ([(23, 1), (181, 1)], 3960, 0),
  ([(2, 2), (3, 1), (347, 1)], 1384, 23),
  ([(5, 1), (7, 2), (17, 1)], 2688, 0),
  ([(2, 1), (2083, 1)], 2082, 83),
  ([(3, 2), (463, 1)], 2772, 53),
  ([(2, 3), (521, 1)], 2080, 26893),
  ([(11, 1), (379, 1)], 3780, 0),
  ([(2, 1), (3, 1), (5, 1), (139, 1)], 1104, 0),
  ([(43, 1), (97, 1)], 4032, 274177),
  ([(2, 2), (7, 1), (149, 1)], 1776, 47),
  ([(3, 1), (13, 1), (107, 1)], 2544, 23),
  ([(2, 1), (2087, 1)], 2086, 0),
  ([(5, 2), (167, 1)], 3320, 23),
  ([(2, 4), (3, 2), (29, 1)], 1344, 31),
  ([(4177, 1)], 4176, 0),
  ([(2, 1), (2089, 1)], 2088, 11),
  ([(3, 1), (7, 1), (199, 1)], 2376, 46133),
  ([(2, 2), (5, 1), (11, 1), (19, 1)], 1440, 347),
  ([(37, 1), (113, 1)], 4032, 47),
  ([(2, 1), (3, 1), (17, 1), (41, 1)], 1280, 7),
  ([(47, 1), (89, 1)], 4048, 37),
  ([(2, 3), (523, 1)], 2088, 322229),
  ([(3, 3), (5, 1), (31, 1)], 2160, 47),
  ([(2, 1), (7, 1), (13, 1), (23, 1)], 1584, 31),
  ([(53, 1), (79, 1)], 4056, 97),
  ([(2, 2), (3, 1), (349, 1)], 1392, 0),
  ([(59, 1), (71, 1)], 4060, 1063),
  ([(2, 1), (5, 1), (419, 1)], 1672, 53),
  ([(3, 1), (11, 1), (127, 1)], 2520, 0),
  ([(2, 5), (131, 1)], 2080, 647),
  ([(7, 1), (599, 1)], 3588, 6781),
  ([(2, 1), (3, 2), (233, 1)], 1392, 0),
  ([(5, 1), (839, 1)], 3352, 11),
  ([(2, 2), (1049, 1)], 2096, 0),
  ([(3, 1), (1399, 1)], 2796, 53),
  ([(2, 1), (2099, 1)], 2098, 11),
  ([(13, 1), (17, 1), (19, 1)], 3456, 0),
  ([(2, 3), (3, 1), (5, 2), (7, 1)], 960, 0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem block41 : CompositeOn 4101 4201 :=
  checkBlock_sound 4101 rows41 (by decide +kernel)
    ⟨w4103, w4118, w4121, w4124, w4128, w4130, w4131, w4141, w4142, w4147, w4151, w4163, w4165,
     w4169, w4170, w4174, w4177, w4188, w4191, w4194, w4196, w4199, w4200, True.intro⟩

set_option maxRecDepth 100000 in
private def w4205 : FermatFails 1757 3248 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4207 : FermatFails 1755 3600 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4216 : FermatFails 1746 1920 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4222 : FermatFails 1740 2110 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4225 : FermatFails 1737 3120 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4238 : FermatFails 1724 1944 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4240 : FermatFails 1722 1664 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4244 : FermatFails 1718 2120 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4251 : FermatFails 1711 2592 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4255 : FermatFails 1707 3168 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4262 : FermatFails 1700 2130 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4270 : FermatFails 1692 1440 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4273 : FermatFails 1689 4272 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4274 : FermatFails 1688 2136 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4276 : FermatFails 1686 2136 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4277 : FermatFails 1685 3312 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4278 : FermatFails 1684 1320 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4284 : FermatFails 1678 1152 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4287 : FermatFails 1675 2856 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4288 : FermatFails 1674 2112 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4297 : FermatFails 1665 4296 := by decide +kernel

private def rows42 : List Row := [
  ([(4201, 1)], 4200, 1714859),
  ([(2, 1), (11, 1), (191, 1)], 1900, 275911),
  ([(3, 2), (467, 1)], 2796, 17),
  ([(2, 2), (1051, 1)], 2100, 47),
  ([(5, 1), (29, 2)], 3248, 0),
  ([(2, 1), (3, 1), (701, 1)], 1400, 7),
  ([(7, 1), (601, 1)], 3600, 0),
  ([(2, 4), (263, 1)], 2096, 736721),
  ([(3, 1), (23, 1), (61, 1)], 2640, 638971),
  ([(2, 1), (5, 1), (421, 1)], 1680, 5273),
  ([(4211, 1)], 4210, 5),
  ([(2, 2), (3, 4), (13, 1)], 1296, 307),
  ([(11, 1), (383, 1)], 3820, 401),
  ([(2, 1), (7, 2), (43, 1)], 1764, 38873),
  ([(3, 1), (5, 1), (281, 1)], 2240, 7),
  ([(2, 3), (17, 1), (31, 1)], 1920, 0),
  ([(4217, 1)], 4216, 13),
  ([(2, 1), (3, 1), (19, 1), (37, 1)], 1296, 83),
  ([(4219, 1)], 4218, 5),
  ([(2, 2), (5, 1), (211, 1)], 1680, 149),
  ([(3, 2), (7, 1), (67, 1)], 2376, 29),
  ([(2, 1), (2111, 1)], 2110, 0),
  ([(41, 1), (103, 1)], 4080, 23),
  ([(2, 7), (3, 1), (11, 1)], 1280, 7),
  ([(5, 2), (13, 2)], 3120, 0),
  ([(2, 1), (2113, 1)], 2112, 271),
  ([(3, 1), (1409, 1)], 2816, 7),
  ([(2, 2), (7, 1), (151, 1)], 1800, 107),
  ([(4229, 1)], 4228, 13),
  ([(2, 1), (3, 2), (5, 1), (47, 1)], 1104, 167),
  ([(4231, 1)], 4230, 5),
  ([(2, 3), (23, 2)], 2024, 29),
  ([(3, 1), (17, 1), (83, 1)], 2624, 7),
  ([(2, 1), (29, 1), (73, 1)], 2016, 55009),
  ([(5, 1), (7, 1), (11, 2)], 2640, 193),
  ([(2, 2), (3, 1), (353, 1)], 1408, 19),
  ([(19, 1), (223, 1)], 3996, 3461),
  ([(2, 1), (13, 1), (163, 1)], 1944, 0),
  ([(3, 3), (157, 1)], 2808, 23),
  ([(2, 4), (5, 1), (53, 1)], 1664, 0),
  ([(4241, 1)], 4240, 13),
  ([(2, 1), (3, 1), (7, 1), (101, 1)], 1200, 19),
  ([(4243, 1)], 4242, 5),
  ([(2, 2), (1061, 1)], 2120, 0),
  ([(3, 1), (5, 1), (283, 1)], 2256, 2423),
  ([(2, 1), (11, 1), (193, 1)], 1920, 50047),
  ([(31, 1), (137, 1)], 4080, 8167),
  ([(2, 3), (3, 2), (59, 1)], 1392, 67),
  ([(7, 1), (607, 1)], 3636, 29),
  ([(2, 1), (5, 3), (17, 1)], 1600, 2663),
  ([(3, 1), (13, 1), (109, 1)], 2592, 0),
  ([(2, 2), (1063, 1)], 2124, 2447),
  ([(4253, 1)], 4252, 13),
  ([(2, 1), (3, 1), (709, 1)], 1416, 181),
  ([(5, 1), (23, 1), (37, 1)], 3168, 0),
  ([(2, 5), (7, 1), (19, 1)], 1728, 5107),
  ([(3, 2), (11, 1), (43, 1)], 2520, 139),
  ([(2, 1), (2129, 1)], 2128, 11),
  ([(4259, 1)], 4258, 5),
  ([(2, 2), (3, 1), (5, 1), (71, 1)], 1120, 61),
  ([(4261, 1)], 4260, 23),
  ([(2, 1), (2131, 1)], 2130, 0),
  ([(3, 1), (7, 2), (29, 1)], 2352, 23),
  ([(2, 3), (13, 1), (41, 1)], 1920, 103),
  ([(5, 1), (853, 1)], 3408, 47),
  ([(2, 1), (3, 3), (79, 1)], 1404, 31),
  ([(17, 1), (251, 1)], 4000, 2239),
  ([(2, 2), (11, 1), (97, 1)], 1920, 47),
  ([(3, 1), (1423, 1)], 2844, 11),
  ([(2, 1), (5, 1), (7, 1), (61, 1)], 1440, 0),
  ([(4271, 1)], 4270, 5),
  ([(2, 4), (3, 1), (89, 1)], 1408, 19),
  ([(4273, 1)], 4272, 0),
  ([(2, 1), (2137, 1)], 2136, 0),
  ([(3, 2), (5, 2), (19, 1)], 2160, 113),
  ([(2, 2), (1069, 1)], 2136, 0),
  ([(7, 1), (13, 1), (47, 1)], 3312, 0),
  ([(2, 1), (3, 1), (23, 1), (31, 1)], 1320, 0),
  ([(11, 1), (389, 1)], 3880, 797747),
  ([(2, 3), (5, 1), (107, 1)], 1696, 11),
  ([(3, 1), (1427, 1)], 2852, 7),
  ([(2, 1), (2141, 1)], 2140, 27809),
  ([(4283, 1)], 4282, 5),
  ([(2, 2), (3, 2), (7, 1), (17, 1)], 1152, 0),
  ([(5, 1), (857, 1)], 3424, 60037),
  ([(2, 1), (2143, 1)], 2142, 190783),
  ([(3, 1), (1429, 1)], 2856, 0),
  ([(2, 6), (67, 1)], 2112, 0),
  ([(4289, 1)], 4288, 13),
  ([(2, 1), (3, 1), (5, 1), (11, 1), (13, 1)], 960, 107),
  ([(7, 1), (613, 1)], 3672, 37369),
  ([(2, 2), (29, 1), (37, 1)], 2016, 3659),
  ([(3, 4), (53, 1)], 2808, 653),
  ([(2, 1), (19, 1), (113, 1)], 2016, 23),
  ([(5, 1), (859, 1)], 3432, 11),
  ([(2, 3), (3, 1), (179, 1)], 1424, 7),
  ([(4297, 1)], 4296, 0),
  ([(2, 1), (7, 1), (307, 1)], 1836, 163),
  ([(3, 1), (1433, 1)], 2864, 7),
  ([(2, 2), (5, 2), (43, 1)], 1680, 9473)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem block42 : CompositeOn 4201 4301 :=
  checkBlock_sound 4201 rows42 (by decide +kernel)
    ⟨w4205, w4207, w4216, w4222, w4225, w4238, w4240, w4244, w4251, w4255, w4262, w4270, w4273,
     w4274, w4276, w4277, w4278, w4284, w4287, w4288, w4297, True.intro⟩

set_option maxRecDepth 100000 in
private def w4305 : FermatFails 1657 1920 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4318 : FermatFails 1644 2016 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4325 : FermatFails 1637 3440 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4334 : FermatFails 1628 1960 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4340 : FermatFails 1622 1440 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4342 : FermatFails 1620 1992 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4348 : FermatFails 1614 2172 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4350 : FermatFails 1612 1120 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4354 : FermatFails 1608 1860 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4355 : FermatFails 1607 3168 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4362 : FermatFails 1600 1452 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4365 : FermatFails 1597 2304 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4367 : FermatFails 1595 3960 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4372 : FermatFails 1590 2184 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4375 : FermatFails 1587 3000 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4381 : FermatFails 1581 4032 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4382 : FermatFails 1580 1872 := by decide +kernel

private def rows43 : List Row := [
  ([(11, 1), (17, 1), (23, 1)], 3520, 13),
  ([(2, 1), (3, 2), (239, 1)], 1428, 311),
  ([(13, 1), (331, 1)], 3960, 22907),
  ([(2, 4), (269, 1)], 2144, 29),
  ([(3, 1), (5, 1), (7, 1), (41, 1)], 1920, 0),
  ([(2, 1), (2153, 1)], 2152, 5003),
  ([(59, 1), (73, 1)], 4176, 23603),
  ([(2, 2), (3, 1), (359, 1)], 1432, 56311),
  ([(31, 1), (139, 1)], 4140, 191),
  ([(2, 1), (5, 1), (431, 1)], 1720, 83),
  ([(3, 2), (479, 1)], 2868, 19),
  ([(2, 3), (7, 2), (11, 1)], 1680, 2437),
  ([(19, 1), (227, 1)], 4068, 79),
  ([(2, 1), (3, 1), (719, 1)], 1436, 7),
  ([(5, 1), (863, 1)], 3448, 257),
  ([(2, 2), (13, 1), (83, 1)], 1968, 29),
  ([(3, 1), (1439, 1)], 2876, 7),
  ([(2, 1), (17, 1), (127, 1)], 2016, 0),
  ([(7, 1), (617, 1)], 3696, 98321),
  ([(2, 5), (3, 3), (5, 1)], 1152, 137),
  ([(29, 1), (149, 1)], 4144, 31),
  ([(2, 1), (2161, 1)], 2160, 1823),
  ([(3, 1), (11, 1), (131, 1)], 2600, 7),
  ([(2, 2), (23, 1), (47, 1)], 2024, 6703),
  ([(5, 2), (173, 1)], 3440, 0),
  ([(2, 1), (3, 1), (7, 1), (103, 1)], 1224, 31),
  ([(4327, 1)], 4326, 5),
  ([(2, 3), (541, 1)], 2160, 8629),
  ([(3, 2), (13, 1), (37, 1)], 2592, 41),
  ([(2, 1), (5, 1), (433, 1)], 1728, 127),
  ([(61, 1), (71, 1)], 4200, 97),
  ([(2, 2), (3, 1), (19, 2)], 1368, 179),
  ([(7, 1), (619, 1)], 3708, 47),
  ([(2, 1), (11, 1), (197, 1)], 1960, 0),
  ([(3, 1), (5, 1), (17, 2)], 2176, 19),
  ([(2, 4), (271, 1)], 2160, 137),
  ([(4337, 1)], 4336, 13),
  ([(2, 1), (3, 2), (241, 1)], 1440, 327163),
  ([(4339, 1)], 4338, 5),
  ([(2, 2), (5, 1), (7, 1), (31, 1)], 1440, 0),
  ([(3, 1), (1447, 1)], 2892, 129937),
  ([(2, 1), (13, 1), (167, 1)], 1992, 0),
  ([(43, 1), (101, 1)], 4200, 139),
  ([(2, 3), (3, 1), (181, 1)], 1440, 23),
  ([(5, 1), (11, 1), (79, 1)], 3120, 52069),
  ([(2, 1), (41, 1), (53, 1)], 2080, 41983),
  ([(3, 3), (7, 1), (23, 1)], 2376, 257),
  ([(2, 2), (1087, 1)], 2172, 0),
  ([(4349, 1)], 4348, 13),
  ([(2, 1), (3, 1), (5, 2), (29, 1)], 1120, 0),
  ([(19, 1), (229, 1)], 4104, 31),
  ([(2, 8), (17, 1)], 2048, 17387),
  ([(3, 1), (1451, 1)], 2900, 7),
  ([(2, 1), (7, 1), (311, 1)], 1860, 0),
  ([(5, 1), (13, 1), (67, 1)], 3168, 0),
  ([(2, 2), (3, 2), (11, 2)], 1320, 103),
  ([(4357, 1)], 4356, 5846689),
  ([(2, 1), (2179, 1)], 2178, 11),
  ([(3, 1), (1453, 1)], 2904, 11),
  ([(2, 3), (5, 1), (109, 1)], 1728, 827),
  ([(7, 2), (89, 1)], 3696, 347),
  ([(2, 1), (3, 1), (727, 1)], 1452, 0),
  ([(4363, 1)], 4362, 5),
  ([(2, 2), (1091, 1)], 2180, 19),
  ([(3, 2), (5, 1), (97, 1)], 2304, 0),
  ([(2, 1), (37, 1), (59, 1)], 2088, 2903),
  ([(11, 1), (397, 1)], 3960, 0),
  ([(2, 4), (3, 1), (7, 1), (13, 1)], 1152, 59),
  ([(17, 1), (257, 1)], 4096, 431),
  ([(2, 1), (5, 1), (19, 1), (23, 1)], 1584, 27017),
  ([(3, 1), (31, 1), (47, 1)], 2760, 125287),
  ([(2, 2), (1093, 1)], 2184, 0),
  ([(4373, 1)], 4372, 13),
  ([(2, 1), (3, 7)], 1458, 36563),
  ([(5, 4), (7, 1)], 3000, 0),
  ([(2, 3), (547, 1)], 2184, 23),
  ([(3, 1), (1459, 1)], 2916, 2411),
  ([(2, 1), (11, 1), (199, 1)], 1980, 29),
  ([(29, 1), (151, 1)], 4200, 97),
  ([(2, 2), (3, 1), (5, 1), (73, 1)], 1152, 83),
  ([(13, 1), (337, 1)], 4032, 0),
  ([(2, 1), (7, 1), (313, 1)], 1872, 0),
  ([(3, 2), (487, 1)], 2916, 103),
  ([(2, 5), (137, 1)], 2176, 23),
  ([(5, 1), (877, 1)], 3504, 372061),
  ([(2, 1), (3, 1), (17, 1), (43, 1)], 1344, 19),
  ([(41, 1), (107, 1)], 4240, 1783),
  ([(2, 2), (1097, 1)], 2192, 47),
  ([(3, 1), (7, 1), (11, 1), (19, 1)], 2160, 223),
  ([(2, 1), (5, 1), (439, 1)], 1752, 67),
  ([(4391, 1)], 4390, 5),
  ([(2, 3), (3, 2), (61, 1)], 1440, 137),
  ([(23, 1), (191, 1)], 4180, 1181),
  ([(2, 1), (13, 3)], 2028, 227),
  ([(3, 1), (5, 1), (293, 1)], 2336, 7),
  ([(2, 2), (7, 1), (157, 1)], 1872, 34457),
  ([(4397, 1)], 4396, 13),
  ([(2, 1), (3, 1), (733, 1)], 1464, 53),
  ([(53, 1), (83, 1)], 4264, 11),
  ([(2, 4), (5, 2), (11, 1)], 1600, 71)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem block43 : CompositeOn 4301 4401 :=
  checkBlock_sound 4301 rows43 (by decide +kernel)
    ⟨w4305, w4318, w4325, w4334, w4340, w4342, w4348, w4350, w4354, w4355, w4362, w4365, w4367,
     w4372, w4375, w4381, w4382, True.intro⟩

set_option maxRecDepth 100000 in
private def w4401 : FermatFails 1561 2916 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4406 : FermatFails 1556 2202 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4410 : FermatFails 1552 1008 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4411 : FermatFails 1551 4000 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4417 : FermatFails 1545 3780 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4428 : FermatFails 1534 1440 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4433 : FermatFails 1529 3600 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4442 : FermatFails 1520 2220 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4446 : FermatFails 1516 1296 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4452 : FermatFails 1510 1248 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4454 : FermatFails 1508 2080 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4467 : FermatFails 1495 2976 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4473 : FermatFails 1489 2520 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4486 : FermatFails 1476 2242 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4489 : FermatFails 1473 4422 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4492 : FermatFails 1470 2244 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4496 : FermatFails 1466 2240 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4500 : FermatFails 1462 1200 := by decide +kernel

private def rows44 : List Row := [
  ([(3, 3), (163, 1)], 2916, 0),
  ([(2, 1), (31, 1), (71, 1)], 2100, 76603),
  ([(7, 1), (17, 1), (37, 1)], 3456, 1597),
  ([(2, 2), (3, 1), (367, 1)], 1464, 3037),
  ([(5, 1), (881, 1)], 3520, 173),
  ([(2, 1), (2203, 1)], 2202, 0),
  ([(3, 1), (13, 1), (113, 1)], 2688, 41),
  ([(2, 3), (19, 1), (29, 1)], 2016, 1774009),
  ([(4409, 1)], 4408, 13),
  ([(2, 1), (3, 2), (5, 1), (7, 2)], 1008, 0),
  ([(11, 1), (401, 1)], 4000, 0),
  ([(2, 2), (1103, 1)], 2204, 181),
  ([(3, 1), (1471, 1)], 2940, 1450277),
  ([(2, 1), (2207, 1)], 2206, 269),
  ([(5, 1), (883, 1)], 3528, 137),
  ([(2, 6), (3, 1), (23, 1)], 1408, 19),
  ([(7, 1), (631, 1)], 3780, 0),
  ([(2, 1), (47, 2)], 2162, 19),
  ([(3, 2), (491, 1)], 2940, 17),
  ([(2, 2), (5, 1), (13, 1), (17, 1)], 1536, 11),
  ([(4421, 1)], 4420, 13),
  ([(2, 1), (3, 1), (11, 1), (67, 1)], 1320, 7506923),
  ([(4423, 1)], 4422, 5),
  ([(2, 3), (7, 1), (79, 1)], 1872, 367),
  ([(3, 1), (5, 2), (59, 1)], 2320, 19),
  ([(2, 1), (2213, 1)], 2212, 47),
  ([(19, 1), (233, 1)], 4176, 53),
  ([(2, 2), (3, 3), (41, 1)], 1440, 0),
  ([(43, 1), (103, 1)], 4284, 11),
  ([(2, 1), (5, 1), (443, 1)], 1768, 47),
  ([(3, 1), (7, 1), (211, 1)], 2520, 2141),
  ([(2, 4), (277, 1)], 2208, 167911),
  ([(11, 1), (13, 1), (31, 1)], 3600, 0),
  ([(2, 1), (3, 1), (739, 1)], 1476, 29),
  ([(5, 1), (887, 1)], 3544, 37),
  ([(2, 2), (1109, 1)], 2216, 19),
  ([(3, 2), (17, 1), (29, 1)], 2688, 19),
  ([(2, 1), (7, 1), (317, 1)], 1896, 26981),
  ([(23, 1), (193, 1)], 4224, 11),
  ([(2, 3), (3, 1), (5, 1), (37, 1)], 1152, 8933),
  ([(4441, 1)], 4440, 1559),
  ([(2, 1), (2221, 1)], 2220, 0),
  ([(3, 1), (1481, 1)], 2960, 7),
  ([(2, 2), (11, 1), (101, 1)], 2000, 1301),
  ([(5, 1), (7, 1), (127, 1)], 3024, 281),
  ([(2, 1), (3, 2), (13, 1), (19, 1)], 1296, 0),
  ([(4447, 1)], 4446, 5),
  ([(2, 5), (139, 1)], 2208, 11),
  ([(3, 1), (1483, 1)], 2964, 11),
  ([(2, 1), (5, 2), (89, 1)], 1760, 229),
  ([(4451, 1)], 4450, 5),
  ([(2, 2), (3, 1), (7, 1), (53, 1)], 1248, 0),
  ([(61, 1), (73, 1)], 4320, 67),
  ([(2, 1), (17, 1), (131, 1)], 2080, 0),
  ([(3, 4), (5, 1), (11, 1)], 2160, 101),
  ([(2, 3), (557, 1)], 2224, 31),
  ([(4457, 1)], 4456, 13),
  ([(2, 1), (3, 1), (743, 1)], 1484, 7),
  ([(7, 3), (13, 1)], 3528, 257),
  ([(2, 2), (5, 1), (223, 1)], 1776, 11),
  ([(3, 1), (1487, 1)], 2972, 7),
  ([(2, 1), (23, 1), (97, 1)], 2112, 426401),
  ([(4463, 1)], 4462, 5),
  ([(2, 4), (3, 2), (31, 1)], 1440, 2543),
  ([(5, 1), (19, 1), (47, 1)], 3312, 11),
  ([(2, 1), (7, 1), (11, 1), (29, 1)], 1680, 199),
  ([(3, 1), (1489, 1)], 2976, 0),
  ([(2, 2), (1117, 1)], 2232, 6427),
  ([(41, 1), (109, 1)], 4320, 5591),
  ([(2, 1), (3, 1), (5, 1), (149, 1)], 1184, 7),
  ([(17, 1), (263, 1)], 4192, 37),
  ([(2, 3), (13, 1), (43, 1)], 2016, 101),
  ([(3, 2), (7, 1), (71, 1)], 2520, 0),
  ([(2, 1), (2237, 1)], 2236, 35593),
  ([(5, 2), (179, 1)], 3560, 19),
  ([(2, 2), (3, 1), (373, 1)], 1488, 19),
  ([(11, 2), (37, 1)], 3960, 20681),
  ([(2, 1), (2239, 1)], 2238, 11),
  ([(3, 1), (1493, 1)], 2984, 7),
  ([(2, 7), (5, 1), (7, 1)], 1536, 11),
  ([(4481, 1)], 4480, 13),
  ([(2, 1), (3, 3), (83, 1)], 1476, 2284537),
  ([(4483, 1)], 4482, 5),
  ([(2, 2), (19, 1), (59, 1)], 2088, 19609),
  ([(3, 1), (5, 1), (13, 1), (23, 1)], 2112, 11),
  ([(2, 1), (2243, 1)], 2242, 0),
  ([(7, 1), (641, 1)], 3840, 8861),
  ([(2, 3), (3, 1), (11, 1), (17, 1)], 1280, 7),
  ([(67, 2)], 4422, 0),
  ([(2, 1), (5, 1), (449, 1)], 1792, 67),
  ([(3, 2), (499, 1)], 2988, 17),
  ([(2, 2), (1123, 1)], 2244, 0),
  ([(4493, 1)], 4492, 13),
  ([(2, 1), (3, 1), (7, 1), (107, 1)], 1272, 19),
  ([(5, 1), (29, 1), (31, 1)], 3360, 47309),
  ([(2, 4), (281, 1)], 2240, 0),
  ([(3, 1), (1499, 1)], 2996, 7),
  ([(2, 1), (13, 1), (173, 1)], 2064, 127),
  ([(11, 1), (409, 1)], 4080, 53),
  ([(2, 2), (3, 2), (5, 3)], 1200, 0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem block44 : CompositeOn 4401 4501 :=
  checkBlock_sound 4401 rows44 (by decide +kernel)
    ⟨w4401, w4406, w4410, w4411, w4417, w4428, w4433, w4442, w4446, w4452, w4454, w4467, w4473,
     w4486, w4489, w4492, w4496, w4500, True.intro⟩

set_option maxRecDepth 100000 in
private def w4502 : FermatFails 1460 2250 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4510 : FermatFails 1452 1600 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4511 : FermatFails 1451 4152 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4516 : FermatFails 1446 2256 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4524 : FermatFails 1438 1344 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4535 : FermatFails 1427 3624 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4546 : FermatFails 1416 2272 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4549 : FermatFails 1413 4548 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4554 : FermatFails 1408 1320 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4564 : FermatFails 1398 1944 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4574 : FermatFails 1388 2286 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4578 : FermatFails 1384 1296 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4580 : FermatFails 1382 1824 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4588 : FermatFails 1374 2160 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4590 : FermatFails 1372 1152 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4593 : FermatFails 1369 3060 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4597 : FermatFails 1365 4596 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4598 : FermatFails 1364 1980 := by decide +kernel

private def rows45 : List Row := [
  ([(7, 1), (643, 1)], 3852, 277),
  ([(2, 1), (2251, 1)], 2250, 0),
  ([(3, 1), (19, 1), (79, 1)], 2808, 23),
  ([(2, 3), (563, 1)], 2248, 1051),
  ([(5, 1), (17, 1), (53, 1)], 3328, 13),
  ([(2, 1), (3, 1), (751, 1)], 1500, 177481),
  ([(4507, 1)], 4506, 5),
  ([(2, 2), (7, 2), (23, 1)], 1848, 11),
  ([(3, 3), (167, 1)], 2988, 1618327),
  ([(2, 1), (5, 1), (11, 1), (41, 1)], 1600, 0),
  ([(13, 1), (347, 1)], 4152, 0),
  ([(2, 5), (3, 1), (47, 1)], 1472, 7),
  ([(4513, 1)], 4512, 5559007),
  ([(2, 1), (37, 1), (61, 1)], 2160, 3559949),
  ([(3, 1), (5, 1), (7, 1), (43, 1)], 2016, 7088047),
  ([(2, 2), (1129, 1)], 2256, 0),
  ([(4517, 1)], 4516, 13),
  ([(2, 1), (3, 2), (251, 1)], 1500, 307),
  ([(4519, 1)], 4518, 5),
  ([(2, 3), (5, 1), (113, 1)], 1792, 23),
  ([(3, 1), (11, 1), (137, 1)], 2720, 7),
  ([(2, 1), (7, 1), (17, 1), (19, 1)], 1728, 2267),
  ([(4523, 1)], 4522, 5),
  ([(2, 2), (3, 1), (13, 1), (29, 1)], 1344, 0),
  ([(5, 2), (181, 1)], 3600, 23),
  ([(2, 1), (31, 1), (73, 1)], 2160, 8369),
  ([(3, 2), (503, 1)], 3012, 19),
  ([(2, 4), (283, 1)], 2256, 29),
  ([(7, 1), (647, 1)], 3876, 2347),
  ([(2, 1), (3, 1), (5, 1), (151, 1)], 1200, 19),
  ([(23, 1), (197, 1)], 4312, 269),
  ([(2, 2), (11, 1), (103, 1)], 2040, 1619),
  ([(3, 1), (1511, 1)], 3020, 7),
  ([(2, 1), (2267, 1)], 2266, 1399),
  ([(5, 1), (907, 1)], 3624, 0),
  ([(2, 3), (3, 4), (7, 1)], 1296, 1249),
  ([(13, 1), (349, 1)], 4176, 29443),
  ([(2, 1), (2269, 1)], 2268, 11),
  ([(3, 1), (17, 1), (89, 1)], 2816, 7),
  ([(2, 2), (5, 1), (227, 1)], 1808, 6781),
  ([(19, 1), (239, 1)], 4284, 31),
  ([(2, 1), (3, 1), (757, 1)], 1512, 3253),
  ([(7, 1), (11, 1), (59, 1)], 3480, 647),
  ([(2, 6), (71, 1)], 2240, 53),
  ([(3, 2), (5, 1), (101, 1)], 2400, 19),
  ([(2, 1), (2273, 1)], 2272, 0),
  ([(4547, 1)], 4546, 5),
  ([(2, 2), (3, 1), (379, 1)], 1512, 311),
  ([(4549, 1)], 4548, 0),
  ([(2, 1), (5, 2), (7, 1), (13, 1)], 1440, 179),
  ([(3, 1), (37, 1), (41, 1)], 2880, 1051),
  ([(2, 3), (569, 1)], 2272, 23),
  ([(29, 1), (157, 1)], 4368, 47),
  ([(2, 1), (3, 2), (11, 1), (23, 1)], 1320, 0),
  ([(5, 1), (911, 1)], 3640, 257),
  ([(2, 2), (17, 1), (67, 1)], 2112, 37),
  ([(3, 1), (7, 2), (31, 1)], 2520, 1091),
  ([(2, 1), (43, 1), (53, 1)], 2184, 47),
  ([(47, 1), (97, 1)], 4416, 1879),
  ([(2, 4), (3, 1), (5, 1), (19, 1)], 1152, 761),
  ([(4561, 1)], 4560, 13721),
  ([(2, 1), (2281, 1)], 2280, 269),
  ([(3, 3), (13, 2)], 2808, 6673),
  ([(2, 2), (7, 1), (163, 1)], 1944, 0),
  ([(5, 1), (11, 1), (83, 1)], 3280, 13),
  ([(2, 1), (3, 1), (761, 1)], 1520, 7),
  ([(4567, 1)], 4566, 5),
  ([(2, 3), (571, 1)], 2280, 1734041),
  ([(3, 1), (1523, 1)], 3044, 7),
  ([(2, 1), (5, 1), (457, 1)], 1824, 1877),
  ([(7, 1), (653, 1)], 3912, 97),
  ([(2, 2), (3, 2), (127, 1)], 1512, 1759),
  ([(17, 1), (269, 1)], 4288, 71),
  ([(2, 1), (2287, 1)], 2286, 0),
  ([(3, 1), (5, 2), (61, 1)], 2400, 127),
  ([(2, 5), (11, 1), (13, 1)], 1920, 139),
  ([(23, 1), (199, 1)], 4356, 4919),
  ([(2, 1), (3, 1), (7, 1), (109, 1)], 1296, 0),
  ([(19, 1), (241, 1)], 4320, 2311),
  ([(2, 2), (5, 1), (229, 1)], 1824, 0),
  ([(3, 2), (509, 1)], 3048, 19),
  ([(2, 1), (29, 1), (79, 1)], 2184, 167),
  ([(4583, 1)], 4582, 5),
  ([(2, 3), (3, 1), (191, 1)], 1520, 7),
  ([(5, 1), (7, 1), (131, 1)], 3120, 149),
  ([(2, 1), (2293, 1)], 2292, 776651),
  ([(3, 1), (11, 1), (139, 1)], 2760, 59),
  ([(2, 2), (31, 1), (37, 1)], 2160, 0),
  ([(13, 1), (353, 1)], 4224, 11),
  ([(2, 1), (3, 3), (5, 1), (17, 1)], 1152, 0),
  ([(4591, 1)], 4590, 5),
  ([(2, 4), (7, 1), (41, 1)], 1920, 79),
  ([(3, 1), (1531, 1)], 3060, 0),
  ([(2, 1), (2297, 1)], 2296, 173183),
  ([(5, 1), (919, 1)], 3672, 11),
  ([(2, 2), (3, 1), (383, 1)], 1528, 3929),
  ([(4597, 1)], 4596, 0),
  ([(2, 1), (11, 2), (19, 1)], 1980, 0),
  ([(3, 2), (7, 1), (73, 1)], 2592, 1171),
  ([(2, 3), (5, 2), (23, 1)], 1760, 149)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem block45 : CompositeOn 4501 4601 :=
  checkBlock_sound 4501 rows45 (by decide +kernel)
    ⟨w4502, w4510, w4511, w4516, w4524, w4535, w4546, w4549, w4554, w4564, w4574, w4578, w4580,
     w4588, w4590, w4593, w4597, w4598, True.intro⟩

set_option maxRecDepth 100000 in
private def w4609 : FermatFails 1353 4180 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4612 : FermatFails 1350 2304 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4617 : FermatFails 1345 2916 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4622 : FermatFails 1340 2310 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4623 : FermatFails 1339 2904 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4627 : FermatFails 1335 3960 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4634 : FermatFails 1328 1980 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4636 : FermatFails 1326 2160 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4644 : FermatFails 1318 1512 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4646 : FermatFails 1316 2200 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4654 : FermatFails 1308 2136 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4664 : FermatFails 1298 2080 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4670 : FermatFails 1292 1864 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4676 : FermatFails 1286 1992 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4680 : FermatFails 1282 1152 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4682 : FermatFails 1280 2340 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4692 : FermatFails 1270 1408 := by decide +kernel

private def rows46 : List Row := [
  ([(43, 1), (107, 1)], 4452, 79),
  ([(2, 1), (3, 1), (13, 1), (59, 1)], 1392, 29),
  ([(4603, 1)], 4602, 5),
  ([(2, 2), (1151, 1)], 2300, 179951),
  ([(3, 1), (5, 1), (307, 1)], 2448, 1289),
  ([(2, 1), (7, 2), (47, 1)], 1932, 53),
  ([(17, 1), (271, 1)], 4320, 269131),
  ([(2, 9), (3, 2)], 1536, 461),
  ([(11, 1), (419, 1)], 4180, 0),
  ([(2, 1), (5, 1), (461, 1)], 1840, 127),
  ([(3, 1), (29, 1), (53, 1)], 2912, 7),
  ([(2, 2), (1153, 1)], 2304, 0),
  ([(7, 1), (659, 1)], 3948, 1997),
  ([(2, 1), (3, 1), (769, 1)], 1536, 853),
  ([(5, 1), (13, 1), (71, 1)], 3360, 2459),
  ([(2, 3), (577, 1)], 2304, 31),
  ([(3, 5), (19, 1)], 2916, 0),
  ([(2, 1), (2309, 1)], 2308, 11),
  ([(31, 1), (149, 1)], 4440, 83),
  ([(2, 2), (3, 1), (5, 1), (7, 1), (11, 1)], 960, 8117),
  ([(4621, 1)], 4620, 40283),
  ([(2, 1), (2311, 1)], 2310, 0),
  ([(3, 1), (23, 1), (67, 1)], 2904, 0),
  ([(2, 4), (17, 2)], 2176, 53),
  ([(5, 3), (37, 1)], 3600, 79),
  ([(2, 1), (3, 2), (257, 1)], 1536, 487),
  ([(7, 1), (661, 1)], 3960, 0),
  ([(2, 2), (13, 1), (89, 1)], 2112, 37),
  ([(3, 1), (1543, 1)], 3084, 11),
  ([(2, 1), (5, 1), (463, 1)], 1848, 83),
  ([(11, 1), (421, 1)], 4200, 19013),
  ([(2, 3), (3, 1), (193, 1)], 1536, 269),
  ([(41, 1), (113, 1)], 4480, 11939),
  ([(2, 1), (7, 1), (331, 1)], 1980, 0),
  ([(3, 2), (5, 1), (103, 1)], 2448, 417691),
  ([(2, 2), (19, 1), (61, 1)], 2160, 0),
  ([(4637, 1)], 4636, 13),
  ([(2, 1), (3, 1), (773, 1)], 1544, 7),
  ([(4639, 1)], 4638, 5),
  ([(2, 5), (5, 1), (29, 1)], 1792, 163),
  ([(3, 1), (7, 1), (13, 1), (17, 1)], 2304, 31),
  ([(2, 1), (11, 1), (211, 1)], 2100, 8641),
  ([(4643, 1)], 4642, 5),
  ([(2, 2), (3, 3), (43, 1)], 1512, 0),
  ([(5, 1), (929, 1)], 3712, 11),
  ([(2, 1), (23, 1), (101, 1)], 2200, 0),
  ([(3, 1), (1549, 1)], 3096, 149),
  ([(2, 3), (7, 1), (83, 1)], 1968, 11),
  ([(4649, 1)], 4648, 13),
  ([(2, 1), (3, 1), (5, 2), (31, 1)], 1200, 4457),
  ([(4651, 1)], 4650, 5),
  ([(2, 2), (1163, 1)], 2324, 19),
  ([(3, 2), (11, 1), (47, 1)], 2760, 19),
  ([(2, 1), (13, 1), (179, 1)], 2136, 0),
  ([(5, 1), (7, 2), (19, 1)], 3024, 281),
  ([(2, 4), (3, 1), (97, 1)], 1536, 233),
  ([(4657, 1)], 4656, 23),
  ([(2, 1), (17, 1), (137, 1)], 2176, 29),
  ([(3, 1), (1553, 1)], 3104, 7),
  ([(2, 2), (5, 1), (233, 1)], 1856, 11),
  ([(59, 1), (79, 1)], 4524, 31),
  ([(2, 1), (3, 2), (7, 1), (37, 1)], 1296, 47),
  ([(4663, 1)], 4662, 5),
  ([(2, 3), (11, 1), (53, 1)], 2080, 0),
  ([(3, 1), (5, 1), (311, 1)], 2480, 7),
  ([(2, 1), (2333, 1)], 2332, 367),
  ([(13, 1), (359, 1)], 4296, 97),
  ([(2, 2), (3, 1), (389, 1)], 1552, 19),
  ([(7, 1), (23, 1), (29, 1)], 3696, 149),
  ([(2, 1), (5, 1), (467, 1)], 1864, 0),
  ([(3, 3), (173, 1)], 3096, 67),
  ([(2, 6), (73, 1)], 2304, 107),
  ([(4673, 1)], 4672, 13),
  ([(2, 1), (3, 1), (19, 1), (41, 1)], 1440, 23),
  ([(5, 2), (11, 1), (17, 1)], 3200, 13),
  ([(2, 2), (7, 1), (167, 1)], 1992, 0),
  ([(3, 1), (1559, 1)], 3116, 7),
  ([(2, 1), (2339, 1)], 2338, 11),
  ([(4679, 1)], 4678, 5),
  ([(2, 3), (3, 2), (5, 1), (13, 1)], 1152, 0),
  ([(31, 1), (151, 1)], 4500, 17431),
  ([(2, 1), (2341, 1)], 2340, 0),
  ([(3, 1), (7, 1), (223, 1)], 2664, 257),
  ([(2, 2), (1171, 1)], 2340, 179),
  ([(5, 1), (937, 1)], 3744, 83267),
  ([(2, 1), (3, 1), (11, 1), (71, 1)], 1400, 7),
  ([(43, 1), (109, 1)], 4536, 8191),
  ([(2, 4), (293, 1)], 2336, 1721),
  ([(3, 2), (521, 1)], 3120, 19),
  ([(2, 1), (5, 1), (7, 1), (67, 1)], 1584, 37277),
  ([(4691, 1)], 4690, 5),
  ([(2, 2), (3, 1), (17, 1), (23, 1)], 1408, 0),
  ([(13, 1), (19, 2)], 4104, 22109),
  ([(2, 1), (2347, 1)], 2346, 5791),
  ([(3, 1), (5, 1), (313, 1)], 2496, 113),
  ([(2, 3), (587, 1)], 2344, 31),
  ([(7, 1), (11, 1), (61, 1)], 3600, 107),
  ([(2, 1), (3, 4), (29, 1)], 1512, 554017),
  ([(37, 1), (127, 1)], 4536, 257),
  ([(2, 2), (5, 2), (47, 1)], 1840, 977)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem block46 : CompositeOn 4601 4701 :=
  checkBlock_sound 4601 rows46 (by decide +kernel)
    ⟨w4609, w4612, w4617, w4622, w4623, w4627, w4634, w4636, w4644, w4646, w4654, w4664, w4670,
     w4676, w4680, w4682, w4692, True.intro⟩

set_option maxRecDepth 100000 in
private def w4701 : FermatFails 1261 3132 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4712 : FermatFails 1250 2160 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4714 : FermatFails 1248 2356 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4716 : FermatFails 1246 1560 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4722 : FermatFails 1240 1572 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4726 : FermatFails 1236 2208 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4732 : FermatFails 1230 1872 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4742 : FermatFails 1220 2370 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4744 : FermatFails 1218 2368 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4753 : FermatFails 1209 4032 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4758 : FermatFails 1204 1440 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4763 : FermatFails 1199 4320 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4764 : FermatFails 1198 1584 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4767 : FermatFails 1195 2712 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4771 : FermatFails 1191 4392 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4775 : FermatFails 1187 3800 := by decide +kernel

private def rows47 : List Row := [
  ([(3, 1), (1567, 1)], 3132, 0),
  ([(2, 1), (2351, 1)], 2350, 47),
  ([(4703, 1)], 4702, 5),
  ([(2, 5), (3, 1), (7, 2)], 1344, 139),
  ([(5, 1), (941, 1)], 3760, 47),
  ([(2, 1), (13, 1), (181, 1)], 2160, 5023),
  ([(3, 2), (523, 1)], 3132, 17),
  ([(2, 2), (11, 1), (107, 1)], 2120, 127),
  ([(17, 1), (277, 1)], 4416, 79),
  ([(2, 1), (3, 1), (5, 1), (157, 1)], 1248, 71),
  ([(7, 1), (673, 1)], 4032, 71),
  ([(2, 3), (19, 1), (31, 1)], 2160, 0),
  ([(3, 1), (1571, 1)], 3140, 7),
  ([(2, 1), (2357, 1)], 2356, 0),
  ([(5, 1), (23, 1), (41, 1)], 3520, 19),
  ([(2, 2), (3, 2), (131, 1)], 1560, 0),
  ([(53, 1), (89, 1)], 4576, 1093),
  ([(2, 1), (7, 1), (337, 1)], 2016, 223),
  ([(3, 1), (11, 2), (13, 1)], 2640, 70981),
  ([(2, 4), (5, 1), (59, 1)], 1856, 11),
  ([(4721, 1)], 4720, 13),
  ([(2, 1), (3, 1), (787, 1)], 1572, 0),
  ([(4723, 1)], 4722, 5),
  ([(2, 2), (1181, 1)], 2360, 19),
  ([(3, 3), (5, 2), (7, 1)], 2160, 333269),
  ([(2, 1), (17, 1), (139, 1)], 2208, 0),
  ([(29, 1), (163, 1)], 4536, 4153),
  ([(2, 3), (3, 1), (197, 1)], 1568, 7),
  ([(4729, 1)], 4728, 34019),
  ([(2, 1), (5, 1), (11, 1), (43, 1)], 1680, 7796153),
  ([(3, 1), (19, 1), (83, 1)], 2952, 47),
  ([(2, 2), (7, 1), (13, 2)], 1872, 0),
  ([(4733, 1)], 4732, 13),
  ([(2, 1), (3, 2), (263, 1)], 1572, 53299),
  ([(5, 1), (947, 1)], 3784, 240701),
  ([(2, 7), (37, 1)], 2304, 29),
  ([(3, 1), (1579, 1)], 3156, 2917),
  ([(2, 1), (23, 1), (103, 1)], 2244, 5261),
  ([(7, 1), (677, 1)], 4056, 958957),
  ([(2, 2), (3, 1), (5, 1), (79, 1)], 1248, 21601),
  ([(11, 1), (431, 1)], 4300, 83),
  ([(2, 1), (2371, 1)], 2370, 0),
  ([(3, 2), (17, 1), (31, 1)], 2880, 83),
  ([(2, 3), (593, 1)], 2368, 0),
  ([(5, 1), (13, 1), (73, 1)], 3456, 823),
  ([(2, 1), (3, 1), (7, 1), (113, 1)], 1344, 19),
  ([(47, 1), (101, 1)], 4600, 257),
  ([(2, 2), (1187, 1)], 2372, 37049),
  ([(3, 1), (1583, 1)], 3164, 7),
  ([(2, 1), (5, 3), (19, 1)], 1800, 523),
  ([(4751, 1)], 4750, 5),
  ([(2, 4), (3, 3), (11, 1)], 1440, 17333),
  ([(7, 2), (97, 1)], 4032, 0),
  ([(2, 1), (2377, 1)], 2376, 1187),
  ([(3, 1), (5, 1), (317, 1)], 2528, 7),
  ([(2, 2), (29, 1), (41, 1)], 2240, 1951),
  ([(67, 1), (71, 1)], 4620, 2237),
  ([(2, 1), (3, 1), (13, 1), (61, 1)], 1440, 0),
  ([(4759, 1)], 4758, 5),
  ([(2, 3), (5, 1), (7, 1), (17, 1)], 1536, 11),
  ([(3, 2), (23, 2)], 3036, 4021),
  ([(2, 1), (2381, 1)], 2380, 4752817),
  ([(11, 1), (433, 1)], 4320, 0),
  ([(2, 2), (3, 1), (397, 1)], 1584, 0),
  ([(5, 1), (953, 1)], 3808, 541),
  ([(2, 1), (2383, 1)], 2382, 271),
  ([(3, 1), (7, 1), (227, 1)], 2712, 0),
  ([(2, 5), (149, 1)], 2368, 11),
  ([(19, 1), (251, 1)], 4500, 1573813),
  ([(2, 1), (3, 2), (5, 1), (53, 1)], 1248, 499),
  ([(13, 1), (367, 1)], 4392, 0),
  ([(2, 2), (1193, 1)], 2384, 181),
  ([(3, 1), (37, 1), (43, 1)], 3024, 23),
  ([(2, 1), (7, 1), (11, 1), (31, 1)], 1800, 1831),
  ([(5, 2), (191, 1)], 3800, 0),
  ([(2, 3), (3, 1), (199, 1)], 1584, 31),
  ([(17, 1), (281, 1)], 4480, 41201),
  ([(2, 1), (2389, 1)], 2388, 11),
  ([(3, 4), (59, 1)], 3132, 17),
  ([(2, 2), (5, 1), (239, 1)], 1904, 467),
  ([(7, 1), (683, 1)], 4092, 6383989),
  ([(2, 1), (3, 1), (797, 1)], 1592, 7),
  ([(4783, 1)], 4782, 5),
  ([(2, 4), (13, 1), (23, 1)], 2112, 2521),
  ([(3, 1), (5, 1), (11, 1), (29, 1)], 2240, 7),
  ([(2, 1), (2393, 1)], 2392, 401),
  ([(4787, 1)], 4786, 5),
  ([(2, 2), (3, 2), (7, 1), (19, 1)], 1296, 359),
  ([(4789, 1)], 4788, 23),
  ([(2, 1), (5, 1), (479, 1)], 1912, 2441),
  ([(3, 1), (1597, 1)], 3192, 1693),
  ([(2, 3), (599, 1)], 2392, 3797),
  ([(4793, 1)], 4792, 13),
  ([(2, 1), (3, 1), (17, 1), (47, 1)], 1472, 7),
  ([(5, 1), (7, 1), (137, 1)], 3264, 3643),
  ([(2, 2), (11, 1), (109, 1)], 2160, 223),
  ([(3, 2), (13, 1), (41, 1)], 2880, 2179),
  ([(2, 1), (2399, 1)], 2398, 11),
  ([(4799, 1)], 4798, 5),
  ([(2, 6), (3, 1), (5, 2)], 1280, 7)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem block47 : CompositeOn 4701 4801 :=
  checkBlock_sound 4701 rows47 (by decide +kernel)
    ⟨w4701, w4712, w4714, w4716, w4722, w4726, w4732, w4742, w4744, w4753, w4758, w4763, w4764,
     w4767, w4771, w4775, True.intro⟩

set_option maxRecDepth 100000 in
private def w4801 : FermatFails 1161 4800 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4809 : FermatFails 1153 2736 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4818 : FermatFails 1144 1440 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4823 : FermatFails 1139 3744 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4827 : FermatFails 1135 3216 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4829 : FermatFails 1133 4380 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4832 : FermatFails 1130 2400 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4840 : FermatFails 1122 1760 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4844 : FermatFails 1118 2064 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4847 : FermatFails 1115 4680 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4851 : FermatFails 1111 2520 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4852 : FermatFails 1110 2424 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4853 : FermatFails 1109 4620 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4855 : FermatFails 1107 3880 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4858 : FermatFails 1104 2076 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4880 : FermatFails 1082 1920 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4881 : FermatFails 1081 3252 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4882 : FermatFails 1080 2440 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4887 : FermatFails 1075 3240 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4896 : FermatFails 1066 1536 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4898 : FermatFails 1064 2340 := by decide +kernel

private def rows48 : List Row := [
  ([(4801, 1)], 4800, 0),
  ([(2, 1), (7, 4)], 2058, 23497),
  ([(3, 1), (1601, 1)], 3200, 7),
  ([(2, 2), (1201, 1)], 2400, 7207),
  ([(5, 1), (31, 2)], 3720, 55717),
  ([(2, 1), (3, 3), (89, 1)], 1584, 31),
  ([(11, 1), (19, 1), (23, 1)], 3960, 79),
  ([(2, 3), (601, 1)], 2400, 37),
  ([(3, 1), (7, 1), (229, 1)], 2736, 0),
  ([(2, 1), (5, 1), (13, 1), (37, 1)], 1728, 67),
  ([(17, 1), (283, 1)], 4512, 641),
  ([(2, 2), (3, 1), (401, 1)], 1600, 19417),
  ([(4813, 1)], 4812, 53),
  ([(2, 1), (29, 1), (83, 1)], 2296, 53),
  ([(3, 2), (5, 1), (107, 1)], 2544, 19),
  ([(2, 4), (7, 1), (43, 1)], 2016, 281),
  ([(4817, 1)], 4816, 13),
  ([(2, 1), (3, 1), (11, 1), (73, 1)], 1440, 0),
  ([(61, 1), (79, 1)], 4680, 11503),
  ([(2, 2), (5, 1), (241, 1)], 1920, 47),
  ([(3, 1), (1607, 1)], 3212, 7),
  ([(2, 1), (2411, 1)], 2410, 83),
  ([(7, 1), (13, 1), (53, 1)], 3744, 0),
  ([(2, 3), (3, 2), (67, 1)], 1584, 59),
  ([(5, 2), (193, 1)], 3840, 293),
  ([(2, 1), (19, 1), (127, 1)], 2268, 67),
  ([(3, 1), (1609, 1)], 3216, 0),
  ([(2, 2), (17, 1), (71, 1)], 2240, 967),
  ([(11, 1), (439, 1)], 4380, 0),
  ([(2, 1), (3, 1), (5, 1), (7, 1), (23, 1)], 1056, 11),
  ([(4831, 1)], 4830, 5),
  ([(2, 5), (151, 1)], 2400, 0),
  ([(3, 3), (179, 1)], 3204, 23),
  ([(2, 1), (2417, 1)], 2416, 487741),
  ([(5, 1), (967, 1)], 3864, 3373),
  ([(2, 2), (3, 1), (13, 1), (31, 1)], 1440, 146801),
  ([(7, 1), (691, 1)], 4140, 29),
  ([(2, 1), (41, 1), (59, 1)], 2320, 31723),
  ([(3, 1), (1613, 1)], 3224, 7),
  ([(2, 3), (5, 1), (11, 2)], 1760, 0),
  ([(47, 1), (103, 1)], 4692, 233),
  ([(2, 1), (3, 2), (269, 1)], 1608, 6985361),
  ([(29, 1), (167, 1)], 4648, 257),
  ([(2, 2), (7, 1), (173, 1)], 2064, 0),
  ([(3, 1), (5, 1), (17, 1), (19, 1)], 2304, 2113),
  ([(2, 1), (2423, 1)], 2422, 311),
  ([(37, 1), (131, 1)], 4680, 0),
  ([(2, 4), (3, 1), (101, 1)], 1600, 149),
  ([(13, 1), (373, 1)], 4464, 11),
  ([(2, 1), (5, 2), (97, 1)], 1920, 33893),
  ([(3, 2), (7, 2), (11, 1)], 2520, 0),
  ([(2, 2), (1213, 1)], 2424, 0),
  ([(23, 1), (211, 1)], 4620, 0),
  ([(2, 1), (3, 1), (809, 1)], 1616, 7),
  ([(5, 1), (971, 1)], 3880, 0),
  ([(2, 3), (607, 1)], 2424, 31),
  ([(3, 1), (1619, 1)], 3236, 7),
  ([(2, 1), (7, 1), (347, 1)], 2076, 0),
  ([(43, 1), (113, 1)], 4704, 11),
  ([(2, 2), (3, 5), (5, 1)], 1296, 11),
  ([(4861, 1)], 4860, 83),
  ([(2, 1), (11, 1), (13, 1), (17, 1)], 1920, 137),
  ([(3, 1), (1621, 1)], 3240, 571),
  ([(2, 8), (19, 1)], 2304, 8581399),
  ([(5, 1), (7, 1), (139, 1)], 3312, 11),
  ([(2, 1), (3, 1), (811, 1)], 1620, 23),
  ([(31, 1), (157, 1)], 4680, 5279),
  ([(2, 2), (1217, 1)], 2432, 19),
  ([(3, 2), (541, 1)], 3240, 127),
  ([(2, 1), (5, 1), (487, 1)], 1944, 4324471),
  ([(4871, 1)], 4870, 5),
  ([(2, 3), (3, 1), (7, 1), (29, 1)], 1344, 19),
  ([(11, 1), (443, 1)], 4420, 113),
  ([(2, 1), (2437, 1)], 2436, 3433),
  ([(3, 1), (5, 3), (13, 1)], 2400, 641),
  ([(2, 2), (23, 1), (53, 1)], 2288, 127),
  ([(4877, 1)], 4876, 13),
  ([(2, 1), (3, 2), (271, 1)], 1620, 479),
  ([(7, 1), (17, 1), (41, 1)], 3840, 521),
  ([(2, 4), (5, 1), (61, 1)], 1920, 0),
  ([(3, 1), (1627, 1)], 3252, 0),
  ([(2, 1), (2441, 1)], 2440, 0),
  ([(19, 1), (257, 1)], 4608, 23),
  ([(2, 2), (3, 1), (11, 1), (37, 1)], 1440, 131),
  ([(5, 1), (977, 1)], 3904, 5417),
  ([(2, 1), (7, 1), (349, 1)], 2088, 1361),
  ([(3, 3), (181, 1)], 3240, 0),
  ([(2, 3), (13, 1), (47, 1)], 2208, 11),
  ([(4889, 1)], 4888, 13),
  ([(2, 1), (3, 1), (5, 1), (163, 1)], 1296, 11),
  ([(67, 1), (73, 1)], 4752, 137),
  ([(2, 2), (1223, 1)], 2444, 1667),
  ([(3, 1), (7, 1), (233, 1)], 2784, 569),
  ([(2, 1), (2447, 1)], 2446, 9815459),
  ([(5, 1), (11, 1), (89, 1)], 3520, 19),
  ([(2, 5), (3, 2), (17, 1)], 1536, 0),
  ([(59, 1), (83, 1)], 4756, 12253),
  ([(2, 1), (31, 1), (79, 1)], 2340, 0),
  ([(3, 1), (23, 1), (71, 1)], 3080, 7),
  ([(2, 2), (5, 2), (7, 2)], 1680, 48733)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem block48 : CompositeOn 4801 4901 :=
  checkBlock_sound 4801 rows48 (by decide +kernel)
    ⟨w4801, w4809, w4818, w4823, w4827, w4829, w4832, w4840, w4844, w4847, w4851, w4852, w4853,
     w4855, w4858, w4880, w4881, w4882, w4887, w4896, w4898, True.intro⟩

set_option maxRecDepth 100000 in
private def w4901 : FermatFails 1061 4368 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4910 : FermatFails 1052 1960 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4915 : FermatFails 1047 3928 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4924 : FermatFails 1038 2460 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4934 : FermatFails 1028 2466 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4953 : FermatFails 1009 3024 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4954 : FermatFails 1008 2476 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4961 : FermatFails 1001 4400 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4963 : FermatFails 999 4248 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4964 : FermatFails 998 2304 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4970 : FermatFails 992 1680 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4988 : FermatFails 974 2352 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4990 : FermatFails 972 1992 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4996 : FermatFails 966 2496 := by decide +kernel

set_option maxRecDepth 100000 in
private def w4997 : FermatFails 965 4716 := by decide +kernel

private def rows49 : List Row := [
  ([(13, 2), (29, 1)], 4368, 0),
  ([(2, 1), (3, 1), (19, 1), (43, 1)], 1512, 47),
  ([(4903, 1)], 4902, 5),
  ([(2, 3), (613, 1)], 2448, 23),
  ([(3, 2), (5, 1), (109, 1)], 2592, 11),
  ([(2, 1), (11, 1), (223, 1)], 2220, 6089),
  ([(7, 1), (701, 1)], 4200, 97),
  ([(2, 2), (3, 1), (409, 1)], 1632, 19),
  ([(4909, 1)], 4908, 2339),
  ([(2, 1), (5, 1), (491, 1)], 1960, 0),
  ([(3, 1), (1637, 1)], 3272, 7),
  ([(2, 4), (307, 1)], 2448, 269),
  ([(17, 3)], 4624, 13),
  ([(2, 1), (3, 3), (7, 1), (13, 1)], 1296, 197),
  ([(5, 1), (983, 1)], 3928, 0),
  ([(2, 2), (1229, 1)], 2456, 443),
  ([(3, 1), (11, 1), (149, 1)], 2960, 7),
  ([(2, 1), (2459, 1)], 2458, 11),
  ([(4919, 1)], 4918, 5),
  ([(2, 3), (3, 1), (5, 1), (41, 1)], 1280, 7),
  ([(7, 1), (19, 1), (37, 1)], 3888, 29),
  ([(2, 1), (23, 1), (107, 1)], 2332, 79),
  ([(3, 2), (547, 1)], 3276, 17),
  ([(2, 2), (1231, 1)], 2460, 0),
  ([(5, 2), (197, 1)], 3920, 19),
  ([(2, 1), (3, 1), (821, 1)], 1640, 7),
  ([(13, 1), (379, 1)], 4536, 11443),
  ([(2, 6), (7, 1), (11, 1)], 1920, 2647),
  ([(3, 1), (31, 1), (53, 1)], 3120, 69737),
  ([(2, 1), (5, 1), (17, 1), (29, 1)], 1792, 37),
  ([(4931, 1)], 4930, 5),
  ([(2, 2), (3, 2), (137, 1)], 1632, 29),
  ([(4933, 1)], 4932, 1553),
  ([(2, 1), (2467, 1)], 2466, 0),
  ([(3, 1), (5, 1), (7, 1), (47, 1)], 2208, 101),
  ([(2, 3), (617, 1)], 2464, 31),
  ([(4937, 1)], 4936, 13),
  ([(2, 1), (3, 1), (823, 1)], 1644, 29),
  ([(11, 1), (449, 1)], 4480, 37),
  ([(2, 2), (5, 1), (13, 1), (19, 1)], 1728, 139),
  ([(3, 4), (61, 1)], 3240, 173),
  ([(2, 1), (7, 1), (353, 1)], 2112, 1049),
  ([(4943, 1)], 4942, 5),
  ([(2, 4), (3, 1), (103, 1)], 1632, 19),
  ([(5, 1), (23, 1), (43, 1)], 3696, 15473),
  ([(2, 1), (2473, 1)], 2472, 6007),
  ([(3, 1), (17, 1), (97, 1)], 3072, 139),
  ([(2, 2), (1237, 1)], 2472, 1544573),
  ([(7, 2), (101, 1)], 4200, 83),
  ([(2, 1), (3, 2), (5, 2), (11, 1)], 1200, 547),
  ([(4951, 1)], 4950, 5),
  ([(2, 3), (619, 1)], 2472, 37),
  ([(3, 1), (13, 1), (127, 1)], 3024, 0),
  ([(2, 1), (2477, 1)], 2476, 0),
  ([(5, 1), (991, 1)], 3960, 47),
  ([(2, 2), (3, 1), (7, 1), (59, 1)], 1392, 251),
  ([(4957, 1)], 4956, 59),
  ([(2, 1), (37, 1), (67, 1)], 2376, 2633),
  ([(3, 2), (19, 1), (29, 1)], 3024, 11),
  ([(2, 5), (5, 1), (31, 1)], 1920, 14843),
  ([(11, 2), (41, 1)], 4400, 0),
  ([(2, 1), (3, 1), (827, 1)], 1652, 7),
  ([(7, 1), (709, 1)], 4248, 0),
  ([(2, 2), (17, 1), (73, 1)], 2304, 0),
  ([(3, 1), (5, 1), (331, 1)], 2640, 94837),
  ([(2, 1), (13, 1), (191, 1)], 2280, 2917),
  ([(4967, 1)], 4966, 5),
  ([(2, 3), (3, 3), (23, 1)], 1584, 281),
  ([(4969, 1)], 4968, 53),
  ([(2, 1), (5, 1), (7, 1), (71, 1)], 1680, 0),
  ([(3, 1), (1657, 1)], 3312, 65537),
  ([(2, 2), (11, 1), (113, 1)], 2240, 163),
  ([(4973, 1)], 4972, 13),
  ([(2, 1), (3, 1), (829, 1)], 1656, 67),
  ([(5, 2), (199, 1)], 3960, 131071),
  ([(2, 4), (311, 1)], 2480, 29),
  ([(3, 2), (7, 1), (79, 1)], 2808, 131),
  ([(2, 1), (19, 1), (131, 1)], 2340, 293),
  ([(13, 1), (383, 1)], 4584, 11),
  ([(2, 2), (3, 1), (5, 1), (83, 1)], 1312, 13451),
  ([(17, 1), (293, 1)], 4672, 10313),
  ([(2, 1), (47, 1), (53, 1)], 2392, 587),
  ([(3, 1), (11, 1), (151, 1)], 3000, 3593),
  ([(2, 3), (7, 1), (89, 1)], 2112, 6058813),
  ([(5, 1), (997, 1)], 3984, 139),
  ([(2, 1), (3, 2), (277, 1)], 1656, 239),
  ([(4987, 1)], 4986, 5),
  ([(2, 2), (29, 1), (43, 1)], 2352, 0),
  ([(3, 1), (1663, 1)], 3324, 11),
  ([(2, 1), (5, 1), (499, 1)], 1992, 0),
  ([(7, 1), (23, 1), (31, 1)], 3960, 107),
  ([(2, 7), (3, 1), (13, 1)], 1536, 509),
  ([(4993, 1)], 4992, 35279),
  ([(2, 1), (11, 1), (227, 1)], 2260, 29),
  ([(3, 3), (5, 1), (37, 1)], 2592, 11),
  ([(2, 2), (1249, 1)], 2496, 0),
  ([(19, 1), (263, 1)], 4716, 0),
  ([(2, 1), (3, 1), (7, 2), (17, 1)], 1344, 19),
  ([(4999, 1)], 4998, 5),
  ([(2, 3), (5, 4)], 2000, 23)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem block49 : CompositeOn 4901 5001 :=
  checkBlock_sound 4901 rows49 (by decide +kernel)
    ⟨w4901, w4910, w4915, w4924, w4934, w4953, w4954, w4961, w4963, w4964, w4970, w4988, w4990,
     w4996, w4997, True.intro⟩

set_option maxRecDepth 100000 in
private def w5025 : FermatFails 937 2640 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5032 : FermatFails 930 2304 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5035 : FermatFails 927 3744 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5036 : FermatFails 926 2516 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5048 : FermatFails 914 2520 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5053 : FermatFails 909 4860 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5055 : FermatFails 907 2688 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5062 : FermatFails 900 2530 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5066 : FermatFails 896 2368 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5084 : FermatFails 878 2400 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5089 : FermatFails 873 4356 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5094 : FermatFails 868 1692 := by decide +kernel

private def rows50 : List Row := [
  ([(3, 1), (1667, 1)], 3332, 7),
  ([(2, 1), (41, 1), (61, 1)], 2400, 79),
  ([(5003, 1)], 5002, 5),
  ([(2, 2), (3, 2), (139, 1)], 1656, 61),
  ([(5, 1), (7, 1), (11, 1), (13, 1)], 2880, 29),
  ([(2, 1), (2503, 1)], 2502, 857),
  ([(3, 1), (1669, 1)], 3336, 1171),
  ([(2, 4), (313, 1)], 2496, 229),
  ([(5009, 1)], 5008, 13),
  ([(2, 1), (3, 1), (5, 1), (167, 1)], 1328, 7),
  ([(5011, 1)], 5010, 5),
  ([(2, 2), (7, 1), (179, 1)], 2136, 53),
  ([(3, 2), (557, 1)], 3336, 19),
  ([(2, 1), (23, 1), (109, 1)], 2376, 431),
  ([(5, 1), (17, 1), (59, 1)], 3712, 11),
  ([(2, 3), (3, 1), (11, 1), (19, 1)], 1440, 1319),
  ([(29, 1), (173, 1)], 4816, 12647),
  ([(2, 1), (13, 1), (193, 1)], 2304, 65993),
  ([(3, 1), (7, 1), (239, 1)], 2856, 191),
  ([(2, 2), (5, 1), (251, 1)], 2000, 349),
  ([(5021, 1)], 5020, 13),
  ([(2, 1), (3, 4), (31, 1)], 1620, 53),
  ([(5023, 1)], 5022, 5),
  ([(2, 5), (157, 1)], 2496, 3307),
  ([(3, 1), (5, 2), (67, 1)], 2640, 0),
  ([(2, 1), (7, 1), (359, 1)], 2148, 9679),
  ([(11, 1), (457, 1)], 4560, 541),
  ([(2, 2), (3, 1), (419, 1)], 1672, 461),
  ([(47, 1), (107, 1)], 4876, 53),
  ([(2, 1), (5, 1), (503, 1)], 2008, 127),
  ([(3, 2), (13, 1), (43, 1)], 3024, 31),
  ([(2, 3), (17, 1), (37, 1)], 2304, 0),
  ([(7, 1), (719, 1)], 4308, 29),
  ([(2, 1), (3, 1), (839, 1)], 1676, 7),
  ([(5, 1), (19, 1), (53, 1)], 3744, 0),
  ([(2, 2), (1259, 1)], 2516, 0),
  ([(3, 1), (23, 1), (73, 1)], 3168, 98207),
  ([(2, 1), (11, 1), (229, 1)], 2280, 83),
  ([(5039, 1)], 5038, 5),
  ([(2, 4), (3, 2), (5, 1), (7, 1)], 1152, 6435043),
  ([(71, 2)], 4970, 16073),
  ([(2, 1), (2521, 1)], 2520, 491),
  ([(3, 1), (41, 2)], 3280, 863),
  ([(2, 2), (13, 1), (97, 1)], 2304, 29),
  ([(5, 1), (1009, 1)], 4032, 11),
  ([(2, 1), (3, 1), (29, 2)], 1624, 19),
  ([(7, 2), (103, 1)], 4284, 4421),
  ([(2, 3), (631, 1)], 2520, 0),
  ([(3, 3), (11, 1), (17, 1)], 2880, 367),
  ([(2, 1), (5, 2), (101, 1)], 2000, 81649),
  ([(5051, 1)], 5050, 5),
  ([(2, 2), (3, 1), (421, 1)], 1680, 37643),
  ([(31, 1), (163, 1)], 4860, 0),
  ([(2, 1), (7, 1), (19, 2)], 2052, 44203),
  ([(3, 1), (5, 1), (337, 1)], 2688, 0),
  ([(2, 6), (79, 1)], 2496, 2851151),
  ([(13, 1), (389, 1)], 4656, 877),
  ([(2, 1), (3, 2), (281, 1)], 1680, 70457),
  ([(5059, 1)], 5058, 5),
  ([(2, 2), (5, 1), (11, 1), (23, 1)], 1760, 332987),
  ([(3, 1), (7, 1), (241, 1)], 2880, 29),
  ([(2, 1), (2531, 1)], 2530, 0),
  ([(61, 1), (83, 1)], 4920, 10463),
  ([(2, 3), (3, 1), (211, 1)], 1680, 90971),
  ([(5, 1), (1013, 1)], 4048, 224401),
  ([(2, 1), (17, 1), (149, 1)], 2368, 0),
  ([(3, 2), (563, 1)], 3372, 17),
  ([(2, 2), (7, 1), (181, 1)], 2160, 139861),
  ([(37, 1), (137, 1)], 4896, 113),
  ([(2, 1), (3, 1), (5, 1), (13, 2)], 1248, 1117),
  ([(11, 1), (461, 1)], 4600, 53),
  ([(2, 4), (317, 1)], 2528, 29),
  ([(3, 1), (19, 1), (89, 1)], 3168, 181),
  ([(2, 1), (43, 1), (59, 1)], 2436, 19483),
  ([(5, 2), (7, 1), (29, 1)], 3360, 4695517),
  ([(2, 2), (3, 3), (47, 1)], 1656, 59),
  ([(5077, 1)], 5076, 3697),
  ([(2, 1), (2539, 1)], 2538, 11),
  ([(3, 1), (1693, 1)], 3384, 11),
  ([(2, 3), (5, 1), (127, 1)], 2016, 11),
  ([(5081, 1)], 5080, 13),
  ([(2, 1), (3, 1), (7, 1), (11, 2)], 1320, 137),
  ([(13, 1), (17, 1), (23, 1)], 4224, 149),
  ([(2, 2), (31, 1), (41, 1)], 2400, 0),
  ([(3, 2), (5, 1), (113, 1)], 2688, 19),
  ([(2, 1), (2543, 1)], 2542, 10091),
  ([(5087, 1)], 5086, 5),
  ([(2, 5), (3, 1), (53, 1)], 1664, 7),
  ([(7, 1), (727, 1)], 4356, 0),
  ([(2, 1), (5, 1), (509, 1)], 2032, 37217),
  ([(3, 1), (1697, 1)], 3392, 7),
  ([(2, 2), (19, 1), (67, 1)], 2376, 71),
  ([(11, 1), (463, 1)], 4620, 157),
  ([(2, 1), (3, 2), (283, 1)], 1692, 0),
  ([(5, 1), (1019, 1)], 4072, 11),
  ([(2, 3), (7, 2), (13, 1)], 2016, 281),
  ([(3, 1), (1699, 1)], 3396, 163),
  ([(2, 1), (2549, 1)], 2548, 11),
  ([(5099, 1)], 5098, 5),
  ([(2, 2), (3, 1), (5, 2), (17, 1)], 1280, 7)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem block50 : CompositeOn 5001 5101 :=
  checkBlock_sound 5001 rows50 (by decide +kernel)
    ⟨w5025, w5032, w5035, w5036, w5048, w5053, w5055, w5062, w5066, w5084, w5089, w5094,
     True.intro⟩

set_option maxRecDepth 100000 in
private def w5101 : FermatFails 861 5100 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5108 : FermatFails 854 2552 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5109 : FermatFails 853 3120 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5123 : FermatFails 839 4968 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5138 : FermatFails 824 2196 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5143 : FermatFails 819 4968 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5149 : FermatFails 813 4860 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5174 : FermatFails 788 2376 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5177 : FermatFails 785 4980 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5182 : FermatFails 780 2590 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5185 : FermatFails 777 3840 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5187 : FermatFails 775 2592 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5194 : FermatFails 768 2184 := by decide +kernel

private def rows51 : List Row := [
  ([(5101, 1)], 5100, 0),
  ([(2, 1), (2551, 1)], 2550, 521),
  ([(3, 6), (7, 1)], 2916, 3023),
  ([(2, 4), (11, 1), (29, 1)], 2240, 3623),
  ([(5, 1), (1021, 1)], 4080, 5381),
  ([(2, 1), (3, 1), (23, 1), (37, 1)], 1584, 31),
  ([(5107, 1)], 5106, 5),
  ([(2, 2), (1277, 1)], 2552, 0),
  ([(3, 1), (13, 1), (131, 1)], 3120, 0),
  ([(2, 1), (5, 1), (7, 1), (73, 1)], 1728, 1039),
  ([(19, 1), (269, 1)], 4824, 31),
  ([(2, 3), (3, 2), (71, 1)], 1680, 2011),
  ([(5113, 1)], 5112, 67),
  ([(2, 1), (2557, 1)], 2556, 4787),
  ([(3, 1), (5, 1), (11, 1), (31, 1)], 2400, 1021),
  ([(2, 2), (1279, 1)], 2556, 32467),
  ([(7, 1), (17, 1), (43, 1)], 4032, 16189),
  ([(2, 1), (3, 1), (853, 1)], 1704, 61),
  ([(5119, 1)], 5118, 5),
  ([(2, 10), (5, 1)], 2048, 139),
  ([(3, 2), (569, 1)], 3408, 19),
  ([(2, 1), (13, 1), (197, 1)], 2352, 4933),
  ([(47, 1), (109, 1)], 4968, 0),
  ([(2, 2), (3, 1), (7, 1), (61, 1)], 1440, 163),
  ([(5, 3), (41, 1)], 4000, 113),
  ([(2, 1), (11, 1), (233, 1)], 2320, 79),
  ([(3, 1), (1709, 1)], 3416, 7),
  ([(2, 3), (641, 1)], 2560, 67),
  ([(23, 1), (223, 1)], 4884, 11),
  ([(2, 1), (3, 3), (5, 1), (19, 1)], 1296, 11),
  ([(7, 1), (733, 1)], 4392, 257),
  ([(2, 2), (1283, 1)], 2564, 181),
  ([(3, 1), (29, 1), (59, 1)], 3248, 7),
  ([(2, 1), (17, 1), (151, 1)], 2400, 29),
  ([(5, 1), (13, 1), (79, 1)], 3744, 127),
  ([(2, 4), (3, 1), (107, 1)], 1696, 19),
  ([(11, 1), (467, 1)], 4660, 138337),
  ([(2, 1), (7, 1), (367, 1)], 2196, 0),
  ([(3, 2), (571, 1)], 3420, 17),
  ([(2, 2), (5, 1), (257, 1)], 2048, 1423),
  ([(53, 1), (97, 1)], 4992, 90533),
  ([(2, 1), (3, 1), (857, 1)], 1712, 7),
  ([(37, 1), (139, 1)], 4968, 0),
  ([(2, 3), (643, 1)], 2568, 223),
  ([(3, 1), (5, 1), (7, 3)], 2352, 11),
  ([(2, 1), (31, 1), (83, 1)], 2460, 223151),
  ([(5147, 1)], 5146, 5),
  ([(2, 2), (3, 2), (11, 1), (13, 1)], 1440, 59),
  ([(19, 1), (271, 1)], 4860, 0),
  ([(2, 1), (5, 2), (103, 1)], 2040, 3313),
  ([(3, 1), (17, 1), (101, 1)], 3200, 7),
  ([(2, 5), (7, 1), (23, 1)], 2112, 197),
  ([(5153, 1)], 5152, 13),
  ([(2, 1), (3, 1), (859, 1)], 1716, 4111),
  ([(5, 1), (1031, 1)], 4120, 37),
  ([(2, 2), (1289, 1)], 2576, 19),
  ([(3, 3), (191, 1)], 3420, 1283),
  ([(2, 1), (2579, 1)], 2578, 11),
  ([(7, 1), (11, 1), (67, 1)], 3960, 541),
  ([(2, 3), (3, 1), (5, 1), (43, 1)], 1344, 19),
  ([(13, 1), (397, 1)], 4752, 2003),
  ([(2, 1), (29, 1), (89, 1)], 2464, 61729),
  ([(3, 1), (1721, 1)], 3440, 7),
  ([(2, 2), (1291, 1)], 2580, 5857),
  ([(5, 1), (1033, 1)], 4128, 47),
  ([(2, 1), (3, 2), (7, 1), (41, 1)], 1440, 219091),
  ([(5167, 1)], 5166, 5),
  ([(2, 4), (17, 1), (19, 1)], 2304, 81101),
  ([(3, 1), (1723, 1)], 3444, 11),
  ([(2, 1), (5, 1), (11, 1), (47, 1)], 1840, 127),
  ([(5171, 1)], 5170, 5),
  ([(2, 2), (3, 1), (431, 1)], 1720, 1558619),
  ([(7, 1), (739, 1)], 4428, 61),
  ([(2, 1), (13, 1), (199, 1)], 2376, 0),
  ([(3, 2), (5, 2), (23, 1)], 2640, 857),
  ([(2, 3), (647, 1)], 2584, 31),
  ([(31, 1), (167, 1)], 4980, 0),
  ([(2, 1), (3, 1), (863, 1)], 1724, 7),
  ([(5179, 1)], 5178, 5),
  ([(2, 2), (5, 1), (7, 1), (37, 1)], 1728, 1453),
  ([(3, 1), (11, 1), (157, 1)], 3120, 1303),
  ([(2, 1), (2591, 1)], 2590, 0),
  ([(71, 1), (73, 1)], 5040, 8087),
  ([(2, 6), (3, 4)], 1728, 127),
  ([(5, 1), (17, 1), (61, 1)], 3840, 0),
  ([(2, 1), (2593, 1)], 2592, 401),
  ([(3, 1), (7, 1), (13, 1), (19, 1)], 2592, 0),
  ([(2, 2), (1297, 1)], 2592, 863),
  ([(5189, 1)], 5188, 13),
  ([(2, 1), (3, 1), (5, 1), (173, 1)], 1376, 7),
  ([(29, 1), (179, 1)], 4984, 31),
  ([(2, 3), (11, 1), (59, 1)], 2320, 179),
  ([(3, 2), (577, 1)], 3456, 83),
  ([(2, 1), (7, 2), (53, 1)], 2184, 0),
  ([(5, 1), (1039, 1)], 4152, 11),
  ([(2, 2), (3, 1), (433, 1)], 1728, 14593),
  ([(5197, 1)], 5196, 47),
  ([(2, 1), (23, 1), (113, 1)], 2464, 107),
  ([(3, 1), (1733, 1)], 3464, 7),
  ([(2, 4), (5, 2), (13, 1)], 1920, 29)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem block51 : CompositeOn 5101 5201 :=
  checkBlock_sound 5101 rows51 (by decide +kernel)
    ⟨w5101, w5108, w5109, w5123, w5138, w5143, w5149, w5174, w5177, w5182, w5185, w5187, w5194,
     True.intro⟩

set_option maxRecDepth 100000 in
private def w5209 : FermatFails 753 5208 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5210 : FermatFails 752 2080 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5216 : FermatFails 746 2592 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5219 : FermatFails 743 4896 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5221 : FermatFails 741 4972 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5253 : FermatFails 709 3264 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5255 : FermatFails 707 4200 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5256 : FermatFails 706 1728 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5266 : FermatFails 696 2632 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5277 : FermatFails 685 3516 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5278 : FermatFails 684 2016 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5287 : FermatFails 675 4960 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5288 : FermatFails 674 2640 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5289 : FermatFails 673 3360 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5292 : FermatFails 670 1512 := by decide +kernel

private def rows52 : List Row := [
  ([(7, 1), (743, 1)], 4452, 53),
  ([(2, 1), (3, 2), (17, 2)], 1632, 47),
  ([(11, 2), (43, 1)], 4620, 17),
  ([(2, 2), (1301, 1)], 2600, 2099),
  ([(3, 1), (5, 1), (347, 1)], 2768, 7),
  ([(2, 1), (19, 1), (137, 1)], 2448, 71),
  ([(41, 1), (127, 1)], 5040, 18691),
  ([(2, 3), (3, 1), (7, 1), (31, 1)], 1440, 137),
  ([(5209, 1)], 5208, 0),
  ([(2, 1), (5, 1), (521, 1)], 2080, 0),
  ([(3, 3), (193, 1)], 3456, 49921),
  ([(2, 2), (1303, 1)], 2604, 739),
  ([(13, 1), (401, 1)], 4800, 6421),
  ([(2, 1), (3, 1), (11, 1), (79, 1)], 1560, 19),
  ([(5, 1), (7, 1), (149, 1)], 3552, 11),
  ([(2, 5), (163, 1)], 2592, 0),
  ([(3, 1), (37, 1), (47, 1)], 3312, 53),
  ([(2, 1), (2609, 1)], 2608, 11),
  ([(17, 1), (307, 1)], 4896, 0),
  ([(2, 2), (3, 2), (5, 1), (29, 1)], 1344, 137),
  ([(23, 1), (227, 1)], 4972, 0),
  ([(2, 1), (7, 1), (373, 1)], 2232, 521),
  ([(3, 1), (1741, 1)], 3480, 373),
  ([(2, 3), (653, 1)], 2608, 107),
  ([(5, 2), (11, 1), (19, 1)], 3600, 276839),
  ([(2, 1), (3, 1), (13, 1), (67, 1)], 1584, 31),
  ([(5227, 1)], 5226, 5),
  ([(2, 2), (1307, 1)], 2612, 19),
  ([(3, 2), (7, 1), (83, 1)], 2952, 41),
  ([(2, 1), (5, 1), (523, 1)], 2088, 53),
  ([(5231, 1)], 5230, 5),
  ([(2, 4), (3, 1), (109, 1)], 1728, 4073),
  ([(5233, 1)], 5232, 2591),
  ([(2, 1), (2617, 1)], 2616, 1361),
  ([(3, 1), (5, 1), (349, 1)], 2784, 36919),
  ([(2, 2), (7, 1), (11, 1), (17, 1)], 1920, 191),
  ([(5237, 1)], 5236, 13),
  ([(2, 1), (3, 3), (97, 1)], 1728, 11),
  ([(13, 2), (31, 1)], 4680, 1553),
  ([(2, 3), (5, 1), (131, 1)], 2080, 29),
  ([(3, 1), (1747, 1)], 3492, 2113),
  ([(2, 1), (2621, 1)], 2620, 173),
  ([(7, 2), (107, 1)], 4452, 17),
  ([(2, 2), (3, 1), (19, 1), (23, 1)], 1584, 661),
  ([(5, 1), (1049, 1)], 4192, 11),
  ([(2, 1), (43, 1), (61, 1)], 2520, 2381),
  ([(3, 2), (11, 1), (53, 1)], 3120, 19),
  ([(2, 7), (41, 1)], 2560, 919),
  ([(29, 1), (181, 1)], 5040, 227),
  ([(2, 1), (3, 1), (5, 3), (7, 1)], 1200, 19),
  ([(59, 1), (89, 1)], 5104, 31),
  ([(2, 2), (13, 1), (101, 1)], 2400, 21977),
  ([(3, 1), (17, 1), (103, 1)], 3264, 0),
  ([(2, 1), (37, 1), (71, 1)], 2520, 523),
  ([(5, 1), (1051, 1)], 4200, 0),
  ([(2, 3), (3, 2), (73, 1)], 1728, 0),
  ([(7, 1), (751, 1)], 4500, 4519),
  ([(2, 1), (11, 1), (239, 1)], 2380, 131),
  ([(3, 1), (1753, 1)], 3504, 11),
  ([(2, 2), (5, 1), (263, 1)], 2096, 11),
  ([(5261, 1)], 5260, 13),
  ([(2, 1), (3, 1), (877, 1)], 1752, 23),
  ([(19, 1), (277, 1)], 4968, 263),
  ([(2, 4), (7, 1), (47, 1)], 2208, 4691),
  ([(3, 4), (5, 1), (13, 1)], 2592, 11),
  ([(2, 1), (2633, 1)], 2632, 0),
  ([(23, 1), (229, 1)], 5016, 9931),
  ([(2, 2), (3, 1), (439, 1)], 1752, 535607),
  ([(11, 1), (479, 1)], 4780, 5338939),
  ([(2, 1), (5, 1), (17, 1), (31, 1)], 1920, 37),
  ([(3, 1), (7, 1), (251, 1)], 3000, 587),
  ([(2, 3), (659, 1)], 2632, 4289),
  ([(5273, 1)], 5272, 13),
  ([(2, 1), (3, 2), (293, 1)], 1752, 479),
  ([(5, 2), (211, 1)], 4200, 23),
  ([(2, 2), (1319, 1)], 2636, 72661),
  ([(3, 1), (1759, 1)], 3516, 0),
  ([(2, 1), (7, 1), (13, 1), (29, 1)], 2016, 0),
  ([(5279, 1)], 5278, 5),
  ([(2, 5), (3, 1), (5, 1), (11, 1)], 1280, 7),
  ([(5281, 1)], 5280, 53),
  ([(2, 1), (19, 1), (139, 1)], 2484, 127),
  ([(3, 2), (587, 1)], 3516, 17),
  ([(2, 2), (1321, 1)], 2640, 1559),
  ([(5, 1), (7, 1), (151, 1)], 3600, 8191),
  ([(2, 1), (3, 1), (881, 1)], 1760, 7),
  ([(17, 1), (311, 1)], 4960, 0),
  ([(2, 3), (661, 1)], 2640, 0),
  ([(3, 1), (41, 1), (43, 1)], 3360, 0),
  ([(2, 1), (5, 1), (23, 2)], 2024, 19),
  ([(11, 1), (13, 1), (37, 1)], 4320, 431),
  ([(2, 2), (3, 3), (7, 2)], 1512, 0),
  ([(67, 1), (79, 1)], 5148, 61),
  ([(2, 1), (2647, 1)], 2646, 137),
  ([(3, 1), (5, 1), (353, 1)], 2816, 7),
  ([(2, 4), (331, 1)], 2640, 29),
  ([(5297, 1)], 5296, 13),
  ([(2, 1), (3, 1), (883, 1)], 1764, 61),
  ([(7, 1), (757, 1)], 4536, 47),
  ([(2, 2), (5, 2), (53, 1)], 2080, 4230451)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem block52 : CompositeOn 5201 5301 :=
  checkBlock_sound 5201 rows52 (by decide +kernel)
    ⟨w5209, w5210, w5216, w5219, w5221, w5253, w5255, w5256, w5266, w5277, w5278, w5287, w5288,
     w5289, w5292, True.intro⟩

set_option maxRecDepth 100000 in
private def w5305 : FermatFails 657 4240 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5306 : FermatFails 656 2268 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5319 : FermatFails 643 3528 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5320 : FermatFails 642 1728 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5329 : FermatFails 633 5256 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5334 : FermatFails 628 1512 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5335 : FermatFails 627 3840 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5340 : FermatFails 622 1408 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5341 : FermatFails 621 4536 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5348 : FermatFails 614 2280 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5350 : FermatFails 612 2120 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5355 : FermatFails 607 2304 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5368 : FermatFails 594 2400 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5373 : FermatFails 589 3564 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5380 : FermatFails 582 2144 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5386 : FermatFails 576 2692 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5388 : FermatFails 574 1792 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5390 : FermatFails 572 1680 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5396 : FermatFails 566 2520 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5397 : FermatFails 565 3072 := by decide +kernel

private def rows53 : List Row := [
  ([(3, 2), (19, 1), (31, 1)], 3240, 229),
  ([(2, 1), (11, 1), (241, 1)], 2400, 29),
  ([(5303, 1)], 5302, 5),
  ([(2, 3), (3, 1), (13, 1), (17, 1)], 1536, 61),
  ([(5, 1), (1061, 1)], 4240, 0),
  ([(2, 1), (7, 1), (379, 1)], 2268, 0),
  ([(3, 1), (29, 1), (61, 1)], 3360, 10273),
  ([(2, 2), (1327, 1)], 2652, 47),
  ([(5309, 1)], 5308, 13),
  ([(2, 1), (3, 2), (5, 1), (59, 1)], 1392, 127),
  ([(47, 1), (113, 1)], 5152, 389),
  ([(2, 6), (83, 1)], 2624, 6359),
  ([(3, 1), (7, 1), (11, 1), (23, 1)], 2640, 4597),
  ([(2, 1), (2657, 1)], 2656, 83),
  ([(5, 1), (1063, 1)], 4248, 499),
  ([(2, 2), (3, 1), (443, 1)], 1768, 19),
  ([(13, 1), (409, 1)], 4896, 1319),
  ([(2, 1), (2659, 1)], 2658, 11),
  ([(3, 3), (197, 1)], 3528, 0),
  ([(2, 3), (5, 1), (7, 1), (19, 1)], 1728, 0),
  ([(17, 1), (313, 1)], 4992, 149),
  ([(2, 1), (3, 1), (887, 1)], 1772, 7),
  ([(5323, 1)], 5322, 5),
  ([(2, 2), (11, 3)], 2420, 389),
  ([(3, 1), (5, 2), (71, 1)], 2800, 12637),
  ([(2, 1), (2663, 1)], 2662, 1163),
  ([(7, 1), (761, 1)], 4560, 373),
  ([(2, 4), (3, 2), (37, 1)], 1728, 11),
  ([(73, 2)], 5256, 0),
  ([(2, 1), (5, 1), (13, 1), (41, 1)], 1920, 15217),
  ([(3, 1), (1777, 1)], 3552, 3251),
  ([(2, 2), (31, 1), (43, 1)], 2520, 131),
  ([(5333, 1)], 5332, 13),
  ([(2, 1), (3, 1), (7, 1), (127, 1)], 1512, 0),
  ([(5, 1), (11, 1), (97, 1)], 3840, 0),
  ([(2, 3), (23, 1), (29, 1)], 2464, 31),
  ([(3, 2), (593, 1)], 3552, 19),
  ([(2, 1), (17, 1), (157, 1)], 2496, 409),
  ([(19, 1), (281, 1)], 5040, 1268777),
  ([(2, 2), (3, 1), (5, 1), (89, 1)], 1408, 0),
  ([(7, 2), (109, 1)], 4536, 0),
  ([(2, 1), (2671, 1)], 2670, 19391),
  ([(3, 1), (13, 1), (137, 1)], 3264, 59),
  ([(2, 5), (167, 1)], 2656, 79),
  ([(5, 1), (1069, 1)], 4272, 11),
  ([(2, 1), (3, 5), (11, 1)], 1620, 619),
  ([(5347, 1)], 5346, 5),
  ([(2, 2), (7, 1), (191, 1)], 2280, 0),
  ([(3, 1), (1783, 1)], 3564, 11),
  ([(2, 1), (5, 2), (107, 1)], 2120, 0),
  ([(5351, 1)], 5350, 5),
  ([(2, 3), (3, 1), (223, 1)], 1776, 307),
  ([(53, 1), (101, 1)], 5200, 263),
  ([(2, 1), (2677, 1)], 2676, 163),
  ([(3, 2), (5, 1), (7, 1), (17, 1)], 2304, 0),
  ([(2, 2), (13, 1), (103, 1)], 2448, 600673),
  ([(11, 1), (487, 1)], 4860, 44293),
  ([(2, 1), (3, 1), (19, 1), (47, 1)], 1656, 13171),
  ([(23, 1), (233, 1)], 5104, 11),
  ([(2, 4), (5, 1), (67, 1)], 2112, 12043),
  ([(3, 1), (1787, 1)], 3572, 7),
  ([(2, 1), (7, 1), (383, 1)], 2292, 229),
  ([(31, 1), (173, 1)], 5160, 8191),
  ([(2, 2), (3, 2), (149, 1)], 1776, 61),
  ([(5, 1), (29, 1), (37, 1)], 4032, 11),
  ([(2, 1), (2683, 1)], 2682, 593),
  ([(3, 1), (1789, 1)], 3576, 149377),
  ([(2, 3), (11, 1), (61, 1)], 2400, 0),
  ([(7, 1), (13, 1), (59, 1)], 4176, 20753),
  ([(2, 1), (3, 1), (5, 1), (179, 1)], 1424, 7),
  ([(41, 1), (131, 1)], 5200, 37),
  ([(2, 2), (17, 1), (79, 1)], 2496, 11551),
  ([(3, 3), (199, 1)], 3564, 0),
  ([(2, 1), (2687, 1)], 2686, 947),
  ([(5, 3), (43, 1)], 4200, 6588203),
  ([(2, 8), (3, 1), (7, 1)], 1536, 389),
  ([(19, 1), (283, 1)], 5076, 37799),
  ([(2, 1), (2689, 1)], 2688, 11),
  ([(3, 1), (11, 1), (163, 1)], 3240, 661),
  ([(2, 2), (5, 1), (269, 1)], 2144, 0),
  ([(5381, 1)], 5380, 13),
  ([(2, 1), (3, 2), (13, 1), (23, 1)], 1584, 33179),
  ([(7, 1), (769, 1)], 4608, 26777),
  ([(2, 3), (673, 1)], 2688, 37),
  ([(3, 1), (5, 1), (359, 1)], 2864, 7),
  ([(2, 1), (2693, 1)], 2692, 0),
  ([(5387, 1)], 5386, 5),
  ([(2, 2), (3, 1), (449, 1)], 1792, 0),
  ([(17, 1), (317, 1)], 5056, 8191),
  ([(2, 1), (5, 1), (7, 2), (11, 1)], 1680, 0),
  ([(3, 2), (599, 1)], 3588, 19),
  ([(2, 4), (337, 1)], 2688, 268267),
  ([(5393, 1)], 5392, 13),
  ([(2, 1), (3, 1), (29, 1), (31, 1)], 1680, 239),
  ([(5, 1), (13, 1), (83, 1)], 3936, 1009),
  ([(2, 2), (19, 1), (71, 1)], 2520, 0),
  ([(3, 1), (7, 1), (257, 1)], 3072, 0),
  ([(2, 1), (2699, 1)], 2698, 11),
  ([(5399, 1)], 5398, 5),
  ([(2, 3), (3, 3), (5, 2)], 1440, 23)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem block53 : CompositeOn 5301 5401 :=
  checkBlock_sound 5301 rows53 (by decide +kernel)
    ⟨w5305, w5306, w5319, w5320, w5329, w5334, w5335, w5340, w5341, w5348, w5350, w5355, w5368,
     w5373, w5380, w5386, w5388, w5390, w5396, w5397, True.intro⟩

set_option maxRecDepth 100000 in
private def w5404 : FermatFails 558 2304 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5410 : FermatFails 552 2160 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5413 : FermatFails 549 5412 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5414 : FermatFails 548 2706 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5418 : FermatFails 544 1512 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5430 : FermatFails 532 1440 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5432 : FermatFails 530 2304 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5446 : FermatFails 516 2328 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5462 : FermatFails 500 2730 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5464 : FermatFails 498 2728 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5472 : FermatFails 490 1728 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5474 : FermatFails 488 2112 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5485 : FermatFails 477 4384 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5487 : FermatFails 475 3480 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5497 : FermatFails 465 5236 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5499 : FermatFails 463 3312 := by decide +kernel

private def rows54 : List Row := [
  ([(11, 1), (491, 1)], 4900, 2399),
  ([(2, 1), (37, 1), (73, 1)], 2592, 1825261),
  ([(3, 1), (1801, 1)], 3600, 1093),
  ([(2, 2), (7, 1), (193, 1)], 2304, 0),
  ([(5, 1), (23, 1), (47, 1)], 4048, 13),
  ([(2, 1), (3, 1), (17, 1), (53, 1)], 1664, 7),
  ([(5407, 1)], 5406, 5),
  ([(2, 5), (13, 2)], 2496, 1409),
  ([(3, 2), (601, 1)], 3600, 59),
  ([(2, 1), (5, 1), (541, 1)], 2160, 0),
  ([(7, 1), (773, 1)], 4632, 17117),
  ([(2, 2), (3, 1), (11, 1), (41, 1)], 1600, 17807),
  ([(5413, 1)], 5412, 0),
  ([(2, 1), (2707, 1)], 2706, 0),
  ([(3, 1), (5, 1), (19, 2)], 2736, 127),
  ([(2, 3), (677, 1)], 2704, 31),
  ([(5417, 1)], 5416, 13),
  ([(2, 1), (3, 2), (7, 1), (43, 1)], 1512, 0),
  ([(5419, 1)], 5418, 5),
  ([(2, 2), (5, 1), (271, 1)], 2160, 59),
  ([(3, 1), (13, 1), (139, 1)], 3312, 1009),
  ([(2, 1), (2711, 1)], 2710, 199),
  ([(11, 1), (17, 1), (29, 1)], 4480, 192749),
  ([(2, 4), (3, 1), (113, 1)], 1792, 1362973),
  ([(5, 2), (7, 1), (31, 1)], 3600, 33349),
  ([(2, 1), (2713, 1)], 2712, 8731),
  ([(3, 4), (67, 1)], 3564, 17),
  ([(2, 2), (23, 1), (59, 1)], 2552, 53),
  ([(61, 1), (89, 1)], 5280, 20899),
  ([(2, 1), (3, 1), (5, 1), (181, 1)], 1440, 0),
  ([(5431, 1)], 5430, 5),
  ([(2, 3), (7, 1), (97, 1)], 2304, 0),
  ([(3, 1), (1811, 1)], 3620, 7),
  ([(2, 1), (11, 1), (13, 1), (19, 1)], 2160, 6719),
  ([(5, 1), (1087, 1)], 4344, 97),
  ([(2, 2), (3, 2), (151, 1)], 1800, 29),
  ([(5437, 1)], 5436, 53),
  ([(2, 1), (2719, 1)], 2718, 11),
  ([(3, 1), (7, 2), (37, 1)], 3024, 11),
  ([(2, 6), (5, 1), (17, 1)], 2048, 67),
  ([(5441, 1)], 5440, 13),
  ([(2, 1), (3, 1), (907, 1)], 1812, 29),
  ([(5443, 1)], 5442, 5),
  ([(2, 2), (1361, 1)], 2720, 19),
  ([(3, 2), (5, 1), (11, 2)], 2640, 53),
  ([(2, 1), (7, 1), (389, 1)], 2328, 0),
  ([(13, 1), (419, 1)], 5016, 459703),
  ([(2, 3), (3, 1), (227, 1)], 1808, 7),
  ([(5449, 1)], 5448, 23),
  ([(2, 1), (5, 2), (109, 1)], 2160, 47),
  ([(3, 1), (23, 1), (79, 1)], 3432, 257),
  ([(2, 2), (29, 1), (47, 1)], 2576, 59),
  ([(7, 1), (19, 1), (41, 1)], 4320, 883),
  ([(2, 1), (3, 3), (101, 1)], 1800, 359),
  ([(5, 1), (1091, 1)], 4360, 67),
  ([(2, 4), (11, 1), (31, 1)], 2400, 37),
  ([(3, 1), (17, 1), (107, 1)], 3392, 7),
  ([(2, 1), (2729, 1)], 2728, 11),
  ([(53, 1), (103, 1)], 5304, 11),
  ([(2, 2), (3, 1), (5, 1), (7, 1), (13, 1)], 1152, 541),
  ([(43, 1), (127, 1)], 5292, 179),
  ([(2, 1), (2731, 1)], 2730, 0),
  ([(3, 2), (607, 1)], 3636, 9649),
  ([(2, 3), (683, 1)], 2728, 0),
  ([(5, 1), (1093, 1)], 4368, 197),
  ([(2, 1), (3, 1), (911, 1)], 1820, 7),
  ([(7, 1), (11, 1), (71, 1)], 4200, 257),
  ([(2, 2), (1367, 1)], 2732, 4001),
  ([(3, 1), (1823, 1)], 3644, 7),
  ([(2, 1), (5, 1), (547, 1)], 2184, 71),
  ([(5471, 1)], 5470, 5),
  ([(2, 5), (3, 2), (19, 1)], 1728, 0),
  ([(13, 1), (421, 1)], 5040, 5458489),
  ([(2, 1), (7, 1), (17, 1), (23, 1)], 2112, 0),
  ([(3, 1), (5, 2), (73, 1)], 2880, 107),
  ([(2, 2), (37, 2)], 2664, 31),
  ([(5477, 1)], 5476, 13),
  ([(2, 1), (3, 1), (11, 1), (83, 1)], 1640, 7),
  ([(5479, 1)], 5478, 5),
  ([(2, 3), (5, 1), (137, 1)], 2176, 11),
  ([(3, 3), (7, 1), (29, 1)], 3024, 31),
  ([(2, 1), (2741, 1)], 2740, 31513),
  ([(5483, 1)], 5482, 5),
  ([(2, 2), (3, 1), (457, 1)], 1824, 23),
  ([(5, 1), (1097, 1)], 4384, 0),
  ([(2, 1), (13, 1), (211, 1)], 2520, 47),
  ([(3, 1), (31, 1), (59, 1)], 3480, 0),
  ([(2, 4), (7, 3)], 2352, 149),
  ([(11, 1), (499, 1)], 4980, 113),
  ([(2, 1), (3, 2), (5, 1), (61, 1)], 1440, 14593),
  ([(17, 2), (19, 1)], 4896, 157),
  ([(2, 2), (1373, 1)], 2744, 47),
  ([(3, 1), (1831, 1)], 3660, 521),
  ([(2, 1), (41, 1), (67, 1)], 2640, 547),
  ([(5, 1), (7, 1), (157, 1)], 3744, 5059),
  ([(2, 3), (3, 1), (229, 1)], 1824, 31),
  ([(23, 1), (239, 1)], 5236, 0),
  ([(2, 1), (2749, 1)], 2748, 11),
  ([(3, 2), (13, 1), (47, 1)], 3312, 0),
  ([(2, 2), (5, 3), (11, 1)], 2000, 103)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem block54 : CompositeOn 5401 5501 :=
  checkBlock_sound 5401 rows54 (by decide +kernel)
    ⟨w5404, w5410, w5413, w5414, w5418, w5430, w5432, w5446, w5462, w5464, w5472, w5474, w5485,
     w5487, w5497, w5499, True.intro⟩

set_option maxRecDepth 100000 in
private def w5505 : FermatFails 457 2928 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5506 : FermatFails 456 2752 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5524 : FermatFails 438 2760 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5535 : FermatFails 427 2880 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5542 : FermatFails 420 2592 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5548 : FermatFails 414 2592 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5554 : FermatFails 408 2776 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5560 : FermatFails 402 2208 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5562 : FermatFails 400 1836 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5566 : FermatFails 396 2420 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5567 : FermatFails 395 5256 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5580 : FermatFails 382 1440 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5582 : FermatFails 380 2790 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5596 : FermatFails 366 2796 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5600 : FermatFails 362 1920 := by decide +kernel

private def rows55 : List Row := [
  ([(5501, 1)], 5500, 13),
  ([(2, 1), (3, 1), (7, 1), (131, 1)], 1560, 19),
  ([(5503, 1)], 5502, 5),
  ([(2, 7), (43, 1)], 2688, 239),
  ([(3, 1), (5, 1), (367, 1)], 2928, 0),
  ([(2, 1), (2753, 1)], 2752, 0),
  ([(5507, 1)], 5506, 5),
  ([(2, 2), (3, 4), (17, 1)], 1728, 11),
  ([(7, 1), (787, 1)], 4716, 67),
  ([(2, 1), (5, 1), (19, 1), (29, 1)], 2016, 11),
  ([(3, 1), (11, 1), (167, 1)], 3320, 7),
  ([(2, 3), (13, 1), (53, 1)], 2496, 2011),
  ([(37, 1), (149, 1)], 5328, 6521),
  ([(2, 1), (3, 1), (919, 1)], 1836, 229),
  ([(5, 1), (1103, 1)], 4408, 37),
  ([(2, 2), (7, 1), (197, 1)], 2352, 71),
  ([(3, 2), (613, 1)], 3672, 23),
  ([(2, 1), (31, 1), (89, 1)], 2640, 131),
  ([(5519, 1)], 5518, 5),
  ([(2, 4), (3, 1), (5, 1), (23, 1)], 1408, 29),
  ([(5521, 1)], 5520, 233),
  ([(2, 1), (11, 1), (251, 1)], 2500, 271),
  ([(3, 1), (7, 1), (263, 1)], 3144, 661),
  ([(2, 2), (1381, 1)], 2760, 0),
  ([(5, 2), (13, 1), (17, 1)], 3840, 181),
  ([(2, 1), (3, 2), (307, 1)], 1836, 77323),
  ([(5527, 1)], 5526, 5),
  ([(2, 3), (691, 1)], 2760, 37),
  ([(3, 1), (19, 1), (97, 1)], 3456, 3653831),
  ([(2, 1), (5, 1), (7, 1), (79, 1)], 1872, 2740867),
  ([(5531, 1)], 5530, 5),
  ([(2, 2), (3, 1), (461, 1)], 1840, 19),
  ([(11, 1), (503, 1)], 5020, 1031),
  ([(2, 1), (2767, 1)], 2766, 424091),
  ([(3, 3), (5, 1), (41, 1)], 2880, 0),
  ([(2, 5), (173, 1)], 2752, 223),
  ([(7, 2), (113, 1)], 4704, 83579),
  ([(2, 1), (3, 1), (13, 1), (71, 1)], 1680, 52837),
  ([(29, 1), (191, 1)], 5320, 8219),
  ([(2, 2), (5, 1), (277, 1)], 2208, 1067797),
  ([(3, 1), (1847, 1)], 3692, 7),
  ([(2, 1), (17, 1), (163, 1)], 2592, 0),
  ([(23, 1), (241, 1)], 5280, 1949),
  ([(2, 3), (3, 2), (7, 1), (11, 1)], 1440, 167),
  ([(5, 1), (1109, 1)], 4432, 11),
  ([(2, 1), (47, 1), (59, 1)], 2668, 1097),
  ([(3, 1), (43, 2)], 3612, 17),
  ([(2, 2), (19, 1), (73, 1)], 2592, 0),
  ([(31, 1), (179, 1)], 5340, 2113),
  ([(2, 1), (3, 1), (5, 2), (37, 1)], 1440, 1033),
  ([(7, 1), (13, 1), (61, 1)], 4320, 383),
  ([(2, 4), (347, 1)], 2768, 840923),
  ([(3, 2), (617, 1)], 3696, 19),
  ([(2, 1), (2777, 1)], 2776, 0),
  ([(5, 1), (11, 1), (101, 1)], 4000, 857),
  ([(2, 2), (3, 1), (463, 1)], 1848, 19),
  ([(5557, 1)], 5556, 1471),
  ([(2, 1), (7, 1), (397, 1)], 2376, 28081),
  ([(3, 1), (17, 1), (109, 1)], 3456, 569),
  ([(2, 3), (5, 1), (139, 1)], 2208, 0),
  ([(67, 1), (83, 1)], 5412, 47),
  ([(2, 1), (3, 3), (103, 1)], 1836, 0),
  ([(5563, 1)], 5562, 5),
  ([(2, 2), (13, 1), (107, 1)], 2544, 37),
  ([(3, 1), (5, 1), (7, 1), (53, 1)], 2496, 23),
  ([(2, 1), (11, 2), (23, 1)], 2420, 0),
  ([(19, 1), (293, 1)], 5256, 0),
  ([(2, 6), (3, 1), (29, 1)], 1792, 8623),
  ([(5569, 1)], 5568, 223),
  ([(2, 1), (5, 1), (557, 1)], 2224, 269),
  ([(3, 2), (619, 1)], 3708, 17),
  ([(2, 2), (7, 1), (199, 1)], 2376, 665311),
  ([(5573, 1)], 5572, 13),
  ([(2, 1), (3, 1), (929, 1)], 1856, 7),
  ([(5, 2), (223, 1)], 4440, 33223),
  ([(2, 3), (17, 1), (41, 1)], 2560, 17921),
  ([(3, 1), (11, 1), (13, 2)], 3120, 227),
  ([(2, 1), (2789, 1)], 2788, 11),
  ([(7, 1), (797, 1)], 4776, 97),
  ([(2, 2), (3, 2), (5, 1), (31, 1)], 1440, 0),
  ([(5581, 1)], 5580, 23),
  ([(2, 1), (2791, 1)], 2790, 0),
  ([(3, 1), (1861, 1)], 3720, 163),
  ([(2, 4), (349, 1)], 2784, 1478683),
  ([(5, 1), (1117, 1)], 4464, 2351),
  ([(2, 1), (3, 1), (7, 2), (19, 1)], 1512, 71),
  ([(37, 1), (151, 1)], 5400, 23),
  ([(2, 2), (11, 1), (127, 1)], 2520, 8887861),
  ([(3, 5), (23, 1)], 3564, 11),
  ([(2, 1), (5, 1), (13, 1), (43, 1)], 2016, 11),
  ([(5591, 1)], 5590, 5),
  ([(2, 3), (3, 1), (233, 1)], 1856, 7),
  ([(7, 1), (17, 1), (47, 1)], 4416, 281),
  ([(2, 1), (2797, 1)], 2796, 8123),
  ([(3, 1), (5, 1), (373, 1)], 2976, 1621),
  ([(2, 2), (1399, 1)], 2796, 0),
  ([(29, 1), (193, 1)], 5376, 149),
  ([(2, 1), (3, 2), (311, 1)], 1860, 10193),
  ([(11, 1), (509, 1)], 5080, 263),
  ([(2, 5), (5, 2), (7, 1)], 1920, 0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem block55 : CompositeOn 5501 5601 :=
  checkBlock_sound 5501 rows55 (by decide +kernel)
    ⟨w5505, w5506, w5524, w5535, w5542, w5548, w5554, w5560, w5562, w5566, w5567, w5580, w5582,
     w5596, w5600, True.intro⟩

set_option maxRecDepth 100000 in
private def w5603 : FermatFails 359 5160 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5604 : FermatFails 358 1864 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5605 : FermatFails 357 4176 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5609 : FermatFails 353 5460 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5612 : FermatFails 350 2640 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5616 : FermatFails 346 1728 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5624 : FermatFails 338 2592 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5634 : FermatFails 328 1872 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5655 : FermatFails 307 2688 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5661 : FermatFails 301 3456 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5674 : FermatFails 288 2836 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5677 : FermatFails 285 4860 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5684 : FermatFails 278 2352 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5687 : FermatFails 275 5060 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5689 : FermatFails 273 5688 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5690 : FermatFails 272 2272 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5695 : FermatFails 267 4224 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5696 : FermatFails 266 2816 := by decide +kernel

private def rows56 : List Row := [
  ([(3, 1), (1867, 1)], 3732, 53),
  ([(2, 1), (2801, 1)], 2800, 1259),
  ([(13, 1), (431, 1)], 5160, 0),
  ([(2, 2), (3, 1), (467, 1)], 1864, 0),
  ([(5, 1), (19, 1), (59, 1)], 4176, 0),
  ([(2, 1), (2803, 1)], 2802, 1567361),
  ([(3, 2), (7, 1), (89, 1)], 3168, 41),
  ([(2, 3), (701, 1)], 2800, 23),
  ([(71, 1), (79, 1)], 5460, 0),
  ([(2, 1), (3, 1), (5, 1), (11, 1), (17, 1)], 1280, 7),
  ([(31, 1), (181, 1)], 5400, 257),
  ([(2, 2), (23, 1), (61, 1)], 2640, 0),
  ([(3, 1), (1871, 1)], 3740, 7),
  ([(2, 1), (7, 1), (401, 1)], 2400, 56263),
  ([(5, 1), (1123, 1)], 4488, 919),
  ([(2, 4), (3, 3), (13, 1)], 1728, 0),
  ([(41, 1), (137, 1)], 5440, 53),
  ([(2, 1), (53, 2)], 2756, 29),
  ([(3, 1), (1873, 1)], 3744, 11),
  ([(2, 2), (5, 1), (281, 1)], 2240, 163),
  ([(7, 1), (11, 1), (73, 1)], 4320, 163),
  ([(2, 1), (3, 1), (937, 1)], 1872, 173),
  ([(5623, 1)], 5622, 5),
  ([(2, 3), (19, 1), (37, 1)], 2592, 0),
  ([(3, 2), (5, 4)], 3000, 71),
  ([(2, 1), (29, 1), (97, 1)], 2688, 47),
  ([(17, 1), (331, 1)], 5280, 653),
  ([(2, 2), (3, 1), (7, 1), (67, 1)], 1584, 379),
  ([(13, 1), (433, 1)], 5184, 11),
  ([(2, 1), (5, 1), (563, 1)], 2248, 225431),
  ([(3, 1), (1877, 1)], 3752, 7),
  ([(2, 9), (11, 1)], 2560, 2083),
  ([(43, 1), (131, 1)], 5460, 7919),
  ([(2, 1), (3, 2), (313, 1)], 1872, 0),
  ([(5, 1), (7, 2), (23, 1)], 3696, 9325087),
  ([(2, 2), (1409, 1)], 2816, 8269),
  ([(3, 1), (1879, 1)], 3756, 2113),
  ([(2, 1), (2819, 1)], 2818, 11),
  ([(5639, 1)], 5638, 5),
  ([(2, 3), (3, 1), (5, 1), (47, 1)], 1472, 7),
  ([(5641, 1)], 5640, 67),
  ([(2, 1), (7, 1), (13, 1), (31, 1)], 2160, 1091),
  ([(3, 3), (11, 1), (19, 1)], 3240, 257),
  ([(2, 2), (17, 1), (83, 1)], 2624, 163),
  ([(5, 1), (1129, 1)], 4512, 11),
  ([(2, 1), (3, 1), (941, 1)], 1880, 7),
  ([(5647, 1)], 5646, 5),
  ([(2, 4), (353, 1)], 2816, 29),
  ([(3, 1), (7, 1), (269, 1)], 3216, 29),
  ([(2, 1), (5, 2), (113, 1)], 2240, 19),
  ([(5651, 1)], 5650, 5),
  ([(2, 2), (3, 2), (157, 1)], 1872, 2531),
  ([(5653, 1)], 5652, 59),
  ([(2, 1), (11, 1), (257, 1)], 2560, 190997),
  ([(3, 1), (5, 1), (13, 1), (29, 1)], 2688, 0),
  ([(2, 3), (7, 1), (101, 1)], 2400, 2579),
  ([(5657, 1)], 5656, 13),
  ([(2, 1), (3, 1), (23, 1), (41, 1)], 1760, 7),
  ([(5659, 1)], 5658, 5),
  ([(2, 2), (5, 1), (283, 1)], 2256, 11),
  ([(3, 2), (17, 1), (37, 1)], 3456, 0),
  ([(2, 1), (19, 1), (149, 1)], 2664, 8191),
  ([(7, 1), (809, 1)], 4848, 90481),
  ([(2, 5), (3, 1), (59, 1)], 1856, 7),
  ([(5, 1), (11, 1), (103, 1)], 4080, 3770317),
  ([(2, 1), (2833, 1)], 2832, 3761),
  ([(3, 1), (1889, 1)], 3776, 7),
  ([(2, 2), (13, 1), (109, 1)], 2592, 719),
  ([(5669, 1)], 5668, 13),
  ([(2, 1), (3, 4), (5, 1), (7, 1)], 1296, 11),
  ([(53, 1), (107, 1)], 5512, 67),
  ([(2, 3), (709, 1)], 2832, 37),
  ([(3, 1), (31, 1), (61, 1)], 3600, 131),
  ([(2, 1), (2837, 1)], 2836, 0),
  ([(5, 2), (227, 1)], 4520, 23),
  ([(2, 2), (3, 1), (11, 1), (43, 1)], 1680, 2551),
  ([(7, 1), (811, 1)], 4860, 0),
  ([(2, 1), (17, 1), (167, 1)], 2656, 99119),
  ([(3, 2), (631, 1)], 3780, 8431289),
  ([(2, 4), (5, 1), (71, 1)], 2240, 137),
  ([(13, 1), (19, 1), (23, 1)], 4752, 127),
  ([(2, 1), (3, 1), (947, 1)], 1892, 7),
  ([(5683, 1)], 5682, 5),
  ([(2, 2), (7, 2), (29, 1)], 2352, 0),
  ([(3, 1), (5, 1), (379, 1)], 3024, 8861),
  ([(2, 1), (2843, 1)], 2842, 1667),
  ([(11, 2), (47, 1)], 5060, 0),
  ([(2, 3), (3, 2), (79, 1)], 1872, 769),
  ([(5689, 1)], 5688, 0),
  ([(2, 1), (5, 1), (569, 1)], 2272, 0),
  ([(3, 1), (7, 1), (271, 1)], 3240, 257),
  ([(2, 2), (1423, 1)], 2844, 367),
  ([(5693, 1)], 5692, 13),
  ([(2, 1), (3, 1), (13, 1), (73, 1)], 1728, 29),
  ([(5, 1), (17, 1), (67, 1)], 4224, 0),
  ([(2, 6), (89, 1)], 2816, 0),
  ([(3, 3), (211, 1)], 3780, 47),
  ([(2, 1), (7, 1), (11, 1), (37, 1)], 2160, 499),
  ([(41, 1), (139, 1)], 5520, 157),
  ([(2, 2), (3, 1), (5, 2), (19, 1)], 1440, 8287)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem block56 : CompositeOn 5601 5701 :=
  checkBlock_sound 5601 rows56 (by decide +kernel)
    ⟨w5603, w5604, w5605, w5609, w5612, w5616, w5624, w5634, w5655, w5661, w5674, w5677, w5684,
     w5687, w5689, w5690, w5695, w5696, True.intro⟩

set_option maxRecDepth 100000 in
private def w5701 : FermatFails 261 5700 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5708 : FermatFails 254 2852 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5726 : FermatFails 236 2448 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5729 : FermatFails 233 5376 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5733 : FermatFails 229 3024 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5734 : FermatFails 228 2760 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5738 : FermatFails 224 2700 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5751 : FermatFails 211 3780 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5752 : FermatFails 210 2872 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5756 : FermatFails 206 2876 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5762 : FermatFails 200 2772 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5765 : FermatFails 197 4608 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5770 : FermatFails 192 2304 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5773 : FermatFails 189 5500 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5774 : FermatFails 188 2886 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5785 : FermatFails 177 4224 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5794 : FermatFails 168 2896 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5795 : FermatFails 167 4320 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5797 : FermatFails 165 4800 := by decide +kernel

private def rows57 : List Row := [
  ([(5701, 1)], 5700, 0),
  ([(2, 1), (2851, 1)], 2850, 137),
  ([(3, 1), (1901, 1)], 3800, 7),
  ([(2, 3), (23, 1), (31, 1)], 2640, 194309),
  ([(5, 1), (7, 1), (163, 1)], 3888, 29),
  ([(2, 1), (3, 2), (317, 1)], 1896, 193619),
  ([(13, 1), (439, 1)], 5256, 257),
  ([(2, 2), (1427, 1)], 2852, 0),
  ([(3, 1), (11, 1), (173, 1)], 3440, 7),
  ([(2, 1), (5, 1), (571, 1)], 2280, 67),
  ([(5711, 1)], 5710, 5),
  ([(2, 4), (3, 1), (7, 1), (17, 1)], 1536, 576523),
  ([(29, 1), (197, 1)], 5488, 1583),
  ([(2, 1), (2857, 1)], 2856, 47),
  ([(3, 2), (5, 1), (127, 1)], 3024, 71),
  ([(2, 2), (1429, 1)], 2856, 3169),
  ([(5717, 1)], 5716, 13),
  ([(2, 1), (3, 1), (953, 1)], 1904, 7),
  ([(7, 1), (19, 1), (43, 1)], 4536, 106963),
  ([(2, 3), (5, 1), (11, 1), (13, 1)], 1920, 1433),
  ([(3, 1), (1907, 1)], 3812, 7),
  ([(2, 1), (2861, 1)], 2860, 1499),
  ([(59, 1), (97, 1)], 5568, 71),
  ([(2, 2), (3, 3), (53, 1)], 1872, 1097),
  ([(5, 2), (229, 1)], 4560, 118051),
  ([(2, 1), (7, 1), (409, 1)], 2448, 0),
  ([(3, 1), (23, 1), (83, 1)], 3608, 7),
  ([(2, 5), (179, 1)], 2848, 11),
  ([(17, 1), (337, 1)], 5376, 0),
  ([(2, 1), (3, 1), (5, 1), (191, 1)], 1520, 7),
  ([(11, 1), (521, 1)], 5200, 37),
  ([(2, 2), (1433, 1)], 2864, 19),
  ([(3, 2), (7, 2), (13, 1)], 3024, 0),
  ([(2, 1), (47, 1), (61, 1)], 2760, 0),
  ([(5, 1), (31, 1), (37, 1)], 4320, 10103),
  ([(2, 3), (3, 1), (239, 1)], 1904, 7),
  ([(5737, 1)], 5736, 2551),
  ([(2, 1), (19, 1), (151, 1)], 2700, 0),
  ([(3, 1), (1913, 1)], 3824, 7),
  ([(2, 2), (5, 1), (7, 1), (41, 1)], 1920, 23),
  ([(5741, 1)], 5740, 13),
  ([(2, 1), (3, 2), (11, 1), (29, 1)], 1680, 67733),
  ([(5743, 1)], 5742, 5),
  ([(2, 4), (359, 1)], 2864, 29),
  ([(3, 1), (5, 1), (383, 1)], 3056, 7),
  ([(2, 1), (13, 2), (17, 1)], 2496, 409),
  ([(7, 1), (821, 1)], 4920, 18787),
  ([(2, 2), (3, 1), (479, 1)], 1912, 19),
  ([(5749, 1)], 5748, 47),
  ([(2, 1), (5, 3), (23, 1)], 2200, 1530073),
  ([(3, 4), (71, 1)], 3780, 0),
  ([(2, 3), (719, 1)], 2872, 0),
  ([(11, 1), (523, 1)], 5220, 521),
  ([(2, 1), (3, 1), (7, 1), (137, 1)], 1632, 19),
  ([(5, 1), (1151, 1)], 4600, 257),
  ([(2, 2), (1439, 1)], 2876, 0),
  ([(3, 1), (19, 1), (101, 1)], 3600, 23),
  ([(2, 1), (2879, 1)], 2878, 11),
  ([(13, 1), (443, 1)], 5304, 11),
  ([(2, 7), (3, 2), (5, 1)], 1536, 11),
  ([(7, 1), (823, 1)], 4932, 1447),
  ([(2, 1), (43, 1), (67, 1)], 2772, 0),
  ([(3, 1), (17, 1), (113, 1)], 3584, 7),
  ([(2, 2), (11, 1), (131, 1)], 2600, 431),
  ([(5, 1), (1153, 1)], 4608, 0),
  ([(2, 1), (3, 1), (31, 2)], 1860, 19867),
  ([(73, 1), (79, 1)], 5616, 1049),
  ([(2, 3), (7, 1), (103, 1)], 2448, 11),
  ([(3, 2), (641, 1)], 3840, 19),
  ([(2, 1), (5, 1), (577, 1)], 2304, 0),
  ([(29, 1), (199, 1)], 5544, 31),
  ([(2, 2), (3, 1), (13, 1), (37, 1)], 1728, 127),
  ([(23, 1), (251, 1)], 5500, 0),
  ([(2, 1), (2887, 1)], 2886, 0),
  ([(3, 1), (5, 2), (7, 1), (11, 1)], 2400, 58897),
  ([(2, 4), (19, 2)], 2736, 5362433),
  ([(53, 1), (109, 1)], 5616, 3491),
  ([(2, 1), (3, 3), (107, 1)], 1908, 11),
  ([(5779, 1)], 5778, 5),
  ([(2, 2), (5, 1), (17, 2)], 2176, 11),
  ([(3, 1), (41, 1), (47, 1)], 3680, 7),
  ([(2, 1), (7, 2), (59, 1)], 2436, 95111),
  ([(5783, 1)], 5782, 5),
  ([(2, 3), (3, 1), (241, 1)], 1920, 23),
  ([(5, 1), (13, 1), (89, 1)], 4224, 0),
  ([(2, 1), (11, 1), (263, 1)], 2620, 3581),
  ([(3, 2), (643, 1)], 3852, 17),
  ([(2, 2), (1447, 1)], 2892, 431),
  ([(7, 1), (827, 1)], 4956, 277),
  ([(2, 1), (3, 1), (5, 1), (193, 1)], 1536, 11),
  ([(5791, 1)], 5790, 5),
  ([(2, 5), (181, 1)], 2880, 23),
  ([(3, 1), (1931, 1)], 3860, 7),
  ([(2, 1), (2897, 1)], 2896, 0),
  ([(5, 1), (19, 1), (61, 1)], 4320, 0),
  ([(2, 2), (3, 2), (7, 1), (23, 1)], 1584, 31),
  ([(11, 1), (17, 1), (31, 1)], 4800, 0),
  ([(2, 1), (13, 1), (223, 1)], 2664, 547),
  ([(3, 1), (1933, 1)], 3864, 11),
  ([(2, 3), (5, 2), (29, 1)], 2240, 31513)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem block57 : CompositeOn 5701 5801 :=
  checkBlock_sound 5701 rows57 (by decide +kernel)
    ⟨w5701, w5708, w5726, w5729, w5733, w5734, w5738, w5751, w5752, w5756, w5762, w5765, w5770,
     w5773, w5774, w5785, w5794, w5795, w5797, True.intro⟩

set_option maxRecDepth 100000 in
private def w5805 : FermatFails 157 3024 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5809 : FermatFails 153 5616 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5811 : FermatFails 151 3552 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5828 : FermatFails 134 2760 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5845 : FermatFails 117 3984 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5852 : FermatFails 110 2160 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5854 : FermatFails 108 2926 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5868 : FermatFails 94 1944 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5873 : FermatFails 89 5028 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5881 : FermatFails 81 5880 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5890 : FermatFails 72 2160 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5891 : FermatFails 71 5712 := by decide +kernel

private def rows58 : List Row := [
  ([(5801, 1)], 5800, 13),
  ([(2, 1), (3, 1), (967, 1)], 1932, 53),
  ([(7, 1), (829, 1)], 4968, 257),
  ([(2, 2), (1451, 1)], 2900, 19),
  ([(3, 3), (5, 1), (43, 1)], 3024, 0),
  ([(2, 1), (2903, 1)], 2902, 47),
  ([(5807, 1)], 5806, 5),
  ([(2, 4), (3, 1), (11, 2)], 1760, 7),
  ([(37, 1), (157, 1)], 5616, 0),
  ([(2, 1), (5, 1), (7, 1), (83, 1)], 1968, 71),
  ([(3, 1), (13, 1), (149, 1)], 3552, 0),
  ([(2, 2), (1453, 1)], 2904, 659),
  ([(5813, 1)], 5812, 13),
  ([(2, 1), (3, 2), (17, 1), (19, 1)], 1728, 127),
  ([(5, 1), (1163, 1)], 4648, 1021),
  ([(2, 3), (727, 1)], 2904, 31),
  ([(3, 1), (7, 1), (277, 1)], 3312, 1887437),
  ([(2, 1), (2909, 1)], 2908, 11),
  ([(11, 1), (23, 2)], 5060, 17),
  ([(2, 2), (3, 1), (5, 1), (97, 1)], 1536, 11),
  ([(5821, 1)], 5820, 293),
  ([(2, 1), (41, 1), (71, 1)], 2800, 47),
  ([(3, 2), (647, 1)], 3876, 19),
  ([(2, 6), (7, 1), (13, 1)], 2304, 677),
  ([(5, 2), (233, 1)], 4640, 19),
  ([(2, 1), (3, 1), (971, 1)], 1940, 7),
  ([(5827, 1)], 5826, 5),
  ([(2, 2), (31, 1), (47, 1)], 2760, 0),
  ([(3, 1), (29, 1), (67, 1)], 3696, 223),
  ([(2, 1), (5, 1), (11, 1), (53, 1)], 2080, 37),
  ([(7, 3), (17, 1)], 4704, 31),
  ([(2, 3), (3, 6)], 1944, 167),
  ([(19, 1), (307, 1)], 5508, 61),
  ([(2, 1), (2917, 1)], 2916, 7477),
  ([(3, 1), (5, 1), (389, 1)], 3104, 7),
  ([(2, 2), (1459, 1)], 2916, 5527),
  ([(13, 1), (449, 1)], 5376, 115343),
  ([(2, 1), (3, 1), (7, 1), (139, 1)], 1656, 149),
  ([(5839, 1)], 5838, 5),
  ([(2, 4), (5, 1), (73, 1)], 2304, 191),
  ([(3, 2), (11, 1), (59, 1)], 3480, 19),
  ([(2, 1), (23, 1), (127, 1)], 2772, 26141),
  ([(5843, 1)], 5842, 5),
  ([(2, 2), (3, 1), (487, 1)], 1944, 987559),
  ([(5, 1), (7, 1), (167, 1)], 3984, 0),
  ([(2, 1), (37, 1), (79, 1)], 2808, 7896071),
  ([(3, 1), (1949, 1)], 3896, 7),
  ([(2, 3), (17, 1), (43, 1)], 2688, 11),
  ([(5849, 1)], 5848, 13),
  ([(2, 1), (3, 2), (5, 2), (13, 1)], 1440, 190667),
  ([(5851, 1)], 5850, 5),
  ([(2, 2), (7, 1), (11, 1), (19, 1)], 2160, 0),
  ([(3, 1), (1951, 1)], 3900, 10957),
  ([(2, 1), (2927, 1)], 2926, 0),
  ([(5, 1), (1171, 1)], 4680, 47),
  ([(2, 5), (3, 1), (61, 1)], 1920, 409),
  ([(5857, 1)], 5856, 359),
  ([(2, 1), (29, 1), (101, 1)], 2800, 79),
  ([(3, 3), (7, 1), (31, 1)], 3240, 3023),
  ([(2, 2), (5, 1), (293, 1)], 2336, 11),
  ([(5861, 1)], 5860, 13),
  ([(2, 1), (3, 1), (977, 1)], 1952, 7),
  ([(11, 1), (13, 1), (41, 1)], 4800, 1093),
  ([(2, 3), (733, 1)], 2928, 271),
  ([(3, 1), (5, 1), (17, 1), (23, 1)], 2816, 7),
  ([(2, 1), (7, 1), (419, 1)], 2508, 1888279),
  ([(5867, 1)], 5866, 5),
  ([(2, 2), (3, 2), (163, 1)], 1944, 0),
  ([(5869, 1)], 5868, 163),
  ([(2, 1), (5, 1), (587, 1)], 2344, 127),
  ([(3, 1), (19, 1), (103, 1)], 3672, 113),
  ([(2, 4), (367, 1)], 2928, 29),
  ([(7, 1), (839, 1)], 5028, 0),
  ([(2, 1), (3, 1), (11, 1), (89, 1)], 1760, 7),
  ([(5, 3), (47, 1)], 4600, 431),
  ([(2, 2), (13, 1), (113, 1)], 2688, 27043),
  ([(3, 2), (653, 1)], 3912, 19),
  ([(2, 1), (2939, 1)], 2938, 11),
  ([(5879, 1)], 5878, 5),
  ([(2, 3), (3, 1), (5, 1), (7, 2)], 1344, 19),
  ([(5881, 1)], 5880, 0),
  ([(2, 1), (17, 1), (173, 1)], 2752, 4007219),
  ([(3, 1), (37, 1), (53, 1)], 3744, 439),
  ([(2, 2), (1471, 1)], 2940, 751),
  ([(5, 1), (11, 1), (107, 1)], 4240, 13),
  ([(2, 1), (3, 3), (109, 1)], 1944, 31),
  ([(7, 1), (29, 2)], 4872, 67),
  ([(2, 8), (23, 1)], 2816, 59),
  ([(3, 1), (13, 1), (151, 1)], 3600, 23),
  ([(2, 1), (5, 1), (19, 1), (31, 1)], 2160, 0),
  ([(43, 1), (137, 1)], 5712, 0),
  ([(2, 2), (3, 1), (491, 1)], 1960, 103),
  ([(71, 1), (83, 1)], 5740, 653),
  ([(2, 1), (7, 1), (421, 1)], 2520, 229),
  ([(3, 2), (5, 1), (131, 1)], 3120, 19),
  ([(2, 3), (11, 1), (67, 1)], 2640, 59),
  ([(5897, 1)], 5896, 13),
  ([(2, 1), (3, 1), (983, 1)], 1964, 7),
  ([(17, 1), (347, 1)], 5536, 641),
  ([(2, 2), (5, 2), (59, 1)], 2320, 5381)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem block58 : CompositeOn 5801 5901 :=
  checkBlock_sound 5801 rows58 (by decide +kernel)
    ⟨w5805, w5809, w5811, w5828, w5845, w5852, w5854, w5868, w5873, w5881, w5890, w5891,
     True.intro⟩

set_option maxRecDepth 100000 in
private def w5902 : FermatFails 60 2712 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5905 : FermatFails 57 4720 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5908 : FermatFails 54 2520 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5922 : FermatFails 40 1656 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5925 : FermatFails 37 3120 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5929 : FermatFails 33 4620 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5942 : FermatFails 20 2970 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5943 : FermatFails 19 3384 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5951 : FermatFails 11 5400 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5957 : FermatFails 5 4752 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5958 : FermatFails 4 1980 := by decide +kernel

set_option maxRecDepth 100000 in
private def w5959 : FermatFails 3 5800 := by decide +kernel

private def rows59 : List Row := [
  ([(3, 1), (7, 1), (281, 1)], 3360, 2113),
  ([(2, 1), (13, 1), (227, 1)], 2712, 0),
  ([(5903, 1)], 5902, 5),
  ([(2, 4), (3, 2), (41, 1)], 1920, 167),
  ([(5, 1), (1181, 1)], 4720, 0),
  ([(2, 1), (2953, 1)], 2952, 87961),
  ([(3, 1), (11, 1), (179, 1)], 3560, 7),
  ([(2, 2), (7, 1), (211, 1)], 2520, 0),
  ([(19, 1), (311, 1)], 5580, 541309),
  ([(2, 1), (3, 1), (5, 1), (197, 1)], 1568, 7),
  ([(23, 1), (257, 1)], 5632, 37),
  ([(2, 3), (739, 1)], 2952, 607),
  ([(3, 4), (73, 1)], 3888, 53),
  ([(2, 1), (2957, 1)], 2956, 379),
  ([(5, 1), (7, 1), (13, 2)], 3744, 197),
  ([(2, 2), (3, 1), (17, 1), (29, 1)], 1792, 461),
  ([(61, 1), (97, 1)], 5760, 13421),
  ([(2, 1), (11, 1), (269, 1)], 2680, 29),
  ([(3, 1), (1973, 1)], 3944, 7),
  ([(2, 5), (5, 1), (37, 1)], 2304, 664561),
  ([(31, 1), (191, 1)], 5700, 587),
  ([(2, 1), (3, 2), (7, 1), (47, 1)], 1656, 0),
  ([(5923, 1)], 5922, 5),
  ([(2, 2), (1481, 1)], 2960, 44129),
  ([(3, 1), (5, 2), (79, 1)], 3120, 0),
  ([(2, 1), (2963, 1)], 2962, 13759),
  ([(5927, 1)], 5926, 5),
  ([(2, 3), (3, 1), (13, 1), (19, 1)], 1728, 11),
  ([(7, 2), (11, 2)], 4620, 0),
  ([(2, 1), (5, 1), (593, 1)], 2368, 4651),
  ([(3, 2), (659, 1)], 3948, 17),
  ([(2, 2), (1483, 1)], 2964, 4783),
  ([(17, 1), (349, 1)], 5568, 71),
  ([(2, 1), (3, 1), (23, 1), (43, 1)], 1848, 19),
  ([(5, 1), (1187, 1)], 4744, 8191),
  ([(2, 4), (7, 1), (53, 1)], 2496, 853),
  ([(3, 1), (1979, 1)], 3956, 7),
  ([(2, 1), (2969, 1)], 2968, 11),
  ([(5939, 1)], 5938, 5),
  ([(2, 2), (3, 3), (5, 1), (11, 1)], 1440, 229),
  ([(13, 1), (457, 1)], 5472, 131),
  ([(2, 1), (2971, 1)], 2970, 0),
  ([(3, 1), (7, 1), (283, 1)], 3384, 0),
  ([(2, 3), (743, 1)], 2968, 135101),
  ([(5, 1), (29, 1), (41, 1)], 4480, 13),
  ([(2, 1), (3, 1), (991, 1)], 1980, 29),
  ([(19, 1), (313, 1)], 5616, 719),
  ([(2, 2), (1487, 1)], 2972, 19),
  ([(3, 2), (661, 1)], 3960, 83),
  ([(2, 1), (5, 2), (7, 1), (17, 1)], 1920, 137),
  ([(11, 1), (541, 1)], 5400, 0),
  ([(2, 6), (3, 1), (31, 1)], 1920, 19),
  ([(5953, 1)], 5952, 230143),
  ([(2, 1), (13, 1), (229, 1)], 2736, 127),
  ([(3, 1), (5, 1), (397, 1)], 3168, 113),
  ([(2, 2), (1489, 1)], 2976, 8954857),
  ([(7, 1), (23, 1), (37, 1)], 4752, 0),
  ([(2, 1), (3, 2), (331, 1)], 1980, 0),
  ([(59, 1), (101, 1)], 5800, 0),
  ([(2, 3), (5, 1), (149, 1)], 2368, 59),
  ([(3, 1), (1987, 1)], 3972, 233)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem block59 : CompositeOn 5901 5962 :=
  checkBlock_sound 5901 rows59 (by decide +kernel)
    ⟨w5902, w5905, w5908, w5922, w5925, w5929, w5942, w5943, w5951, w5957, w5958, w5959,
     True.intro⟩


private theorem allComposite : CompositeOn 1 5962 := by
  refine block00.append ?_
  refine block01.append ?_
  refine block02.append ?_
  refine block03.append ?_
  refine block04.append ?_
  refine block05.append ?_
  refine block06.append ?_
  refine block07.append ?_
  refine block08.append ?_
  refine block09.append ?_
  refine block10.append ?_
  refine block11.append ?_
  refine block12.append ?_
  refine block13.append ?_
  refine block14.append ?_
  refine block15.append ?_
  refine block16.append ?_
  refine block17.append ?_
  refine block18.append ?_
  refine block19.append ?_
  refine block20.append ?_
  refine block21.append ?_
  refine block22.append ?_
  refine block23.append ?_
  refine block24.append ?_
  refine block25.append ?_
  refine block26.append ?_
  refine block27.append ?_
  refine block28.append ?_
  refine block29.append ?_
  refine block30.append ?_
  refine block31.append ?_
  refine block32.append ?_
  refine block33.append ?_
  refine block34.append ?_
  refine block35.append ?_
  refine block36.append ?_
  refine block37.append ?_
  refine block38.append ?_
  refine block39.append ?_
  refine block40.append ?_
  refine block41.append ?_
  refine block42.append ?_
  refine block43.append ?_
  refine block44.append ?_
  refine block45.append ?_
  refine block46.append ?_
  refine block47.append ?_
  refine block48.append ?_
  refine block49.append ?_
  refine block50.append ?_
  refine block51.append ?_
  refine block52.append ?_
  refine block53.append ?_
  refine block54.append ?_
  refine block55.append ?_
  refine block56.append ?_
  refine block57.append ?_
  refine block58.append ?_
  exact block59

end OMA.OeisA234388

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a234388.main) := by
  intro h
  obtain ⟨k, m, hk, hm, hsum, hp⟩ := h.1 5962 (by decide)
  have heq : k = 5962 - m := by omega
  subst k
  exact OMA.OeisA234388.allComposite m (by omega) (by omega) hp
