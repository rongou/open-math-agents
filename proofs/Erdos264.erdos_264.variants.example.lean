import FormalConjectures.ErdosProblems.«264»

/-! Shortened version of the incumbent proof (all of its mathematics is reused).
Argument (from the incumbent): with A n = 2^2^n, c n = A n + b n, D N = prod of c n for n < N,
the integers I N = num q * D N - den q * P N equal den q * D N * T N where T N is the tail sum.
For large N the bounds on D N (via prod A = A N / 2), on T and the growth estimate force
I (N+1) - I N = 0, hence (c N - 1) * T N = 1 for all large N; two consecutive instances together with
T N = 1 / c N + T (N+1) give A N * (2 b N - 1) = b (N+1) - 1 - b N ^ 2 + b N, impossible for large A N.
Reused from the incumbent: the definitions A, cZ, D, P, f, T, I, M, N0, N1, the lemmas Asuc, Age2, Apos,
Aadd, Alin, prodA, cZc, Pc, hlg, hfpos, hfle, hsum, hsa, hTr, hS, hIr, hIrec, hDabs, hgr, hkey (including
its estimates hnum, ht1', ht2', hdiff, hlt) and the final case split on the sign of b N1.
Changes: integer bound B built with toNat/natAbs and omega, Pc stated with f, simpler hIr,
inlined tail bounds, endgame via one linear_combination instead of solving for T, and shorter nlinarith steps. -/

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @Erdos264.erdos_264.variants.example := by
  intro b ⟨Bu, hBu⟩ ⟨Bl, hBl⟩ h0 _
  have hc (n : ℕ) : (2 : ℤ) ^ (2 ^ n) + b n ≠ 0 := by tauto
  let A (n : ℕ) : ℝ := (2 : ℝ) ^ (2 ^ n)
  have Asuc (n) : A (n + 1) = A n ^ 2 := by dsimp [A]; rw [pow_succ, pow_mul]
  have Age2 (n) : 2 ≤ A n := le_self_pow₀ (by norm_num) (by positivity)
  have Apos (n) : 0 < A n := two_pos.trans_le (Age2 n)
  have Aadd (N k : ℕ) : A N * 2 ^ k ≤ A (N + k) := by
    induction k with
    | zero => simp
    | succ k ih => rw [← add_assoc, Asuc, pow_succ]; nlinarith [Age2 (N + k), Apos (N + k)]
  have Alin (n : ℕ) : 2 * (n : ℝ) ≤ A n := by
    have h1 := Aadd 0 n
    have h2 : A 0 = 2 := by simp [A]
    have h3 : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
    rw [h2, zero_add] at h1; linarith
  have prodA (N : ℕ) : ∏ n ∈ Finset.range N, A n = A N / 2 := by
    induction N with | zero => simp [A] | succ N ih => rw [Finset.prod_range_succ, ih, Asuc]; ring
  let cZ (n : ℕ) : ℤ := 2 ^ (2 ^ n) + b n
  let D (N : ℕ) : ℤ := ∏ n ∈ Finset.range N, cZ n
  let P (N : ℕ) : ℤ := Nat.rec 0 (fun N p => cZ N * p + D N) N
  have cZc (n) : (cZ n : ℝ) = A n + b n := by simp [cZ, A]
  obtain ⟨B, hB⟩ : ∃ B : ℕ, ∀ n, |(b n : ℝ)| ≤ B := ⟨Bu.toNat + Bl.natAbs, fun n => by
    have := hBu ⟨n, rfl⟩; have := hBl ⟨n, rfl⟩
    rw [← Int.cast_abs, ← Int.cast_natCast]; exact Int.cast_le.2 (abs_le.2 ⟨by omega, by omega⟩)⟩
  let f (n : ℕ) : ℝ := 1 / (A n + b n)
  have Pc (N : ℕ) : (Int.cast (P N) : ℝ) = D N *∑ n ∈ Finset.range N, f n := by
    induction N with
    | zero => simp [P]
    | succ N ih =>
      have hN : A N + b N ≠ 0 := by rw [← cZc]; exact_mod_cast hc N
      simp only [P, D, f, cZc, Finset.prod_range_succ, Finset.sum_range_succ, Int.cast_add, Int.cast_mul, Int.cast_prod] at ih ⊢
      rw [ih]; field_simp
  have hlg (n) (hn : B ≤ n) : A n / 2 ≤ A n + b n := by
    linarith [Alin n, (abs_le.mp (hB n)).1, (by exact_mod_cast hn : (B : ℝ) ≤ n)]
  have hfpos (n) (hn : B ≤ n) : 0 < f n := div_pos one_pos (by linarith [hlg n hn, Apos n])
  have hfle (N) (hN : B ≤ N) (k : ℕ) : f (k + N) ≤ (2 / A N) * (1 / 2) ^ k := by
    have := hlg (N + k) (by omega); have := Aadd N k
    dsimp only [f]; rw [add_comm k N, one_div_pow, div_mul_div_comm, mul_one,
      div_le_div_iff₀ (by linarith [Apos (N + k)]) (mul_pos (Apos N) (by positivity))]; linarith
  have hsum : Summable f := (summable_nat_add_iff B).mp <|
    Summable.of_nonneg_of_le (fun k => (hfpos (k + B) (by omega)).le) (hfle B le_rfl) (summable_geometric_two.mul_left _)
  have hsa (N) : Summable fun k => f (k + N) := (summable_nat_add_iff N).mpr hsum
  let T (N : ℕ) : ℝ := ∑' k, f (k + N)
  have hTr (N) : T N = f N + T (N + 1) := by
    dsimp [T]; rw [(hsa N).tsum_eq_zero_add, zero_add]
    congr 1; exact tsum_congr fun k => by rw [add_right_comm, add_assoc]
  have hS (N) : ∑' n, f n = ∑ n ∈ Finset.range N, f n + T N := by
    induction N with | zero => simp [T] | succ N ih => rw [ih, Finset.sum_range_succ, hTr N]; ring
  rintro ⟨q, hq⟩
  set d := q.den
  have hd : (0 : ℝ) < d := by exact_mod_cast q.den_pos
  let I (N : ℕ) : ℤ := q.num * D N - d * P N
  have hIr (N) : (I N : ℝ) = d * D N * T N := by
    have hqf : (q : ℝ) = ∑' n, f n := by simpa [f, A] using hq
    have h1 := hS N; rw [← hqf, Rat.cast_def, div_eq_iff (by positivity)] at h1
    simp only [I, d, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Pc]; linear_combination (D N : ℝ) * h1
  have hIrec (N) : I (N + 1) = cZ N * I N - d * D N := by simp only [I, P, D, Finset.prod_range_succ]; ring
  have hDabs (N) : |(D N : ℝ)| ≤ ((B : ℝ) + 1) ^ N * (A N / 2) := by
    simp only [D, Int.cast_prod, Finset.abs_prod]
    rw [← prodA N, show ((B : ℝ) + 1) ^ N = ∏ _ ∈ Finset.range N, ((B : ℝ) + 1) by simp, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun n _ => ?_
    rw [cZc, abs_le]; have := abs_le.1 (hB n); have := mul_le_mul_of_nonneg_left (Age2 n) B.cast_nonneg
    constructor <;> linarith [Apos n, B.cast_nonneg (α := ℝ)]
  let M : ℝ := 16 * ((B : ℝ) + 1) ^ 2 + 8
  let N0 := d * (16 * (B + 1) ^ 2 + 8) + (B + 1) + 4
  have hgr (N) (hN : N0 ≤ N) : (d : ℝ) * M * ((B : ℝ) + 1) ^ N ≤ A N := by
    have hsq : ∀ m, 4 ≤ m → m * m ≤ 2 ^ m := fun m hm => by
      induction m, hm using Nat.le_induction with | base => norm_num | succ k _ ih => rw [pow_succ]; nlinarith
    have hnat : d * (16 * (B + 1) ^ 2 + 8) * (B + 1) ^ N ≤ 2 ^ (2 ^ N) := by
      calc _ ≤ 2 ^ N * (2 ^ (B + 1)) ^ N := Nat.mul_le_mul (le_trans (by omega) Nat.lt_two_pow_self.le)
              (Nat.pow_le_pow_left Nat.lt_two_pow_self.le N)
        _ = 2 ^ (N + (B + 1) * N) := by rw [← pow_mul, ← pow_add]
        _ ≤ 2 ^ (N * N) := Nat.pow_le_pow_right (by norm_num) (by
          have : B + 2 ≤ N := by dsimp [N0] at hN; omega
          nlinarith only [this])
        _ ≤ 2 ^ (2 ^ N) := Nat.pow_le_pow_right (by norm_num) (hsq N (by omega))
    simp only [M, A]; exact_mod_cast hnat
  let N1 := N0 + B + 1
  have hkey (N) (hN : N1 ≤ N) : (A N + b N - 1) * T N = 1 := by
    have hAv := Age2 N; have hAp := Apos N
    have hAB : 2 * (B : ℝ) ≤ A N := by linarith [Alin N, (by exact_mod_cast (by omega : B ≤ N) : (B : ℝ) ≤ N)]
    obtain ⟨hb0l, hb0u⟩ := abs_le.mp (hB N); obtain ⟨hb1l, hb1u⟩ := abs_le.mp (hB (N + 1))
    set Av := A N; set c0 := Av + b N; set c1 := Av ^ 2 + b (N + 1); set t := T (N + 2)
    have hc0 : Av / 2 ≤ c0 := hlg N (by omega)
    have hc1 : Av ^ 2 / 2 ≤ c1 := by dsimp [c1]; nlinarith only [hAv, hAB, hb1l]
    have hc0p : 0 < c0 := by linarith only [hAp, hc0]
    have hc1p : 0 < c1 := by nlinarith only [hAp, hc1]
    have ht0 : 0 ≤ t := tsum_nonneg fun k => (hfpos _ (by omega)).le
    have ht1 : t ≤ 4 / Av ^ 4 := by
      have := Summable.tsum_le_tsum (hfle _ (by omega)) (hsa (N + 2)) (summable_geometric_two.mul_left _)
      rw [tsum_mul_left, tsum_geometric_two, Asuc, Asuc] at this; exact this.trans_eq (by ring)
    have hTN : T N = 1 / c0 + 1 / c1 + t := by rw [hTr N, hTr (N + 1)]; dsimp [f, c0, c1, Av, t]; rw [Asuc]; ring
    have hx : |(c0 - 1) * T N - 1| ≤ M / Av ^ 2 := by
      rw [hTN, show (c0 - 1) * (1 / c0 + 1 / c1 + t) - 1 = (c0 ^ 2 - c0 - c1) / (c0 * c1) + (c0 - 1) * t by
        have := hc0p.ne'; have := hc1p.ne'; field_simp; ring]
      have hnum : |c0 ^ 2 - c0 - c1| ≤ 4 * ((B : ℝ) + 1) ^ 2 * Av := by
        rw [abs_le, show c0 ^ 2 - c0 - c1 = 2 * Av * b N + (b N : ℝ) ^ 2 - Av - b N - b (N + 1) by dsimp [c0, c1]; ring]
        have hBn : (0 : ℝ) ≤ B := by positivity
        constructor <;> nlinarith only [mul_le_mul_of_nonneg_left hb0u hAp.le, mul_le_mul_of_nonneg_left hb0l hAp.le,
          mul_le_mul_of_nonneg_left hAv hBn, mul_le_mul_of_nonneg_left hAv (sq_nonneg (B : ℝ)), hAv, hb0l, hb0u,
          hb1l, hb1u, hBn, sq_nonneg (b N : ℝ)]
      have ht1' : |(c0 ^ 2 - c0 - c1) / (c0 * c1)| ≤ 16 * ((B : ℝ) + 1) ^ 2 / Av ^ 2 := by
        rw [abs_div, abs_of_pos (mul_pos hc0p hc1p), div_le_div_iff₀ (mul_pos hc0p hc1p) (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_right hnum (sq_nonneg Av), mul_le_mul_of_nonneg_left (mul_le_mul hc0 hc1 (by positivity) hc0p.le) (sq_nonneg ((B : ℝ) + 1))]
      have ht2' : |(c0 - 1) * t| ≤ 8 / Av ^ 2 := by
        rw [abs_of_nonneg (mul_nonneg (by linarith only [hAv, hc0]) ht0)]
        exact (mul_le_mul (show c0 - 1 ≤ 2 * Av by dsimp [c0]; linarith only [hAv, hAB, hb0u]) ht1 ht0 (by positivity)).trans
          (by rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith only [mul_le_mul_of_nonneg_left hAv (pow_nonneg hAp.le 3), pow_nonneg hAp.le 3])
      exact (abs_add_le _ _).trans <| (add_le_add ht1' ht2').trans_eq (by dsimp [M]; ring)
    have hdiff : ((I (N + 1) - I N : ℤ) : ℝ) = d * D N * ((c0 - 1) * T N - 1) := by
      rw [hIrec N]; push_cast; rw [hIr N, cZc]; ring
    have hlt : |((I (N + 1) - I N : ℤ) : ℝ)| < 1 := by
      rw [hdiff, abs_mul, abs_mul, abs_of_pos hd]
      calc (d : ℝ) * |(D N : ℝ)| * |(c0 - 1) * T N - 1|
          ≤ d * (((B : ℝ) + 1) ^ N * (Av / 2)) * (M / Av ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hDabs N) hd.le) hx (abs_nonneg _) (by positivity)
        _ = (d * M * ((B : ℝ) + 1) ^ N) / Av / 2 := by field_simp
        _ ≤ Av / Av / 2 := by gcongr; exact hgr N (by omega)
        _ < 1 := by rw [div_self hAp.ne']; norm_num
    have hz : I (N + 1) - I N = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
    have := (mul_eq_zero.1 (hdiff.symm.trans (by rw [hz]; simp))).resolve_left
      (mul_ne_zero hd.ne' (by exact_mod_cast Finset.prod_ne_zero_iff.2 fun n _ => hc n))
    linarith
  have k0 := hkey N1 le_rfl; have k1 := hkey (N1 + 1) (by omega)
  have hr : (A N1 + b N1) * T N1 = 1 + (A N1 + b N1) * T (N1 + 1) := by
    rw [hTr N1, mul_add]; dsimp only [f]; rw [mul_one_div_cancel (by rw [← cZc]; exact_mod_cast hc N1)]
  rw [Asuc] at k1
  have key : A N1 * (2 * b N1 - 1) = b (N1 + 1) - 1 - b N1 ^ 2 + b N1 := by
    linear_combination (-(A N1 ^ 2 + b (N1 + 1) - 1) * (A N1 + b N1 - 1)) * hr +
      (A N1 ^ 2 + b (N1 + 1) - 1) * (A N1 + b N1) * k0 - (A N1 + b N1) * (A N1 + b N1 - 1) * k1
  have hM : 16 * ((B : ℝ) + 1) ^ 2 + 8 ≤ A N1 := ((le_mul_of_one_le_left (by positivity)
    (by exact_mod_cast q.den_pos)).trans (le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (le_add_of_nonneg_left B.cast_nonneg)))).trans (hgr N1 (by omega))
  obtain ⟨h0, h1⟩ := abs_le.mp (hB N1); obtain ⟨h2, h3⟩ := abs_le.mp (hB (N1 + 1))
  have hBn : (0 : ℝ) ≤ B := by positivity
  have hsq : (b N1 : ℝ) ^ 2 ≤ B ^ 2 := by nlinarith only [h0, h1]
  rcases le_or_gt (b N1) 0 with h | h
  · nlinarith only [key, hM, h0, h2, hsq, hBn, mul_nonpos_of_nonneg_of_nonpos (Apos N1).le
      (by exact_mod_cast h : (b N1 : ℝ) ≤ 0)]
  · nlinarith only [key, hM, h1, h3, hBn, sq_nonneg (b N1 : ℝ),
      mul_le_mul_of_nonneg_left (by exact_mod_cast h : (1 : ℝ) ≤ b N1) (Apos N1).le]
