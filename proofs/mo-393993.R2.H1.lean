import OMAReductions.R_mo_393993_R2

/-!
# Proof of H1 for MO 393993 (R2): Terminal 3 digits of `(5^k)!`

Source: https://mathoverflow.net/questions/393993
-- Credit: @bigdegenenergy

We prove `OMA.R_mo_393993_R2.H1`: for every `k ≥ 3`, the stripped factorial
`(5^k)! / 10^{v₁₀((5^k)!)}` is congruent to `88` modulo `1000` when `k ≡ 3 (mod 4)`
and to `16` modulo `1000` when `k ≡ 0 (mod 4)`.
-/

namespace OMA.P_mo_393993_R2_H1

/-- Product of integers in `[1, n]` not divisible by `5`. -/
private def coprimeFiveProd (n : ℕ) : ℕ :=
  ∏ i ∈ (Finset.Icc 1 n).filter (fun i => i % 5 ≠ 0), i

/-- `5`-adic valuation sequence `v(k) = (5^k - 1) / 4`, defined recursively. -/
private def fiveVal : ℕ → ℕ
  | 0 => 0
  | k + 1 => fiveVal k + 5 ^ k

/-- The `5`-free part of `(5^k)!`, defined recursively. -/
private def fiveFreeFact : ℕ → ℕ
  | 0 => 1
  | k + 1 => fiveFreeFact k * coprimeFiveProd (5 ^ (k + 1))

private lemma prod_Icc_one_eq_factorial : ∀ n : ℕ, ∏ i ∈ Finset.Icc 1 n, i = n.factorial
  | 0 => by simp
  | n + 1 => by
    have hset : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : n + 1 ∉ Finset.Icc 1 n := by
      simp
    rw [hset, Finset.prod_insert hnot, prod_Icc_one_eq_factorial n, Nat.factorial_succ]

private lemma factorial_five_mul (m : ℕ) :
    (5 * m).factorial = 5 ^ m * m.factorial * coprimeFiveProd (5 * m) := by
  rw [← prod_Icc_one_eq_factorial (5 * m)]
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.Icc 1 (5 * m)) (fun i => i % 5 = 0)]
  have hnot :
      (Finset.Icc 1 (5 * m)).filter (fun i => ¬ i % 5 = 0) =
        (Finset.Icc 1 (5 * m)).filter (fun i => i % 5 ≠ 0) := by
    rfl
  rw [hnot]
  change (∏ x ∈ (Finset.Icc 1 (5 * m)).filter (fun i => i % 5 = 0), x) *
      coprimeFiveProd (5 * m) = _
  congr 1
  have himg :
      (Finset.Icc 1 (5 * m)).filter (fun i => i % 5 = 0) =
        (Finset.Icc 1 m).image (fun j => 5 * j) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hx1, hxm⟩, hmod⟩
      refine ⟨x / 5, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨j, ⟨hj1, hjm⟩, rfl⟩
      exact ⟨⟨by omega, by omega⟩, by omega⟩
  rw [himg, Finset.prod_image (fun a _ b _ h => by omega)]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]
  have hcard : m + 1 - 1 = m := by omega
  rw [hcard, prod_Icc_one_eq_factorial m]

private lemma coprimeFiveProd_pos (n : ℕ) : 0 < coprimeFiveProd n := by
  unfold coprimeFiveProd
  refine Finset.prod_pos fun i hi => ?_
  simp only [Finset.mem_filter, Finset.mem_Icc] at hi
  omega

private lemma not_five_dvd_coprimeFiveProd (n : ℕ) : ¬ 5 ∣ coprimeFiveProd n := by
  unfold coprimeFiveProd
  rw [((by decide : Nat.Prime 5).prime).dvd_finsetProd_iff]
  rintro ⟨i, hi, hdvd⟩
  simp only [Finset.mem_filter] at hi
  exact hi.2 (Nat.mod_eq_zero_of_dvd hdvd)

private lemma factorial_pow_five_eq (k : ℕ) :
    (5 ^ k).factorial = 5 ^ fiveVal k * fiveFreeFact k := by
  induction k with
  | zero =>
    simp [fiveVal, fiveFreeFact]
  | succ k ih =>
    have hpow : 5 ^ (k + 1) = 5 * 5 ^ k := by ring
    rw [hpow, factorial_five_mul (5 ^ k), ih]
    simp only [fiveVal, fiveFreeFact, ← hpow, pow_add]
    ring

private lemma fiveFreeFact_pos (k : ℕ) : 0 < fiveFreeFact k := by
  induction k with
  | zero => simp [fiveFreeFact]
  | succ k ih => exact Nat.mul_pos ih (coprimeFiveProd_pos _)

private lemma not_five_dvd_fiveFreeFact (k : ℕ) : ¬ 5 ∣ fiveFreeFact k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [fiveFreeFact, (by decide : Nat.Prime 5).dvd_mul]
    exact not_or.mpr ⟨ih, not_five_dvd_coprimeFiveProd _⟩

private lemma padicValNat_five_eq {m v a : ℕ} (ha0 : 0 < a) (ha5 : ¬ 5 ∣ a)
    (hm : m = 5 ^ v * a) : padicValNat 5 m = v := by
  have hp : 0 < (5 : ℕ) ^ v := by positivity
  have hm0 : m ≠ 0 := by
    rw [hm]
    exact Nat.mul_ne_zero hp.ne' ha0.ne'
  have hv_le : v ≤ padicValNat 5 m :=
    (padicValNat_dvd_iff_le_of_ne_one (by decide : (5 : ℕ) ≠ 1) hm0).mp ⟨a, hm⟩
  have hnot_dvd : ¬ 5 ^ (v + 1) ∣ m := by
    rintro ⟨w, hw⟩
    apply ha5
    refine ⟨w, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left hp
    calc
      5 ^ v * a = m := hm.symm
      _ = 5 ^ (v + 1) * w := hw
      _ = 5 ^ v * (5 * w) := by rw [pow_succ]; ring
  have hv_lt : ¬ v + 1 ≤ padicValNat 5 m :=
    mt (padicValNat_dvd_iff_le_of_ne_one (p := 5) (n := v + 1) (by decide) hm0).mpr hnot_dvd
  omega

private lemma padicValNat_ten_factorial_pow_five (k : ℕ) :
    padicValNat 10 (5 ^ k).factorial = fiveVal k := by
  rw [OMA.R_mo_393993_R2.padicValNat_ten_factorial_eq_five]
  exact padicValNat_five_eq (fiveFreeFact_pos k) (not_five_dvd_fiveFreeFact k)
    (factorial_pow_five_eq k)

private lemma stripped_mul_pow_two (k : ℕ) :
    ((5 ^ k).factorial / 10 ^ padicValNat 10 (5 ^ k).factorial) * 2 ^ fiveVal k =
      fiveFreeFact k := by
  have hv : padicValNat 10 (5 ^ k).factorial = fiveVal k :=
    padicValNat_ten_factorial_pow_five k
  have hdiv_mul :
      ((5 ^ k).factorial / 10 ^ padicValNat 10 (5 ^ k).factorial) *
          10 ^ padicValNat 10 (5 ^ k).factorial =
        (5 ^ k).factorial :=
    Nat.div_mul_cancel pow_padicValNat_dvd
  rw [hv] at hdiv_mul
  have h5pos : 0 < (5 : ℕ) ^ fiveVal k := by positivity
  apply Nat.eq_of_mul_eq_mul_left h5pos
  calc
    5 ^ fiveVal k *
        (((5 ^ k).factorial / 10 ^ padicValNat 10 (5 ^ k).factorial) * 2 ^ fiveVal k)
      = ((5 ^ k).factorial / 10 ^ padicValNat 10 (5 ^ k).factorial) *
          (2 * 5) ^ fiveVal k := by rw [mul_pow]; ring
    _ = ((5 ^ k).factorial / 10 ^ padicValNat 10 (5 ^ k).factorial) *
          10 ^ fiveVal k := by rfl
    _ = (5 ^ k).factorial := by rw [hv]; exact hdiv_mul
    _ = 5 ^ fiveVal k * fiveFreeFact k := factorial_pow_five_eq k

private lemma coprimeFiveProd_cast_125_mul (q : ℕ) :
    (coprimeFiveProd (125 * q) : ZMod 125) = (coprimeFiveProd 125 : ZMod 125) ^ q := by
  induction q with
  | zero =>
    simp [coprimeFiveProd]
  | succ q ih =>
    have hsplit :
        Finset.Icc 1 (125 * (q + 1)) =
          Finset.Icc 1 (125 * q) ∪ Finset.Icc (125 * q + 1) (125 * q + 125) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hdisj :
        Disjoint
          ((Finset.Icc 1 (125 * q)).filter (fun i => i % 5 ≠ 0))
          ((Finset.Icc (125 * q + 1) (125 * q + 125)).filter (fun i => i % 5 ≠ 0)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_Icc] at hx1 hx2
      omega
    have hblock :
        (Finset.Icc (125 * q + 1) (125 * q + 125)).filter (fun i => i % 5 ≠ 0) =
          ((Finset.Icc 1 125).filter (fun i => i % 5 ≠ 0)).image (fun r => 125 * q + r) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨hx1, hx2⟩, hmod⟩
        exact ⟨x - 125 * q, ⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
      · rintro ⟨r, ⟨⟨hr1, hr2⟩, hmod⟩, rfl⟩
        exact ⟨⟨by omega, by omega⟩, by omega⟩
    have hblock_prod :
        ((∏ i ∈ (Finset.Icc (125 * q + 1) (125 * q + 125)).filter (fun i => i % 5 ≠ 0), i : ℕ) :
            ZMod 125) =
          (coprimeFiveProd 125 : ZMod 125) := by
      rw [hblock, Finset.prod_image (fun a _ b _ h => by omega)]
      unfold coprimeFiveProd
      push_cast
      refine Finset.prod_congr rfl fun r _ => ?_
      have h125 : (125 : ZMod 125) = 0 := by decide
      simp [h125]
    unfold coprimeFiveProd at *
    rw [hsplit, Finset.filter_union, Finset.prod_union hdisj, Nat.cast_mul, ih, hblock_prod,
      pow_succ]

private lemma coprimeFiveProd_cast_5 : (coprimeFiveProd 5 : ZMod 125) = 24 := by
  unfold coprimeFiveProd
  push_cast
  decide

private lemma coprimeFiveProd_cast_25 : (coprimeFiveProd 25 : ZMod 125) = -1 := by
  unfold coprimeFiveProd
  push_cast
  decide

private lemma block25_cast {j : ℕ} (hj : j < 5) :
    ∏ r ∈ (Finset.Icc 1 25).filter (fun i => i % 5 ≠ 0), ((25 * j + r : ℕ) : ZMod 125) = -1 := by
  interval_cases j <;> decide

private lemma coprimeFiveProd_cast_125 : (coprimeFiveProd 125 : ZMod 125) = -1 := by
  unfold coprimeFiveProd
  push_cast
  have hunion :
      (Finset.Icc 1 125).filter (fun i => i % 5 ≠ 0) =
        (Finset.range 5).biUnion
          (fun j => ((Finset.Icc 1 25).filter (fun i => i % 5 ≠ 0)).image (fun r => 25 * j + r)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_image]
    constructor
    · rintro ⟨⟨hx1, hx2⟩, hmod⟩
      refine ⟨(x - 1) / 25, by omega, (x - 1) % 25 + 1, ⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
    · rintro ⟨j, hj, r, ⟨⟨hr1, hr2⟩, hmod⟩, rfl⟩
      exact ⟨⟨by omega, by omega⟩, by omega⟩
  have hdisj :
      Set.PairwiseDisjoint (Finset.range 5 : Set ℕ)
        (fun j => ((Finset.Icc 1 25).filter (fun i => i % 5 ≠ 0)).image (fun r => 25 * j + r)) := by
    intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc] at hx1 hx2
    rcases hx1 with ⟨r₁, ⟨⟨hr1a, hr1b⟩, _⟩, rfl⟩
    rcases hx2 with ⟨r₂, ⟨⟨hr2a, hr2b⟩, _⟩, heq⟩
    omega
  rw [hunion, Finset.prod_biUnion hdisj]
  have hterm :
      ∀ j ∈ Finset.range 5,
        (∏ i ∈ ((Finset.Icc 1 25).filter (fun i => i % 5 ≠ 0)).image (fun r => 25 * j + r),
          (i : ZMod 125)) = -1 := by
    intro j hj
    rw [Finset.prod_image (fun a _ b _ h => by omega)]
    exact block25_cast (Finset.mem_range.mp hj)
  rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range]
  decide

private lemma coprimeFiveProd_cast_pow_five {j : ℕ} (hj : 2 ≤ j) :
    (coprimeFiveProd (5 ^ j) : ZMod 125) = -1 := by
  by_cases hj2 : j = 2
  · subst hj2
    exact coprimeFiveProd_cast_25
  · have hj3 : 3 ≤ j := by omega
    have hpow : 5 ^ j = 125 * 5 ^ (j - 3) := by
      calc
        5 ^ j = 5 ^ (3 + (j - 3)) := by rw [Nat.add_sub_of_le hj3]
        _ = 125 * 5 ^ (j - 3) := by rw [pow_add]; norm_num
    rw [hpow, coprimeFiveProd_cast_125_mul, coprimeFiveProd_cast_125]
    have hodd : Odd (5 ^ (j - 3)) := Odd.pow (by decide : Odd (5 : ℕ))
    exact hodd.neg_one_pow

private lemma fiveFreeFact_cast_mod_125 {k : ℕ} (hk : 1 ≤ k) :
    (fiveFreeFact k : ZMod 125) = if k % 2 = 1 then 24 else 101 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      simp [fiveFreeFact, coprimeFiveProd_cast_5]
    · have hk1 : 1 ≤ k := by omega
      have hk2 : 2 ≤ k + 1 := by omega
      rw [fiveFreeFact, Nat.cast_mul, ih hk1, coprimeFiveProd_cast_pow_five hk2]
      by_cases hpar : k % 2 = 1
      · have hpar' : (k + 1) % 2 ≠ 1 := by omega
        simp [hpar, hpar']
        decide
      · have hpar' : (k + 1) % 2 = 1 := by omega
        simp [hpar, hpar']
        decide

private lemma pow_five_mod_100 {k : ℕ} (hk : 2 ≤ k) : 5 ^ k % 100 = 25 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk1 : k = 1
    · subst hk1
      decide
    · have hk2 : 2 ≤ k := by omega
      have h := ih hk2
      rw [pow_succ]
      omega

private lemma fiveVal_mod_100 {k : ℕ} (hk : 2 ≤ k) :
    fiveVal k % 100 = (25 * (k % 4) + 56) % 100 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk1 : k = 1
    · subst hk1
      decide
    · have hk2 : 2 ≤ k := by omega
      have hval := ih hk2
      have hpow := pow_five_mod_100 hk2
      rw [fiveVal]
      omega

private lemma pow_two_mod_100_zmod125 (m : ℕ) :
    (2 : ZMod 125) ^ m = (2 : ZMod 125) ^ (m % 100) := by
  have h100 : (2 : ZMod 125) ^ 100 = 1 := by
    have h10 : (2 : ZMod 125) ^ 10 = 24 := by decide
    calc
      (2 : ZMod 125) ^ 100 = ((2 : ZMod 125) ^ 10) ^ 10 := by rw [← pow_mul]
      _ = (24 : ZMod 125) ^ 10 := by rw [h10]
      _ = 1 := by decide
  conv_lhs => rw [← Nat.div_add_mod m 100]
  rw [pow_add, pow_mul, h100, one_pow, one_mul]

private lemma stripped_mod_125 {k : ℕ} (hk : 3 ≤ k) :
    (k % 4 = 3 →
      ((5 ^ k).factorial / 10 ^ padicValNat 10 (5 ^ k).factorial) % 125 = 88) ∧
    (k % 4 = 0 →
      ((5 ^ k).factorial / 10 ^ padicValNat 10 (5 ^ k).factorial) % 125 = 16) := by
  set S := (5 ^ k).factorial / 10 ^ padicValNat 10 (5 ^ k).factorial
  have hrel : (S : ZMod 125) * (2 : ZMod 125) ^ fiveVal k = (fiveFreeFact k : ZMod 125) := by
    have hnat := stripped_mul_pow_two k
    have hcast := congrArg (fun n : ℕ => (n : ZMod 125)) hnat
    simpa [S] using hcast
  rw [pow_two_mod_100_zmod125, fiveVal_mod_100 (by omega),
    fiveFreeFact_cast_mod_125 (by omega)] at hrel
  constructor
  · intro hk3
    have hpar : k % 2 = 1 := by omega
    rw [hk3, if_pos hpar] at hrel
    have h23 : (2 : ZMod 125) ^ ((25 * 3 + 56) % 100) = 23 := by decide
    rw [h23] at hrel
    have hS : (S : ZMod 125) = (88 : ZMod 125) := by
      calc
        (S : ZMod 125) = (S : ZMod 125) * (23 * 87) := by
          have : (23 : ZMod 125) * 87 = 1 := by decide
          rw [this, mul_one]
        _ = ((S : ZMod 125) * 23) * 87 := by ring
        _ = 24 * 87 := by rw [hrel]
        _ = 88 := by decide
    have hval := congrArg ZMod.val hS
    rw [ZMod.val_natCast] at hval
    have h88 : (88 : ZMod 125).val = 88 := by decide
    rw [h88] at hval
    exact hval
  · intro hk0
    have hpar : k % 2 ≠ 1 := by omega
    rw [hk0, if_neg hpar] at hrel
    have h61 : (2 : ZMod 125) ^ ((25 * 0 + 56) % 100) = 61 := by decide
    rw [h61] at hrel
    have hS : (S : ZMod 125) = (16 : ZMod 125) := by
      calc
        (S : ZMod 125) = (S : ZMod 125) * (61 * 41) := by
          have : (61 : ZMod 125) * 41 = 1 := by decide
          rw [this, mul_one]
        _ = ((S : ZMod 125) * 61) * 41 := by ring
        _ = 101 * 41 := by rw [hrel]
        _ = 16 := by decide
    have hval := congrArg ZMod.val hS
    rw [ZMod.val_natCast] at hval
    have h16 : (16 : ZMod 125).val = 16 := by decide
    rw [h16] at hval
    exact hval

end OMA.P_mo_393993_R2_H1

theorem OMA.solution : OMA.R_mo_393993_R2.H1 := by
  intro k hk
  have h44 : 4 * (3 + 1) ≤ 5 ^ k := by
    have := OMA.R_mo_393993_R2.forty_four_le_pow_five hk
    omega
  have h8 : 8 ∣ (5 ^ k).factorial / 10 ^ padicValNat 10 (5 ^ k).factorial := by
    simpa using OMA.R_mo_393993_R2.pow_two_dvd_stripped_factorial (n := 5 ^ k) (d := 3) h44
  have h8mod : ((5 ^ k).factorial / 10 ^ padicValNat 10 (5 ^ k).factorial) % 8 = 0 :=
    Nat.mod_eq_zero_of_dvd h8
  obtain ⟨h3, h0⟩ := OMA.P_mo_393993_R2_H1.stripped_mod_125 hk
  constructor
  · intro hk3
    have h125 := h3 hk3
    omega
  · intro hk0
    have h125 := h0 hk0
    omega
