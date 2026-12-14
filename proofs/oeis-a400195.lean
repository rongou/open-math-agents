import OMAStatements.S_oeis_a400195

/-!
The conjecture is due to Omar E. Pol (OEIS A400195).
Original formal proof credit: @agchua.

A maximal 2-dense block contains every divisor in the same tower under
multiplication by two. Count its odd terms and the possible exponents
separately, then commute the constant factor with the finite maximum.
-/

open OMA.S_oeis_a400195

private theorem val_two_pow_mul_odd {d : ℕ} (hd : Odd d) (i : ℕ) :
    padicValNat 2 (2 ^ i * d) = i := by
  have hnd : ¬ 2 ∣ d := Nat.prime_two.coprime_iff_not_dvd.mp (Nat.coprime_two_left.mpr hd)
  have hd0 : d ≠ 0 := by
    intro h
    exact hnd (h ▸ dvd_zero 2)
  rw [padicValNat.mul (pow_ne_zero _ (by decide)) hd0,
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hnd, add_zero]

private theorem card_block {n x y : ℕ} (hn : n ≠ 0) (hD : IsDense n x y) :
    (terms n x y).card = (padicValNat 2 n + 1) * ((terms n x y).filter Odd).card := by
  obtain ⟨_, _, _, _, hleft, hright⟩ := hD
  let s := terms n x y
  let e := padicValNat 2 n
  have hmem (z : ℕ) : z ∈ s ↔ z ∣ n ∧ x ≤ z ∧ z ≤ y := by
    simp [s, terms, Nat.mem_divisors, hn]
  have step (d : ℕ) (h2d : 2 * d ∣ n) : 2 * d ∈ s ↔ d ∈ s := by
    have hd : d ∣ n := (dvd_mul_left d 2).trans h2d
    have hxd (h : d < x) := hleft d (Nat.mem_divisors.mpr ⟨hd, hn⟩) h
    have hyd (h : y < 2 * d) := hright (2 * d) (Nat.mem_divisors.mpr ⟨h2d, hn⟩) h
    simp only [hmem, hd, h2d, true_and]
    omega
  have tower (d i : ℕ) (hi : 2 ^ i * d ∣ n) : 2 ^ i * d ∈ s ↔ d ∈ s := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ' 2, mul_assoc] at hi ⊢
      exact (step _ hi).trans (ih ((dvd_mul_left _ 2).trans hi))
  let f (q : ℕ × ℕ) : ℕ := 2 ^ q.2 * q.1
  let pairs := (s.filter Odd) ×ˢ Finset.range (e + 1)
  have image_eq : s = pairs.image f := by
    ext z
    rw [Finset.mem_image]
    constructor
    · intro hz
      have hzn := ((hmem _).mp hz).1
      have hz0 : z ≠ 0 := fun he => hn (Nat.eq_zero_of_zero_dvd (he ▸ hzn))
      obtain ⟨i, d, hd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hz0
      have hi : i ≤ e := (padicValNat_dvd_iff_le hn).mp ((dvd_mul_right _ _).trans hzn)
      exact ⟨(d, i), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨(tower d i hzn).mp hz, hd⟩,
        Finset.mem_range.mpr (Nat.lt_succ_of_le hi)⟩, rfl⟩
    · rintro ⟨⟨d, i⟩, hq, rfl⟩
      obtain ⟨hd, hi⟩ := Finset.mem_product.mp hq
      obtain ⟨hds, hOdd⟩ := Finset.mem_filter.mp hd
      have hpow : 2 ^ i ∣ n := (padicValNat_dvd_iff_le hn).mpr
        (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
      have hcop := (Nat.coprime_two_left.mpr hOdd).pow_left i
      exact (tower d i (hcop.mul_dvd_of_dvd_of_dvd hpow ((hmem d).mp hds).1)).mpr hds
  have hinj : Set.InjOn f pairs := by
    rintro ⟨d, i⟩ hq ⟨d', j⟩ hq' heq
    have hOdd := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_coe.mp hq)).1).2
    have hOdd' := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_coe.mp hq')).1).2
    change 2 ^ i * d = 2 ^ j * d' at heq
    have hij := congrArg (padicValNat 2) heq
    rw [val_two_pow_mul_odd hOdd, val_two_pow_mul_odd hOdd'] at hij
    subst j
    rw [Nat.eq_of_mul_eq_mul_left (by positivity) heq]
  change s.card = (e + 1) * (s.filter Odd).card
  nth_rewrite 1 [image_eq]
  rw [Finset.card_image_of_injOn hinj]
  simp [pairs, mul_comm]

theorem OMA.solution : type_of% @OMA.S_oeis_a400195.main := by
  intro n hn
  have hn0 : n ≠ 0 := by omega
  let e := padicValNat 2 n
  have hsup : a400194 n = (e + 1) * a n := by
    unfold a400194 a
    rw [Finset.mul_sup₀]
    exact Finset.sup_congr rfl fun _ hq => card_block hn0 (Finset.mem_filter.mp hq).2
  have ha : a001511 n = e + 1 := by
    unfold a001511
    rw [padicValNat.mul (p := 2) (by decide) hn0, padicValNat_self, add_comm]
  rw [hsup, ha, Nat.cast_mul, mul_div_cancel_left₀ _ (by positivity)]
