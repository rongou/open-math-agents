import OMAStatements.S_oeis_a345211

namespace OMA.S_oeis_a345211

theorem tau_two_mul {d : ℕ} (hd : Odd d) :
    (Nat.divisors (2 * d)).card = 2 * (Nat.divisors d).card := by
  rw [Nat.Coprime.card_divisors_mul (Nat.coprime_two_left.mpr hd)]
  rfl

theorem tau_four_mul {d : ℕ} (hd : Odd d) :
    (Nat.divisors (4 * d)).card = 3 * (Nat.divisors d).card := by
  have h : Nat.Coprime 4 d := by
    have := Nat.Coprime.pow_left 2 (Nat.coprime_two_left.mpr hd)
    simpa using this
  rw [Nat.Coprime.card_divisors_mul h]
  rfl

theorem refac_two_mul {d : ℕ} (hd : Odd d) : Refac (2 * d) ↔ Refac d := by
  unfold Refac
  rw [tau_two_mul hd]
  exact Nat.mul_dvd_mul_iff_left (by norm_num)

theorem refac_four_mul {d : ℕ} (hd : Odd d) (h : Refac (4 * d)) : 3 ∣ d := by
  unfold Refac at h
  rw [tau_four_mul hd] at h
  have h3 : 3 ∣ 4 * d := Dvd.dvd.trans (Dvd.intro _ rfl) h
  exact Nat.Coprime.dvd_of_dvd_mul_left (by norm_num : Nat.Coprime 3 4) h3

theorem exists_four (n : ℕ) (hn : 0 < n) :
    (∃ x ∈ Nat.divisors n, 4 ∣ x ∧ Refac x) ↔ (8 ∣ n ∨ 12 ∣ n) := by
  constructor
  · rintro ⟨x, hx, h4, hr⟩
    have hxn : x ∣ n := (Nat.mem_divisors.mp hx).1
    by_cases h8 : 8 ∣ x
    · exact Or.inl (h8.trans hxn)
    · obtain ⟨o, rfl⟩ := h4
      have ho : Odd o := by
        rw [Nat.odd_iff]
        omega
      have h3 := refac_four_mul ho hr
      right
      exact (show 12 ∣ 4 * o by omega).trans hxn
  · rintro (h | h)
    · exact ⟨8, Nat.mem_divisors.mpr ⟨h, by omega⟩, by norm_num, by decide⟩
    · exact ⟨12, Nat.mem_divisors.mpr ⟨h, by omega⟩, by norm_num, by decide⟩

theorem card_even (n : ℕ) (he : 2 ∣ n) :
    (evenRef n).card =
      (oddRef n).card + ((Nat.divisors n).filter (fun x => 4 ∣ x ∧ Refac x)).card := by
  rw [← Finset.card_filter_add_card_filter_not (fun x => 4 ∣ x) (s := evenRef n)]
  have h1 : (evenRef n).filter (fun x => 4 ∣ x) =
      (Nat.divisors n).filter (fun x => 4 ∣ x ∧ Refac x) := by
    ext x
    simp only [evenRef, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hx, -, hr⟩, h4⟩
      exact ⟨hx, h4, hr⟩
    · rintro ⟨hx, h4, hr⟩
      exact ⟨⟨hx, even_iff_two_dvd.mpr ((by norm_num : 2 ∣ 4).trans h4), hr⟩, h4⟩
  have h2 : ((evenRef n).filter (fun x => ¬ 4 ∣ x)).card = (oddRef n).card := by
    apply Finset.card_nbij' (fun x => x / 2) (fun d => 2 * d)
    · intro x hx
      simp only [Finset.mem_coe, evenRef, oddRef, Finset.mem_filter, Nat.mem_divisors] at hx ⊢
      obtain ⟨⟨⟨hxn, hn0⟩, hev, hr⟩, h4⟩ := hx
      have hx2 : x % 2 = 0 := Nat.even_iff.mp hev
      have hodd : Odd (x / 2) := by
        rw [Nat.odd_iff]
        omega
      have hxe : x = 2 * (x / 2) := by omega
      refine ⟨⟨(Nat.div_dvd_of_dvd (Nat.dvd_of_mod_eq_zero hx2)).trans hxn, hn0⟩, hodd, ?_⟩
      rw [← refac_two_mul hodd, ← hxe]
      exact hr
    · intro d hd
      simp only [Finset.mem_coe, evenRef, oddRef, Finset.mem_filter, Nat.mem_divisors] at hd ⊢
      obtain ⟨⟨hdn, hn0⟩, hodd, hr⟩ := hd
      have hd2 : d % 2 = 1 := Nat.odd_iff.mp hodd
      refine ⟨⟨⟨Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.coprime_two_left.mpr hodd) he hdn, hn0⟩,
        even_two_mul d, (refac_two_mul hodd).mpr hr⟩, ?_⟩
      omega
    · intro x hx
      simp only [Finset.mem_coe, evenRef, Finset.mem_filter] at hx
      have hx2 : x % 2 = 0 := Nat.even_iff.mp hx.1.2.1
      show 2 * (x / 2) = x
      omega
    · intro d hd
      show 2 * d / 2 = d
      omega
  rw [h1, h2, add_comm]

/-- For an even input, the paired divisors leave only the refactorable multiples of four. -/
theorem charact (n : ℕ) : InA345211 n ↔ 0 < n ∧ 2 ∣ n ∧ ¬ 8 ∣ n ∧ ¬ 12 ∣ n := by
  by_cases hn : 0 < n
  · by_cases he : 2 ∣ n
    · simp only [InA345211, hn, he, true_and]
      let extra := (Nat.divisors n).filter (fun x => 4 ∣ x ∧ Refac x)
      have hE : extra.Nonempty ↔ 8 ∣ n ∨ 12 ∣ n := by
        rw [Finset.filter_nonempty_iff, exists_four n hn]
      rw [card_even n he]
      change (oddRef n).card = (oddRef n).card + extra.card ↔ _
      have hc : (oddRef n).card = (oddRef n).card + extra.card ↔ extra.card = 0 := by omega
      rw [hc, Finset.card_eq_zero, ← Finset.not_nonempty_iff_eq_empty, hE, not_or]
    · have h1 : 1 ∈ oddRef n := by
        exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd n, hn.ne'⟩, odd_one, by decide⟩
      have h0 : evenRef n = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        simp only [evenRef, Finset.mem_filter, Nat.mem_divisors] at hx
        exact he ((even_iff_two_dvd.mp hx.2.1).trans hx.1.1)
      have hp := (Finset.card_pos.mpr ⟨1, h1⟩).ne'
      simp [InA345211, he, h0, hp]
  · simp [InA345211, hn]

/-- Reduce each base before exponentiation and work throughout in `ZMod 105`. -/
private def residue (k : ℕ) : ℕ := ((12 : ZMod 105) ^ k + 20 ^ k + 28 ^ k).val

private theorem inA_residue (k : ℕ) : InA157932 k ↔ (residue k).Prime := by
  unfold InA157932 residue
  rw [← ZMod.val_natCast]
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, pow_mul]
  rw [show (3 : ZMod 105) ^ 35 = 12 by decide +kernel,
    show (5 : ZMod 105) ^ 21 = 20 by decide +kernel,
    show (7 : ZMod 105) ^ 15 = 28 by decide +kernel]

private theorem positive_pow_period (a : ZMod 105) (ha : a ^ 13 = a) (k : ℕ) :
    a ^ (k + 1) = a ^ (k % 12 + 1) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases h : k < 12
    · rw [Nat.mod_eq_of_lt h]
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 12 := ⟨k - 12, by omega⟩
      rw [show j + 12 + 1 = j + 13 by omega, pow_add, ha, ← pow_succ, ih j (by omega),
        show (j + 12) % 12 = j % 12 by omega]

private theorem residue_period (k : ℕ) : residue (k + 1) = residue (k % 12 + 1) := by
  unfold residue
  rw [positive_pow_period 12 (by decide +kernel) k, positive_pow_period 20 (by decide +kernel) k,
    positive_pow_period 28 (by decide +kernel) k]

private theorem residue_table : ∀ t : Fin 12, (residue (t.val + 1)).Prime ↔
    (t.val + 1) % 12 = 0 ∨ (t.val + 1) % 12 = 4 ∨ (t.val + 1) % 12 = 6 ∨ (t.val + 1) % 12 = 8 := by
  decide +kernel

theorem A157932_iff (k : ℕ) :
    InA157932 k ↔ (k % 12 = 0 ∨ k % 12 = 4 ∨ k % 12 = 6 ∨ k % 12 = 8) := by
  cases k with
  | zero => norm_num [InA157932]
  | succ j =>
    rw [inA_residue, residue_period]
    simpa only [show (j % 12 + 1) % 12 = j.succ % 12 by omega] using
      residue_table ⟨j % 12, Nat.mod_lt _ (by decide)⟩

/-- The conjecture of A345211: every term is even, and for m >= 1, 2m is a term iff m is not in
A157932. -/
theorem conjecture :
    (∀ n, InA345211 n → Even n) ∧ (∀ m, 0 < m → (InA345211 (2 * m) ↔ ¬ InA157932 m)) := by
  refine ⟨fun n hn => even_iff_two_dvd.mpr ((charact n).mp hn).2.1, fun m hm => ?_⟩
  rw [charact, A157932_iff]
  omega

end OMA.S_oeis_a345211

theorem OMA.solution : type_of% @OMA.S_oeis_a345211.main :=
  OMA.S_oeis_a345211.conjecture
