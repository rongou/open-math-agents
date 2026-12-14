import OMAReductions.R_mo_346585_R1

-- Step mo-346585.R1.H1: hypothesis H1 of reduction mo-346585.R1.
-- Vendors the merged root proof proofs/mo-346585.lean verbatim (OMA.solution -> OMA.root;
-- statement import dropped because OMAReductions.R_mo_346585_R1 already imports it).
-- All credit for the mathematics goes to the original proof author. 
namespace OMA.P_mo_346585

open OMA.S_mo_346585 Finset

lemma key (a b : ℝ) : 2 * H a b = (a + b) - (a - b) ^ 2 / (a + b) := by
  unfold H
  by_cases h : a + b = 0
  · rw [h]; simp
  · field_simp
    ring

lemma Hscale (u v n : ℝ) (hn : n ≠ 0) : H (u / n) (v / n) = H u v / n := by
  unfold H
  by_cases h : u + v = 0
  · have h' : u / n + v / n = 0 := by rw [← add_div, h, zero_div]
    rw [h', h]; simp
  · have h' : u / n + v / n ≠ 0 := by rw [← add_div]; exact div_ne_zero h hn
    rw [← add_div]
    field_simp

lemma bound (n : ℕ) (hn : 1 ≤ n) (x y : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) :
    2 * (H (∑ i, x i) (∑ i, y i) - ∑ i, H (x i) (y i)) ≤
      n - (if Even n then 0 else 1 / (n : ℝ)) := by
  rcases Nat.lt_or_ge n 2 with h1 | h2
  · obtain rfl : n = 1 := by omega
    simp
  have hK : 2 * (H (∑ i, x i) (∑ i, y i) - ∑ i, H (x i) (y i)) =
      (∑ i, (x i - y i) ^ 2 / (x i + y i)) -
        (∑ i, (x i - y i)) ^ 2 / (∑ i, (x i + y i)) := by
    have h1 := key (∑ i, x i) (∑ i, y i)
    have h2 : 2 * ∑ i, H (x i) (y i) =
        ∑ i, ((x i + y i) - (x i - y i) ^ 2 / (x i + y i)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => key _ _)
    have h3 : ∑ i, x i + ∑ i, y i = ∑ i, (x i + y i) := by rw [Finset.sum_add_distrib]
    have h4 : ∑ i, x i - ∑ i, y i = ∑ i, (x i - y i) := by rw [Finset.sum_sub_distrib]
    rw [Finset.sum_sub_distrib] at h2
    rw [h3, h4] at h1
    linarith
  rw [hK]
  have f1 : ∀ i, (x i - y i) ^ 2 / (x i + y i) ≤ |x i - y i| := by
    intro i
    obtain ⟨hx0, hx1⟩ := hx i
    obtain ⟨hy0, hy1⟩ := hy i
    rcases eq_or_lt_of_le (add_nonneg hx0 hy0) with h | h
    · rw [← h, div_zero]; exact abs_nonneg _
    · rw [div_le_iff₀ h]
      have hab : |x i - y i| ≤ x i + y i := abs_le.mpr ⟨by linarith, by linarith⟩
      calc (x i - y i) ^ 2 = |x i - y i| * |x i - y i| := by rw [sq, abs_mul_abs_self]
        _ ≤ |x i - y i| * (x i + y i) := mul_le_mul_of_nonneg_left hab (abs_nonneg _)
  have f2 : ∀ i, x i + y i ≤ 2 - |x i - y i| := by
    intro i
    obtain ⟨hx0, hx1⟩ := hx i
    obtain ⟨hy0, hy1⟩ := hy i
    rcases abs_cases (x i - y i) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
  have f3 : ∀ i, |x i - y i| ≤ 1 := by
    intro i
    obtain ⟨hx0, hx1⟩ := hx i
    obtain ⟨hy0, hy1⟩ := hy i
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have f4 : ∀ i, |x i - y i| ≤ x i + y i := by
    intro i
    obtain ⟨hx0, hx1⟩ := hx i
    obtain ⟨hy0, hy1⟩ := hy i
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  set T := ∑ i, (x i - y i) ^ 2 / (x i + y i) with hTdef
  set G := ∑ i, |x i - y i| with hGdef
  set S := ∑ i, (x i + y i) with hSdef
  set D := ∑ i, (x i - y i) with hDdef
  have hT : T ≤ G := Finset.sum_le_sum (fun i _ => f1 i)
  have hone : ∑ _i : Fin n, (1 : ℝ) = n := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have htwo : ∑ _i : Fin n, (2 : ℝ) = 2 * n := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  have hG : G ≤ n := by
    have := Finset.sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin n))) => f3 i)
    rw [hone] at this
    exact this
  have hS : S ≤ 2 * n - G := by
    have := Finset.sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin n))) => f2 i)
    rw [Finset.sum_sub_distrib, htwo] at this
    exact this
  have hDS : |D| ≤ S :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => f4 i))
  have hS0 : 0 ≤ S := (abs_nonneg _).trans hDS
  have hQ : 0 ≤ D ^ 2 / S := div_nonneg (sq_nonneg _) hS0
  split_ifs with hev
  · linarith
  have hnR : (3 : ℝ) ≤ n := by
    have : 3 ≤ n := by
      rcases Nat.even_or_odd n with h | h
      · exact absurd h hev
      · obtain ⟨j, hj⟩ := h; omega
    exact_mod_cast this
  set E := (n : ℝ) - G with hEdef
  have hE0 : 0 ≤ E := by linarith
  by_cases hE : 1 / (n : ℝ) ≤ E
  · linarith
  push_neg at hE
  -- signs
  let s : Fin n → ℝ := fun i => if y i ≤ x i then 1 else -1
  have hs : ∀ i, x i - y i = s i - s i * (1 - |x i - y i|) := by
    intro i
    simp only [s]
    split_ifs with h
    · rw [abs_of_nonneg (by linarith)]; ring
    · rw [abs_of_neg (by linarith)]; ring
  have hsum_s : ∑ i, s i =
      2 * ((univ.filter (fun i => y i ≤ x i)).card : ℝ) - n := by
    have h' : ∀ i, s i = 2 * (if y i ≤ x i then (1 : ℝ) else 0) - 1 := by
      intro i; simp only [s]; split_ifs <;> norm_num
    rw [Finset.sum_congr rfl (fun i _ => h' i), Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_boole]
    simp
  have habs_s : 1 ≤ |∑ i, s i| := by
    rw [hsum_s]
    set k := (univ.filter (fun i => y i ≤ x i)).card
    have hodd : n % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hev)
    have hz : (2 * (k : ℤ) - n) ≠ 0 := by omega
    have h1 := Int.one_le_abs hz
    have h2 : (1 : ℝ) ≤ |((2 * (k : ℤ) - n : ℤ) : ℝ)| := by exact_mod_cast h1
    push_cast at h2
    exact h2
  have hD : D = ∑ i, s i - ∑ i, s i * (1 - |x i - y i|) := by
    rw [hDdef, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => hs i)
  have he : |∑ i, s i * (1 - |x i - y i|)| ≤ E := by
    have hsabs : ∀ i, |s i| = 1 := by intro i; simp only [s]; split_ifs <;> norm_num
    calc |∑ i, s i * (1 - |x i - y i|)| ≤ ∑ i, |s i * (1 - |x i - y i|)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, (1 - |x i - y i|) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [abs_mul, hsabs, one_mul, abs_of_nonneg (by linarith [f3 i])]
      _ = E := by rw [Finset.sum_sub_distrib, hone]
  have hDabs : 1 - E ≤ |D| := by
    rw [hD]
    have := abs_sub_abs_le_abs_sub (∑ i, s i) (∑ i, s i * (1 - |x i - y i|))
    linarith
  have hnpos : (0 : ℝ) < n := by linarith
  have hw : 1 / (n : ℝ) ≤ 1 / 3 := by
    rw [div_le_div_iff₀ hnpos (by norm_num)]; linarith
  have hw0 : 0 < 1 / (n : ℝ) := by positivity
  have hwn : 1 / (n : ℝ) * n = 1 := by field_simp
  have h1E : 0 < 1 - E := by linarith
  have hSpos : 0 < S := by linarith
  have hD2 : (1 - E) ^ 2 ≤ D ^ 2 := by
    rw [← sq_abs D]
    exact pow_le_pow_left₀ h1E.le hDabs 2
  have hSE : S ≤ n + E := by linarith
  have hnE : 0 < (n : ℝ) + E := by linarith
  have hQ2 : (1 - E) ^ 2 / (n + E) ≤ D ^ 2 / S := by
    rw [div_le_div_iff₀ hnE hSpos]
    nlinarith [mul_le_mul_of_nonneg_left hSE (sq_nonneg (1 - E)),
      mul_le_mul_of_nonneg_right hD2 hnE.le]
  have hfin : 1 / (n : ℝ) - E ≤ (1 - E) ^ 2 / (n + E) := by
    rw [le_div_iff₀ hnE]
    nlinarith [mul_nonneg hE0 hE0, mul_nonneg hE0 hw0.le]
  linarith

theorem upper (n : ℕ) (hn : 1 ≤ n) (x y : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) :
    H (A x) (A y) - A (fun i => H (x i) (y i)) ≤
      (if Even n then 1 / 2 else 1 / 2 - 1 / (2 * (n : ℝ) ^ 2)) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hb := bound n hn x y hx hy
  have hL : H (A x) (A y) - A (fun i => H (x i) (y i)) =
      (H (∑ i, x i) (∑ i, y i) - ∑ i, H (x i) (y i)) / n := by
    simp only [A]; rw [Hscale _ _ _ hnpos.ne', sub_div]
  rw [hL, div_le_iff₀ hnpos]
  split_ifs with he
  · rw [if_pos he] at hb; linarith
  · rw [if_neg he] at hb
    have h' : (1 / 2 - 1 / (2 * (n : ℝ) ^ 2)) * n = (n - 1 / n) / 2 := by
      field_simp
    rw [h']; linarith

theorem attain (n : ℕ) (hn : 1 ≤ n) : ∃ x y : Fin n → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
    (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧
    (if Even n then 1 / 2 else 1 / 2 - 1 / (2 * (n : ℝ) ^ 2)) =
      H (A x) (A y) - A (fun i => H (x i) (y i)) := by
  refine ⟨fun i => if (i : ℕ) < n / 2 then 1 else 0,
    fun i => 1 - (if (i : ℕ) < n / 2 then 1 else 0), ?_, ?_, ?_⟩
  · intro i; dsimp only; split_ifs <;> norm_num
  · intro i; dsimp only; split_ifs <;> norm_num
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hu : ∑ i : Fin n, (if (i : ℕ) < n / 2 then (1 : ℝ) else 0) = ((n / 2 : ℕ) : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => if i < n / 2 then (1 : ℝ) else 0) n]
    have gen : ∀ k j : ℕ, ∑ i ∈ Finset.range (k + j), (if i < k then (1 : ℝ) else 0) = k := by
      intro k j
      rw [Finset.sum_range_add]
      have h1 : ∑ i ∈ Finset.range k, (if i < k then (1 : ℝ) else 0) = k := by
        rw [Finset.sum_congr rfl (fun i hi => if_pos (Finset.mem_range.mp hi))]; simp
      have h2 : ∑ i ∈ Finset.range j, (if k + i < k then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero (fun i _ => if_neg (by omega))
      rw [h1, h2, add_zero]
    have := gen (n / 2) (n - n / 2)
    rw [show n / 2 + (n - n / 2) = n by omega] at this
    exact this
  have hv : ∑ i : Fin n, (1 - (if (i : ℕ) < n / 2 then (1 : ℝ) else 0)) =
      (n : ℝ) - ((n / 2 : ℕ) : ℝ) := by
    rw [Finset.sum_sub_distrib, hu]; simp
  have hh : ∀ i : Fin n, H (if (i : ℕ) < n / 2 then (1 : ℝ) else 0)
      (1 - (if (i : ℕ) < n / 2 then (1 : ℝ) else 0)) = 0 := by
    intro i; unfold H; split_ifs <;> simp
  simp only [A, hu, hv, hh, Finset.sum_const_zero, zero_div, sub_zero]
  unfold H
  have hk : ((n / 2 : ℕ) : ℝ) / n + ((n : ℝ) - ((n / 2 : ℕ) : ℝ)) / n = 1 := by
    field_simp; ring
  rw [hk, div_one]
  split_ifs with he
  · obtain ⟨m, hm⟩ := he
    have hk' : n / 2 = m := by omega
    have hm0 : (m : ℝ) ≠ 0 := by
      have : 1 ≤ m := by omega
      positivity
    have hn' : (n : ℝ) = 2 * m := by rw [hm]; push_cast; ring
    rw [hk', hn']
    field_simp
    ring
  · have hodd : n % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp he)
    obtain ⟨m, hm⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
    have hk' : n / 2 = m := by omega
    have hn' : (n : ℝ) = 2 * m + 1 := by rw [hm]; push_cast; ring
    rw [hk', hn']
    have : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    ring

end OMA.P_mo_346585

theorem OMA.root : type_of% @OMA.S_mo_346585.main := by
  intro n hn
  refine ⟨?_, ?_⟩
  · obtain ⟨x, y, hx, hy, h⟩ := OMA.P_mo_346585.attain n hn
    exact ⟨x, y, hx, hy, h⟩
  · rintro t ⟨x, y, hx, hy, rfl⟩
    exact OMA.P_mo_346585.upper n hn x y hx hy

/-- Step H1: derived directly from the proved root statement `OMA.root`. -/
theorem OMA.solution : OMA.R_mo_346585_R1.H1 :=
  fun n hn => (OMA.root n hn).1
