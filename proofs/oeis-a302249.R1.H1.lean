import OMAReductions.R_oeis_a302249_R1

open OMA.S_oeis_a302249

private def primList : List (ℕ × ℕ) :=
  [(1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (1, 12), (1, 13), (1, 14), (2, 1), (2, 3), (2, 5), (2, 7), (2, 9), (2, 11), (2, 13), (3, 1), (3, 2), (3, 4), (3, 5), (3, 7), (3, 8), (3, 10), (3, 11), (3, 13), (4, 1), (4, 3), (4, 5), (4, 7), (4, 9), (4, 11), (4, 13), (5, 1), (5, 2), (5, 3), (5, 4), (5, 6), (5, 7), (5, 8), (5, 9), (5, 11), (5, 12), (5, 13), (6, 1), (6, 5), (6, 7), (6, 11), (7, 1), (7, 2), (7, 3), (7, 4), (7, 5), (7, 6), (7, 8), (7, 9), (7, 10), (7, 11), (7, 12), (8, 1), (8, 3), (8, 5), (8, 7), (8, 9), (8, 11), (9, 1), (9, 2), (9, 4), (9, 5), (9, 7), (9, 8), (9, 10), (10, 1), (10, 3), (10, 7), (10, 9), (11, 1), (11, 2), (11, 3), (11, 4), (11, 5), (11, 6), (11, 7), (11, 8), (12, 1), (12, 5), (12, 7), (13, 1), (13, 2), (13, 3), (13, 4), (13, 5), (14, 1)]

private def primPairs : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 14 ×ˢ Finset.range 15).filter
    (fun p => Nat.gcd p.1 p.2 = 1 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ 200)

private def numDivAux (n : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | d + 1, acc => numDivAux n d (if (d + 1) ∣ n then acc + 1 else acc)

private def numDiv (n : ℕ) : ℕ := numDivAux n n 0

private def gdivFast (n : ℕ) : ℕ :=
  primList.foldl (fun acc p =>
    let m := p.1 ^ 2 + p.2 ^ 2
    if m ∣ n then acc + numDiv (n / m) else acc) 0

private def gdivTable : List ℕ :=
  [0, 1, 3, 2, 5, 4, 6, 2, 7, 3, 12, 2, 10, 4, 6, 8, 9, 4, 9, 2, 20, 4, 6, 2, 14, 9, 12, 4, 10, 4, 24, 2, 11, 4, 12, 8, 15, 4, 6, 8, 28, 4, 12, 2, 10, 12, 6, 2, 18, 3, 27, 8, 20, 4, 12, 8, 14, 4, 12, 2, 40, 4, 6, 6, 13, 16, 12, 2, 20, 4, 24, 2, 21, 4, 12, 18, 10, 4, 24, 2, 36, 5, 12, 2, 20, 16, 6, 8, 14, 4, 36, 8, 10, 4, 6, 8, 22, 4, 9, 6, 45, 4, 24, 2, 28, 16, 12, 2, 20, 4, 24, 8, 18, 4, 12, 8, 20, 12, 6, 8, 56, 3, 12, 8, 10, 16, 18, 2, 15, 4, 48, 2, 20, 4, 6, 16, 28, 4, 12, 2, 40, 4, 6, 8, 27, 16, 12, 6, 20, 4, 54, 2, 14, 12, 12, 8, 40, 4, 6, 8, 44, 4, 15, 2, 20, 16, 6, 2, 28, 9, 48, 6, 10, 4, 24, 18, 18, 4, 12, 2, 60, 4, 24, 8, 14, 16, 12, 8, 10, 8, 24, 2, 26, 4, 12, 32, 15, 4, 18, 2, 63]

private def gdivVal (n : ℕ) : ℕ := gdivTable.getD n 0

private lemma numDivAux_eq (n k acc : ℕ) :
    numDivAux n k acc = acc + ((Finset.Icc 1 k).filter (· ∣ n)).card := by
  induction k generalizing acc with
  | zero => simp [numDivAux]
  | succ k ih =>
    rw [numDivAux, ih]
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.filter_insert]
    have hnotmem : k + 1 ∉ (Finset.Icc 1 k).filter (· ∣ n) := by
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    split_ifs with hd
    · rw [Finset.card_insert_of_notMem hnotmem]; omega
    · rfl

private lemma numDiv_eq_card_divisors (n : ℕ) (hn : 0 < n) :
    numDiv n = n.divisors.card := by
  rw [numDiv, numDivAux_eq, zero_add]
  apply congrArg Finset.card
  ext d
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨_, _⟩, hd⟩
    exact ⟨hd, by omega⟩
  · rintro ⟨hd, _⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn, Nat.le_of_dvd hn hd⟩, hd⟩

private lemma foldl_add_eq_sum {α : Type*} (l : List α) (f : α → ℕ) (acc : ℕ) :
    l.foldl (fun a x => a + f x) acc = acc + (l.map f).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    omega

private lemma primPairs_eq_toFinset : primPairs = primList.toFinset := by
  decide +kernel

private lemma primList_nodup : primList.Nodup := by
  decide +kernel

private lemma gdivFast_eq_finset_sum (n : ℕ) (hn : 1 ≤ n) :
    gdivFast n = (primPairs.filter (fun p => (p.1 ^ 2 + p.2 ^ 2) ∣ n)).sum
      (fun p => (n / (p.1 ^ 2 + p.2 ^ 2)).divisors.card) := by
  unfold gdivFast
  have hfold : primList.foldl (fun acc p =>
      let m := p.1 ^ 2 + p.2 ^ 2
      if m ∣ n then acc + numDiv (n / m) else acc) 0 =
      primList.foldl (fun acc p => acc +
        if (p.1 ^ 2 + p.2 ^ 2) ∣ n then numDiv (n / (p.1 ^ 2 + p.2 ^ 2)) else 0) 0 := by
    congr 1
    funext acc p
    dsimp only
    split_ifs <;> omega
  rw [hfold, foldl_add_eq_sum, zero_add]
  rw [primPairs_eq_toFinset, Finset.sum_filter,
    List.sum_toFinset _ primList_nodup]
  congr 1
  apply List.map_congr_left
  intro p hp
  split_ifs with hd
  · have hmpos : 0 < p.1 ^ 2 + p.2 ^ 2 := by
      have hmem : p ∈ primPairs := by rw [primPairs_eq_toFinset]; exact List.mem_toFinset.mpr hp
      simp only [primPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hmem
      nlinarith
    have hle : p.1 ^ 2 + p.2 ^ 2 ≤ n := Nat.le_of_dvd (by omega) hd
    exact numDiv_eq_card_divisors (n / (p.1 ^ 2 + p.2 ^ 2)) (Nat.div_pos hle hmpos)
  · rfl

private lemma gdiv_eq_fast (n : ℕ) (hn : 1 ≤ n) (hn200 : n ≤ 200) : gdiv n = gdivFast n := by
  rw [gdivFast_eq_finset_sum n hn]
  unfold gdiv
  rw [← Finset.card_sigma]
  refine Finset.card_bij
    (fun p _ => (⟨(p.1 / Nat.gcd p.1 p.2, p.2 / Nat.gcd p.1 p.2), Nat.gcd p.1 p.2⟩ :
      Sigma (fun _ : ℕ × ℕ => ℕ))) ?_ ?_ ?_
  · intro ⟨x, y⟩ hxy
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hxy
    obtain ⟨⟨⟨hx1, hxn⟩, hyn⟩, hd1, hd2⟩ := hxy
    set g := Nat.gcd x y
    have hgpos : 0 < g := Nat.gcd_pos_of_pos_left y (by omega)
    have hgx : g * (x / g) = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)
    have hgy : g * (y / g) = y := Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)
    have hcop : Nat.gcd (x / g) (y / g) = 1 := Nat.coprime_div_gcd_div_gcd hgpos
    have hdgcd : x ^ 2 + y ^ 2 ∣ n * g := by
      rw [← Nat.gcd_mul_left]
      exact Nat.dvd_gcd hd1 hd2
    have hsq : x ^ 2 + y ^ 2 = g * (g * ((x / g) ^ 2 + (y / g) ^ 2)) := by
      have h1 : x ^ 2 = g * (g * (x / g) ^ 2) := by
        calc x ^ 2 = (g * (x / g)) ^ 2 := by rw [hgx]
          _ = g * (g * (x / g) ^ 2) := by ring
      have h2 : y ^ 2 = g * (g * (y / g) ^ 2) := by
        calc y ^ 2 = (g * (y / g)) ^ 2 := by rw [hgy]
          _ = g * (g * (y / g) ^ 2) := by ring
      rw [h1, h2]
      ring
    have hgm : g * ((x / g) ^ 2 + (y / g) ^ 2) ∣ n := by
      rw [hsq, mul_comm n g] at hdgcd
      exact (Nat.mul_dvd_mul_iff_left hgpos).mp hdgcd
    have hm_dvd : (x / g) ^ 2 + (y / g) ^ 2 ∣ n := dvd_of_mul_left_dvd hgm
    have hm_le : (x / g) ^ 2 + (y / g) ^ 2 ≤ n := Nat.le_of_dvd (by omega) hm_dvd
    have hu1 : 1 ≤ x / g := by
      rcases Nat.eq_zero_or_pos (x / g) with h0 | hpos
      · rw [h0, mul_zero] at hgx; omega
      · exact hpos
    have hu14 : x / g ≤ 14 := by nlinarith
    have hv14 : y / g < 15 := by nlinarith
    have hmpos : 0 < (x / g) ^ 2 + (y / g) ^ 2 := by nlinarith
    have hdiv_ne : n / ((x / g) ^ 2 + (y / g) ^ 2) ≠ 0 :=
      Nat.ne_of_gt (Nat.div_pos hm_le hmpos)
    have hg_dvd : g ∣ n / ((x / g) ^ 2 + (y / g) ^ 2) := by
      rcases hgm with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have hk' : n = ((x / g) ^ 2 + (y / g) ^ 2) * (g * k) := by linarith
      rw [hk', Nat.mul_div_cancel_left _ hmpos]
    simp only [Finset.mem_sigma, Finset.mem_filter, primPairs, Finset.mem_product, Finset.mem_Icc,
      Finset.mem_range, Nat.mem_divisors]
    exact ⟨⟨⟨⟨⟨hu1, hu14⟩, hv14⟩, hcop, by omega⟩, hm_dvd⟩, hg_dvd, hdiv_ne⟩
  · intro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ heq
    simp only [Sigma.mk.inj_iff, Prod.mk.injEq, heq_eq_eq] at heq
    obtain ⟨⟨hu, hv⟩, hg⟩ := heq
    have hx₁ : Nat.gcd x₁ y₁ * (x₁ / Nat.gcd x₁ y₁) = x₁ :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_left x₁ y₁)
    have hy₁ : Nat.gcd x₁ y₁ * (y₁ / Nat.gcd x₁ y₁) = y₁ :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_right x₁ y₁)
    have hx₂ : Nat.gcd x₂ y₂ * (x₂ / Nat.gcd x₂ y₂) = x₂ :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_left x₂ y₂)
    have hy₂ : Nat.gcd x₂ y₂ * (y₂ / Nat.gcd x₂ y₂) = y₂ :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_right x₂ y₂)
    exact Prod.ext (by rw [← hx₁, ← hx₂, hu, hg]) (by rw [← hy₁, ← hy₂, hv, hg])
  · intro ⟨⟨u, v⟩, g⟩ hmem
    simp only [Finset.mem_sigma, Finset.mem_filter, primPairs, Finset.mem_product, Finset.mem_Icc,
      Finset.mem_range, Nat.mem_divisors] at hmem
    obtain ⟨⟨⟨⟨⟨hu1, _⟩, _⟩, hcop, _⟩, hm_dvd⟩, hg_dvd, hdiv_ne⟩ := hmem
    have hgpos : 0 < g := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact hdiv_ne (zero_dvd_iff.mp hg_dvd))
    have hgm : g * (u ^ 2 + v ^ 2) ∣ n := by
      rcases hg_dvd with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have hm_eq : (u ^ 2 + v ^ 2) * (n / (u ^ 2 + v ^ 2)) = n := Nat.mul_div_cancel' hm_dvd
      rw [← hm_eq, hk]
      ring
    have hgm_le : g * (u ^ 2 + v ^ 2) ≤ n := Nat.le_of_dvd (by omega) hgm
    have hgu_le : g * u ≤ n := by nlinarith
    have hgv_le : g * v ≤ n := by nlinarith
    have hsq : (g * u) ^ 2 + (g * v) ^ 2 = g * (g * (u ^ 2 + v ^ 2)) := by ring
    have hd_gn : (g * u) ^ 2 + (g * v) ^ 2 ∣ g * n := by
      rw [hsq]
      exact mul_dvd_mul_left g hgm
    have hd1 : (g * u) ^ 2 + (g * v) ^ 2 ∣ n * (g * u) := dvd_trans hd_gn ⟨u, by ring⟩
    have hd2 : (g * u) ^ 2 + (g * v) ^ 2 ∣ n * (g * v) := dvd_trans hd_gn ⟨v, by ring⟩
    have hgcd_xy : Nat.gcd (g * u) (g * v) = g := by
      rw [Nat.gcd_mul_left, hcop, mul_one]
    refine ⟨(g * u, g * v), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
      exact ⟨⟨⟨by nlinarith, hgu_le⟩, by omega⟩, hd1, hd2⟩
    · simp only [hgcd_xy, Nat.mul_div_cancel_left _ hgpos]

set_option maxHeartbeats 4000000 in
private lemma gdivFast_eq_val_all :
    ∀ i : Fin 200, gdivFast (i.1 + 1) = gdivVal (i.1 + 1) := by
  decide +kernel

private lemma gdiv_eq_val (n : ℕ) (hn : 1 ≤ n) (hn200 : n ≤ 200) : gdiv n = gdivVal n := by
  rw [gdiv_eq_fast n hn hn200]
  have h := gdivFast_eq_val_all ⟨n - 1, by omega⟩
  simpa [Nat.sub_add_cancel hn] using h

private def isRecFast (m : ℕ) : Bool :=
  0 < m && (List.range m).all fun k => k == 0 || gdivVal k < gdivVal m

private lemma isRec_iff_fast (m : ℕ) (hm : m ≤ 200) : IsRec m ↔ isRecFast m = true := by
  unfold IsRec isRecFast
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨hm0, hlt⟩
    refine ⟨hm0, fun k hk => ?_⟩
    by_cases hk0 : k = 0
    · exact Or.inl hk0
    · right
      rw [← gdiv_eq_val k (by omega) (by omega), ← gdiv_eq_val m (by omega) hm]
      exact hlt k (by omega) hk
  · rintro ⟨hm0, hall⟩
    refine ⟨hm0, fun k hk0 hkm => ?_⟩
    rcases hall k hkm with rfl | hlt
    · omega
    · rw [gdiv_eq_val k (by omega) (by omega), gdiv_eq_val m (by omega) hm]
      exact hlt

private lemma isRecFast_200 : isRecFast 200 = true := by
  decide +kernel

private lemma count_isRecFast_200 :
    ((Finset.range 200).filter (fun m => isRecFast m = true)).card = 13 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a302249_R1.H1 := by
  classical
  change gdiv (Nat.nth IsRec 13) = 63
  have hrec200 : IsRec 200 := (isRec_iff_fast 200 (le_refl 200)).mpr isRecFast_200
  have hcount : Nat.count IsRec 200 = 13 := by
    rw [Nat.count_eq_card_filter_range]
    have hfilt : (Finset.range 200).filter IsRec =
        (Finset.range 200).filter (fun m => isRecFast m = true) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hm, hr⟩
        exact ⟨hm, (isRec_iff_fast m (by omega)).mp hr⟩
      · rintro ⟨hm, hr⟩
        exact ⟨hm, (isRec_iff_fast m (by omega)).mpr hr⟩
    rw [hfilt]
    exact count_isRecFast_200
  have hnth : Nat.nth IsRec 13 = 200 := by
    rw [← hcount]
    exact Nat.nth_count hrec200
  rw [hnth, gdiv_eq_val 200 (by omega) (by omega)]
  decide
