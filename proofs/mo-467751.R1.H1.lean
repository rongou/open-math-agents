import OMAReductions.R_mo_467751_R1

-- Credit: @bigdegenenergy

open scoped Pointwise
open OMA.S_mo_467751 (solutions)

-- Each divisor or its paired divisor is at most the square root.
private theorem divisor_bound (n : ℕ) : n.divisors.card ≤ 2 * n.sqrt := by
  let small := Finset.Icc 1 n.sqrt
  have cover : n.divisors ⊆ small ∪ small.image (fun b => n / b) := by
    intro a ha
    obtain ⟨⟨b, hab⟩, hn⟩ := Nat.mem_divisors.mp ha
    have ha0 : a ≠ 0 := by
      intro h
      exact hn (by simpa [h] using hab)
    have hb0 : b ≠ 0 := by
      intro h
      exact hn (by simpa [h] using hab)
    rcases Nat.le_sqrt_of_eq_mul hab with h | h
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero ha0, h⟩)
    · apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨b, Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hb0, h⟩,
        by rw [hab, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hb0)]⟩
  have hsmall : small.card = n.sqrt := by simp [small, Nat.card_Icc]
  calc
    n.divisors.card ≤ (small ∪ small.image (fun b => n / b)).card := Finset.card_le_card cover
    _ ≤ small.card + (small.image (fun b => n / b)).card := Finset.card_union_le _ _
    _ ≤ small.card + small.card := Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * n.sqrt := by rw [hsmall, two_mul]

private theorem bound {c d t : ℕ} (ht : c.divisors.card = t)
    (h : d = (c * d).divisors.card) : d ≤ (2 * t) ^ 2 := by
  have hprod : (c * d).divisors.card ≤ c.divisors.card * d.divisors.card := by
    rw [Nat.divisors_mul]
    exact Finset.card_mul_le
  have hd : d ≤ (2 * t) * d.sqrt := calc
    d = (c * d).divisors.card := h
    _ ≤ c.divisors.card * d.divisors.card := hprod
    _ ≤ t * (2 * d.sqrt) := by
      rw [ht]
      exact Nat.mul_le_mul_left _ (divisor_bound d)
    _ = (2 * t) * d.sqrt := by ac_rfl
  have hs : d.sqrt ≤ 2 * t := by
    by_contra! hh
    have hpos : 0 < d.sqrt := (Nat.zero_le _).trans_lt hh
    exact (not_lt_of_ge ((Nat.sqrt_le d).trans hd)) (mul_lt_mul_of_pos_right hh hpos)
  simpa only [pow_two] using hd.trans (Nat.mul_le_mul_left (2 * t) hs)

-- Count divisors by multiplying one plus each distinct prime's multiplicity.
private def countFrom (l : List ℕ) : ℕ :=
  (l.dedup.map (fun p => l.count p + 1)).prod

private theorem count_eq {n : ℕ} (hn : n ≠ 0) {l : List ℕ}
    (hl : n.primeFactorsList.Perm l) : n.divisors.card = countFrom l := by
  have hset : n.primeFactorsList.toFinset = l.dedup.toFinset := by
    ext p
    simpa only [List.mem_toFinset, List.mem_dedup] using hl.mem_iff
  rw [countFrom, Nat.card_divisors hn, ← Nat.toFinset_factors, hset,
    List.prod_toFinset _ (List.nodup_dedup _)]
  congr 1
  apply List.map_congr_left
  intro p _
  rw [← Nat.primeFactorsList_count_eq, hl.count_eq p]

private def scan (c t : ℕ) (l : List ℕ) : List ℕ :=
  ((List.range ((2 * t) ^ 2 + 1)).filter (fun d =>
    decide (0 < d ∧ d = countFrom (l ++ d.primeFactorsList)))).map (fun d => c * d)

private theorem scan_correct {c : ℕ} (hc : 0 < c) :
    solutions c = ((scan c (countFrom c.primeFactorsList) c.primeFactorsList).toFinset : Set ℕ) := by
  have hcard {d : ℕ} (hd : 0 < d) :
      (c * d).divisors.card = countFrom (c.primeFactorsList ++ d.primeFactorsList) :=
    count_eq (Nat.mul_pos hc hd).ne' (Nat.perm_primeFactorsList_mul hc.ne' hd.ne')
  ext n
  change (0 < n ∧ n = c * n.divisors.card) ↔ _
  simp only [scan, Finset.mem_coe, List.mem_toFinset, List.mem_map, List.mem_filter,
    List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨hn, he⟩
    let d := n.divisors.card
    have he' : n = c * d := he
    have hd : 0 < d := by
      by_contra! h
      have hd0 : d = 0 := by omega
      simp [hd0] at he'
      omega
    have h : d = (c * d).divisors.card := congrArg (fun m : ℕ => m.divisors.card) he'
    have hb := bound (count_eq hc.ne' (List.Perm.refl _)) h
    exact ⟨d, ⟨Nat.lt_succ_of_le hb, hd, h.trans (hcard hd)⟩, he'.symm⟩
  · rintro ⟨d, ⟨_, hd, he⟩, rfl⟩
    exact ⟨Nat.mul_pos hc hd, congrArg (c * ·) (he.trans (hcard hd).symm)⟩

private theorem certify {c : ℕ} {s : List ℕ} (hc : 0 < c)
    (hs : scan c (countFrom c.primeFactorsList) c.primeFactorsList = s) :
    solutions c = (s.toFinset : Set ℕ) := by
  rw [← hs, scan_correct hc]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_mo_467751_R1.H1 := by
  have h18 := certify (c := 18) (s := []) (by decide) (by decide +kernel)
  have h4 := certify (c := 4) (s := [36]) (by decide) (by decide +kernel)
  have h1 := certify (c := 1) (s := [1, 2]) (by decide) (by decide +kernel)
  have h3 := certify (c := 3) (s := [9, 18, 24]) (by decide) (by decide +kernel)
  have h11264 := certify (c := 11264) (s := [360448, 585728, 630784, 1115136])
    (by decide) (by decide +kernel)
  exact ⟨by simpa using h18, by simpa using h4, by simpa using h1,
    by simpa using h3, by simpa using h11264⟩

