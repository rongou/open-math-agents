import OMAReductions.R_mo_196609_R1

/-!
# Proof of step `mo-196609.R1.H1` (`OMA.R_mo_196609_R1.H1`)

We prove the cubic gap for `D(-1)`-triples `(a, b, c)` with `2 ≤ a < b < c` satisfying the
additional square hypothesis `IsSquare (b * c - b - c + a)`:
either `c = a + b + 2 * r` with `r ^ 2 = a * b - 1`, or `64 * b ^ 3 < c`.
-/

private theorem lt_of_sq_lt_sq_nonneg {x y : ℤ} (hy : 0 ≤ y) (h : x ^ 2 < y ^ 2) : x < y := by
  by_contra! hle
  have hsq : y * y ≤ x * x := mul_self_le_mul_self hy hle
  have hsq' : y ^ 2 ≤ x ^ 2 := by simpa only [pow_two] using hsq
  omega

private theorem nonregular_contradiction {a b c r s t w e ep : ℤ}
    (ha : 2 ≤ a) (hab : a < b) (hbc : b < c) (hc_le : c ≤ 64 * b ^ 3)
    (hr0 : 0 ≤ r) (hs0 : 0 ≤ s) (ht0 : 0 ≤ t) (hw0 : 0 ≤ w)
    (hr : r ^ 2 = a * b - 1) (hs : s ^ 2 = b * c - 1)
    (ht : t ^ 2 = c * a - 1) (hw : w ^ 2 = b * c - b - c + a)
    (hra : a + 1 ≤ r) (he1 : 1 ≤ e)
    (hep_def : ep = 2 * a * b * c - (a + b + c) + 2 * r * s * t)
    (heep : e * ep = (c - a - b - 2 * r) * (c - a - b + 2 * r))
    (hdiff : (r * t - (a - 1) * s) ^ 2 - w ^ 2 = (a - 1) * e) : False := by
  have hep_pos : 0 < ep := by
    have h1 : 0 ≤ 2 * r * s * t := mul_nonneg (mul_nonneg (mul_nonneg (by omega) hr0) hs0) ht0
    have h2 : 0 ≤ (2 * a * (b - 3) + 6 * (a - 2) + 9) * c :=
      mul_nonneg (add_nonneg (add_nonneg (mul_nonneg (by omega) (by omega)) (by omega)) (by omega))
        (by omega)
    have hid : ep = (2 * a * (b - 3) + 6 * (a - 2) + 9) * c + (c - a) + (c - b) + 2 * r * s * t := by
      rw [hep_def]; ring
    omega
  have hc_gt : a + b + 2 * r < c := by
    have heep_pos : 0 < e * ep := mul_pos (by omega) hep_pos
    by_contra! hle
    have hnonpos : (c - a - b - 2 * r) * (c - a - b + 2 * r) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
    omega
  have hw_bound : 2 * w + 1 ≤ (a - 1) * e := by
    have hpos : 0 < (a - 1) * e := mul_pos (by omega) (by omega)
    have hsq_lt : w ^ 2 < |r * t - (a - 1) * s| ^ 2 := by
      rw [sq_abs]; omega
    have hwu : w + 1 ≤ |r * t - (a - 1) * s| := by
      have hlt := lt_of_sq_lt_sq_nonneg (abs_nonneg _) hsq_lt
      omega
    have hsq : (w + 1) * (w + 1) ≤ |r * t - (a - 1) * s| * |r * t - (a - 1) * s| :=
      mul_self_le_mul_self (by omega) hwu
    have hsq' : (w + 1) ^ 2 ≤ (r * t - (a - 1) * s) ^ 2 := by
      calc (w + 1) ^ 2 = (w + 1) * (w + 1) := by ring
        _ ≤ |r * t - (a - 1) * s| * |r * t - (a - 1) * s| := hsq
        _ = |r * t - (a - 1) * s| ^ 2 := by ring
        _ = (r * t - (a - 1) * s) ^ 2 := sq_abs _
    have hexp : (w + 1) ^ 2 - w ^ 2 = 2 * w + 1 := by ring
    omega
  have heep_lt : e * ep < c ^ 2 := by
    have hid : c ^ 2 - e * ep = (a + b) * (2 * c - a - b) + 4 * (a * b - 1) := by
      rw [heep]
      calc c ^ 2 - (c - a - b - 2 * r) * (c - a - b + 2 * r)
        _ = (a + b) * (2 * c - a - b) + 4 * r ^ 2 := by ring
        _ = (a + b) * (2 * c - a - b) + 4 * (a * b - 1) := by rw [hr]
    have hp1 : 0 < (a + b) * (2 * c - a - b) := mul_pos (by omega) (by omega)
    have hp2 : 0 ≤ a * b - 1 := by rw [← hr]; exact sq_nonneg r
    omega
  have hep_gt : 2 * b * (2 * a - 1) * c < ep := by
    have hrc_st : (s * t) ^ 2 - (r * c) ^ 2 = c * (c - a - b) + 1 := by
      calc (s * t) ^ 2 - (r * c) ^ 2
        _ = s ^ 2 * t ^ 2 - r ^ 2 * c ^ 2 := by ring
        _ = (b * c - 1) * (c * a - 1) - (a * b - 1) * c ^ 2 := by rw [hs, ht, hr]
        _ = c * (c - a - b) + 1 := by ring
    have hc_cab : 0 < c * (c - a - b) := mul_pos (by omega) (by omega)
    have hrc_lt : r * c < s * t :=
      lt_of_sq_lt_sq_nonneg (mul_nonneg hs0 ht0) (by omega)
    have hmul : 2 * r * (r * c) ≤ 2 * r * (s * t) :=
      mul_le_mul_of_nonneg_left hrc_lt.le (by omega)
    have hr2c : 2 * r * (r * c) = 2 * (a * b - 1) * c := by
      calc 2 * r * (r * c) = 2 * r ^ 2 * c := by ring
        _ = 2 * (a * b - 1) * c := by rw [hr]
    have hge : (4 * a * b - 3) * c - (a + b) ≤ ep := by
      have h1 : 2 * (a * b - 1) * c ≤ 2 * r * s * t := by
        calc 2 * (a * b - 1) * c = 2 * r * (r * c) := hr2c.symm
          _ ≤ 2 * r * (s * t) := hmul
          _ = 2 * r * s * t := by ring
      have hid : 2 * a * b * c - (a + b + c) + 2 * (a * b - 1) * c =
          (4 * a * b - 3) * c - (a + b) := by ring
      omega
    have hgap : 0 < (2 * b - 4) * c + (c - a - b) :=
      add_pos (mul_pos (by omega) (by omega)) (by omega)
    have hid2 : ((4 * a * b - 3) * c - (a + b)) - 2 * b * (2 * a - 1) * c =
        (2 * b - 4) * c + (c - a - b) := by ring
    omega
  have hbr_lt : (a - 1) * c < (2 * w + 1) * (2 * b * (2 * a - 1)) := by
    have hcore : 16 * (a - 1) ^ 2 * b * c < (4 * w ^ 2 + 1) * (2 * a - 1) ^ 2 := by
      have hid : (4 * w ^ 2 + 1) * (2 * a - 1) ^ 2 - 16 * (a - 1) ^ 2 * b * c =
          4 * ((4 * a - 3) * (b - a - 1) + (5 * a - 4)) * (c - a - b) +
          4 * (4 * a - 3) * (b - a - 1) ^ 2 +
          4 * (4 * a * (a - 2) + (15 * a - 8)) * (b - a - 1) +
          (28 * a * (a - 2) + 56 * a - 19) := by
        rw [hw]; ring
      have t1 : 0 ≤ 4 * ((4 * a - 3) * (b - a - 1) + (5 * a - 4)) * (c - a - b) :=
        mul_nonneg (mul_nonneg (by omega) (add_nonneg (mul_nonneg (by omega) (by omega)) (by omega)))
          (by omega)
      have t2 : 0 ≤ 4 * (4 * a - 3) * (b - a - 1) ^ 2 :=
        mul_nonneg (by omega) (sq_nonneg _)
      have t3 : 0 ≤ 4 * (4 * a * (a - 2) + (15 * a - 8)) * (b - a - 1) :=
        mul_nonneg (mul_nonneg (by omega : (0 : ℤ) ≤ 4)
          (add_nonneg (mul_nonneg (by omega : 0 ≤ 4 * a) (by omega : 0 ≤ a - 2))
            (by omega : 0 ≤ 15 * a - 8)))
          (by omega : 0 ≤ b - a - 1)
      have t4 : 0 < 28 * a * (a - 2) + 56 * a - 19 := by
        have hnn : 0 ≤ 28 * a * (a - 2) := mul_nonneg (by omega) (by omega)
        omega
      omega
    have h4b2 : 0 < 4 * b ^ 2 := mul_pos (by omega) (sq_pos_of_pos (by omega))
    have hscaled : 64 * (a - 1) ^ 2 * b ^ 3 * c <
        (4 * w ^ 2 + 1) * (4 * b ^ 2 * (2 * a - 1) ^ 2) := by
      have hm := mul_lt_mul_of_pos_right hcore h4b2
      have e1 : 16 * (a - 1) ^ 2 * b * c * (4 * b ^ 2) = 64 * (a - 1) ^ 2 * b ^ 3 * c := by ring
      have e2 : (4 * w ^ 2 + 1) * (2 * a - 1) ^ 2 * (4 * b ^ 2) =
          (4 * w ^ 2 + 1) * (4 * b ^ 2 * (2 * a - 1) ^ 2) := by ring
      omega
    have hc_sq : ((a - 1) * c) ^ 2 ≤ 64 * (a - 1) ^ 2 * b ^ 3 * c := by
      have hnn : 0 ≤ (a - 1) ^ 2 * c := mul_nonneg (sq_nonneg _) (by omega)
      have hm := mul_le_mul_of_nonneg_left hc_le hnn
      have e1 : ((a - 1) * c) ^ 2 = (a - 1) ^ 2 * c * c := by ring
      have e2 : (a - 1) ^ 2 * c * (64 * b ^ 3) = 64 * (a - 1) ^ 2 * b ^ 3 * c := by ring
      omega
    have hw_le : (4 * w ^ 2 + 1) * (4 * b ^ 2 * (2 * a - 1) ^ 2) ≤
        ((2 * w + 1) * (2 * b * (2 * a - 1))) ^ 2 := by
      have hdiff_w : ((2 * w + 1) * (2 * b * (2 * a - 1))) ^ 2 -
          (4 * w ^ 2 + 1) * (4 * b ^ 2 * (2 * a - 1) ^ 2) =
          16 * w * (b * (2 * a - 1)) ^ 2 := by ring
      have hnn : 0 ≤ 16 * w * (b * (2 * a - 1)) ^ 2 :=
        mul_nonneg (by omega) (sq_nonneg _)
      omega
    exact lt_of_sq_lt_sq_nonneg
      (mul_nonneg (by omega) (mul_nonneg (by omega) (by omega)))
      (by omega)
  have step1 : (a - 1) * c ^ 2 < (2 * w + 1) * (2 * b * (2 * a - 1) * c) := by
    have hm := mul_lt_mul_of_pos_right hbr_lt (by omega : 0 < c)
    have e1 : (a - 1) * c * c = (a - 1) * c ^ 2 := by ring
    have e2 : (2 * w + 1) * (2 * b * (2 * a - 1)) * c =
        (2 * w + 1) * (2 * b * (2 * a - 1) * c) := by ring
    omega
  have step2 : (2 * w + 1) * (2 * b * (2 * a - 1) * c) < (2 * w + 1) * ep :=
    mul_lt_mul_of_pos_left hep_gt (by omega)
  have step3 : (2 * w + 1) * ep ≤ (a - 1) * (e * ep) := by
    have hm := mul_le_mul_of_nonneg_right hw_bound hep_pos.le
    have e1 : (a - 1) * e * ep = (a - 1) * (e * ep) := by ring
    omega
  have step4 : (a - 1) * (e * ep) < (a - 1) * c ^ 2 :=
    mul_lt_mul_of_pos_left heep_lt (by omega)
  omega

theorem OMA.solution : OMA.R_mo_196609_R1.H1 := by
  intro a b c ha hab hbc h1 h2 h3 h4
  obtain ⟨r, hr0, hr⟩ := OMA.R_mo_196609_R1.root h1
  obtain ⟨s, hs0, hs⟩ := OMA.R_mo_196609_R1.root h2
  obtain ⟨t, ht0, ht⟩ := OMA.R_mo_196609_R1.root h3
  obtain ⟨w, hw0, hw⟩ := OMA.R_mo_196609_R1.root h4
  have hra : a + 1 ≤ r := by
    by_contra! h
    have hle : r ≤ a := by omega
    have hr2 : r * r ≤ a * a := mul_self_le_mul_self hr0 hle
    have hab_mul : a * (a + 1) ≤ a * b :=
      mul_le_mul_of_nonneg_left (by omega : a + 1 ≤ b) (by omega : 0 ≤ a)
    have hr_eq : r * r = a * b - 1 := by rw [← pow_two, hr]
    have haa : a * (a + 1) = a * a + a := by ring
    omega
  obtain ⟨e, he_def⟩ : ∃ e : ℤ, e = 2 * a * b * c - (a + b + c) - 2 * r * s * t := ⟨_, rfl⟩
  obtain ⟨ep, hep_def⟩ : ∃ ep : ℤ, ep = 2 * a * b * c - (a + b + c) + 2 * r * s * t := ⟨_, rfl⟩
  have hce : c * e + 1 = (s * t - r * c) ^ 2 := by
    calc c * e + 1
      _ = (b * c - 1) * (c * a - 1) - 2 * r * s * t * c + (a * b - 1) * c ^ 2 := by
        rw [he_def]; ring
      _ = s ^ 2 * t ^ 2 - 2 * r * s * t * c + r ^ 2 * c ^ 2 := by rw [← hs, ← ht, ← hr]
      _ = (s * t - r * c) ^ 2 := by ring
  have heep : e * ep = (c - a - b - 2 * r) * (c - a - b + 2 * r) := by
    calc e * ep
      _ = (2 * a * b * c - (a + b + c)) ^ 2 - 4 * r ^ 2 * s ^ 2 * t ^ 2 := by
        rw [he_def, hep_def]; ring
      _ = (2 * a * b * c - (a + b + c)) ^ 2 - 4 * (a * b - 1) * (b * c - 1) * (c * a - 1) := by
        rw [hr, hs, ht]
      _ = (c - a - b) ^ 2 - 4 * (a * b - 1) := by ring
      _ = (c - a - b) ^ 2 - 4 * r ^ 2 := by rw [← hr]
      _ = (c - a - b - 2 * r) * (c - a - b + 2 * r) := by ring
  have hdiff : (r * t - (a - 1) * s) ^ 2 - w ^ 2 = (a - 1) * e := by
    calc (r * t - (a - 1) * s) ^ 2 - w ^ 2
      _ = r ^ 2 * t ^ 2 - 2 * (a - 1) * r * s * t + (a - 1) ^ 2 * s ^ 2 - w ^ 2 := by ring
      _ = (a * b - 1) * (c * a - 1) - 2 * (a - 1) * r * s * t +
            (a - 1) ^ 2 * (b * c - 1) - (b * c - b - c + a) := by
        rw [hr, ht, hs, hw]
      _ = (a - 1) * e := by rw [he_def]; ring
  have he0 : 0 ≤ e := by
    have hnn : 0 ≤ c * e + 1 := by rw [hce]; exact sq_nonneg _
    by_contra! hneg
    have hle : e ≤ -1 := by omega
    have hcmul : c * e ≤ c * (-1) := mul_le_mul_of_nonneg_left hle (by omega : 0 ≤ c)
    omega
  rcases (by omega : e = 0 ∨ 1 ≤ e) with hez | he1
  · have hprod : (c - a - b - 2 * r) * (c - a - b + 2 * r) = 0 := by
      rw [← heep, hez, zero_mul]
    rcases mul_eq_zero.mp hprod with hleft | hright
    · exact Or.inl ⟨r, hr, by omega⟩
    · omega
  · refine Or.inr ?_
    by_contra! hc_le
    exact nonregular_contradiction ha hab hbc hc_le hr0 hs0 ht0 hw0
      hr hs ht hw hra he1 hep_def heep hdiff
