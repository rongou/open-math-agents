import OMAReductions.R_oeis_a319882_R1


namespace A9A319480

def R (k p : ℕ) : ℕ := min (k % p) (p - k % p)

def N (p : ℕ) : ℕ :=
  ((Finset.Ioo 0 p ×ˢ Finset.Ioo 0 p).filter
    (fun x => x.1 < x.2 ∧ 2 * x.2 < p ∧ R (x.2 ^ 2) p < R (x.1 ^ 2) p)).card

/-! ### Part 1: Properties of `R` and `Rz` on `ZMod p` -/

private def Rz {p : ℕ} (x : ZMod p) : ℕ := min x.val (p - x.val)

private lemma R_eq_Rz {p : ℕ} [NeZero p] (k : ℕ) : R k p = Rz (k : ZMod p) := by
  simp [R, Rz, ZMod.val_natCast]

private lemma neg_val_of_ne_zero {p : ℕ} [NeZero p] {x : ZMod p} (hx : x ≠ 0) :
    (-x).val = p - x.val := by
  have hlt : x.val < p := x.val_lt
  have hpos : 0 < x.val := Nat.pos_of_ne_zero (fun h => hx ((ZMod.val_eq_zero x).mp h))
  have hcast : ((p - x.val : ℕ) : ZMod p) = -x := by
    rw [Nat.cast_sub (le_of_lt hlt), ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
  rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

private lemma Rz_neg {p : ℕ} [NeZero p] (x : ZMod p) : Rz (-x) = Rz x := by
  by_cases hx : x = 0
  · subst hx; simp [Rz]
  · simp only [Rz, neg_val_of_ne_zero hx]
    have hlt : x.val < p := x.val_lt
    have hpos : 0 < x.val := Nat.pos_of_ne_zero (fun h => hx ((ZMod.val_eq_zero x).mp h))
    omega

private lemma Rz_pos_and_le {p : ℕ} [NeZero p] (hodd : p % 2 = 1) {x : ZMod p} (hx : x ≠ 0) :
    1 ≤ Rz x ∧ Rz x ≤ (p - 1) / 2 := by
  have hlt : x.val < p := x.val_lt
  have hpos : 0 < x.val := Nat.pos_of_ne_zero (fun h => hx ((ZMod.val_eq_zero x).mp h))
  simp only [Rz]
  omega

private lemma Rz_natCast_of_le {p : ℕ} [NeZero p] {a : ℕ} (ha : a ≤ (p - 1) / 2) :
    Rz (a : ZMod p) = a := by
  have hp : 0 < p := NeZero.pos p
  have halt : a < p := by omega
  simp only [Rz, ZMod.val_natCast, Nat.mod_eq_of_lt halt]
  omega

private lemma Rz_eq_iff {p : ℕ} [NeZero p] {x y : ZMod p} :
    Rz x = Rz y ↔ x = y ∨ x = -y := by
  constructor
  · intro h
    have hxlt : x.val < p := x.val_lt
    have hylt : y.val < p := y.val_lt
    simp only [Rz] at h
    have hcases : x.val = y.val ∨ (x.val ≠ 0 ∧ y.val ≠ 0 ∧ y.val = p - x.val) := by omega
    rcases hcases with heq | ⟨hx0, hy0, hsub⟩
    · left; exact ZMod.val_injective p heq
    · right
      have hyne : y ≠ 0 := fun h0 => hy0 (by simp [h0])
      apply ZMod.val_injective p
      rw [neg_val_of_ne_zero hyne]
      omega
  · rintro (rfl | rfl)
    · rfl
    · exact Rz_neg y

private lemma Rz_cast_eq_or_neg {p : ℕ} [NeZero p] (x : ZMod p) :
    (Rz x : ZMod p) = x ∨ (Rz x : ZMod p) = -x := by
  simp only [Rz]
  by_cases h : x.val ≤ p - x.val
  · left; rw [min_eq_left h, ZMod.natCast_zmod_val]
  · right
    rw [min_eq_right (le_of_not_ge h)]
    have hle : x.val ≤ p := le_of_lt x.val_lt
    rw [Nat.cast_sub hle, ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]

private lemma Rz_cast_sq {p : ℕ} [NeZero p] (x : ZMod p) :
    ((Rz x : ZMod p) ^ 2) = x ^ 2 := by
  rcases Rz_cast_eq_or_neg x with h | h
  · rw [h]
  · rw [h, neg_sq]

private lemma Rz_neg_one_pow_mul {p : ℕ} [NeZero p] (q : ℕ) (x : ZMod p) :
    Rz ((-1 : ZMod p) ^ q * x) = Rz x := by
  rcases Nat.even_or_odd q with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  · rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul, Rz_neg]

private lemma N_eq_Icc_card {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    N p = ((Finset.Icc 1 ((p - 1) / 2) ×ˢ Finset.Icc 1 ((p - 1) / 2)).filter
      (fun x => x.1 < x.2 ∧ R (x.2 ^ 2) p < R (x.1 ^ 2) p)).card := by
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  unfold N
  congr 1
  ext ⟨a, b⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ioo, Finset.mem_Icc]
  omega

/-! ### Part 2: Parity of permutation inversions via multiplicative sign -/

private def upper (n : ℕ) : Finset (Fin n × Fin n) :=
  (Finset.univ ×ˢ Finset.univ).filter (fun x => x.1 < x.2)

private def invCount {n : ℕ} (f : Equiv.Perm (Fin n)) : ℕ :=
  ((upper n).filter (fun x => f x.2 < f x.1)).card

private def ordSign {n : ℕ} (a b : Fin n) : ℤ :=
  if a < b then 1 else -1

private def invSign {n : ℕ} (f : Equiv.Perm (Fin n)) : ℤ :=
  ∏ x ∈ upper n, ordSign (f x.1) (f x.2)

private lemma invSign_eq_neg_one_pow {n : ℕ} (f : Equiv.Perm (Fin n)) :
    invSign f = (-1 : ℤ) ^ invCount f := by
  unfold invSign invCount
  have hsplit : ∀ x ∈ upper n,
      ordSign (f x.1) (f x.2) = if f x.2 < f x.1 then (-1 : ℤ) else 1 := by
    intro x hx
    simp only [upper, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hx
    have hne : f x.1 ≠ f x.2 := f.injective.ne (ne_of_lt hx)
    unfold ordSign
    split_ifs with h1 h2 h2
    · exact absurd (lt_trans h1 h2) (lt_irrefl _)
    · rfl
    · rfl
    · exact absurd (lt_or_gt_of_ne hne) (by tauto)
  rw [Finset.prod_congr rfl hsplit]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]

private lemma invSign_mul {n : ℕ} (f g : Equiv.Perm (Fin n)) :
    invSign (f * g) = invSign f * invSign g := by
  unfold invSign
  have hpt : ∀ x ∈ upper n,
      ordSign ((f * g) x.1) ((f * g) x.2) =
        ordSign (f (min (g x.1) (g x.2))) (f (max (g x.1) (g x.2))) *
        ordSign (g x.1) (g x.2) := by
    intro x hx
    simp only [upper, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hx
    have hne : g x.1 ≠ g x.2 := g.injective.ne (ne_of_lt hx)
    have hfne : f (g x.1) ≠ f (g x.2) := f.injective.ne hne
    simp only [Equiv.Perm.mul_apply]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
      simp [ordSign, hlt]
    · rw [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)]
      have hnot : ¬ g x.1 < g x.2 := not_lt.mpr (le_of_lt hgt)
      simp only [ordSign, hnot, ↓reduceIte, mul_neg, mul_one]
      rcases lt_or_gt_of_ne hfne with h1 | h2
      · have hnot2 : ¬ f (g x.2) < f (g x.1) := not_lt.mpr (le_of_lt h1)
        simp [h1, hnot2]
      · have hnot1 : ¬ f (g x.1) < f (g x.2) := not_lt.mpr (le_of_lt h2)
        simp [h2, hnot1]
  rw [Finset.prod_congr rfl hpt, Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_bij (fun x _ => (min (g x.1) (g x.2), max (g x.1) (g x.2)))
  · intro x hx
    simp only [upper, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hx ⊢
    have hne : g x.1 ≠ g x.2 := g.injective.ne (ne_of_lt hx)
    exact lt_of_le_of_ne (min_le_max) (by
      rcases lt_or_gt_of_ne hne with h | h
      · rw [min_eq_left (le_of_lt h), max_eq_right (le_of_lt h)]; exact ne_of_lt h
      · rw [min_eq_right (le_of_lt h), max_eq_left (le_of_lt h)]; exact ne_of_lt h)
  · intro x hx y hy hxy
    simp only [upper, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hx hy
    simp only [Prod.mk.injEq] at hxy
    have hxne : g x.1 ≠ g x.2 := g.injective.ne (ne_of_lt hx)
    have hyne : g y.1 ≠ g y.2 := g.injective.ne (ne_of_lt hy)
    rcases lt_or_gt_of_ne hxne with hx1 | hx2 <;> rcases lt_or_gt_of_ne hyne with hy1 | hy2
    · rw [min_eq_left (le_of_lt hx1), max_eq_right (le_of_lt hx1),
          min_eq_left (le_of_lt hy1), max_eq_right (le_of_lt hy1)] at hxy
      exact Prod.ext (g.injective hxy.1) (g.injective hxy.2)
    · rw [min_eq_left (le_of_lt hx1), max_eq_right (le_of_lt hx1),
          min_eq_right (le_of_lt hy2), max_eq_left (le_of_lt hy2)] at hxy
      have h1 := g.injective hxy.1
      have h2 := g.injective hxy.2
      exact absurd (lt_trans (h1 ▸ hx) (h2 ▸ hy)) (lt_irrefl _)
    · rw [min_eq_right (le_of_lt hx2), max_eq_left (le_of_lt hx2),
          min_eq_left (le_of_lt hy1), max_eq_right (le_of_lt hy1)] at hxy
      have h1 := g.injective hxy.1
      have h2 := g.injective hxy.2
      exact absurd (lt_trans (h2 ▸ hx) (h1 ▸ hy)) (lt_irrefl _)
    · rw [min_eq_right (le_of_lt hx2), max_eq_left (le_of_lt hx2),
          min_eq_right (le_of_lt hy2), max_eq_left (le_of_lt hy2)] at hxy
      exact Prod.ext (g.injective hxy.2) (g.injective hxy.1)
  · intro u hu
    simp only [upper, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hu
    refine ⟨(min (g⁻¹ u.1) (g⁻¹ u.2), max (g⁻¹ u.1) (g⁻¹ u.2)), ?_, ?_⟩
    · simp only [upper, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      have hne : g⁻¹ u.1 ≠ g⁻¹ u.2 := g⁻¹.injective.ne (ne_of_lt hu)
      rcases lt_or_gt_of_ne hne with h | h
      · rw [min_eq_left (le_of_lt h), max_eq_right (le_of_lt h)]; exact h
      · rw [min_eq_right (le_of_lt h), max_eq_left (le_of_lt h)]; exact h
    · have hne : g⁻¹ u.1 ≠ g⁻¹ u.2 := g⁻¹.injective.ne (ne_of_lt hu)
      rcases lt_or_gt_of_ne hne with h | h
      · rw [min_eq_left (le_of_lt h), max_eq_right (le_of_lt h)]
        simp [min_eq_left (le_of_lt hu), max_eq_right (le_of_lt hu)]
      · rw [min_eq_right (le_of_lt h), max_eq_left (le_of_lt h)]
        simp [min_eq_right (le_of_lt hu), max_eq_left (le_of_lt hu)]
  · intro x _; rfl

private lemma invSign_one (n : ℕ) : invSign (1 : Equiv.Perm (Fin n)) = 1 := by
  rw [invSign_eq_neg_one_pow]
  have : invCount (1 : Equiv.Perm (Fin n)) = 0 := by
    rw [invCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx
    simp only [upper, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hx
    simp only [Equiv.Perm.coe_one, id_eq]
    exact not_lt.mpr (le_of_lt hx)
  rw [this, pow_zero]

private lemma invCount_conj_mod_two {n : ℕ} (φ D : Equiv.Perm (Fin n)) :
    invCount (φ * D * φ⁻¹) % 2 = invCount D % 2 := by
  have h1 : invSign (φ * D * φ⁻¹) = invSign D := by
    rw [invSign_mul, invSign_mul]
    have h2 : invSign φ * invSign φ⁻¹ = 1 := by
      rw [← invSign_mul, mul_inv_cancel, invSign_one]
    calc invSign φ * invSign D * invSign φ⁻¹
        = invSign D * (invSign φ * invSign φ⁻¹) := by ring
      _ = invSign D * 1 := by rw [h2]
      _ = invSign D := mul_one _
  rw [invSign_eq_neg_one_pow, invSign_eq_neg_one_pow] at h1
  have hpow : ∀ a : ℕ, (-1 : ℤ) ^ a = (-1 : ℤ) ^ (a % 2) := fun a => by
    conv_lhs => rw [← Nat.div_add_mod a 2, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  have hmod : ∀ a b : ℕ, (-1 : ℤ) ^ a = (-1 : ℤ) ^ b → a % 2 = b % 2 := by
    intro a b hab
    rw [hpow a, hpow b] at hab
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb
    · rw [ha, hb]
    · rw [ha, hb] at hab; norm_num at hab
    · rw [ha, hb] at hab; norm_num at hab
    · rw [ha, hb]
  exact hmod _ _ h1

/-! ### Part 3: Case `p % 4 = 3` -/

private lemma sum_range_succ_eq (t : ℕ) :
    ∑ b ∈ Finset.range t, (b + 1) = t * (t + 1) / 2 := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hev : 2 ∣ k * (k + 1) := (Nat.even_mul_succ_self k).two_dvd
    have heq : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
    omega

private lemma case_mod_four_eq_three {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3) :
    N p % 2 = ((p + 1) / 8) % 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hodd : p % 2 = 1 := by omega
  set m := (p - 1) / 2 with hm_def
  set t := (p - 3) / 4 with ht_def
  have hm_eq : m = 2 * t + 1 := by omega
  have hp_eq : p = 2 * m + 1 := by omega
  have hm_pos : 0 < m := by omega
  have hno_sq : ¬ ∃ x : ZMod p, x ^ 2 = -1 := by
    rintro ⟨x, hx⟩
    have hsq : IsSquare (-1 : ZMod p) := ⟨x, by rw [← sq, hx]⟩
    exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq) hp4
  -- 1. Squaring permutation σ on Fin m
  have hσ_bound : ∀ i : Fin m, 1 ≤ R ((i.1 + 1) ^ 2) p ∧ R ((i.1 + 1) ^ 2) p ≤ m := by
    intro i
    rw [R_eq_Rz]
    have hne : (((i.1 + 1) ^ 2 : ℕ) : ZMod p) ≠ 0 := by
      rw [Nat.cast_pow]
      apply pow_ne_zero 2
      intro h0
      have hdvd : p ∣ i.1 + 1 := (ZMod.natCast_eq_zero_iff (i.1 + 1) p).mp h0
      have hpos : 0 < i.1 + 1 := Nat.succ_pos _
      have hlt : i.1 + 1 < p := by omega
      exact absurd (Nat.le_of_dvd hpos hdvd) (not_le.mpr hlt)
    exact Rz_pos_and_le hodd hne
  let σ_fun : Fin m → Fin m := fun i => ⟨R ((i.1 + 1) ^ 2) p - 1, by
    have := (hσ_bound i).1; have := (hσ_bound i).2; omega⟩
  have hσ_inj : Function.Injective σ_fun := by
    intro i j hij
    have heq : R ((i.1 + 1) ^ 2) p = R ((j.1 + 1) ^ 2) p := by
      have h1 := (hσ_bound i).1
      have h2 := (hσ_bound j).1
      have hval : (σ_fun i).1 = (σ_fun j).1 := congrArg Fin.val hij
      dsimp [σ_fun] at hval
      omega
    rw [R_eq_Rz, R_eq_Rz, Rz_eq_iff, Nat.cast_pow, Nat.cast_pow] at heq
    have hjne : ((j.1 + 1 : ℕ) : ZMod p) ≠ 0 := by
      intro h0
      have hdvd := (ZMod.natCast_eq_zero_iff (j.1 + 1) p).mp h0
      exact absurd (Nat.le_of_dvd (Nat.succ_pos _) hdvd) (by omega)
    rcases heq with hsq | hneg
    · have hpm : ((i.1 + 1 : ℕ) : ZMod p) = ((j.1 + 1 : ℕ) : ZMod p) ∨
          ((i.1 + 1 : ℕ) : ZMod p) = -((j.1 + 1 : ℕ) : ZMod p) := sq_eq_sq_iff_eq_or_eq_neg.mp hsq
      have hR : Rz ((i.1 + 1 : ℕ) : ZMod p) = Rz ((j.1 + 1 : ℕ) : ZMod p) := Rz_eq_iff.mpr hpm
      rw [Rz_natCast_of_le (by omega), Rz_natCast_of_le (by omega)] at hR
      exact Fin.ext (by omega)
    · exfalso
      apply hno_sq
      refine ⟨((i.1 + 1 : ℕ) : ZMod p) * ((j.1 + 1 : ℕ) : ZMod p)⁻¹, ?_⟩
      rw [mul_pow, hneg, neg_mul, ← mul_pow, mul_inv_cancel₀ hjne, one_pow]
  let σ : Equiv.Perm (Fin m) := Equiv.ofBijective σ_fun (Finite.injective_iff_bijective.mp hσ_inj)
  -- Relate N p to invCount σ
  have hN_eq : N p = invCount σ := by
    rw [N_eq_Icc_card hp hp2]
    unfold invCount
    apply Finset.card_bij (fun x hx =>
      (⟨x.1 - 1, by simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx; omega⟩,
       ⟨x.2 - 1, by simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx; omega⟩))
    · intro ⟨a, b⟩ hx
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
      simp only [upper, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      have ha1 : a - 1 + 1 = a := by omega
      have hb1 : b - 1 + 1 = b := by omega
      have hba : (σ ⟨b - 1, by omega⟩).1 = R (b ^ 2) p - 1 := by
        simp [σ, σ_fun, hb1]
      have haa : (σ ⟨a - 1, by omega⟩).1 = R (a ^ 2) p - 1 := by
        simp [σ, σ_fun, ha1]
      have hpos_b : 1 ≤ R (b ^ 2) p := by simpa [hb1] using (hσ_bound ⟨b - 1, by omega⟩).1
      have hpos_a : 1 ≤ R (a ^ 2) p := by simpa [ha1] using (hσ_bound ⟨a - 1, by omega⟩).1
      exact ⟨Fin.mk_lt_mk.mpr (by omega), Fin.lt_def.mpr (by omega)⟩
    · intro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h1 h2
      simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
      exact Prod.ext (by omega) (by omega)
    · intro ⟨i, j⟩ hij
      simp only [upper, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hij
      refine ⟨(i.1 + 1, j.1 + 1), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        have hlt : (σ j).1 < (σ i).1 := hij.2
        have hpos_i := (hσ_bound i).1
        have hpos_j := (hσ_bound j).1
        dsimp [σ, σ_fun] at hlt
        refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega, by omega⟩
      · ext <;> simp
  -- 2. Doubling permutation D on Fin m
  have hmod2 : ∀ k < m, (2 * k) % m = if k ≤ t then 2 * k else 2 * k - m := by
    intro k hk
    split_ifs with h
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
  let D_fun : Fin m → Fin m := fun k => ⟨(2 * k.1) % m, Nat.mod_lt _ hm_pos⟩
  have hD_inj : Function.Injective D_fun := by
    intro a b hab
    have hval : (2 * a.1) % m = (2 * b.1) % m := congrArg Fin.val hab
    rw [hmod2 a.1 a.2, hmod2 b.1 b.2] at hval
    split_ifs at hval <;> exact Fin.ext (by omega)
  let D : Equiv.Perm (Fin m) := Equiv.ofBijective D_fun (Finite.injective_iff_bijective.mp hD_inj)
  -- 3. Primitive root g and conjugacy φ
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = 2 * m := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units p]
    omega
  have hgm : ((g : ZMod p) ^ m) = -1 := by
    have hsq : ((g : ZMod p) ^ m) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm m 2]
      have : g ^ (2 * m) = 1 := hord ▸ pow_orderOf_eq_one g
      simpa using congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) this
    rcases sq_eq_one_iff.mp hsq with h1 | hneg
    · exfalso
      have hgm1 : g ^ m = 1 := Units.ext (by simpa using h1)
      have hdvd : orderOf g ∣ m := orderOf_dvd_of_pow_eq_one hgm1
      rw [hord] at hdvd
      exact absurd (Nat.le_of_dvd hm_pos hdvd) (by omega)
    · exact hneg
  have hφ_bound : ∀ k : Fin m, 1 ≤ Rz ((g : ZMod p) ^ k.1) ∧ Rz ((g : ZMod p) ^ k.1) ≤ m := by
    intro k
    exact Rz_pos_and_le hodd (pow_ne_zero k.1 g.ne_zero)
  let φ_fun : Fin m → Fin m := fun k => ⟨Rz ((g : ZMod p) ^ k.1) - 1, by
    have := (hφ_bound k).1; have := (hφ_bound k).2; omega⟩
  have hφ_inj : Function.Injective φ_fun := by
    intro i j hij
    wlog hle : i.1 ≤ j.1 generalizing i j
    · exact (this hij.symm (le_of_not_ge hle)).symm
    have heq : Rz ((g : ZMod p) ^ i.1) = Rz ((g : ZMod p) ^ j.1) := by
      have h1 := (hφ_bound i).1
      have h2 := (hφ_bound j).1
      have hval : (φ_fun i).1 = (φ_fun j).1 := congrArg Fin.val hij
      dsimp [φ_fun] at hval
      omega
    rw [Rz_eq_iff] at heq
    have hsq : (g ^ i.1) ^ 2 = (g ^ j.1) ^ 2 := by
      apply Units.ext
      push_cast
      rcases heq with h | h
      · rw [h]
      · rw [h, neg_sq]
    have hpow : g ^ (2 * i.1) = g ^ (2 * j.1) := by
      simpa [← pow_mul, mul_comm] using hsq
    have hdiff : g ^ (2 * (j.1 - i.1)) = 1 := by
      have hadd : 2 * i.1 + 2 * (j.1 - i.1) = 2 * j.1 := by omega
      have hmul : g ^ (2 * i.1) * g ^ (2 * (j.1 - i.1)) = g ^ (2 * i.1) * 1 := by
        rw [← pow_add, hadd, hpow, mul_one]
      exact mul_left_cancel hmul
    have hdvd : 2 * m ∣ 2 * (j.1 - i.1) := hord ▸ orderOf_dvd_of_pow_eq_one hdiff
    rcases Nat.eq_zero_or_pos (j.1 - i.1) with h0 | hpos
    · exact Fin.ext (by omega)
    · exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
  let φ : Equiv.Perm (Fin m) := Equiv.ofBijective φ_fun (Finite.injective_iff_bijective.mp hφ_inj)
  -- Conjugacy: σ = φ * D * φ⁻¹
  have hconj_app : ∀ k : Fin m, σ (φ k) = φ (D k) := by
    intro k
    apply Fin.ext
    have h1 : (φ k).1 + 1 = Rz ((g : ZMod p) ^ k.1) := by
      have := (hφ_bound k).1; dsimp [φ, φ_fun]; omega
    have hL : (σ (φ k)).1 = Rz ((g : ZMod p) ^ (2 * k.1)) - 1 := by
      dsimp [σ, σ_fun]
      rw [h1, R_eq_Rz, Nat.cast_pow, Rz_cast_sq, ← pow_mul, mul_comm]
    have hR : (φ (D k)).1 = Rz ((g : ZMod p) ^ ((2 * k.1) % m)) - 1 := rfl
    rw [hL, hR]
    congr 1
    have hdiv : 2 * k.1 = m * ((2 * k.1) / m) + (2 * k.1) % m := (Nat.div_add_mod _ _).symm
    conv_lhs => rw [hdiv]
    rw [pow_add, pow_mul, hgm, Rz_neg_one_pow_mul]
  have hconj : σ = φ * D * φ⁻¹ := by
    apply Equiv.ext
    intro k
    have := hconj_app (φ⁻¹ k)
    simpa [Equiv.Perm.mul_apply] using this
  -- 4. Compute invCount D = t * (t + 1) / 2
  have hinvD : invCount D = t * (t + 1) / 2 := by
    rw [← sum_range_succ_eq t]
    have hcard_sigma : (Finset.sigma (Finset.range t) (fun b => Finset.range (b + 1))).card =
        ∑ b ∈ Finset.range t, (b + 1) := by
      rw [Finset.card_sigma]
      simp
    rw [← hcard_sigma]
    unfold invCount
    apply Finset.card_bij (fun x _ => ⟨2 * t - x.2.1, t - x.1.1⟩)
    · intro ⟨i, j⟩ hij
      simp only [upper, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hij
      simp only [Finset.mem_sigma, Finset.mem_range]
      have hlt : (2 * j.1) % m < (2 * i.1) % m := hij.2
      rw [hmod2 j.1 j.2, hmod2 i.1 i.2] at hlt
      have hij_lt : i.1 < j.1 := hij.1
      have hi_lt := i.2; have hj_lt := j.2
      split_ifs at hlt <;> omega
    · intro ⟨i1, j1⟩ h1 ⟨i2, j2⟩ h2 heq
      simp only [upper, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at h1 h2
      have hlt1 : (2 * j1.1) % m < (2 * i1.1) % m := h1.2
      have hlt2 : (2 * j2.1) % m < (2 * i2.1) % m := h2.2
      rw [hmod2 j1.1 j1.2, hmod2 i1.1 i1.2] at hlt1
      rw [hmod2 j2.1 j2.2, hmod2 i2.1 i2.2] at hlt2
      have hi1j1 : i1.1 < j1.1 := h1.1
      have hi2j2 : i2.1 < j2.1 := h2.1
      have hi1_lt : i1.1 < m := i1.2
      have hj1_lt : j1.1 < m := j1.2
      have hi2_lt : i2.1 < m := i2.2
      have hj2_lt : j2.1 < m := j2.2
      have heq1 : 2 * t - j1.1 = 2 * t - j2.1 := congrArg Sigma.fst heq
      have heq2 : t - i1.1 = t - i2.1 := congrArg Sigma.snd heq
      split_ifs at hlt1 hlt2 <;>
        exact Prod.ext (Fin.ext (show i1.1 = i2.1 by omega)) (Fin.ext (show j1.1 = j2.1 by omega))
    · intro ⟨b, a⟩ hab
      simp only [Finset.mem_sigma, Finset.mem_range] at hab
      refine ⟨(⟨t - a, by omega⟩, ⟨2 * t - b, by omega⟩), ?_, ?_⟩
      · simp only [upper, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        refine ⟨Fin.mk_lt_mk.mpr (by omega), ?_⟩
        change (2 * (2 * t - b)) % m < (2 * (t - a)) % m
        rw [hmod2 (2 * t - b) (by omega), hmod2 (t - a) (by omega)]
        split_ifs <;> omega
      · exact Sigma.ext (by dsimp; omega) (heq_of_eq (by dsimp; omega))
  -- 5. Conclude mod 2
  rw [hN_eq, hconj, invCount_conj_mod_two, hinvD]
  set q := t / 4
  have ht_mod : t = 4 * q + t % 4 := (Nat.div_add_mod t 4).symm
  rcases (show t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 by omega) with h | h | h | h
  · have ht_eq : t = 4 * q := by omega
    have hprod : t * (t + 1) = 2 * (2 * q * (4 * q + 1)) := by rw [ht_eq]; ring
    rw [hprod, Nat.mul_div_cancel_left _ (by norm_num)]
    have : 2 * q * (4 * q + 1) = 2 * (q * (4 * q + 1)) := by ring
    omega
  · have ht_eq : t = 4 * q + 1 := by omega
    have hprod : t * (t + 1) = 2 * ((4 * q + 1) * (2 * q + 1)) := by rw [ht_eq]; ring
    rw [hprod, Nat.mul_div_cancel_left _ (by norm_num)]
    have : (4 * q + 1) * (2 * q + 1) = 2 * (4 * q ^ 2 + 3 * q) + 1 := by ring
    omega
  · have ht_eq : t = 4 * q + 2 := by omega
    have hprod : t * (t + 1) = 2 * ((2 * q + 1) * (4 * q + 3)) := by rw [ht_eq]; ring
    rw [hprod, Nat.mul_div_cancel_left _ (by norm_num)]
    have : (2 * q + 1) * (4 * q + 3) = 2 * (4 * q ^ 2 + 5 * q + 1) + 1 := by ring
    omega
  · have ht_eq : t = 4 * q + 3 := by omega
    have hprod : t * (t + 1) = 2 * ((4 * q + 3) * (2 * q + 2)) := by rw [ht_eq]; ring
    rw [hprod, Nat.mul_div_cancel_left _ (by norm_num)]
    have : (4 * q + 3) * (2 * q + 2) = 2 * ((4 * q + 3) * (q + 1)) := by ring
    omega

/-! ### Part 4: Case `p % 4 = 1` -/

private lemma Rz_add_lt_sub_iff {p : ℕ} [NeZero p] (hodd : p % 2 = 1)
    {u v : ZMod p} (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) (huv' : u + v ≠ 0) :
    Rz (v + u) < Rz (v - u) ↔ (decide (u.val ≤ (p - 1) / 2) ≠ decide (v.val ≤ (p - 1) / 2)) := by
  have hp : 0 < p := NeZero.pos p
  have hu_pos : 0 < u.val := Nat.pos_of_ne_zero (fun h => hu ((ZMod.val_eq_zero u).mp h))
  have hv_pos : 0 < v.val := Nat.pos_of_ne_zero (fun h => hv ((ZMod.val_eq_zero v).mp h))
  have hu_lt : u.val < p := u.val_lt
  have hv_lt : v.val < p := v.val_lt
  have hne : u.val ≠ v.val := fun h => huv (ZMod.val_injective p h)
  have hsum_ne : u.val + v.val ≠ p := by
    intro hsum
    apply huv'
    rw [← ZMod.val_eq_zero, ZMod.val_add, hsum, Nat.mod_self]
  have hval_add : (v + u).val = if v.val + u.val < p then v.val + u.val else v.val + u.val - p := by
    rw [ZMod.val_add]
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
  have hval_sub : (v - u).val = if u.val ≤ v.val then v.val - u.val else p + v.val - u.val := by
    rw [sub_eq_add_neg, ZMod.val_add, neg_val_of_ne_zero hu]
    split_ifs with h
    · have : v.val + (p - u.val) = (v.val - u.val) + p := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · have : v.val + (p - u.val) = p + v.val - u.val := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
  simp only [Rz, hval_add, hval_sub, ne_eq, decide_eq_decide]
  split_ifs <;> omega

private lemma four_pair_mod_four {a b c d ra rc : ℕ}
    (hab : a < b) (hcd : c < d) (hac : a < c) (hbc : b ≠ c) (hbd : b ≠ d) (hRne : ra ≠ rc)
    (τ : ℕ → ℕ) (hτa : τ a = b) (hτb : τ b = a) (hτc : τ c = d) (hτd : τ d = c)
    (Rsq : ℕ → ℕ) (hRa : Rsq a = ra) (hRb : Rsq b = ra) (hRc : Rsq c = rc) (hRd : Rsq d = rc) :
    let mk : ℕ → ℕ → ℕ × ℕ := fun u v => (min u v, max u v)
    let F : Finset (ℕ × ℕ) := {mk a c, mk a d, mk b c, mk b d}
    (F.filter (fun xy => τ xy.2 < τ xy.1)).card % 4 =
    (2 * (F.filter (fun xy => Rsq xy.2 < Rsq xy.1)).card) % 4 := by
  intro mk F
  have h12 : mk a c ≠ mk a d := by dsimp [mk]; intro h; have := Prod.mk.inj h; omega
  have h13 : mk a c ≠ mk b c := by dsimp [mk]; intro h; have := Prod.mk.inj h; omega
  have h14 : mk a c ≠ mk b d := by dsimp [mk]; intro h; have := Prod.mk.inj h; omega
  have h23 : mk a d ≠ mk b c := by dsimp [mk]; intro h; have := Prod.mk.inj h; omega
  have h24 : mk a d ≠ mk b d := by dsimp [mk]; intro h; have := Prod.mk.inj h; omega
  have h34 : mk b c ≠ mk b d := by dsimp [mk]; intro h; have := Prod.mk.inj h; omega
  have hcard_filter : ∀ (P : ℕ × ℕ → Prop) [DecidablePred P],
      (F.filter P).card =
        (if P (mk a c) then 1 else 0) + (if P (mk a d) then 1 else 0) +
        (if P (mk b c) then 1 else 0) + (if P (mk b d) then 1 else 0) := by
    intro P _
    have hm1 : mk a c ∉ ({mk a d, mk b c, mk b d} : Finset (ℕ × ℕ)) := by simp [h12, h13, h14]
    have hm2 : mk a d ∉ ({mk b c, mk b d} : Finset (ℕ × ℕ)) := by simp [h23, h24]
    have hm3 : mk b c ∉ ({mk b d} : Finset (ℕ × ℕ)) := by simp [h34]
    rw [Finset.card_filter]
    dsimp only [F]
    rw [Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_insert hm3, Finset.sum_singleton]
    omega
  rw [hcard_filter, hcard_filter]
  have hmk_ac : mk a c = (a, c) := Prod.ext (min_eq_left (le_of_lt hac)) (max_eq_right (le_of_lt hac))
  have hmk_ad : mk a d = (a, d) :=
    Prod.ext (min_eq_left (le_of_lt (lt_trans hac hcd))) (max_eq_right (le_of_lt (lt_trans hac hcd)))
  rw [hmk_ac, hmk_ad]
  rcases lt_or_gt_of_ne hbc with hbc_lt | hcb_lt <;> rcases lt_or_gt_of_ne hbd with hbd_lt | hdb_lt
  · have hmk_bc : mk b c = (b, c) := Prod.ext (min_eq_left (le_of_lt hbc_lt)) (max_eq_right (le_of_lt hbc_lt))
    have hmk_bd : mk b d = (b, d) := Prod.ext (min_eq_left (le_of_lt hbd_lt)) (max_eq_right (le_of_lt hbd_lt))
    rw [hmk_bc, hmk_bd]
    simp only [hτa, hτb, hτc, hτd, hRa, hRb, hRc, hRd]
    split_ifs <;> omega
  · omega
  · have hmk_bc : mk b c = (c, b) := Prod.ext (min_eq_right (le_of_lt hcb_lt)) (max_eq_left (le_of_lt hcb_lt))
    have hmk_bd : mk b d = (b, d) := Prod.ext (min_eq_left (le_of_lt hbd_lt)) (max_eq_right (le_of_lt hbd_lt))
    rw [hmk_bc, hmk_bd]
    simp only [hτa, hτb, hτc, hτd, hRa, hRb, hRc, hRd]
    split_ifs <;> omega
  · have hmk_bc : mk b c = (c, b) := Prod.ext (min_eq_right (le_of_lt hcb_lt)) (max_eq_left (le_of_lt hcb_lt))
    have hmk_bd : mk b d = (d, b) := Prod.ext (min_eq_right (le_of_lt hdb_lt)) (max_eq_left (le_of_lt hdb_lt))
    rw [hmk_bc, hmk_bd]
    simp only [hτa, hτb, hτc, hτd, hRa, hRb, hRc, hRd]
    split_ifs <;> omega

private lemma inv_tau_eq_sq {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (s : ZMod p) (hs : s ^ 2 = -1) :
    let m := (p - 1) / 2
    let t := (p - 1) / 4
    let I := Finset.Icc 1 m
    let T := (I ×ˢ I).filter (fun xy => xy.1 < xy.2)
    let τ : ℕ → ℕ := fun x => Rz (s * (x : ZMod p))
    (T.filter (fun xy => τ xy.2 < τ xy.1)).card = t * t := by
  have : Fact p.Prime := ⟨hp⟩
  have hodd : p % 2 = 1 := by omega
  set m := (p - 1) / 2
  set t := (p - 1) / 4
  have hm_eq : m = 2 * t := by omega
  have hp_eq : p = 2 * m + 1 := by omega
  have hs_ne : s ≠ 0 := by
    intro h0; rw [h0, zero_pow (by norm_num)] at hs
    have h1 : (1 : ZMod p) = 0 := by simpa using congrArg Neg.neg hs.symm
    exact one_ne_zero h1
  have hcast_ne : ∀ x : ℕ, 1 ≤ x → x ≤ m → (x : ZMod p) ≠ 0 := by
    intro x h1 h2 h0
    have hdvd := (ZMod.natCast_eq_zero_iff x p).mp h0
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  let τ : ℕ → ℕ := fun x => Rz (s * (x : ZMod p))
  let ε : ℕ → Bool := fun x => decide ((s * (x : ZMod p)).val ≤ m)
  have hτ_mem : ∀ x, 1 ≤ x → x ≤ m → 1 ≤ τ x ∧ τ x ≤ m := fun x h1 h2 =>
    Rz_pos_and_le hodd (mul_ne_zero hs_ne (hcast_ne x h1 h2))
  have hτ_inv : ∀ x, 1 ≤ x → x ≤ m → τ (τ x) = x := by
    intro x h1 h2
    dsimp [τ]
    rcases Rz_cast_eq_or_neg (s * (x : ZMod p)) with h | h
    · rw [h, ← mul_assoc, ← sq, hs, neg_one_mul, Rz_neg, Rz_natCast_of_le h2]
    · rw [h, mul_neg, ← mul_assoc, ← sq, hs, neg_one_mul, neg_neg, Rz_natCast_of_le h2]
  have hε_τ : ∀ x, 1 ≤ x → x ≤ m → ε (τ x) = !ε x := by
    intro x h1 h2
    dsimp [ε, τ]
    have hxlt : x < p := by omega
    have hval_x : (x : ZMod p).val = x := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hxlt]
    have hxne := hcast_ne x h1 h2
    have hval_negx : (-(x : ZMod p)).val = p - x := by rw [neg_val_of_ne_zero hxne, hval_x]
    by_cases hle : (s * (x : ZMod p)).val ≤ m
    · have hRz : Rz (s * (x : ZMod p)) = (s * (x : ZMod p)).val := by
        simp only [Rz]; omega
      have hmul : s * (Rz (s * (x : ZMod p)) : ZMod p) = -(x : ZMod p) := by
        rw [hRz, ZMod.natCast_zmod_val, ← mul_assoc, ← sq, hs, neg_one_mul]
      rw [hmul, hval_negx]
      have hgt : ¬ p - x ≤ m := by omega
      simp [hle, hgt]
    · have hlt_sx : (s * (x : ZMod p)).val < p := (s * (x : ZMod p)).val_lt
      have hRz : Rz (s * (x : ZMod p)) = p - (s * (x : ZMod p)).val := by
        simp only [Rz]; omega
      have hcast_Rz : (Rz (s * (x : ZMod p)) : ZMod p) = -(s * (x : ZMod p)) := by
        rw [hRz, Nat.cast_sub (le_of_lt hlt_sx), ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
      have hmul : s * (Rz (s * (x : ZMod p)) : ZMod p) = (x : ZMod p) := by
        rw [hcast_Rz, mul_neg, ← mul_assoc, ← sq, hs, neg_one_mul, neg_neg]
      rw [hmul, hval_x]
      simp [hle, h2]
  let I := Finset.Icc 1 m
  let Pset := I.filter (fun x => ε x = true)
  let Mset := I.filter (fun x => ε x = false)
  have hP_eq_M : Pset.card = Mset.card := by
    apply Finset.card_bij (fun x _ => τ x)
    · intro x hx
      simp only [Pset, Mset, I, Finset.mem_filter, Finset.mem_Icc] at hx ⊢
      exact ⟨hτ_mem x hx.1.1 hx.1.2, by rw [hε_τ x hx.1.1 hx.1.2, hx.2]; rfl⟩
    · intro x hx y hy hxy
      simp only [Pset, I, Finset.mem_filter, Finset.mem_Icc] at hx hy
      have := congrArg τ hxy
      rwa [hτ_inv x hx.1.1 hx.1.2, hτ_inv y hy.1.1 hy.1.2] at this
    · intro y hy
      simp only [Pset, Mset, I, Finset.mem_filter, Finset.mem_Icc] at hy ⊢
      refine ⟨τ y, ⟨hτ_mem y hy.1.1 hy.1.2, ?_⟩, hτ_inv y hy.1.1 hy.1.2⟩
      rw [hε_τ y hy.1.1 hy.1.2, hy.2]; rfl
  have hP_plus_M : Pset.card + Mset.card = m := by
    have hdisj : Disjoint Pset Mset := by
      rw [Finset.disjoint_filter]; intro x _ h1 h2; rw [h1] at h2; exact Bool.noConfusion h2
    have hunion : Pset ∪ Mset = I := by
      ext x; simp only [Pset, Mset, Finset.mem_union, Finset.mem_filter]
      cases ε x <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
    simp [I]
  have hP_card : Pset.card = t := by omega
  have hM_card : Mset.card = t := by omega
  let T := (I ×ˢ I).filter (fun xy => xy.1 < xy.2)
  let T_inv := T.filter (fun xy => τ xy.2 < τ xy.1)
  let T_eps := T.filter (fun xy => ε xy.1 ≠ ε xy.2)
  have hinv_eq_eps : T_inv.card = T_eps.card := by
    symm
    apply Finset.card_bij (fun xy _ => (xy.2 - xy.1, min (xy.1 + xy.2) (p - (xy.1 + xy.2))))
    · intro ⟨x, y⟩ hxy
      simp only [T_eps, T, I, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hxy
      rcases hxy with ⟨⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, hlt⟩, heps⟩
      simp only [T_inv, T, I, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      refine ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩, ?_⟩
      set u : ZMod p := s * (x : ZMod p)
      set v : ZMod p := s * (y : ZMod p)
      have h1 : τ (y - x) = Rz (v - u) := by
        dsimp [τ, u, v]; rw [Nat.cast_sub (le_of_lt hlt), mul_sub]
      have h2 : τ (min (x + y) (p - (x + y))) = Rz (v + u) := by
        have hsum_lt : x + y < p := by omega
        have hmin_eq : min (x + y) (p - (x + y)) = Rz ((x + y : ℕ) : ZMod p) := by
          rw [Rz, ZMod.val_natCast, Nat.mod_eq_of_lt hsum_lt]
        dsimp [τ, u, v]; rw [hmin_eq]
        rcases Rz_cast_eq_or_neg ((x + y : ℕ) : ZMod p) with h | h
        · rw [h, Nat.cast_add, mul_add, add_comm]
        · rw [h, mul_neg, Rz_neg, Nat.cast_add, mul_add, add_comm]
      rw [h1, h2]
      have hu_ne : u ≠ 0 := mul_ne_zero hs_ne (hcast_ne x hx1 hx2)
      have hv_ne : v ≠ 0 := mul_ne_zero hs_ne (hcast_ne y hy1 hy2)
      have huv : u ≠ v := by
        intro h
        have hxy_z : (x : ZMod p) = (y : ZMod p) := mul_left_cancel₀ hs_ne h
        have hval := congrArg ZMod.val hxy_z
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)] at hval
        omega
      have huv' : u + v ≠ 0 := by
        intro h
        have hsum0 : ((x + y : ℕ) : ZMod p) = 0 := by
          apply mul_left_cancel₀ hs_ne
          rw [mul_zero, Nat.cast_add, mul_add]; exact h
        have hdvd := (ZMod.natCast_eq_zero_iff (x + y) p).mp hsum0
        have := Nat.le_of_dvd (by omega) hdvd
        omega
      rw [Rz_add_lt_sub_iff hodd hu_ne hv_ne huv huv']
      exact heps
    · intro ⟨x1, y1⟩ h1 ⟨x2, y2⟩ h2 heq
      simp only [T_eps, T, I, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h1 h2
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext (by omega) (by omega)
    · intro ⟨X, Y⟩ hXY
      simp only [T_inv, T, I, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hXY
      rcases hXY with ⟨⟨⟨⟨hX1, hX2⟩, ⟨hY1, hY2⟩⟩, hXYlt⟩, hτlt⟩
      let x := if X % 2 = Y % 2 then (Y - X) / 2 else (p - Y - X) / 2
      let y := if X % 2 = Y % 2 then (Y + X) / 2 else (p - Y + X) / 2
      have hx1 : 1 ≤ x := by dsimp [x]; split_ifs <;> omega
      have hx2 : x ≤ m := by dsimp [x]; split_ifs <;> omega
      have hy1 : 1 ≤ y := by dsimp [y]; split_ifs <;> omega
      have hy2 : y ≤ m := by dsimp [y]; split_ifs <;> omega
      have hlt : x < y := by dsimp [x, y]; split_ifs <;> omega
      have hΦ1 : y - x = X := by dsimp [x, y]; split_ifs <;> omega
      have hΦ2 : min (x + y) (p - (x + y)) = Y := by dsimp [x, y]; split_ifs <;> omega
      refine ⟨(x, y), ?_, Prod.ext hΦ1 hΦ2⟩
      simp only [T_eps, T, I, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      refine ⟨⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, hlt⟩, ?_⟩
      set u : ZMod p := s * (x : ZMod p)
      set v : ZMod p := s * (y : ZMod p)
      have h1 : τ X = Rz (v - u) := by
        rw [← hΦ1]; dsimp [τ, u, v]; rw [Nat.cast_sub (le_of_lt hlt), mul_sub]
      have h2 : τ Y = Rz (v + u) := by
        rw [← hΦ2]
        have hsum_lt : x + y < p := by omega
        have hmin_eq : min (x + y) (p - (x + y)) = Rz ((x + y : ℕ) : ZMod p) := by
          rw [Rz, ZMod.val_natCast, Nat.mod_eq_of_lt hsum_lt]
        dsimp [τ, u, v]; rw [hmin_eq]
        rcases Rz_cast_eq_or_neg ((x + y : ℕ) : ZMod p) with h | h
        · rw [h, Nat.cast_add, mul_add, add_comm]
        · rw [h, mul_neg, Rz_neg, Nat.cast_add, mul_add, add_comm]
      rw [h1, h2] at hτlt
      have hu_ne : u ≠ 0 := mul_ne_zero hs_ne (hcast_ne x hx1 hx2)
      have hv_ne : v ≠ 0 := mul_ne_zero hs_ne (hcast_ne y hy1 hy2)
      have huv : u ≠ v := by
        intro h
        have hxy_z : (x : ZMod p) = (y : ZMod p) := mul_left_cancel₀ hs_ne h
        have hval := congrArg ZMod.val hxy_z
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)] at hval
        omega
      have huv' : u + v ≠ 0 := by
        intro h
        have hsum0 : ((x + y : ℕ) : ZMod p) = 0 := by
          apply mul_left_cancel₀ hs_ne
          rw [mul_zero, Nat.cast_add, mul_add]; exact h
        have hdvd := (ZMod.natCast_eq_zero_iff (x + y) p).mp hsum0
        have := Nat.le_of_dvd (by omega) hdvd
        omega
      exact (Rz_add_lt_sub_iff hodd hu_ne hv_ne huv huv').mp hτlt
  have heps_card : T_eps.card = t * t := by
    have hpm : Pset.card * Mset.card = t * t := by rw [hP_card, hM_card]
    rw [← hpm, ← Finset.card_product]
    symm
    apply Finset.card_bij (fun uv _ => (min uv.1 uv.2, max uv.1 uv.2))
    · intro ⟨u, v⟩ huv
      simp only [Pset, Mset, I, Finset.mem_product, Finset.mem_filter, Finset.mem_Icc] at huv
      have hne : u ≠ v := by intro h; rw [h, huv.2.2] at huv; exact Bool.noConfusion huv.1.2
      simp only [T_eps, T, I, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      rcases lt_or_gt_of_ne hne with h | h
      · rw [min_eq_left (le_of_lt h), max_eq_right (le_of_lt h)]
        exact ⟨⟨⟨huv.1.1, huv.2.1⟩, h⟩, by rw [huv.1.2, huv.2.2]; decide⟩
      · rw [min_eq_right (le_of_lt h), max_eq_left (le_of_lt h)]
        exact ⟨⟨⟨huv.2.1, huv.1.1⟩, h⟩, by rw [huv.2.2, huv.1.2]; decide⟩
    · intro ⟨u1, v1⟩ h1 ⟨u2, v2⟩ h2 heq
      simp only [Pset, Mset, I, Finset.mem_product, Finset.mem_filter, Finset.mem_Icc] at h1 h2
      simp only [Prod.mk.injEq] at heq
      have hne1 : u1 ≠ v1 := by intro h; rw [h, h1.2.2] at h1; exact Bool.noConfusion h1.1.2
      have hne2 : u2 ≠ v2 := by intro h; rw [h, h2.2.2] at h2; exact Bool.noConfusion h2.1.2
      rcases lt_or_gt_of_ne hne1 with ha | ha <;> rcases lt_or_gt_of_ne hne2 with hb | hb
      · rw [min_eq_left (le_of_lt ha), max_eq_right (le_of_lt ha),
            min_eq_left (le_of_lt hb), max_eq_right (le_of_lt hb)] at heq
        exact Prod.ext heq.1 heq.2
      · rw [min_eq_left (le_of_lt ha), max_eq_right (le_of_lt ha),
            min_eq_right (le_of_lt hb), max_eq_left (le_of_lt hb)] at heq
        rw [← heq.1, h1.1.2] at h2; exact Bool.noConfusion h2.2.2
      · rw [min_eq_right (le_of_lt ha), max_eq_left (le_of_lt ha),
            min_eq_left (le_of_lt hb), max_eq_right (le_of_lt hb)] at heq
        rw [heq.1, h2.1.2] at h1; exact Bool.noConfusion h1.2.2
      · rw [min_eq_right (le_of_lt ha), max_eq_left (le_of_lt ha),
            min_eq_right (le_of_lt hb), max_eq_left (le_of_lt hb)] at heq
        exact Prod.ext heq.2 heq.1
    · intro ⟨x, y⟩ hxy
      simp only [T_eps, T, I, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hxy
      rcases hxy with ⟨⟨⟨hx, hy⟩, hlt⟩, heps⟩
      cases hεx : ε x <;> cases hεy : ε y
      · rw [hεx, hεy] at heps; exact absurd rfl heps
      · refine ⟨(y, x), ?_, Prod.ext (min_eq_right (le_of_lt hlt)) (max_eq_left (le_of_lt hlt))⟩
        simp only [Pset, Mset, I, Finset.mem_product, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hy, hεy⟩, ⟨hx, hεx⟩⟩
      · refine ⟨(x, y), ?_, Prod.ext (min_eq_left (le_of_lt hlt)) (max_eq_right (le_of_lt hlt))⟩
        simp only [Pset, Mset, I, Finset.mem_product, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hx, hεx⟩, ⟨hy, hεy⟩⟩
      · rw [hεx, hεy] at heps; exact absurd rfl heps
  exact hinv_eq_eps.trans heps_card

private lemma case_mod_four_eq_one {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    N p % 2 = ((p + 1) / 8) % 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hodd : p % 2 = 1 := by omega
  set m := (p - 1) / 2 with hm_def
  set t := (p - 1) / 4 with ht_def
  have hm_eq : m = 2 * t := by omega
  have hp_eq : p = 2 * m + 1 := by omega
  have ht_pos : 0 < t := by have := hp.two_le; omega
  -- 1. Choose s : ZMod p with s^2 = -1
  obtain ⟨s, hs'⟩ : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
  have hs : s ^ 2 = -1 := by rw [sq, ← hs']
  have hs_ne : s ≠ 0 := by
    intro h0; rw [h0, zero_pow (by norm_num)] at hs
    have h1 : (1 : ZMod p) = 0 := by simpa using congrArg Neg.neg hs.symm
    exact one_ne_zero h1
  have h1_ne_neg1 : (1 : ZMod p) ≠ -1 := by
    intro h
    have h2 : (2 : ZMod p) = 0 := by
      calc (2 : ZMod p) = 1 + 1 := by ring
        _ = 1 + -1 := by rw [← h]
        _ = 0 := add_neg_cancel 1
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    have := Nat.le_of_dvd (by norm_num) hdvd
    omega
  -- Helper: nonzero cast for x ∈ [1, m]
  have hcast_ne : ∀ x : ℕ, 1 ≤ x → x ≤ m → (x : ZMod p) ≠ 0 := by
    intro x h1 h2 h0
    have hdvd := (ZMod.natCast_eq_zero_iff x p).mp h0
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  -- 2. Define involution τ
  let τ : ℕ → ℕ := fun x => Rz (s * (x : ZMod p))
  have hτ_mem : ∀ x, 1 ≤ x → x ≤ m → 1 ≤ τ x ∧ τ x ≤ m := fun x h1 h2 =>
    Rz_pos_and_le hodd (mul_ne_zero hs_ne (hcast_ne x h1 h2))
  have hτ_inv : ∀ x, 1 ≤ x → x ≤ m → τ (τ x) = x := by
    intro x h1 h2
    dsimp [τ]
    rcases Rz_cast_eq_or_neg (s * (x : ZMod p)) with h | h
    · rw [h, ← mul_assoc, ← sq, hs, neg_one_mul, Rz_neg, Rz_natCast_of_le h2]
    · rw [h, mul_neg, ← mul_assoc, ← sq, hs, neg_one_mul, neg_neg, Rz_natCast_of_le h2]
  have hτ_ne : ∀ x, 1 ≤ x → x ≤ m → τ x ≠ x := by
    intro x h1 h2 heq
    have hR : Rz (s * (x : ZMod p)) = Rz (x : ZMod p) := by
      rw [Rz_natCast_of_le h2]; exact heq
    rw [Rz_eq_iff] at hR
    have hxne := hcast_ne x h1 h2
    rcases hR with h | h
    · have hs1 : s = 1 := mul_right_cancel₀ hxne (by simpa using h)
      rw [hs1, one_pow] at hs
      exact h1_ne_neg1 hs
    · have hs1 : s = -1 := mul_right_cancel₀ hxne (by simpa using h)
      rw [hs1, neg_one_sq] at hs
      exact h1_ne_neg1 hs
  have hτ_sq : ∀ x, R (τ x ^ 2) p = R (x ^ 2) p := by
    intro x
    rw [R_eq_Rz, R_eq_Rz]
    push_cast
    dsimp [τ]
    rw [Rz_cast_sq, mul_pow, hs, neg_one_mul, Rz_neg]
  have hR_sq_eq : ∀ x y, 1 ≤ x → x ≤ m → 1 ≤ y → y ≤ m →
      (R (x ^ 2) p = R (y ^ 2) p ↔ y = x ∨ y = τ x) := by
    intro x y hx1 hx2 hy1 hy2
    constructor
    · intro h
      rw [R_eq_Rz, R_eq_Rz, Rz_eq_iff] at h
      push_cast at h
      rcases h with hsq | hneg
      · left
        have hpm := sq_eq_sq_iff_eq_or_eq_neg.mp hsq
        have hR : Rz (x : ZMod p) = Rz (y : ZMod p) := Rz_eq_iff.mpr hpm
        rw [Rz_natCast_of_le hx2, Rz_natCast_of_le hy2] at hR
        exact hR.symm
      · right
        have hsq2 : (y : ZMod p) ^ 2 = (s * (x : ZMod p)) ^ 2 := by
          rw [mul_pow, hs, neg_one_mul]; exact neg_eq_iff_eq_neg.mp hneg.symm
        have hpm := sq_eq_sq_iff_eq_or_eq_neg.mp hsq2
        have hR : Rz (y : ZMod p) = Rz (s * (x : ZMod p)) := Rz_eq_iff.mpr hpm
        rw [Rz_natCast_of_le hy2] at hR
        exact hR
    · rintro (rfl | rfl)
      · rfl
      · exact (hτ_sq x).symm
  -- 3. inv(τ) = t * t (via standalone lemma)
  let I := Finset.Icc 1 m
  let T := (I ×ˢ I).filter (fun xy => xy.1 < xy.2)
  let T_inv := T.filter (fun xy => τ xy.2 < τ xy.1)
  have hinv_card : T_inv.card = t * t := inv_tau_eq_sq hp hp4 s hs
  -- 4. Orbit decomposition: T_inv.card = t + T_inv_diff.card, and T_inv_diff.card ≡ 2 * N p (mod 4)
  let A := I.filter (fun x => x < τ x)
  let B := I.filter (fun x => τ x < x)
  have hA_eq_B : A.card = B.card := by
    apply Finset.card_bij (fun x _ => τ x)
    · intro x hx
      simp only [A, B, I, Finset.mem_filter, Finset.mem_Icc] at hx ⊢
      exact ⟨hτ_mem x hx.1.1 hx.1.2, by rw [hτ_inv x hx.1.1 hx.1.2]; exact hx.2⟩
    · intro x hx y hy hxy
      simp only [A, I, Finset.mem_filter, Finset.mem_Icc] at hx hy
      have := congrArg τ hxy
      rwa [hτ_inv x hx.1.1 hx.1.2, hτ_inv y hy.1.1 hy.1.2] at this
    · intro y hy
      simp only [A, B, I, Finset.mem_filter, Finset.mem_Icc] at hy ⊢
      exact ⟨τ y, ⟨hτ_mem y hy.1.1 hy.1.2, by rw [hτ_inv y hy.1.1 hy.1.2]; exact hy.2⟩,
        hτ_inv y hy.1.1 hy.1.2⟩
  have hA_plus_B : A.card + B.card = m := by
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_filter]; intro x _ h1 h2; omega
    have hunion : A ∪ B = I := by
      ext x; simp only [A, B, I, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        rcases lt_or_gt_of_ne (hτ_ne x h.1 h.2) with hlt | hgt
        · right; exact ⟨h, hlt⟩
        · left; exact ⟨h, hgt⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
    simp [I]
  have hA_card : A.card = t := by omega
  let orb : ℕ → ℕ := fun x => min x (τ x)
  have horb_mem : ∀ x, 1 ≤ x → x ≤ m → orb x ∈ A := by
    intro x h1 h2
    simp only [A, I, Finset.mem_filter, Finset.mem_Icc, orb]
    rcases lt_or_gt_of_ne (hτ_ne x h1 h2) with hlt | hgt
    · rw [min_eq_right (le_of_lt hlt), hτ_inv x h1 h2]
      exact ⟨hτ_mem x h1 h2, hlt⟩
    · rw [min_eq_left (le_of_lt hgt)]
      exact ⟨⟨h1, h2⟩, hgt⟩
  have horb_eq : ∀ x, 1 ≤ x → x ≤ m → x = orb x ∨ x = τ (orb x) := by
    intro x h1 h2
    dsimp [orb]
    rcases lt_or_gt_of_ne (hτ_ne x h1 h2) with hlt | hgt
    · right; rw [min_eq_right (le_of_lt hlt), hτ_inv x h1 h2]
    · left; rw [min_eq_left (le_of_lt hgt)]
  have horb_of_A : ∀ a ∈ A, orb a = a ∧ orb (τ a) = a := by
    intro a ha
    simp only [A, I, Finset.mem_filter, Finset.mem_Icc] at ha
    constructor
    · simp [orb, le_of_lt ha.2]
    · simp [orb, hτ_inv a ha.1.1 ha.1.2, le_of_lt ha.2]
  -- Split T_inv into same-orbit (size t) and diff-orbit
  let T_inv_same := T_inv.filter (fun xy => orb xy.1 = orb xy.2)
  let T_inv_diff := T_inv.filter (fun xy => orb xy.1 ≠ orb xy.2)
  have hT_inv_split : T_inv.card = T_inv_same.card + T_inv_diff.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext xy; simp only [T_inv_same, T_inv_diff, Finset.mem_union, Finset.mem_filter]
      by_cases h : orb xy.1 = orb xy.2 <;> simp [h]
    · rw [Finset.disjoint_filter]; intro _ _ h1 h2; exact h2 h1
  have hsame_card : T_inv_same.card = t := by
    rw [← hA_card]
    symm
    apply Finset.card_bij (fun a _ => (a, τ a))
    · intro a ha
      simp only [A, I, Finset.mem_filter, Finset.mem_Icc] at ha
      simp only [T_inv_same, T_inv, T, I, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      refine ⟨⟨⟨⟨ha.1, hτ_mem a ha.1.1 ha.1.2⟩, ha.2⟩, ?_⟩, ?_⟩
      · rw [hτ_inv a ha.1.1 ha.1.2]; exact ha.2
      · have hA_mem : a ∈ A := by simp [A, I, ha]
        rw [(horb_of_A a hA_mem).1, (horb_of_A a hA_mem).2]
    · intro a _ b _ hab; exact (Prod.mk.inj hab).1
    · intro ⟨x, y⟩ hxy
      simp only [T_inv_same, T_inv, T, I, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hxy
      rcases hxy with ⟨⟨⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, hlt⟩, _⟩, horb⟩
      have hx_or := horb_eq x hx1 hx2
      have hy_or := horb_eq y hy1 hy2
      rw [← horb] at hy_or
      rcases hx_or with hx | hx <;> rcases hy_or with hy | hy
      · omega
      · refine ⟨x, ?_, Prod.ext rfl (by rw [← hx] at hy; exact hy.symm)⟩
        simp only [A, I, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hx1, hx2⟩, by rw [← hx] at hy; omega⟩
      · have hA_ox := horb_mem x hx1 hx2
        simp only [A, I, Finset.mem_filter, Finset.mem_Icc] at hA_ox
        omega
      · omega
  -- Define T_N (with N p = T_N.card) and fiber map onto T_A
  let T_N := T.filter (fun xy => R (xy.2 ^ 2) p < R (xy.1 ^ 2) p)
  have hN_card : N p = T_N.card := by
    rw [N_eq_Icc_card hp hp2]
    congr 1; ext xy
    simp only [T_N, T, I, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    tauto
  let T_A := (A ×ˢ A).filter (fun ac => ac.1 < ac.2)
  let fpair : ℕ × ℕ → ℕ × ℕ := fun xy => (min (orb xy.1) (orb xy.2), max (orb xy.1) (orb xy.2))
  have hmaps_inv : ∀ xy ∈ T_inv_diff, fpair xy ∈ T_A := by
    intro ⟨x, y⟩ hxy
    simp only [T_inv_diff, T_inv, T, I, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hxy
    rcases hxy with ⟨⟨⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, _⟩, _⟩, hne⟩
    simp only [T_A, Finset.mem_filter, Finset.mem_product, fpair]
    rcases lt_or_gt_of_ne hne with h | h
    · rw [min_eq_left (le_of_lt h), max_eq_right (le_of_lt h)]
      exact ⟨⟨horb_mem x hx1 hx2, horb_mem y hy1 hy2⟩, h⟩
    · rw [min_eq_right (le_of_lt h), max_eq_left (le_of_lt h)]
      exact ⟨⟨horb_mem y hy1 hy2, horb_mem x hx1 hx2⟩, h⟩
  have hmaps_N : ∀ xy ∈ T_N, fpair xy ∈ T_A := by
    intro ⟨x, y⟩ hxy
    simp only [T_N, T, I, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hxy
    rcases hxy with ⟨⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, hlt⟩, hRlt⟩
    have hne : orb x ≠ orb y := by
      intro heq
      have hx_or := horb_eq x hx1 hx2
      have hy_or := horb_eq y hy1 hy2
      rw [← heq] at hy_or
      have hReq : R (x ^ 2) p = R (y ^ 2) p := by
        rcases hx_or with hx | hx <;> rcases hy_or with hy | hy
        · rw [hx, hy]
        · rw [hx, hy, hτ_sq]
        · rw [hx, hy, hτ_sq]
        · rw [hx, hy]
      omega
    simp only [T_A, Finset.mem_filter, Finset.mem_product, fpair]
    rcases lt_or_gt_of_ne hne with h | h
    · rw [min_eq_left (le_of_lt h), max_eq_right (le_of_lt h)]
      exact ⟨⟨horb_mem x hx1 hx2, horb_mem y hy1 hy2⟩, h⟩
    · rw [min_eq_right (le_of_lt h), max_eq_left (le_of_lt h)]
      exact ⟨⟨horb_mem y hy1 hy2, horb_mem x hx1 hx2⟩, h⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps_inv] at hT_inv_split
  have hN_sum : N p = ∑ ac ∈ T_A, (T_N.filter (fun xy => fpair xy = ac)).card := by
    rw [hN_card, Finset.card_eq_sum_card_fiberwise hmaps_N]
  -- Compare fibers mod 4 for each (a, c) ∈ T_A!
  have hfiber_mod : ∀ ac ∈ T_A,
      (T_inv_diff.filter (fun xy => fpair xy = ac)).card % 4 =
      (2 * (T_N.filter (fun xy => fpair xy = ac)).card) % 4 := by
    intro ⟨a, c⟩ hac
    simp only [T_A, A, I, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hac
    rcases hac with ⟨⟨⟨⟨ha1, ha2⟩, hab⟩, ⟨⟨hc1, hc2⟩, hcd⟩⟩, hac_lt⟩
    set b := τ a
    set d := τ c
    have hb_mem := hτ_mem a ha1 ha2
    have hd_mem := hτ_mem c hc1 hc2
    have hτa : τ a = b := rfl
    have hτc : τ c = d := rfl
    have hτb : τ b = a := hτ_inv a ha1 ha2
    have hτd : τ d = c := hτ_inv c hc1 hc2
    have hA_a : a ∈ A := by
      simp only [A, I, Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨ha1, ha2⟩, hab⟩
    have hA_c : c ∈ A := by
      simp only [A, I, Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨hc1, hc2⟩, hcd⟩
    have horb_a : orb a = a := (horb_of_A a hA_a).1
    have horb_b : orb b = a := (horb_of_A a hA_a).2
    have horb_c : orb c = c := (horb_of_A c hA_c).1
    have horb_d : orb d = c := (horb_of_A c hA_c).2
    have hbc : b ≠ c := by
      intro h; have := congrArg orb h; rw [horb_b, horb_c] at this; omega
    have hbd : b ≠ d := by
      intro h; have := congrArg orb h; rw [horb_b, horb_d] at this; omega
    have hRne : R (a ^ 2) p ≠ R (c ^ 2) p := by
      intro h
      rw [hR_sq_eq a c ha1 ha2 hc1 hc2] at h
      rcases h with h | h <;> omega
    have hRb : R (b ^ 2) p = R (a ^ 2) p := hτ_sq a
    have hRd : R (d ^ 2) p = R (c ^ 2) p := hτ_sq c
    -- Explicit 4-element fiber F = {mk a c, mk a d, mk b c, mk b d}
    let mk : ℕ → ℕ → ℕ × ℕ := fun u v => (min u v, max u v)
    let F : Finset (ℕ × ℕ) := {mk a c, mk a d, mk b c, mk b d}
    have hF_eq : T.filter (fun xy => fpair xy = (a, c)) = F := by
      ext ⟨x, y⟩
      simp only [F, T, I, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, hlt⟩, hfp⟩
        dsimp [fpair] at hfp
        have hox_oy : (orb x = a ∧ orb y = c) ∨ (orb x = c ∧ orb y = a) := by
          rcases le_total (orb x) (orb y) with h | h
          · rw [min_eq_left h, max_eq_right h] at hfp; left; exact Prod.mk.inj hfp
          · rw [min_eq_right h, max_eq_left h] at hfp
            right; exact ⟨(Prod.mk.inj hfp).2, (Prod.mk.inj hfp).1⟩
        have hx_or := horb_eq x hx1 hx2
        have hy_or := horb_eq y hy1 hy2
        rcases hox_oy with ⟨hox, hoy⟩ | ⟨hox, hoy⟩
        · rw [hox, hτa] at hx_or; rw [hoy, hτc] at hy_or
          rcases hx_or with rfl | rfl <;> rcases hy_or with rfl | rfl <;>
            simp [mk, min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
        · rw [hox, hτc] at hx_or; rw [hoy, hτa] at hy_or
          rcases hx_or with rfl | rfl <;> rcases hy_or with rfl | rfl <;>
            simp [mk, min_eq_right (le_of_lt hlt), max_eq_left (le_of_lt hlt)]
      · rintro (h | h | h | h) <;> (have h' := Prod.mk.inj h; rcases h' with ⟨rfl, rfl⟩)
        · refine ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩, ?_⟩
          simp [fpair, min_eq_left (le_of_lt hac_lt), max_eq_right (le_of_lt hac_lt),
            horb_a, horb_c]
        · have had : a < d := lt_trans hac_lt hcd
          refine ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩, ?_⟩
          simp [fpair, min_eq_left (le_of_lt had), max_eq_right (le_of_lt had),
            horb_a, horb_d, min_eq_left (le_of_lt hac_lt), max_eq_right (le_of_lt hac_lt)]
        · rcases lt_or_gt_of_ne hbc with h | h
          · refine ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩, ?_⟩
            simp [fpair, min_eq_left (le_of_lt h), max_eq_right (le_of_lt h),
              horb_b, horb_c, min_eq_left (le_of_lt hac_lt), max_eq_right (le_of_lt hac_lt)]
          · refine ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩, ?_⟩
            simp [fpair, min_eq_right (le_of_lt h), max_eq_left (le_of_lt h),
              horb_b, horb_c, min_eq_right (le_of_lt hac_lt), max_eq_left (le_of_lt hac_lt)]
        · rcases lt_or_gt_of_ne hbd with h | h
          · refine ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩, ?_⟩
            simp [fpair, min_eq_left (le_of_lt h), max_eq_right (le_of_lt h),
              horb_b, horb_d, min_eq_left (le_of_lt hac_lt), max_eq_right (le_of_lt hac_lt)]
          · refine ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩, ?_⟩
            simp [fpair, min_eq_right (le_of_lt h), max_eq_left (le_of_lt h),
              horb_b, horb_d, min_eq_right (le_of_lt hac_lt), max_eq_left (le_of_lt hac_lt)]
    have hinv_F : T_inv_diff.filter (fun xy => fpair xy = (a, c)) =
        F.filter (fun xy => τ xy.2 < τ xy.1) := by
      rw [← hF_eq]
      ext xy
      simp only [T_inv_diff, T_inv, Finset.mem_filter]
      constructor
      · rintro ⟨⟨⟨hT, hτ⟩, _⟩, hfp⟩; exact ⟨⟨hT, hfp⟩, hτ⟩
      · rintro ⟨⟨hT, hfp⟩, hτ⟩
        have hne : orb xy.1 ≠ orb xy.2 := by
          intro h; dsimp [fpair] at hfp; rw [h, min_self, max_self] at hfp
          have := Prod.mk.inj hfp; omega
        exact ⟨⟨⟨hT, hτ⟩, hne⟩, hfp⟩
    have hN_F : T_N.filter (fun xy => fpair xy = (a, c)) =
        F.filter (fun xy => R (xy.2 ^ 2) p < R (xy.1 ^ 2) p) := by
      rw [← hF_eq]
      ext xy
      simp only [T_N, Finset.mem_filter]
      exact ⟨fun ⟨⟨hT, hR⟩, hfp⟩ => ⟨⟨hT, hfp⟩, hR⟩, fun ⟨⟨hT, hfp⟩, hR⟩ => ⟨⟨hT, hR⟩, hfp⟩⟩
    rw [hinv_F, hN_F]
    exact four_pair_mod_four hab hcd hac_lt hbc hbd hRne τ hτa hτb hτc hτd
      (fun u => R (u ^ 2) p) rfl hRb rfl hRd
  -- Sum mod 4 and conclude!
  have hsum_mod : (∑ ac ∈ T_A, (T_inv_diff.filter (fun xy => fpair xy = ac)).card) % 4 =
      (2 * N p) % 4 := by
    rw [hN_sum, Finset.mul_sum]
    conv_lhs => rw [Finset.sum_nat_mod]
    conv_rhs => rw [Finset.sum_nat_mod]
    congr 1
    exact Finset.sum_congr rfl hfiber_mod
  rw [hinv_card, hsame_card] at hT_inv_split
  set S := ∑ ac ∈ T_A, (T_inv_diff.filter (fun xy => fpair xy = ac)).card
  have hS_eq : t * t = t + S := hT_inv_split
  set q := t / 4
  have ht_mod : t = 4 * q + t % 4 := (Nat.div_add_mod t 4).symm
  have ht2 : t * t = 4 * (4 * q ^ 2 + 2 * q * (t % 4)) + (t % 4) * (t % 4) := by
    have := ht_mod; calc t * t = (4 * q + t % 4) * (4 * q + t % 4) := by rw [← this]
      _ = 4 * (4 * q ^ 2 + 2 * q * (t % 4)) + (t % 4) * (t % 4) := by ring
  rcases (show t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 by omega) with h | h | h | h <;>
    (rw [h] at ht2; omega)

end A9A319480

theorem OMA.solution : OMA.R_oeis_a319882_R1.H1 := by
  intro p hp hp4
  have hp2 : p ≠ 2 := by omega
  have key : A9A319480.N p % 2 = ((p + 1) / 8) % 2 :=
    A9A319480.case_mod_four_eq_one hp hp4
  rw [A9A319480.N_eq_Icc_card hp hp2] at key
  exact key
