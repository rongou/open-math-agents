import OMAReductions.R_oeis_a330718_R1

-- Credit: @longvvy

open Finset OMA.S_oeis_a330718 OMA.R_oeis_a330718_R1

section Helpers

private lemma pow_dvd_num_iff_local {p k : ℕ} [Fact p.Prime] {x : ℚ} (hk : 0 < k) :
    (p : ℤ) ^ k ∣ x.num ↔ x = 0 ∨ (k : ℤ) ≤ padicValRat p x := by
  by_cases h0 : x = 0
  · simp [h0]
  have hn0 : x.num.natAbs ≠ 0 := by simpa using (Rat.num_ne_zero.mpr h0)
  rw [or_iff_right h0, padicValRat_def, padicValInt]
  constructor
  · intro hd
    have hdNat : p ^ k ∣ x.num.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hd
    have hpn : p ∣ x.num.natAbs := (dvd_pow_self p hk.ne').trans hdNat
    have hpd : ¬ p ∣ x.den := by
      intro hpd
      have hg := Nat.dvd_gcd hpn hpd
      rw [show x.num.natAbs.gcd x.den = 1 from x.reduced] at hg
      exact (Fact.out : p.Prime).not_dvd_one hg
    rw [padicValNat.eq_zero_of_not_dvd hpd, Nat.cast_zero, sub_zero]
    exact_mod_cast (padicValNat_dvd_iff_le hn0).mp hdNat
  · intro h
    have hdNat := (padicValNat_dvd_iff_le hn0).mpr (by omega : k ≤ padicValNat p x.num.natAbs)
    exact Int.natAbs_dvd_natAbs.mp (by simpa using hdNat)

private lemma zmod_mul_inv_eq_one {m r : ℕ} [NeZero m] (hcop : Nat.Coprime r m) :
    (r : ZMod m) * (r : ZMod m)⁻¹ = 1 :=
  ZMod.coe_mul_inv_eq_one r hcop

private lemma bridge_zmod_pow {ι : Type*} {p k : ℕ} [Fact p.Prime] (hk : 0 < k)
    (s : Finset ι) (f : ι → ℤ) (g : ι → ℕ) (hg : ∀ i ∈ s, ¬ p ∣ g i)
    (hz : ∑ i ∈ s, (f i : ZMod (p ^ k)) * (g i : ZMod (p ^ k))⁻¹ = 0) :
    (p : ℤ) ^ k ∣ (∑ i ∈ s, (f i : ℚ) / (g i : ℚ)).num := by
  classical
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  let D : ℕ := ∏ i ∈ s, g i
  have hD_ndvd : ¬ p ∣ D := fun hd => by
    obtain ⟨i, hi, hid⟩ := (hp.prime.dvd_finsetProd_iff g).mp hd
    exact hg i hi hid
  have hD_pos : 0 < D := Nat.pos_of_ne_zero (fun h0 => hD_ndvd (by rw [h0]; exact dvd_zero p))
  let N : ℤ := ∑ i ∈ s, f i * ((∏ j ∈ s.erase i, g j : ℕ) : ℤ)
  have hmul_q : (D : ℚ) * (∑ i ∈ s, (f i : ℚ) / (g i : ℚ)) = (N : ℚ) := by
    rw [Finset.mul_sum]; push_cast [N]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hgi0 : (g i : ℚ) ≠ 0 := by exact_mod_cast (fun h0 => hg i hi (by rw [h0]; exact dvd_zero p))
    have hD_eq : D = g i * ∏ j ∈ s.erase i, g j := (Finset.mul_prod_erase s g hi).symm
    rw [hD_eq]; push_cast; field_simp [hgi0]
  have hN_zmod : (N : ZMod (p ^ k)) = 0 := by
    have hcop : ∀ i ∈ s, Nat.Coprime (g i) (p ^ k) := fun i hi =>
      ((hp.coprime_iff_not_dvd.mpr (hg i hi)).symm).pow_right k
    have hterm : ∀ i ∈ s, ((f i * ((∏ j ∈ s.erase i, g j : ℕ) : ℤ) : ℤ) : ZMod (p ^ k)) =
        (D : ZMod (p ^ k)) * ((f i : ZMod (p ^ k)) * (g i : ZMod (p ^ k))⁻¹) := by
      intro i hi
      have hD_eq : (D : ZMod (p ^ k)) =
          ((∏ j ∈ s.erase i, g j : ℕ) : ZMod (p ^ k)) * (g i : ZMod (p ^ k)) := by
        have := Finset.mul_prod_erase s g hi
        dsimp only [D]
        rw [← this, Nat.mul_comm]; push_cast; rfl
      rw [hD_eq, mul_assoc, mul_left_comm (g i : ZMod (p ^ k)), zmod_mul_inv_eq_one (hcop i hi), mul_one]
      push_cast; ring
    calc
      (N : ZMod (p ^ k)) = ∑ i ∈ s, ((f i * ((∏ j ∈ s.erase i, g j : ℕ) : ℤ) : ℤ) : ZMod (p ^ k)) := by
        simp [N]
      _ = ∑ i ∈ s, (D : ZMod (p ^ k)) * ((f i : ZMod (p ^ k)) * (g i : ZMod (p ^ k))⁻¹) :=
        Finset.sum_congr rfl hterm
      _ = (D : ZMod (p ^ k)) * ∑ i ∈ s, (f i : ZMod (p ^ k)) * (g i : ZMod (p ^ k))⁻¹ :=
        (Finset.mul_sum _ _ _).symm
      _ = 0 := by rw [hz, mul_zero]
  have hdvd_N : (p : ℤ) ^ k ∣ N := (ZMod.intCast_zmod_eq_zero_iff_dvd N (p ^ k)).mp hN_zmod
  let x : ℚ := ∑ i ∈ s, (f i : ℚ) / (g i : ℚ)
  have hx_eq : x = (N : ℚ) / (D : ℚ) := (eq_div_iff (by exact_mod_cast hD_pos.ne')).mpr (by rw [mul_comm]; exact hmul_q)
  by_cases hx0 : x = 0
  · change (p : ℤ) ^ k ∣ x.num
    have : x.num = 0 := by rw [hx0]; rfl
    rw [this]; exact dvd_zero _
  · have hN_ne : N ≠ 0 := fun hN0 => hx0 (by rw [hx_eq, hN0]; simp)
    have hpadic : (k : ℤ) ≤ padicValRat p x := by
      rw [hx_eq, padicValRat.div (by exact_mod_cast hN_ne) (by exact_mod_cast hD_pos.ne')]
      rw [padicValRat.of_int, padicValRat.of_nat,
        padicValNat.eq_zero_of_not_dvd hD_ndvd, Nat.cast_zero, sub_zero]
      have hdvd_abs : p ^ k ∣ N.natAbs := by exact_mod_cast Int.natAbs_dvd_natAbs.mpr hdvd_N
      exact_mod_cast (padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr hN_ne)).mp hdvd_abs
    exact (pow_dvd_num_iff_local (p := p) (k := k) (x := x) hk).mpr (Or.inr hpadic)

private lemma zmod_sum_eq_zero_of_dvd_num {ι : Type*} {p k : ℕ} [Fact p.Prime] (hk : 0 < k)
    (s : Finset ι) (f : ι → ℤ) (g : ι → ℕ) (hg : ∀ i ∈ s, ¬ p ∣ g i)
    (hdvd : (p : ℤ) ^ k ∣ (∑ i ∈ s, (f i : ℚ) / (g i : ℚ)).num) :
    ∑ i ∈ s, (f i : ZMod (p ^ k)) * (g i : ZMod (p ^ k))⁻¹ = 0 := by
  classical
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  let D : ℕ := ∏ i ∈ s, g i
  have hD_ndvd : ¬ p ∣ D := fun hd => by
    obtain ⟨i, hi, hid⟩ := (hp.prime.dvd_finsetProd_iff g).mp hd
    exact hg i hi hid
  have hD_pos : 0 < D := Nat.pos_of_ne_zero (fun h0 => hD_ndvd (by rw [h0]; exact dvd_zero p))
  let N : ℤ := ∑ i ∈ s, f i * ((∏ j ∈ s.erase i, g j : ℕ) : ℤ)
  have hmul_q : (D : ℚ) * (∑ i ∈ s, (f i : ℚ) / (g i : ℚ)) = (N : ℚ) := by
    rw [Finset.mul_sum]; push_cast [N]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hgi0 : (g i : ℚ) ≠ 0 := by exact_mod_cast (fun h0 => hg i hi (by rw [h0]; exact dvd_zero p))
    have hD_eq : D = g i * ∏ j ∈ s.erase i, g j := (Finset.mul_prod_erase s g hi).symm
    rw [hD_eq]; push_cast; field_simp [hgi0]
  let x : ℚ := ∑ i ∈ s, (f i : ℚ) / (g i : ℚ)
  have hNdvd : (p : ℤ) ^ k ∣ N := by
    by_cases hx0 : x = 0
    · have hN0 : (N : ℚ) = 0 := by rw [← hmul_q]; change (D : ℚ) * x = 0; rw [hx0, mul_zero]
      have : N = 0 := by exact_mod_cast hN0
      rw [this]; exact dvd_zero _
    · have hxp : (k : ℤ) ≤ padicValRat p x := by
        rcases (pow_dvd_num_iff_local (p := p) (k := k) (x := x) hk).mp hdvd with h0 | hle
        · exact absurd h0 hx0
        · exact hle
      have hx_eq : x = (N : ℚ) / (D : ℚ) := (eq_div_iff (by exact_mod_cast hD_pos.ne')).mpr (by rw [mul_comm]; exact hmul_q)
      have hN0 : N ≠ 0 := fun h0 => hx0 (by rw [hx_eq, h0]; simp)
      rw [hx_eq, padicValRat.div (by exact_mod_cast hN0) (by exact_mod_cast hD_pos.ne'),
        padicValRat.of_int, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hD_ndvd,
        Nat.cast_zero, sub_zero] at hxp
      have hp_abs : p ^ k ∣ N.natAbs := (padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr hN0)).mpr (by exact_mod_cast hxp)
      exact_mod_cast Int.natAbs_dvd_natAbs.mp (by simpa using hp_abs)
  have hN0 : (N : ZMod (p ^ k)) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd N (p ^ k)).mpr hNdvd
  have hcop : ∀ i ∈ s, Nat.Coprime (g i) (p ^ k) := fun i hi =>
    ((hp.coprime_iff_not_dvd.mpr (hg i hi)).symm).pow_right k
  have hN_eq : (N : ZMod (p ^ k)) =
      (D : ZMod (p ^ k)) * ∑ i ∈ s, (f i : ZMod (p ^ k)) * (g i : ZMod (p ^ k))⁻¹ := by
    rw [Finset.mul_sum]
    simp only [N, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hD_eq : (D : ZMod (p ^ k)) =
        ((∏ j ∈ s.erase i, g j : ℕ) : ZMod (p ^ k)) * (g i : ZMod (p ^ k)) := by
      have := Finset.mul_prod_erase s g hi
      dsimp only [D]
      rw [← this, Nat.mul_comm]; push_cast; rfl
    rw [hD_eq, mul_assoc, mul_left_comm (g i : ZMod (p ^ k)), zmod_mul_inv_eq_one (hcop i hi), mul_one]
    ring
  rw [hN_eq] at hN0
  have hDcop : Nat.Coprime D (p ^ k) := ((hp.coprime_iff_not_dvd.mpr hD_ndvd).symm).pow_right k
  calc
    ∑ i ∈ s, (f i : ZMod (p ^ k)) * (g i : ZMod (p ^ k))⁻¹
        = (D : ZMod (p ^ k))⁻¹ * ((D : ZMod (p ^ k)) *
            ∑ i ∈ s, (f i : ZMod (p ^ k)) * (g i : ZMod (p ^ k))⁻¹) := by
      rw [← mul_assoc, mul_comm (D : ZMod (p ^ k))⁻¹ _, zmod_mul_inv_eq_one hDcop, one_mul]
    _ = 0 := by rw [hN0, mul_zero]

private lemma zmod_sum_eq_zero_congr {ι : Type*} {a b : ℕ} (hab : a = b)
    (s : Finset ι) (f : ι → ℤ) (g : ι → ℕ) :
    (∑ i ∈ s, (f i : ZMod a) * (g i : ZMod a)⁻¹ = 0) ↔
    (∑ i ∈ s, (f i : ZMod b) * (g i : ZMod b)⁻¹ = 0) := by
  subst hab; rfl

private lemma bridge_zmod_one {ι : Type*} {p : ℕ} [Fact p.Prime]
    (s : Finset ι) (f : ι → ℤ) (g : ι → ℕ) (hg : ∀ i ∈ s, ¬ p ∣ g i)
    (hz : ∑ i ∈ s, (f i : ZMod p) * (g i : ZMod p)⁻¹ = 0) :
    (p : ℤ) ^ 1 ∣ (∑ i ∈ s, (f i : ℚ) / (g i : ℚ)).num :=
  bridge_zmod_pow (p := p) (k := 1) (by decide) s f g hg
    ((zmod_sum_eq_zero_congr (pow_one p) s f g).mpr hz)

private lemma zmod_one_sum_eq_zero_of_dvd_num {ι : Type*} {p : ℕ} [Fact p.Prime]
    (s : Finset ι) (f : ι → ℤ) (g : ι → ℕ) (hg : ∀ i ∈ s, ¬ p ∣ g i)
    (hdvd : (p : ℤ) ^ 1 ∣ (∑ i ∈ s, (f i : ℚ) / (g i : ℚ)).num) :
    ∑ i ∈ s, (f i : ZMod p) * (g i : ZMod p)⁻¹ = 0 :=
  (zmod_sum_eq_zero_congr (pow_one p) s f g).mp
    (zmod_sum_eq_zero_of_dvd_num (p := p) (k := 1) (by decide) s f g hg hdvd)

private lemma pow_dvd_num_add {p k : ℕ} [Fact p.Prime] {x y : ℚ} (hk : 0 < k)
    (hx : (p : ℤ) ^ k ∣ x.num) (hy : (p : ℤ) ^ k ∣ y.num) :
    (p : ℤ) ^ k ∣ (x + y).num := by
  have hy' : (p : ℤ) ^ k ∣ (-y).num := by simpa [Rat.neg_num] using dvd_neg.mpr hy
  simpa [sub_eq_add_neg] using pow_dvd_num_sub hk hx hy'

private lemma pow_dvd_num_mul_int {p k : ℕ} [Fact p.Prime] (c : ℤ) {x : ℚ}
    (hx : (p : ℤ) ^ k ∣ x.num) : (p : ℤ) ^ k ∣ ((c : ℚ) * x).num := by
  by_cases hk : k = 0
  · subst hk; simp
  have hkpos : 0 < k := Nat.pos_of_ne_zero hk
  rw [pow_dvd_num_iff_local hkpos] at hx ⊢
  by_cases hc : c = 0
  · subst hc; simp
  rcases hx with rfl | hx
  · simp
  · right
    rw [padicValRat.mul (by exact_mod_cast hc) (by
      intro h0; rw [h0, padicValRat.zero] at hx; omega)]
    rw [padicValRat.of_int]
    linarith [Nat.cast_nonneg (α := ℤ) (padicValInt p c)]

private lemma sum_Ico_zmod {p : ℕ} [Fact p.Prime] (f : ZMod p → ZMod p) :
    ∑ r ∈ Ico 1 p, f (r : ZMod p) = ∑ x ∈ (univ : Finset (ZMod p)).erase 0, f x := by
  refine Finset.sum_bij (fun r _ => (r : ZMod p)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro r hr; rw [mem_Ico] at hr; rw [mem_erase]
    refine ⟨fun h0 => absurd (Nat.le_of_dvd hr.1 ((ZMod.natCast_eq_zero_iff r p).mp h0)) (by omega), mem_univ _⟩
  · intro a ha b hb hab; rw [mem_Ico] at ha hb
    have hval := congrArg ZMod.val hab
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha.2, Nat.mod_eq_of_lt hb.2] at hval
    exact hval
  · intro x hx; rw [mem_erase] at hx
    refine ⟨x.val, mem_Ico.mpr ⟨?_, x.val_lt⟩, ZMod.natCast_zmod_val x⟩
    by_contra! h0; have : x.val = 0 := by omega
    exact hx.1 (by rw [← ZMod.natCast_zmod_val x, this]; simp)

private lemma wolstenholme_sq {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    ∑ r ∈ Ico 1 p, (r : ZMod p)⁻¹ ^ 2 = 0 := by
  rw [sum_Ico_zmod (fun x => x⁻¹ ^ 2)]
  have h2ne : (2 : ZMod p) ≠ 0 := fun h0 =>
    absurd (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h0)) (by omega)
  have h4ne : (4 : ZMod p) ≠ 0 := fun h0 =>
    absurd (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 4 p).mp h0)) (by omega)
  have h4ne1 : (4 : ZMod p) ≠ 1 := fun h1 => by
    have h3 : ((3 : ℕ) : ZMod p) = 0 := by
      have : (4 : ZMod p) - 1 = 0 := sub_eq_zero.mpr h1
      simpa [show (4 : ZMod p) - 1 = ((3 : ℕ) : ZMod p) by norm_num] using this
    exact absurd (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 3 p).mp h3)) (by omega)
  let S := ∑ x ∈ (univ : Finset (ZMod p)).erase 0, x⁻¹ ^ 2
  have hscale : S = (4 : ZMod p)⁻¹ * S := by
    have hbij : ∑ x ∈ (univ : Finset (ZMod p)).erase 0, x⁻¹ ^ 2 =
        ∑ x ∈ (univ : Finset (ZMod p)).erase 0, (4 : ZMod p)⁻¹ * x⁻¹ ^ 2 := by
      refine Finset.sum_bij (fun x _ => 2⁻¹ * x) ?_ ?_ ?_ ?_
      · intro x hx; rw [mem_erase] at hx ⊢; exact ⟨mul_ne_zero (inv_ne_zero h2ne) hx.1, mem_univ _⟩
      · intro a _ b _ hab; exact mul_left_cancel₀ (inv_ne_zero h2ne) hab
      · intro y hy; rw [mem_erase] at hy
        refine ⟨2 * y, mem_erase.mpr ⟨mul_ne_zero h2ne hy.1, mem_univ _⟩, ?_⟩
        rw [← mul_assoc, inv_mul_cancel₀ h2ne, one_mul]
      · intro x _
        have h2sq : (2 : ZMod p) ^ 2 = 4 := by norm_num
        rw [mul_inv, mul_pow, inv_inv, h2sq, ← mul_assoc, inv_mul_cancel₀ h4ne, one_mul]
    calc
      S = ∑ x ∈ (univ : Finset (ZMod p)).erase 0, (4 : ZMod p)⁻¹ * x⁻¹ ^ 2 := hbij
      _ = (4 : ZMod p)⁻¹ * S := (Finset.mul_sum _ _ _).symm
  have h4inv : (4 : ZMod p)⁻¹ ≠ 1 := fun h => h4ne1 (by simpa using congrArg (· ⁻¹) h)
  have hmul : (1 - (4 : ZMod p)⁻¹) * S = 0 := by rw [sub_mul, one_mul, ← hscale, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (Ne.symm h4inv))

private lemma p_mul_eq_zero_of_castHom {p : ℕ} [Fact p.Prime] {x : ZMod (p ^ 2)}
    (hx : ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) x = 0) :
    (p : ZMod (p ^ 2)) * x = 0 := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hx' : (x.val : ZMod p) = 0 := by
    have h1 : ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) (x.val : ZMod (p ^ 2)) =
        (x.val : ZMod p) := by
      simp only [ZMod.castHom_apply, ZMod.cast_natCast (dvd_pow_self p (by decide : 2 ≠ 0))]
    rw [← h1, ZMod.natCast_zmod_val]; exact hx
  obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff x.val p).mp hx'
  rw [← ZMod.natCast_zmod_val x, hq]; push_cast
  have hp2 : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
    rw [← Nat.cast_mul, ← pow_two, ZMod.natCast_self]
  rw [← mul_assoc, hp2, zero_mul]

private lemma castHom_inv_of_coprime {p r : ℕ} [Fact p.Prime] (hr : Nat.Coprime r (p ^ 2)) :
    ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) (r : ZMod (p ^ 2))⁻¹ =
      (r : ZMod p)⁻¹ := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have h1 : (r : ZMod (p ^ 2)) * (r : ZMod (p ^ 2))⁻¹ = 1 := zmod_mul_inv_eq_one hr
  have h2 := congrArg (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)) h1
  rw [map_mul, map_one, ZMod.castHom_apply, ZMod.cast_natCast (dvd_pow_self p (by decide : 2 ≠ 0))] at h2
  have hcop_p : Nat.Coprime r p := hr.coprime_dvd_right (dvd_pow_self p (by decide : 2 ≠ 0))
  have hr0 : (r : ZMod p) ≠ 0 := fun hz =>
    hp.not_dvd_one (hcop_p.symm ▸ Nat.dvd_gcd (dvd_refl p) ((ZMod.natCast_eq_zero_iff r p).mp hz))
  exact mul_left_cancel₀ hr0 (by rw [mul_inv_cancel₀ hr0, h2])

private lemma wolstenholme_one_zmod_sq {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    ∑ r ∈ Ico 1 p, (r : ZMod (p ^ 2))⁻¹ = 0 := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hcop : ∀ r ∈ Ico 1 p, Nat.Coprime r (p ^ 2) := fun r hr =>
    ((hp.coprime_iff_not_dvd.mpr (fun hd =>
      absurd (Nat.le_of_dvd (mem_Ico.mp hr).1 hd) (by have := (mem_Ico.mp hr).2; omega))).symm).pow_right 2
  have hpair : ∀ r ∈ Ico 1 p, (r : ZMod (p ^ 2))⁻¹ + ((p - r : ℕ) : ZMod (p ^ 2))⁻¹ =
      (p : ZMod (p ^ 2)) * (r : ZMod (p ^ 2))⁻¹ * ((p - r : ℕ) : ZMod (p ^ 2))⁻¹ := by
    intro r hr
    have hrm : p - r ∈ Ico 1 p := mem_Ico.mpr ⟨by have := (mem_Ico.mp hr).2; omega,
      by have := (mem_Ico.mp hr).1; omega⟩
    have hadd : (r : ZMod (p ^ 2)) + ((p - r : ℕ) : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) := by
      rw [← Nat.cast_add, Nat.add_sub_cancel' (mem_Ico.mp hr).2.le]
    calc
      (r : ZMod (p ^ 2))⁻¹ + ((p - r : ℕ) : ZMod (p ^ 2))⁻¹
          = (r : ZMod (p ^ 2))⁻¹ * (((p - r : ℕ) : ZMod (p ^ 2)) * ((p - r : ℕ) : ZMod (p ^ 2))⁻¹) +
            ((r : ZMod (p ^ 2)) * (r : ZMod (p ^ 2))⁻¹) * ((p - r : ℕ) : ZMod (p ^ 2))⁻¹ := by
        rw [zmod_mul_inv_eq_one (hcop r hr), zmod_mul_inv_eq_one (hcop (p - r) hrm), mul_one, one_mul]
      _ = ((r : ZMod (p ^ 2)) + ((p - r : ℕ) : ZMod (p ^ 2))) *
            (r : ZMod (p ^ 2))⁻¹ * ((p - r : ℕ) : ZMod (p ^ 2))⁻¹ := by ring
      _ = (p : ZMod (p ^ 2)) * (r : ZMod (p ^ 2))⁻¹ * ((p - r : ℕ) : ZMod (p ^ 2))⁻¹ := by rw [hadd]
  have hneg : ∀ r ∈ Ico 1 p, (p : ZMod (p ^ 2)) * ((p - r : ℕ) : ZMod (p ^ 2))⁻¹ =
      -(p : ZMod (p ^ 2)) * (r : ZMod (p ^ 2))⁻¹ := by
    intro r hr
    have hrm : p - r ∈ Ico 1 p := mem_Ico.mpr ⟨by have := (mem_Ico.mp hr).2; omega,
      by have := (mem_Ico.mp hr).1; omega⟩
    have hp2 : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
      rw [← Nat.cast_mul, ← pow_two, ZMod.natCast_self]
    have hadd : (r : ZMod (p ^ 2)) + ((p - r : ℕ) : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) := by
      rw [← Nat.cast_add, Nat.add_sub_cancel' (mem_Ico.mp hr).2.le]
    have hmul : (p : ZMod (p ^ 2)) * (((p - r : ℕ) : ZMod (p ^ 2)) + (r : ZMod (p ^ 2))) = 0 := by
      rw [add_comm, hadd, hp2]
    have hdiff : (p : ZMod (p ^ 2)) * ((p - r : ℕ) : ZMod (p ^ 2))⁻¹ +
        (p : ZMod (p ^ 2)) * (r : ZMod (p ^ 2))⁻¹ = 0 := by
      calc
        _ = (p : ZMod (p ^ 2)) * ((p - r : ℕ) : ZMod (p ^ 2))⁻¹ *
              ((r : ZMod (p ^ 2)) * (r : ZMod (p ^ 2))⁻¹) +
            (p : ZMod (p ^ 2)) * (r : ZMod (p ^ 2))⁻¹ *
              (((p - r : ℕ) : ZMod (p ^ 2)) * ((p - r : ℕ) : ZMod (p ^ 2))⁻¹) := by
          rw [zmod_mul_inv_eq_one (hcop r hr), zmod_mul_inv_eq_one (hcop (p - r) hrm), mul_one, mul_one]
        _ = ((p : ZMod (p ^ 2)) * (((p - r : ℕ) : ZMod (p ^ 2)) + (r : ZMod (p ^ 2)))) *
              (r : ZMod (p ^ 2))⁻¹ * ((p - r : ℕ) : ZMod (p ^ 2))⁻¹ := by ring
        _ = 0 := by rw [hmul, zero_mul, zero_mul]
    exact (eq_neg_of_add_eq_zero_left hdiff).trans (by ring)
  let S := ∑ r ∈ Ico 1 p, (r : ZMod (p ^ 2))⁻¹
  have hrev : S = ∑ r ∈ Ico 1 p, ((p - r : ℕ) : ZMod (p ^ 2))⁻¹ := by
    refine Finset.sum_bij (fun r _ => p - r) ?_ ?_ ?_ ?_
    · intro r hr; rw [mem_Ico] at hr ⊢; omega
    · intro a ha b hb hab; rw [mem_Ico] at ha hb; omega
    · intro y hy; rw [mem_Ico] at hy; exact ⟨p - y, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro r hr; rw [mem_Ico] at hr; rw [Nat.sub_sub_self hr.2.le]
  have h2S : 2 * S = -(p : ZMod (p ^ 2)) * ∑ r ∈ Ico 1 p, (r : ZMod (p ^ 2))⁻¹ ^ 2 := by
    calc
      2 * S = S + S := two_mul S
      _ = ∑ r ∈ Ico 1 p, ((r : ZMod (p ^ 2))⁻¹ + ((p - r : ℕ) : ZMod (p ^ 2))⁻¹) := by
        conv_lhs => rhs; rw [hrev]
        rw [← Finset.sum_add_distrib]
      _ = ∑ r ∈ Ico 1 p, ((p : ZMod (p ^ 2)) * (r : ZMod (p ^ 2))⁻¹ * ((p - r : ℕ) : ZMod (p ^ 2))⁻¹) :=
        Finset.sum_congr rfl hpair
      _ = ∑ r ∈ Ico 1 p, (-(p : ZMod (p ^ 2)) * (r : ZMod (p ^ 2))⁻¹ ^ 2) := by
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [mul_assoc, mul_comm (r : ZMod (p ^ 2))⁻¹ _, ← mul_assoc, hneg r hr]; ring
      _ = -(p : ZMod (p ^ 2)) * ∑ r ∈ Ico 1 p, (r : ZMod (p ^ 2))⁻¹ ^ 2 := (Finset.mul_sum _ _ _).symm
  have hcast : ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
      (∑ r ∈ Ico 1 p, (r : ZMod (p ^ 2))⁻¹ ^ 2) = 0 := by
    rw [map_sum]
    calc
      ∑ r ∈ Ico 1 p, ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) ((r : ZMod (p ^ 2))⁻¹ ^ 2)
          = ∑ r ∈ Ico 1 p, (r : ZMod p)⁻¹ ^ 2 := by
        refine Finset.sum_congr rfl fun r hr => by rw [map_pow, castHom_inv_of_coprime (hcop r hr)]
      _ = 0 := wolstenholme_sq hp5
  have hpS : 2 * S = 0 := by rw [h2S, neg_mul, p_mul_eq_zero_of_castHom hcast, neg_zero]
  have h2cop : Nat.Coprime 2 (p ^ 2) :=
    ((hp.coprime_iff_not_dvd.mpr (fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega))).symm).pow_right 2
  have h2inv : ((2 : ℕ) : ZMod (p ^ 2))⁻¹ * ((2 : ℕ) : ZMod (p ^ 2)) = 1 := by
    rw [mul_comm]; exact zmod_mul_inv_eq_one h2cop
  calc
    S = ((2 : ℕ) : ZMod (p ^ 2))⁻¹ * (((2 : ℕ) : ZMod (p ^ 2)) * S) := by rw [← mul_assoc, h2inv, one_mul]
    _ = 0 := by simpa using congrArg (((2 : ℕ) : ZMod (p ^ 2))⁻¹ * ·) hpS

private lemma wolstenholme_one {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    (p : ℤ) ^ 2 ∣ (∑ r ∈ Ico 1 p, (1 : ℚ) / (r : ℚ)).num := by
  simpa using bridge_zmod_pow (p := p) (k := 2) (by decide) (Ico 1 p) (fun _ => 1) id
    (fun r hr hd => absurd (Nat.le_of_dvd (mem_Ico.mp hr).1 hd) (by have := (mem_Ico.mp hr).2; omega))
    (by simpa using wolstenholme_one_zmod_sq hp5)

private lemma alt_sq_sum {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    ∑ k ∈ Ico 1 p, ((-1 : ℤ) ^ (k - 1) : ZMod p) * (k : ZMod p)⁻¹ ^ 2 = 0 := by
  have hp : p.Prime := Fact.out
  have hpodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  let S := ∑ k ∈ Ico 1 p, ((-1 : ℤ) ^ (k - 1) : ZMod p) * (k : ZMod p)⁻¹ ^ 2
  have hrev : S = ∑ k ∈ Ico 1 p, ((-1 : ℤ) ^ (p - k - 1) : ZMod p) * ((p - k : ℕ) : ZMod p)⁻¹ ^ 2 := by
    refine Finset.sum_bij (fun k _ => p - k) ?_ ?_ ?_ ?_
    · intro k hk; rw [mem_Ico] at hk ⊢; omega
    · intro a ha b hb hab; rw [mem_Ico] at ha hb; omega
    · intro y hy; rw [mem_Ico] at hy; exact ⟨p - y, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk; rw [mem_Ico] at hk; rw [Nat.sub_sub_self hk.2.le]
  have hneg : S = -S := by
    conv_lhs => rw [hrev]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := mem_Ico.mp hk
    have hpk : ((p - k : ℕ) : ZMod p) = -(k : ZMod p) := by
      rw [Nat.cast_sub hk'.2.le, ZMod.natCast_self, zero_sub]
    have hpow : (-1 : ℤ) ^ (p - k - 1) = -((-1 : ℤ) ^ (k - 1)) := by
      have h1 : p - k - 1 + (k - 1) = p - 2 := by omega
      have hodd' : Odd (p - 2) := by rw [Nat.odd_iff]; omega
      have hmul : (-1 : ℤ) ^ (p - k - 1) * (-1 : ℤ) ^ (k - 1) = -1 := by
        rw [← pow_add, h1, hodd'.neg_one_pow]
      have hsq : (-1 : ℤ) ^ (k - 1) * (-1 : ℤ) ^ (k - 1) = 1 := by
        rw [← pow_add, ← two_mul, (even_two_mul _).neg_one_pow]
      calc
        (-1 : ℤ) ^ (p - k - 1) = ((-1 : ℤ) ^ (p - k - 1) * (-1 : ℤ) ^ (k - 1)) * (-1 : ℤ) ^ (k - 1) := by
          rw [mul_assoc, hsq, mul_one]
        _ = -((-1 : ℤ) ^ (k - 1)) := by rw [hmul]; ring
    have hpow_z : ((-1 : ZMod p) ^ (p - k - 1)) = -((-1 : ZMod p) ^ (k - 1)) := by
      simpa using congrArg (Int.cast (R := ZMod p)) hpow
    simp only [Int.cast_neg, Int.cast_one] at hpow_z ⊢
    rw [hpow_z, hpk, inv_neg, neg_sq]; ring
  have h2ne : (2 : ZMod p) ≠ 0 := fun h0 =>
    absurd (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h0)) (by omega)
  have h2S : (2 : ZMod p) * S = 0 := by
    calc (2 : ZMod p) * S = S + S := two_mul S
      _ = S + -S := by conv_lhs => rhs; rw [hneg]
      _ = 0 := add_neg_cancel S
  exact (mul_eq_zero.mp h2S).resolve_left h2ne

private lemma choose_mul_eq {n k : ℕ} (hk : 1 ≤ k) :
    k * Nat.choose n k = n * Nat.choose (n - 1) (k - 1) := by
  cases n with
  | zero => cases k with | zero => omega | succ k => simp
  | succ n =>
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have h3 : (n + 1) * Nat.choose n k' = (k' + 1) * Nat.choose (n + 1) (k' + 1) := by
      by_cases hk' : k' ≤ n
      · rw [Nat.choose_succ_succ, mul_add]
        have h4 : n.choose (k' + 1) * (k' + 1) = n.choose k' * (n - k') := Nat.choose_succ_right_eq n k'
        have h5 : (k' + 1) * n.choose (k' + 1) = (n - k') * n.choose k' := by linarith
        rw [h5, ← add_mul, show k' + 1 + (n - k') = n + 1 by omega]
      · have hle : n < k' := by omega
        rw [Nat.choose_eq_zero_of_lt hle, Nat.choose_eq_zero_of_lt (by omega : n + 1 < k' + 1)]
        simp
    simpa [Nat.succ_sub_one] using h3.symm

private lemma choose_pred_zmod {p k : ℕ} [Fact p.Prime] (hk : k < p) :
    (Nat.choose (p - 1) k : ZMod p) = ((-1 : ℤ) ^ k : ZMod p) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hrec : (k + 1) * Nat.choose (p - 1) (k + 1) = (p - 1 - k) * Nat.choose (p - 1) k := by
      have h1 := Nat.choose_succ_right_eq (p - 1) k
      linarith
    have hk1_ne : ((k + 1 : ℕ) : ZMod p) ≠ 0 := fun h0 =>
      absurd (Nat.le_of_dvd (Nat.succ_pos k) ((ZMod.natCast_eq_zero_iff (k + 1) p).mp h0)) (by omega)
    have hcast := congrArg (Nat.cast (R := ZMod p)) hrec
    push_cast at hcast
    rw [ih (by omega)] at hcast
    have hpk : ((p - 1 - k : ℕ) : ZMod p) = -((k + 1 : ℕ) : ZMod p) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega : 1 ≤ p), ZMod.natCast_self]
      push_cast; ring
    rw [hpk] at hcast
    apply mul_left_cancel₀ hk1_ne
    have h1 : (((k : ZMod p) + 1) * (Nat.choose (p - 1) (k + 1) : ZMod p)) =
        ((k + 1 : ℕ) : ZMod p) * (Nat.choose (p - 1) (k + 1) : ZMod p) := by push_cast; rfl
    rw [← h1, hcast]
    push_cast; rw [pow_succ]; ring

private lemma hockey_stick (k n : ℕ) :
    ∑ r ∈ Ico k (n + 1), Nat.choose r k = Nat.choose (n + 1) (k + 1) := by
  induction n with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty]
      exact (Nat.choose_eq_zero_of_lt (by omega)).symm
  | succ n ih =>
    by_cases hkn : k ≤ n + 1
    · rw [Finset.sum_Ico_succ_top hkn, ih, add_comm]
      rfl
    · rw [Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty]
      exact (Nat.choose_eq_zero_of_lt (by omega)).symm

private lemma sum_two_pow_div_r {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    (p : ℤ) ^ 2 ∣ (∑ r ∈ Ico 1 p, (2 : ℚ) ^ r / (r : ℚ) + ((2 : ℚ) ^ p - 2) / (p : ℚ)).num := by
  have hp : p.Prime := Fact.out
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hsplit : ∑ r ∈ Ico 1 p, (2 : ℚ) ^ r / (r : ℚ) =
      ∑ r ∈ Ico 1 p, ((2 : ℚ) ^ r - 1) / (r : ℚ) + ∑ r ∈ Ico 1 p, (1 : ℚ) / (r : ℚ) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r _ => by ring
  have hbin : ∑ r ∈ Ico 1 p, ((2 : ℚ) ^ r - 1) / (r : ℚ) =
      ∑ k ∈ Ico 1 p, (Nat.choose (p - 1) k : ℚ) / (k : ℚ) := by
    have hpow : ∀ r ∈ Ico 1 p, (2 : ℚ) ^ r - 1 = ∑ k ∈ Ico 1 (r + 1), (Nat.choose r k : ℚ) := by
      intro r _
      have h11 : (2 : ℚ) ^ r = ∑ k ∈ range (r + 1), (Nat.choose r k : ℚ) := by
        rw [show (2 : ℚ) = 1 + 1 by norm_num, add_pow]
        simp
      rw [h11, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < r + 1)]
      simp
    calc
      ∑ r ∈ Ico 1 p, ((2 : ℚ) ^ r - 1) / (r : ℚ)
          = ∑ r ∈ Ico 1 p, ∑ k ∈ Ico 1 (r + 1), (Nat.choose r k : ℚ) / (r : ℚ) := by
        refine Finset.sum_congr rfl fun r hr => by rw [hpow r hr, Finset.sum_div]
      _ = ∑ r ∈ Ico 1 p, ∑ k ∈ Ico 1 p, if k ≤ r then (Nat.choose r k : ℚ) / (r : ℚ) else 0 := by
        refine Finset.sum_congr rfl fun r hr => ?_
        have hrp : r < p := (mem_Ico.mp hr).2
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext k; simp only [mem_Ico, mem_filter]; omega
      _ = ∑ k ∈ Ico 1 p, ∑ r ∈ Ico 1 p, if k ≤ r then (Nat.choose r k : ℚ) / (r : ℚ) else 0 :=
        Finset.sum_comm
      _ = ∑ k ∈ Ico 1 p, ∑ r ∈ Ico k p, (Nat.choose (r - 1) (k - 1) : ℚ) / (k : ℚ) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' := mem_Ico.mp hk
        rw [← Finset.sum_filter]
        have hflt : (Ico 1 p).filter (fun r => k ≤ r) = Ico k p := by
          ext r; simp only [mem_filter, mem_Ico]; omega
        rw [hflt]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hr' := mem_Ico.mp hr
        have hr0 : (r : ℚ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
        have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
        have hchq : (k : ℚ) * (Nat.choose r k : ℚ) = (r : ℚ) * (Nat.choose (r - 1) (k - 1) : ℚ) := by
          exact_mod_cast choose_mul_eq hk'.1 (n := r)
        field_simp [hr0, hk0]; linarith
      _ = ∑ k ∈ Ico 1 p, (Nat.choose (p - 1) k : ℚ) / (k : ℚ) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' := mem_Ico.mp hk
        rw [← Finset.sum_div]; congr 1
        have hs : ∑ r ∈ Ico k p, Nat.choose (r - 1) (k - 1) =
            ∑ s ∈ Ico (k - 1) (p - 1), Nat.choose s (k - 1) := by
          refine Finset.sum_bij (fun r _ => r - 1) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro r hr; rw [mem_Ico] at hr ⊢; omega
          · intro a ha b hb hab; rw [mem_Ico] at ha hb; omega
          · intro s hs; rw [mem_Ico] at hs; exact ⟨s + 1, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        rw [← Nat.cast_sum, hs]
        have hhs := hockey_stick (k - 1) (p - 2)
        rw [show p - 2 + 1 = p - 1 by omega, show k - 1 + 1 = k by omega] at hhs
        rw [hhs]
  have hcomb : ∑ k ∈ Ico 1 p, (Nat.choose (p - 1) k : ℚ) / (k : ℚ) + ((2 : ℚ) ^ p - 2) / (p : ℚ) =
      (p : ℚ) * ∑ k ∈ Ico 1 p, (Nat.choose (p - 1) (k - 1) : ℚ) / ((k ^ 2 : ℕ) : ℚ) := by
    have h2p : ((2 : ℚ) ^ p - 2) / (p : ℚ) = ∑ k ∈ Ico 1 p, (Nat.choose (p - 1) (k - 1) : ℚ) / (k : ℚ) := by
      have h11 : (2 : ℚ) ^ p = ∑ k ∈ range (p + 1), (Nat.choose p k : ℚ) := by
        rw [show (2 : ℚ) = 1 + 1 by norm_num, add_pow]; simp
      have hsum : (2 : ℚ) ^ p - 2 = ∑ k ∈ Ico 1 p, (Nat.choose p k : ℚ) := by
        rw [h11, Finset.range_eq_Ico, Finset.sum_Ico_succ_top (by omega : 0 ≤ p),
          Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < p)]
        simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one]
        ring
      rw [hsum, Finset.sum_div]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := mem_Ico.mp hk
      have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      have hchq : (k : ℚ) * (Nat.choose p k : ℚ) = (p : ℚ) * (Nat.choose (p - 1) (k - 1) : ℚ) := by
        exact_mod_cast choose_mul_eq hk'.1 (n := p)
      field_simp [hp0, hk0]; linarith
    rw [h2p, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := mem_Ico.mp hk
    have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have hpas : Nat.choose p k = Nat.choose (p - 1) k + Nat.choose (p - 1) (k - 1) := by
      obtain ⟨p', hp'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [hp', Nat.succ_sub_one, Nat.succ_sub_one, Nat.add_comm (Nat.choose p' (k' + 1)), Nat.choose_succ_succ]
    have hq1 : (Nat.choose p k : ℚ) = (Nat.choose (p - 1) k : ℚ) + (Nat.choose (p - 1) (k - 1) : ℚ) := by
      exact_mod_cast hpas
    have hq2 : (k : ℚ) * (Nat.choose p k : ℚ) = (p : ℚ) * (Nat.choose (p - 1) (k - 1) : ℚ) := by
      exact_mod_cast choose_mul_eq hk'.1 (n := p)
    push_cast
    field_simp [hk0]
    rw [← hq1, hq2]
    ring
  have hz1 : (p : ℤ) ^ 1 ∣ (∑ k ∈ Ico 1 p, (Nat.choose (p - 1) (k - 1) : ℚ) / ((k ^ 2 : ℕ) : ℚ)).num := by
    refine bridge_zmod_one (p := p) (Ico 1 p)
      (fun k => (Nat.choose (p - 1) (k - 1) : ℤ)) (fun k => k ^ 2) ?_ ?_
    · intro k hk hd
      have hk' := mem_Ico.mp hk
      exact absurd (Nat.le_of_dvd hk'.1 (hp.dvd_of_dvd_pow hd)) (by omega)
    · have hz : ∑ k ∈ Ico 1 p, ((Nat.choose (p - 1) (k - 1) : ℤ) : ZMod p) * ((k ^ 2 : ℕ) : ZMod p)⁻¹ =
          ∑ k ∈ Ico 1 p, ((-1 : ℤ) ^ (k - 1) : ZMod p) * (k : ZMod p)⁻¹ ^ 2 := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' := mem_Ico.mp hk
        rw [Int.cast_natCast, choose_pred_zmod (by omega : k - 1 < p)]
        push_cast; rw [inv_pow]
      rw [hz]; exact alt_sq_sum hp5
  have hp2_part : (p : ℤ) ^ 2 ∣
      ((p : ℚ) * ∑ k ∈ Ico 1 p, (Nat.choose (p - 1) (k - 1) : ℚ) / ((k ^ 2 : ℕ) : ℚ)).num := by
    simpa using pow_succ_dvd_num_mul (p := p) (k := 1) (by decide) hz1
  have hmain_eq : ∑ r ∈ Ico 1 p, (2 : ℚ) ^ r / (r : ℚ) + ((2 : ℚ) ^ p - 2) / (p : ℚ) =
      (p : ℚ) * ∑ k ∈ Ico 1 p, (Nat.choose (p - 1) (k - 1) : ℚ) / ((k ^ 2 : ℕ) : ℚ) +
        ∑ r ∈ Ico 1 p, (1 : ℚ) / (r : ℚ) := by
    rw [hsplit, add_right_comm, hbin, hcomb]
  rw [hmain_eq]
  exact pow_dvd_num_add (by decide) hp2_part (wolstenholme_one hp5)

private lemma castHom_eq_zero_of_p_mul {p : ℕ} [Fact p.Prime] {x : ZMod (p ^ 2)}
    (hx : (p : ZMod (p ^ 2)) * x = 0) :
    ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) x = 0 := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have h1 : ((p * x.val : ℕ) : ZMod (p ^ 2)) = 0 := by
    push_cast; rw [ZMod.natCast_zmod_val]; exact hx
  have hd : p ^ 2 ∣ p * x.val := (ZMod.natCast_eq_zero_iff (p * x.val) (p ^ 2)).mp h1
  have hpx : p ∣ x.val := (Nat.mul_dvd_mul_iff_left hp.pos).mp (pow_two p ▸ hd)
  have h0 : (x.val : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff x.val p).mpr hpx
  have hcast : ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) (x.val : ZMod (p ^ 2)) =
      (x.val : ZMod p) := by
    simp only [ZMod.castHom_apply, ZMod.cast_natCast (dvd_pow_self p (by decide : 2 ≠ 0))]
  rw [← ZMod.natCast_zmod_val x, hcast, h0]

private noncomputable def H_sq (p n : ℕ) : ZMod (p ^ 2) :=
  ∑ i ∈ Ico 1 (n + 1), (i : ZMod (p ^ 2))⁻¹

private noncomputable def H_p (p n : ℕ) : ZMod p :=
  ∑ i ∈ Ico 1 (n + 1), (i : ZMod p)⁻¹

private lemma choose_pred_zmod_sq {p k : ℕ} [Fact p.Prime] (hk : k < p) :
    ((-1 : ℤ) ^ k : ZMod (p ^ 2)) * (Nat.choose (p - 1) k : ZMod (p ^ 2)) =
      1 - (p : ZMod (p ^ 2)) * H_sq p k := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hp2 : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
    rw [← Nat.cast_mul, ← pow_two, ZMod.natCast_self]
  induction k with
  | zero => simp [H_sq]
  | succ k ih =>
    have hrec : (k + 1) * Nat.choose (p - 1) (k + 1) = (p - 1 - k) * Nat.choose (p - 1) k := by
      have h1 := Nat.choose_succ_right_eq (p - 1) k
      linarith
    have hk1_cop : Nat.Coprime (k + 1) (p ^ 2) := by
      have hnd : ¬ p ∣ k + 1 := fun hd => absurd (Nat.le_of_dvd (Nat.succ_pos k) hd) (by omega)
      exact ((hp.coprime_iff_not_dvd.mpr hnd).symm).pow_right 2
    have hcast := congrArg (Nat.cast (R := ZMod (p ^ 2))) hrec
    push_cast at hcast
    have hpk : ((p - 1 - k : ℕ) : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) - ((k + 1 : ℕ) : ZMod (p ^ 2)) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega : 1 ≤ p)]
      push_cast; ring
    have hstep : ((k + 1 : ℕ) : ZMod (p ^ 2)) *
        (((-1 : ℤ) ^ (k + 1) : ZMod (p ^ 2)) * (Nat.choose (p - 1) (k + 1) : ZMod (p ^ 2))) =
        ((k + 1 : ℕ) : ZMod (p ^ 2)) * (1 - (p : ZMod (p ^ 2)) * H_sq p (k + 1)) := by
      have hlhs : ((k + 1 : ℕ) : ZMod (p ^ 2)) *
          (((-1 : ℤ) ^ (k + 1) : ZMod (p ^ 2)) * (Nat.choose (p - 1) (k + 1) : ZMod (p ^ 2))) =
          ((-1 : ℤ) ^ (k + 1) : ZMod (p ^ 2)) * (((k + 1 : ℕ) : ZMod (p ^ 2)) *
            (Nat.choose (p - 1) (k + 1) : ZMod (p ^ 2))) := by ring
      have hcast' : ((k + 1 : ℕ) : ZMod (p ^ 2)) * (Nat.choose (p - 1) (k + 1) : ZMod (p ^ 2)) =
          ((p - 1 - k : ℕ) : ZMod (p ^ 2)) * (Nat.choose (p - 1) k : ZMod (p ^ 2)) := by
        simpa [Nat.cast_add, Nat.cast_one] using hcast
      rw [hlhs, hcast', hpk]
      have hmul_ih : ((-1 : ℤ) ^ (k + 1) : ZMod (p ^ 2)) *
          (((p : ZMod (p ^ 2)) - ((k + 1 : ℕ) : ZMod (p ^ 2))) *
            (Nat.choose (p - 1) k : ZMod (p ^ 2))) =
          (((k + 1 : ℕ) : ZMod (p ^ 2)) - (p : ZMod (p ^ 2))) *
            (((-1 : ℤ) ^ k : ZMod (p ^ 2)) * (Nat.choose (p - 1) k : ZMod (p ^ 2))) := by
        push_cast; rw [pow_succ]; ring
      rw [hmul_ih, ih (by omega)]
      have hH : H_sq p (k + 1) = H_sq p k + ((k + 1 : ℕ) : ZMod (p ^ 2))⁻¹ := by
        dsimp only [H_sq]
        rw [show k + 1 + 1 = (k + 1) + 1 from rfl, Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1)]
      rw [hH]
      have hinv : ((k + 1 : ℕ) : ZMod (p ^ 2)) * ((k + 1 : ℕ) : ZMod (p ^ 2))⁻¹ = 1 :=
        zmod_mul_inv_eq_one hk1_cop
      calc
        (((k + 1 : ℕ) : ZMod (p ^ 2)) - (p : ZMod (p ^ 2))) * (1 - (p : ZMod (p ^ 2)) * H_sq p k)
            = ((k + 1 : ℕ) : ZMod (p ^ 2)) - (p : ZMod (p ^ 2)) -
                ((k + 1 : ℕ) : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * H_sq p k +
                ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) * H_sq p k := by ring
        _ = ((k + 1 : ℕ) : ZMod (p ^ 2)) - (p : ZMod (p ^ 2)) -
                ((k + 1 : ℕ) : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * H_sq p k := by
          rw [hp2, zero_mul, add_zero]
        _ = ((k + 1 : ℕ) : ZMod (p ^ 2)) * (1 - (p : ZMod (p ^ 2)) * H_sq p k) -
              (p : ZMod (p ^ 2)) * (((k + 1 : ℕ) : ZMod (p ^ 2)) * ((k + 1 : ℕ) : ZMod (p ^ 2))⁻¹) := by
          rw [hinv, mul_one]; ring
        _ = ((k + 1 : ℕ) : ZMod (p ^ 2)) * (1 - (p : ZMod (p ^ 2)) * (H_sq p k + ((k + 1 : ℕ) : ZMod (p ^ 2))⁻¹)) := by
          ring
    calc
      ((-1 : ℤ) ^ (k + 1) : ZMod (p ^ 2)) * (Nat.choose (p - 1) (k + 1) : ZMod (p ^ 2))
          = ((k + 1 : ℕ) : ZMod (p ^ 2))⁻¹ * (((k + 1 : ℕ) : ZMod (p ^ 2)) *
              (((-1 : ℤ) ^ (k + 1) : ZMod (p ^ 2)) * (Nat.choose (p - 1) (k + 1) : ZMod (p ^ 2)))) := by
        rw [← mul_assoc, mul_comm ((k + 1 : ℕ) : ZMod (p ^ 2))⁻¹ _, zmod_mul_inv_eq_one hk1_cop, one_mul]
      _ = ((k + 1 : ℕ) : ZMod (p ^ 2))⁻¹ * (((k + 1 : ℕ) : ZMod (p ^ 2)) *
              (1 - (p : ZMod (p ^ 2)) * H_sq p (k + 1))) := by rw [hstep]
      _ = 1 - (p : ZMod (p ^ 2)) * H_sq p (k + 1) := by
        rw [← mul_assoc, mul_comm ((k + 1 : ℕ) : ZMod (p ^ 2))⁻¹ _, zmod_mul_inv_eq_one hk1_cop, one_mul]

private lemma sum_H_two_pow_div_r {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    ∑ r ∈ Ico 1 p, H_p p (r - 1) * (2 : ZMod p) ^ r * (r : ZMod p)⁻¹ = 0 := by
  have hp : p.Prime := Fact.out
  have hpodd : Odd p := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left (by omega))
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hneg2 : ((2 : ℚ) ^ p - 2) / (p : ℚ) =
      -∑ r ∈ Ico 1 p, ((-1 : ℤ) ^ (r - 1) * (Nat.choose (p - 1) (r - 1) : ℤ) : ℚ) * (2 : ℚ) ^ r / (r : ℚ) := by
    have hbin : ((-1 : ℚ)) ^ p = ∑ r ∈ range (p + 1), (Nat.choose p r : ℚ) * (-2 : ℚ) ^ r := by
      rw [show (-1 : ℚ) = (-2) + 1 by norm_num, add_pow]
      simp [mul_comm]
    have hsplit : ∑ r ∈ range (p + 1), (Nat.choose p r : ℚ) * (-2 : ℚ) ^ r =
        1 + (-2 : ℚ) ^ p + ∑ r ∈ Ico 1 p, (Nat.choose p r : ℚ) * (-2 : ℚ) ^ r := by
      rw [Finset.range_eq_Ico, Finset.sum_Ico_succ_top (by omega : 0 ≤ p),
        Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < p)]
      simp; ring
    have hodd_neg : (-1 : ℚ) ^ p = -1 := hpodd.neg_one_pow
    have h2odd : (-2 : ℚ) ^ p = -(2 : ℚ) ^ p := by
      rw [show (-2 : ℚ) = (-1) * 2 by norm_num, mul_pow, hodd_neg]; ring
    have hsum_eq : (2 : ℚ) ^ p - 2 = ∑ r ∈ Ico 1 p, (Nat.choose p r : ℚ) * (-2 : ℚ) ^ r := by
      linarith [hbin, hsplit, hodd_neg, h2odd]
    rw [hsum_eq, Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' := mem_Ico.mp hr
    have hr0 : (r : ℚ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
    have hchq : (r : ℚ) * (Nat.choose p r : ℚ) = (p : ℚ) * (Nat.choose (p - 1) (r - 1) : ℚ) := by
      exact_mod_cast choose_mul_eq hr'.1 (n := p)
    have hr_pow : (-2 : ℚ) ^ r = -((-1 : ℚ) ^ (r - 1) * (2 : ℚ) ^ r) := by
      obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
      rw [show (-2 : ℚ) = (-1) * 2 by norm_num, mul_pow, pow_succ (-1 : ℚ) r']
      simp only [Nat.succ_sub_one]; ring
    rw [hr_pow]; push_cast; field_simp [hp0, hr0]; linarith
  have hdvd2 := sum_two_pow_div_r hp5
  have hcomb : ∑ r ∈ Ico 1 p, (2 : ℚ) ^ r / (r : ℚ) + ((2 : ℚ) ^ p - 2) / (p : ℚ) =
      ∑ r ∈ Ico 1 p, (((1 - (-1 : ℤ) ^ (r - 1) * (Nat.choose (p - 1) (r - 1) : ℤ)) * (2 : ℤ) ^ r : ℤ) : ℚ) / (r : ℕ) := by
    rw [hneg2, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    push_cast; ring
  rw [hcomb] at hdvd2
  have hz_sq := zmod_sum_eq_zero_of_dvd_num (p := p) (k := 2) (by decide) (Ico 1 p)
    (fun r => (1 - (-1 : ℤ) ^ (r - 1) * (Nat.choose (p - 1) (r - 1) : ℤ)) * (2 : ℤ) ^ r)
    (fun r => r)
    (fun r hr hd => absurd (Nat.le_of_dvd (mem_Ico.mp hr).1 hd) (by have := (mem_Ico.mp hr).2; omega))
    hdvd2
  have hp_mul_zero : (p : ZMod (p ^ 2)) * ∑ r ∈ Ico 1 p, H_sq p (r - 1) * (2 : ZMod (p ^ 2)) ^ r * (r : ZMod (p ^ 2))⁻¹ = 0 := by
    rw [Finset.mul_sum]
    calc
      ∑ r ∈ Ico 1 p, (p : ZMod (p ^ 2)) * (H_sq p (r - 1) * (2 : ZMod (p ^ 2)) ^ r * (r : ZMod (p ^ 2))⁻¹)
          = ∑ r ∈ Ico 1 p, (((1 - (-1 : ℤ) ^ (r - 1) * (Nat.choose (p - 1) (r - 1) : ℤ)) * (2 : ℤ) ^ r : ℤ) : ZMod (p ^ 2)) * (r : ZMod (p ^ 2))⁻¹ := by
        refine Finset.sum_congr rfl fun r hr => ?_
        have hr' := mem_Ico.mp hr
        have hch := choose_pred_zmod_sq (p := p) (k := r - 1) (by omega)
        have h1 : ((1 - (-1 : ℤ) ^ (r - 1) * (Nat.choose (p - 1) (r - 1) : ℤ) : ℤ) : ZMod (p ^ 2)) =
            (p : ZMod (p ^ 2)) * H_sq p (r - 1) := by
          push_cast
          have hch' : ((-1 : ZMod (p ^ 2)) ^ (r - 1) * (Nat.choose (p - 1) (r - 1) : ZMod (p ^ 2))) =
              1 - (p : ZMod (p ^ 2)) * H_sq p (r - 1) := by simpa using hch
          rw [hch']; ring
        have h2 : (((1 - (-1 : ℤ) ^ (r - 1) * (Nat.choose (p - 1) (r - 1) : ℤ)) * (2 : ℤ) ^ r : ℤ) : ZMod (p ^ 2)) =
            (p : ZMod (p ^ 2)) * H_sq p (r - 1) * (2 : ZMod (p ^ 2)) ^ r := by
          rw [Int.cast_mul, h1]; push_cast; rfl
        rw [h2]; ring
      _ = 0 := hz_sq
  have hcast := castHom_eq_zero_of_p_mul hp_mul_zero
  rw [map_sum] at hcast
  rw [← hcast]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr' := mem_Ico.mp hr
  have hcop : Nat.Coprime r (p ^ 2) :=
    ((hp.coprime_iff_not_dvd.mpr (fun hd => absurd (Nat.le_of_dvd hr'.1 hd) (by omega))).symm).pow_right 2
  have hH : ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) (H_sq p (r - 1)) = H_p p (r - 1) := by
    simp only [H_sq, H_p, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := mem_Ico.mp hi
    exact castHom_inv_of_coprime (((hp.coprime_iff_not_dvd.mpr (fun hd => absurd (Nat.le_of_dvd hi'.1 hd) (by omega))).symm).pow_right 2)
  have h2c : ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) (2 : ZMod (p ^ 2)) = (2 : ZMod p) := by
    change ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) ((2 : ℕ) : ZMod (p ^ 2)) = ((2 : ℕ) : ZMod p)
    simp only [ZMod.castHom_apply, ZMod.cast_natCast (dvd_pow_self p (by decide : 2 ≠ 0))]
  rw [map_mul, map_mul, hH, map_pow, h2c, castHom_inv_of_coprime hcop]

private lemma sum_two_pow_div_r_sq {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (w : ℕ) (hw : 2 ^ (p - 1) = 1 + p * w) :
    ∑ r ∈ Ico 1 p, (2 : ZMod p) ^ r * (r : ZMod p)⁻¹ ^ 2 = -((w : ZMod p) ^ 2) := by
  have hp : p.Prime := Fact.out
  have hL1 : ∑ r ∈ Ico 1 p, (2 : ZMod p) ^ r * (r : ZMod p)⁻¹ = -2 * (w : ZMod p) := by
    have hdvd1 : (p : ℤ) ^ 1 ∣ (∑ r ∈ Ico 1 p, (2 : ℚ) ^ r / (r : ℚ) + ((2 : ℚ) ^ p - 2) / (p : ℚ)).num :=
      (pow_dvd_pow (p : ℤ) (by decide : 1 ≤ 2)).trans (sum_two_pow_div_r hp5)
    have h2p_eq : ((2 : ℚ) ^ p - 2) / (p : ℚ) = ((2 * w : ℕ) : ℚ) := by
      have h2pow : (2 : ℚ) ^ p = 2 * (2 : ℚ) ^ (p - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ p)]
      have hw_q : (2 : ℚ) ^ (p - 1) = 1 + (p : ℚ) * (w : ℚ) := by exact_mod_cast hw
      have h2p : (2 : ℚ) ^ p - 2 = (p : ℚ) * ((2 * w : ℕ) : ℚ) := by
        rw [h2pow, hw_q]; push_cast; ring
      rw [h2p, mul_div_cancel_left₀ _ (by exact_mod_cast hp.ne_zero)]
    have hsum_eq : ∑ r ∈ Ico 1 p, (2 : ℚ) ^ r / (r : ℚ) + ((2 : ℚ) ^ p - 2) / (p : ℚ) =
        ∑ r ∈ Ico 1 p, ((if r = 1 then (2 : ℤ) + 2 * (w : ℤ) else (2 : ℤ) ^ r : ℤ) : ℚ) / (r : ℕ) := by
      rw [h2p_eq, Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < p)]
      have h1_eq : ∑ r ∈ Ico 2 p, ((if r = 1 then (2 : ℤ) + 2 * (w : ℤ) else (2 : ℤ) ^ r : ℤ) : ℚ) / (r : ℕ) =
          ∑ r ∈ Ico 2 p, (2 : ℚ) ^ r / (r : ℚ) := by
        refine Finset.sum_congr rfl fun r hr => ?_
        simp [show r ≠ 1 by have := (mem_Ico.mp hr).1; omega]
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < p) (f := fun r => ((if r = 1 then (2 : ℤ) + 2 * (w : ℤ) else (2 : ℤ) ^ r : ℤ) : ℚ) / (r : ℕ)), h1_eq, if_pos rfl]
      push_cast; ring
    rw [hsum_eq] at hdvd1
    have hz1 := zmod_one_sum_eq_zero_of_dvd_num (p := p) (Ico 1 p)
      (fun r => if r = 1 then 2 + 2 * (w : ℤ) else (2 : ℤ) ^ r) (fun r => r)
      (fun r hr hd => absurd (Nat.le_of_dvd (mem_Ico.mp hr).1 hd) (by have := (mem_Ico.mp hr).2; omega))
      hdvd1
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < p)] at hz1 ⊢
    have htail : ∑ r ∈ Ico 2 p, ((if r = 1 then (2 : ℤ) + 2 * (w : ℤ) else (2 : ℤ) ^ r : ℤ) : ZMod p) * (r : ZMod p)⁻¹ =
        ∑ r ∈ Ico 2 p, (2 : ZMod p) ^ r * (r : ZMod p)⁻¹ := by
      refine Finset.sum_congr rfl fun r hr => ?_
      simp [show r ≠ 1 by have := (mem_Ico.mp hr).1; omega]
    rw [htail, if_pos rfl] at hz1
    simp only [Int.cast_add, Int.cast_ofNat, Int.cast_mul, Int.cast_natCast,
      Nat.cast_one, inv_one, mul_one] at hz1
    linear_combination hz1
  let S1 := ∑ r ∈ Ico 1 p, (2 : ZMod p) ^ r * (r : ZMod p)⁻¹
  have hS1_sq : S1 ^ 2 = 4 * (w : ZMod p) ^ 2 := by rw [show S1 = -2 * (w : ZMod p) from hL1]; ring
  have h2ne : (2 : ZMod p) ≠ 0 := fun h0 =>
    absurd (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h0)) (by omega)
  have h2pm1 : (2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
  have h2p : (2 : ZMod p) ^ p = 2 := by
    have hp_eq : p = (p - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ p)).symm
    conv_lhs => rhs; rw [hp_eq]
    rw [pow_succ, h2pm1, one_mul]
  have hdouble : S1 ^ 2 = ∑ x ∈ Ico 1 p ×ˢ Ico 1 p,
      (2 : ZMod p) ^ (x.1 + x.2) * (x.1 : ZMod p)⁻¹ * (x.2 : ZMod p)⁻¹ := by
    rw [pow_two, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun x _ => by rw [pow_add]; ring
  have hsplit3 : S1 ^ 2 =
      (∑ r ∈ Ico 2 p, (2 : ZMod p) ^ r * (2 * H_p p (r - 1) * (r : ZMod p)⁻¹)) +
      (∑ k ∈ Ico 1 (p - 1), (2 : ZMod p) ^ (p + k) * (-2 * H_p p k * (k : ZMod p)⁻¹)) := by
    rw [hdouble]
    have hpart : ∀ s : Finset (ℕ × ℕ),
        (∑ x ∈ s, (2 : ZMod p) ^ (x.1 + x.2) * (x.1 : ZMod p)⁻¹ * (x.2 : ZMod p)⁻¹) =
        (∑ x ∈ s.filter (fun x => x.1 + x.2 < p), (2 : ZMod p) ^ (x.1 + x.2) * (x.1 : ZMod p)⁻¹ * (x.2 : ZMod p)⁻¹) +
        (∑ x ∈ s.filter (fun x => x.1 + x.2 = p), (2 : ZMod p) ^ (x.1 + x.2) * (x.1 : ZMod p)⁻¹ * (x.2 : ZMod p)⁻¹) +
        (∑ x ∈ s.filter (fun x => p < x.1 + x.2), (2 : ZMod p) ^ (x.1 + x.2) * (x.1 : ZMod p)⁻¹ * (x.2 : ZMod p)⁻¹) := by
      intro s
      rw [← Finset.sum_filter_add_sum_filter_not s (fun x => x.1 + x.2 ≤ p)]
      have hlt_le : s.filter (fun x => x.1 + x.2 ≤ p) =
          s.filter (fun x => x.1 + x.2 < p) ∪ s.filter (fun x => x.1 + x.2 = p) := by
        ext x; simp only [mem_filter, mem_union]
        exact ⟨fun ⟨h1, h2⟩ => (lt_or_eq_of_le h2).elim (fun h => Or.inl ⟨h1, h⟩) (fun h => Or.inr ⟨h1, h⟩),
          fun h => h.elim (fun ⟨h1, h2⟩ => ⟨h1, h2.le⟩) (fun ⟨h1, h2⟩ => ⟨h1, h2.le⟩)⟩
      have hdisj : Disjoint (s.filter (fun x => x.1 + x.2 < p)) (s.filter (fun x => x.1 + x.2 = p)) := by
        rw [Finset.disjoint_filter]; intro x _ h1 h2; exact absurd h2 (ne_of_lt h1)
      have hgt : s.filter (fun x => ¬ x.1 + x.2 ≤ p) = s.filter (fun x => p < x.1 + x.2) := by
        ext x; simp only [mem_filter, not_le]
      rw [hlt_le, Finset.sum_union hdisj, hgt]
    rw [hpart]
    have hmid : ∑ x ∈ (Ico 1 p ×ˢ Ico 1 p).filter (fun x => x.1 + x.2 = p),
        (2 : ZMod p) ^ (x.1 + x.2) * (x.1 : ZMod p)⁻¹ * (x.2 : ZMod p)⁻¹ = 0 := by
      have hbij : ∑ x ∈ (Ico 1 p ×ˢ Ico 1 p).filter (fun x => x.1 + x.2 = p),
            (2 : ZMod p) ^ (x.1 + x.2) * (x.1 : ZMod p)⁻¹ * (x.2 : ZMod p)⁻¹ =
          ∑ i ∈ Ico 1 p, (2 : ZMod p) ^ p * (i : ZMod p)⁻¹ * ((p - i : ℕ) : ZMod p)⁻¹ := by
        refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
        · intro x hx; rw [mem_filter, mem_product] at hx; exact hx.1.1
        · intro a ha b hb hab; rw [mem_filter] at ha hb; ext <;> omega
        · intro i hi; rw [mem_Ico] at hi
          exact ⟨(i, p - i), mem_filter.mpr ⟨mem_product.mpr ⟨mem_Ico.mpr hi,
            mem_Ico.mpr ⟨by omega, by omega⟩⟩, by omega⟩, rfl⟩
        · intro x hx; rw [mem_filter] at hx; rw [hx.2, show x.2 = p - x.1 by omega]
      rw [hbij]
      have hsimp : ∑ i ∈ Ico 1 p, (2 : ZMod p) ^ p * (i : ZMod p)⁻¹ * ((p - i : ℕ) : ZMod p)⁻¹ =
          -(2 : ZMod p) ^ p * ∑ i ∈ Ico 1 p, (i : ZMod p)⁻¹ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := mem_Ico.mp hi
        have hpi : ((p - i : ℕ) : ZMod p) = -(i : ZMod p) := by
          rw [Nat.cast_sub hi'.2.le, ZMod.natCast_self, zero_sub]
        rw [hpi, inv_neg]; ring
      rw [hsimp, wolstenholme_sq hp5, mul_zero]
    rw [hmid, add_zero]
    congr 1
    · have hfib : (Ico 1 p ×ˢ Ico 1 p).filter (fun x => x.1 + x.2 < p) =
          (Ico 2 p).biUnion (fun r => (Ico 1 r).image (fun i => (i, r - i))) := by
        ext ⟨i, j⟩
        simp only [mem_filter, mem_product, mem_Ico, mem_biUnion, mem_image]
        constructor
        · rintro ⟨⟨hi, hj⟩, hij⟩; exact ⟨i + j, ⟨by omega, hij⟩, i, ⟨hi.1, by omega⟩, Prod.ext rfl (by omega)⟩
        · rintro ⟨r, hr, i', hi', heq⟩
          rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩
          exact ⟨⟨⟨hi'.1, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩
      rw [hfib, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun r hr => ?_
        have hr' := mem_Ico.mp hr
        rw [Finset.sum_image (fun a _ b _ h => congrArg Prod.fst h)]
        have hr0 : (r : ZMod p) ≠ 0 := fun h0 =>
          absurd (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff r p).mp h0)) (by omega)
        have hterm : ∀ i ∈ Ico 1 r,
            (2 : ZMod p) ^ (i + (r - i)) * (i : ZMod p)⁻¹ * ((r - i : ℕ) : ZMod p)⁻¹ =
            (2 : ZMod p) ^ r * (r : ZMod p)⁻¹ * ((i : ZMod p)⁻¹ + ((r - i : ℕ) : ZMod p)⁻¹) := by
          intro i hi
          have hi' := mem_Ico.mp hi
          have hi0 : (i : ZMod p) ≠ 0 := fun h0 =>
            absurd (Nat.le_of_dvd hi'.1 ((ZMod.natCast_eq_zero_iff i p).mp h0)) (by omega)
          have hri0 : ((r - i : ℕ) : ZMod p) ≠ 0 := fun h0 =>
            absurd (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff (r - i) p).mp h0)) (by omega)
          rw [Nat.add_sub_cancel' hi'.2.le]
          have hadd : (i : ZMod p) + ((r - i : ℕ) : ZMod p) = (r : ZMod p) := by
            rw [← Nat.cast_add, Nat.add_sub_cancel' hi'.2.le]
          calc
            (2 : ZMod p) ^ r * (i : ZMod p)⁻¹ * ((r - i : ℕ) : ZMod p)⁻¹
                = (2 : ZMod p) ^ r * ((r : ZMod p)⁻¹ * (r : ZMod p)) * (i : ZMod p)⁻¹ * ((r - i : ℕ) : ZMod p)⁻¹ := by
              rw [inv_mul_cancel₀ hr0, mul_one]
            _ = (2 : ZMod p) ^ r * (r : ZMod p)⁻¹ *
                  (((i : ZMod p) + ((r - i : ℕ) : ZMod p)) * (i : ZMod p)⁻¹ * ((r - i : ℕ) : ZMod p)⁻¹) := by
              rw [hadd]; ring
            _ = (2 : ZMod p) ^ r * (r : ZMod p)⁻¹ * ((i : ZMod p)⁻¹ + ((r - i : ℕ) : ZMod p)⁻¹) := by
              congr 1; field_simp [hi0, hri0]; ring
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
        have hrev : ∑ i ∈ Ico 1 r, ((r - i : ℕ) : ZMod p)⁻¹ = ∑ i ∈ Ico 1 r, (i : ZMod p)⁻¹ := by
          refine Finset.sum_bij (fun i _ => r - i) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro i hi; rw [mem_Ico] at hi ⊢; omega
          · intro a ha b hb hab; rw [mem_Ico] at ha hb; omega
          · intro y hy; rw [mem_Ico] at hy; exact ⟨r - y, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        rw [hrev]
        have hH : ∑ i ∈ Ico 1 r, (i : ZMod p)⁻¹ = H_p p (r - 1) := by simp [H_p, show r - 1 + 1 = r by omega]
        rw [hH]; ring
      · intro r1 _ r2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [mem_image] at hx1 hx2
        obtain ⟨i1, hi1, rfl⟩ := hx1
        obtain ⟨i2, hi2, heq⟩ := hx2
        have h1 := mem_Ico.mp hi1
        have h2 := mem_Ico.mp hi2
        rcases Prod.ext_iff.mp heq with ⟨heq1, heq2⟩
        omega
    · have hfib : (Ico 1 p ×ˢ Ico 1 p).filter (fun x => p < x.1 + x.2) =
          (Ico 1 (p - 1)).biUnion (fun k => (Ico (k + 1) p).image (fun i => (i, p + k - i))) := by
        ext ⟨i, j⟩
        simp only [mem_filter, mem_product, mem_Ico, mem_biUnion, mem_image]
        constructor
        · rintro ⟨⟨hi, hj⟩, hij⟩; exact ⟨i + j - p, ⟨by omega, by omega⟩, i, ⟨by omega, hi.2⟩, Prod.ext rfl (by omega)⟩
        · rintro ⟨k, hk, i', hi', heq⟩
          rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩
          exact ⟨⟨⟨by omega, hi'.2⟩, ⟨by omega, by omega⟩⟩, by omega⟩
      rw [hfib, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hk' := mem_Ico.mp hk
        rw [Finset.sum_image (fun a _ b _ h => congrArg Prod.fst h)]
        have hk0 : (k : ZMod p) ≠ 0 := fun h0 =>
          absurd (Nat.le_of_dvd hk'.1 ((ZMod.natCast_eq_zero_iff k p).mp h0)) (by omega)
        have hterm : ∀ i ∈ Ico (k + 1) p,
            (2 : ZMod p) ^ (i + (p + k - i)) * (i : ZMod p)⁻¹ * ((p + k - i : ℕ) : ZMod p)⁻¹ =
            (2 : ZMod p) ^ (p + k) * (k : ZMod p)⁻¹ * ((i : ZMod p)⁻¹ + ((p + k - i : ℕ) : ZMod p)⁻¹) := by
          intro i hi
          have hi' := mem_Ico.mp hi
          have hi0 : (i : ZMod p) ≠ 0 := fun h0 =>
            absurd (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff i p).mp h0)) (by omega)
          have hpi0 : ((p + k - i : ℕ) : ZMod p) ≠ 0 := fun h0 =>
            absurd (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff (p + k - i) p).mp h0)) (by omega)
          rw [Nat.add_sub_cancel' (by omega : i ≤ p + k)]
          have hadd : (i : ZMod p) + ((p + k - i : ℕ) : ZMod p) = (k : ZMod p) := by
            rw [Nat.cast_sub (by omega : i ≤ p + k), Nat.cast_add, ZMod.natCast_self, zero_add]; ring
          calc
            (2 : ZMod p) ^ (p + k) * (i : ZMod p)⁻¹ * ((p + k - i : ℕ) : ZMod p)⁻¹
                = (2 : ZMod p) ^ (p + k) * ((k : ZMod p)⁻¹ * (k : ZMod p)) * (i : ZMod p)⁻¹ * ((p + k - i : ℕ) : ZMod p)⁻¹ := by
              rw [inv_mul_cancel₀ hk0, mul_one]
            _ = (2 : ZMod p) ^ (p + k) * (k : ZMod p)⁻¹ *
                  (((i : ZMod p) + ((p + k - i : ℕ) : ZMod p)) * (i : ZMod p)⁻¹ * ((p + k - i : ℕ) : ZMod p)⁻¹) := by
              rw [hadd]; ring
            _ = (2 : ZMod p) ^ (p + k) * (k : ZMod p)⁻¹ * ((i : ZMod p)⁻¹ + ((p + k - i : ℕ) : ZMod p)⁻¹) := by
              congr 1; field_simp [hi0, hpi0]; ring
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
        have hfull : ∑ i ∈ Ico 1 p, (i : ZMod p)⁻¹ = 0 := by
          have h1 := wolstenholme_one_zmod_sq hp5
          have hcast := congrArg (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)) h1
          rw [map_sum, map_zero] at hcast
          rw [← hcast]
          refine Finset.sum_congr rfl fun r hr => ?_
          have hr' := mem_Ico.mp hr
          exact (castHom_inv_of_coprime (((hp.coprime_iff_not_dvd.mpr (fun hd => absurd (Nat.le_of_dvd hr'.1 hd) (by omega))).symm).pow_right 2)).symm
        have htail_eq : ∑ i ∈ Ico (k + 1) p, (i : ZMod p)⁻¹ = -H_p p k := by
          have hs := Finset.sum_Ico_consecutive (fun i => (i : ZMod p)⁻¹) (by omega : 1 ≤ k + 1) (by omega : k + 1 ≤ p)
          rw [hfull] at hs
          change H_p p k + ∑ i ∈ Ico (k + 1) p, (i : ZMod p)⁻¹ = 0 at hs
          exact eq_neg_of_add_eq_zero_right hs
        have hrev_tail : ∑ i ∈ Ico (k + 1) p, ((p + k - i : ℕ) : ZMod p)⁻¹ = ∑ i ∈ Ico (k + 1) p, (i : ZMod p)⁻¹ := by
          refine Finset.sum_bij (fun i _ => p + k - i) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro i hi; rw [mem_Ico] at hi ⊢; omega
          · intro a ha b hb hab; rw [mem_Ico] at ha hb; omega
          · intro y hy; rw [mem_Ico] at hy; exact ⟨p + k - y, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        rw [hrev_tail, htail_eq]; ring
      · intro k1 _ k2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [mem_image] at hx1 hx2
        obtain ⟨i1, hi1, rfl⟩ := hx1
        obtain ⟨i2, hi2, heq⟩ := hx2
        have h1 := mem_Ico.mp hi1
        have h2 := mem_Ico.mp hi2
        rcases Prod.ext_iff.mp heq with ⟨heq1, heq2⟩
        omega
  have hS1_eq2 : S1 ^ 2 =
      -2 * (∑ r ∈ Ico 1 p, H_p p (r - 1) * (2 : ZMod p) ^ r * (r : ZMod p)⁻¹) -
      4 * (∑ r ∈ Ico 1 p, (2 : ZMod p) ^ r * (r : ZMod p)⁻¹ ^ 2) := by
    rw [hsplit3]
    have hA : ∑ r ∈ Ico 2 p, (2 : ZMod p) ^ r * (2 * H_p p (r - 1) * (r : ZMod p)⁻¹) =
        2 * ∑ r ∈ Ico 1 (p - 1), H_p p (r - 1) * (2 : ZMod p) ^ r * (r : ZMod p)⁻¹ +
        2 * H_p p (p - 2) * (2 : ZMod p) ^ (p - 1) * ((p - 1 : ℕ) : ZMod p)⁻¹ := by
      have h1bot : ∑ r ∈ Ico 1 (p - 1), H_p p (r - 1) * (2 : ZMod p) ^ r * (r : ZMod p)⁻¹ =
          0 + ∑ r ∈ Ico 2 (p - 1), H_p p (r - 1) * (2 : ZMod p) ^ r * (r : ZMod p)⁻¹ := by
        rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < p - 1)]
        simp [H_p]
      rw [h1bot, zero_add]
      have hp_split : ∑ r ∈ Ico 2 p, (2 : ZMod p) ^ r * (2 * H_p p (r - 1) * (r : ZMod p)⁻¹) =
          ∑ r ∈ Ico 2 (p - 1), (2 : ZMod p) ^ r * (2 * H_p p (r - 1) * (r : ZMod p)⁻¹) +
          (2 : ZMod p) ^ (p - 1) * (2 * H_p p (p - 1 - 1) * ((p - 1 : ℕ) : ZMod p)⁻¹) := by
        have hIco : Ico 2 p = Ico 2 (p - 1 + 1) := congrArg (Ico 2) (by omega)
        rw [hIco, Finset.sum_Ico_succ_top (by omega : 2 ≤ p - 1)]
      rw [hp_split, Finset.mul_sum]
      have hcong : ∑ r ∈ Ico 2 (p - 1), (2 : ZMod p) ^ r * (2 * H_p p (r - 1) * (r : ZMod p)⁻¹) =
          ∑ r ∈ Ico 2 (p - 1), 2 * (H_p p (r - 1) * (2 : ZMod p) ^ r * (r : ZMod p)⁻¹) := by
        refine Finset.sum_congr rfl fun r _ => by ring
      rw [hcong, show p - 1 - 1 = p - 2 by omega]; ring
    have hB : ∑ k ∈ Ico 1 (p - 1), (2 : ZMod p) ^ (p + k) * (-2 * H_p p k * (k : ZMod p)⁻¹) =
        -4 * ∑ k ∈ Ico 1 (p - 1), H_p p (k - 1) * (2 : ZMod p) ^ k * (k : ZMod p)⁻¹ -
        4 * ∑ k ∈ Ico 1 (p - 1), (2 : ZMod p) ^ k * (k : ZMod p)⁻¹ ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := mem_Ico.mp hk
      have hHk : H_p p k = H_p p (k - 1) + (k : ZMod p)⁻¹ := by
        simp only [H_p, show k + 1 = (k - 1 + 1) + 1 by omega]
        rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k - 1 + 1)]
        simp [show k - 1 + 1 = k by omega]
      rw [pow_add, h2p, hHk]; ring
    have htop1 : ∑ r ∈ Ico 1 p, H_p p (r - 1) * (2 : ZMod p) ^ r * (r : ZMod p)⁻¹ =
        ∑ r ∈ Ico 1 (p - 1), H_p p (r - 1) * (2 : ZMod p) ^ r * (r : ZMod p)⁻¹ +
        H_p p (p - 2) * (2 : ZMod p) ^ (p - 1) * ((p - 1 : ℕ) : ZMod p)⁻¹ := by
      have hIco : Ico 1 p = Ico 1 (p - 1 + 1) := congrArg (Ico 1) (by omega)
      rw [hIco, Finset.sum_Ico_succ_top (by omega : 1 ≤ p - 1), show p - 1 - 1 = p - 2 by omega]
    have htop2 : ∑ r ∈ Ico 1 p, (2 : ZMod p) ^ r * (r : ZMod p)⁻¹ ^ 2 =
        ∑ r ∈ Ico 1 (p - 1), (2 : ZMod p) ^ r * (r : ZMod p)⁻¹ ^ 2 +
        (2 : ZMod p) ^ (p - 1) * ((p - 1 : ℕ) : ZMod p)⁻¹ ^ 2 := by
      have hIco : Ico 1 p = Ico 1 (p - 1 + 1) := congrArg (Ico 1) (by omega)
      rw [hIco, Finset.sum_Ico_succ_top (by omega : 1 ≤ p - 1)]
    have hpm1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p), ZMod.natCast_self, zero_sub, Nat.cast_one]
    have hHp2 : H_p p (p - 2) = 1 := by
      have hfull : H_p p (p - 1) = 0 := by
        have h1 := wolstenholme_one_zmod_sq hp5
        have hcast := congrArg (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)) h1
        rw [map_sum, map_zero] at hcast
        rw [← hcast]
        simp only [H_p, show p - 1 + 1 = p by omega]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hr' := mem_Ico.mp hr
        exact (castHom_inv_of_coprime (((hp.coprime_iff_not_dvd.mpr (fun hd => absurd (Nat.le_of_dvd hr'.1 hd) (by omega))).symm).pow_right 2)).symm
      have hstep : H_p p (p - 1) = H_p p (p - 2) + ((p - 1 : ℕ) : ZMod p)⁻¹ := by
        simp only [H_p, show p - 1 + 1 = p by omega, show p - 2 + 1 = p - 1 by omega]
        have hIco : Ico 1 p = Ico 1 (p - 1 + 1) := congrArg (Ico 1) (by omega)
        rw [hIco, Finset.sum_Ico_succ_top (by omega : 1 ≤ p - 1)]
      rw [hfull, hpm1, inv_neg, inv_one] at hstep
      exact eq_of_sub_eq_zero (by linear_combination -hstep)
    rw [hA, hB, htop1, htop2, h2pm1, hpm1, hHp2]; ring
  rw [sum_H_two_pow_div_r hp5, mul_zero, zero_sub, hS1_sq] at hS1_eq2
  have h4ne : (4 : ZMod p) ≠ 0 := fun h0 =>
    absurd (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 4 p).mp h0)) (by omega)
  have heq : (4 : ZMod p) * ((∑ r ∈ Ico 1 p, (2 : ZMod p) ^ r * (r : ZMod p)⁻¹ ^ 2) + (w : ZMod p) ^ 2) = 0 := by
    rw [mul_add, ← neg_neg (4 * ∑ r ∈ Ico 1 p, (2 : ZMod p) ^ r * (r : ZMod p)⁻¹ ^ 2), ← hS1_eq2]
    ring
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp heq).resolve_left h4ne)

private lemma pow_div_padic_ge_two {p j : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (hj : 3 ≤ j) :
    (p : ℤ) ^ 2 ∣ ((p : ℚ) ^ (j - 1) / (j : ℚ)).num := by
  have hp : p.Prime := Fact.out
  have hj_pos : 0 < j := by omega
  have h5_lt : j < 5 ^ (j - 2) := by
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      have h5ge : 5 ≤ 5 ^ (k - 2) := Nat.le_self_pow (by omega) 5
      rw [show k + 1 - 2 = (k - 2) + 1 by omega, pow_succ]
      omega
  have hval_lt : p ^ padicValNat p j ≤ j := Nat.le_of_dvd hj_pos pow_padicValNat_dvd
  have hp_pow : 5 ^ (j - 2) ≤ p ^ (j - 2) := Nat.pow_le_pow_left hp5 (j - 2)
  have hv_lt : padicValNat p j < j - 2 :=
    (Nat.pow_lt_pow_iff_right hp.one_lt).mp (hval_lt.trans_lt (h5_lt.trans_le hp_pow))
  have hpow_val : padicValRat p ((p : ℚ) ^ (j - 1)) = (j - 1 : ℕ) := by
    induction j - 1 with
    | zero => simp
    | succ t iht =>
      rw [pow_succ, padicValRat.mul (pow_ne_zero _ (by exact_mod_cast hp.ne_zero)) (by exact_mod_cast hp.ne_zero),
        padicValRat.self hp.one_lt, iht]
      push_cast; ring
  have hpadic : (2 : ℤ) ≤ padicValRat p ((p : ℚ) ^ (j - 1) / (j : ℚ)) := by
    rw [padicValRat.div (pow_ne_zero _ (by exact_mod_cast hp.ne_zero)) (by exact_mod_cast hj_pos.ne'),
      hpow_val, padicValRat.of_nat]
    omega
  exact (pow_dvd_num_iff_local (p := p) (k := 2) (by decide)).mpr (Or.inr hpadic)

end Helpers

theorem OMA.solution : OMA.R_oeis_a330718_R1.H2 := by
  intro p m hp hp5
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hp_pos : 0 < p := hp.pos
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hflt_dvd : p ∣ 2 ^ (p - 1) - 1 := by
    have h2ne : (2 : ZMod p) ≠ 0 := fun h0 =>
      absurd (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h0)) (by omega)
    have hz := ZMod.pow_card_sub_one_eq_one h2ne
    have hsub : ((2 ^ (p - 1) - 1 : ℕ) : ZMod p) = 0 := by
      have h1 : 1 ≤ 2 ^ (p - 1) := Nat.one_le_pow _ _ (by decide)
      rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hz, sub_self]
    exact (ZMod.natCast_eq_zero_iff _ p).mp hsub
  let w : ℕ := (2 ^ (p - 1) - 1) / p
  have hw : 2 ^ (p - 1) = 1 + p * w := by
    have h1 : 1 ≤ 2 ^ (p - 1) := Nat.one_le_pow _ _ (by decide)
    have hdiv : p * ((2 ^ (p - 1) - 1) / p) = 2 ^ (p - 1) - 1 := Nat.mul_div_cancel' hflt_dvd
    change 2 ^ (p - 1) = 1 + p * ((2 ^ (p - 1) - 1) / p)
    omega
  have hw_q : (2 : ℚ) ^ (p - 1) = 1 + (p : ℚ) * (w : ℚ) := by exact_mod_cast hw
  induction m with
  | zero =>
    simp only [mul_zero, Finset.Icc_eq_empty_of_lt (by decide : 1 > 0), Finset.sum_empty, sub_zero]
    simp
  | succ m ih =>
    let F (k : ℕ) : ℚ :=
      (p : ℚ) * (∑ i ∈ Icc 1 (p * k), ((2 : ℚ) ^ i - 2) / (i : ℚ)) -
        ∑ i ∈ Icc 1 k, ((2 : ℚ) ^ i - 2) / (i : ℚ)
    change (p : ℤ) ^ 3 ∣ (F m).num at ih
    change (p : ℤ) ^ 3 ∣ (F (m + 1)).num
    have hdiff : F (m + 1) - F m = (p : ℚ) * (
        ∑ r ∈ Ico 1 p, ((2 : ℚ) ^ (p * m + r) - 2) / ((p * m + r : ℕ) : ℚ) +
        ((2 : ℚ) ^ (p * (m + 1)) - (2 : ℚ) ^ (m + 1)) / ((p * (m + 1) : ℕ) : ℚ)) := by
      dsimp only [F]
      have hsplit1 : ∑ i ∈ Icc 1 (p * (m + 1)), ((2 : ℚ) ^ i - 2) / (i : ℚ) =
          (∑ i ∈ Icc 1 (p * m), ((2 : ℚ) ^ i - 2) / (i : ℚ)) +
          (∑ r ∈ Ico 1 p, ((2 : ℚ) ^ (p * m + r) - 2) / ((p * m + r : ℕ) : ℚ)) +
          ((2 : ℚ) ^ (p * (m + 1)) - 2) / ((p * (m + 1) : ℕ) : ℚ) := by
        have h1 : Icc 1 (p * (m + 1)) = Ico 1 (p * (m + 1) + 1) := rfl
        have h2 : Icc 1 (p * m) = Ico 1 (p * m + 1) := rfl
        have hcons := Finset.sum_Ico_consecutive (fun i => ((2 : ℚ) ^ i - 2) / (i : ℚ))
          (by omega : 1 ≤ p * m + 1) (by nlinarith : p * m + 1 ≤ p * (m + 1) + 1)
        rw [h1, ← hcons, ← h2]
        have htop : ∑ i ∈ Ico (p * m + 1) (p * (m + 1) + 1), ((2 : ℚ) ^ i - 2) / (i : ℚ) =
            (∑ r ∈ Ico 1 p, ((2 : ℚ) ^ (p * m + r) - 2) / ((p * m + r : ℕ) : ℚ)) +
            ((2 : ℚ) ^ (p * (m + 1)) - 2) / ((p * (m + 1) : ℕ) : ℚ) := by
          rw [Finset.sum_Ico_succ_top (by nlinarith : p * m + 1 ≤ p * (m + 1))]
          congr 1
          refine Finset.sum_bij (fun i _ => i - p * m) ?_ ?_ ?_ ?_
          · intro i hi; rw [mem_Ico] at hi; rw [Nat.mul_succ] at hi; rw [mem_Ico]; omega
          · intro a ha b hb hab; rw [mem_Ico] at ha hb; omega
          · intro r hr; rw [mem_Ico] at hr
            exact ⟨p * m + r, mem_Ico.mpr ⟨by omega, by nlinarith⟩, by omega⟩
          · intro i hi; rw [mem_Ico] at hi; rw [Nat.add_sub_cancel' (by omega)]
        rw [htop, add_assoc]
      have hsplit2 : ∑ i ∈ Icc 1 (m + 1), ((2 : ℚ) ^ i - 2) / (i : ℚ) =
          (∑ i ∈ Icc 1 m, ((2 : ℚ) ^ i - 2) / (i : ℚ)) +
          ((2 : ℚ) ^ (m + 1) - 2) / ((m + 1 : ℕ) : ℚ) := by
        have h1 : Icc 1 (m + 1) = Ico 1 (m + 2) := rfl
        have h2 : Icc 1 m = Ico 1 (m + 1) := rfl
        rw [h1, h2, Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1)]
      rw [hsplit1, hsplit2]
      have hm10 : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hlast : (p : ℚ) * (((2 : ℚ) ^ (p * (m + 1)) - 2) / ((p * (m + 1) : ℕ) : ℚ)) -
          ((2 : ℚ) ^ (m + 1) - 2) / ((m + 1 : ℕ) : ℚ) =
          (p : ℚ) * (((2 : ℚ) ^ (p * (m + 1)) - (2 : ℚ) ^ (m + 1)) / ((p * (m + 1) : ℕ) : ℚ)) := by
        push_cast; field_simp [hp0, hm10]; ring
      linarith [hlast]
    have hpiece : (p : ℤ) ^ 2 ∣
        (∑ r ∈ Ico 1 p, ((2 : ℚ) ^ (p * m + r) - 2) / ((p * m + r : ℕ) : ℚ) +
        ((2 : ℚ) ^ (p * (m + 1)) - (2 : ℚ) ^ (m + 1)) / ((p * (m + 1) : ℕ) : ℚ)).num := by
      let A : ℚ := ((2 : ℚ) ^ (p * (m + 1)) - (2 : ℚ) ^ (m + 1)) / ((p * (m + 1) : ℕ) : ℚ) -
        ((2 : ℚ) ^ (m + 1) * ((w : ℚ) + ((m : ℚ) / 2) * (p : ℚ) * (w : ℚ) ^ 2))
      have hA_dvd : (p : ℤ) ^ 2 ∣ A.num := by
        have hpow_eq : (2 : ℚ) ^ (p * (m + 1)) = (2 : ℚ) ^ (m + 1) * (1 + (p : ℚ) * (w : ℚ)) ^ (m + 1) := by
          calc
            (2 : ℚ) ^ (p * (m + 1)) = (2 : ℚ) ^ (m + 1 + (p - 1) * (m + 1)) := by
              congr 1; have := Nat.sub_add_cancel (by omega : 1 ≤ p); nlinarith
            _ = (2 : ℚ) ^ (m + 1) * ((2 : ℚ) ^ (p - 1)) ^ (m + 1) := by rw [pow_add, pow_mul]
            _ = _ := by rw [hw_q]
        have hbin : (1 + (p : ℚ) * (w : ℚ)) ^ (m + 1) - 1 =
            ∑ j ∈ Ico 1 (m + 2), (Nat.choose (m + 1) j : ℚ) * ((p : ℚ) * (w : ℚ)) ^ j := by
          have h1 : ∑ j ∈ range (m + 2), (Nat.choose (m + 1) j : ℚ) * ((p : ℚ) * (w : ℚ)) ^ j =
              (1 + (p : ℚ) * (w : ℚ)) ^ (m + 1) := by
            have ha := (add_pow ((p : ℚ) * (w : ℚ)) 1 (m + 1)).symm
            simpa only [one_pow, mul_one, add_comm ((p : ℚ) * (w : ℚ)) 1, mul_comm] using ha
          rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < m + 2)] at h1
          simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul] at h1
          linarith
        have hA_eq : A = (2 : ℚ) ^ (m + 1) * ∑ j ∈ Ico 3 (m + 2),
            (((Nat.choose m (j - 1) * w ^ j : ℕ) : ℤ) : ℚ) * ((p : ℚ) ^ (j - 1) / (j : ℚ)) := by
          dsimp only [A]
          have hnum_sub : (2 : ℚ) ^ (m + 1) * (1 + (p : ℚ) * (w : ℚ)) ^ (m + 1) - (2 : ℚ) ^ (m + 1) =
              (2 : ℚ) ^ (m + 1) * ((1 + (p : ℚ) * (w : ℚ)) ^ (m + 1) - 1) := by ring
          rw [hpow_eq, hnum_sub, hbin]
          conv_lhs => lhs; rw [mul_div_assoc]
          have hm10 : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
          have hsplit_sum : ∑ j ∈ Ico 1 (m + 2), (Nat.choose (m + 1) j : ℚ) * ((p : ℚ) * (w : ℚ)) ^ j =
              ((m + 1 : ℕ) : ℚ) * ((p : ℚ) * (w : ℚ)) +
              (((m + 1 : ℕ) * (m : ℚ) / 2) * ((p : ℚ) * (w : ℚ)) ^ 2) +
              ∑ j ∈ Ico 3 (m + 2), (Nat.choose (m + 1) j : ℚ) * ((p : ℚ) * (w : ℚ)) ^ j := by
            by_cases hm0 : m = 0
            · subst hm0
              simp only [zero_add, Nat.cast_zero, mul_zero, zero_div]
              rw [Finset.Ico_eq_empty_of_le (by decide : 2 ≤ 3), Finset.sum_empty, add_zero,
                show Ico 1 2 = {1} by decide, Finset.sum_singleton]
              simp
            · rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < m + 2),
                Finset.sum_eq_sum_Ico_succ_bot (by omega : 2 < m + 2)]
              have hch2 : (Nat.choose (m + 1) 2 : ℚ) = (m + 1 : ℕ) * (m : ℚ) / 2 := by
                have := Nat.choose_two_right (m + 1)
                have hdiv2 : 2 ∣ (m + 1) * m := even_iff_two_dvd.mp (Nat.even_mul_pred_self (m + 1))
                have hq : ((m + 1) * m / 2) * 2 = (m + 1) * m := Nat.div_mul_cancel hdiv2
                have hq2 : (Nat.choose (m + 1) 2 : ℚ) * 2 = ((m + 1 : ℕ) : ℚ) * (m : ℚ) := by
                  rw [this]; exact_mod_cast hq
                linarith
              simp only [Nat.choose_one_right, pow_one, hch2]; push_cast; ring
          rw [hsplit_sum]
          have hdiv12 : (2 : ℚ) ^ (m + 1) * ((((m + 1 : ℕ) : ℚ) * ((p : ℚ) * (w : ℚ)) +
              ((m + 1 : ℕ) : ℚ) * (m : ℚ) / 2 * ((p : ℚ) * (w : ℚ)) ^ 2 +
              ∑ j ∈ Ico 3 (m + 2), (Nat.choose (m + 1) j : ℚ) * ((p : ℚ) * (w : ℚ)) ^ j) /
              ((p * (m + 1) : ℕ) : ℚ)) -
              (2 : ℚ) ^ (m + 1) * ((w : ℚ) + (m : ℚ) / 2 * (p : ℚ) * (w : ℚ) ^ 2) =
              (2 : ℚ) ^ (m + 1) * ∑ j ∈ Ico 3 (m + 2),
                ((Nat.choose (m + 1) j : ℚ) * ((p : ℚ) * (w : ℚ)) ^ j) / ((p * (m + 1) : ℕ) : ℚ) := by
            rw [← Finset.sum_div]
            push_cast; field_simp [hp0, hm10]; ring
          rw [hdiv12, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj' := mem_Ico.mp hj
          have hj0 : (j : ℚ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
          have hchq : (j : ℚ) * (Nat.choose (m + 1) j : ℚ) = ((m + 1 : ℕ) : ℚ) * (Nat.choose m (j - 1) : ℚ) := by
            exact_mod_cast choose_mul_eq (by omega : 1 ≤ j) (n := m + 1)
          have hpj : (p : ℚ) ^ j = (p : ℚ) * (p : ℚ) ^ (j - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ j)]
          have hterm_eq : (Nat.choose (m + 1) j : ℚ) * ((p : ℚ) * (w : ℚ)) ^ j / ((p : ℚ) * ((m : ℚ) + 1)) =
              (Nat.choose m (j - 1) : ℚ) * (w : ℚ) ^ j * ((p : ℚ) ^ (j - 1) / (j : ℚ)) := by
            have hchq' : (j : ℚ) * (Nat.choose (m + 1) j : ℚ) = ((m : ℚ) + 1) * (Nat.choose m (j - 1) : ℚ) := by
              simpa [Nat.cast_add, Nat.cast_one] using hchq
            have hm10' : (m : ℚ) + 1 ≠ 0 := by positivity
            rw [mul_pow, hpj]
            calc
              (Nat.choose (m + 1) j : ℚ) * ((p : ℚ) * (p : ℚ) ^ (j - 1) * (w : ℚ) ^ j) / ((p : ℚ) * ((m : ℚ) + 1))
                  = ((Nat.choose (m + 1) j : ℚ) / ((m : ℚ) + 1)) * (w : ℚ) ^ j * (p : ℚ) ^ (j - 1) := by
                field_simp [hp0, hm10']
              _ = ((Nat.choose m (j - 1) : ℚ) / (j : ℚ)) * (w : ℚ) ^ j * (p : ℚ) ^ (j - 1) := by
                congr 2; rw [div_eq_div_iff hm10' hj0]; linarith [hchq']
              _ = (Nat.choose m (j - 1) : ℚ) * (w : ℚ) ^ j * ((p : ℚ) ^ (j - 1) / (j : ℚ)) := by ring
          push_cast [Nat.cast_mul, Nat.cast_pow]
          rw [hterm_eq]
        rw [hA_eq]
        have hsum_dvd : (p : ℤ) ^ 2 ∣ (∑ j ∈ Ico 3 (m + 2),
            (((Nat.choose m (j - 1) * w ^ j : ℕ) : ℤ) : ℚ) * ((p : ℚ) ^ (j - 1) / (j : ℚ))).num := by
          refine Finset.sum_induction (fun j => (((Nat.choose m (j - 1) * w ^ j : ℕ) : ℤ) : ℚ) * ((p : ℚ) ^ (j - 1) / (j : ℚ)))
            (fun x => (p : ℤ) ^ 2 ∣ x.num) (fun _ _ ha hb => pow_dvd_num_add (by decide) ha hb) (by simp) ?_
          intro j hj
          have hj' := mem_Ico.mp hj
          exact pow_dvd_num_mul_int _ (pow_div_padic_ge_two hp5 hj'.1)
        simpa using pow_dvd_num_mul_int ((2 ^ (m + 1) : ℕ) : ℤ) hsum_dvd
      let B : ℚ := ∑ r ∈ Ico 1 p, (
        ((2 : ℚ) ^ (p * m + r) - 2) / ((p * m + r : ℕ) : ℚ) -
        (((2 : ℚ) ^ (m + r) - 2) / (r : ℚ) +
          (p : ℚ) * (m : ℚ) * ((w : ℚ) * (2 : ℚ) ^ (m + r) / (r : ℚ) - ((2 : ℚ) ^ (m + r) - 2) / ((r ^ 2 : ℕ) : ℚ))))
      have hB_dvd : (p : ℤ) ^ 2 ∣ B.num := by
        have hB_eq : B = ∑ r ∈ Ico 1 p,
            ((((2 ^ (p * m + r) - 2 : ℤ) * (r ^ 2 : ℤ) -
              ((2 ^ (m + r) - 2 : ℤ) * (r : ℤ) +
                (p : ℤ) * (m : ℤ) * ((w : ℤ) * (2 ^ (m + r) : ℤ) * (r : ℤ) - (2 ^ (m + r) - 2 : ℤ))) * (p * m + r : ℤ)) : ℤ) : ℚ) /
            ((r ^ 2 * (p * m + r) : ℕ) : ℚ) := by
          dsimp only [B]
          refine Finset.sum_congr rfl fun r hr => ?_
          have hr' := mem_Ico.mp hr
          have hr0 : (r : ℚ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
          have hpmr0 : ((p * m + r : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : p * m + r ≠ 0)
          push_cast; field_simp [hr0, hpmr0]
        rw [hB_eq]
        refine bridge_zmod_pow (p := p) (k := 2) (by decide) (Ico 1 p)
          (fun r => (2 ^ (p * m + r) - 2 : ℤ) * (r ^ 2 : ℤ) -
            ((2 ^ (m + r) - 2 : ℤ) * (r : ℤ) +
              (p : ℤ) * (m : ℤ) * ((w : ℤ) * (2 ^ (m + r) : ℤ) * (r : ℤ) - (2 ^ (m + r) - 2 : ℤ))) * (p * m + r : ℤ))
          (fun r => r ^ 2 * (p * m + r)) ?_ ?_
        · intro r hr hd
          have hr' := mem_Ico.mp hr
          rcases hp.dvd_mul.mp hd with h1 | h2
          · exact absurd (Nat.le_of_dvd hr'.1 (hp.dvd_of_dvd_pow h1)) (by omega)
          · have hpr : p ∣ r := (Nat.dvd_add_right (dvd_mul_right p m)).mp h2
            exact absurd (Nat.le_of_dvd hr'.1 hpr) (by omega)
        · refine Finset.sum_eq_zero fun r _ => ?_
          have hp2 : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
            rw [← Nat.cast_mul, ← pow_two, ZMod.natCast_self]
          have hpow_z : ((2 : ZMod (p ^ 2)) ^ (p * m + r)) =
              (2 : ZMod (p ^ 2)) ^ (m + r) * (1 + (p : ZMod (p ^ 2)) * (m : ZMod (p ^ 2)) * (w : ZMod (p ^ 2))) := by
            have h1 : (2 : ZMod (p ^ 2)) ^ (p - 1) = 1 + (p : ZMod (p ^ 2)) * (w : ZMod (p ^ 2)) := by
              exact_mod_cast congrArg (Nat.cast (R := ZMod (p ^ 2))) hw
            have hlin : ∀ k : ℕ, (1 + (p : ZMod (p ^ 2)) * (w : ZMod (p ^ 2))) ^ k =
                1 + (k : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * (w : ZMod (p ^ 2)) := by
              intro k
              induction k with
              | zero => simp
              | succ k ihk =>
                have hcastk : ((k + 1 : ℕ) : ZMod (p ^ 2)) = (k : ZMod (p ^ 2)) + 1 := by push_cast; rfl
                calc
                  (1 + (p : ZMod (p ^ 2)) * (w : ZMod (p ^ 2))) ^ (k + 1)
                      = (1 + (p : ZMod (p ^ 2)) * (w : ZMod (p ^ 2))) ^ k *
                          (1 + (p : ZMod (p ^ 2)) * (w : ZMod (p ^ 2))) := pow_succ _ k
                  _ = (1 + (k : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * (w : ZMod (p ^ 2))) *
                          (1 + (p : ZMod (p ^ 2)) * (w : ZMod (p ^ 2))) := by rw [ihk]
                  _ = 1 + ((k : ZMod (p ^ 2)) + 1) * (p : ZMod (p ^ 2)) * (w : ZMod (p ^ 2)) +
                          (k : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) * (w : ZMod (p ^ 2)) ^ 2 := by ring
                  _ = 1 + ((k + 1 : ℕ) : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * (w : ZMod (p ^ 2)) := by
                    rw [hp2, mul_zero, zero_mul, add_zero, hcastk]
            have hpm : p * m + r = (m + r) + (p - 1) * m := by
              have := Nat.sub_add_cancel (by omega : 1 ≤ p); nlinarith
            rw [hpm, pow_add, pow_mul, h1, hlin m]
            ring
          have hnum0 : (((2 ^ (p * m + r) - 2 : ℤ) * (r ^ 2 : ℤ) -
              ((2 ^ (m + r) - 2 : ℤ) * (r : ℤ) +
                (p : ℤ) * (m : ℤ) * ((w : ℤ) * (2 ^ (m + r) : ℤ) * (r : ℤ) - (2 ^ (m + r) - 2 : ℤ))) * (p * m + r : ℤ) : ℤ) : ZMod (p ^ 2)) = 0 := by
            push_cast; rw [hpow_z]
            have hcalc : ((2 : ZMod (p ^ 2)) ^ (m + r) * (1 + (p : ZMod (p ^ 2)) * (m : ZMod (p ^ 2)) * (w : ZMod (p ^ 2))) - 2) * (r : ZMod (p ^ 2)) ^ 2 -
                (((2 : ZMod (p ^ 2)) ^ (m + r) - 2) * (r : ZMod (p ^ 2)) +
                  (p : ZMod (p ^ 2)) * (m : ZMod (p ^ 2)) * ((w : ZMod (p ^ 2)) * (2 : ZMod (p ^ 2)) ^ (m + r) * (r : ZMod (p ^ 2)) - ((2 : ZMod (p ^ 2)) ^ (m + r) - 2))) *
                  ((p : ZMod (p ^ 2)) * (m : ZMod (p ^ 2)) + (r : ZMod (p ^ 2))) =
                -((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) * (m : ZMod (p ^ 2)) ^ 2 *
                  ((w : ZMod (p ^ 2)) * (2 : ZMod (p ^ 2)) ^ (m + r) * (r : ZMod (p ^ 2)) - ((2 : ZMod (p ^ 2)) ^ (m + r) - 2)) := by
              ring
            rw [hcalc, hp2, neg_zero, zero_mul, zero_mul]
          rw [hnum0, zero_mul]
      let C : ℚ := (∑ r ∈ Ico 1 p, (
        ((2 : ℚ) ^ (m + r) - 2) / (r : ℚ) +
        (p : ℚ) * (m : ℚ) * ((w : ℚ) * (2 : ℚ) ^ (m + r) / (r : ℚ) - ((2 : ℚ) ^ (m + r) - 2) / ((r ^ 2 : ℕ) : ℚ)))) +
        (2 : ℚ) ^ (m + 1) * ((w : ℚ) + ((m : ℚ) / 2) * (p : ℚ) * (w : ℚ) ^ 2)
      have hC_dvd : (p : ℤ) ^ 2 ∣ C.num := by
        let S1q : ℚ := ∑ r ∈ Ico 1 p, (2 : ℚ) ^ r / (r : ℚ) + 2 * (w : ℚ)
        let H1q : ℚ := ∑ r ∈ Ico 1 p, (1 : ℚ) / (r : ℚ)
        let H2q : ℚ := ∑ r ∈ Ico 1 p, (1 : ℚ) / ((r ^ 2 : ℕ) : ℚ)
        let S2q : ℚ := ∑ r ∈ Ico 1 p, (2 : ℚ) ^ r / ((r ^ 2 : ℕ) : ℚ) + (w : ℚ) ^ 2
        have hS1q : (p : ℤ) ^ 2 ∣ S1q.num := by
          have h2p : ((2 : ℚ) ^ p - 2) / (p : ℚ) = 2 * (w : ℚ) := by
            have h2pow : (2 : ℚ) ^ p = 2 * (2 : ℚ) ^ (p - 1) := by
              rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ p)]
            have h2p_eq : (2 : ℚ) ^ p - 2 = (p : ℚ) * (2 * (w : ℚ)) := by
              rw [h2pow, hw_q]; ring
            rw [h2p_eq, mul_div_cancel_left₀ _ hp0]
          simpa [S1q, h2p] using sum_two_pow_div_r hp5
        have hH1q : (p : ℤ) ^ 2 ∣ H1q.num := wolstenholme_one hp5
        have hH2q : (p : ℤ) ^ 1 ∣ H2q.num := by
          refine bridge_zmod_one (p := p) (Ico 1 p) (fun _ => 1) (fun r => r ^ 2)
            (fun r hr hd => by have hr' := mem_Ico.mp hr; exact absurd (Nat.le_of_dvd hr'.1 (hp.dvd_of_dvd_pow hd)) (by omega))
            (by
              simp only [Int.cast_one, one_mul, Nat.cast_pow]
              simp_rw [← inv_pow]
              exact wolstenholme_sq hp5)
        have hS2q : (p : ℤ) ^ 1 ∣ S2q.num := by
          have hS2_eq : S2q = ∑ r ∈ Ico 1 p, ((if r = 1 then (2 : ℤ) + (w : ℤ) ^ 2 else (2 : ℤ) ^ r : ℤ) : ℚ) / ((r ^ 2 : ℕ) : ℚ) := by
            dsimp only [S2q]
            rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < p)]
            have h1_eq : ∑ r ∈ Ico 2 p, ((if r = 1 then (2 : ℤ) + (w : ℤ) ^ 2 else (2 : ℤ) ^ r : ℤ) : ℚ) / ((r ^ 2 : ℕ) : ℚ) =
                ∑ r ∈ Ico 2 p, (2 : ℚ) ^ r / ((r ^ 2 : ℕ) : ℚ) := by
              refine Finset.sum_congr rfl fun r hr => ?_
              simp [show r ≠ 1 by have := (mem_Ico.mp hr).1; omega]
            rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < p) (f := fun r => ((if r = 1 then (2 : ℤ) + (w : ℤ) ^ 2 else (2 : ℤ) ^ r : ℤ) : ℚ) / ((r ^ 2 : ℕ) : ℚ)), h1_eq, if_pos rfl]
            push_cast; ring
          rw [hS2_eq]
          refine bridge_zmod_one (p := p) (Ico 1 p)
            (fun r => if r = 1 then 2 + (w : ℤ) ^ 2 else (2 : ℤ) ^ r) (fun r => r ^ 2)
            (fun r hr hd => by have hr' := mem_Ico.mp hr; exact absurd (Nat.le_of_dvd hr'.1 (hp.dvd_of_dvd_pow hd)) (by omega))
            ?_
          rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < p)]
          have htail : ∑ r ∈ Ico 2 p, ((if r = 1 then (2 : ℤ) + (w : ℤ) ^ 2 else (2 : ℤ) ^ r : ℤ) : ZMod p) * ((r ^ 2 : ℕ) : ZMod p)⁻¹ =
              ∑ r ∈ Ico 2 p, (2 : ZMod p) ^ r * (r : ZMod p)⁻¹ ^ 2 := by
            refine Finset.sum_congr rfl fun r hr => ?_
            simp [show r ≠ 1 by have := (mem_Ico.mp hr).1; omega, inv_pow]
          rw [htail, if_pos rfl]
          have hmain := sum_two_pow_div_r_sq hp5 w hw
          rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < p)] at hmain
          simp only [Int.cast_add, Int.cast_ofNat, Int.cast_pow, Int.cast_natCast,
            Nat.cast_one, one_pow, inv_one, mul_one, pow_one] at hmain ⊢
          linear_combination hmain
        have hC_eq : C =
            ((2 ^ m : ℕ) : ℤ) * S1q +
            ((m * w * 2 ^ m : ℕ) : ℤ) * ((p : ℚ) * S1q) -
            (2 : ℤ) * H1q +
            ((2 * m : ℕ) : ℤ) * ((p : ℚ) * H2q) -
            ((m * 2 ^ m : ℕ) : ℤ) * ((p : ℚ) * S2q) := by
          dsimp only [C, S1q, H1q, H2q, S2q]
          have hpow1 : ∑ r ∈ Ico 1 p, (2 : ℚ) ^ (m + r) / (r : ℚ) =
              (2 : ℚ) ^ m * ∑ r ∈ Ico 1 p, (2 : ℚ) ^ r / (r : ℚ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by rw [pow_add]; ring
          have hpow2 : ∑ r ∈ Ico 1 p, (2 : ℚ) ^ (m + r) / ((r ^ 2 : ℕ) : ℚ) =
              (2 : ℚ) ^ m * ∑ r ∈ Ico 1 p, (2 : ℚ) ^ r / ((r ^ 2 : ℕ) : ℚ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by rw [pow_add]; ring
          have hsum_C : ∑ r ∈ Ico 1 p, (
              ((2 : ℚ) ^ (m + r) - 2) / (r : ℚ) +
              (p : ℚ) * (m : ℚ) * ((w : ℚ) * (2 : ℚ) ^ (m + r) / (r : ℚ) - ((2 : ℚ) ^ (m + r) - 2) / ((r ^ 2 : ℕ) : ℚ))) =
              (1 + (p : ℚ) * (m : ℚ) * (w : ℚ)) * (∑ r ∈ Ico 1 p, (2 : ℚ) ^ (m + r) / (r : ℚ)) -
              2 * H1q -
              (p : ℚ) * (m : ℚ) * (∑ r ∈ Ico 1 p, (2 : ℚ) ^ (m + r) / ((r ^ 2 : ℕ) : ℚ)) +
              2 * (p : ℚ) * (m : ℚ) * H2q := by
            dsimp only [H1q, H2q]
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun r _ => by ring
          rw [hsum_C, hpow1, hpow2]
          dsimp only [H1q, H2q]
          push_cast; ring
        rw [hC_eq]
        have hp_H2q : (p : ℤ) ^ 2 ∣ ((p : ℚ) * H2q).num := pow_succ_dvd_num_mul (p := p) (k := 1) (by decide) hH2q
        have hp_S2q : (p : ℤ) ^ 2 ∣ ((p : ℚ) * S2q).num := pow_succ_dvd_num_mul (p := p) (k := 1) (by decide) hS2q
        have hp_S1q : (p : ℤ) ^ 2 ∣ ((p : ℚ) * S1q).num :=
          (pow_dvd_pow (p : ℤ) (by decide : 2 ≤ 3)).trans (pow_succ_dvd_num_mul (p := p) (k := 2) (by decide) hS1q)
        have h1 := pow_dvd_num_mul_int ((2 ^ m : ℕ) : ℤ) hS1q
        have h2 := pow_dvd_num_mul_int ((m * w * 2 ^ m : ℕ) : ℤ) hp_S1q
        have h3 := pow_dvd_num_mul_int (2 : ℤ) hH1q
        have h4 := pow_dvd_num_mul_int ((2 * m : ℕ) : ℤ) hp_H2q
        have h5 := pow_dvd_num_mul_int ((m * 2 ^ m : ℕ) : ℤ) hp_S2q
        exact pow_dvd_num_sub (by decide) (pow_dvd_num_add (by decide) (pow_dvd_num_sub (by decide) (pow_dvd_num_add (by decide) h1 h2) h3) h4) h5
      have hsum_ABC : ∑ r ∈ Ico 1 p, ((2 : ℚ) ^ (p * m + r) - 2) / ((p * m + r : ℕ) : ℚ) +
          ((2 : ℚ) ^ (p * (m + 1)) - (2 : ℚ) ^ (m + 1)) / ((p * (m + 1) : ℕ) : ℚ) = A + B + C := by
        dsimp only [A, B, C]
        have hsum_BC : ∑ r ∈ Ico 1 p, (((2 : ℚ) ^ (p * m + r) - 2) / ((p * m + r : ℕ) : ℚ) -
            (((2 : ℚ) ^ (m + r) - 2) / (r : ℚ) +
              (p : ℚ) * (m : ℚ) * ((w : ℚ) * (2 : ℚ) ^ (m + r) / (r : ℚ) - ((2 : ℚ) ^ (m + r) - 2) / ((r ^ 2 : ℕ) : ℚ)))) +
            ∑ r ∈ Ico 1 p, (((2 : ℚ) ^ (m + r) - 2) / (r : ℚ) +
              (p : ℚ) * (m : ℚ) * ((w : ℚ) * (2 : ℚ) ^ (m + r) / (r : ℚ) - ((2 : ℚ) ^ (m + r) - 2) / ((r ^ 2 : ℕ) : ℚ))) =
            ∑ r ∈ Ico 1 p, ((2 : ℚ) ^ (p * m + r) - 2) / ((p * m + r : ℕ) : ℚ) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => by ring
        rw [← hsum_BC]
        ring
      rw [hsum_ABC]
      exact pow_dvd_num_add (by decide) (pow_dvd_num_add (by decide) hA_dvd hB_dvd) hC_dvd
    have hdiff_dvd : (p : ℤ) ^ 3 ∣ (F (m + 1) - F m).num := by
      rw [hdiff]
      exact pow_succ_dvd_num_mul (p := p) (k := 2) (by decide) hpiece
    have hFm1 : F (m + 1) = F m + (F (m + 1) - F m) := by ring
    rw [hFm1]
    exact pow_dvd_num_add (by decide) ih hdiff_dvd
