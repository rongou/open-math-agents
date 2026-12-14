import OMAStatements.S_mo_222334
/- References:
H. A. Helfgott, Quotients of an extension of the Higman group, 2015, https://mathoverflow.net/questions/222334
Graham Higman, A finitely generated infinite simple group, 1951, https://doi.org/10.1112/jlms/s1-26.1.61
-/

namespace OMA.Higman222334

variable {K : Type*} [Group K]

lemma conj_iter {x y : K} (h : y * x * y⁻¹ = x ^ 2) (n : ℕ) :
    y ^ n * x * (y ^ n)⁻¹ = x ^ (2 ^ n : ℕ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      y ^ (n + 1) * x * (y ^ (n + 1))⁻¹ =
          y * (y ^ n * x * (y ^ n)⁻¹) * y⁻¹ := by rw [pow_succ']; group
      _ = y * x ^ (2 ^ n : ℕ) * y⁻¹ := by rw [ih]
      _ = (y * x * y⁻¹) ^ (2 ^ n : ℕ) := by
        simpa only [MulAut.conj_apply] using (map_pow (MulAut.conj y) x (2 ^ n))
      _ = x ^ (2 ^ (n + 1) : ℕ) := by rw [h, ← pow_mul, pow_succ']

lemma slide {x y : K} (h : y * x * y⁻¹ = x ^ 2) (i j : ℤ) (hj : 0 ≤ j) :
    y ^ j * x ^ i = x ^ (i * (2 : ℤ) ^ j.toNat) * y ^ j := by
  apply mul_inv_eq_iff_eq_mul.mp
  calc
    y ^ j * x ^ i * (y ^ j)⁻¹ = (y ^ j * x * (y ^ j)⁻¹) ^ i :=
      by simpa only [MulAut.conj_apply] using (map_zpow (MulAut.conj (y ^ j)) x i)
    _ = x ^ (i * (2 : ℤ) ^ j.toNat) := by
      have hj' : y ^ j = y ^ j.toNat := by conv_lhs => rw [← Int.toNat_of_nonneg hj, zpow_natCast]
      rw [hj', conj_iter h, mul_comm i, zpow_mul]
      have hh : (2 : ℤ) ^ j.toNat = ((2 ^ j.toNat : ℕ) : ℤ) := by simp
      rw [hh, zpow_natCast]

lemma pair_shift {x y : K} (h : y * x * y⁻¹ = x ^ 2) (i j k l n : ℤ)
    (hn : 0 ≤ n) (hnj : 0 ≤ n + j) :
    y ^ n * ((x ^ i * y ^ j) * (x ^ k * y ^ l)) * (y ^ n)⁻¹ =
      x ^ (i * (2 : ℤ) ^ n.toNat + k * (2 : ℤ) ^ (n + j).toNat) * y ^ (j + l) := by
  calc
    _ = (y ^ n * x ^ i) * y ^ j * x ^ k * y ^ l * (y ^ n)⁻¹ := by group
    _ = x ^ (i * (2 : ℤ) ^ n.toNat) * (y ^ (n + j) * x ^ k) * y ^ l * (y ^ n)⁻¹ := by
      rw [slide h i n hn, zpow_add]; group
    _ = _ := by rw [slide h k (n + j) hnj, zpow_add x]; group

lemma conj_pow_eq {x y g : K} (h : y * x * y⁻¹ = x ^ 2) (n : ℤ) (hn : 0 ≤ n)
    (m : ℤ) (he : y ^ n * g * (y ^ n)⁻¹ = x ^ m) :
    g ^ (2 ^ n.toNat : ℕ) = x ^ m := by
  apply (MulAut.conj (y ^ n)).injective
  rw [map_pow]
  change (y ^ n * g * (y ^ n)⁻¹) ^ (2 ^ n.toNat : ℕ) =
    y ^ n * x ^ m * (y ^ n)⁻¹
  rw [he, slide h m n hn, mul_assoc, mul_inv_cancel, mul_one, ← zpow_natCast, ← zpow_mul]
  push_cast
  ring_nf

lemma comm_pow {x y : K} (h : y * x * y⁻¹ = x ^ 2) (i j k l : ℤ) :
    ∃ (n : ℕ) (m : ℤ),
      ((x ^ i * y ^ j) * (x ^ k * y ^ l) * ((x ^ k * y ^ l) * (x ^ i * y ^ j))⁻¹) ^
          (2 ^ n : ℕ) = x ^ m ∧ (m = 0 → Commute (x ^ i * y ^ j) (x ^ k * y ^ l)) := by
  let n : ℤ := max 0 (max (-j) (-l))
  have hn : 0 ≤ n := le_max_left ..
  have hnj : 0 ≤ n + j := by
    have : -j ≤ n := (le_max_left ..).trans (le_max_right ..)
    omega
  have hnl : 0 ≤ n + l := by
    have : -l ≤ n := (le_max_right ..).trans (le_max_right ..)
    omega
  let u := (x ^ i * y ^ j) * (x ^ k * y ^ l)
  let v := (x ^ k * y ^ l) * (x ^ i * y ^ j)
  let m := i * (2 : ℤ) ^ n.toNat + k * 2 ^ (n + j).toNat -
    (k * 2 ^ n.toNat + i * 2 ^ (n + l).toNat)
  have he : (MulAut.conj (y ^ n)) (u * v⁻¹) = x ^ m := by
    rw [map_mul, map_inv]
    change (y ^ n * u * (y ^ n)⁻¹) * (y ^ n * v * (y ^ n)⁻¹)⁻¹ = _
    unfold u v m
    rw [pair_shift h _ _ _ _ n hn hnj, pair_shift h _ _ _ _ n hn hnl,
      add_comm l j, zpow_sub]
    group
  refine ⟨n.toNat, m, conj_pow_eq h n hn m he, ?_⟩
  intro hm
  rw [hm, zpow_zero] at he
  have hh : u * v⁻¹ = 1 := (MulAut.conj (y ^ n)).injective (he.trans (map_one _).symm)
  exact mul_inv_eq_one.mp hh

lemma comm_pow_left {x y : K} (h : y * x * y⁻¹ = x ^ 2) (i j k l : ℤ) :
    ∃ (n : ℕ) (m : ℤ),
      (((x ^ k * y ^ l) * (x ^ i * y ^ j))⁻¹ * ((x ^ i * y ^ j) * (x ^ k * y ^ l))) ^
        (2 ^ n : ℕ) = x ^ m := by
  let n : ℤ := max 0 (-j) + max 0 (-l)
  have h1 : 0 ≤ max 0 (-j) := le_max_left ..
  have h2 : 0 ≤ max 0 (-l) := le_max_left ..
  have h3 : -j ≤ max 0 (-j) := le_max_right ..
  have h4 : -l ≤ max 0 (-l) := le_max_right ..
  have hn : 0 ≤ n := by dsimp [n]; omega
  have hnj : 0 ≤ n + j := by dsimp [n]; omega
  have hnl : 0 ≤ n + l := by dsimp [n]; omega
  have hnm : 0 ≤ n + j + l := by dsimp [n]; omega
  let u := (x ^ i * y ^ j) * (x ^ k * y ^ l)
  let v := (x ^ k * y ^ l) * (x ^ i * y ^ j)
  let m := i * (2 : ℤ) ^ n.toNat + k * 2 ^ (n + j).toNat -
    (k * 2 ^ n.toNat + i * 2 ^ (n + l).toNat)
  have he : y ^ (n + j + l) * (v⁻¹ * u) * (y ^ (n + j + l))⁻¹ = x ^ m := by
    calc
      _ = y ^ (j + l) * ((y ^ n * v * (y ^ n)⁻¹)⁻¹ * (y ^ n * u * (y ^ n)⁻¹)) *
          (y ^ (j + l))⁻¹ := by
            rw [add_assoc, add_comm n (j + l), zpow_add]; group
      _ = _ := by
        unfold u v m
        rw [pair_shift h _ _ _ _ n hn hnj, pair_shift h _ _ _ _ n hn hnl,
          add_comm l j, zpow_sub]
        group
  exact ⟨(n + j + l).toNat, m, conj_pow_eq h _ hnm m he⟩

lemma no_opposite_power {x y z : K} (hxy : y * x * y⁻¹ = x ^ 2)
    (hyz : z * y * z⁻¹ = y ^ 2)
    (hinf : Function.Injective fun n : ℤ => x ^ n)
    (i j : ℤ) (hij : x ^ i = z ^ j) : i = 0 := by
  suffices aux : ∀ (a b : ℤ), 0 < b → x ^ a = z ^ b → False by
    rcases lt_trichotomy j 0 with hj | rfl | hj
    · exact False.elim (aux (-i) (-j) (by omega) (by simpa only [zpow_neg] using congrArg Inv.inv hij))
    · exact hinf (by simpa only [zpow_zero] using hij)
    · exact False.elim (aux i j hj hij)
  intro a b hb eq
  have hby : z ^ b * y * (z ^ b)⁻¹ = y ^ (2 ^ b.toNat : ℕ) := by
    conv_lhs => rw [← Int.toNat_of_nonneg hb.le, zpow_natCast]
    exact conj_iter hyz b.toNat
  have hc : x ^ a * y * (x ^ a)⁻¹ = y ^ (2 ^ b.toNat : ℕ) := by simpa only [eq] using hby
  have hcon : (MulAut.conj (x ^ a)) x = x := by
    change x ^ a * x * (x ^ a)⁻¹ = x
    group
  have hnew := congrArg (MulAut.conj (x ^ a)) hxy
  rw [map_mul, map_mul, map_inv, map_pow, hcon] at hnew
  change (x ^ a * y * (x ^ a)⁻¹) * x * (x ^ a * y * (x ^ a)⁻¹)⁻¹ = x ^ 2 at hnew
  rw [hc, conj_iter hxy] at hnew
  have hn : (2 : ℕ) ^ b.toNat > 1 := by
    have hb' : 0 < b.toNat := by omega
    simpa using Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) hb'
  have hbig := Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) hn
  have heq := hinf (by simpa only [zpow_natCast, pow_one] using hnew :
    x ^ ((2 ^ (2 ^ b.toNat) : ℕ) : ℤ) = x ^ ((2 ^ 1 : ℕ) : ℤ))
  omega

lemma no_opposite_comm {x y z w : K}
    (hxy : y * x * y⁻¹ = x ^ 2) (hyz : z * y * z⁻¹ = y ^ 2)
    (hzw : w * z * w⁻¹ = z ^ 2)
    (hinf : Function.Injective fun n : ℤ => x ^ n)
    (i j k l I J L M : ℤ)
    (h : (x ^ i * y ^ j) * (z ^ k * w ^ l) = 1)
    (h' : (x ^ I * y ^ J) * (z ^ L * w ^ M) = 1) :
    Commute (x ^ i * y ^ j) (x ^ I * y ^ J) := by
  obtain ⟨n, m, hn, hm⟩ := comm_pow hxy i j I J
  obtain ⟨N, P, hN⟩ := comm_pow_left hzw k l L M
  have hi := inv_eq_of_mul_eq_one_left h
  have hI := inv_eq_of_mul_eq_one_left h'
  have he :
      (x ^ i * y ^ j) * (x ^ I * y ^ J) * ((x ^ I * y ^ J) * (x ^ i * y ^ j))⁻¹ =
        ((z ^ L * w ^ M) * (z ^ k * w ^ l))⁻¹ * ((z ^ k * w ^ l) * (z ^ L * w ^ M)) := by
    rw [← hi, ← hI]
    group
  rw [← he] at hN
  have hpow : x ^ (m * (2 : ℤ) ^ N) = z ^ (P * (2 : ℤ) ^ n) := by
    have hc := (congrArg (fun g : K => g ^ (2 ^ N : ℕ)) hn).symm.trans
      (show _ = _ from (pow_mul ..).symm.trans ((congrArg (fun t : ℕ => _ ^ t) (mul_comm ..)).trans
        ((pow_mul ..).trans (congrArg (fun g : K => g ^ (2 ^ n : ℕ)) hN))))
    have e (t : ℕ) : (2 : ℤ) ^ t = ((2 ^ t : ℕ) : ℤ) := by simp
    rw [zpow_mul, zpow_mul, e N, e n, zpow_natCast, zpow_natCast]
    exact hc
  have hzero := no_opposite_power hxy hyz hinf _ _ hpow
  exact hm ((mul_eq_zero.mp hzero).resolve_right (pow_ne_zero _ (by decide)))

lemma commute_exponents {x y : K} (hxy : y * x * y⁻¹ = x ^ 2)
    (hinf : Function.Injective fun n : ℤ => x ^ n)
    (i j k l : ℤ) (hc : Commute (x ^ i * y ^ j) (x ^ k * y ^ l)) :
    (i : ℚ) * (2 ^ l - 1) = (k : ℚ) * (2 ^ j - 1) := by
  let n : ℤ := max 0 (max (-j) (-l))
  have hn : 0 ≤ n := le_max_left ..
  have hnj : 0 ≤ n + j := by
    have : -j ≤ n := (le_max_left ..).trans (le_max_right ..)
    omega
  have hnl : 0 ≤ n + l := by
    have : -l ≤ n := (le_max_right ..).trans (le_max_right ..)
    omega
  have hh := congrArg (fun u : K => y ^ n * u * (y ^ n)⁻¹) hc.eq
  rw [pair_shift hxy _ _ _ _ n hn hnj, pair_shift hxy _ _ _ _ n hn hnl, add_comm l j] at hh
  have he := congrArg (fun t : ℤ => (t : ℚ)) (hinf (mul_right_cancel hh))
  push_cast at he
  have cast_pow (m : ℤ) (hm : 0 ≤ m) : (2 : ℚ) ^ m.toNat = (2 : ℚ) ^ m := by
    conv_rhs => rw [← Int.toNat_of_nonneg hm, zpow_natCast]
  rw [cast_pow _ hn, cast_pow _ hnj, cast_pow _ hnl, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0),
    zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)] at he
  have hz : (2 : ℚ) ^ n ≠ 0 := by positivity
  apply mul_left_cancel₀ hz
  linear_combination -he

lemma inverse_pair {x y : K} (h : y * x * y⁻¹ = x ^ 2) (i j : ℤ) (hj : j ≤ 0) :
    (x ^ i * y ^ j)⁻¹ = x ^ (-i * (2 : ℤ) ^ (-j).toNat) * y ^ (-j) := by
  rw [mul_inv_rev, ← zpow_neg, ← zpow_neg, slide h _ _ (by omega)]

lemma square_pair {x y : K} (h : y * x * y⁻¹ = x ^ 2) (i j : ℤ) (hj : 0 ≤ j) :
    (x ^ i * y ^ j) ^ 2 = x ^ (i * (1 + (2 : ℤ) ^ j.toNat)) * y ^ (2 * j) := by
  rw [pow_two, mul_assoc (x ^ i), ← mul_assoc (y ^ j), slide h i j hj,
    mul_assoc (x ^ (i * _)), ← zpow_add, ← mul_assoc, ← zpow_add]
  congr 2 <;> ring

end OMA.Higman222334

namespace OMA.Higman222334

lemma two_zpow_pos (n : ℤ) : 0 < (2 : ℚ) ^ n := zpow_pos (by norm_num) n

lemma two_zpow_lt {m n : ℤ} (h : m < n) : (2 : ℚ) ^ m < (2 : ℚ) ^ n :=
  zpow_lt_zpow_right₀ (by norm_num) h

lemma two_zpow_le {m n : ℤ} (h : m ≤ n) : (2 : ℚ) ^ m ≤ (2 : ℚ) ^ n :=
  zpow_le_zpow_right₀ (by norm_num) h

lemma two_zpow_cast (n : ℤ) (hn : 0 ≤ n) : (2 : ℚ) ^ n = ((2 : ℤ) ^ n.toNat : ℤ) := by
  push_cast
  conv_lhs => rw [← Int.toNat_of_nonneg hn, zpow_natCast]

lemma two_zpow_sub_ne_zero {n : ℤ} (h : n ≠ 0) : (2 : ℚ) ^ n - 1 ≠ 0 := by
  have hmono : StrictMono (fun j : ℤ => (2 : ℚ) ^ j) := fun _ _ => two_zpow_lt
  intro he
  apply h
  apply hmono.injective
  simpa only [zpow_zero] using sub_eq_zero.mp he

lemma int_lt_two_toNat (n : ℤ) (hn : 0 ≤ n) : n < (2 : ℤ) ^ n.toNat := by
  have h : n.toNat < (2 : ℕ) ^ n.toNat := Nat.lt_pow_self (by decide)
  have h' : (n.toNat : ℤ) < (2 : ℤ) ^ n.toNat := by exact_mod_cast h
  simpa only [Int.toNat_of_nonneg hn] using h'

lemma positive_negative_pattern (i j k l : ℤ)
    (hi : 0 < i) (hj : 0 < j) (hk : k < 0) (hl : l < 0)
    (h1 : (i : ℚ) * (2 ^ l - 1) = (k : ℚ) * (2 ^ j - 1))
    (h2 : (j : ℚ) * (2 ^ i - 1) = (l : ℚ) * (2 ^ k - 1)) : False := by
  have hmul := congrArg (fun u : ℚ => u * (2 : ℚ) ^ (-l)) h1
  change (i : ℚ) * (2 ^ l - 1) * 2 ^ (-l) = (k : ℚ) * (2 ^ j - 1) * 2 ^ (-l) at hmul
  have hh : (2 : ℚ) ^ l * 2 ^ (-l) = 1 := by
    rw [← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), add_neg_cancel, zpow_zero]
  rw [mul_assoc, sub_mul, hh, one_mul] at hmul
  rw [two_zpow_cast _ (by omega : 0 ≤ -l), two_zpow_cast _ hj.le] at hmul
  have hh' : i * (1 - (2 : ℤ) ^ (-l).toNat) =
      k * ((2 : ℤ) ^ j.toNat - 1) * (2 : ℤ) ^ (-l).toNat := by exact_mod_cast hmul
  have hdiv : (2 : ℤ) ^ (-l).toNat ∣ i := by
    refine ⟨i + k * ((2 : ℤ) ^ j.toNat - 1), ?_⟩
    linear_combination hh'
  have hlarge : -l < i :=
    (int_lt_two_toNat (-l) (by omega)).trans_le (Int.le_of_dvd hi hdiv)
  have hle : (i : ℚ) ≤ (2 : ℚ) ^ i - 1 := by
    rw [two_zpow_cast _ hi.le]
    exact_mod_cast (show i ≤ (2 : ℤ) ^ i.toNat - 1 by
      have := int_lt_two_toNat i hi.le
      omega)
  have hjq : 1 ≤ (j : ℚ) := by exact_mod_cast (show 1 ≤ j by omega)
  have hle' : (i : ℚ) ≤ (j : ℚ) * ((2 : ℚ) ^ i - 1) :=
    hle.trans (le_mul_of_one_le_left ((show (0 : ℚ) ≤ i by exact_mod_cast hi.le).trans hle) hjq)
  have hlt' : (l : ℚ) * ((2 : ℚ) ^ k - 1) < -(l : ℚ) := by
    have hlq : (l : ℚ) < 0 := by exact_mod_cast hl
    have hp := mul_neg_of_neg_of_pos hlq (two_zpow_pos k)
    linarith
  have hsmall : i < -l := by exact_mod_cast (hle'.trans_lt (h2.trans_lt hlt'))
  omega

lemma same_sign_actors (i j k l : ℤ) (hi : i ≠ 0) (hj : j ≠ 0)
    (hk : k ≠ 0) (hl : l ≠ 0)
    (h1 : (i : ℚ) * (2 ^ l - 1) = (k : ℚ) * (2 ^ j - 1))
    (h2 : (j : ℚ) * (2 ^ i - 1) = (l : ℚ) * (2 ^ k - 1)) :
    (0 < j ∧ 0 < l) ∨ (j < 0 ∧ l < 0) := by
  have noMixed (a b c d : ℤ) (ha : a ≠ 0) (hb : 0 < b) (hc : c ≠ 0) (hd : d < 0)
      (h1 : (a : ℚ) * (2 ^ d - 1) = (c : ℚ) * (2 ^ b - 1))
      (h2 : (b : ℚ) * (2 ^ a - 1) = (d : ℚ) * (2 ^ c - 1)) : False := by
    have hbq : 0 < (2 : ℚ) ^ b - 1 := by
      have ht := two_zpow_lt hb
      simpa only [zpow_zero, sub_pos] using ht
    have hdq : (2 : ℚ) ^ d - 1 < 0 := by
      have ht := two_zpow_lt hd
      simpa only [zpow_zero, sub_neg] using ht
    rcases (lt_or_gt_of_ne ha) with han | hap
    · have haq : (a : ℚ) < 0 := by exact_mod_cast han
      have hc' : 0 < c := by
        by_contra! hn
        have hcq : (c : ℚ) ≤ 0 := by exact_mod_cast hn
        exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hcq hbq.le))
          (h1 ▸ mul_pos_of_neg_of_neg haq hdq)
      exact positive_negative_pattern b c d a hb hc' hd han h2 h1.symm
    · have haq : 0 < (a : ℚ) := by exact_mod_cast hap
      have hc' : c < 0 := by
        by_contra! hn
        have hcq : (0 : ℚ) ≤ c := by exact_mod_cast hn
        exact (not_lt_of_ge (mul_nonneg hcq hbq.le))
          (h1 ▸ mul_neg_of_pos_of_neg haq hdq)
      exact positive_negative_pattern a b c d hap hb hc' hd h1 h2
  rcases lt_or_gt_of_ne hj with hjn | hjp <;> rcases lt_or_gt_of_ne hl with hln | hlp
  · exact Or.inr ⟨hjn, hln⟩
  · exact False.elim (noMixed k l i j hk hlp hi hjn h1.symm h2.symm)
  · exact False.elim (noMixed i j k l hi hjp hk hln h1 h2)
  · exact Or.inl ⟨hjp, hlp⟩

lemma doubling_exponent_impossible {k l : ℤ} (hk : k ≠ 0) :
    (2 : ℚ) ^ (k * (1 + (2 : ℤ) ^ l.toNat)) - 1 ≠ 2 * (2 ^ k - 1) := by
  intro he
  have he' : (2 : ℚ) ^ (k * (1 + (2 : ℤ) ^ l.toNat)) + 1 = 2 * 2 ^ k := by linarith
  rcases lt_or_gt_of_ne hk with hkn | hkp
  · have hbound : (2 : ℚ) ^ k ≤ 1 / 2 := by
      have hh := two_zpow_le (show k ≤ -1 by omega)
      norm_num at hh ⊢
      exact hh
    have hp := two_zpow_pos (k * (1 + (2 : ℤ) ^ l.toNat))
    linarith
  · have hn : (1 : ℤ) ≤ (2 : ℤ) ^ l.toNat := one_le_pow₀ (by decide)
    have harg : k + 1 ≤ k * (1 + (2 : ℤ) ^ l.toNat) := by
      have hh : 1 ≤ k * (2 : ℤ) ^ l.toNat := one_le_mul_of_one_le_of_one_le (by omega) hn
      linarith
    have hbound := two_zpow_le harg
    rw [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_one] at hbound
    linarith

lemma prime_order_obstruction {n : ℕ} (hn : 0 < n) (hne : n ≠ 1) :
    ¬ n ∣ (2 ^ n - 1) := by
  intro h
  let p := n.minFac
  have hp : Nat.Prime p := Nat.minFac_prime hne
  have hpn : p ∣ n := Nat.minFac_dvd n
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hcast := (ZMod.natCast_eq_zero_iff _ p).2 (hpn.trans h)
  rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide)), Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_one, sub_eq_zero] at hcast
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro he
    rw [he, zero_pow hn.ne'] at hcast
    exact zero_ne_one hcast
  have hdn := orderOf_dvd_of_pow_eq_one hcast
  have hdp := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one htwo)
  have hpos := Nat.pos_of_dvd_of_pos hdn hn
  have hdle := Nat.le_of_dvd (by have := hp.one_lt; omega) hdp
  have hd1 : orderOf (2 : ZMod p) = 1 := by
    by_contra hh
    have hmin : p ≤ orderOf (2 : ZMod p) := Nat.minFac_le_of_dvd (by omega) hdn
    omega
  have he : (2 : ZMod p) = 1 := orderOf_eq_one_iff.mp hd1
  have : (1 : ZMod p) = 0 := by linear_combination he
  exact one_ne_zero this

end OMA.Higman222334

namespace OMA.Higman222334

variable {K : Type*} [Group K]

def CycleRel (x y z w : K) (i j k l : ℤ) : Prop :=
  (x ^ i * y ^ j) * (z ^ k * w ^ l) = 1

lemma cycle_shift {x y z w : K} {i j k l : ℤ} (h : CycleRel x y z w i j k l) :
    CycleRel y z w x j k l i := by
  unfold CycleRel at *
  calc
    _ = (x ^ i)⁻¹ * ((x ^ i * y ^ j) * (z ^ k * w ^ l)) * x ^ i := by group
    _ = _ := by rw [h, mul_one, inv_mul_cancel]

lemma cycle_map (f : MulAut K) {x y z w : K} {i j k l : ℤ} (h : CycleRel x y z w i j k l) :
    CycleRel (f x) (f y) (f z) (f w) i j k l := by
  unfold CycleRel at *
  simpa only [map_mul, map_zpow, map_one] using congrArg f h

lemma zpow_injective_conj (f : MulAut K) {x : K}
    (h : Function.Injective fun n : ℤ => x ^ n) :
    Function.Injective fun n : ℤ => f x ^ n := by
  intro i j he
  apply h
  apply f.injective
  simpa only [map_zpow] using he

lemma injective_unless_trivial {x u : K}
    (h : (MulAut.conj u) x * x * ((MulAut.conj u) x)⁻¹ = x ^ 2)
    (hx : x ≠ 1) : Function.Injective (fun n : ℤ => x ^ n) := by
  have h0 : orderOf x = 0 := by
    by_contra hz
    have hn : 0 < orderOf x := Nat.pos_of_ne_zero hz
    have hn1 : orderOf x ≠ 1 := fun he => hx (orderOf_eq_one_iff.mp he)
    have hy : ((MulAut.conj u) x) ^ orderOf x = 1 := by
      simpa only [map_pow, map_one] using congrArg (MulAut.conj u) (pow_orderOf_eq_one x)
    have hh := conj_iter h (orderOf x)
    simp only [hy, inv_one, one_mul, mul_one] at hh
    have hpow : x ^ (2 ^ orderOf x - 1 : ℕ) * x = x := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide)), ← hh]
    have he : x ^ (2 ^ orderOf x - 1 : ℕ) = 1 := mul_right_cancel (hpow.trans (one_mul x).symm)
    exact prime_order_obstruction hn hn1 (orderOf_dvd_of_pow_eq_one he)
  intro i j hij
  by_contra hne
  change x ^ i = x ^ j at hij
  have hdiff : x ^ (i - j) = 1 := by rw [zpow_sub, hij, mul_inv_cancel]
  exact (orderOf_eq_zero_iff.mp h0) (isOfFinOrder_iff_zpow_eq_one.mpr ⟨_, by omega, hdiff⟩)

lemma nonnegative_actors_impossible {x y z w : K}
    (hxy : y * x * y⁻¹ = x ^ 2) (hyz : z * y * z⁻¹ = y ^ 2)
    (hzw : w * z * w⁻¹ = z ^ 2) (hwx : x * w * x⁻¹ = w ^ 2)
    (hy : Function.Injective (fun n : ℤ => y ^ n))
    {i j k l : ℤ} (h : CycleRel x y z w i j k l)
    (hj : 0 < j) (hk : k ≠ 0) (hl : 0 ≤ l) : False := by
  have hd : CycleRel x y z w (i * (1 + (2 : ℤ) ^ j.toNat)) (2 * j)
      (k * (1 + (2 : ℤ) ^ l.toNat)) (2 * l) := by
    unfold CycleRel at h ⊢
    rw [← square_pair hxy _ _ hj.le, ← square_pair hzw _ _ hl,
      ← inv_eq_of_mul_eq_one_left h, inv_pow, inv_mul_cancel]
  have hc := no_opposite_comm hyz hzw hwx hy _ _ _ _ _ _ _ _ (cycle_shift h) (cycle_shift hd)
  have he := commute_exponents hyz hy _ _ _ _ hc
  change (j : ℚ) * (2 ^ (k * (1 + (2 : ℤ) ^ l.toNat)) - 1) =
    ((2 * j : ℤ) : ℚ) * (2 ^ k - 1) at he
  push_cast at he
  apply doubling_exponent_impossible hk
  apply mul_left_cancel₀ (show (j : ℚ) ≠ 0 by exact_mod_cast hj.ne')
  linear_combination he

lemma zero_axis {x y z w : K}
    (hxy : y * x * y⁻¹ = x ^ 2) (hyz : z * y * z⁻¹ = y ^ 2)
    (hx : Function.Injective (fun n : ℤ => x ^ n))
    (hz : Function.Injective (fun n : ℤ => z ^ n))
    {i j k l : ℤ} (h : CycleRel x y z w i j k l)
    (hj : j = 0) (hl : l = 0) : i = 0 ∧ k = 0 := by
  have he : x ^ i = z ^ (-k) := by
    rw [zpow_neg, eq_comm]
    apply inv_eq_of_mul_eq_one_left
    simpa only [CycleRel, hj, hl, zpow_zero, mul_one] using h
  have hi := no_opposite_power hxy hyz hx i (-k) he
  have hk : -k = 0 := hz (by simpa only [hi, zpow_zero] using he.symm)
  exact ⟨hi, by omega⟩

lemma infinite_cycle {x y z w : K}
    (hxy : y * x * y⁻¹ = x ^ 2) (hyz : z * y * z⁻¹ = y ^ 2)
    (hzw : w * z * w⁻¹ = z ^ 2) (hwx : x * w * x⁻¹ = w ^ 2)
    (hx : Function.Injective (fun n : ℤ => x ^ n))
    (hy : Function.Injective (fun n : ℤ => y ^ n))
    (hz : Function.Injective (fun n : ℤ => z ^ n))
    (hw : Function.Injective (fun n : ℤ => w ^ n))
    {i j k l : ℤ} (h : CycleRel x y z w i j k l) (hrev : CycleRel x y z w k l i j) :
    i = 0 ∧ j = 0 ∧ k = 0 ∧ l = 0 := by
  have h1 := commute_exponents hxy hx _ _ _ _ (no_opposite_comm hxy hyz hzw hx _ _ _ _ _ _ _ _ h hrev)
  have h2 := commute_exponents hyz hy _ _ _ _
    (no_opposite_comm hyz hzw hwx hy _ _ _ _ _ _ _ _ (cycle_shift h) (cycle_shift hrev))
  change (i : ℚ) * (2 ^ l - 1) = (k : ℚ) * (2 ^ j - 1) at h1
  change (j : ℚ) * (2 ^ i - 1) = (l : ℚ) * (2 ^ k - 1) at h2
  have cast_zero (p : ℤ) : (p : ℚ) = 0 ↔ p = 0 := Int.cast_eq_zero
  have pow_zero_iff (p : ℤ) : (2 : ℚ) ^ p - 1 = 0 ↔ p = 0 := by
    constructor
    · exact fun he => not_not.mp (fun hn => two_zpow_sub_ne_zero hn he)
    · rintro rfl
      simp
  have hcross₁ : (i = 0 ∨ l = 0) ↔ (k = 0 ∨ j = 0) := by
    have ht := congrArg (fun q : ℚ => q = 0) h1
    simpa only [mul_eq_zero, cast_zero, pow_zero_iff] using ht.to_iff
  have hcross₂ : (j = 0 ∨ i = 0) ↔ (l = 0 ∨ k = 0) := by
    have ht := congrArg (fun q : ℚ => q = 0) h2
    simpa only [mul_eq_zero, cast_zero, pow_zero_iff] using ht.to_iff
  have hcases : (i = 0 ∧ k = 0) ∨ (j = 0 ∧ l = 0) ∨
      (i ≠ 0 ∧ j ≠ 0 ∧ k ≠ 0 ∧ l ≠ 0) := by tauto
  rcases hcases with ⟨hi, hk⟩ | ⟨hj, hl⟩ | ⟨hi, hj, hk, hl⟩
  · obtain ⟨hj, hl⟩ := zero_axis hyz hzw hy hw (cycle_shift h) hk hi
    exact ⟨hi, hj, hk, hl⟩
  · obtain ⟨hi, hk⟩ := zero_axis hxy hyz hx hz h hj hl
    exact ⟨hi, hj, hk, hl⟩
  · exfalso
    rcases same_sign_actors i j k l hi hj hk hl h1 h2 with ⟨hjp, hlp⟩ | ⟨hjn, hln⟩
    · exact nonnegative_actors_impossible hxy hyz hzw hwx hy h hjp hk hlp.le
    · have hf : CycleRel x y z w (-i * (2 : ℤ) ^ (-j).toNat) (-j)
          (-k * (2 : ℤ) ^ (-l).toNat) (-l) := by
        unfold CycleRel at h ⊢
        rw [← inverse_pair hxy _ _ hjn.le, ← inverse_pair hzw _ _ hln.le,
          eq_inv_of_mul_eq_one_right h, inv_inv, inv_mul_cancel]
      exact nonnegative_actors_impossible hxy hyz hzw hwx hy hf (by omega)
        (mul_ne_zero (neg_ne_zero.mpr hk) (pow_ne_zero _ (by decide))) (by omega)

open OMA.S_mo_222334

lemma rotation_order : t ^ 4 = 1 := by
  have h : PresentedGroup.mk rels (ft ^ 4) = 1 := PresentedGroup.one_of_mem (by simp [rels])
  rwa [map_pow] at h

lemma doubling_relator : (t * a * t⁻¹) * a * (t * a * t⁻¹)⁻¹ = a ^ 2 := by
  have h : PresentedGroup.mk rels (ft * fa * ft⁻¹ * fa * ft * fa⁻¹ * ft⁻¹ * fa⁻¹ * fa⁻¹) = 1 :=
    PresentedGroup.one_of_mem (by simp [rels])
  simp only [map_mul, map_inv] at h
  change t * a * t⁻¹ * a * t * a⁻¹ * t⁻¹ * a⁻¹ * a⁻¹ = 1 at h
  apply mul_inv_eq_one.mp
  calc
    _ = t * a * t⁻¹ * a * t * a⁻¹ * t⁻¹ * a⁻¹ * a⁻¹ := by group
    _ = 1 := h

end OMA.Higman222334

open OMA.S_mo_222334 OMA.Higman222334 in
theorem OMA.solution : type_of% @OMA.S_mo_222334.main := by
  intro k hk
  let N := Subgroup.normalClosure ({word k} : Set G)
  have : N.Normal := Subgroup.normalClosure_normal
  let f := QuotientGroup.mk' N
  let x := f a
  let u := f t
  let σ := MulAut.conj u
  let y := σ x
  let z := σ y
  let w := σ z
  have hu : u ^ 4 = 1 := by
    simpa only [map_pow, map_one] using congrArg f rotation_order
  have hturn : σ w = x := by
    change u * (u * (u * (u * x * u⁻¹) * u⁻¹) * u⁻¹) * u⁻¹ = x
    calc
      _ = u ^ 4 * x * (u ^ 4)⁻¹ := by
        simp only [pow_succ, pow_zero, one_mul]
        group
      _ = _ := by simp [hu]
  have hxy : y * x * y⁻¹ = x ^ 2 := by
    change (σ x) * x * (σ x)⁻¹ = x ^ 2
    simp only [σ, MulAut.conj_apply]
    simpa only [map_mul, map_inv, map_pow] using congrArg f doubling_relator
  have hyz : z * y * z⁻¹ = y ^ 2 := by
    simpa only [map_mul, map_inv, map_pow] using congrArg σ hxy
  have hzw : w * z * w⁻¹ = z ^ 2 := by
    simpa only [map_mul, map_inv, map_pow] using congrArg σ hyz
  have hwx : x * w * x⁻¹ = w ^ 2 := by
    simpa only [map_mul, map_inv, map_pow, hturn] using congrArg σ hzw
  have hword : f (word k) = 1 := (QuotientGroup.eq_one_iff _).mpr
    (Subgroup.subset_normalClosure (Set.mem_singleton _))
  have hY (n : ℤ) : y ^ n = u * x ^ n * u⁻¹ := by
    simpa only [y, σ, MulAut.conj_apply] using (map_zpow σ x n).symm
  have hZ (n : ℤ) : z ^ n = u * (u * x ^ n * u⁻¹) * u⁻¹ := by
    simpa only [z, σ, MulAut.conj_apply, hY] using (map_zpow σ y n).symm
  have hW (n : ℤ) : w ^ n = u * (u * (u * x ^ n * u⁻¹) * u⁻¹) * u⁻¹ := by
    simpa only [w, σ, MulAut.conj_apply, hZ] using (map_zpow σ z n).symm
  have hrel : CycleRel x y z w (k 0) (k 1) (k 2) (k 3) := by
    simp only [word, map_mul, map_zpow] at hword
    unfold CycleRel
    calc
      _ = (x ^ k 0 * u * x ^ k 1 * u * x ^ k 2 * u * x ^ k 3 * u) * (u ^ 4)⁻¹ := by
        rw [hY, hZ, hW]
        group
      _ = 1 := by rw [hu, inv_one, mul_one]; exact hword
  have hrot : ∀ {i j m n : ℤ}, CycleRel x y z w i j m n → CycleRel x y z w n i j m := by
    intro i j m n h
    have hh : CycleRel y z w (σ w) i j m n := cycle_map σ h
    rw [hturn] at hh
    exact cycle_shift (cycle_shift (cycle_shift hh))
  have hrev := hrot (hrot hrel)
  apply (QuotientGroup.eq_one_iff a).mp
  change x = 1
  by_contra hx
  have hxi := injective_unless_trivial hxy hx
  have hyi := zpow_injective_conj σ hxi
  have hzi := zpow_injective_conj σ hyi
  have hwi := zpow_injective_conj σ hzi
  obtain ⟨h0, h1, h2, h3⟩ := infinite_cycle hxy hyz hzw hwx hxi hyi hzi hwi hrel hrev
  apply hk
  funext i
  fin_cases i <;> assumption
