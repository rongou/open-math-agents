import OMAReductions.R_Erdos939_erdos_939_R1

open Finset

private lemma full_of {r u w : ℕ} (h : ∀ p, p.Prime → p ∣ w → p ∣ u) : r.Full (u ^ r * w) := fun p hp =>
  have hp' := Nat.prime_of_mem_primeFactors hp
  Dvd.dvd.mul_right (pow_dvd_pow_of_dvd ((hp'.dvd_mul.1 (Nat.dvd_of_mem_primeFactors hp)).elim
    hp'.dvd_of_dvd_pow (h p hp')) r) w

private lemma binom_id (x y : ℤ) (r : ℕ) :
    (x + y) ^ r = (x - y) ^ r + ∑ l ∈ range ((r + 1) / 2),
      2 * (r.choose (2 * l + 1) : ℤ) * x ^ (r - (2 * l + 1)) * y ^ (2 * l + 1) := by
  have himg : (range (r + 1)).filter Odd = (range ((r + 1) / 2)).image (2 * · + 1) := by
    ext m; simp only [mem_filter, mem_range, mem_image]
    exact ⟨fun ⟨hm, l, h⟩ => ⟨l, by omega, h.symm⟩, fun ⟨l, hl, h⟩ => ⟨by omega, l, h.symm⟩⟩
  have key : ∑ m ∈ range (r + 1), (y ^ m * x ^ (r - m) * (r.choose m : ℤ) -
      (-y) ^ m * x ^ (r - m) * (r.choose m : ℤ)) = ∑ l ∈ range ((r + 1) / 2),
      2 * (r.choose (2 * l + 1) : ℤ) * x ^ (r - (2 * l + 1)) * y ^ (2 * l + 1) := by
    rw [show ∑ l ∈ range ((r + 1) / 2), 2 * (r.choose (2 * l + 1) : ℤ) * x ^ (r - (2 * l + 1)) * y ^ (2 * l + 1)
        = ∑ m ∈ (range (r + 1)).filter Odd, 2 * (r.choose m : ℤ) * x ^ (r - m) * y ^ m from by
      rw [himg, Finset.sum_image fun a _ b _ hab => by omega]]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs with hm
    · rw [hm.neg_pow]; ring
    · rw [(Nat.not_odd_iff_even.mp hm).neg_pow]; ring
  rw [← key, Finset.sum_sub_distrib, ← add_pow y x r, ← add_pow (-y) x r]; ring

theorem OMA.solution : OMA.R_Erdos939_erdos_939_R1.H2 := by
  intro r hr
  obtain ⟨q, hqgt, hq⟩ := Nat.exists_infinite_primes ((2 ^ (r + 1)).factorial + 1)
  have hqB : (2 ^ (r + 1)).factorial < q := by omega
  set B := (2 ^ (r + 1)).factorial
  set h := (r + 1) / 2
  set k := r - 3 - h
  have := Fact.mk hq
  have hB : 0 < B := Nat.factorial_pos _
  have hNB : 2 ^ (r + 1) ≤ B := Nat.self_le_factorial _
  have hq0 : 0 < q := hq.pos
  have hqndB : ¬ q ∣ B := Nat.not_dvd_of_pos_of_lt hB hqB
  have hr0 : r ≠ 0 := by omega
  have hle : B ^ r < q ^ r := Nat.pow_lt_pow_left hqB hr0
  let Z (l : ℕ) := (q ^ (r - (2 * l + 1)) * B ^ (2 * l + 1)) ^ r
  let c0 (l : ℕ) := 2 * r.choose (2 * l + 1) - if l < k then 1 else 0
  let val (x : ℕ × ℕ) := (if x.2 = 0 then c0 x.1 else 1) * Z x.1
  let Idx : Finset (ℕ × ℕ) := (range h ×ˢ {0}) ∪ (range k ×ˢ {1})
  let S : Finset ℕ := insert ((q ^ r - B ^ r) ^ r) (Idx.image val)
  have mem_Idx : ∀ {x : ℕ × ℕ}, x ∈ Idx ↔ (x.1 < h ∧ x.2 = 0) ∨ (x.1 < k ∧ x.2 = 1) := by
    simp [Idx, eq_comm]
  have hdisj : Disjoint (range h ×ˢ ({0} : Finset ℕ)) (range k ×ˢ ({1} : Finset ℕ)) :=
    Finset.disjoint_left.mpr fun x h1 h2 => by simp only [mem_product, mem_range, mem_singleton] at h1 h2; omega
  have hsmall : ∀ c, 0 < c → c ≤ 2 ^ (r + 1) → ∀ p, p.Prime → p ∣ c → p ∣ B := fun c hc hcle p hp hpc =>
    Nat.dvd_factorial hp.pos ((Nat.le_of_dvd hc hpc).trans hcle)
  have hcoef : ∀ x ∈ Idx, 0 < (if x.2 = 0 then c0 x.1 else 1) ∧
      (if x.2 = 0 then c0 x.1 else 1) ≤ 2 ^ (r + 1) := by
    intro x hx; rw [mem_Idx] at hx
    have hC1 := Nat.choose_pos (show 2 * x.1 + 1 ≤ r by omega)
    have hC2 := Nat.choose_le_two_pow r (2 * x.1 + 1)
    have h2 : 2 * 2 ^ r = 2 ^ (r + 1) := by ring
    split_ifs
    · simp only [c0]; split_ifs <;> omega
    · exact ⟨by omega, Nat.one_le_two_pow⟩
  have hcop : ∀ p, p.Prime → p ∣ q ^ r - B ^ r → p ∣ q * B → False := by
    intro p hp hp1 hp2
    have hpq : p ∣ q := (hp.dvd_mul.1 hp2).elim id fun h3 =>
      hp.dvd_of_dvd_pow (Nat.sub_add_cancel hle.le ▸ dvd_add hp1 (dvd_pow h3 hr0))
    rw [(Nat.prime_dvd_prime_iff_eq hp hq).mp hpq] at hp1
    exact hqndB (hq.dvd_of_dvd_pow ((Nat.dvd_add_right hp1).mp
      (by rw [Nat.sub_add_cancel hle.le]; exact dvd_pow_self q hr0)))
  have hZpos : ∀ l, 0 < Z l := fun _ => by positivity
  have hval : ∀ x ∈ Idx, padicValNat q (val x) = r * (r - (2 * x.1 + 1)) := by
    intro x hx; obtain ⟨hc1, hc2⟩ := hcoef x hx
    have hqc : ¬ q ∣ (if x.2 = 0 then c0 x.1 else 1) :=
      Nat.not_dvd_of_pos_of_lt hc1 (hc2.trans_lt (hNB.trans_lt hqB))
    simp only [val, Z]
    rw [padicValNat.mul hc1.ne' (hZpos _).ne', padicValNat.pow,
      padicValNat.mul (pow_pos hq0 _).ne' (pow_pos hB _).ne', padicValNat.prime_pow,
      padicValNat.pow, padicValNat.eq_zero_of_not_dvd hqc, padicValNat.eq_zero_of_not_dvd hqndB]; ring
  have hinj : Set.InjOn val Idx := by
    rintro ⟨x1, x2⟩ hx ⟨y1, y2⟩ hy hxy
    have hv := hval _ hx; rw [hxy, hval _ hy] at hv
    have hx' := mem_Idx.mp hx; have hy' := mem_Idx.mp hy; simp only at hv hx' hy'
    have h1 : x1 = y1 := by have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < r) hv; omega
    subst h1
    have hc := Nat.eq_of_mul_eq_mul_right (hZpos x1) hxy
    have hch : ∀ {j}, 1 ≤ j → j < r → 2 ≤ r.choose j := fun {j} h1 h2 => by
      obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [Nat.choose_succ_succ']
      have := Nat.choose_pos (show j' ≤ r' by omega)
      have := Nat.choose_pos (show j' + 1 ≤ r' by omega); omega
    rcases hx' with ⟨_, rfl⟩ | ⟨hl, rfl⟩ <;> rcases hy' with ⟨_, rfl⟩ | ⟨hl', rfl⟩
    · rfl
    · have := hch (by omega : 1 ≤ 2 * x1 + 1) (by omega); simp [c0, hl'] at hc; omega
    · have := hch (by omega : 1 ≤ 2 * x1 + 1) (by omega); simp [c0, hl] at hc; omega
    · rfl
  have hnot : (q ^ r - B ^ r) ^ r ∉ Idx.image val := by
    intro hmem; obtain ⟨x, hx, hxv⟩ := mem_image.mp hmem
    have hB2 : 2 ≤ B := le_trans (by have : 1 ≤ 2 ^ r := Nat.one_le_two_pow; rw [pow_succ]; omega) hNB
    obtain ⟨p, hp, hpB⟩ := Nat.exists_prime_and_dvd (show B ≠ 1 by omega)
    have hBv : B ∣ val x := Dvd.dvd.mul_left (dvd_pow (Dvd.dvd.mul_left (dvd_pow_self B (by omega)) _) hr0) _
    exact hcop p hp (hp.dvd_of_dvd_pow (hxv ▸ hpB.trans hBv)) (Dvd.dvd.mul_left hpB q)
  have hsum : ∑ s ∈ S, s = (q ^ r + B ^ r) ^ r := by
    rw [sum_insert hnot, sum_image hinj, sum_union hdisj, sum_product, sum_product]
    simp only [sum_singleton, val, if_true, one_ne_zero, if_false, one_mul]
    have hfilt : ∑ l ∈ range k, Z l = ∑ l ∈ range h, (if l < k then Z l else 0) := by
      rw [← Finset.sum_filter]; congr 1; ext l; simp; omega
    rw [hfilt, ← sum_add_distrib]
    have hterm : ∀ l ∈ range h, c0 l * Z l + (if l < k then Z l else 0) = 2 * r.choose (2 * l + 1) * Z l := by
      intro l hl; rw [mem_range] at hl
      have hC1 := Nat.choose_pos (show 2 * l + 1 ≤ r by omega)
      simp only [c0]; split_ifs
      · have e : 2 * r.choose (2 * l + 1) - 1 + 1 = 2 * r.choose (2 * l + 1) := by omega
        calc (2 * r.choose (2 * l + 1) - 1) * Z l + Z l = (2 * r.choose (2 * l + 1) - 1 + 1) * Z l := by ring
          _ = _ := by rw [e]
      · simp
    rw [sum_congr rfl hterm]
    have hZ : ∀ l, Z l = (q ^ r) ^ (r - (2 * l + 1)) * (B ^ r) ^ (2 * l + 1) := fun l => by simp only [Z]; ring
    simp only [hZ]; zify [hle.le]; rw [binom_id ((q : ℤ) ^ r) ((B : ℤ) ^ r) r]
    congr 1; exact sum_congr rfl fun _ _ => by ring
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · rw [card_insert_of_notMem hnot, card_image_of_injOn hinj, card_union_of_disjoint hdisj]
    simp; omega
  · show S.gcd id = 1
    have h00 : (0, 0) ∈ Idx := mem_Idx.mpr (Or.inl ⟨by omega, rfl⟩)
    have hcp : Nat.Coprime ((q ^ r - B ^ r) ^ r) (val (0, 0)) := Nat.coprime_of_dvd fun p hp hp1 hp2 => by
      have hp1' := hp.dvd_of_dvd_pow hp1
      obtain ⟨hc1, hc2⟩ := hcoef (0, 0) h00
      rcases hp.dvd_mul.1 hp2 with h3 | h3
      · exact hcop p hp hp1' (Dvd.dvd.mul_left (hsmall _ hc1 hc2 p hp h3) q)
      · rcases hp.dvd_mul.1 (hp.dvd_of_dvd_pow h3) with h5 | h5
        · exact hcop p hp hp1' (Dvd.dvd.mul_right (hp.dvd_of_dvd_pow h5) B)
        · exact hcop p hp hp1' (Dvd.dvd.mul_left (hp.dvd_of_dvd_pow h5) q)
    exact Nat.dvd_one.mp (hcp ▸ Nat.dvd_gcd (Finset.gcd_dvd (mem_insert_self _ _))
      (Finset.gcd_dvd (mem_insert_of_mem (mem_image_of_mem _ h00))))
  · rw [hsum, ← mul_one ((q ^ r + B ^ r) ^ r)]
    exact full_of fun p hp h1 => absurd (Nat.le_of_dvd one_pos h1) (by have := hp.two_le; omega)
  · intro s hs; rcases mem_insert.mp hs with rfl | hs
    · refine ⟨pow_pos (Nat.sub_pos_of_lt hle) _, ?_⟩
      rw [← mul_one ((q ^ r - B ^ r) ^ r)]
      exact full_of fun p hp h1 => absurd (Nat.le_of_dvd one_pos h1) (by have := hp.two_le; omega)
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp hs; obtain ⟨hc1, hc2⟩ := hcoef x hx
      refine ⟨Nat.mul_pos hc1 (hZpos _), ?_⟩
      rw [show val x = (q ^ (r - (2 * x.1 + 1)) * B ^ (2 * x.1 + 1)) ^ r * (if x.2 = 0 then c0 x.1 else 1) from by
        simp only [val, Z]; ring]
      exact full_of fun p hp hpc => Dvd.dvd.mul_left (dvd_pow (hsmall _ hc1 hc2 p hp hpc) (by omega)) _
