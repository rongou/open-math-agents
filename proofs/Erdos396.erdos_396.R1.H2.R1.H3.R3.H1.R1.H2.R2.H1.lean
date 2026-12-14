import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R1_H2_R2

/-!
# Step H1 of Erdos396.erdos_396.R1.H2.R1.H3.R3.H1.R1.H2.R2

`C (m, p)` is Kummer's carry count, `C (m, p) = v_p(C(2m, m))`. Put `X = 2 b ^ J` and `D = 2 ^ (J/2 + 1)`.
A bad `m = u + 1 ≤ X` has a prime `p ≤ b` (so `p ^ J ≤ 2 X`) with fewer carries in `m + m` than `v_p(m)`:
* `p ≤ 3 D`: for each fixed prime these `m` have density zero (big digits force carries);
* `p > 3 D`, `p² ∣ m`: at most `X / p²`, and `∑_{n > 3D} 1/n² ≤ 1/(3D)`;
* `p > 3 D`, `v_p(m) = 1`: no carry, so all base-`p` digits of `m` are small; with `j = log_p (2X) ≥ J`
  there are at most `3 X (2/3)^j / p` of them, and primes with the same `j` have reciprocal sum `≤ 2`.
This gives `D · #bad ≤ X` as soon as `36 D (2/3)^(J-1) ≤ 1`, which holds for `J ≥ 100` since
`2^(J/2) (2/3)^J ≤ (8/9)^(J/2)`. Then `2^(J/2) · #bad ≤ b^J`.
-/

open Finset

/-- Number of base-`p` digits among the lowest `L` that are at least `p / 2` (i.e. `p ≤ 2 d`). -/
def dzBig (p L c : ℕ) : ℕ := ((range L).filter (fun i => p ≤ 2 * ((c / p ^ i) % p))).card

theorem dzBig_succ (p L c : ℕ) :
    dzBig p (L + 1) c = dzBig p L (c / p) + (if p ≤ 2 * (c % p) then 1 else 0) := by
  unfold dzBig
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ']
  congr 1
  · simp [Nat.div_div_eq_div_mul, pow_succ']
  · simp

/-- Every big digit at position `i` gives a carry at position `i + 1` when adding `m + m`, so the
number of carries (the `p`-adic valuation of `C(2m, m)`) is at least the number of big digits. -/
theorem dzBig_le_carries (p L m : ℕ) (hp : p.Prime) :
    dzBig p L m ≤ (m.centralBinom).factorization p := by
  have hfact : Fact p.Prime := ⟨hp⟩
  rw [Nat.factorization_def _ hp, Nat.centralBinom_eq_two_mul_choose]
  have h2 : 2 * m = m + m := by ring
  rw [h2, padicValNat_choose' (p := p) (n := m) (k := m) (b := Nat.log p (m + m) + 1)
    (Nat.lt_succ_self _)]
  unfold dzBig
  apply Finset.card_le_card_of_injOn (fun i => i + 1)
  · intro i hi
    rw [Finset.mem_coe, Finset.mem_filter] at hi
    have hbig := hi.2
    have hsplit := (Nat.mod_pow_succ (x := m) (b := p) (k := i))
    have hcarry : p ^ (i + 1) ≤ 2 * (m % p ^ (i + 1)) := by
      rw [hsplit, pow_succ]
      have : p ^ i * p ≤ p ^ i * (2 * ((m / p ^ i) % p)) := Nat.mul_le_mul_left _ hbig
      grind
    have hle : p ^ (i + 1) ≤ m + m := by
      have := Nat.mod_le m (p ^ (i + 1))
      omega
    have hlog : i + 1 ≤ Nat.log p (m + m) := Nat.le_log_of_pow_le hp.one_lt hle
    show i + 1 ∈ (Finset.Ico 1 (Nat.log p (m + m) + 1)).filter
      (fun j => p ^ j ≤ m % p ^ j + m % p ^ j)
    rw [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨by omega, by omega⟩, by omega⟩
  · simp

/-- Number of small base-`p` digits (`2 d < p`). -/
def dzSmall (p : ℕ) : ℕ := ((range p).filter (fun d => 2 * d < p)).card

theorem dzSmall_lt (p : ℕ) (hp : 2 ≤ p) : dzSmall p < p := by
  unfold dzSmall
  calc ((range p).filter (fun d => 2 * d < p)).card < (range p).card := by
        apply Finset.card_lt_card
        rw [Finset.filter_ssubset]
        exact ⟨p - 1, Finset.mem_range.mpr (by omega), by omega⟩
    _ = p := Finset.card_range p

theorem dzSmall_pos (p : ℕ) (hp : 2 ≤ p) : 0 < dzSmall p := by
  unfold dzSmall
  apply Finset.card_pos.mpr
  exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩⟩

theorem dz_count (p : ℕ) (hp : 2 ≤ p) : ∀ L j : ℕ,
    ((range (p ^ L)).filter (fun c => dzBig p L c ≤ j)).card ≤
      (L + 1) ^ j * p ^ j * dzSmall p ^ L := by
  intro L
  induction L with
  | zero =>
    intro j
    simp only [pow_zero, zero_add, one_pow, one_mul, mul_one]
    calc ((range 1).filter (fun c => dzBig p 0 c ≤ j)).card ≤ (range 1).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = 1 := Finset.card_range 1
      _ ≤ p ^ j := Nat.one_le_pow _ _ (by omega)
  | succ L ih =>
    intro j
    set s := dzSmall p with hs
    have hs1 : 1 ≤ s := dzSmall_pos p hp
    -- slicing by the lowest digit
    have hcover : (range (p ^ (L + 1))).filter (fun c => dzBig p (L + 1) c ≤ j) ⊆
        (range p).biUnion (fun d => ((range (p ^ L)).filter
          (fun q => dzBig p L q + (if p ≤ 2 * d then 1 else 0) ≤ j)).image (fun q => p * q + d)) := by
      intro c hc
      rw [Finset.mem_filter, Finset.mem_range] at hc
      rw [Finset.mem_biUnion]
      refine ⟨c % p, Finset.mem_range.mpr (Nat.mod_lt c (by omega)), ?_⟩
      rw [Finset.mem_image]
      refine ⟨c / p, ?_, Nat.div_add_mod c p⟩
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, ?_⟩
      · rw [Nat.div_lt_iff_lt_mul (by omega), ← pow_succ]
        exact hc.1
      · grind [dzBig_succ, hc.2]
    have hslice : ∀ d ∈ range p, ((range (p ^ L)).filter
        (fun q => dzBig p L q + (if p ≤ 2 * d then 1 else 0) ≤ j)).card ≤
        (if 2 * d < p then (L + 1) ^ j * p ^ j * s ^ L
          else (if j = 0 then 0 else (L + 1) ^ (j - 1) * p ^ (j - 1) * s ^ L)) := by
      intro d _
      by_cases hd : 2 * d < p
      · rw [if_pos hd, if_neg (by omega)]
        simpa using ih j
      · rw [if_neg hd, if_pos (by omega)]
        by_cases hj : j = 0
        · aesop
        · rw [if_neg hj]
          calc ((range (p ^ L)).filter (fun q => dzBig p L q + 1 ≤ j)).card
              ≤ ((range (p ^ L)).filter (fun q => dzBig p L q ≤ j - 1)).card := by
                apply Finset.card_le_card
                grind
            _ ≤ (L + 1) ^ (j - 1) * p ^ (j - 1) * s ^ L := ih (j - 1)
    set A := (L + 1) ^ j * p ^ j * s ^ L with hA
    set Bv := (if j = 0 then 0 else (L + 1) ^ (j - 1) * p ^ (j - 1) * s ^ L) with hBv
    have hsum : ∑ d ∈ range p, (if 2 * d < p then A else Bv) ≤ s * A + p * Bv := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
      have h1 : ((range p).filter (fun d => ¬ 2 * d < p)).card ≤ p := by grind
      have h2 : ((range p).filter (fun d => 2 * d < p)).card = s := rfl
      nlinarith
    have hfinal : s * A + p * Bv ≤ (L + 1 + 1) ^ j * p ^ j * s ^ (L + 1) := by
      rcases Nat.eq_zero_or_pos j with hj | hj
      · subst hj
        simp [hA, hBv, pow_succ]
        ring_nf
        exact le_refl _
      · rw [hBv, if_neg (by omega)]
        have hpj : p * p ^ (j - 1) = p ^ j := by
          rw [← pow_succ']; congr 1; omega
        have hLj : (L + 1) ^ j + (L + 1) ^ (j - 1) ≤ (L + 2) ^ j := by
          have e1 : (L + 2) ^ j = (L + 2) ^ (j - 1) * (L + 2) := by aesop
          have e2 : (L + 1) ^ j = (L + 1) ^ (j - 1) * (L + 1) := by aesop
          have e3 : (L + 1) ^ (j - 1) ≤ (L + 2) ^ (j - 1) := Nat.pow_le_pow_left (by omega) _
          nlinarith
        have hsL : s ^ L ≤ s ^ (L + 1) := Nat.pow_le_pow_right hs1 (by omega)
        calc s * A + p * ((L + 1) ^ (j - 1) * p ^ (j - 1) * s ^ L)
            = (L + 1) ^ j * p ^ j * s ^ (L + 1) + (L + 1) ^ (j - 1) * (p * p ^ (j - 1)) * s ^ L := by ring
          _ = (L + 1) ^ j * p ^ j * s ^ (L + 1) + (L + 1) ^ (j - 1) * p ^ j * s ^ L := by rw [hpj]
          _ ≤ (L + 1) ^ j * p ^ j * s ^ (L + 1) + (L + 1) ^ (j - 1) * p ^ j * s ^ (L + 1) := by simp_all [Nat.mul_le_mul_left]
          _ = ((L + 1) ^ j + (L + 1) ^ (j - 1)) * p ^ j * s ^ (L + 1) := by ring
          _ ≤ (L + 2) ^ j * p ^ j * s ^ (L + 1) := by simp_all [Nat.mul_le_mul_right]
          _ = (L + 1 + 1) ^ j * p ^ j * s ^ (L + 1) := by ring_nf
    calc ((range (p ^ (L + 1))).filter (fun c => dzBig p (L + 1) c ≤ j)).card
        ≤ ((range p).biUnion (fun d => ((range (p ^ L)).filter
          (fun q => dzBig p L q + (if p ≤ 2 * d then 1 else 0) ≤ j)).image
            (fun q => p * q + d))).card := Finset.card_le_card hcover
      _ ≤ ∑ d ∈ range p, (((range (p ^ L)).filter
          (fun q => dzBig p L q + (if p ≤ 2 * d then 1 else 0) ≤ j)).image
            (fun q => p * q + d)).card := Finset.card_biUnion_le
      _ ≤ ∑ d ∈ range p, ((range (p ^ L)).filter
          (fun q => dzBig p L q + (if p ≤ 2 * d then 1 else 0) ≤ j)).card :=
            Finset.sum_le_sum (fun d _ => Finset.card_image_le)
      _ ≤ ∑ d ∈ range p, (if 2 * d < p then A else Bv) := Finset.sum_le_sum hslice
      _ ≤ s * A + p * Bv := hsum
      _ ≤ (L + 1 + 1) ^ j * p ^ j * s ^ (L + 1) := hfinal

/-- Exponential decay beats polynomial growth: `C (L+1)^j s^L ≤ p^L` for all large `L` when `s < p`. -/
theorem dz_eventually (C j s p : ℕ) (hsp : s < p) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, C * (L + 1) ^ j * s ^ L ≤ p ^ L := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  set r : ℝ := (s : ℝ) / p with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by rw [hr, div_lt_one hp]; exact_mod_cast hsp
  have ht := tendsto_pow_const_mul_const_pow_of_abs_lt_one j (r := r)
    (by rw [abs_of_nonneg hr0]; exact hr1)
  set K : ℝ := (C : ℝ) * 2 ^ j + 1 with hK
  have hKpos : 0 < K := by positivity
  have hev := ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / K by positivity))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨max N 1, fun L hL => ?_⟩
  have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hL
  have h := hN L (le_trans (le_max_left _ _) hL)
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have h2 : ((L : ℝ) + 1) ^ j ≤ 2 ^ j * (L : ℝ) ^ j := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) j
  have hpL : (0 : ℝ) < (p : ℝ) ^ L := by positivity
  have hsr : (s : ℝ) ^ L = r ^ L * (p : ℝ) ^ L := by
    rw [hr, div_pow]
    grind
  have h3 : (L : ℝ) ^ j * r ^ L * K < 1 := by
    have := (lt_div_iff₀ hKpos).mp h
    omega
  have hLj : (0 : ℝ) ≤ (L : ℝ) ^ j * r ^ L := by positivity
  have key : (C : ℝ) * ((L : ℝ) + 1) ^ j * (s : ℝ) ^ L ≤ (p : ℝ) ^ L := by
    rw [hsr]
    calc (C : ℝ) * ((L : ℝ) + 1) ^ j * (r ^ L * (p : ℝ) ^ L)
        ≤ (C : ℝ) * (2 ^ j * (L : ℝ) ^ j) * (r ^ L * (p : ℝ) ^ L) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          nlinarith
      _ = ((C : ℝ) * 2 ^ j) * ((L : ℝ) ^ j * r ^ L) * (p : ℝ) ^ L := by ring
      _ ≤ K * ((L : ℝ) ^ j * r ^ L) * (p : ℝ) ^ L := by nlinarith
      _ ≤ 1 * (p : ℝ) ^ L := by nlinarith
      _ = (p : ℝ) ^ L := one_mul _
  exact_mod_cast key

open scoped Classical

/-- Small digits: `2 * dzSmall p ≤ p + 1`. -/
theorem dzSmall_le (p : ℕ) : 2 * dzSmall p ≤ p + 1 := by
  unfold dzSmall
  have h : ((range p).filter (fun c => 2 * c < p)) ⊆ range ((p + 1) / 2) := by grind
  have := card_le_card h
  grind

/-- At most `dzSmall p ^ L` residues below `p ^ L` have all `L` lowest base-`p` digits small. -/
theorem fk_count (p : ℕ) (hp : 0 < p) : ∀ L : ℕ,
    ((range (p ^ L)).filter (fun c => ∀ r < L, 2 * ((c / p ^ r) % p) < p)).card ≤
      dzSmall p ^ L := by
  intro L
  induction L with
  | zero =>
    simp only [pow_zero]
    calc ((range 1).filter (fun c => ∀ r < 0, 2 * ((c / p ^ r) % p) < p)).card
        ≤ (range 1).card := card_le_card (filter_subset _ _)
      _ = 1 := card_range 1
  | succ L ih =>
    calc ((range (p ^ (L + 1))).filter (fun c => ∀ r < L + 1, 2 * ((c / p ^ r) % p) < p)).card
        ≤ (((range p).filter (fun c => 2 * c < p)) ×ˢ
            ((range (p ^ L)).filter (fun c => ∀ r < L, 2 * ((c / p ^ r) % p) < p))).card := by
          apply card_le_card_of_injOn (fun c => (c % p, c / p))
          · intro c hc
            rw [mem_coe, mem_filter, mem_range] at hc
            rw [mem_coe, mem_product, mem_filter, mem_filter, mem_range, mem_range]
            refine ⟨⟨Nat.mod_lt c hp, ?_⟩, ?_, ?_⟩
            · have h0 := hc.2 0 (by omega)
              simpa using h0
            · rw [Nat.div_lt_iff_lt_mul hp, ← pow_succ]
              exact hc.1
            · grind [Nat.div_div_eq_div_mul, pow_succ']
          · intro a _ b _ h
            simp only [Prod.mk.injEq] at h
            have h1 := Nat.div_add_mod a p
            have h2 := Nat.div_add_mod b p
            rw [h.1, h.2] at h1
            exact h1.symm.trans h2
      _ = dzSmall p * ((range (p ^ L)).filter
            (fun c => ∀ r < L, 2 * ((c / p ^ r) % p) < p)).card := by
          rw [card_product]; rfl
      _ ≤ dzSmall p * dzSmall p ^ L := Nat.mul_le_mul_left _ ih
      _ = dzSmall p ^ (L + 1) := by rw [pow_succ']

/-- Digit `r` of `n % p ^ L` agrees with digit `r` of `n` when `r < L`. -/
theorem fk_digit_mod (p n L r : ℕ) (hr : r < L) : n % p ^ L / p ^ r % p = n / p ^ r % p := by
  have hL : p ^ L = p ^ r * p ^ (L - r) := by
    rw [← pow_add]; congr 1; omega
  rw [hL, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))]

/-- For a fixed prime `p`, the `m ≤ X` with fewer carries in `m + m` (base `p`) than `v_p(m)` have
density zero. -/
theorem fk_perPrime (p : ℕ) (hp : p.Prime) (E : ℕ) : ∃ M : ℕ, ∀ X ≥ M,
    E * ((range X).filter fun a =>
      (a + 1).centralBinom.factorization p < (a + 1).factorization p).card ≤ X := by
  have hp2 := hp.two_le
  set V := 2 * E + 1 with hV
  set s := dzSmall p with hs
  have hsp : s < p := dzSmall_lt p hp2
  have hEV : 2 * E ≤ p ^ V := by
    have h1 : 2 * E < 2 ^ V := by
      have := Nat.lt_two_pow_self (n := V)
      omega
    have h2 : 2 ^ V ≤ p ^ V := Nat.pow_le_pow_left hp2 V
    omega
  obtain ⟨L₀, hL₀⟩ := dz_eventually (2 * E * p ^ V) (V - 1) s p hsp
  refine ⟨p ^ L₀, ?_⟩
  intro X hX
  have hX1 : 1 ≤ X := le_trans (Nat.one_le_pow _ _ (by omega)) hX
  set L := Nat.log p X + 1 with hL
  have hXL : X < p ^ L := Nat.lt_pow_succ_log_self hp.one_lt X
  have hLX : p ^ (L - 1) ≤ X := by
    rw [hL, Nat.add_sub_cancel]
    exact Nat.pow_log_le_self p (by omega)
  have hL0 : L₀ ≤ L := by
    have := Nat.le_log_of_pow_le hp.one_lt hX
    omega
  set A1 := (range X).filter (fun a => p ^ V ∣ a + 1) with hA1
  set A2 := (range X).filter (fun a => dzBig p L (a + 1) ≤ V - 1) with hA2
  have hcover : ((range X).filter fun a =>
      (a + 1).centralBinom.factorization p < (a + 1).factorization p) ⊆ A1 ∪ A2 := by
    intro a ha
    rw [Finset.mem_filter] at ha
    obtain ⟨ha1, hcar⟩ := ha
    rw [Finset.mem_union]
    by_cases hVv : V ≤ (a + 1).factorization p
    · left
      rw [hA1, Finset.mem_filter]
      exact ⟨ha1, (hp.pow_dvd_iff_le_factorization (by omega)).mpr hVv⟩
    · right
      rw [hA2, Finset.mem_filter]
      have := dzBig_le_carries p L (a + 1) hp
      exact ⟨ha1, by omega⟩
  have hA1card : A1.card = X / p ^ V := Nat.card_multiples X (p ^ V)
  have hA2card : A2.card ≤ (L + 1) ^ (V - 1) * p ^ (V - 1) * s ^ L := by
    calc A2.card ≤ ((range (p ^ L)).filter (fun c => dzBig p L c ≤ V - 1)).card := by
          apply Finset.card_le_card_of_injOn (fun a => a + 1)
          · intro a ha
            rw [Finset.mem_coe, hA2, Finset.mem_filter, Finset.mem_range] at ha
            show a + 1 ∈ (range (p ^ L)).filter (fun c => dzBig p L c ≤ V - 1)
            rw [Finset.mem_filter, Finset.mem_range]
            exact ⟨by omega, ha.2⟩
          · intro a _ b _ h
            simpa using h
      _ ≤ (L + 1) ^ (V - 1) * p ^ (V - 1) * s ^ L := dz_count p hp2 L (V - 1)
  have h2A1 : 2 * E * A1.card ≤ X := by
    rw [hA1card]
    calc 2 * E * (X / p ^ V) ≤ p ^ V * (X / p ^ V) := Nat.mul_le_mul_right _ hEV
      _ ≤ X := Nat.mul_div_le X (p ^ V)
  have h2A2 : 2 * E * A2.card ≤ X := by
    have hb := hL₀ L hL0
    have hpV : p ^ V = p ^ (V - 1) * p := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ V)]
    have hpL : p ^ L = p ^ (L - 1) * p := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ L)]
    have hmain : 2 * E * ((L + 1) ^ (V - 1) * p ^ (V - 1) * s ^ L) ≤ p ^ (L - 1) := by
      have : 2 * E * ((L + 1) ^ (V - 1) * p ^ (V - 1) * s ^ L) * p ≤ p ^ (L - 1) * p := by
        calc 2 * E * ((L + 1) ^ (V - 1) * p ^ (V - 1) * s ^ L) * p
            = 2 * E * (p ^ (V - 1) * p) * (L + 1) ^ (V - 1) * s ^ L := by ring
          _ = 2 * E * p ^ V * (L + 1) ^ (V - 1) * s ^ L := by rw [hpV]
          _ ≤ p ^ L := hb
          _ = p ^ (L - 1) * p := hpL
      nlinarith
    calc 2 * E * A2.card ≤ 2 * E * ((L + 1) ^ (V - 1) * p ^ (V - 1) * s ^ L) :=
          Nat.mul_le_mul_left _ hA2card
      _ ≤ p ^ (L - 1) := hmain
      _ ≤ X := hLX
  have hc := Finset.card_le_card hcover
  have hu := Finset.card_union_le A1 A2
  have : 2 * (E * ((range X).filter fun a =>
      (a + 1).centralBinom.factorization p < (a + 1).factorization p).card) ≤ 2 * X := by
    calc 2 * (E * ((range X).filter fun a =>
          (a + 1).centralBinom.factorization p < (a + 1).factorization p).card)
        ≤ 2 * (E * (A1.card + A2.card)) := by
          apply Nat.mul_le_mul_left
          nlinarith
      _ = 2 * E * A1.card + 2 * E * A2.card := by ring
      _ ≤ X + X := Nat.add_le_add h2A1 h2A2
      _ = 2 * X := by ring
  omega

/-- `∑_{P < n ≤ N} 1 / n² ≤ 1 / P`. -/
theorem fk_sq_tail (P : ℕ) (hP : 1 ≤ P) (N : ℕ) :
    ∑ n ∈ Ioc P N, (1 : ℚ) / (n : ℚ) ^ 2 ≤ 1 / (P : ℚ) := by
  have key : ∀ k : ℕ, ∑ n ∈ Ioc P (P + k), (1 : ℚ) / (n : ℚ) ^ 2 ≤
      1 / (P : ℚ) - 1 / ((P + k : ℕ) : ℚ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show P + (k + 1) = (P + k) + 1 by ring, sum_Ioc_succ_top (by omega)]
      have ha : (0 : ℚ) < ((P + k : ℕ) : ℚ) := by exact_mod_cast (show 0 < P + k by omega)
      set a : ℚ := ((P + k : ℕ) : ℚ) with hadef
      have hcast : (((P + k + 1 : ℕ)) : ℚ) = a + 1 := by grind
      rw [hcast]
      have hstep : (1 : ℚ) / (a + 1) ^ 2 ≤ 1 / a - 1 / (a + 1) := by
        have e : 1 / a - 1 / (a + 1) = 1 / (a * (a + 1)) := by grind
        rw [e]
        apply one_div_le_one_div_of_le (by positivity)
        grind
      linarith
  rcases le_or_gt N P with h | h
  · aesop
  · obtain ⟨k, rfl⟩ : ∃ k, N = P + k := ⟨N - P, by omega⟩
    have h1 := key k
    have h2 : (0 : ℚ) ≤ 1 / ((P + k : ℕ) : ℚ) := by positivity
    linarith

/-- Primes with the same number of base-`p` digits of `U` have reciprocal sum at most `2`. -/
theorem fk_band (P : Finset ℕ) (U j : ℕ) (hj : 1 ≤ j)
    (hP : ∀ p ∈ P, p.Prime ∧ p ^ j ≤ U ∧ U < p ^ (j + 1)) : ∑ p ∈ P, (1 : ℚ) / p ≤ 2 := by
  rcases P.eq_empty_or_nonempty with hE | hne
  · rw [hE, sum_empty]; norm_num
  set W := P.max' hne with hW
  have hWm : W ∈ P := P.max'_mem hne
  have hle : ∀ p ∈ P, p ≤ W := fun p hp => P.le_max' p hp
  have hgap : ∀ p ∈ P, W < p * p := by
    intro p hp
    refine lt_of_not_ge (fun h => ?_)
    have hp1 := (hP p hp).1.one_lt
    have h1 : (p * p) ^ j ≤ W ^ j := Nat.pow_le_pow_left h j
    have h2 : W ^ j ≤ U := (hP W hWm).2.1
    have h3 : p ^ (j + 1) ≤ (p * p) ^ j := by
      rw [← pow_two, ← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    grind
  have hdis : (P : Set ℕ).PairwiseDisjoint (fun p => (range W).filter (fun a => p ∣ a + 1)) := by
    intro p hp q hq hpq
    apply Finset.disjoint_left.mpr
    intro a ha hb
    rw [mem_filter, mem_range] at ha hb
    have hmul := Nat.Prime.dvd_mul_of_dvd_ne hpq (hP p hp).1 (hP q hq).1 ha.2 hb.2
    have hle' : p * q ≤ a + 1 := Nat.le_of_dvd (Nat.succ_pos a) hmul
    rcases le_total p q with h | h
    · have h5 := Nat.mul_le_mul_left p h
      have h6 := hgap p hp
      omega
    · have h5 := Nat.mul_le_mul_right q h
      have h6 := hgap q hq
      omega
  have hcount : ∑ p ∈ P, W / p ≤ W := by
    calc ∑ p ∈ P, W / p = ∑ p ∈ P, ((range W).filter (fun a => p ∣ a + 1)).card :=
          sum_congr rfl (fun p _ => (Nat.card_multiples W p).symm)
      _ = (P.biUnion (fun p => (range W).filter (fun a => p ∣ a + 1))).card :=
          (card_biUnion hdis).symm
      _ ≤ (range W).card := card_le_card (biUnion_subset.mpr (fun p _ => filter_subset _ _))
      _ = W := card_range W
  have hW0 : 0 < W := (hP W hWm).1.pos
  have hterm : ∀ p ∈ P, (W : ℚ) / 2 * (1 / (p : ℚ)) ≤ ((W / p : ℕ) : ℚ) := by
    intro p hp
    have hp0 : 0 < p := (hP p hp).1.pos
    have h1 : 0 < W / p := Nat.div_pos (hle p hp) hp0
    have h2 : W ≤ 2 * (p * (W / p)) := by
      have e := Nat.div_add_mod W p
      have hm := Nat.mod_lt W hp0
      nlinarith
    have hpQ : (0 : ℚ) < p := by exact_mod_cast hp0
    have h4 : (W : ℚ) ≤ 2 * ((p : ℚ) * ((W / p : ℕ) : ℚ)) := by exact_mod_cast h2
    calc (W : ℚ) / 2 * (1 / (p : ℚ)) = (W : ℚ) / (2 * p) := by ring
      _ ≤ ((W / p : ℕ) : ℚ) := by
          rw [div_le_iff₀ (by positivity)]
          calc (W : ℚ) ≤ 2 * ((p : ℚ) * ((W / p : ℕ) : ℚ)) := h4
            _ = ((W / p : ℕ) : ℚ) * (2 * p) := by ring
  have hsum : (W : ℚ) / 2 * ∑ p ∈ P, (1 : ℚ) / p ≤ W := by
    rw [mul_sum]
    calc ∑ p ∈ P, (W : ℚ) / 2 * (1 / (p : ℚ)) ≤ ∑ p ∈ P, ((W / p : ℕ) : ℚ) := sum_le_sum hterm
      _ = ((∑ p ∈ P, W / p : ℕ) : ℚ) := (Nat.cast_sum P (fun p => W / p)).symm
      _ ≤ (W : ℚ) := by exact_mod_cast hcount
  refine le_of_not_gt (fun hc => ?_)
  have h5 : (W : ℚ) / 2 * 2 < (W : ℚ) / 2 * ∑ p ∈ P, (1 : ℚ) / p :=
    mul_lt_mul_of_pos_left hc (by positivity)
  linarith

/-- Multiples of `p` below `X` with all base-`p` digits small. -/
noncomputable def fkF3 (X p : ℕ) : Finset ℕ :=
  (range X).filter fun b => p ∣ b + 1 ∧ ∀ e, 2 * (((b + 1) / p ^ e) % p) < p

theorem fk_A1 (p X i : ℕ) (hp : p.Prime) (hpj : p ^ (i + 1) ≤ 2 * X) :
    (fkF3 X p).card * p ^ (i + 1) ≤ 2 * X * dzSmall p ^ i := by
  have hp0 : 0 < p := hp.pos
  set q := p ^ (i + 1) with hq
  have hpi0 : 0 < p ^ i := by positivity
  set G := (range (p ^ i)).filter (fun v => ∀ e < i, 2 * ((v / p ^ e) % p) < p) with hG
  have hinj : (fkF3 X p).card ≤ (range (X / q + 1) ×ˢ G).card := by
    apply card_le_card_of_injOn (fun b => ((b + 1) / q, ((b + 1) / p) % p ^ i))
    · intro b hb
      rw [mem_coe, fkF3, mem_filter, mem_range] at hb
      rw [mem_coe, mem_product, mem_range, hG, mem_filter, mem_range]
      refine ⟨?_, Nat.mod_lt _ hpi0, ?_⟩
      · show (b + 1) / q < X / q + 1
        have : (b + 1) / q ≤ X / q := Nat.div_le_div_right (by omega)
        omega
      · intro e he
        show 2 * ((((b + 1) / p) % p ^ i) / p ^ e % p) < p
        rw [fk_digit_mod p _ i e he, Nat.div_div_eq_div_mul, ← pow_succ']
        exact hb.2.2 (e + 1)
    · intro a ha b hb h
      rw [mem_coe, fkF3, mem_filter] at ha hb
      simp only [Prod.mk.injEq] at h
      have hqa : (a + 1) / q = (a + 1) / p / p ^ i := by
        rw [Nat.div_div_eq_div_mul, ← pow_succ']
      have hqb : (b + 1) / q = (b + 1) / p / p ^ i := by
        rw [Nat.div_div_eq_div_mul, ← pow_succ']
      have hu : (a + 1) / p = (b + 1) / p := by
        have h1 := Nat.div_add_mod ((a + 1) / p) (p ^ i)
        have h2 := Nat.div_add_mod ((b + 1) / p) (p ^ i)
        grind
      have ea := Nat.mul_div_cancel' ha.2.1
      have eb := Nat.mul_div_cancel' hb.2.1
      rw [hu] at ea
      omega
  have hprod : (range (X / q + 1) ×ˢ G).card ≤ (X / q + 1) * dzSmall p ^ i := by
    rw [card_product, card_range]
    exact Nat.mul_le_mul_left _ (fk_count p hp0 i)
  have hXq : (X / q + 1) * q ≤ 2 * X := by
    rcases le_or_gt q X with h | h
    · have := Nat.div_mul_le_self X q
      rw [add_mul, one_mul]
      omega
    · rw [Nat.div_eq_of_lt h, zero_add, one_mul]
      exact hpj
  calc (fkF3 X p).card * q ≤ (X / q + 1) * dzSmall p ^ i * q :=
        Nat.mul_le_mul_right _ (le_trans hinj hprod)
    _ = (X / q + 1) * q * dzSmall p ^ i := by ring
    _ ≤ 2 * X * dzSmall p ^ i := Nat.mul_le_mul_right _ hXq

theorem fk_A1Q (p X i : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (hpj : p ^ (i + 1) ≤ 2 * X) :
    ((fkF3 X p).card : ℚ) ≤ 3 * X * (2 / 3 : ℚ) ^ (i + 1) / p := by
  have h := fk_A1 p X i hp hpj
  have hs : 3 * dzSmall p ≤ 2 * p := by have := dzSmall_le p; omega
  have hpQ : (0 : ℚ) < p := by positivity
  have hsQ : (dzSmall p : ℚ) ≤ 2 / 3 * p := by
    have h1 : ((3 * dzSmall p : ℕ) : ℚ) ≤ ((2 * p : ℕ) : ℚ) := by exact_mod_cast hs
    grind
  have hQ : ((fkF3 X p).card : ℚ) * (p : ℚ) ^ (i + 1) ≤ 2 * X * (dzSmall p : ℚ) ^ i := by
    exact_mod_cast h
  have hpow : (dzSmall p : ℚ) ^ i ≤ (2 / 3 * p) ^ i := pow_le_pow_left₀ (by positivity) hsQ i
  rw [le_div_iff₀ hpQ]
  have hpi : (0 : ℚ) < (p : ℚ) ^ i := by positivity
  refine le_of_mul_le_mul_right ?_ hpi
  calc ((fkF3 X p).card : ℚ) * p * p ^ i = ((fkF3 X p).card : ℚ) * p ^ (i + 1) := by ring
    _ ≤ 2 * X * (dzSmall p : ℚ) ^ i := hQ
    _ ≤ 2 * X * (2 / 3 * p) ^ i := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = 3 * X * (2 / 3) ^ (i + 1) * p ^ i := by rw [mul_pow]; ring

/-- The bad set is covered by three families: small primes, square divisors, and multiples of a
large prime with all digits small. -/
theorem fk_assemble (D : ℕ) (hD : 0 < D) (r : ℕ) (hr : 36 * (D : ℚ) * (2 / 3 : ℚ) ^ r ≤ 1)
    (X : ℕ)
    (hsmall : ∀ p ∈ range (3 * D + 1), 3 * D * (3 * D + 1) *
      ((range X).filter fun a =>
        (a + 1).centralBinom.factorization p < (a + 1).factorization p).card ≤ X)
    (S : Finset ℕ)
    (hS : ∀ b ∈ S, b < X ∧ ∃ p : ℕ, p.Prime ∧ p ^ (r + 1) ≤ 2 * X ∧
      (b + 1).centralBinom.factorization p < (b + 1).factorization p) :
    D * S.card ≤ X := by
  set Q3 := (Ioc (3 * D) X).filter (fun p => p.Prime ∧ p ^ (r + 1) ≤ 2 * X) with hQ3
  have hcover : S ⊆ ((range (3 * D + 1)).biUnion (fun p => (range X).filter fun a =>
        (a + 1).centralBinom.factorization p < (a + 1).factorization p) ∪
      (Ioc (3 * D) X).biUnion (fun p => (range X).filter fun a => p ^ 2 ∣ a + 1)) ∪
      Q3.biUnion (fun p => fkF3 X p) := by
    intro b hb
    obtain ⟨hbX, p, pp, hpr, hlt⟩ := hS b hb
    have hv1 : 1 ≤ (b + 1).factorization p := by omega
    have hpd : p ∣ b + 1 := (pp.dvd_iff_one_le_factorization (Nat.succ_ne_zero b)).mpr hv1
    by_cases hpP : p ≤ 3 * D
    · aesop
    · have hpX : p ≤ X := by
        have := Nat.le_of_dvd (Nat.succ_pos b) hpd
        omega
      have hpI : p ∈ Ioc (3 * D) X := mem_Ioc.mpr ⟨by omega, hpX⟩
      by_cases hp2 : p ^ 2 ∣ b + 1
      · apply mem_union_left
        apply mem_union_right
        exact mem_biUnion.mpr ⟨p, hpI, mem_filter.mpr ⟨mem_range.mpr hbX, hp2⟩⟩
      · apply mem_union_right
        have hv : (b + 1).factorization p < 2 :=
          lt_of_not_ge (fun h => hp2 ((pp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero b)).mpr h))
        refine mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨hpI, pp, hpr⟩, ?_⟩
        refine mem_filter.mpr ⟨mem_range.mpr hbX, hpd, ?_⟩
        intro i
        refine lt_of_not_ge (fun hbig => ?_)
        have h1 := dzBig_le_carries p (i + 1) (b + 1) pp
        have h2 : 1 ≤ dzBig p (i + 1) (b + 1) := by
          unfold dzBig
          apply card_pos.mpr
          exact ⟨i, mem_filter.mpr ⟨mem_range.mpr (by omega), hbig⟩⟩
        omega
  set S1 := ∑ p ∈ range (3 * D + 1), ((range X).filter fun a =>
      (a + 1).centralBinom.factorization p < (a + 1).factorization p).card with hS1
  set S2 := ∑ p ∈ Ioc (3 * D) X, ((range X).filter fun a => p ^ 2 ∣ a + 1).card with hS2
  set S3 := ∑ p ∈ Q3, (fkF3 X p).card with hS3
  have hcard : S.card ≤ S1 + S2 + S3 := by
    calc S.card ≤ _ := card_le_card hcover
      _ ≤ ((range (3 * D + 1)).biUnion (fun p => (range X).filter fun a =>
            (a + 1).centralBinom.factorization p < (a + 1).factorization p) ∪
          (Ioc (3 * D) X).biUnion (fun p => (range X).filter fun a => p ^ 2 ∣ a + 1)).card +
          (Q3.biUnion (fun p => fkF3 X p)).card := card_union_le _ _
      _ ≤ (((range (3 * D + 1)).biUnion (fun p => (range X).filter fun a =>
            (a + 1).centralBinom.factorization p < (a + 1).factorization p)).card +
          ((Ioc (3 * D) X).biUnion (fun p => (range X).filter fun a => p ^ 2 ∣ a + 1)).card) +
          (Q3.biUnion (fun p => fkF3 X p)).card := Nat.add_le_add_right (card_union_le _ _) _
      _ ≤ S1 + S2 + S3 := add_le_add (add_le_add card_biUnion_le card_biUnion_le) card_biUnion_le
  -- small primes
  have h1 : 3 * D * S1 ≤ X := by
    have h1a : (3 * D + 1) * (3 * D * S1) ≤ (3 * D + 1) * X := by
      calc (3 * D + 1) * (3 * D * S1) = ∑ p ∈ range (3 * D + 1), 3 * D * (3 * D + 1) *
            ((range X).filter fun a =>
              (a + 1).centralBinom.factorization p < (a + 1).factorization p).card := by
            rw [hS1, mul_sum, mul_sum]
            apply sum_congr rfl
            intro p _
            ring
        _ ≤ ∑ p ∈ range (3 * D + 1), X := sum_le_sum hsmall
        _ = (3 * D + 1) * X := by simp
    nlinarith
  -- squares
  have h2 : (3 * (D : ℚ)) * (S2 : ℚ) ≤ X := by
    have hterm : ∀ p ∈ Ioc (3 * D) X,
        ((((range X).filter fun a => p ^ 2 ∣ a + 1).card : ℕ) : ℚ) ≤ (X : ℚ) * (1 / (p : ℚ) ^ 2) := by
      intro p _
      rw [Nat.card_multiples X (p ^ 2)]
      have h3 : ((X / p ^ 2 : ℕ) : ℚ) ≤ (X : ℚ) / ((p ^ 2 : ℕ) : ℚ) := Nat.cast_div_le
      push_cast at h3
      rw [mul_one_div]
      exact h3
    have hsum : (S2 : ℚ) ≤ (X : ℚ) * ∑ p ∈ Ioc (3 * D) X, (1 : ℚ) / (p : ℚ) ^ 2 := by
      rw [hS2, Nat.cast_sum, mul_sum]
      exact sum_le_sum hterm
    have htail := fk_sq_tail (3 * D) (by omega) X
    push_cast at htail
    calc (3 * (D : ℚ)) * (S2 : ℚ) ≤ (3 * (D : ℚ)) * ((X : ℚ) * ∑ p ∈ Ioc (3 * D) X,
          (1 : ℚ) / (p : ℚ) ^ 2) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ (3 * (D : ℚ)) * ((X : ℚ) * (1 / (3 * (D : ℚ)))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          nlinarith
      _ = X := by field_simp
  -- large primes, all digits small
  have h3 : (3 * (D : ℚ)) * (S3 : ℚ) ≤ X := by
    have hF : ∀ p ∈ Q3, ((fkF3 X p).card : ℚ) ≤
        3 * X * (2 / 3 : ℚ) ^ (Nat.log p (2 * X)) / p := by
      intro p hp
      obtain ⟨hpI, pp, hpr⟩ := mem_filter.mp hp
      have hp3 : 3 ≤ p := by grind
      have hX2 : 2 * X ≠ 0 := by grind
      have hjr : r + 1 ≤ Nat.log p (2 * X) := Nat.le_log_of_pow_le pp.one_lt hpr
      have hpj : p ^ (Nat.log p (2 * X)) ≤ 2 * X := Nat.pow_log_le_self p hX2
      obtain ⟨i, hi⟩ : ∃ i, Nat.log p (2 * X) = i + 1 := ⟨Nat.log p (2 * X) - 1, by omega⟩
      rw [hi] at hpj ⊢
      exact fk_A1Q p X i pp hp3 hpj
    have hmaps : ∀ p ∈ Q3, Nat.log p (2 * X) ∈ Ico (r + 1) (2 * X + 1) := by
      intro p hp
      obtain ⟨_, pp, hpr⟩ := mem_filter.mp hp
      exact mem_Ico.mpr ⟨Nat.le_log_of_pow_le pp.one_lt hpr,
        Nat.lt_succ_of_le (Nat.log_le_self p (2 * X))⟩
    have hband : ∀ j ∈ Ico (r + 1) (2 * X + 1),
        ∑ p ∈ Q3.filter (fun p => Nat.log p (2 * X) = j), (1 : ℚ) / p ≤ 2 := by
      intro j hj
      apply fk_band _ (2 * X) j (by have := (mem_Ico.mp hj).1; omega)
      intro p hp
      obtain ⟨hpQ, hpj⟩ := mem_filter.mp hp
      obtain ⟨hpI, pp, _⟩ := mem_filter.mp hpQ
      have hX2 : 2 * X ≠ 0 := by grind
      refine ⟨pp, ?_, ?_⟩
      · rw [← hpj]; exact Nat.pow_log_le_self p hX2
      · rw [← hpj]; exact Nat.lt_pow_succ_log_self pp.one_lt (2 * X)
    have hS3Q : (S3 : ℚ) ≤ 12 * X * (2 / 3 : ℚ) ^ r := by
      calc (S3 : ℚ) = ∑ p ∈ Q3, ((fkF3 X p).card : ℚ) := by rw [hS3, Nat.cast_sum]
        _ ≤ ∑ p ∈ Q3, 3 * X * (2 / 3 : ℚ) ^ (Nat.log p (2 * X)) / p := sum_le_sum hF
        _ = ∑ j ∈ Ico (r + 1) (2 * X + 1), ∑ p ∈ Q3.filter (fun p => Nat.log p (2 * X) = j),
              3 * X * (2 / 3 : ℚ) ^ (Nat.log p (2 * X)) / p :=
            (sum_fiberwise_of_maps_to hmaps _).symm
        _ = ∑ j ∈ Ico (r + 1) (2 * X + 1), (3 * X * (2 / 3 : ℚ) ^ j) *
              ∑ p ∈ Q3.filter (fun p => Nat.log p (2 * X) = j), (1 : ℚ) / p := by
            apply sum_congr rfl
            intro j _
            rw [mul_sum]
            apply sum_congr rfl
            intro p hp
            rw [(mem_filter.mp hp).2]
            ring
        _ ≤ ∑ j ∈ Ico (r + 1) (2 * X + 1), (3 * X * (2 / 3 : ℚ) ^ j) * 2 := by
            apply sum_le_sum
            intro j hj
            exact mul_le_mul_of_nonneg_left (hband j hj) (by positivity)
        _ = 6 * X * ∑ j ∈ Ico (r + 1) (2 * X + 1), (2 / 3 : ℚ) ^ j := by
            rw [mul_sum]
            ring
        _ ≤ 6 * X * ((2 / 3 : ℚ) ^ (r + 1) / (1 - 2 / 3)) :=
            mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num))
              (by positivity)
        _ = 12 * X * (2 / 3 : ℚ) ^ r := by rw [pow_succ]; ring
    calc (3 * (D : ℚ)) * (S3 : ℚ) ≤ (3 * (D : ℚ)) * (12 * X * (2 / 3 : ℚ) ^ r) :=
          mul_le_mul_of_nonneg_left hS3Q (by positivity)
      _ = (36 * (D : ℚ) * (2 / 3 : ℚ) ^ r) * X := by ring
      _ ≤ 1 * X := mul_le_mul_of_nonneg_right hr (by positivity)
      _ = X := one_mul _
  have hc : (S.card : ℚ) ≤ (S1 : ℚ) + S2 + S3 := by exact_mod_cast hcard
  have h1Q : (3 * (D : ℚ)) * (S1 : ℚ) ≤ X := by exact_mod_cast h1
  have e1 : (D : ℚ) * S.card ≤ (D : ℚ) * ((S1 : ℚ) + S2 + S3) :=
    mul_le_mul_of_nonneg_left hc (by positivity)
  have e2 : (D : ℚ) * ((S1 : ℚ) + S2 + S3) =
      ((3 * (D : ℚ)) * (S1 : ℚ) + (3 * (D : ℚ)) * (S2 : ℚ) + (3 * (D : ℚ)) * (S3 : ℚ)) / 3 := by
    ring
  rw [e2] at e1
  have hfin : (D : ℚ) * S.card ≤ X := by linarith
  exact_mod_cast hfin


/-- Kummer: the carries of `m + m` in base `p` count `v_p(C(2m, m))`. -/
theorem ka_kummer (p m : ℕ) (hp : p.Prime) :
    (m.centralBinom).factorization p =
      ((Finset.Ico 1 (Nat.log p (2*m)+1)).filter (fun s => p^s ≤ 2*(m % p^s))).card := by
  have hfact : Fact p.Prime := ⟨hp⟩
  rw [Nat.factorization_def _ hp, Nat.centralBinom_eq_two_mul_choose]
  have h2 : 2 * m = m + m := by ring
  rw [h2, padicValNat_choose' (p := p) (n := m) (k := m) (b := Nat.log p (m + m) + 1)
    (Nat.lt_succ_self _)]
  congr 1
  apply Finset.filter_congr
  intro s _
  rw [two_mul]

/-- Membership in a filter, for whatever decidability instance the filter carries. -/
theorem ka_mem_filter {α : Type*} {p : α → Prop} {s : Finset α} {a : α} (inst : DecidablePred p)
    (h : a ∈ @Finset.filter α p inst s) : a ∈ s ∧ p a :=
  (@Finset.mem_filter α p inst s a).mp h

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R1_H2_R2.H1 := by
  unfold OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R1_H2_R2.H1
  intro C
  refine ⟨100, fun J hJ => ?_⟩
  set D := 2 ^ (J / 2 + 1) with hD
  have hDpos : 0 < D := by positivity
  have hper : ∀ p : ℕ, ∃ M : ℕ, ∀ X ≥ M, 3 * D * (3 * D + 1) *
      ((range X).filter fun a =>
        (a + 1).centralBinom.factorization p < (a + 1).factorization p).card ≤ X := by
    intro p
    by_cases hp : p.Prime
    · exact fk_perPrime p hp _
    · aesop
  choose Mf hMf using hper
  -- the exponent condition: 36 D (2/3)^(J-1) ≤ 1
  have hr : 36 * (D : ℚ) * (2 / 3 : ℚ) ^ (J - 1) ≤ 1 := by
    have hJ2 : 50 ≤ J / 2 := by omega
    have e1 : (D : ℚ) = 2 * 2 ^ (J / 2) := by grind
    have e2 : (2 / 3 : ℚ) ^ (J - 1) = (3 / 2) * (2 / 3) ^ J := by
      have : J = (J - 1) + 1 := by omega
      grind
    have h3 : (2 / 3 : ℚ) ^ J ≤ (4 / 9) ^ (J / 2) := by
      calc (2 / 3 : ℚ) ^ J ≤ (2 / 3) ^ (2 * (J / 2)) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = (4 / 9) ^ (J / 2) := by rw [pow_mul]; norm_num
    have h4 : (2 : ℚ) ^ (J / 2) * (4 / 9) ^ (J / 2) = (8 / 9) ^ (J / 2) := by
      rw [← mul_pow]; norm_num
    have h5 : (8 / 9 : ℚ) ^ (J / 2) ≤ (8 / 9) ^ 50 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hJ2
    rw [e1, e2]
    nlinarith
  refine ⟨(range (3 * D + 1)).sup Mf + 1, fun b hb => ?_⟩
  have hbJ : b ≤ b ^ J := Nat.le_self_pow (by omega) b
  set X := 2 * b ^ J with hX
  have hXM : (range (3 * D + 1)).sup Mf ≤ X := by omega
  have hsuff : ∀ S : Finset ℕ, (∀ u ∈ S, u < X ∧ ∃ p : ℕ, p.Prime ∧ p ≤ b ∧
      C (u + 1) p < (u + 1).factorization p) → 2 ^ (J / 2) * S.card ≤ b ^ J := by
    intro S hS
    have key := fk_assemble D hDpos (J - 1) hr X
      (fun p hp => hMf p X (le_trans (le_sup hp) hXM)) S (fun u hu => by
        obtain ⟨huX, p, pp, hpb, hlt⟩ := hS u hu
        refine ⟨huX, p, pp, ?_, ?_⟩
        · have e : J - 1 + 1 = J := by omega
          rw [e]
          calc p ^ J ≤ b ^ J := Nat.pow_le_pow_left hpb J
            _ ≤ 2 * X := by rw [hX]; omega
        · rw [ka_kummer p (u + 1) pp]
          exact hlt)
    have e : D = 2 * 2 ^ (J / 2) := by omega
    rw [e] at key
    have h2 : 2 * (2 ^ (J / 2) * S.card) ≤ 2 * b ^ J := by grind
    omega
  grind

