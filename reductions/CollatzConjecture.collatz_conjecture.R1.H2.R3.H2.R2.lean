import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R3

-- Reduction CollatzConjecture.collatz_conjecture.R1.H2.R3.H2.R2 of step CollatzConjecture.collatz_conjecture.R1.H2.R3.H2
-- Unified Simons-de Weger m-cycle decomposition (m <= 6 -> m >= 7)
-- Credit: @Dinomvicus

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R3_H2_R2

open CollatzConjecture

def H1 : Prop :=
  ∀ K L : ℕ, 1 ≤ K → K < 10500 → 3 ^ K < 2 ^ L →
    (1 : ℝ) / 3000 ≤ (L : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3

def H2 : Prop :=
  ∀ n : ℕ, 1 < n → n < 18000 → ∃ i : ℕ, collatzStep^[i] n < n

def H3 : Prop :=
  ∀ n k : ℕ, 1 < n → 0 < k → collatzStep^[k] n = n →
    (∀ i : ℕ, n ≤ collatzStep^[i] n) →
    let o := ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card
    let m := ((Finset.range k).filter (fun i => collatzStep^[i] n % 4 = 1)).card
    7 ≤ m → n ≤ 2 ^ 100 * o ^ 21 → False

lemma step_even {x : ℕ} (hx : x % 2 = 0) : collatzStep x = x / 2 := by
  rw [collatzStep, if_pos (Nat.even_iff.mpr hx)]

lemma step_odd {x : ℕ} (hx : x % 2 = 1) : collatzStep x = 3 * x + 1 := by
  rw [collatzStep, if_neg (by rw [Nat.even_iff]; omega)]

lemma min_odd {n : ℕ} (hn : 1 < n) (hmin : ∀ i : ℕ, n ≤ collatzStep^[i] n) :
    n % 2 = 1 := by
  by_contra h
  have hev : n % 2 = 0 := by omega
  have h1 := hmin 1
  simp only [Function.iterate_one] at h1
  rw [step_even hev] at h1
  omega

lemma ascent_step {x : ℕ} (hx : x % 4 = 3) :
    collatzStep x % 2 = 0 ∧
    collatzStep (collatzStep x) % 2 = 1 ∧
    collatzStep (collatzStep x) = (3 * x + 1) / 2 ∧
    x < collatzStep (collatzStep x) ∧
    2 * (collatzStep (collatzStep x) + 1) = 3 * (x + 1) := by
  have hx1 : x % 2 = 1 := by omega
  have h1 : collatzStep x = 3 * x + 1 := step_odd hx1
  have h1e : (3 * x + 1) % 2 = 0 := by omega
  have h2 : collatzStep (collatzStep x) = (3 * x + 1) / 2 := by
    rw [h1, step_even h1e]
  refine ⟨by rw [h1]; omega, ?_, h2, ?_, ?_⟩ <;> omega

lemma ascent_chain {n : ℕ} (t0 : ℕ) (hodd0 : collatzStep^[t0] n % 2 = 1) :
    ∀ r : ℕ,
      (∀ j < r, collatzStep^[t0 + 2 * j] n % 4 ≠ 1) →
      (∀ j ≤ r, collatzStep^[t0 + 2 * j] n % 2 = 1) ∧
      (∀ j < r, collatzStep^[t0 + 2 * j + 1] n % 2 = 0) ∧
      (0 < r → collatzStep^[t0] n < collatzStep^[t0 + 2 * r] n) ∧
      2 ^ r * (collatzStep^[t0 + 2 * r] n + 1) = 3 ^ r * (collatzStep^[t0] n + 1) := by
  intro r
  induction r with
  | zero =>
    intro _
    refine ⟨fun j hj => ?_, fun j hj => by omega, fun h => by omega, by simp⟩
    have : j = 0 := by omega
    subst this; simpa using hodd0
  | succ r ih =>
    intro hne
    have hne_lt : ∀ j < r, collatzStep^[t0 + 2 * j] n % 4 ≠ 1 := fun j hj =>
      hne j (Nat.lt_succ_of_lt hj)
    obtain ⟨hodd_all, hev_r, hlt_r, heq_r⟩ := ih hne_lt
    have hodd_r : collatzStep^[t0 + 2 * r] n % 2 = 1 := hodd_all r le_rfl
    have hmod3 : collatzStep^[t0 + 2 * r] n % 4 = 3 := by
      have hne_r := hne r (Nat.lt_succ_self r)
      omega
    obtain ⟨hs1, hs2, hs3, hs4, hs5⟩ := ascent_step hmod3
    have h_step1 : collatzStep^[t0 + 2 * r + 1] n =
        collatzStep (collatzStep^[t0 + 2 * r] n) := by
      rw [Function.iterate_succ_apply']
    have h_step2 : collatzStep^[t0 + 2 * (r + 1)] n =
        collatzStep (collatzStep (collatzStep^[t0 + 2 * r] n)) := by
      have : t0 + 2 * (r + 1) = (t0 + 2 * r + 1) + 1 := by omega
      rw [this, Function.iterate_succ_apply', h_step1]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j hj
      by_cases hjr : j ≤ r
      · exact hodd_all j hjr
      · have : j = r + 1 := by omega
        subst this; rw [h_step2]; exact hs2
    · intro j hj
      by_cases hjr : j < r
      · exact hev_r j hjr
      · have : j = r := by omega
        subst this; rw [h_step1]; exact hs1
    · intro _
      rw [h_step2]
      by_cases hr0 : r = 0
      · subst hr0; simpa using hs4
      · exact lt_trans (hlt_r (by omega)) hs4
    · rw [h_step2, pow_succ, pow_succ]
      calc
        2 ^ r * 2 * (collatzStep (collatzStep (collatzStep^[t0 + 2 * r] n)) + 1)
            = 2 ^ r * (2 * (collatzStep (collatzStep (collatzStep^[t0 + 2 * r] n)) + 1)) := by ring
        _ = 2 ^ r * (3 * (collatzStep^[t0 + 2 * r] n + 1)) := by rw [hs5]
        _ = 3 * (2 ^ r * (collatzStep^[t0 + 2 * r] n + 1)) := by ring
        _ = 3 * (3 ^ r * (collatzStep^[t0] n + 1)) := by rw [heq_r]
        _ = 3 ^ r * 3 * (collatzStep^[t0] n + 1) := by ring

lemma descent_chain {n : ℕ} (t0 : ℕ) :
    ∀ q : ℕ,
      (∀ s < q, collatzStep^[t0 + s] n % 2 = 0) →
      collatzStep^[t0] n = 2 ^ q * collatzStep^[t0 + q] n := by
  intro q
  induction q with
  | zero => intro _; simp
  | succ q ih =>
    intro hev
    have hq := ih (fun s hs => hev s (Nat.lt_succ_of_lt hs))
    have hlast : collatzStep^[t0 + q] n % 2 = 0 := hev q (Nat.lt_succ_self q)
    have hstep : collatzStep^[t0 + (q + 1)] n = collatzStep^[t0 + q] n / 2 := by
      have : t0 + (q + 1) = (t0 + q) + 1 := by omega
      rw [this, Function.iterate_succ_apply', step_even hlast]
    have hdiv : 2 * (collatzStep^[t0 + q] n / 2) = collatzStep^[t0 + q] n := by omega
    rw [hstep, pow_succ]
    calc
      collatzStep^[t0] n = 2 ^ q * collatzStep^[t0 + q] n := hq
      _ = 2 ^ q * (2 * (collatzStep^[t0 + q] n / 2)) := by rw [hdiv]
      _ = 2 ^ q * 2 * (collatzStep^[t0 + q] n / 2) := by ring

lemma next_peak_exists {n k t0 : ℕ} (hn : 1 < n)
    (hcyc : collatzStep^[k] n = n) (hmin : ∀ i : ℕ, n ≤ collatzStep^[i] n)
    (ht0_lt : t0 < k) (hodd0 : collatzStep^[t0] n % 2 = 1) :
    ∃ r : ℕ, t0 + 2 * r < k ∧ collatzStep^[t0 + 2 * r] n % 4 = 1 := by
  have hodd_n : n % 2 = 1 := min_odd hn hmin
  by_contra hno
  push Not at hno
  rcases Nat.mod_two_eq_zero_or_one (k - t0) with hpar | hpar
  · set d := (k - t0) / 2
    have hd_pos : 0 < d := by omega
    have hch := ascent_chain t0 hodd0 d (fun j hj => hno j (by omega))
    have hlt : collatzStep^[t0] n < collatzStep^[t0 + 2 * d] n := hch.2.2.1 hd_pos
    have hk_eq : t0 + 2 * d = k := by omega
    rw [hk_eq, hcyc] at hlt
    have hle := hmin t0
    omega
  · set d := (k - t0) / 2
    have hch := ascent_chain t0 hodd0 (d + 1) (fun j hj => hno j (by omega))
    have hev_k := hch.2.1 d (Nat.lt_succ_self d)
    have hk_eq : t0 + 2 * d + 1 = k := by omega
    rw [hk_eq, hcyc] at hev_k
    omega

lemma circuit_segment {n k t0 : ℕ} (hn : 1 < n)
    (hcyc : collatzStep^[k] n = n) (hmin : ∀ i : ℕ, n ≤ collatzStep^[i] n)
    (ht0_lt : t0 < k) (hodd0 : collatzStep^[t0] n % 2 = 1) :
    ∃ p q h : ℕ,
      let t1 := t0 + 2 * p + q
      1 ≤ p ∧ 1 ≤ q ∧ 1 ≤ h ∧
      t1 ≤ k ∧
      collatzStep^[t1] n % 2 = 1 ∧
      ((Finset.Ico t0 t1).filter (fun i => collatzStep^[i] n % 4 = 1)).card = 1 ∧
      ((Finset.Ico t0 t1).filter (fun i => collatzStep^[i] n % 2 = 1)).card = p ∧
      collatzStep^[t0] n + 1 = 2 ^ p * h ∧
      3 ^ p * h = 2 ^ q * collatzStep^[t1] n + 1 := by
  classical
  have hodd_n : n % 2 = 1 := min_odd hn hmin
  have hex := next_peak_exists hn hcyc hmin ht0_lt hodd0
  set r := Nat.find hex
  have hr_spec := Nat.find_spec hex
  have hr_lt_k : t0 + 2 * r < k := hr_spec.1
  have hr_peak : collatzStep^[t0 + 2 * r] n % 4 = 1 := hr_spec.2
  have hr_min : ∀ j < r, collatzStep^[t0 + 2 * j] n % 4 ≠ 1 := fun j hj => by
    have hnot := Nat.find_min hex hj
    intro hmod
    exact hnot ⟨by omega, hmod⟩
  have hch := ascent_chain t0 hodd0 r hr_min
  have hodd_all : ∀ j ≤ r, collatzStep^[t0 + 2 * j] n % 2 = 1 := hch.1
  have hev_r : ∀ j < r, collatzStep^[t0 + 2 * j + 1] n % 2 = 0 := hch.2.1
  have heq_r : 2 ^ r * (collatzStep^[t0 + 2 * r] n + 1) =
      3 ^ r * (collatzStep^[t0] n + 1) := hch.2.2.2
  set p := r + 1
  have hx1 : collatzStep^[t0 + 2 * r + 1] n = 3 * collatzStep^[t0 + 2 * r] n + 1 := by
    rw [Function.iterate_succ_apply', step_odd (by omega : collatzStep^[t0 + 2 * r] n % 2 = 1)]
  have hx1_ev : collatzStep^[t0 + 2 * r + 1] n % 2 = 0 := by rw [hx1]; omega
  have hx2p : collatzStep^[t0 + 2 * p] n = (3 * collatzStep^[t0 + 2 * r] n + 1) / 2 := by
    have : t0 + 2 * p = (t0 + 2 * r + 1) + 1 := by omega
    rw [this, Function.iterate_succ_apply', step_even hx1_ev, hx1]
  have hx2p_ev : collatzStep^[t0 + 2 * p] n % 2 = 0 := by rw [hx2p]; omega
  have hx2p_rel : 2 * (collatzStep^[t0 + 2 * p] n + 1) =
      3 * (collatzStep^[t0 + 2 * r] n + 1) := by rw [hx2p]; omega
  have heq_p : 2 ^ p * (collatzStep^[t0 + 2 * p] n + 1) =
      3 ^ p * (collatzStep^[t0] n + 1) := by
    show 2 ^ (r + 1) * (collatzStep^[t0 + 2 * p] n + 1) =
      3 ^ (r + 1) * (collatzStep^[t0] n + 1)
    rw [pow_succ, pow_succ]
    calc
      2 ^ r * 2 * (collatzStep^[t0 + 2 * p] n + 1)
          = 2 ^ r * (2 * (collatzStep^[t0 + 2 * p] n + 1)) := by ring
      _ = 2 ^ r * (3 * (collatzStep^[t0 + 2 * r] n + 1)) := by rw [hx2p_rel]
      _ = 3 * (2 ^ r * (collatzStep^[t0 + 2 * r] n + 1)) := by ring
      _ = 3 * (3 ^ r * (collatzStep^[t0] n + 1)) := by rw [heq_r]
      _ = 3 ^ r * 3 * (collatzStep^[t0] n + 1) := by ring
  have h2p_lt : t0 + 2 * p < k := by
    have hne1 : t0 + 2 * r + 1 ≠ k := by intro h; rw [h, hcyc] at hx1_ev; omega
    have hne2 : t0 + 2 * p ≠ k := by intro h; rw [h, hcyc] at hx2p_ev; omega
    omega
  have hex_odd : ∃ s : ℕ, collatzStep^[t0 + 2 * p + s] n % 2 = 1 :=
    ⟨k - (t0 + 2 * p), by rw [Nat.add_sub_cancel' (by omega), hcyc]; exact hodd_n⟩
  set q := Nat.find hex_odd
  have hq_odd : collatzStep^[t0 + 2 * p + q] n % 2 = 1 := Nat.find_spec hex_odd
  have hq_ev : ∀ s < q, collatzStep^[t0 + 2 * p + s] n % 2 = 0 := fun s hs => by
    have := Nat.find_min hex_odd hs
    omega
  have hq_pos : 1 ≤ q := by
    by_contra hq0
    have hqz : q = 0 := by omega
    rw [hqz, Nat.add_zero] at hq_odd
    omega
  have ht1_le : t0 + 2 * p + q ≤ k := by
    have hle : q ≤ k - (t0 + 2 * p) :=
      Nat.find_min' hex_odd (by rw [Nat.add_sub_cancel' (by omega), hcyc]; exact hodd_n)
    omega
  have hdesc : collatzStep^[t0 + 2 * p] n = 2 ^ q * collatzStep^[t0 + 2 * p + q] n :=
    descent_chain (t0 + 2 * p) q hq_ev
  have hpeak_set : (Finset.Ico t0 (t0 + 2 * p + q)).filter (fun i => collatzStep^[i] n % 4 = 1) =
      {t0 + 2 * r} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hi1, hi2⟩, hmod⟩
      by_cases hlt1 : i < t0 + 2 * r
      · rcases Nat.mod_two_eq_zero_or_one (i - t0) with hp | hp
        · set j := (i - t0) / 2
          have hij : i = t0 + 2 * j := by omega
          rw [hij] at hmod
          exact absurd hmod (hr_min j (by omega))
        · set j := (i - t0) / 2
          have hij : i = t0 + 2 * j + 1 := by omega
          have hev := hev_r j (by omega)
          rw [← hij] at hev
          omega
      · by_cases heq1 : i = t0 + 2 * r
        · exact heq1
        · by_cases heq2 : i = t0 + 2 * r + 1
          · rw [heq2] at hmod; omega
          · set s := i - (t0 + 2 * p)
            have his : i = t0 + 2 * p + s := by omega
            have hev := hq_ev s (by omega)
            rw [← his] at hev
            omega
    · rintro rfl
      exact ⟨⟨by omega, by omega⟩, hr_peak⟩
  have hpeak_card :
      ((Finset.Ico t0 (t0 + 2 * p + q)).filter (fun i => collatzStep^[i] n % 4 = 1)).card = 1 := by
    rw [hpeak_set, Finset.card_singleton]
  have hodd_set : (Finset.Ico t0 (t0 + 2 * p + q)).filter (fun i => collatzStep^[i] n % 2 = 1) =
      (Finset.range p).image (fun j => t0 + 2 * j) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨hi1, hi2⟩, hmod⟩
      by_cases hlt2p : i < t0 + 2 * p
      · rcases Nat.mod_two_eq_zero_or_one (i - t0) with hp | hp
        · refine ⟨(i - t0) / 2, by omega, by omega⟩
        · set j := (i - t0) / 2
          have hij : i = t0 + 2 * j + 1 := by omega
          by_cases hjr : j < r
          · have hev := hev_r j hjr
            rw [← hij] at hev; omega
          · have hj_eq : j = r := by omega
            have hi_eq : i = t0 + 2 * r + 1 := by omega
            rw [hi_eq] at hmod; omega
      · set s := i - (t0 + 2 * p)
        have his : i = t0 + 2 * p + s := by omega
        have hev := hq_ev s (by omega)
        rw [← his] at hev; omega
    · rintro ⟨j, hjp, rfl⟩
      exact ⟨⟨by omega, by omega⟩, hodd_all j (by omega)⟩
  have hodd_card :
      ((Finset.Ico t0 (t0 + 2 * p + q)).filter (fun i => collatzStep^[i] n % 2 = 1)).card = p := by
    rw [hodd_set, Finset.card_image_of_injective _ (fun a b hab => by omega), Finset.card_range]
  have hcop : Nat.Coprime (2 ^ p) (3 ^ p) := (by decide : Nat.Coprime 2 3).pow p p
  have hdvd : 2 ^ p ∣ collatzStep^[t0] n + 1 :=
    hcop.dvd_of_dvd_mul_left ⟨collatzStep^[t0 + 2 * p] n + 1, by linarith [heq_p]⟩
  obtain ⟨h, hh⟩ := hdvd
  have hh_pos : 1 ≤ h := by
    by_contra hz
    have h0 : h = 0 := by omega
    rw [h0, Nat.mul_zero] at hh
    omega
  have hpow2p_pos : 0 < 2 ^ p := Nat.pow_pos (by decide)
  have hrel : 3 ^ p * h = 2 ^ q * collatzStep^[t0 + 2 * p + q] n + 1 := by
    have hmul : 2 ^ p * (3 ^ p * h) = 2 ^ p * (collatzStep^[t0 + 2 * p] n + 1) := by
      calc
        2 ^ p * (3 ^ p * h) = 3 ^ p * (2 ^ p * h) := by ring
        _ = 3 ^ p * (collatzStep^[t0] n + 1) := by rw [← hh]
        _ = 2 ^ p * (collatzStep^[t0 + 2 * p] n + 1) := heq_p.symm
    have heq' := Nat.eq_of_mul_eq_mul_left hpow2p_pos hmul
    rw [hdesc] at heq'
    exact heq'
  exact ⟨p, q, h, by omega, hq_pos, hh_pos, ht1_le, hq_odd, hpeak_card, hodd_card, hh, hrel⟩

lemma ico_filter_card_add {f : ℕ → Bool} {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    ((Finset.Ico a c).filter (fun i => f i = true)).card =
    ((Finset.Ico a b).filter (fun i => f i = true)).card +
    ((Finset.Ico b c).filter (fun i => f i = true)).card := by
  have hunion : Finset.Ico a c = Finset.Ico a b ∪ Finset.Ico b c :=
    (Finset.Ico_union_Ico_eq_Ico hab hbc).symm
  have hdisj : Disjoint (Finset.Ico a b) (Finset.Ico b c) :=
    Finset.Ico_disjoint_Ico_consecutive a b c
  rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint
    (Finset.disjoint_filter_filter hdisj)]

lemma m_cycle_walk {n k : ℕ} (hn : 1 < n) (hk : 0 < k)
    (hcyc : collatzStep^[k] n = n) (hmin : ∀ i : ℕ, n ≤ collatzStep^[i] n) :
    ∀ rem t0 s K L : ℕ,
      t0 + rem = k →
      collatzStep^[t0] n % 2 = 1 →
      ((Finset.Ico 0 t0).filter (fun i => collatzStep^[i] n % 4 = 1)).card = s →
      ((Finset.Ico 0 t0).filter (fun i => collatzStep^[i] n % 2 = 1)).card = K →
      K + L = t0 →
      s ≤ L - K →
      (s = 0 → K = 0 ∧ L = 0 ∧ t0 = 0) →
      3 ^ K * (n + 1) ≤ 2 ^ L * (collatzStep^[t0] n + 1) →
      (1 ≤ s → 3 ^ K * (n + 1) < 2 ^ L * (collatzStep^[t0] n + 1)) →
      2 ^ K * (collatzStep^[t0] n + 1) ≤ 3 ^ K * (n + 1) →
      2 ^ L * n ^ s * (collatzStep^[t0] n + 1) ≤ 3 ^ K * (n + 1) ^ s * (n + 1) →
      (1 ≤ s → 2 ^ L * n ^ s * (collatzStep^[t0] n + 1) < 3 ^ K * (n + 1) ^ s * (n + 1)) →
      (1 ≤ s → 2 ^ (3 * 5 ^ (s - 1) * K) ≤ (n + 1) ^ (8 ^ s - 5 ^ s)) →
      ∃ m K_tot L_tot : ℕ,
        1 ≤ m ∧
        m = ((Finset.range k).filter (fun i => collatzStep^[i] n % 4 = 1)).card ∧
        K_tot = ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card ∧
        K_tot + L_tot = k ∧
        m ≤ L_tot - K_tot ∧
        3 ^ K_tot < 2 ^ L_tot ∧
        2 ^ L_tot * n ^ m < 3 ^ K_tot * (n + 1) ^ m ∧
        2 ^ (3 * 5 ^ (m - 1) * K_tot) ≤ (n + 1) ^ (8 ^ m - 5 ^ m) := by
  intro rem
  induction rem using Nat.strong_induction_on with
  | h rem ih =>
    intro t0 s K L hrem hodd_t0 hs_card hK_card hKL hs_le hz0 hlow_le hlow_lt hchain hup_le hup_lt hexp
    by_cases hrem0 : rem = 0
    · have ht0_eq : t0 = k := by omega
      have hs_pos : 1 ≤ s := by
        by_contra hs0
        have : s = 0 := by omega
        have := hz0 this
        omega
      have hxt0 : collatzStep^[t0] n = n := by rw [ht0_eq, hcyc]
      have h3lt2 : 3 ^ K < 2 ^ L := by
        have h1 := hlow_lt hs_pos
        rw [hxt0] at h1
        exact Nat.lt_of_mul_lt_mul_right h1
      have hup_final : 2 ^ L * n ^ s < 3 ^ K * (n + 1) ^ s := by
        have h1 := hup_lt hs_pos
        rw [hxt0] at h1
        exact Nat.lt_of_mul_lt_mul_right h1
      refine ⟨s, K, L, hs_pos, ?_, ?_, by omega, hs_le, h3lt2, hup_final, hexp hs_pos⟩
      · rw [← Nat.Ico_zero_eq_range, ← ht0_eq]; exact hs_card.symm
      · rw [← Nat.Ico_zero_eq_range, ← ht0_eq]; exact hK_card.symm
    · have ht0_lt : t0 < k := by omega
      obtain ⟨p, q, h, hp_pos, hq_pos, hh_pos, ht1_le, ht1_odd, hpk1, hodd1, hh_eq, hrel⟩ :=
        circuit_segment hn hcyc hmin ht0_lt hodd_t0
      set t1 := t0 + 2 * p + q
      set rem' := k - t1
      have hrem'_lt : rem' < rem := by omega
      have hs1_card :
          ((Finset.Ico 0 t1).filter (fun i => collatzStep^[i] n % 4 = 1)).card = s + 1 := by
        have hadd := @ico_filter_card_add (fun i => decide (collatzStep^[i] n % 4 = 1)) 0 t0 t1
          (Nat.zero_le t0) (by omega)
        simp only [decide_eq_true_eq] at hadd
        omega
      have hK1_card :
          ((Finset.Ico 0 t1).filter (fun i => collatzStep^[i] n % 2 = 1)).card = K + p := by
        have hadd := @ico_filter_card_add (fun i => decide (collatzStep^[i] n % 2 = 1)) 0 t0 t1
          (Nat.zero_le t0) (by omega)
        simp only [decide_eq_true_eq] at hadd
        omega
      have hseg_low : 3 ^ p * (collatzStep^[t0] n + 1) <
          2 ^ (p + q) * (collatzStep^[t1] n + 1) := by
        have h2q_ge : 2 ≤ 2 ^ q := by
          calc
            2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) hq_pos
        have hlt1 : 3 ^ p * h < 2 ^ q * (collatzStep^[t1] n + 1) := by
          have : 2 ^ q * (collatzStep^[t1] n + 1) = 2 ^ q * collatzStep^[t1] n + 2 ^ q := by ring
          omega
        have hmul := Nat.mul_lt_mul_of_pos_left hlt1 (Nat.pow_pos (by decide) : 0 < 2 ^ p)
        rw [pow_add]
        calc
          3 ^ p * (collatzStep^[t0] n + 1) = 3 ^ p * (2 ^ p * h) := by rw [hh_eq]
          _ = 2 ^ p * (3 ^ p * h) := by ring
          _ < 2 ^ p * (2 ^ q * (collatzStep^[t1] n + 1)) := hmul
          _ = 2 ^ p * 2 ^ q * (collatzStep^[t1] n + 1) := by ring
      have hseg_chain : 2 ^ p * (collatzStep^[t1] n + 1) < 3 ^ p * (collatzStep^[t0] n + 1) := by
        have hxt1_pos : 0 < collatzStep^[t1] n := by have := hmin t1; omega
        have h2q_ge : 2 ≤ 2 ^ q := by
          calc
            2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) hq_pos
        have hlt1 : collatzStep^[t1] n + 1 < 3 ^ p * h := by
          have : 2 * collatzStep^[t1] n ≤ 2 ^ q * collatzStep^[t1] n :=
            Nat.mul_le_mul_right _ h2q_ge
          omega
        have hmul := Nat.mul_lt_mul_of_pos_left hlt1 (Nat.pow_pos (by decide) : 0 < 2 ^ p)
        calc
          2 ^ p * (collatzStep^[t1] n + 1) < 2 ^ p * (3 ^ p * h) := hmul
          _ = 3 ^ p * (2 ^ p * h) := by ring
          _ = 3 ^ p * (collatzStep^[t0] n + 1) := by rw [hh_eq]
      have hseg_up : 2 ^ (p + q) * n * (collatzStep^[t1] n + 1) <
          3 ^ p * (n + 1) * (collatzStep^[t0] n + 1) := by
        have hle_min : n ≤ collatzStep^[t1] n := hmin t1
        have hnm : n * (collatzStep^[t1] n + 1) ≤ (n + 1) * collatzStep^[t1] n := by
          nlinarith
        have hlt_x : 2 ^ q * collatzStep^[t1] n < 3 ^ p * h := by omega
        have hmul1 : 2 ^ (p + q) * collatzStep^[t1] n < 3 ^ p * (collatzStep^[t0] n + 1) := by
          have hm := Nat.mul_lt_mul_of_pos_left hlt_x (Nat.pow_pos (by decide) : 0 < 2 ^ p)
          rw [pow_add]
          calc
            2 ^ p * 2 ^ q * collatzStep^[t1] n = 2 ^ p * (2 ^ q * collatzStep^[t1] n) := by ring
            _ < 2 ^ p * (3 ^ p * h) := hm
            _ = 3 ^ p * (2 ^ p * h) := by ring
            _ = 3 ^ p * (collatzStep^[t0] n + 1) := by rw [hh_eq]
        calc
          2 ^ (p + q) * n * (collatzStep^[t1] n + 1)
              = 2 ^ (p + q) * (n * (collatzStep^[t1] n + 1)) := by ring
          _ ≤ 2 ^ (p + q) * ((n + 1) * collatzStep^[t1] n) := Nat.mul_le_mul_left _ hnm
          _ = (n + 1) * (2 ^ (p + q) * collatzStep^[t1] n) := by ring
          _ < (n + 1) * (3 ^ p * (collatzStep^[t0] n + 1)) :=
              Nat.mul_lt_mul_of_pos_left hmul1 (by omega)
          _ = 3 ^ p * (n + 1) * (collatzStep^[t0] n + 1) := by ring
      -- Update cumulative invariants for (s + 1, K + p, L + (p + q)):
      have hlow1_lt : 3 ^ (K + p) * (n + 1) <
          2 ^ (L + (p + q)) * (collatzStep^[t1] n + 1) := by
        rw [pow_add, pow_add]
        calc
          3 ^ K * 3 ^ p * (n + 1) = 3 ^ p * (3 ^ K * (n + 1)) := by ring
          _ ≤ 3 ^ p * (2 ^ L * (collatzStep^[t0] n + 1)) := Nat.mul_le_mul_left _ hlow_le
          _ = 2 ^ L * (3 ^ p * (collatzStep^[t0] n + 1)) := by ring
          _ < 2 ^ L * (2 ^ (p + q) * (collatzStep^[t1] n + 1)) :=
              Nat.mul_lt_mul_of_pos_left hseg_low (Nat.pow_pos (by decide))
          _ = 2 ^ L * 2 ^ (p + q) * (collatzStep^[t1] n + 1) := by ring
      have hchain1 : 2 ^ (K + p) * (collatzStep^[t1] n + 1) ≤ 3 ^ (K + p) * (n + 1) := by
        rw [pow_add, pow_add]
        have hlt : 2 ^ K * 2 ^ p * (collatzStep^[t1] n + 1) < 3 ^ K * 3 ^ p * (n + 1) := by
          calc
            2 ^ K * 2 ^ p * (collatzStep^[t1] n + 1)
                = 2 ^ K * (2 ^ p * (collatzStep^[t1] n + 1)) := by ring
            _ < 2 ^ K * (3 ^ p * (collatzStep^[t0] n + 1)) :=
                Nat.mul_lt_mul_of_pos_left hseg_chain (Nat.pow_pos (by decide))
            _ = 3 ^ p * (2 ^ K * (collatzStep^[t0] n + 1)) := by ring
            _ ≤ 3 ^ p * (3 ^ K * (n + 1)) := Nat.mul_le_mul_left _ hchain
            _ = 3 ^ K * 3 ^ p * (n + 1) := by ring
        exact le_of_lt hlt
      have hup1_lt : 2 ^ (L + (p + q)) * n ^ (s + 1) * (collatzStep^[t1] n + 1) <
          3 ^ (K + p) * (n + 1) ^ (s + 1) * (n + 1) := by
        rw [pow_add 2 L (p + q), pow_add 3 K p, pow_succ, pow_succ]
        have hpos_ln : 0 < 2 ^ L * n ^ s := by positivity
        calc
          2 ^ L * 2 ^ (p + q) * (n ^ s * n) * (collatzStep^[t1] n + 1)
              = 2 ^ L * n ^ s * (2 ^ (p + q) * n * (collatzStep^[t1] n + 1)) := by ring
          _ < 2 ^ L * n ^ s * (3 ^ p * (n + 1) * (collatzStep^[t0] n + 1)) :=
              Nat.mul_lt_mul_of_pos_left hseg_up hpos_ln
          _ = 3 ^ p * (n + 1) * (2 ^ L * n ^ s * (collatzStep^[t0] n + 1)) := by ring
          _ ≤ 3 ^ p * (n + 1) * (3 ^ K * (n + 1) ^ s * (n + 1)) :=
              Nat.mul_le_mul_left _ hup_le
          _ = 3 ^ K * 3 ^ p * ((n + 1) ^ s * (n + 1)) * (n + 1) := by ring
      -- Exponential lower bound update:
      have h2Kp_le : 2 ^ (K + p) ≤ 3 ^ K * (n + 1) := by
        have h2p_le : 2 ^ p ≤ collatzStep^[t0] n + 1 := by
          rw [hh_eq]; exact Nat.le_mul_of_pos_right _ (by omega)
        rw [pow_add]
        exact le_trans (Nat.mul_le_mul_left _ h2p_le) hchain
      have hexp1 : 2 ^ (3 * 5 ^ s * (K + p)) ≤ (n + 1) ^ (8 ^ (s + 1) - 5 ^ (s + 1)) := by
        by_cases hs0 : s = 0
        · subst hs0
          obtain ⟨hK0, _, _⟩ := hz0 rfl
          subst hK0
          have h2p_le : 2 ^ p ≤ n + 1 := by simpa using h2Kp_le
          have hpow3 : (2 ^ p) ^ 3 ≤ (n + 1) ^ 3 := Nat.pow_le_pow_left h2p_le 3
          rw [← pow_mul] at hpow3
          simpa [mul_comm] using hpow3
        · have hs_pos : 1 ≤ s := by omega
          have hexp_s := hexp hs_pos
          have hpow := Nat.pow_le_pow_left h2Kp_le (3 * 5 ^ s)
          rw [← pow_mul, mul_pow, ← pow_mul] at hpow
          have h5s : 5 ^ s = 5 * 5 ^ (s - 1) := by
            conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ, mul_comm]
          have h35_le : 3 ^ (K * (3 * 5 ^ s)) ≤ (2 ^ (3 * 5 ^ (s - 1) * K)) ^ 8 := by
            have hbase : 3 ^ 5 ≤ 2 ^ 8 := by norm_num
            have hpow_b := Nat.pow_le_pow_left hbase (3 * 5 ^ (s - 1) * K)
            rw [← pow_mul, ← pow_mul] at hpow_b
            have he1 : 5 * (3 * 5 ^ (s - 1) * K) = K * (3 * 5 ^ s) := by
              rw [h5s]; ring
            have he2 : 8 * (3 * 5 ^ (s - 1) * K) = (3 * 5 ^ (s - 1) * K) * 8 := by ring
            rw [he1, he2, pow_mul 2] at hpow_b
            exact hpow_b
          have hpow8 := Nat.pow_le_pow_left hexp_s 8
          rw [← pow_mul (n + 1)] at hpow8
          have h5le8 : 5 ^ s ≤ 8 ^ s := Nat.pow_le_pow_left (by decide) s
          have hsub_id : (8 ^ s - 5 ^ s) * 8 + 3 * 5 ^ s = 8 ^ (s + 1) - 5 ^ (s + 1) := by
            have hmul8 : (8 ^ s - 5 ^ s) * 8 = 8 ^ (s + 1) - 8 * 5 ^ s := by
              rw [Nat.sub_mul, pow_succ, mul_comm (5 ^ s) 8]
            have h5_8 : 8 * 5 ^ s ≤ 8 ^ (s + 1) := by
              rw [pow_succ, mul_comm (8 ^ s) 8]
              exact Nat.mul_le_mul_left 8 h5le8
            have h5succ : 5 ^ (s + 1) = 5 * 5 ^ s := by rw [pow_succ, mul_comm]
            omega
          have hstep : 2 ^ ((K + p) * (3 * 5 ^ s)) ≤ (n + 1) ^ (8 ^ (s + 1) - 5 ^ (s + 1)) := by
            calc
              2 ^ ((K + p) * (3 * 5 ^ s))
                  ≤ 3 ^ (K * (3 * 5 ^ s)) * (n + 1) ^ (3 * 5 ^ s) := hpow
              _ ≤ (2 ^ (3 * 5 ^ (s - 1) * K)) ^ 8 * (n + 1) ^ (3 * 5 ^ s) :=
                  Nat.mul_le_mul_right _ h35_le
              _ ≤ (n + 1) ^ ((8 ^ s - 5 ^ s) * 8) * (n + 1) ^ (3 * 5 ^ s) :=
                  Nat.mul_le_mul_right _ hpow8
              _ = (n + 1) ^ ((8 ^ s - 5 ^ s) * 8 + 3 * 5 ^ s) := (pow_add _ _ _).symm
              _ = (n + 1) ^ (8 ^ (s + 1) - 5 ^ (s + 1)) := by rw [hsub_id]
          rwa [mul_comm] at hstep
      have hs1_le : s + 1 ≤ (L + (p + q)) - (K + p) := by
        have hKL_le : K ≤ L := by
          by_cases hs0 : s = 0
          · obtain ⟨hK0, hL0, _⟩ := hz0 hs0; omega
          · have hlt := hlow_lt (by omega)
            by_contra hgt
            have hLltK : L < K := by omega
            -- Wait: actually s ≤ L - K doesn't imply K ≤ L when s = 0, handled above!
            -- Wait: if s ≥ 1, then 1 ≤ s ≤ L - K already gives K < L!
            omega
        omega
      exact ih rem' hrem'_lt t1 (s + 1) (K + p) (L + (p + q)) (by omega) ht1_odd
        hs1_card hK1_card (by omega) hs1_le (fun h => by omega)
        (le_of_lt hlow1_lt) (fun _ => hlow1_lt) hchain1
        (le_of_lt hup1_lt) (fun _ => hup1_lt) (fun _ => by simpa using hexp1)

lemma m_cycle_master {n k : ℕ} (hn : 1 < n) (hk : 0 < k)
    (hcyc : collatzStep^[k] n = n) (hmin : ∀ i : ℕ, n ≤ collatzStep^[i] n) :
    let m := ((Finset.range k).filter (fun i => collatzStep^[i] n % 4 = 1)).card
    let o := ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card
    1 ≤ m ∧
    ∃ L : ℕ,
      o + L = k ∧
      m ≤ L - o ∧
      3 ^ o < 2 ^ L ∧
      2 ^ L * n ^ m < 3 ^ o * (n + 1) ^ m ∧
      2 ^ (3 * 5 ^ (m - 1) * o) ≤ (n + 1) ^ (8 ^ m - 5 ^ m) := by
  dsimp only
  have hodd0 : collatzStep^[0] n % 2 = 1 := by simpa using min_odd hn hmin
  obtain ⟨m', K', L', hm1, hm_eq, hK_eq, hKL, hm_le, h3lt2, hup, hexp⟩ :=
    m_cycle_walk hn hk hcyc hmin k 0 0 0 0 (by omega) hodd0
      (by simp) (by simp) rfl (by omega) (fun _ => ⟨rfl, rfl, rfl⟩)
      (by simp) (fun h => by omega) (by simp)
      (by simp) (fun h => by omega) (fun h => by omega)
  rw [← hm_eq, ← hK_eq]
  exact ⟨hm1, L', hKL, hm_le, h3lt2, hup, hexp⟩

lemma exp_log_bound_le6 {m o n : ℕ} (hm1 : 1 ≤ m) (hm6 : m ≤ 6)
    (hexp : 2 ^ (3 * 5 ^ (m - 1) * o) ≤ (n + 1) ^ (8 ^ m - 5 ^ m)) :
    (3125 : ℝ) * (o : ℝ) * Real.log 2 ≤ (82173 : ℝ) * Real.log ((n : ℝ) + 1) := by
  have hexpR : (2 : ℝ) ^ (3 * 5 ^ (m - 1) * o) ≤ ((n : ℝ) + 1) ^ (8 ^ m - 5 ^ m) := by
    exact_mod_cast hexp
  have hlog := Real.log_le_log (by positivity) hexpR
  simp only [Real.log_pow] at hlog
  push_cast at hlog
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn_nonneg : (0 : ℝ) ≤ Real.log ((n : ℝ) + 1) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hratio : (3125 : ℝ) * ((8 ^ m - 5 ^ m : ℕ) : ℝ) ≤
      (82173 : ℝ) * ((3 * 5 ^ (m - 1) : ℕ) : ℝ) := by
    interval_cases m <;> norm_num
  have h35_pos : (0 : ℝ) < ((3 * 5 ^ (m - 1) : ℕ) : ℝ) := by positivity
  have hmul1 : (3125 : ℝ) * (((3 * 5 ^ (m - 1) : ℕ) : ℝ) * (o : ℝ) * Real.log 2) ≤
      (3125 : ℝ) * (((8 ^ m - 5 ^ m : ℕ) : ℝ) * Real.log ((n : ℝ) + 1)) := by
    have hlog' : ((3 * 5 ^ (m - 1) : ℕ) : ℝ) * (o : ℝ) * Real.log 2 ≤
        ((8 ^ m - 5 ^ m : ℕ) : ℝ) * Real.log ((n : ℝ) + 1) := by
      simpa [mul_assoc] using hlog
    nlinarith
  have hmul2 : (3125 : ℝ) * (((8 ^ m - 5 ^ m : ℕ) : ℝ) * Real.log ((n : ℝ) + 1)) ≤
      ((3 * 5 ^ (m - 1) : ℕ) : ℝ) * ((82173 : ℝ) * Real.log ((n : ℝ) + 1)) := by
    nlinarith [mul_le_mul_of_nonneg_right hratio hlogn_nonneg]
  have hcomb : ((3 * 5 ^ (m - 1) : ℕ) : ℝ) * ((3125 : ℝ) * (o : ℝ) * Real.log 2) ≤
      ((3 * 5 ^ (m - 1) : ℕ) : ℝ) * ((82173 : ℝ) * Real.log ((n : ℝ) + 1)) := by
    linarith
  exact le_of_mul_le_mul_left hcomb h35_pos

lemma odd_lt_10500 {m o n : ℕ} (hm1 : 1 ≤ m) (hm6 : m ≤ 6)
    (hbound : n ≤ 2 ^ 100 * o ^ 21)
    (hexp : 2 ^ (3 * 5 ^ (m - 1) * o) ≤ (n + 1) ^ (8 ^ m - 5 ^ m)) :
    o < 10500 := by
  by_contra hge
  push Not at hge
  have ho_pos : 0 < o := by omega
  have hbase := exp_log_bound_le6 hm1 hm6 hexp
  have hn1_le : n + 1 ≤ 2 ^ 101 * o ^ 21 := by
    have h1 : 1 ≤ 2 ^ 100 * o ^ 21 := Nat.mul_pos (by positivity) (by positivity)
    have h2 : 2 ^ 101 = 2 * 2 ^ 100 := by norm_num
    rw [h2, mul_assoc]
    omega
  have hn1_leR : (n : ℝ) + 1 ≤ (2 : ℝ) ^ 101 * (o : ℝ) ^ 21 := by
    exact_mod_cast hn1_le
  have hlog_n1 : Real.log ((n : ℝ) + 1) ≤ 101 * Real.log 2 + 21 * Real.log (o : ℝ) := by
    have h := Real.log_le_log (by positivity) hn1_leR
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h
    exact h
  have hoR_pos : (0 : ℝ) < (o : ℝ) := by exact_mod_cast ho_pos
  have hlog_o : Real.log (o : ℝ) ≤ 14 * Real.log 2 + (o : ℝ) / 10000 - 1 := by
    have h10000 : Real.log (10000 : ℝ) ≤ 14 * Real.log 2 := by
      have h := Real.log_le_log (by norm_num) (by norm_num : (10000 : ℝ) ≤ (2 : ℝ) ^ 14)
      rwa [Real.log_pow] at h
    have hdiv := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (o : ℝ) / 10000)
    rw [Real.log_div (ne_of_gt hoR_pos) (by norm_num)] at hdiv
    linarith
  have hlog2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hoR_ge : (10500 : ℝ) ≤ (o : ℝ) := by exact_mod_cast hge
  nlinarith

theorem main : H1 → H2 → H3 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R3.H2 := by
  intro h1 h2 h3 n k hn hk hcyc hmin
  dsimp only
  intro hbound
  set o := ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card
  set m := ((Finset.range k).filter (fun i => collatzStep^[i] n % 4 = 1)).card
  by_cases hm7 : 7 ≤ m
  · exact h3 n k hn hk hcyc hmin hm7 hbound
  · have hm6 : m ≤ 6 := by omega
    obtain ⟨hm1, L, _, _, h3lt2, hup, hexp⟩ := m_cycle_master hn hk hcyc hmin
    have ho_lt : o < 10500 := odd_lt_10500 hm1 hm6 hbound hexp
    have ho_pos : 1 ≤ o := by
      by_contra ho0
      have hoz : o = 0 := by omega
      have h0 : (Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1) = ∅ :=
        Finset.card_eq_zero.mp hoz
      have hmem : 0 ∈ (Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, by simpa using min_odd hn hmin⟩
      rw [h0] at hmem
      exact Finset.notMem_empty 0 hmem
    have hgap := h1 o L ho_pos ho_lt h3lt2
    have hupR : (2 : ℝ) ^ L * (n : ℝ) ^ m < (3 : ℝ) ^ o * ((n : ℝ) + 1) ^ m := by
      exact_mod_cast hup
    have hnR_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_up := Real.log_lt_log (by positivity) hupR
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hlog_up
    have hlog_ratio : Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
      rw [← Real.log_div (by positivity) (ne_of_gt hnR_pos)]
      have hdiv : ((n : ℝ) + 1) / (n : ℝ) = 1 + 1 / (n : ℝ) := by field_simp
      rw [hdiv]
      linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / (n : ℝ))]
    have hmR_le : (m : ℝ) ≤ 6 := by exact_mod_cast hm6
    have hdiff_lt : (L : ℝ) * Real.log 2 - (o : ℝ) * Real.log 3 < 6 / (n : ℝ) := by
      have h1' : (L : ℝ) * Real.log 2 - (o : ℝ) * Real.log 3 <
          (m : ℝ) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) := by linarith
      have h2' : (m : ℝ) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) ≤ (m : ℝ) * (1 / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_ratio (Nat.cast_nonneg m)
      have h3' : (m : ℝ) * (1 / (n : ℝ)) ≤ 6 * (1 / (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hmR_le (by positivity)
      have h6eq : (6 : ℝ) * (1 / (n : ℝ)) = 6 / (n : ℝ) := by ring
      linarith
    have hnR_lt : (n : ℝ) < 18000 := by
      have hcomb : (1 : ℝ) / 3000 < 6 / (n : ℝ) := lt_of_le_of_lt hgap hdiff_lt
      have hcross := (div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 3000) hnR_pos).mp hcomb
      linarith
    have hn_lt : n < 18000 := by exact_mod_cast hnR_lt
    obtain ⟨i, hi⟩ := h2 n hn hn_lt
    have := hmin i
    omega

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R3_H2_R2
