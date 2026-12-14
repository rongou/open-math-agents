import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R3

-- Reduction CollatzConjecture.collatz_conjecture.R1.H2.R3.H2.R1 of step CollatzConjecture.collatz_conjecture.R1.H2.R3.H2
-- Credit: @Dinomvicus

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R3_H2_R1

open CollatzConjecture

def H1 : Prop :=
  ∀ p q h : ℕ, 1 ≤ p → 1 ≤ q → 1 ≤ h → 2 < 2 ^ p * h →
    3 ^ p < 2 ^ (p + q) → (2 ^ (p + q) - 3 ^ p) * h ≠ 2 ^ q - 1

def H2 : Prop :=
  ∀ n k : ℕ, 1 < n → 0 < k → collatzStep^[k] n = n →
    (∀ i : ℕ, n ≤ collatzStep^[i] n) →
    let o := ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card
    let m := ((Finset.range k).filter (fun i => collatzStep^[i] n % 4 = 1)).card
    2 ≤ m → n ≤ 2 ^ 100 * o ^ 21 → False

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
      collatzStep^[t0 + 2 * r] n % 2 = 1 ∧
      (∀ j < r, collatzStep^[t0 + 2 * j + 1] n % 2 = 0) ∧
      (0 < r → collatzStep^[t0] n < collatzStep^[t0 + 2 * r] n) ∧
      2 ^ r * (collatzStep^[t0 + 2 * r] n + 1) = 3 ^ r * (collatzStep^[t0] n + 1) := by
  intro r
  induction r with
  | zero =>
    intro _
    exact ⟨by simpa using hodd0, fun j hj => by omega, fun h => by omega, by simp⟩
  | succ r ih =>
    intro hne
    have hne_lt : ∀ j < r, collatzStep^[t0 + 2 * j] n % 4 ≠ 1 := fun j hj =>
      hne j (Nat.lt_succ_of_lt hj)
    obtain ⟨hodd_r, hev_r, hlt_r, heq_r⟩ := ih hne_lt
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
    · rw [h_step2]; exact hs2
    · intro j hj
      by_cases hjr : j < r
      · exact hev_r j hjr
      · have : j = r := by omega
        subst this
        rw [h_step1]; exact hs1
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

lemma peak_exists {n k : ℕ} (hn : 1 < n) (hk : 0 < k)
    (hcyc : collatzStep^[k] n = n) (hmin : ∀ i : ℕ, n ≤ collatzStep^[i] n) :
    ∃ r : ℕ, collatzStep^[2 * r] n % 4 = 1 := by
  by_contra hno
  push Not at hno
  have hodd0 : collatzStep^[0] n % 2 = 1 := by simpa using min_odd hn hmin
  have hch := ascent_chain 0 hodd0 k (fun j _ => by simpa using hno j)
  have hlt : n < collatzStep^[2 * k] n := by simpa using hch.2.2.1 hk
  have hper : collatzStep^[2 * k] n = n := by
    rw [two_mul, Function.iterate_add_apply, hcyc, hcyc]
  omega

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

lemma one_peak_steiner {n k : ℕ} (hn : 1 < n) (hk : 0 < k)
    (hcyc : collatzStep^[k] n = n)
    (hmin : ∀ i : ℕ, n ≤ collatzStep^[i] n)
    (hm1 : ((Finset.range k).filter (fun i => collatzStep^[i] n % 4 = 1)).card ≤ 1) :
    ∃ p q h : ℕ, 1 ≤ p ∧ 1 ≤ q ∧ 1 ≤ h ∧ 2 < 2 ^ p * h ∧
      3 ^ p < 2 ^ (p + q) ∧ (2 ^ (p + q) - 3 ^ p) * h = 2 ^ q - 1 := by
  classical
  have hodd0 : n % 2 = 1 := min_odd hn hmin
  have hodd0' : collatzStep^[0] n % 2 = 1 := by simpa using hodd0
  have hex := peak_exists hn hk hcyc hmin
  set r := Nat.find hex
  have hr_peak : collatzStep^[2 * r] n % 4 = 1 := Nat.find_spec hex
  have hr_lt : ∀ j < r, collatzStep^[2 * j] n % 4 ≠ 1 := fun j hj => Nat.find_min hex hj
  have hch := ascent_chain 0 hodd0' r (fun j hj => by simpa using hr_lt j hj)
  have hev_r : ∀ j < r, collatzStep^[2 * j + 1] n % 2 = 0 := by simpa using hch.2.1
  have heq_r : 2 ^ r * (collatzStep^[2 * r] n + 1) = 3 ^ r * (n + 1) := by simpa using hch.2.2.2
  have h2r_lt : 2 * r < k := by
    by_contra hge
    rcases Nat.mod_two_eq_zero_or_one k with hpar | hpar
    · set q0 := k / 2
      have hq0_pos : 0 < q0 := by omega
      have hq0_ch := ascent_chain 0 hodd0' q0 (fun j hj => by simpa using hr_lt j (by omega))
      have hlt : n < collatzStep^[2 * q0] n := by simpa using hq0_ch.2.2.1 hq0_pos
      have hk_eq : 2 * q0 = k := by omega
      rw [hk_eq, hcyc] at hlt
      omega
    · set q0 := k / 2
      have hq0_lt : q0 < r := by omega
      have hk_eq : 2 * q0 + 1 = k := by omega
      have hevk := hev_r q0 hq0_lt
      rw [hk_eq, hcyc] at hevk
      omega
  set p := r + 1
  have hp_pos : 1 ≤ p := by omega
  have hx1 : collatzStep^[2 * r + 1] n = 3 * collatzStep^[2 * r] n + 1 := by
    rw [Function.iterate_succ_apply', step_odd (by omega : collatzStep^[2 * r] n % 2 = 1)]
  have hx1_ev : collatzStep^[2 * r + 1] n % 2 = 0 := by rw [hx1]; omega
  have hx2p : collatzStep^[2 * p] n = (3 * collatzStep^[2 * r] n + 1) / 2 := by
    have : 2 * p = (2 * r + 1) + 1 := by omega
    rw [this, Function.iterate_succ_apply', step_even hx1_ev, hx1]
  have hx2p_ev : collatzStep^[2 * p] n % 2 = 0 := by rw [hx2p]; omega
  have hx2p_rel : 2 * (collatzStep^[2 * p] n + 1) = 3 * (collatzStep^[2 * r] n + 1) := by
    rw [hx2p]; omega
  have heq_p : 2 ^ p * (collatzStep^[2 * p] n + 1) = 3 ^ p * (n + 1) := by
    show 2 ^ (r + 1) * (collatzStep^[2 * p] n + 1) = 3 ^ (r + 1) * (n + 1)
    rw [pow_succ, pow_succ]
    calc
      2 ^ r * 2 * (collatzStep^[2 * p] n + 1) = 2 ^ r * (2 * (collatzStep^[2 * p] n + 1)) := by ring
      _ = 2 ^ r * (3 * (collatzStep^[2 * r] n + 1)) := by rw [hx2p_rel]
      _ = 3 * (2 ^ r * (collatzStep^[2 * r] n + 1)) := by ring
      _ = 3 * (3 ^ r * (n + 1)) := by rw [heq_r]
      _ = 3 ^ r * 3 * (n + 1) := by ring
  have h2p_lt : 2 * p < k := by
    have hne1 : 2 * r + 1 ≠ k := by
      intro h; rw [h, hcyc] at hx1_ev; omega
    have hne2 : 2 * p ≠ k := by
      intro h; rw [h, hcyc] at hx2p_ev; omega
    omega
  have hex_odd : ∃ s : ℕ, collatzStep^[2 * p + s] n % 2 = 1 :=
    ⟨k - 2 * p, by rw [Nat.add_sub_cancel' (by omega), hcyc]; exact hodd0⟩
  set q := Nat.find hex_odd
  have hq_odd : collatzStep^[2 * p + q] n % 2 = 1 := Nat.find_spec hex_odd
  have hq_ev : ∀ s < q, collatzStep^[2 * p + s] n % 2 = 0 := fun s hs => by
    have := Nat.find_min hex_odd hs
    omega
  have hq_pos : 1 ≤ q := by
    by_contra hq0
    have hqz : q = 0 := by omega
    rw [hqz, Nat.add_zero] at hq_odd
    omega
  have hq_le : 2 * p + q ≤ k := by
    have hle : q ≤ k - 2 * p :=
      Nat.find_min' hex_odd (by rw [Nat.add_sub_cancel' (by omega), hcyc]; exact hodd0)
    omega
  have hdesc : collatzStep^[2 * p] n = 2 ^ q * collatzStep^[2 * p + q] n :=
    descent_chain (2 * p) q hq_ev
  have huniq : ∀ i < k, collatzStep^[i] n % 4 = 1 → i = 2 * r := by
    intro i hi hmod
    by_contra hne
    set S := (Finset.range k).filter (fun i => collatzStep^[i] n % 4 = 1)
    have hsub : ({2 * r, i} : Finset ℕ) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h2r_lt, hr_peak⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hmod⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair (Ne.symm hne)] at hcard
    omega
  have h2pq_eq : 2 * p + q = k := by
    by_contra hne
    set t0 := 2 * p + q
    have ht0_lt : t0 < k := by omega
    have hno_peak : ∀ j : ℕ, t0 + 2 * j < k → collatzStep^[t0 + 2 * j] n % 4 ≠ 1 := by
      intro j hj h1
      have := huniq (t0 + 2 * j) hj h1
      omega
    rcases Nat.mod_two_eq_zero_or_one (k - t0) with hpar | hpar
    · set d := (k - t0) / 2
      have hd_pos : 0 < d := by omega
      have hch_d := ascent_chain t0 hq_odd d (fun j hj => hno_peak j (by omega))
      have hlt : collatzStep^[t0] n < collatzStep^[t0 + 2 * d] n := hch_d.2.2.1 hd_pos
      have hk_eq : t0 + 2 * d = k := by omega
      rw [hk_eq, hcyc] at hlt
      have hle_min := hmin t0
      omega
    · set d := (k - t0) / 2
      have hch_d := ascent_chain t0 hq_odd (d + 1) (fun j hj => hno_peak j (by omega))
      have hev_k := hch_d.2.1 d (Nat.lt_succ_self d)
      have hk_eq : t0 + 2 * d + 1 = k := by omega
      rw [hk_eq, hcyc] at hev_k
      omega
  have hx2pq : collatzStep^[2 * p + q] n = n := by rw [h2pq_eq, hcyc]
  rw [hx2pq] at hdesc
  have hcop : Nat.Coprime (2 ^ p) (3 ^ p) := (by decide : Nat.Coprime 2 3).pow p p
  have hdvd : 2 ^ p ∣ n + 1 :=
    hcop.dvd_of_dvd_mul_left ⟨collatzStep^[2 * p] n + 1, by linarith [heq_p]⟩
  obtain ⟨h, hh⟩ := hdvd
  have hh_pos : 1 ≤ h := by
    by_contra hz
    have h0 : h = 0 := by omega
    rw [h0, Nat.mul_zero] at hh
    omega
  have h2ph : 2 < 2 ^ p * h := by omega
  have hpow2p_pos : 0 < 2 ^ p := Nat.pow_pos (by decide)
  have hx2p_eq : collatzStep^[2 * p] n + 1 = 3 ^ p * h := by
    have hmul : 2 ^ p * (collatzStep^[2 * p] n + 1) = 2 ^ p * (3 ^ p * h) := by
      calc
        2 ^ p * (collatzStep^[2 * p] n + 1) = 3 ^ p * (n + 1) := heq_p
        _ = 3 ^ p * (2 ^ p * h) := by rw [hh]
        _ = 2 ^ p * (3 ^ p * h) := by ring
    exact Nat.eq_of_mul_eq_mul_left hpow2p_pos hmul
  have hpow_add : 2 ^ (p + q) * h = 2 ^ q * (2 ^ p * h) := by
    rw [pow_add]; ring
  have hmain_eq : 3 ^ p * h + 2 ^ q = 2 ^ (p + q) * h + 1 := by
    calc
      3 ^ p * h + 2 ^ q = (collatzStep^[2 * p] n + 1) + 2 ^ q := by rw [hx2p_eq]
      _ = (2 ^ q * n + 1) + 2 ^ q := by rw [hdesc]
      _ = 2 ^ q * (n + 1) + 1 := by ring
      _ = 2 ^ q * (2 ^ p * h) + 1 := by rw [hh]
      _ = 2 ^ (p + q) * h + 1 := by rw [← hpow_add]
  have h2q_ge : 2 ≤ 2 ^ q := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) hq_pos
  have h3lt2_mul : 3 ^ p * h < 2 ^ (p + q) * h := by omega
  have h3lt2 : 3 ^ p < 2 ^ (p + q) := Nat.lt_of_mul_lt_mul_right h3lt2_mul
  refine ⟨p, q, h, hp_pos, hq_pos, hh_pos, h2ph, h3lt2, ?_⟩
  rw [Nat.sub_mul]
  omega

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R3.H2 := by
  intro h1 h2 n k hn hk hcyc hmin
  dsimp only
  intro hbound
  by_cases hm : ((Finset.range k).filter (fun i => collatzStep^[i] n % 4 = 1)).card ≤ 1
  · obtain ⟨p, q, h, hp, hq, hh, h2ph, h3lt2, heq⟩ :=
      one_peak_steiner hn hk hcyc hmin hm
    exact h1 p q h hp hq hh h2ph h3lt2 heq
  · exact h2 n k hn hk hcyc hmin (by omega) hbound

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R3_H2_R1
