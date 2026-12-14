-- Credit: @longvvy
import OMAReductions.R_oeis_a181553_R1_H2_R1

open Nat Finset OMA.S_oeis_a181553

private lemma big (d : ℕ) : 4*d+7 ≤ 7^(d+1) := by
  induction d with
  | zero => decide
  | succ d ih => rw [pow_succ]; omega

private lemma cv (t b : ℕ) (hb : 0 < b) (ht : t+t < 7^b) :
    (centralBinom t).factorization 7 =
      ∑ i ∈ Ico 1 b, if 7^i ≤ t % 7^i + t % 7^i then 1 else 0 := by
  have hl : Nat.log 7 (t+t) < b := by
    by_cases hz : t = 0
    · simpa [hz] using hb
    exact (Nat.log_lt_iff_lt_pow (by decide : 1 < 7) (by omega : t+t ≠ 0)).mpr ht
  rw [centralBinom, two_mul, factorization_choose' (by decide : Nat.Prime 7)
    hl, ← Finset.sum_filter]
  simp

private lemma vv (t b : ℕ) (ht : 0 < t) (h : t < 7^b) :
    t.factorization 7 = ∑ i ∈ Ico 1 b, if 7^i ∣ t then 1 else 0 := by
  rw [factorization_eq_card_pow_dvd_of_lt (by decide : Nat.Prime 7) ht h,
    ← Finset.sum_filter]
  simp

private lemma vm {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    (x*y).factorization 7 = x.factorization 7 + y.factorization 7 := by
  rw [Nat.factorization_mul hx.ne' hy.ne', Finsupp.add_apply]

-- The two odd linear factors can only contribute at two residues immediately
-- below the carry threshold. They never overlap with a carry or with each other.
private lemma residue (m L c : ℕ) (hL : 7 ≤ L) (hc : c = 1 ∨ c = 3)
    (hd : L ∣ 2*m+c) : 2*(m%L)+c = L := by
  have hr := Nat.mod_lt m (by omega : 0 < L)
  have hh : L ∣ 2*(m%L)+c := by
    have he := Nat.mod_add_div m L
    have he' : 2*m+c = (2*(m%L)+c) + L*(2*(m/L)) := by
      calc
        _ = 2*(m%L + L*(m/L))+c := by rw [he]
        _ = _ := by ring
    rw [he'] at hd
    exact (Nat.dvd_add_left (dvd_mul_right L _)).mp hd
  obtain ⟨t, ht⟩ := hh
  rcases t with _ | _ | t
  · simp at ht; omega
  · simpa using ht
  · have hu : L * (t + 2) = L*t + 2*L := by ring
    rw [hu] at ht
    by_cases hz : t = 0
    · subst t; simp at ht; omega
    · have : L ≤ L*t := Nat.le_mul_of_pos_right L (by omega)
      omega

set_option maxHeartbeats 1200000 in
private lemma bound (m j : ℕ) (hj : j ≤ m) :
    ((2*m+1)*(2*m+3)*centralBinom m).factorization 7 ≤
      (centralBinom j * centralBinom (2*j)).factorization 7 + (m-j) := by
  let b := 4*m+5
  have hb : 0 < b := by unfold b; omega
  have hlarge : 4*m+4 < 7^b := by
    have h := big (b-1)
    rw [Nat.sub_add_cancel hb] at h
    unfold b at *
    omega
  rw [vm (by positivity) (centralBinom_pos m), vm (by omega) (by omega),
    vm (centralBinom_pos j) (centralBinom_pos (2*j)),
    vv _ b (by omega) (by omega), vv _ b (by omega) (by omega),
    cv _ b hb (by omega), cv _ b hb (by omega), cv _ b hb (by omega)]
  have budget : (∑ i ∈ Ico 1 b, if i ≤ m-j then 1 else 0) ≤ m-j := by
    rw [← Finset.sum_filter, sum_const, smul_eq_mul, mul_one]
    exact le_trans (card_le_card (show (Ico 1 b).filter (fun i => i ≤ m-j) ⊆
      Icc 1 (m-j) from fun i hi => by
        simp only [mem_filter, mem_Ico, mem_Icc] at *
        omega)) (by simp)
  refine le_trans ?_ (Nat.add_le_add_left budget _)
  simp only [← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have hi1 := (mem_Ico.mp hi).1
  have hl : 7 ≤ 7^i := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 7) hi1)
  have ha := residue m (7^i) 1 hl (Or.inl rfl)
  have hc := residue m (7^i) 3 hl (Or.inr rfl)
  have hcarry : m-j < i → 7^i ≤ 2*(m%7^i)+3 →
      7^i ≤ j%7^i+j%7^i ∨ 7^i ≤ (2*j)%7^i+(2*j)%7^i := by
    intro hi' hm
    have hbig := (big (m-j)).trans (Nat.pow_le_pow_right (by decide : 0 < 7) hi')
    have hdiff : m%7^i ≤ j%7^i + (m-j) := by
      have h := Nat.mod_le (j%7^i + (m-j)) (7^i)
      rwa [Nat.mod_add_mod, Nat.add_sub_of_le hj] at h
    by_cases h : 7^i ≤ j%7^i+j%7^i
    · exact Or.inl h
    right
    rw [two_mul j, Nat.add_mod, Nat.mod_eq_of_lt (by omega : j%7^i+j%7^i < 7^i)]
    omega
  split_ifs <;> omega

theorem OMA.solution : OMA.R_oeis_a181553_R1_H2_R1.H2 := by
  rintro (_ | m) k hn h
  · omega
  have hp : Nat.Prime 7 := by decide
  change 7^k ∣ 2*(m+1)*(2*(m+1)+1)*centralBinom (m+1) at h
  rw [show 2*(m+1)*(2*(m+1)+1)*centralBinom (m+1) =
      2*(2*m+3)*((m+1)*centralBinom (m+1)) by ring, succ_mul_centralBinom_succ,
      show 2*(2*m+3)*(2*(2*m+1)*centralBinom m) =
        4*((2*m+1)*(2*m+3)*centralBinom m) by ring] at h
  have hh := (show Coprime (7^k) 4 from
    (by decide : Coprime 7 4).pow_left k).dvd_of_dvd_mul_left h
  have hm := centralBinom_pos m
  have hk := (hp.pow_dvd_iff_le_factorization (by positivity)).mp hh
  apply Finset.dvd_sum
  intro j hj
  have hjm : j ≤ m := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [Nat.add_sub_cancel]
  have hu := hk.trans (bound m j hjm)
  have hc := centralBinom_pos j
  have hd := centralBinom_pos (2*j)
  have ht : 7^k ∣ centralBinom j * centralBinom (2*j) * 7^(m-j) := by
    rw [hp.pow_dvd_iff_le_factorization (by positivity), vm (by positivity) (by positivity),
      Nat.factorization_pow_self hp]
    exact hu
  refine ht.trans (mul_dvd_mul ?_ ?_)
  · apply dvd_mul_of_dvd_right
    unfold c
    rw [show 4*j = 2*(2*j) by ring, mul_comm]
    exact dvd_rfl
  · rw [pow_mul]
    exact pow_dvd_pow_of_dvd (by decide : 7 ∣ 112^2) _
