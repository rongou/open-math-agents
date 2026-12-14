import OMAReductions.R_oeis_a145376_R2

open OMA.S_oeis_a145376

private def tri (k : ℕ) := k * (k + 1) / 2

private theorem double_tri (k : ℕ) : tri k * 2 = k * (k + 1) :=
  Nat.div_mul_cancel (Nat.two_dvd_mul_add_one k)

theorem OMA.solution : OMA.R_oeis_a145376_R2.H2 := by
  intro P q hP _ hq hd
  by_cases h : P ≤ 2*q+2
  · simp [Nat.sub_eq_zero_of_le h]
  have hx : 0 < q*P := Nat.mul_pos hq.pos hP.pos
  have hne : {t : ℕ | IsTriangular t ∧ q*P ≤ t}.Nonempty := by
    refine ⟨tri (q*P), ⟨q*P, rfl⟩, ?_⟩
    nlinarith [double_tri (q*P),
      Nat.mul_le_mul_left (q*P) (show 1 ≤ q*P by omega)]
  obtain ⟨⟨k,hk⟩,hle⟩ := Nat.sInf_mem hne
  change triCeil (q*P) = tri k at hk
  change q*P ≤ triCeil (q*P) at hle
  obtain ⟨j,hj⟩ := hd
  change triCeil (q*P) - q*P = tri j at hj
  have he : tri k = q*P + tri j := by omega
  have hjk : j < k := by
    by_contra! hn
    have hm := Nat.mul_le_mul hn (Nat.succ_le_succ hn)
    nlinarith [double_tri j, double_tri k]
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hjk.le
  have hf : a * (a+2*j+1) = 2*q*P := by
    nlinarith [double_tri (j+a), double_tri j]
  have ha : a < P := by
    by_contra! hn
    have hs := Nat.mul_lt_mul_of_pos_left (show 2*q < a+2*j+1 by omega) hP.pos
    nlinarith [Nat.mul_le_mul_right (a+2*j+1) hn]
  have hdiv : P ∣ a * (a+2*j+1) := hf ▸ dvd_mul_left _ _
  have hb : P ≤ a+2*j+1 := by
    rcases hP.dvd_mul.mp hdiv with ha' | hb'
    · exact False.elim ((not_le_of_gt ha) (Nat.le_of_dvd (by omega) ha'))
    · exact Nat.le_of_dvd (by omega) hb'
  have haq : a ≤ 2*q := by
    by_contra! hn
    nlinarith [Nat.mul_lt_mul_of_pos_right hn hP.pos, Nat.mul_le_mul_left a hb]
  cases j with
  | zero => omega
  | succ t =>
    have hprev : tri (t+a) < q*P := by
      by_contra! hn
      have hm : triCeil (q*P) ≤ tri (t+a) :=
        Nat.sInf_le (show tri (t+a) ∈ {v : ℕ | IsTriangular v ∧ q*P ≤ v} from
          ⟨⟨t+a,rfl⟩,hn⟩)
      nlinarith [double_tri (t+a), double_tri (t+1+a)]
    have hs : (2*t+1)^2 < 16*q+1 := by
      nlinarith [double_tri (t+a), double_tri (t+1+a), double_tri (t+1)]
    exact lt_of_le_of_lt (Nat.pow_le_pow_left (show P-(2*q+2) ≤ 2*t+1 by omega) 2) hs
