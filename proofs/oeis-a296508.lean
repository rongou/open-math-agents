import OMAStatements.S_oeis_a296508
import Mathlib

namespace OMA.Aux213
open OMA.S_oeis_a296508

/-- signed contribution of label j -/
def c (n j : ℕ) : ℤ := if retained n j then (if j % 2 = 1 then 1 else -1) else 0

/-- signed count of labels up to k -/
def S (n k : ℕ) : ℤ := ∑ j ∈ Finset.Icc 1 k, c n j

/-! ## P1: legs and side -/

theorem tri_two (j : ℕ) : 2 * tri j = j * (j+1) := by
  have h : 2 ∣ j * (j+1) := (Nat.even_mul_succ_self j).two_dvd
  unfold tri
  omega

theorem tri_succ (j : ℕ) : tri (j+1) = tri j + (j+1) := by
  have h1 := tri_two j
  have h2 := tri_two (j+1)
  nlinarith

theorem tri_mono (i k : ℕ) (h : i ≤ k) : tri i ≤ tri k := by
  unfold tri
  exact Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

theorem le_tri (j : ℕ) : j ≤ tri j := by
  have h := tri_two j
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · omega
  · nlinarith

theorem legs_spec (n : ℕ) (hn : 1 ≤ n) :
    1 ≤ legs n ∧ tri (legs n) ≤ n ∧ n < tri (legs n + 1) ∧ legs n ≤ n := by
  have hP1 : tri 1 ≤ n := by simp [tri]; omega
  refine ⟨Nat.le_findGreatest hn hP1, Nat.findGreatest_spec (P := fun j => tri j ≤ n) hn hP1, ?_, Nat.findGreatest_le n⟩
  by_cases hk : legs n + 1 ≤ n
  · have := Nat.findGreatest_is_greatest (P := fun j => tri j ≤ n) (Nat.lt_succ_self _) hk
    have h' : ¬ tri (legs n + 1) ≤ n := this
    omega
  · have hl : legs n = n := le_antisymm (Nat.findGreatest_le n) (by omega)
    rw [hl]
    have := le_tri (n+1)
    omega

theorem side_pos (n j : ℕ) (hn : 1 ≤ n) (h1 : 1 ≤ j) (h2 : j ≤ legs n) : 1 ≤ side n j := by
  have := (legs_spec n hn).2.1
  have ht : tri j ≤ n := le_trans (tri_mono _ _ h2) this
  unfold side
  rw [if_pos ht]
  exact Nat.le_add_right 1 _

theorem side_zero (n j : ℕ) (hn : 1 ≤ n) (h : legs n < j) : side n j = 0 := by
  have := (legs_spec n hn).2.2.1
  have ht : ¬ tri j ≤ n := by
    have := tri_mono (legs n + 1) j h
    omega
  unfold side
  rw [if_neg ht]

theorem side_succ_lt' (n j : ℕ) (h1 : 1 ≤ j) (ht : tri (j+1) ≤ n) :
    side n (j+1) < side n j := by
  have hs := tri_succ j
  have ht' : tri j ≤ n := by omega
  unfold side
  rw [if_pos ht, if_pos ht']
  set a := n - tri (j+1) with ha
  have hb : n - tri j = a + j + 1 := by omega
  rw [hb]
  have e1 : a / (j+1) ≤ a / j := Nat.div_le_div_left (by omega) (by omega)
  have e2 : (a + j) / j = a / j + 1 := Nat.add_div_right a (by omega)
  have e3 : (a + j) / j ≤ (a + j + 1) / j := Nat.div_le_div_right (by omega)
  omega

theorem side_succ_le (n j : ℕ) (h1 : 1 ≤ j) : side n (j+1) ≤ side n j := by
  by_cases ht : tri (j+1) ≤ n
  · exact (side_succ_lt' n j h1 ht).le
  · have : side n (j+1) = 0 := by unfold side; rw [if_neg ht]
    omega

theorem side_succ_lt (n j : ℕ) (hn : 1 ≤ n) (h1 : 1 ≤ j) (h2 : j ≤ legs n) :
    side n (j+1) < side n j := by
  by_cases ht : tri (j+1) ≤ n
  · exact side_succ_lt' n j h1 ht
  · have : side n (j+1) = 0 := by unfold side; rw [if_neg ht]
    have := side_pos n j hn h1 h2
    omega

theorem side_le_of_le (n i k : ℕ) (hn : 1 ≤ n) (h1 : 1 ≤ i) (hik : i ≤ k) :
    side n k ≤ side n i := by
  induction k, hik using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact le_trans (side_succ_le n k (by omega)) ih

/-- strict antitone on [1, legs+1] -/
theorem side_lt_of_lt (n i k : ℕ) (hn : 1 ≤ n) (h1 : 1 ≤ i) (hik : i < k) (hi : i ≤ legs n) :
    side n k < side n i := by
  have a := side_le_of_le n (i+1) k hn (by omega) hik
  have b := side_succ_lt n i hn h1 hi
  omega

theorem retained_le_legs (n j : ℕ) (hn : 1 ≤ n) (h1 : 1 ≤ j) (h : retained n j) : j ≤ legs n := by
  have ht : tri j ≤ n := h.1
  have hj : j ≤ n := le_trans (le_tri j) ht
  exact Nat.le_findGreatest hj ht

/-! ## P2: width formula -/

theorem side_diff (n j : ℕ) (hn : 1 ≤ n) (hj : 1 ≤ j) :
    side n j = side (n-1) j + (if retained n j then 1 else 0) := by
  unfold side retained
  by_cases h1 : j*(j+1)/2 ≤ n - 1
  · have h2 : j*(j+1)/2 ≤ n := by omega
    rw [if_pos h2, if_pos h1]
    have e : n - j*(j+1)/2 = (n - 1 - j*(j+1)/2) + 1 := by omega
    rw [e, Nat.succ_div]
    by_cases hd : j ∣ n - 1 - j * (j + 1) / 2 + 1
    · rw [if_pos hd, if_pos ⟨h2, hd⟩]; omega
    · rw [if_neg hd, if_neg (fun h => hd h.2)]; omega
  · by_cases h2 : j*(j+1)/2 ≤ n
    · have h3 : j*(j+1)/2 = n := by omega
      rw [if_pos h2, if_neg h1, if_pos ⟨h2, by rw [h3, Nat.sub_self]; exact dvd_zero j⟩, h3,
        Nat.sub_self, Nat.zero_div]
    · rw [if_neg h2, if_neg h1, if_neg (fun h => h2 h.1)]

def R (n q j : ℕ) : ℤ := ((side n j - q : ℕ) : ℤ) - ((side (n-1) j - q : ℕ) : ℤ)

theorem R_eq (n j q : ℕ) (hn : 1 ≤ n) (hj : 1 ≤ j) :
    R n q j = if retained n j ∧ q < side n j then 1 else 0 := by
  have h := side_diff n j hn hj
  unfold R
  by_cases hr : retained n j
  · rw [if_pos hr] at h
    by_cases hq : q < side n j
    · rw [if_pos ⟨hr, hq⟩]; omega
    · rw [if_neg (fun h' => hq h'.2)]; omega
  · rw [if_neg hr] at h
    rw [Nat.add_zero] at h
    rw [if_neg (fun h' => hr h'.1), h]; simp

theorem alt_sum (r : ℕ → ℤ) (N : ℕ) :
    (∑ i ∈ Finset.range N, if i % 2 = 0 then r (i+1) - r (i+2) else 0) =
      (∑ j ∈ Finset.Icc 1 N, if j % 2 = 1 then r j else - r j) +
        (if N % 2 = 1 then - r (N+1) else 0) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega),
      show N + 1 + 1 = N + 2 from rfl]
    split_ifs <;> omega

theorem width_eq (n q : ℕ) (hn : 1 ≤ n) :
    width n q = ∑ j ∈ Finset.Icc 1 (legs n), if q < side n j then c n j else 0 := by
  have hl := legs_spec n hn
  have key : width n q =
      ∑ i ∈ Finset.range n, if i % 2 = 0 then R n q (i+1) - R n q (i+2) else 0 := by
    unfold width pathX R
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> ring
  rw [key, alt_sum]
  have hz : ∀ j, 1 ≤ j → legs n < j → R n q j = 0 := by
    intro j hj hjl
    rw [R_eq n j q hn hj, if_neg]
    rintro ⟨hr, _⟩
    exact absurd (retained_le_legs n j hn hj hr) (by omega)
  rw [hz (n+1) (by omega) (by omega)]
  simp only [neg_zero, ite_self, add_zero]
  rw [← Finset.sum_subset (Finset.Icc_subset_Icc le_rfl hl.2.2.2) ?h0]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [R_eq n j q hn hj.1]
    unfold c
    split_ifs <;> simp_all
  · intro j hj hj'
    rw [Finset.mem_Icc] at hj hj'
    rw [hz j hj.1 (by omega)]
    simp

theorem width_band (n k z : ℕ) (hn : 1 ≤ n) (hk : k ≤ legs n) (h1 : side n (k+1) ≤ z)
    (h2 : k = 0 ∨ z < side n k) : width n z = S n k := by
  rw [width_eq n z hn]
  unfold S
  have hc : ∀ j ∈ Finset.Icc 1 (legs n),
      (if z < side n j then c n j else 0) = if j ≤ k then c n j else 0 := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    by_cases hjk : j ≤ k
    · have : z < side n j := by
        rcases h2 with h2 | h2
        · omega
        · exact lt_of_lt_of_le h2 (side_le_of_le n j k hn hj.1 hjk)
      rw [if_pos this, if_pos hjk]
    · have : ¬ z < side n j := by
        have := side_le_of_le n (k+1) j hn (by omega) (by omega)
        omega
      rw [if_neg this, if_neg hjk]
  rw [Finset.sum_congr rfl hc, ← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_Icc]
  omega

/-! ## P3: the stack -/

theorem mem_openLabels_step (n m x : ℕ) (h : x ∈ openLabels n (m+1)) :
    x = m+1 ∨ x ∈ openLabels n m := by
  simp only [openLabels] at h
  split_ifs at h with h1 h2
  · rcases List.mem_cons.1 h with h | h
    · exact Or.inl h
    · exact Or.inr h
  · exact Or.inr (List.mem_of_mem_tail h)
  · exact Or.inr h

theorem mem_openLabels_props (n m x : ℕ) (h : x ∈ openLabels n m) :
    1 ≤ x ∧ x ≤ m ∧ x % 2 = 1 ∧ retained n x := by
  induction m with
  | zero => simp [openLabels] at h
  | succ m ih =>
    simp only [openLabels] at h
    split_ifs at h with h1 h2
    · rcases List.mem_cons.1 h with rfl | h
      · exact ⟨by omega, le_rfl, by omega, h1⟩
      · obtain ⟨a, b, c, d⟩ := ih h
        exact ⟨a, by omega, c, d⟩
    · obtain ⟨a, b, c, d⟩ := ih (List.mem_of_mem_tail h)
      exact ⟨a, by omega, c, d⟩
    · obtain ⟨a, b, c, d⟩ := ih h
      exact ⟨a, by omega, c, d⟩

theorem mem_openLabels_down (n m k x : ℕ) (h : x ∈ openLabels n m) (hxk : x ≤ k) (hkm : k ≤ m) :
    x ∈ openLabels n k := by
  induction m with
  | zero =>
    have : k = 0 := by omega
    subst this; exact h
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hkm with rfl | hlt
    · exact h
    · rcases mem_openLabels_step n m x h with h' | h'
      · omega
      · exact ih h' (by omega)

theorem openLabels_pairwise (n m : ℕ) : (openLabels n m).Pairwise (· > ·) := by
  induction m with
  | zero => simp [openLabels]
  | succ m ih =>
    simp only [openLabels]
    split_ifs with h1 h2
    · refine List.pairwise_cons.2 ⟨?_, ih⟩
      intro a ha
      have := (mem_openLabels_props n m a ha).2.1
      omega
    · exact ih.tail
    · exact ih

theorem S_zero (n : ℕ) : S n 0 = 0 := by
  simp [S]

theorem S_succ (n k : ℕ) : S n (k+1) = S n k + c n (k+1) := by
  unfold S
  rw [Finset.sum_Icc_succ_top (by omega)]

theorem c_split (n j : ℕ) : c n j =
    (if (retained n j ∧ j % 2 = 1) then (1:ℤ) else 0) -
      (if (retained n j ∧ j % 2 = 0) then (1:ℤ) else 0) := by
  by_cases hr : retained n j <;> by_cases hp : j % 2 = 1
  · have : ¬ j % 2 = 0 := by omega
    simp [c, hr, hp]
  · have : j % 2 = 0 := by omega
    unfold c
    rw [if_pos hr, if_neg hp, if_neg (fun h => hp h.2), if_pos ⟨hr, this⟩]
    norm_num
  · simp [c, hr]
  · simp [c, hr]

theorem S_eq_card (n k : ℕ) : S n k =
    (((Finset.Icc 1 k).filter (fun j => retained n j ∧ j % 2 = 1)).card : ℤ) -
    (((Finset.Icc 1 k).filter (fun j => retained n j ∧ j % 2 = 0)).card : ℤ) := by
  unfold S
  simp only [c_split, Finset.sum_sub_distrib, Finset.sum_boole]

theorem evenRet_facts (n i : ℕ) (h1 : 1 ≤ i) (he : i % 2 = 0) (hr : retained n i) :
    i = 2 * (2 ^ (n.factorization 2) * ((i/2) / 2 ^ (n.factorization 2))) ∧
    ((i/2) / 2 ^ (n.factorization 2)) % 2 = 1 ∧
    1 ≤ (i/2) / 2 ^ (n.factorization 2) ∧ (i/2) / 2 ^ (n.factorization 2) < i ∧
    retained n ((i/2) / 2 ^ (n.factorization 2)) := by
  obtain ⟨m, rfl⟩ : ∃ m, i = 2 * m := ⟨i/2, by omega⟩
  have hm0 : m ≠ 0 := by omega
  have hdiv : 2 * m / 2 = m := by omega
  rw [hdiv]
  obtain ⟨hle, hdv⟩ := hr
  have htri : 2 * m * (2 * m + 1) / 2 = m * (2 * m + 1) := by
    rw [show 2 * m * (2 * m + 1) = 2 * (m * (2 * m + 1)) by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  rw [htri] at hle hdv
  obtain ⟨s, hs⟩ := hdv
  have hn : n = 2 * m * s + m * (2 * m + 1) := by
    rw [← hs]; exact (Nat.sub_add_cancel hle).symm
  have hnq : n = m * (2 * m + 1 + 2 * s) := by rw [hn]; ring
  have hq0 : (2 * m + 1 + 2 * s) ≠ 0 := by omega
  have hfac : n.factorization 2 = m.factorization 2 := by
    rw [hnq, Nat.factorization_mul hm0 hq0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (n := 2*m+1+2*s) (p := 2) (by omega), add_zero]
  rw [hfac]
  set o := m / 2 ^ (m.factorization 2) with ho
  have hmo : 2 ^ (m.factorization 2) * o = m := Nat.ordProj_mul_ordCompl_eq_self m 2
  have hodd : Odd o := Nat.coprime_two_left.1 (Nat.coprime_ordCompl Nat.prime_two hm0)
  have ho2 : o % 2 = 1 := Nat.odd_iff.1 hodd
  have hodvm : o ∣ m := Nat.ordCompl_dvd m 2
  have hopos : 1 ≤ o := by
    rcases Nat.eq_zero_or_pos o with h | h
    · rw [h, mul_zero] at hmo; omega
    · exact h
  have hole : o ≤ m := Nat.le_of_dvd (by omega) hodvm
  refine ⟨by rw [hmo], ho2, hopos, by omega, ?_⟩
  have hon : o ∣ n := by rw [hnq]; exact Dvd.dvd.mul_right hodvm _
  obtain ⟨r, hr⟩ : ∃ r, o = 2 * r + 1 := ⟨o / 2, by omega⟩
  have htrio : o * (o + 1) / 2 = o * (r + 1) := by
    rw [show o * (o + 1) = 2 * (o * (r + 1)) by rw [hr]; ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [htrio]
    calc o * (r + 1) ≤ m * (2 * m + 1) := Nat.mul_le_mul hole (by omega)
      _ ≤ n := hle
  · rw [htrio]
    exact Nat.dvd_sub hon (Dvd.intro _ rfl)

/-- before every even retained label the signed count is positive -/
theorem S_pos_before_pop (n e : ℕ) (hn : 1 ≤ n) (h1 : 1 ≤ e) (he : e % 2 = 0)
    (hr : retained n e) : 1 ≤ S n (e-1) := by
  rw [S_eq_card]
  set O := (Finset.Icc 1 (e-1)).filter (fun j => retained n j ∧ j % 2 = 1)
  set E := (Finset.Icc 1 e).filter (fun j => retained n j ∧ j % 2 = 0)
  set E' := (Finset.Icc 1 (e-1)).filter (fun j => retained n j ∧ j % 2 = 0)
  have hEO : E.card ≤ O.card := by
    apply Finset.card_le_card_of_injOn (fun i => (i/2) / 2 ^ (n.factorization 2))
    · intro i hi
      simp only [E, Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hi
      obtain ⟨_, h2, h3, h4, h5⟩ := evenRet_facts n i hi.1.1 hi.2.2 hi.2.1
      simp only [O, Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq]
      exact ⟨⟨h3, by omega⟩, h5, h2⟩
    · intro i hi i' hi' hii
      simp only [E, Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hi hi'
      have A := (evenRet_facts n i hi.1.1 hi.2.2 hi.2.1).1
      have B := (evenRet_facts n i' hi'.1.1 hi'.2.2 hi'.2.1).1
      simp only at hii
      rw [A, B, hii]
  have hEE : E'.card < E.card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨e, ?_, ?_⟩
      · simp only [E, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨h1, le_rfl⟩, hr, he⟩
      · simp only [E', Finset.mem_filter, Finset.mem_Icc]
        omega
    · intro x hx
      simp only [E, E', Finset.mem_filter, Finset.mem_Icc] at hx ⊢
      exact ⟨⟨hx.1.1, by omega⟩, hx.2⟩
  omega

theorem len_eq_S (n k : ℕ) (hn : 1 ≤ n) : ((openLabels n k).length : ℤ) = S n k := by
  induction k with
  | zero => simp [openLabels, S_zero]
  | succ k ih =>
    rw [S_succ]
    simp only [openLabels]
    split_ifs with h1 h2
    · have : (k+1) % 2 = 1 := by omega
      simp [c, h1, this, ih]
    · have h3 : (k+1) % 2 = 0 := by omega
      have hpos := S_pos_before_pop n (k+1) hn (by omega) h3 h1
      simp only [Nat.add_sub_cancel] at hpos
      have hc : c n (k+1) = -1 := by simp [c, h1, show ¬ (k+1) % 2 = 1 by omega]
      rw [List.length_tail, hc]
      have hl : 1 ≤ (openLabels n k).length := by omega
      push_cast [hl]
      omega
    · simp [c, h1, ih]

theorem openLabels_self (n j : ℕ) (hj : j ∈ labels n) :
    openLabels n j = j :: openLabels n (j-1) := by
  simp only [labels, Finset.mem_filter, Finset.mem_Icc] at hj
  obtain ⟨⟨h1, _⟩, hodd, hr⟩ := hj
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j-1, by omega⟩
  simp only [openLabels, Nat.add_sub_cancel]
  rw [if_pos hr, if_pos (by omega)]

theorem self_mem_openLabels (n j : ℕ) (hj : j ∈ labels n) : j ∈ openLabels n j := by
  rw [openLabels_self n j hj]; exact List.mem_cons_self

/-- while j is on the stack, the stack at time j is a suffix -/
theorem suffix_of_mem (n j e : ℕ) (hj : j ∈ labels n) (hje : j ≤ e) (hm : j ∈ openLabels n e) :
    ∃ pre, openLabels n e = pre ++ openLabels n j := by
  induction e, hje using Nat.le_induction with
  | base => exact ⟨[], rfl⟩
  | succ e hje ih =>
    have hm' : j ∈ openLabels n e := by
      rcases mem_openLabels_step n e j hm with h | h
      · omega
      · exact h
    obtain ⟨pre, hpre⟩ := ih hm'
    simp only [openLabels] at hm ⊢
    split_ifs at hm ⊢ with h1 h2
    · exact ⟨(e+1) :: pre, by rw [hpre]; rfl⟩
    · cases pre with
      | nil =>
        exfalso
        rw [hpre, List.nil_append, openLabels_self n j hj, List.tail_cons] at hm
        have := (mem_openLabels_props n (j-1) j hm).2.1
        have := (mem_openLabels_props n j j (self_mem_openLabels n j hj)).1
        omega
      | cons a pre => exact ⟨pre, by rw [hpre]; rfl⟩
    · exact ⟨pre, hpre⟩

theorem S_ge_of_mem (n j e : ℕ) (hn : 1 ≤ n) (hj : j ∈ labels n) (hje : j ≤ e)
    (hm : j ∈ openLabels n e) : S n j ≤ S n e := by
  obtain ⟨pre, hpre⟩ := suffix_of_mem n j e hj hje hm
  rw [← len_eq_S n j hn, ← len_eq_S n e hn, hpre, List.length_append]
  omega

/-- the removal step -/
theorem pop_spec (n j e : ℕ) (hn : 1 ≤ n) (hj : j ∈ labels n) (hje : j < e)
    (hm : j ∈ openLabels n (e-1)) (hnm : j ∉ openLabels n e) :
    retained n e ∧ e % 2 = 0 ∧ S n e = S n (j-1) ∧ S n (e-1) = S n j := by
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e-1, by omega⟩
  simp only [Nat.add_sub_cancel] at hm ⊢
  obtain ⟨pre, hpre⟩ := suffix_of_mem n j e' hj (by omega) hm
  have key : openLabels n (e'+1) = openLabels n (j-1) ∧ retained n (e'+1) ∧ (e'+1) % 2 = 0 := by
    simp only [openLabels] at hnm ⊢
    split_ifs at hnm ⊢ with h1 h2
    · exact absurd (List.mem_cons_of_mem _ hm) hnm
    · cases pre with
      | nil =>
        rw [hpre, List.nil_append, openLabels_self n j hj, List.tail_cons]
        exact ⟨rfl, h1, by omega⟩
      | cons a pre =>
        exfalso; apply hnm
        rw [hpre, List.cons_append, List.tail_cons]
        exact List.mem_append_right _ (self_mem_openLabels n j hj)
    · exact absurd hm hnm
  refine ⟨key.2.1, key.2.2, ?_, ?_⟩
  · rw [← len_eq_S n _ hn, ← len_eq_S n _ hn, key.1]
  · rw [← len_eq_S n _ hn, ← len_eq_S n _ hn]
    simp only [openLabels] at hnm ⊢
    split_ifs at hnm with h1 h2
    · exact absurd (List.mem_cons_of_mem _ hm) hnm
    · cases pre with
      | nil => rw [hpre, List.nil_append]
      | cons a pre =>
        exfalso; apply hnm
        rw [hpre, List.cons_append, List.tail_cons]
        exact List.mem_append_right _ (self_mem_openLabels n j hj)
    · exact absurd hm hnm

theorem partner_mem (n j : ℕ) (hj : j ∈ labels n) :
    j < partner n j ∧ (partner n j = n+1 ∨ j ∉ openLabels n (partner n j)) ∧
    ∀ e, j ≤ e → e < partner n j → j ∈ openLabels n e := by
  have hjn : j ≤ n := by
    simp only [labels, Finset.mem_filter, Finset.mem_Icc] at hj; exact hj.1.2
  have hne : ({e : ℕ | j < e ∧ (e = n+1 ∨ j ∉ openLabels n e)} : Set ℕ).Nonempty :=
    ⟨n+1, by omega, Or.inl rfl⟩
  have hmem := Nat.sInf_mem hne
  refine ⟨hmem.1, hmem.2, ?_⟩
  intro e hje hep
  rcases Nat.eq_or_lt_of_le hje with rfl | hlt
  · exact self_mem_openLabels n j hj
  · have hnot := Nat.notMem_of_lt_sInf hep
    by_contra hc
    exact hnot ⟨hlt, Or.inr hc⟩

/-- partner: popped case -/
theorem partner_popped (n j : ℕ) (hn : 1 ≤ n) (hj : j ∈ labels n) (hp : partner n j ≤ n) :
    j < partner n j ∧ j ∈ openLabels n (partner n j - 1) ∧ j ∉ openLabels n (partner n j) ∧
    ∀ e, j ≤ e → e < partner n j → j ∈ openLabels n e := by
  obtain ⟨h1, h2, h3⟩ := partner_mem n j hj
  refine ⟨h1, h3 _ (by omega) (by omega), ?_, h3⟩
  rcases h2 with h | h
  · omega
  · exact h

/-- partner: unpopped case -/
theorem partner_unpopped (n j : ℕ) (hn : 1 ≤ n) (hj : j ∈ labels n) (hp : ¬ partner n j ≤ n) :
    ∀ e, j ≤ e → e ≤ n → j ∈ openLabels n e := by
  obtain ⟨_, _, h3⟩ := partner_mem n j hj
  intro e h1 h2
  exact h3 e h1 (by omega)

theorem exists_mate (n e : ℕ) (hn : 1 ≤ n) (h1 : 1 ≤ e) (he : e % 2 = 0) (hr : retained n e) :
    ∃ j ∈ labels n, partner n j = e := by
  have hpos := S_pos_before_pop n e hn h1 he hr
  rw [← len_eq_S n _ hn] at hpos
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e-1, by omega⟩
  simp only [Nat.add_sub_cancel] at hpos
  obtain ⟨a, rest, hL⟩ : ∃ a rest, openLabels n e' = a :: rest := by
    cases h : openLabels n e' with
    | nil => rw [h] at hpos; simp at hpos
    | cons a rest => exact ⟨a, rest, rfl⟩
  have ha : a ∈ openLabels n e' := by rw [hL]; exact List.mem_cons_self
  obtain ⟨ha1, ha2, ha3, ha4⟩ := mem_openLabels_props n e' a ha
  have hen : e' + 1 ≤ n := by
    have := hr.1
    have : e' + 1 ≤ (e'+1) * (e'+1+1) / 2 := by
      rw [Nat.le_div_iff_mul_le (by norm_num)]; nlinarith
    omega
  have haL : a ∈ labels n := by
    simp only [labels, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨ha1, by omega⟩, ha3, ha4⟩
  have hLe : openLabels n (e'+1) = rest := by
    simp only [openLabels]
    rw [if_pos hr, if_neg (by omega), hL, List.tail_cons]
  have hnot : a ∉ openLabels n (e'+1) := by
    rw [hLe]
    intro hmem
    have hp := openLabels_pairwise n e'
    rw [hL, List.pairwise_cons] at hp
    have := hp.1 a hmem
    omega
  refine ⟨a, haL, ?_⟩
  obtain ⟨p1, p2, p3⟩ := partner_mem n a haL
  apply le_antisymm
  · exact Nat.sInf_le ⟨by omega, Or.inr hnot⟩
  · by_contra hlt'
    have hlt := not_le.1 hlt'
    rcases p2 with h | h
    · omega
    · exact h (mem_openLabels_down n e' _ a ha (by omega) (by omega))

/-! ## P4: geometry -/

theorem mem_legList (n j : ℕ) (h : j ∈ legList n) : 1 ≤ j ∧ j ≤ legs n := by
  unfold legList at h
  rw [List.mem_range'_1] at h
  omega

theorem peaks_eq (n : ℕ) (hn : 1 ≤ n) :
    peaks n = (oddLegs n).map (fun j => -((side n (j+1) : ℕ) : ℤ)) ++
      ((evenLegs n).map (fun j => ((side n j : ℕ) : ℤ))).reverse := by
  unfold peaks boundaryEdges oddLegs evenLegs
  simp only [List.filter_append, List.map_append, List.filter_map, List.map_map,
    List.map_reverse, List.filter_reverse]
  congr 1
  · congr 1
    · apply List.filter_congr
      intro j hj
      obtain ⟨h1, h2⟩ := mem_legList n j hj
      have hlt := side_succ_lt n j hn h1 h2
      simp only [Function.comp, leftEdge]
      rcases Nat.mod_two_eq_zero_or_one j with h | h
      · simp [h]; omega
      · simp [h]; omega
  · congr 1
    congr 1
    · funext j
      simp [Function.comp, leftEdge, mirrorEdge]
    · apply List.filter_congr
      intro j hj
      obtain ⟨h1, h2⟩ := mem_legList n j hj
      have hlt := side_succ_lt n j hn h1 h2
      simp only [Function.comp, leftEdge, mirrorEdge]
      rcases Nat.mod_two_eq_zero_or_one j with h | h
      · simp [h]; omega
      · simp [h]; omega

theorem peaks_pairwise (n : ℕ) (hn : 1 ≤ n) : (peaks n).Pairwise (· < ·) := by
  rw [peaks_eq n hn]
  have hr : (legList n).Pairwise (· < ·) := by
    unfold legList; exact List.pairwise_lt_range'
  rw [List.pairwise_append, List.pairwise_reverse, List.pairwise_map, List.pairwise_map]
  refine ⟨?_, ?_, ?_⟩
  · apply (hr.filter _).imp_of_mem
    intro a b ha hb hab
    have ha' := mem_legList n a (List.mem_of_mem_filter ha)
    have hb' := mem_legList n b (List.mem_of_mem_filter hb)
    have := side_lt_of_lt n (a+1) (b+1) hn (by omega) (by omega) (by omega)
    omega
  · apply (hr.filter _).imp_of_mem
    intro a b ha hb hab
    have ha' := mem_legList n a (List.mem_of_mem_filter ha)
    have hb' := mem_legList n b (List.mem_of_mem_filter hb)
    have := side_lt_of_lt n a b hn (by omega) hab (by omega)
    omega
  · intro x hx y hy
    rw [List.mem_map] at hx
    rw [List.mem_reverse, List.mem_map] at hy
    obtain ⟨a, _, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    have hb' := mem_legList n b (List.mem_of_mem_filter hb)
    have := side_pos n b hn hb'.1 hb'.2
    omega

theorem touches_iff (n : ℕ) (h : ℤ) (s : Finset ℤ) (z : ℤ) :
    touches n h s z ↔ z ∈ s ∧ h = width n z.natAbs := by
  unfold touches layerCell cornerCell gridCell width
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2, _⟩; exact ⟨h1, by omega⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by omega, by omega⟩

theorem contribution_eq (n : ℕ) (ps : List ℤ) (P : Finset ℤ) (h z0 : ℤ) (hz0 : z0 ∈ ps)
    (hP : z0 ∈ P) (hh : h = width n z0.natAbs) (hfirst : ∀ w ∈ ps, w < z0 → w ∉ P)
    (z : ℤ) (hz : z ∈ ps) : contribution n ps z h P = if z = z0 then P.card else 0 := by
  unfold contribution
  by_cases hzz : z = z0
  · subst hzz
    rw [if_pos rfl, if_pos]
    refine ⟨(touches_iff n h P z).2 ⟨hP, hh⟩, ?_⟩
    intro w hw hwz ht
    exact hfirst w hw hwz ((touches_iff n h P w).1 ht).1
  · rw [if_neg hzz, if_neg]
    rintro ⟨ht, hno⟩
    rcases lt_or_gt_of_ne hzz with hlt | hgt
    · exact hfirst z hz hlt ((touches_iff n h P z).1 ht).1
    · exact hno z0 hz0 hgt ((touches_iff n h P z0).2 ⟨hP, hh⟩)

theorem band_exists (n j z : ℕ) (hn : 1 ≤ n) (h1 : 1 ≤ j) (hjl : j ≤ legs n) (hz : z < side n j) :
    ∃ k, j ≤ k ∧ k ≤ legs n ∧ side n (k+1) ≤ z ∧ z < side n k := by
  have key : ∀ d k, legs n - k = d → j ≤ k → k ≤ legs n → z < side n k →
      ∃ k, j ≤ k ∧ k ≤ legs n ∧ side n (k+1) ≤ z ∧ z < side n k := by
    intro d
    induction d with
    | zero =>
      intro k hd hjk hkl hzk
      refine ⟨k, hjk, hkl, ?_, hzk⟩
      rw [side_zero n (k+1) hn (by omega)]
      exact Nat.zero_le _
    | succ d ih =>
      intro k hd hjk hkl hzk
      by_cases hc : side n (k+1) ≤ z
      · exact ⟨k, hjk, hkl, hc, hzk⟩
      · exact ih (k+1) (by omega) (by omega) (by omega) (by omega)
  exact key _ j rfl le_rfl hjl hz

theorem width_side (n k : ℕ) (hn : 1 ≤ n) (h1 : 1 ≤ k) (hk : k ≤ legs n + 1) :
    width n (side n k) = S n (k-1) := by
  apply width_band n (k-1) (side n k) hn (by omega)
  · rw [Nat.sub_add_cancel h1]
  · rcases Nat.eq_zero_or_pos (k-1) with h | h
    · exact Or.inl h
    · exact Or.inr (side_lt_of_lt n (k-1) k hn (by omega) (by omega) (by omega))

theorem width_side_pred (n k : ℕ) (hn : 1 ≤ n) (h1 : 1 ≤ k) (hk : k ≤ legs n) :
    width n (side n k - 1) = S n k := by
  have a := side_succ_lt n k hn h1 hk
  have b := side_pos n k hn h1 hk
  exact width_band n k _ hn hk (by omega) (Or.inr (by omega))

theorem S_succ5 (n k : ℕ) (h : 1 ≤ k) : S n k = S n (k-1) + c n k := by
  unfold S
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k-1, by omega⟩
  rw [Finset.sum_Icc_succ_top (by omega)]
  simp

theorem c_label (n j : ℕ) (hj : j ∈ labels n) : c n j = 1 := by
  simp only [labels, Finset.mem_filter] at hj
  unfold c
  rw [if_pos hj.2.2, if_pos hj.2.1]

theorem births_eq (n : ℕ) (hn : 1 ≤ n) : geometricBirths n = labels n := by
  ext j
  simp only [geometricBirths, labels, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hJ, hw⟩
    refine ⟨hJ, ?_⟩
    by_cases hjl : j ≤ legs n
    · rw [width_side n j hn hJ.1 (by omega), width_side_pred n j hn hJ.1 hjl,
        S_succ5 n j hJ.1] at hw
      have hc : 0 < c n j := by linarith
      unfold c at hc
      split_ifs at hc with h1 h2
      · exact ⟨h2, h1⟩
      · norm_num at hc
      · norm_num at hc
    · rw [side_zero n j hn (by omega)] at hw
      simp at hw
  · rintro ⟨hJ, hodd, hr⟩
    refine ⟨hJ, ?_⟩
    have hjl := retained_le_legs n j hn hJ.1 hr
    rw [width_side n j hn hJ.1 (by omega), width_side_pred n j hn hJ.1 hjl, S_succ5 n j hJ.1]
    have : c n j = 1 := by unfold c; rw [if_pos hr, if_pos hodd]
    rw [this]; linarith

theorem label_facts (n j : ℕ) (hn : 1 ≤ n) (hj : j ∈ labels n) : 1 ≤ j ∧ j ≤ legs n := by
  have hj' := hj
  simp only [labels, Finset.mem_filter, Finset.mem_Icc] at hj'
  exact ⟨hj'.1.1, retained_le_legs n j hn hj'.1.1 hj'.2.2⟩

theorem runCells_popped (n j : ℕ) (hn : 1 ≤ n) (hj : j ∈ labels n) (hp : partner n j ≤ n) :
    runCells n j = Finset.Ico (side n (partner n j)) (side n j) := by
  obtain ⟨hjp, hm1, hm2, hall⟩ := partner_popped n j hn hj hp
  obtain ⟨hpr, hpe, hSp, hSp1⟩ := pop_spec n j (partner n j) hn hj hjp hm1 hm2
  obtain ⟨hj1, hjl⟩ := label_facts n j hn hj
  have hpl : partner n j ≤ legs n := retained_le_legs n _ hn (by omega) hpr
  have hlt : side n (partner n j) < side n j := side_lt_of_lt n j _ hn hj1 hjp hjl
  have hpos : 1 ≤ side n (partner n j) := side_pos n _ hn (by omega) hpl
  have hwj : width n (side n j) = S n (j-1) := width_side n j hn hj1 (by omega)
  have hSj : S n j = S n (j-1) + 1 := by rw [S_succ5 n j hj1, c_label n j hj]
  ext q
  simp only [runCells, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  constructor
  · rintro ⟨hq, hall2⟩
    refine ⟨?_, hq⟩
    by_contra hcon
    have h3 := hall2 (side n (partner n j) - 1) ⟨by omega, by omega⟩
    rw [hwj, width_side_pred n _ hn (by omega) hpl, hSp] at h3
    exact lt_irrefl _ h3
  · rintro ⟨hq1, hq2⟩
    refine ⟨hq2, ?_⟩
    rintro z ⟨hz1, hz2⟩
    obtain ⟨k, hjk, hkl, hk1, hk2⟩ := band_exists n j z hn hj1 hjl hz2
    have hkp : k < partner n j := by
      by_contra hcon
      have := side_le_of_le n (partner n j) k hn (by omega) (by omega)
      omega
    have hge := S_ge_of_mem n j k hn hj hjk (hall k hjk hkp)
    rw [hwj, width_band n k z hn hkl hk1 (Or.inr hk2)]
    linarith

theorem runCells_unpopped (n j : ℕ) (hn : 1 ≤ n) (hj : j ∈ labels n) (hp : ¬ partner n j ≤ n) :
    runCells n j = Finset.range (side n j) := by
  have hall := partner_unpopped n j hn hj hp
  obtain ⟨hj1, hjl⟩ := label_facts n j hn hj
  have hln := (legs_spec n hn).2.2.2
  have hwj : width n (side n j) = S n (j-1) := width_side n j hn hj1 (by omega)
  have hSj : S n j = S n (j-1) + 1 := by rw [S_succ5 n j hj1, c_label n j hj]
  ext q
  simp only [runCells, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  constructor
  · exact fun h => h.1
  · intro hq
    refine ⟨hq, ?_⟩
    rintro z ⟨hz1, hz2⟩
    obtain ⟨k, hjk, hkl, hk1, hk2⟩ := band_exists n j z hn hj1 hjl hz2
    have hge := S_ge_of_mem n j k hn hj hjk (hall k hjk (by omega))
    rw [hwj, width_band n k z hn hkl hk1 (Or.inr hk2)]
    linarith

/-! ## P5: assembly -/

theorem labels_props (n j : ℕ) (hj : j ∈ labels n) :
    1 ≤ j ∧ j ≤ n ∧ j % 2 = 1 ∧ retained n j := by
  unfold labels at hj
  simp only [Finset.mem_filter, Finset.mem_Icc] at hj
  exact ⟨hj.1.1, hj.1.2, hj.2.1, hj.2.2⟩

theorem mem_oddLegs (n i : ℕ) : i ∈ oddLegs n ↔ 1 ≤ i ∧ i ≤ legs n ∧ i % 2 = 1 := by
  unfold oddLegs legList
  simp only [List.mem_filter, List.mem_range'_1, decide_eq_true_eq]
  omega

theorem mem_evenLegs (n i : ℕ) : i ∈ evenLegs n ↔ 1 ≤ i ∧ i ≤ legs n ∧ i % 2 = 0 := by
  unfold evenLegs legList
  simp only [List.mem_filter, List.mem_range'_1, decide_eq_true_eq]
  omega

theorem peak_left_mem (n i : ℕ) (hn : 1 ≤ n) (h1 : 1 ≤ i) (h2 : i ≤ legs n) (h3 : i % 2 = 1) :
    -((side n (i+1) : ℕ) : ℤ) ∈ peaks n := by
  rw [peaks_eq n hn]
  apply List.mem_append_left
  exact List.mem_map.2 ⟨i, (mem_oddLegs n i).2 ⟨h1, h2, h3⟩, rfl⟩

theorem peak_right_mem (n i : ℕ) (hn : 1 ≤ n) (h1 : 1 ≤ i) (h2 : i ≤ legs n) (h3 : i % 2 = 0) :
    ((side n i : ℕ) : ℤ) ∈ peaks n := by
  rw [peaks_eq n hn]
  apply List.mem_append_right
  rw [List.mem_reverse]
  exact List.mem_map.2 ⟨i, (mem_evenLegs n i).2 ⟨h1, h2, h3⟩, rfl⟩

theorem peaks_cases (n : ℕ) (hn : 1 ≤ n) (w : ℤ) (hw : w ∈ peaks n) :
    (∃ i, 1 ≤ i ∧ i ≤ legs n ∧ i % 2 = 1 ∧ w = -((side n (i+1) : ℕ) : ℤ)) ∨
    (∃ i, 1 ≤ i ∧ i ≤ legs n ∧ i % 2 = 0 ∧ w = ((side n i : ℕ) : ℤ)) := by
  rw [peaks_eq n hn, List.mem_append, List.mem_reverse] at hw
  rcases hw with hw | hw
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hw
    obtain ⟨a, b, c⟩ := (mem_oddLegs n i).1 hi
    exact Or.inl ⟨i, a, b, c, rfl⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hw
    obtain ⟨a, b, c⟩ := (mem_evenLegs n i).1 hi
    exact Or.inr ⟨i, a, b, c, rfl⟩

theorem popped_facts (n j : ℕ) (hn : 1 ≤ n) (hj : j ∈ labels n) (hp : partner n j ≤ n) :
    j < partner n j ∧ retained n (partner n j) ∧ partner n j % 2 = 0 ∧
    partner n j ≤ legs n ∧ S n (partner n j - 1) = S n j := by
  obtain ⟨h1, h2, h3, _⟩ := partner_popped n j hn hj hp
  obtain ⟨r1, r2, _, r4⟩ := pop_spec n j (partner n j) hn hj h1 h2 h3
  refine ⟨h1, r1, r2, retained_le_legs n _ hn (by omega) r1, r4⟩

theorem width_left_peak (n j : ℕ) (hn : 1 ≤ n) (h1 : 1 ≤ j) (h2 : j ≤ legs n) :
    width n (side n (j+1)) = S n j :=
  width_band n j _ hn h2 le_rfl (Or.inr (side_succ_lt n j hn h1 h2))

theorem width_layer (n j : ℕ) (hn : 1 ≤ n) (h1 : 1 ≤ j) (h2 : j ≤ legs n) :
    width n (side n j - 1) = S n j := by
  have a := side_succ_lt n j hn h1 h2
  have b := side_pos n j hn h1 h2
  exact width_band n j _ hn h2 (by omega) (Or.inr (by omega))

theorem pieceCharge_eq (n j : ℕ) (hn : 1 ≤ n) (hj : j ∈ labels n) (z : ℤ) (hz : z ∈ peaks n) :
    pieceCharge n (peaks n) z j =
      (if z = -((side n (j+1) : ℕ) : ℤ) then numEntry n j else 0) +
      (if partner n j ≤ n ∧ z = ((side n (partner n j) : ℕ) : ℤ)
        then pairValue n j (partner n j) else 0) := by
  obtain ⟨hj1, hjn, hjo, hjr⟩ := labels_props n j hj
  have hjL := retained_le_legs n j hn hj1 hjr
  have hsj := side_pos n j hn hj1 hjL
  have hss := side_succ_lt n j hn hj1 hjL
  have hw := width_layer n j hn hj1 hjL
  have hzL := peak_left_mem n j hn hj1 hjL hjo
  have hwl := width_left_peak n j hn hj1 hjL
  unfold pieceCharge
  by_cases hp : partner n j ≤ n
  · rw [runCells_popped n j hn hj hp]
    obtain ⟨hjp, hpr, hpe, hpL, hS⟩ := popped_facts n j hn hj hp
    set p := partner n j with hpdef
    have hp1 : 1 ≤ p := by omega
    have hsp := side_pos n p hn hp1 hpL
    have hspj : side n p ≤ side n (j+1) := side_le_of_le n (j+1) p hn (by omega) (by omega)
    have hR := peak_right_mem n p hn hp1 hpL hpe
    have h0 : (0:ℕ) ∉ Finset.Ico (side n p) (side n j) := by
      simp only [Finset.mem_Ico]; omega
    unfold pieces
    rw [if_neg h0]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hcardL : (leftWing (Finset.Ico (side n p) (side n j))).card = side n j - side n p := by
      unfold leftWing
      rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h), Nat.card_Ico]
    have hcardR : (rightWing (Finset.Ico (side n p) (side n j))).card = side n j - side n p := by
      unfold rightWing
      rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h), Nat.card_Ico]
    have hpv : pairValue n j p = side n j - side n p := by
      unfold pairValue stairs
      rw [if_pos hjr, if_pos hpr]
      omega
    have hne : numEntry n j = pairValue n j p := by
      unfold numEntry
      rw [if_pos hjo, if_pos ⟨hjr, hp⟩]
    rw [contribution_eq n (peaks n) _ _ (-((side n (j+1) : ℕ) : ℤ)) hzL ?_ ?_ ?_ z hz,
      contribution_eq n (peaks n) _ _ ((side n p : ℕ) : ℤ) hR ?_ ?_ ?_ z hz,
      hcardL, hcardR, hne, hpv]
    · simp only [hp, true_and]
    · unfold rightWing
      simp only [Finset.mem_image, Finset.mem_Ico]
      exact ⟨side n p, ⟨le_rfl, by omega⟩, rfl⟩
    · rw [hw, Int.natAbs_natCast]
      rw [width_band n (p-1) (side n p) hn (by omega) (by rw [Nat.sub_add_cancel hp1])
        (Or.inr (by have := side_succ_lt n (p-1) hn (by omega) (by omega)
                    rw [Nat.sub_add_cancel hp1] at this; exact this))]
      exact hS.symm
    · intro w _ hlt hmem
      unfold rightWing at hmem
      simp only [Finset.mem_image, Finset.mem_Ico] at hmem
      obtain ⟨q, ⟨hq1, _⟩, rfl⟩ := hmem
      omega
    · unfold leftWing
      simp only [Finset.mem_image, Finset.mem_Ico]
      exact ⟨side n (j+1), ⟨hspj, hss⟩, rfl⟩
    · rw [hw, Int.natAbs_neg, Int.natAbs_natCast, hwl]
    · intro w hwp hlt hmem
      unfold leftWing at hmem
      simp only [Finset.mem_image, Finset.mem_Ico] at hmem
      obtain ⟨q, ⟨hq1, hq2⟩, rfl⟩ := hmem
      rcases peaks_cases n hn _ hwp with ⟨i, hi1, hi2, _, hi⟩ | ⟨i, hi1, hi2, _, hi⟩
      · have hq : q = side n (i+1) := by omega
        have hij : i < j := by
          by_contra hc
          have := side_le_of_le n (j+1) (i+1) hn (by omega) (by omega)
          omega
        have := side_le_of_le n (i+1) j hn (by omega) (by omega)
        omega
      · have := side_pos n i hn hi1 hi2
        omega
  · rw [runCells_unpopped n j hn hj hp]
    have h0 : (0:ℕ) ∈ Finset.range (side n j) := by simp only [Finset.mem_range]; omega
    unfold pieces
    rw [if_pos h0]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hP : leftWing (Finset.range (side n j)) ∪ rightWing (Finset.range (side n j)) =
        Finset.Ioo (-((side n j : ℕ) : ℤ)) (side n j) := by
      ext x
      unfold leftWing rightWing
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_Ioo]
      constructor
      · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) <;> omega
      · intro hx
        rcases le_or_gt 0 x with h | h
        · exact Or.inr ⟨x.toNat, by omega, by omega⟩
        · exact Or.inl ⟨(-x).toNat, by omega, by omega⟩
    have hne : numEntry n j = 2 * side n j - 1 := by
      unfold numEntry stairs
      rw [if_pos hjo, if_neg (fun h => hp h.2), if_pos hjr]
    rw [hP, contribution_eq n (peaks n) _ _ (-((side n (j+1) : ℕ) : ℤ)) hzL ?_ ?_ ?_ z hz]
    · simp only [hp, false_and, if_false, add_zero]
      rw [Int.card_Ioo, hne]
      split_ifs <;> omega
    · simp only [Finset.mem_Ioo]; omega
    · rw [hw, Int.natAbs_neg, Int.natAbs_natCast, hwl]
    · intro w hwp hlt hmem
      simp only [Finset.mem_Ioo] at hmem
      rcases peaks_cases n hn _ hwp with ⟨i, hi1, hi2, _, hi⟩ | ⟨i, hi1, hi2, _, hi⟩
      · have hij : i < j := by
          by_contra hc
          have := side_le_of_le n (j+1) (i+1) hn (by omega) (by omega)
          omega
        have := side_le_of_le n (i+1) j hn (by omega) (by omega)
        omega
      · have := side_pos n i hn hi1 hi2
        omega

theorem charge_odd (n i : ℕ) (hn : 1 ≤ n) (hi : i ∈ oddLegs n) :
    charge n (peaks n) (-((side n (i+1) : ℕ) : ℤ)) = numEntry n i := by
  obtain ⟨hi1, hiL, hio⟩ := (mem_oddLegs n i).1 hi
  have hz := peak_left_mem n i hn hi1 hiL hio
  unfold charge
  rw [births_eq n hn, Finset.sum_congr rfl (fun j hj => pieceCharge_eq n j hn hj _ hz),
    Finset.sum_add_distrib]
  have h2 : ∑ j ∈ labels n, (if partner n j ≤ n ∧
      -((side n (i+1) : ℕ) : ℤ) = ((side n (partner n j) : ℕ) : ℤ)
        then pairValue n j (partner n j) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [if_neg]
    rintro ⟨hp, heq⟩
    obtain ⟨hjp, _, _, hpL, _⟩ := popped_facts n j hn hj hp
    have := side_pos n (partner n j) hn (by omega) hpL
    omega
  rw [h2, add_zero]
  have h1 : ∀ j ∈ labels n, (if -((side n (i+1) : ℕ) : ℤ) = -((side n (j+1) : ℕ) : ℤ)
      then numEntry n j else 0) = if j = i then numEntry n j else 0 := by
    intro j hj
    obtain ⟨hj1, _, _, hjr⟩ := labels_props n j hj
    have hjL := retained_le_legs n j hn hj1 hjr
    congr 1
    apply propext
    constructor
    · intro h
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have := side_lt_of_lt n (j+1) (i+1) hn (by omega) (by omega) (by omega)
        omega
      · have := side_lt_of_lt n (i+1) (j+1) hn (by omega) (by omega) (by omega)
        omega
    · rintro rfl; rfl
  rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']
  split_ifs with hl
  · rfl
  · have hnr : ¬ retained n i := fun hr => hl (by
      unfold labels
      simp only [Finset.mem_filter, Finset.mem_Icc]
      have := (legs_spec n hn).2.2.2
      exact ⟨⟨hi1, by omega⟩, hio, hr⟩)
    unfold numEntry stairs
    rw [if_pos hio, if_neg (fun h => hnr h.1), if_neg hnr]

theorem charge_even (n i : ℕ) (hn : 1 ≤ n) (hi : i ∈ evenLegs n) :
    charge n (peaks n) ((side n i : ℕ) : ℤ) = numEntry n i := by
  obtain ⟨hi1, hiL, hie⟩ := (mem_evenLegs n i).1 hi
  have hz := peak_right_mem n i hn hi1 hiL hie
  have hsi := side_pos n i hn hi1 hiL
  have hLn := (legs_spec n hn).2.2.2
  unfold charge
  rw [births_eq n hn, Finset.sum_congr rfl (fun j hj => pieceCharge_eq n j hn hj _ hz),
    Finset.sum_add_distrib]
  have h1 : ∑ j ∈ labels n, (if ((side n i : ℕ) : ℤ) = -((side n (j+1) : ℕ) : ℤ)
      then numEntry n j else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [if_neg]
    omega
  rw [h1, zero_add]
  have h2 : ∀ j ∈ labels n, (if partner n j ≤ n ∧
      ((side n i : ℕ) : ℤ) = ((side n (partner n j) : ℕ) : ℤ)
        then pairValue n j (partner n j) else 0) =
      if partner n j = i then pairValue n j i else 0 := by
    intro j hj
    by_cases hpi : partner n j = i
    · rw [if_pos hpi, if_pos ⟨by omega, by rw [hpi]⟩, hpi]
    · rw [if_neg hpi, if_neg]
      rintro ⟨hp, heq⟩
      obtain ⟨hjp, _, _, hpL, _⟩ := popped_facts n j hn hj hp
      rcases lt_or_gt_of_ne hpi with hlt | hlt
      · have := side_lt_of_lt n (partner n j) i hn (by omega) hlt hpL
        omega
      · have := side_lt_of_lt n i (partner n j) hn hi1 hlt hiL
        omega
  rw [Finset.sum_congr rfl h2, ← Finset.sum_filter]
  unfold numEntry
  rw [if_neg (by omega)]
  have hm : mates n i = (labels n).filter (fun j => partner n j = i) := rfl
  split_ifs with hne
  · rw [hm]
  · have hnr : ¬ retained n i := by
      intro hr
      obtain ⟨j, hj, hpj⟩ := exists_mate n i hn hi1 hie hr
      exact hne ⟨j, by rw [hm, Finset.mem_filter]; exact ⟨hj, hpj⟩⟩
    rw [← hm, Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty]
    unfold stairs
    rw [if_neg hnr]

end OMA.Aux213

open OMA.S_oeis_a296508 OMA.Aux213 in
theorem OMA.solution : type_of% @OMA.S_oeis_a296508.main := by
  intro n hn
  refine ⟨peaks_pairwise n hn, ?_⟩
  rw [congrArg (fun l => List.map (charge n (peaks n)) l) (peaks_eq n hn)]
  rw [List.map_append, List.map_map, List.map_reverse, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro i hi
    exact charge_odd n i hn hi
  · congr 1
    apply List.map_congr_left
    intro i hi
    exact charge_even n i hn hi
