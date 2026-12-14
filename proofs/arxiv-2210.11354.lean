import OMAStatements.S_arxiv_2210_11354

namespace OMA.S_arxiv_2210_11354

lemma s_ge (n : ℕ) : 2 ≤ s n := by
  induction n with
  | zero => simp [s]
  | succ k ih =>
    have h := Nat.mul_le_mul ih (show 1 ≤ s k - 1 by omega)
    show 2 ≤ s k * (s k - 1) + 1
    omega

lemma s_succ (k : ℕ) : s (k+1) = s k * (s k - 1) + 1 := rfl

lemma s_dvd (n : ℕ) : ∀ i, i < n → s i ∣ s n - 1 := by
  induction n with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi
    rw [s_succ, Nat.add_sub_cancel]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
    · exact Dvd.dvd.mul_left (ih i h) _
    · subst h; exact dvd_mul_right _ _

lemma sum_div (n : ℕ) : ∑ i ∈ Finset.range n, (s n - 1) / s i = s n - 2 := by
  induction n with
  | zero => simp [s]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h1 : ∀ i ∈ Finset.range k, (s (k+1) - 1) / s i = s k * ((s k - 1) / s i) := by
      intro i hi
      rw [s_succ, Nat.add_sub_cancel]
      exact Nat.mul_div_assoc _ (s_dvd k i (Finset.mem_range.mp hi))
    have hk := s_ge k
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, ih, s_succ, Nat.add_sub_cancel,
      Nat.mul_div_cancel_left _ (by omega)]
    obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le hk
    rw [hw]
    have e1 : 2 + w - 2 = w := by omega
    have e2 : 2 + w - 1 = w + 1 := by omega
    rw [e1, e2]
    apply Nat.eq_sub_of_add_eq
    ring

lemma s_form (n : ℕ) (hn : 2 ≤ n) : ∃ m r : ℕ, 1 ≤ m ∧ s n = 4*m+3 ∧
    (n % 2 = 0 → m = 2*r+1) ∧ (n % 2 = 1 → m = 2*r) := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨1, 0, le_rfl, by decide, by simp, by simp⟩
  | succ k hk ih =>
    obtain ⟨m, r, hm, hs, h0, h1⟩ := ih
    have hs' : s (k+1) = 4*(4*m^2+5*m+1)+3 := by
      rw [s_succ, hs]
      have : 4*m+3-1 = 4*m+2 := by omega
      rw [this]; ring
    rcases Nat.mod_two_eq_zero_or_one k with hk2 | hk2
    · have hm2 := h0 hk2
      refine ⟨4*m^2+5*m+1, 8*r^2+13*r+5, by nlinarith, hs', fun h => by omega, fun _ => ?_⟩
      rw [hm2]; ring
    · have hm2 := h1 hk2
      refine ⟨4*m^2+5*m+1, 8*r^2+5*r, by nlinarith, hs', fun _ => ?_, fun h => by omega⟩
      rw [hm2]; ring

lemma top_val (n m : ℕ) (hS : s n = 4*m+3) :
    top n = if Even n then 4*m^2+5*m+2 else 4*m^2+3*m+1 := by
  unfold top
  rw [hS]
  split_ifs
  · apply Nat.div_eq_of_eq_mul_left (by norm_num)
    have : 4*m+3 ≤ (4*m+3)^2 := by nlinarith
    zify [this]; ring
  · apply Nat.div_eq_of_eq_mul_left (by norm_num)
    have : 3*(4*m+3) ≤ (4*m+3)^2 := by nlinarith
    zify [this]; ring

lemma bez (g t P : ℕ) (u v : ℤ) (h : u * t + v * P = 1) (h1 : g ∣ t) (h2 : g ∣ P) : g = 1 := by
  have : (g:ℤ) ∣ 1 := by
    rw [← h]
    exact dvd_add (Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr h1) u)
      (Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr h2) v)
  exact Nat.dvd_one.mp (by exact_mod_cast this)

lemma div4a (m : ℕ) : 4 ∣ (4*m+3)^2 - (4*m+3) + 2 := by
  have e : (4*m+3)^2 = 16*(m^2) + 24*m+9 := by ring
  rw [e]; generalize m^2 = q; omega

lemma div4b (m : ℕ) : 4 ∣ (4*m+3)^2 - 3*(4*m+3) + 4 := by
  have e : (4*m+3)^2 = 16*(m^2) + 24*m+9 := by ring
  rw [e]; generalize m^2 = q; omega

lemma core (n m t : ℕ) (hn : 2 ≤ n) (hm : 1 ≤ m) (hS : s n = 4*m+3) (ht : top n = t)
    (htpos : 0 < t) (hcop : IsCoprime (t:ℤ) ((4*m+3 : ℕ):ℤ))
    (hg : ∀ g : ℕ, g ∣ t → g ∣ 4*m+2 → g = 1) :
    (∀ i < n, s i ∣ d n) ∧ (∀ i ≤ n + 1, 0 < a n i) ∧
    (∀ j ≤ n + 1, ∀ g : ℕ, (∀ i ≤ n + 1, i ≠ j → g ∣ a n i) → g = 1) ∧
    d n = s n * a n n + a n (n + 1) ∧
    d n - ∑ i ∈ Finset.range n, a n i = x n ∧
    ∑ i ∈ Finset.Ico 1 n, a n i = 2*m*x n ∧ a n n = (4*m+1)*t+(4*m+2) ∧ a n (n+1) = t ∧
    d n = x n * (4*m+2) ∧ x n = 1 + ((4*m+1)*t + (4*m+2)) + t := by
  have hP : s n - 1 = 4*m+2 := by omega
  have hA : an n = (4*m+1)*t + (4*m+2) := by
    unfold an; rw [hS, ht]
    have h1 : 4*m+3-2 = 4*m+1 := by omega
    have h2 : 4*m+3-1 = 4*m+2 := by omega
    rw [h1, h2]
  have hx : x n = 1 + ((4*m+1)*t + (4*m+2)) + t := by unfold x; rw [hA, ht]
  have hd : d n = x n * (4*m+2) := by unfold d; rw [hP, mul_comm]
  have hxpos : 0 < x n := by rw [hx]; omega
  have hdvd : ∀ i < n, s i ∣ d n := by
    intro i hi; rw [hd, ← hP]; exact Dvd.dvd.mul_left (s_dvd n i hi) _
  have hai : ∀ i < n, a n i = x n * ((s n - 1) / s i) := by
    intro i hi
    have : a n i = d n / s i := by unfold a; rw [if_pos hi]
    rw [this, hd, ← hP]
    exact Nat.mul_div_assoc _ (s_dvd n i hi)
  have han : a n n = an n := by unfold a; rw [if_neg (by omega), if_pos rfl]
  have hat : a n (n+1) = t := by unfold a; rw [if_neg (by omega), if_neg (by omega), ht]
  have hpos : ∀ i ≤ n+1, 0 < a n i := by
    intro i hi
    rcases lt_trichotomy i n with h | h | h
    · rw [hai i h]; apply Nat.mul_pos hxpos
      exact Nat.div_pos (Nat.le_of_dvd (by omega) (s_dvd n i h)) (by have := s_ge i; omega)
    · subst h; rw [han, hA]; omega
    · have : i = n+1 := by omega
      subst this; rw [hat]; exact htpos
  have hsum : ∑ i ∈ Finset.range n, a n i = x n * (4*m+1) := by
    rw [Finset.sum_congr rfl (fun i hi => hai i (Finset.mem_range.mp hi)), ← Finset.mul_sum,
      sum_div]
    congr 1; omega
  have hsub : d n - ∑ i ∈ Finset.range n, a n i = x n := by
    rw [hsum, hd]; apply Nat.sub_eq_of_eq_add; ring
  have hIco : ∑ i ∈ Finset.Ico 1 n, a n i = 2*m*x n := by
    have h1 : ∑ i ∈ Finset.range n, a n i = a n 0 + ∑ i ∈ Finset.Ico 1 n, a n i := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    have h00 : (s n - 1) / s 0 = 2*m+1 := by
      have : s 0 = 2 := rfl
      rw [this]; omega
    have h0 : a n 0 = x n * (2*m+1) := by
      rw [hai 0 (by omega), h00]
    rw [hsum, h0] at h1
    nlinarith [h1]
  have hdeq : d n = s n * a n n + a n (n+1) := by
    rw [han, hat, hd, hS, hx, hA]; ring
  have hgcd : ∀ j ≤ n+1, ∀ g : ℕ, (∀ i ≤ n+1, i ≠ j → g ∣ a n i) → g = 1 := by
    intro j hj g hg'
    have hgt : j ≠ n+1 → g ∣ t := fun h => by
      have := hg' (n+1) le_rfl (Ne.symm h); rwa [hat] at this
    have hgA : j ≠ n → g ∣ an n := fun h => by
      have := hg' n (by omega) (Ne.symm h); rwa [han] at this
    have hgi : ∀ i < n, i ≠ j → g ∣ x n * ((s n - 1) / s i) := fun i hi hij => by
      have := hg' i (by omega) hij; rwa [hai i hi] at this
    have fin : Nat.Coprime g (x n) → (∀ i < n, g ∣ x n * ((s n - 1) / s i)) → g = 1 := by
      intro hc hall
      have h1 : ∀ i < n, g ∣ (s n - 1) / s i := fun i hi => hc.dvd_of_dvd_mul_left (hall i hi)
      have h2 : g ∣ s n - 2 := by
        rw [← sum_div n]; exact Finset.dvd_sum (fun i hi => h1 i (Finset.mem_range.mp hi))
      have h3 : g ∣ s n - 1 := by
        have h0 := h1 0 (by omega)
        have : s n - 1 = s 0 * ((s n - 1) / s 0) :=
          (Nat.mul_div_cancel' (s_dvd n 0 (by omega))).symm
        rw [this]; exact Dvd.dvd.mul_left h0 _
      have : g ∣ 1 := by
        have e : s n - 1 = (s n - 2) + 1 := by omega
        rw [e] at h3
        exact (Nat.dvd_add_right h2).mp h3
      exact Nat.dvd_one.mp this
    rcases lt_trichotomy j n with h | h | h
    · have h1 := hgt (by omega)
      have h2 := hgA (by omega)
      apply hg g h1
      rw [hA] at h2
      exact (Nat.dvd_add_right (Dvd.dvd.mul_left h1 _)).mp h2
    · have h1 := hgt (by omega)
      apply fin
      · have c1 : IsCoprime (g:ℤ) ((4*m+3:ℕ):ℤ) :=
          hcop.of_isCoprime_of_dvd_left (Int.natCast_dvd_natCast.mpr h1)
        obtain ⟨c, hc⟩ := h1
        have : IsCoprime (g:ℤ) ((x n : ℕ):ℤ) := by
          have e : ((x n:ℕ):ℤ) = ((4*m+3:ℕ):ℤ) + g * (c*(4*m+2)) := by
            rw [hx, hc]; push_cast; ring
          rw [e]; exact c1.add_mul_left_right _
        exact Nat.isCoprime_iff_coprime.mp this
      · intro i hi; exact hgi i hi (by omega)
    · have h2 := hgA (by omega)
      apply fin
      · have c0 : IsCoprime ((an n:ℕ):ℤ) ((t+1:ℕ):ℤ) :=
          ⟨1, -(4*m+1), by rw [hA]; push_cast; ring⟩
        have c1 : IsCoprime ((an n:ℕ):ℤ) ((x n:ℕ):ℤ) := by
          have e : ((x n:ℕ):ℤ) = ((t+1:ℕ):ℤ) + ((an n:ℕ):ℤ) * 1 := by
            rw [hx, hA]; push_cast; ring
          rw [e]; exact c0.add_mul_left_right _
        exact Nat.isCoprime_iff_coprime.mp
          (c1.of_isCoprime_of_dvd_left (Int.natCast_dvd_natCast.mpr h2))
      · intro i hi; exact hgi i hi (by omega)
  exact ⟨hdvd, hpos, hgcd, hdeq, hsub, hIco, by rw [han, hA], hat, hd, hx⟩

theorem main_proof : ∀ n : ℕ, 2 ≤ n →
    (Even n → 4 ∣ s n ^ 2 - s n + 2) ∧ (¬ Even n → 4 ∣ s n ^ 2 - 3 * s n + 4) ∧
    (∀ i < n, s i ∣ d n) ∧
    (∀ i ≤ n + 1, 0 < a n i) ∧
    (∀ j ≤ n + 1, ∀ g : ℕ, (∀ i ≤ n + 1, i ≠ j → g ∣ a n i) → g = 1) ∧
    d n = s n * a n n + a n (n + 1) ∧
    d n - ∑ i ∈ Finset.range n, a n i = x n ∧
    (Even n → d n = ∑ i ∈ Finset.Ico 1 n, a n i + a n n +
      (s n ^ 2 - 2 * s n + 7) / 2 * a n (n + 1)) ∧
    (¬ Even n → d n = ∑ i ∈ Finset.Ico 1 n, a n i + 2 * a n n +
      (s n ^ 2 - 4 * s n + 11) / 2 * a n (n + 1)) := by
  intro n hn
  obtain ⟨m, r, hm, hS, h0, h1⟩ := s_form n hn
  by_cases hev : Even n
  · have hn2 : n % 2 = 0 := Nat.even_iff.mp hev
    have hm2 := h0 hn2
    have ht : top n = 4*m^2+5*m+2 := by rw [top_val n m hS, if_pos hev]
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := core n m (4*m^2+5*m+2) hn hm hS ht
      (by positivity) ⟨2, -(1+2*m), by push_cast; ring⟩
      (fun g hg1 hg2 => bez g _ _ (1 - 4*(8*r^2+13*r+5)) ((8*r^2+13*r+5)*(4*m+3))
        (by rw [hm2]; push_cast; ring) hg1 hg2)
    have hb : (s n ^ 2 - 2 * s n + 7) / 2 = 8*m^2+8*m+5 := by
      rw [hS]
      apply Nat.div_eq_of_eq_mul_left (by norm_num)
      have : 2*(4*m+3) ≤ (4*m+3)^2 := by nlinarith
      zify [this]; ring
    refine ⟨fun _ => by rw [hS]; exact div4a m, fun h => absurd hev h, c1, c2, c3, c4, c5, ?_,
      fun h => absurd hev h⟩
    intro _
    rw [c6, c7, c8, hb, c9, c10]; ring
  · have hn2 : n % 2 = 1 := by have := Nat.even_iff.not.mp hev; omega
    have hm2 := h1 hn2
    have ht : top n = 4*m^2+3*m+1 := by rw [top_val n m hS, if_neg hev]
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := core n m (4*m^2+3*m+1) hn hm hS ht
      (by positivity) ⟨1, -m, by push_cast; ring⟩
      (fun g hg1 hg2 => bez g _ _ (1 - 4*(8*r^2+3*r)) ((8*r^2+3*r)*(4*m+1))
        (by rw [hm2]; push_cast; ring) hg1 hg2)
    have hb : (s n ^ 2 - 4 * s n + 11) / 2 = 8*m^2+4*m+4 := by
      rw [hS]
      apply Nat.div_eq_of_eq_mul_left (by norm_num)
      have : 4*(4*m+3) ≤ (4*m+3)^2 := by nlinarith
      zify [this]; ring
    refine ⟨fun h => absurd h hev, fun _ => by rw [hS]; exact div4b m, c1, c2, c3, c4, c5,
      fun h => absurd h hev, ?_⟩
    intro _
    rw [c6, c7, c8, hb, c9, c10]; ring

end OMA.S_arxiv_2210_11354

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_11354.main :=
  OMA.S_arxiv_2210_11354.main_proof
