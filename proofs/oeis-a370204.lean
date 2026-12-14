import OMAStatements.S_oeis_a370204

open Nat Finset Int OMA.S_oeis_a370204

def K (k m : ℕ) : ℤ := ∑ j ∈ Icc 1 m, if j ∣ k then (1:ℤ) else 0

lemma Ksucc (k m : ℕ) : K k (m+1) = K k m + if (m+1) ∣ k then 1 else 0 := by
  unfold K
  rw [sum_Icc_succ_top (by omega)]

lemma T_succ (k J : ℕ) : A249223 k (J+1) = A249223 k J + (-1) ^ (J + 1 + 1) * A237048 k (J+1) := by
  unfold A249223
  rw [sum_Icc_succ_top (by omega)]

lemma even_iff (k i : ℕ) (hk : k % 2 = 1) (hi : i + 1 ≤ k) :
    (2*i+2) ∣ k - (2*i+2)/2 ↔ (i+1) ∣ k := by
  have h2 : (2*i+2)/2 = i+1 := by omega
  rw [h2]
  constructor
  · intro h
    have h3 : (i+1) ∣ k - (i+1) := dvd_trans ⟨2, by ring⟩ h
    have := dvd_add h3 (dvd_refl (i+1))
    rwa [Nat.sub_add_cancel hi] at this
  · rintro ⟨t, rfl⟩
    have ht : t % 2 = 1 := by
      rcases Nat.even_or_odd t with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · exfalso
        have : (i+1)*(r+r) = 2*((i+1)*r) := by ring
        omega
      · omega
    obtain ⟨r, rfl⟩ : ∃ r, t = 2*r+1 := ⟨t/2, by omega⟩
    refine ⟨r, ?_⟩
    have : (i+1)*(2*r+1) - (i+1) = (i+1)*(2*r) := by
      rw [mul_add, mul_one, Nat.add_sub_cancel]
    rw [this]; ring

lemma T_eq (k : ℕ) (hk : k % 2 = 1) : ∀ J, J ≤ 2*k → A249223 k J = K k J - K k (J/2) := by
  intro J
  induction J with
  | zero => intro _; simp [A249223, K]
  | succ J ih =>
    intro hJ
    rw [T_succ, ih (by omega)]
    rcases Nat.even_or_odd' J with ⟨i, rfl | rfl⟩
    · have e1 : (2*i+1)/2 = i := by omega
      have e2 : 2*i/2 = i := by omega
      rw [e1, e2, Ksucc]
      have : (2*i+1) % 2 = 1 := by omega
      simp only [A237048, this, if_true]
      have : (-1:ℤ)^(2*i+1+1) = 1 := by
        rw [show 2*i+1+1 = 2*(i+1) by ring, pow_mul]; norm_num
      rw [this]; ring
    · have e1 : (2*i+1+1)/2 = i+1 := by omega
      have e2 : (2*i+1)/2 = i := by omega
      rw [e1, e2, Ksucc k (2*i+1), Ksucc k i, show 2*i+1+1 = 2*i+2 by ring]
      have hnd : ¬ (2*i+2) ∣ k := by
        rintro ⟨t, rfl⟩
        have : (2*i+2)*t = 2*((i+1)*t) := by ring
        omega
      have : (2*i+2) % 2 = 0 := by omega
      simp only [A237048, this, hnd, if_false, even_iff k i hk (by omega)]
      have : (-1:ℤ)^(2*i+2+1) = -1 := by
        rw [show 2*i+2+1 = 2*(i+1)+1 by ring, pow_succ, pow_mul]; norm_num
      rw [this]
      split_ifs <;> simp_all <;> ring

lemma no_div (p e m : ℕ) (hp : p.Prime) (he : e % 2 = 1) (he3 : e < 3 * p)
    (hm1 : p < m) (hm2 : m < 3 * p) (hm3 : m < e) : ¬ m ∣ p * e := by
  intro hd
  rcases (coprime_or_dvd_of_prime hp m) with hc | ⟨t, rfl⟩
  · have hme : m ∣ e := hc.symm.dvd_of_dvd_mul_left hd
    obtain ⟨u, hu⟩ := hme
    rcases u with _ | _ | _ | u
    · omega
    · omega
    · omega
    · nlinarith
  · have hte : t ∣ e := Nat.dvd_of_mul_dvd_mul_left hp.pos hd
    obtain ⟨u, rfl⟩ := hte
    rcases t with _ | _ | _ | t
    · omega
    · omega
    · have : (0+1+1) * u = 2 * u := by ring
      omega
    · nlinarith

lemma key (n : ℕ) : ∃ k : ℕ, 1 ≤ k ∧ A368945 k = 2 * (n : ℤ) := by
  obtain ⟨p, hp1, hp⟩ := exists_infinite_primes (2*n+3)
  set D := 2*n+1 with hD
  set e := 2*p + D with he
  set k := p * e with hk
  have hp2 : p ≠ 2 := by omega
  have ho : p % 2 = 1 := by rcases Prime.eq_two_or_odd hp with h | h <;> omega
  have he2 : e % 2 = 1 := by omega
  have hko : k % 2 = 1 := by rw [hk, mul_mod, ho, he2]
  have hs1 : 4*p+1 ≤ Nat.sqrt (8*k+1) := by
    rw [Nat.le_sqrt]; rw [hk, he]; nlinarith
  have hs2 : Nat.sqrt (8*k+1) < 4*p+D+1 := by
    rw [Nat.sqrt_lt]; rw [hk, he]; nlinarith
  have hL1 : 2*p ≤ rowLen k := by unfold rowLen; omega
  have hL2 : rowLen k ≤ 2*p + n := by unfold rowLen; omega
  set L := rowLen k with hL
  have hk2 : 3 * p ≤ 2 * k := by rw [hk]; nlinarith
  have hpk : p ∣ k := ⟨e, rfl⟩
  have hc : ∀ m, p ≤ m → m ≤ L → K k m = K k (p-1) + 1 := by
    intro m hm
    induction m, hm using le_induction with
    | base =>
      intro _
      have : p = (p-1)+1 := by omega
      rw [this, Ksucc, ← this, if_pos hpk]
    | succ m hm ih =>
      intro hmL
      rw [Ksucc, ih (by omega), if_neg (no_div p e (m+1) hp he2 (by omega) (by omega) (by omega) (by omega))]
      ring
  have hT : ∀ J, J ≤ L → A249223 k J = K k J - K k (J/2) :=
    fun J hJ => T_eq k hko J (by omega)
  have hT0 : ∀ J, 2*p ≤ J → J ≤ L → A249223 k J = 0 := by
    intro J h1 h2
    rw [hT J h2, hc J (by omega) h2, hc (J/2) (by omega) (by omega)]
    ring
  have hT1 : A249223 k (2*p-1) = 1 := by
    rw [hT _ (by omega), hc _ (by omega) (by omega), show (2*p-1)/2 = p-1 by omega]
    ring
  have hlast : lastOne k = 2*p-1 := by
    unfold lastOne
    apply le_antisymm
    · apply Finset.sup_le
      intro j hj
      simp only [mem_filter, mem_Icc] at hj
      show j ≤ 2*p-1
      by_contra hcon
      have := hT0 j (by omega) hj.1.2
      rw [this] at hj
      exact absurd hj.2 (by norm_num)
    · have hmem : 2*p-1 ∈ (Icc 1 L).filter (fun j => A249223 k j = 1) := by
        simp only [mem_filter, mem_Icc]
        exact ⟨⟨by omega, by omega⟩, hT1⟩
      exact le_sup (f := id) hmem
  refine ⟨k, by rw [hk]; nlinarith, ?_⟩
  unfold A368945
  rw [if_pos (hT0 L hL1 le_rfl), hlast]
  have hcast : (((2*p-1 : ℕ) : ℚ) + 1) = 2 * (p : ℚ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast]
  have hkq : ((k : ℕ) : ℚ) = (p : ℚ) * (2 * p + 2 * n + 1) := by
    rw [hk, he, hD]; push_cast; ring
  rw [hkq]
  have hp0 : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have hx : ((p : ℚ) * (2 * p + 2 * n + 1) + 1) / (2 * p) - 2 * p / 2
      = (n : ℚ) + (p + 1) / (2 * p) := by
    field_simp; ring
  rw [hx]
  have hp1q : (1 : ℚ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hceil : ⌈(n : ℚ) + (p + 1) / (2 * p)⌉ = (n : ℤ) + 1 := by
    rw [Int.ceil_eq_iff]
    constructor
    · push_cast
      have : 0 < ((p:ℚ) + 1) / (2 * p) := by positivity
      linarith
    · push_cast
      have : ((p:ℚ) + 1) / (2 * p) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      linarith
  rw [hceil]; ring

theorem final (n : ℕ) : a n ≠ -1 := by
  unfold a
  rw [dif_pos (key n)]
  have := natCast_nonneg (Nat.find (key n))
  omega


theorem OMA.solution : type_of% @OMA.S_oeis_a370204.main := by
  exact final
