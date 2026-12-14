import OMAStatements.S_oeis_a259663

namespace OMA.SolA259663

open OMA.S_oeis_a259663

lemma v2 (a o : ℕ) (ho : o % 2 = 1) : padicValNat 2 (2 ^ a * o) = a := by
  have h1 : padicValNat 2 (2 ^ a * o) = padicValNat 2 (2 ^ a) + padicValNat 2 o :=
    padicValNat.mul (by positivity) (by omega)
  rw [h1, padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by omega), Nat.add_zero]

lemma red_eq (x a o : ℕ) (ho : o % 2 = 1) (h : 3 * x + 1 = 2 ^ a * o) :
    red x = o ∧ padicValNat 2 (3 * x + 1) = a := by
  have hv : padicValNat 2 (3 * x + 1) = a := by rw [h, v2 a o ho]
  refine ⟨?_, hv⟩
  unfold red
  rw [hv, h, Nat.mul_div_cancel_left _ (by positivity)]

lemma R_succ (S i : ℕ) : R S (i + 1) = red (R S i) := by
  unfold R
  exact Function.iterate_succ_apply' _ _ _

lemma chain (S m q : ℕ) (hq : q % 2 = 1) (hSq : S + 1 = 2 ^ m * q) :
    ∀ j, j < m → R S j + 1 = 3 ^ j * 2 ^ (m - j) * q := by
  intro j
  induction j with
  | zero =>
    intro _
    show S + 1 = _
    simp [hSq]
  | succ j ih =>
    intro hj
    have ih' := ih (by omega)
    obtain ⟨e, he⟩ : ∃ e, m - j = e + 2 := ⟨m - j - 2, by omega⟩
    have he' : m - (j + 1) = e + 1 := by omega
    rw [he] at ih'
    rw [he']
    obtain ⟨N, hN⟩ : ∃ N, N = 3 ^ j * 2 ^ e * q := ⟨_, rfl⟩
    have hpos : 0 < N := by
      have : 0 < q := by omega
      rw [hN]; positivity
    have hx : R S j + 1 = 4 * N := by rw [ih', hN]; ring
    have hred := red_eq (R S j) 1 (6 * N - 1) (by omega) (by rw [pow_one]; omega)
    rw [R_succ, hred.1]
    have : 3 ^ (j + 1) * 2 ^ (e + 1) * q = 6 * N := by rw [hN]; ring
    omega

lemma classify (S m q : ℕ) (hq : q % 2 = 1) (hm : 1 ≤ m) (hSq : S + 1 = 2 ^ m * q)
    (hS1 : 1 < S) :
    ∃ b o, o % 2 = 1 ∧ 1 ≤ b ∧ 3 ^ m * q - 1 = 2 ^ b * o ∧
      ∀ n k, InClass n k S ↔ (k = m ∧ n = b + 1) := by
  have hc := chain S m q hq hSq
  obtain ⟨M, hM⟩ : ∃ M, M = 3 ^ (m - 1) * q := ⟨_, rfl⟩
  have hP : R S (m - 1) + 1 = 2 * M := by
    rw [hc (m - 1) (by omega), hM]
    have : m - (m - 1) = 1 := by omega
    rw [this]; ring
  have hXM : 3 ^ m * q = 3 * M := by
    rw [hM]
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel, pow_succ]
    ring
  have hModd : M % 2 = 1 := by
    rw [hM, Nat.mul_mod, Nat.pow_mod]; norm_num [hq]
  have hM2 : 2 ≤ M := by
    rcases Nat.lt_or_ge m 2 with h | h
    · have h1 : m = 1 := by omega
      subst h1
      simp only [Nat.sub_self, pow_zero, one_mul] at hM
      simp only [pow_one] at hSq
      omega
    · have h3 : 3 ≤ 3 ^ (m - 1) := by
        calc 3 = 3 ^ 1 := by norm_num
          _ ≤ 3 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 1 ≤ q := by omega
      rw [hM]; nlinarith
  obtain ⟨b, o, hoodd, hbo⟩ := Nat.exists_eq_two_pow_mul_odd (n := 3 * M - 1) (by omega)
  have ho : o % 2 = 1 := Nat.odd_iff.mp hoodd
  have hb1 : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · subst h; simp only [pow_zero, one_mul] at hbo; omega
    · exact h
  have h3P : 3 * R S (m - 1) + 1 = 2 ^ (b + 1) * o := by
    have e : 2 ^ (b + 1) * o = 2 * (2 ^ b * o) := by ring
    rw [e, ← hbo]; omega
  have hred := red_eq _ (b + 1) o ho h3P
  have hRm : R S m = o := by
    have := R_succ S (m - 1)
    rw [Nat.sub_add_cancel hm] at this
    rw [this, hred.1]
  have hdrop : o < R S (m - 1) := by
    have h2b : 2 ≤ 2 ^ b := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb1
    have : 2 * o ≤ 2 ^ b * o := Nat.mul_le_mul_right _ h2b
    omega
  have mono : ∀ i, 1 ≤ i → i < m → R S (i - 1) ≤ R S i := by
    intro i hi1 him
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    have h1 := hc i' (by omega)
    have h2 := hc (i' + 1) him
    have e : m - i' = (m - (i' + 1)) + 1 := by omega
    rw [e, pow_succ] at h1
    rw [pow_succ] at h2
    simp only [Nat.add_sub_cancel]
    obtain ⟨A, hA⟩ : ∃ A, A = 3 ^ i' * 2 ^ (m - (i' + 1)) * q := ⟨_, rfl⟩
    have e1 : R S i' + 1 = 2 * A := by rw [h1, hA]; ring
    have e2 : R S (i' + 1) + 1 = 3 * A := by rw [h2, hA]; ring
    omega
  refine ⟨b, o, ho, hb1, by rw [hXM]; exact hbo, fun n k => ⟨?_, ?_⟩⟩
  · rintro ⟨hk1, hmono, hdr, hv⟩
    have hkm : k = m := by
      rcases lt_trichotomy k m with h | h | h
      · have := mono k hk1 h; omega
      · exact h
      · have := hmono m hm h; omega
    refine ⟨hkm, ?_⟩
    rw [← hv, hkm, hred.2]
  · rintro ⟨rfl, rfl⟩
    exact ⟨hm, mono, by omega, hred.2⟩

lemma bmod (X b o : ℕ) (ho : o % 2 = 1) (hb : 1 ≤ b) (h : X - 1 = 2 ^ b * o) (hX : 1 ≤ X) :
    (b = 1 ↔ X % 4 = 3) ∧ (b = 2 ↔ X % 8 = 5) := by
  obtain h1 | h2 | h3 : b = 1 ∨ b = 2 ∨ 3 ≤ b := by omega
  · subst h1
    simp only [pow_one] at h
    refine ⟨⟨fun _ => by omega, fun _ => rfl⟩, ⟨fun h' => by omega, fun h' => by omega⟩⟩
  · subst h2
    norm_num at h
    refine ⟨⟨fun h' => by omega, fun h' => by omega⟩, ⟨fun _ => by omega, fun _ => rfl⟩⟩
  · obtain ⟨b', rfl⟩ : ∃ b', b = b' + 3 := ⟨b - 3, by omega⟩
    have e : 2 ^ (b' + 3) * o = 8 * (2 ^ b' * o) := by ring
    rw [e] at h
    refine ⟨⟨fun h' => by omega, fun h' => by omega⟩, ⟨fun h' => by omega, fun h' => by omega⟩⟩

lemma modT (S m q k B c : ℕ) (hq : q % 2 = 1) (hSq : S + 1 = 2 ^ m * q) (hB : B % 2 = 0)
    (hc : c % 2 = 1) (hcB : c < B) :
    S % (B * 2 ^ k) = c * 2 ^ k - 1 ↔ (k = m ∧ q % B = c) := by
  have hpk : 0 < 2 ^ k := by positivity
  have hck : 1 ≤ c * 2 ^ k := by
    have : 1 ≤ c := by omega
    nlinarith
  have hlt : c * 2 ^ k < B * 2 ^ k := by nlinarith
  constructor
  · intro h
    have hd := Nat.div_add_mod S (B * 2 ^ k)
    rw [h] at hd
    obtain ⟨t, ht⟩ : ∃ t, t = S / (B * 2 ^ k) := ⟨_, rfl⟩
    rw [← ht] at hd
    have e : 2 ^ k * (B * t + c) = B * 2 ^ k * t + c * 2 ^ k := by ring
    have hS2 : 2 ^ m * q = 2 ^ k * (B * t + c) := by omega
    have hodd : (B * t + c) % 2 = 1 := by
      rw [Nat.add_mod, Nat.mul_mod, hB]; omega
    have hmk : m = k := by
      have := congrArg (padicValNat 2) hS2
      rwa [v2 m q hq, v2 k _ hodd] at this
    subst hmk
    refine ⟨rfl, ?_⟩
    have hqe : q = B * t + c := Nat.eq_of_mul_eq_mul_left hpk hS2
    rw [hqe, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hcB]
  · rintro ⟨rfl, hqB⟩
    have hd := Nat.div_add_mod q B
    rw [hqB] at hd
    obtain ⟨t, ht⟩ : ∃ t, t = q / B := ⟨_, rfl⟩
    rw [← ht] at hd
    have e : 2 ^ k * (B * t + c) = B * 2 ^ k * t + c * 2 ^ k := by ring
    have hS' : S = (c * 2 ^ k - 1) + B * 2 ^ k * t := by
      rw [← hd] at hSq
      omega
    rw [hS', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

lemma p4 (m : ℕ) : 3 ^ m % 4 = if m % 2 = 1 then 3 else 1 := by
  obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' m
  · rw [if_neg (by omega), pow_mul, Nat.pow_mod]; norm_num
  · rw [if_pos (by omega), pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num

lemma p8 (m : ℕ) : 3 ^ m % 8 = if m % 2 = 1 then 3 else 1 := by
  obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' m
  · rw [if_neg (by omega), pow_mul, Nat.pow_mod]; norm_num
  · rw [if_pos (by omega), pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num

lemma iff_aux {P Q R : Prop} (h : R → (P ↔ Q)) : (R ∧ P) ↔ (R ∧ Q) :=
  ⟨fun ⟨r, p⟩ => ⟨r, (h r).1 p⟩, fun ⟨r, q⟩ => ⟨r, (h r).2 q⟩⟩

theorem main' : ∀ k : ℕ, 1 ≤ k → ∀ S : ℕ, Odd S → 1 < S →
    (InClass 2 k S ↔ S % 2 ^ (2 + k) = T2 k) ∧ (InClass 3 k S ↔ S % 2 ^ (3 + k) = T3 k) := by
  intro k hk S hS hS1
  obtain ⟨m, q, hqodd, hSq⟩ := Nat.exists_eq_two_pow_mul_odd (n := S + 1) (by omega)
  have hq : q % 2 = 1 := Nat.odd_iff.mp hqodd
  have hSo : S % 2 = 1 := Nat.odd_iff.mp hS
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp only [pow_zero, one_mul] at hSq; omega
    · exact h
  obtain ⟨b, o, ho, hb1, hbo, hcl⟩ := classify S m q hq hm hSq hS1
  have hX : 1 ≤ 3 ^ m * q := by
    have : 0 < q := by omega
    have : 0 < 3 ^ m * q := by positivity
    omega
  have hbm := bmod (3 ^ m * q) b o ho hb1 hbo hX
  have h4 := p4 m
  have h8 := p8 m
  have hq4 : (3 ^ m * q) % 4 = ((3 ^ m % 4) * (q % 4)) % 4 := Nat.mul_mod _ _ _
  have hq8 : (3 ^ m * q) % 8 = ((3 ^ m % 8) * (q % 8)) % 8 := Nat.mul_mod _ _ _
  rw [hcl, hcl, show (2 : ℕ) ^ (2 + k) = 4 * 2 ^ k by rw [pow_add]; norm_num,
    show (2 : ℕ) ^ (3 + k) = 8 * 2 ^ k by rw [pow_add]; norm_num, T2, T3]
  by_cases hk2 : k % 2 = 1
  · rw [if_pos hk2, if_pos hk2, show 2 ^ k - 1 = 1 * 2 ^ k - 1 by rw [one_mul],
      modT S m q k 4 1 hq hSq (by norm_num) (by norm_num) (by norm_num),
      modT S m q k 8 7 hq hSq (by norm_num) (by norm_num) (by norm_num)]
    constructor
    · apply iff_aux
      intro hkm
      subst hkm
      rw [if_pos hk2] at h4
      rw [h4] at hq4
      constructor
      · intro h; have := hbm.1.1 (by omega); omega
      · intro h; have := hbm.1.2 (by omega); omega
    · apply iff_aux
      intro hkm
      subst hkm
      rw [if_pos hk2] at h8
      rw [h8] at hq8
      constructor
      · intro h; have := hbm.2.1 (by omega); omega
      · intro h; have := hbm.2.2 (by omega); omega
  · rw [if_neg hk2, if_neg hk2,
      modT S m q k 4 3 hq hSq (by norm_num) (by norm_num) (by norm_num),
      modT S m q k 8 5 hq hSq (by norm_num) (by norm_num) (by norm_num)]
    constructor
    · apply iff_aux
      intro hkm
      subst hkm
      rw [if_neg hk2] at h4
      rw [h4] at hq4
      constructor
      · intro h; have := hbm.1.1 (by omega); omega
      · intro h; have := hbm.1.2 (by omega); omega
    · apply iff_aux
      intro hkm
      subst hkm
      rw [if_neg hk2] at h8
      rw [h8] at hq8
      constructor
      · intro h; have := hbm.2.1 (by omega); omega
      · intro h; have := hbm.2.2 (by omega); omega

end OMA.SolA259663

theorem OMA.solution : type_of% @OMA.S_oeis_a259663.main := OMA.SolA259663.main'
