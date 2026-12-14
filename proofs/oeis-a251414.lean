import OMAStatements.S_oeis_a251414

open OMA.S_oeis_a251414

/-- The sequence A251413 indexed from 0: `s 0 = 1`, `s 1 = 3`, `s 2 = 5`, and `s (k + 3)` is the
term chosen after the first `k + 3` terms. -/
noncomputable def OMA.s (j : ℕ) : ℕ := (terms j).reverse.getD j 0


lemma OMA.terms_length : ∀ k, (terms k).length = k + 3
  | 0 => rfl
  | k + 1 => by simp [terms, OMA.terms_length k]

lemma OMA.terms_rev_succ (k : ℕ) :
    (terms (k + 1)).reverse = (terms k).reverse ++ [next (terms k)] := by
  simp [terms]

lemma OMA.terms_stable (i k : ℕ) (hi : i < k + 3) :
    ∀ k', k ≤ k' → (terms k').reverse.getD i 0 = (terms k).reverse.getD i 0 := by
  intro k' hk
  induction k', hk using Nat.le_induction with
  | base => rfl
  | succ k' hk ih =>
    rw [OMA.terms_rev_succ, List.getD_append _ _ _ _ (by simp [OMA.terms_length]; omega), ih]

lemma OMA.terms_getD (k i : ℕ) (hi : i < k + 3) : (terms k).reverse.getD i 0 = OMA.s i := by
  unfold OMA.s
  rcases le_total i k with h | h
  · rw [OMA.terms_stable i i (by omega) k h]
  · rw [OMA.terms_stable i k hi i h]

lemma OMA.s_zero : OMA.s 0 = 1 := by
  rw [← OMA.terms_getD 0 0 (by omega)]; simp [terms]

lemma OMA.s_one : OMA.s 1 = 3 := by
  rw [← OMA.terms_getD 0 1 (by omega)]; simp [terms]

lemma OMA.s_two : OMA.s 2 = 5 := by
  rw [← OMA.terms_getD 0 2 (by omega)]; simp [terms]

lemma OMA.s_succ3 (k : ℕ) : OMA.s (k + 3) = next (terms k) := by
  rw [← OMA.terms_getD (k + 1) (k + 3) (by omega), OMA.terms_rev_succ,
    List.getD_append_right _ _ _ _ (by simp [OMA.terms_length])]
  simp [OMA.terms_length]

lemma OMA.terms_headD : ∀ k, (terms k).headD 0 = OMA.s (k + 2)
  | 0 => by simp [terms, OMA.s_two]
  | k + 1 => by simp [terms, OMA.s_succ3]

lemma OMA.terms_getD_one : ∀ k, (terms k).getD 1 0 = OMA.s (k + 1)
  | 0 => by simp [terms, OMA.s_one]
  | k + 1 => by
    rw [terms, List.getD_cons_succ, ← OMA.terms_headD k]
    cases terms k <;> simp

lemma OMA.mem_terms (k m : ℕ) : m ∈ terms k ↔ ∃ j, j < k + 3 ∧ OMA.s j = m := by
  rw [← List.mem_reverse, List.mem_iff_getElem]
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hj' : j < k + 3 := by simpa [OMA.terms_length] using hj
    exact ⟨j, hj', by rw [← OMA.terms_getD k j hj', List.getD_eq_getElem]⟩
  · rintro ⟨j, hj, rfl⟩
    have hj' : j < (terms k).reverse.length := by simp [OMA.terms_length, hj]
    exact ⟨j, hj', by rw [← OMA.terms_getD k j hj, List.getD_eq_getElem]⟩

/-- The candidate set at step `k`, in terms of the sequence. -/
lemma OMA.cand_iff (k m : ℕ) :
    m ∈ {m : ℕ | Odd m ∧ m ∉ terms k ∧ 1 < Nat.gcd m ((terms k).getD 1 0) ∧
      Nat.gcd m ((terms k).headD 0) = 1} ↔
    Odd m ∧ (∀ j, j < k + 3 → OMA.s j ≠ m) ∧ 1 < Nat.gcd m (OMA.s (k + 1)) ∧
      Nat.gcd m (OMA.s (k + 2)) = 1 := by
  simp only [Set.mem_ofPred_eq, OMA.mem_terms, OMA.terms_getD_one, OMA.terms_headD]
  simp only [not_exists, not_and]

lemma OMA.cand_nonempty (k : ℕ) (h1 : Odd (OMA.s (k + 1))) (h2 : Odd (OMA.s (k + 2)))
    (h3 : 1 < OMA.s (k + 1)) (h4 : Nat.gcd (OMA.s (k + 2)) (OMA.s (k + 1)) = 1) :
    {m : ℕ | Odd m ∧ m ∉ terms k ∧ 1 < Nat.gcd m ((terms k).getD 1 0) ∧
      Nat.gcd m ((terms k).headD 0) = 1}.Nonempty := by
  obtain ⟨r, hr, hrp⟩ := Nat.exists_infinite_primes ((terms k).sum + 3)
  refine ⟨OMA.s (k + 1) * r, ?_⟩
  have hbig : ∀ x ∈ terms k, x < r := fun x hx =>
    lt_of_le_of_lt (List.le_sum_of_mem hx) (by omega)
  have hmem2 : OMA.s (k + 2) ∈ terms k := (OMA.mem_terms k _).2 ⟨k + 2, by omega, rfl⟩
  rw [OMA.cand_iff]
  refine ⟨h1.mul (hrp.odd_of_ne_two (by omega)), ?_, ?_, ?_⟩
  · intro j hj heq
    have hx := hbig _ ((OMA.mem_terms k _).2 ⟨j, hj, rfl⟩)
    rw [heq] at hx
    have : r ≤ OMA.s (k + 1) * r := Nat.le_mul_of_pos_left r (by omega)
    omega
  · rw [Nat.gcd_mul_right_left]; exact h3
  · apply Nat.Coprime.mul_left
    · rw [Nat.Coprime, Nat.gcd_comm]; exact h4
    · refine (Nat.Prime.coprime_iff_not_dvd hrp).2 fun hd => ?_
      have := Nat.le_of_dvd (h2.pos) hd
      have := hbig _ hmem2
      omega

lemma OMA.step (k : ℕ) : Odd (OMA.s (k + 1)) ∧ Odd (OMA.s (k + 2)) ∧ 1 < OMA.s (k + 1) ∧
    1 < OMA.s (k + 2) ∧ Nat.gcd (OMA.s (k + 2)) (OMA.s (k + 1)) = 1 ∧
    (Odd (OMA.s (k + 3)) ∧ (∀ j, j < k + 3 → OMA.s j ≠ OMA.s (k + 3)) ∧
      1 < Nat.gcd (OMA.s (k + 3)) (OMA.s (k + 1)) ∧
      Nat.gcd (OMA.s (k + 3)) (OMA.s (k + 2)) = 1) := by
  induction k with
  | zero =>
    have h := OMA.cand_nonempty 0 (by rw [OMA.s_one]; decide) (by rw [OMA.s_two]; decide)
      (by rw [OMA.s_one]; norm_num) (by rw [OMA.s_one, OMA.s_two]; norm_num)
    have hm := Nat.sInf_mem h
    rw [OMA.cand_iff, ← next, ← OMA.s_succ3] at hm
    refine ⟨by rw [OMA.s_one]; decide, by rw [OMA.s_two]; decide, by rw [OMA.s_one]; norm_num,
      by rw [OMA.s_two]; norm_num, by rw [OMA.s_one, OMA.s_two]; norm_num, hm⟩
  | succ k ih =>
    obtain ⟨_, h2, _, h4, _, h6, _, h8, h9⟩ := ih
    have hpos : 1 < OMA.s (k + 3) := lt_of_lt_of_le h8 (Nat.gcd_le_left _ h6.pos)
    have h := OMA.cand_nonempty (k + 1) h2 h6 h4 h9
    have hm := Nat.sInf_mem h
    rw [OMA.cand_iff, ← next, ← OMA.s_succ3] at hm
    exact ⟨h2, h6, h4, hpos, h9, hm⟩

lemma OMA.s_odd : ∀ n, Odd (OMA.s n)
  | 0 => by rw [OMA.s_zero]; decide
  | 1 => by rw [OMA.s_one]; decide
  | 2 => by rw [OMA.s_two]; decide
  | k + 3 => (OMA.step k).2.2.2.2.2.1

lemma OMA.s_lt_ne (i j : ℕ) (h : i < j) : OMA.s i ≠ OMA.s j := by
  rcases Nat.lt_or_ge j 3 with hj | hj
  · interval_cases j <;> interval_cases i <;> simp [OMA.s_zero, OMA.s_one, OMA.s_two]
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 3 := ⟨j - 3, by omega⟩
    exact (OMA.step k).2.2.2.2.2.2.1 i h

lemma OMA.s_inj : Function.Injective OMA.s := by
  intro i j h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact absurd h (OMA.s_lt_ne i j hij)
  · exact hij
  · exact absurd h.symm (OMA.s_lt_ne j i hij)

lemma OMA.s_cop : ∀ n, Nat.gcd (OMA.s (n + 1)) (OMA.s n) = 1
  | 0 => by rw [OMA.s_zero, OMA.s_one]; norm_num
  | 1 => by rw [OMA.s_one, OMA.s_two]; norm_num
  | k + 2 => (OMA.step k).2.2.2.2.2.2.2.2

lemma OMA.s_share : ∀ n, 1 < Nat.gcd (OMA.s (n + 3)) (OMA.s (n + 1)) :=
  fun n => (OMA.step n).2.2.2.2.2.2.2.1

lemma OMA.s_min : ∀ n m, Odd m → (∀ j, j < n + 3 → OMA.s j ≠ m) →
    1 < Nat.gcd m (OMA.s (n + 1)) → Nat.gcd m (OMA.s (n + 2)) = 1 → OMA.s (n + 3) ≤ m := by
  intro n m h1 h2 h3 h4
  rw [OMA.s_succ3]
  exact Nat.sInf_le ((OMA.cand_iff n m).2 ⟨h1, h2, h3, h4⟩)

lemma OMA.b_succ : ∀ j, b (j + 1) = OMA.s j := by
  intro j
  simp only [b, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
  exact OMA.terms_getD (j + 1) j (by omega)
/-- The hypotheses of `OMA.yellow`, bundled. -/
structure OMA.Y_H (s : ℕ → ℕ) : Prop where
  h0 : s 0 = 1
  h1 : s 1 = 3
  h2 : s 2 = 5
  hodd : ∀ n, Odd (s n)
  hinj : Function.Injective s
  hcop : ∀ n, Nat.gcd (s (n + 1)) (s n) = 1
  hshare : ∀ n, 1 < Nat.gcd (s (n + 3)) (s (n + 1))
  hmin : ∀ n m, Odd m → (∀ j, j < n + 3 → s j ≠ m) →
    1 < Nat.gcd m (s (n + 1)) → Nat.gcd m (s (n + 2)) = 1 → s (n + 3) ≤ m

lemma OMA.Y_one_lt_gcd {a b g : ℕ} (hg : g.Prime) (ha : g ∣ a) (hb : g ∣ b) (ha0 : 0 < a) :
    1 < Nat.gcd a b :=
  lt_of_lt_of_le hg.one_lt (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ ha0) (Nat.dvd_gcd ha hb))

lemma OMA.Y_not_dvd {a b g : ℕ} (hg : g.Prime) (ha : g ∣ a) (h : Nat.gcd b a = 1) : ¬ g ∣ b := by
  intro hb
  have := Nat.dvd_gcd hb ha
  rw [h] at this
  exact hg.one_lt.ne' (Nat.dvd_one.1 this)

lemma OMA.Y_sum_le (s : ℕ → ℕ) {j N : ℕ} (hj : j < N) : s j ≤ ∑ i ∈ Finset.range N, s i :=
  Finset.single_le_sum (fun i _ => Nat.zero_le (s i)) (Finset.mem_range.2 hj)

/-- Step A: terms have arbitrarily large prime factors. -/
lemma OMA.Y_A {s : ℕ → ℕ} (H : OMA.Y_H s) (B : ℕ) : ∃ q, q.Prime ∧ B < q ∧ ∃ i, q ∣ s i := by
  by_contra hcon
  simp only [not_exists, not_and] at hcon
  obtain ⟨r, hr, hrp⟩ := Nat.exists_infinite_primes (B + 3)
  have hrnd : ∀ i, ¬ r ∣ s i := hcon r hrp (by omega)
  have hbound : ∀ n, s (n + 3) ≤ r * B := by
    intro n
    have h1ne : s (n + 1) ≠ 1 := by
      intro h
      have := H.hinj (h.trans H.h0.symm)
      omega
    obtain ⟨g, hg, hgd⟩ := Nat.exists_prime_and_dvd h1ne
    have hgB : g ≤ B := by
      by_contra hgt
      exact hcon g hg (by omega) (n + 1) hgd
    have hrodd : Odd r := hrp.odd_of_ne_two (by omega)
    have hgodd : Odd g := Odd.of_dvd_nat (H.hodd (n + 1)) hgd
    have hnt : ∀ j, j < n + 3 → s j ≠ r * g := by
      intro j _ hj
      apply hrnd j
      rw [hj]
      exact dvd_mul_right r g
    have hsh : 1 < Nat.gcd (r * g) (s (n + 1)) :=
      OMA.Y_one_lt_gcd hg (dvd_mul_left g r) hgd (Nat.mul_pos hrp.pos hg.pos)
    have hcp : Nat.gcd (r * g) (s (n + 2)) = 1 :=
      Nat.Coprime.mul_left ((Nat.Prime.coprime_iff_not_dvd hrp).2 (hrnd _))
        ((Nat.Prime.coprime_iff_not_dvd hg).2 (OMA.Y_not_dvd hg hgd (H.hcop (n + 1))))
    exact (H.hmin n (r * g) (hrodd.mul hgodd) hnt hsh hcp).trans (Nat.mul_le_mul_left r hgB)
  have hfin : (Set.range s).Finite := by
    apply (Set.finite_Iic (r * B + 5)).subset
    rintro _ ⟨n, rfl⟩
    simp only [Set.mem_Iic]
    rcases n with _ | _ | _ | n
    · rw [H.h0]; omega
    · rw [H.h1]; omega
    · rw [H.h2]; omega
    · exact (hbound n).trans (by omega)
  exact Set.infinite_range_of_injective H.hinj hfin

/-- Steps B and C: every odd prime divides terms of arbitrarily large index. -/
lemma OMA.Y_C {s : ℕ → ℕ} (H : OMA.Y_H s) {p : ℕ} (hp : p.Prime) (hpo : Odd p) (N : ℕ) :
    ∃ n, N ≤ n ∧ p ∣ s n := by
  by_contra hcon
  simp only [not_exists, not_and] at hcon
  have hsM : ∀ j, j < N + 3 → s j ≤ ∑ i ∈ Finset.range (N + 3), s i :=
    fun j hj => OMA.Y_sum_le s hj
  have hM0 : (∑ i ∈ Finset.range (N + 3), s i) ≠ 0 := by
    have := hsM 1 (by omega)
    rw [H.h1] at this
    omega
  have hpM : (∑ i ∈ Finset.range (N + 3), s i) < p ^ (∑ i ∈ Finset.range (N + 3), s i) :=
    Nat.lt_pow_self hp.one_lt
  obtain ⟨q, hq, hqB, i, hqi⟩ :=
    OMA.Y_A H (p ^ (∑ i ∈ Finset.range (N + 3), s i) + ∑ i ∈ Finset.range (N + 3), s i)
  have hex : ∃ i, q ∣ s i := ⟨i, hqi⟩
  classical
  obtain ⟨n0, hn0, hlt⟩ : ∃ n0, q ∣ s n0 ∧ ∀ j, j < n0 → ¬ q ∣ s j :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
  have hn0ge : N + 3 ≤ n0 := by
    by_contra h
    have := Nat.le_of_dvd (H.hodd n0).pos hn0
    have := hsM n0 (by omega)
    omega
  obtain ⟨n, rfl⟩ : ∃ n, n0 = n + 3 := ⟨n0 - 3, by omega⟩
  obtain ⟨k, hk⟩ := hn0
  have hkpos : 0 < k := by
    apply Nat.pos_of_ne_zero
    rintro rfl
    have := (H.hodd (n + 3)).pos
    rw [hk, mul_zero] at this
    omega
  obtain ⟨g, hg, hg3, hg1⟩ : ∃ g, g.Prime ∧ g ∣ s (n + 3) ∧ g ∣ s (n + 1) := by
    obtain ⟨g, hg, hgd⟩ := Nat.exists_prime_and_dvd (H.hshare n).ne'
    exact ⟨g, hg, hgd.trans (Nat.gcd_dvd_left _ _), hgd.trans (Nat.gcd_dvd_right _ _)⟩
  have hgq : g ≠ q := by
    rintro rfl
    exact hlt (n + 1) (by omega) hg1
  have hgk : g ∣ k := by
    rw [hk] at hg3
    rcases (Nat.Prime.dvd_mul hg).1 hg3 with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hg hq).1 h) hgq
    · exact h
  have hkd : k ∣ s (n + 3) := ⟨q, by rw [hk, mul_comm]⟩
  have hodd : Odd (p ^ (∑ i ∈ Finset.range (N + 3), s i) * k) :=
    hpo.pow.mul (Odd.of_dvd_nat (H.hodd (n + 3)) hkd)
  have hnt : ∀ j, j < n + 3 → s j ≠ p ^ (∑ i ∈ Finset.range (N + 3), s i) * k := by
    intro j hj hje
    by_cases hjN : N ≤ j
    · apply hcon j hjN
      rw [hje]
      exact Dvd.dvd.mul_right (dvd_pow_self p hM0) k
    · have h1 := hsM j (by omega)
      have h2 : p ^ (∑ i ∈ Finset.range (N + 3), s i) ≤
          p ^ (∑ i ∈ Finset.range (N + 3), s i) * k := Nat.le_mul_of_pos_right _ hkpos
      omega
  have hsh : 1 < Nat.gcd (p ^ (∑ i ∈ Finset.range (N + 3), s i) * k) (s (n + 1)) :=
    OMA.Y_one_lt_gcd hg (Dvd.dvd.mul_left hgk _) hg1 (Nat.mul_pos (Nat.pow_pos hp.pos) hkpos)
  have hcp : Nat.gcd (p ^ (∑ i ∈ Finset.range (N + 3), s i) * k) (s (n + 2)) = 1 :=
    Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 (hcon (n + 2) (by omega))))
      (Nat.Coprime.coprime_dvd_left hkd (H.hcop (n + 2)))
  have hle := H.hmin n _ hodd hnt hsh hcp
  have hlt2 : p ^ (∑ i ∈ Finset.range (N + 3), s i) * k < q * k :=
    Nat.mul_lt_mul_of_pos_right (by omega) hkpos
  rw [hk] at hle
  exact absurd hle (not_le.2 hlt2)

/-- Every value is eventually exceeded for good. -/
lemma OMA.Y_large {s : ℕ → ℕ} (H : OMA.Y_H s) (m : ℕ) : ∃ N, ∀ j, N ≤ j → m < s j := by
  have hfin : (s ⁻¹' Set.Iic m).Finite := Set.Finite.preimage H.hinj.injOn (Set.finite_Iic m)
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine ⟨N + 1, fun j hj => ?_⟩
  by_contra h
  have := hN (show j ∈ s ⁻¹' Set.Iic m from not_lt.1 h)
  omega

/-- An odd non-term that shares a factor with a late term shares one with the next term. -/
lemma OMA.Y_prop {s : ℕ → ℕ} (H : OMA.Y_H s) {m N : ℕ} (hm : Odd m) (hnt : ∀ j, s j ≠ m)
    (hN : ∀ j, N ≤ j → m < s j) (j : ℕ) (hj : N ≤ j + 1) (h : 1 < Nat.gcd m (s (j + 1))) :
    1 < Nat.gcd m (s (j + 2)) := by
  by_contra hc
  have h1 : Nat.gcd m (s (j + 2)) = 1 := by
    have := Nat.gcd_pos_of_pos_left (s (j + 2)) hm.pos
    omega
  have := H.hmin j m hm (fun i _ => hnt i) h h1
  have := hN (j + 3) (by omega)
  omega

/-- Step D: every odd prime is a term. -/
lemma OMA.Y_D {s : ℕ → ℕ} (H : OMA.Y_H s) {p : ℕ} (hp : p.Prime) (hpo : Odd p) :
    ∃ n, s n = p := by
  by_contra hcon
  simp only [not_exists] at hcon
  obtain ⟨N, hN⟩ := OMA.Y_large H p
  obtain ⟨n, hn, hpd⟩ := OMA.Y_C H hp hpo (N + 1)
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have h1 : 1 < Nat.gcd p (s (j + 1)) := by
    rw [Nat.gcd_eq_left hpd]
    exact hp.one_lt
  have h2 := OMA.Y_prop H hpo hcon hN j (by omega) h1
  have hd : p ∣ s (j + 2) := by
    rcases (Nat.dvd_prime hp).1 (Nat.gcd_dvd_left p (s (j + 2))) with h | h
    · omega
    · rw [← h]
      exact Nat.gcd_dvd_right _ _
  exact OMA.Y_not_dvd hp hpd (H.hcop (j + 1)) hd

/-- Step E: every odd number is a term. -/
lemma OMA.Y_E {s : ℕ → ℕ} (H : OMA.Y_H s) (m : ℕ) (hm : Odd m) : ∃ n, s n = m := by
  by_cases hm1 : m = 1
  · exact ⟨0, hm1 ▸ H.h0⟩
  by_contra hcon
  simp only [not_exists] at hcon
  obtain ⟨N, hN⟩ := OMA.Y_large H m
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
  obtain ⟨n, hn, hpd⟩ := OMA.Y_C H hp (Odd.of_dvd_nat hm hpm) (N + 1)
  have hall : ∀ i, n ≤ i → 1 < Nat.gcd m (s i) := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact OMA.Y_one_lt_gcd hp hpm hpd hm.pos
    | succ i hi ih =>
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      exact OMA.Y_prop H hm hcon hN i' (by omega) ih
  obtain ⟨q, hqge, hq⟩ := Nat.exists_infinite_primes (m + (∑ i ∈ Finset.range n, s i) + 3)
  obtain ⟨j, hj⟩ := OMA.Y_D H hq (hq.odd_of_ne_two (by omega))
  have hjn : n ≤ j := by
    by_contra h
    have := OMA.Y_sum_le s (not_le.1 h)
    omega
  have hg := hall j hjn
  rw [hj] at hg
  rcases (Nat.dvd_prime hq).1 (Nat.gcd_dvd_right m q) with h | h
  · omega
  · have hqm : q ∣ m := by
      rw [← h]
      exact Nat.gcd_dvd_left m q
    have := Nat.le_of_dvd hm.pos hqm
    omega

theorem OMA.yellow (s : ℕ → ℕ) (h0 : s 0 = 1) (h1 : s 1 = 3) (h2 : s 2 = 5)
    (hodd : ∀ n, Odd (s n)) (hinj : Function.Injective s)
    (hcop : ∀ n, Nat.gcd (s (n + 1)) (s n) = 1)
    (hshare : ∀ n, 1 < Nat.gcd (s (n + 3)) (s (n + 1)))
    (hmin : ∀ n m, Odd m → (∀ j, j < n + 3 → s j ≠ m) →
      1 < Nat.gcd m (s (n + 1)) → Nat.gcd m (s (n + 2)) = 1 → s (n + 3) ≤ m) :
    ∀ m, Odd m → ∃ n, s n = m :=
  fun m hm => OMA.Y_E ⟨h0, h1, h2, hodd, hinj, hcop, hshare, hmin⟩ m hm

theorem OMA.solution : type_of% @OMA.S_oeis_a251414.main := by
  intro m hm
  have hoddm : Odd (2 * m - 1) := by
    refine ⟨m - 1, ?_⟩
    omega
  obtain ⟨j, hj⟩ := OMA.yellow OMA.s OMA.s_zero OMA.s_one OMA.s_two OMA.s_odd OMA.s_inj
    OMA.s_cop OMA.s_share OMA.s_min (2 * m - 1) hoddm
  refine ⟨j + 1, by omega, ?_⟩
  unfold a
  rw [OMA.b_succ, hj]
  omega
