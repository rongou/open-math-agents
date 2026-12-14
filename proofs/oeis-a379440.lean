import OMAStatements.S_oeis_a379440

namespace OMA.S_oeis_a379440

abbrev v (x p : ℕ) := x.factorization p

def Edge (x y : ℕ) : Prop :=
  (∃ p, 0 < v x p ∧ 0 < v y p) ∧
  ∀ p, 0 < v y p → v y p = v x p + 1 ∨ v x p = v y p + 1

lemma prime_of_v {x p : ℕ} (h : 0 < v x p) : p.Prime := by
  by_contra hp
  simp [Nat.factorization_eq_zero_of_not_prime x hp] at h

lemma v_pos_of_gt_one {x : ℕ} (hx : 1 < x) : ∃ p, 0 < v x p :=
  ⟨x.minFac, Nat.pos_of_ne_zero (Nat.factorization_minFac_ne_zero hx)⟩

lemma edge_adm {x y : ℕ} (hx : 1 < x) : Adm x y ↔ 1 < y ∧ Edge x y := by
  have pf (p : ℕ) : p ∈ y.primeFactors ↔ 0 < v y p := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    exact Nat.pos_iff_ne_zero.symm
  have absiff (p : ℕ) : ((v y p : ℤ) - v x p).natAbs = 1 ↔
      v y p = v x p + 1 ∨ v x p = v y p + 1 := by
    change ((v y p : ℤ) - v x p).natAbs = (1 : ℤ).natAbs ↔ _
    rw [Int.natAbs_eq_natAbs_iff]
    omega
  constructor
  · rintro ⟨hy, hg, he⟩
    have hy1 : 1 < y := by
      by_contra! H
      have E : y = 1 := by omega
      simp [E] at hg
    obtain ⟨p, hp, hg'⟩ := Nat.exists_prime_and_dvd hg
    exact ⟨hy1, ⟨p, hp.factorization_pos_of_dvd (by omega) (hg'.trans (Nat.gcd_dvd_right y x)),
      hp.factorization_pos_of_dvd hy.ne' (hg'.trans (Nat.gcd_dvd_left y x))⟩,
      fun p hp => (absiff p).1 (he p ((pf p).2 hp))⟩
  · rintro ⟨hy, ⟨p, hxp, hyp⟩, he⟩
    have hp := prime_of_v hxp
    have hd : p ∣ y.gcd x := Nat.dvd_gcd ((hp.dvd_iff_one_le_factorization (by omega)).2 hyp)
      ((hp.dvd_iff_one_le_factorization (by omega)).2 hxp)
    refine ⟨by omega, ?_, fun p hp => (absiff p).2 (he p ((pf p).1 hp))⟩
    intro e
    rw [e] at hd
    exact hp.not_dvd_one hd

lemma v_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) (p : ℕ) :
    v (x * y) p = v x p + v y p := by
  simp only [v, Nat.factorization_mul hx hy, Finsupp.add_apply]

lemma v_pow {p : ℕ} (hp : p.Prime) (e q : ℕ) :
    v (p ^ e) q = if p = q then e else 0 := by
  simp only [v, hp.factorization_pow, Finsupp.single_apply]

lemma v_prime {p : ℕ} (hp : p.Prime) (q : ℕ) :
    v p q = if p = q then 1 else 0 := by
  simp only [v, hp.factorization, Finsupp.single_apply]

lemma v_large {x p : ℕ} (h : x < p) : v x p = 0 := Nat.factorization_eq_zero_of_lt h

lemma pow_le_of_le_v {x p e : ℕ} (hx : x ≠ 0) (hp : p.Prime) (h : e ≤ v x p) :
    p ^ e ≤ x := Nat.le_of_dvd (Nat.pos_of_ne_zero hx) ((hp.pow_dvd_iff_le_factorization hx).2 h)

lemma edge_pow {x p e : ℕ} (hp : p.Prime) (hx : 0 < v x p) (he : 0 < e)
    (h : e = v x p + 1 ∨ v x p = e + 1) : Edge x (p ^ e) := by
  refine ⟨⟨p, hx, by simpa [v_pow hp]⟩, ?_⟩
  intro q hq
  by_cases hpq : p = q
  · subst q
    simpa [v_pow hp] using h
  · simp [v_pow hp, hpq] at hq

lemma edge_append {x y r : ℕ} (h : Edge x y) (hy : y ≠ 0) (hr : r.Prime)
    (hx : v x r = 0) (hyr : v y r = 0) : Edge x (y * r) := by
  have H (p : ℕ) := v_mul hy hr.ne_zero p
  obtain ⟨⟨p, hp, hpy⟩, h⟩ := h
  refine ⟨⟨p, hp, by rw [H]; omega⟩, ?_⟩
  intro q hq
  by_cases hrq : r = q
  · subst q
    simp [H, v_prime hr, hx, hyr]
  · simpa [H, v_prime hr, hrq] using h q (by simpa [H, v_prime hr, hrq] using hq)

lemma edge_congr {x z y : ℕ} (h : Edge x y) (hz : ∀ p ≤ y, v z p = v x p) : Edge z y := by
  obtain ⟨⟨p, hp, hpy⟩, h⟩ := h
  have H (q : ℕ) (hq : 0 < v y q) : q ≤ y := by
    by_contra! hlt
    rw [v_large hlt] at hq
    omega
  exact ⟨⟨p, by rwa [hz p (H p hpy)], hpy⟩, fun q hq => by
    rw [hz q (H q hq)]; exact h q hq⟩

lemma edge_two_powers {x p q e f : ℕ} (hp : p.Prime) (hq : q.Prime) (hd : p ≠ q)
    (he : 0 < e) (hx : 0 < v x p)
    (h : e = v x p + 1 ∨ v x p = e + 1) (hf : f = v x q + 1) :
    Edge x (p^e * q^f) := by
  have H (t : ℕ) := v_mul (pow_ne_zero e hp.ne_zero) (pow_ne_zero f hq.ne_zero) t
  refine ⟨⟨p, hx, by simpa [H, v_pow hp, v_pow hq, Ne.symm hd]⟩, ?_⟩
  intro t ht
  rcases eq_or_ne p t with rfl | hp'
  · simpa [H, v_pow hp, v_pow hq, Ne.symm hd] using h
  rcases eq_or_ne q t with rfl | hq'
  · left
    rw [H, v_pow hp, v_pow hq, if_neg hp', if_pos rfl, zero_add]
    exact hf
  · simp [H, v_pow hp, v_pow hq, hp', hq'] at ht

def Greedy (f : ℕ → ℕ) : Prop :=
  f 0 = 1 ∧ f 1 = 2 ∧ ∀ n, 1 ≤ n →
    IsLeast {m : ℕ | 1 < m ∧ Edge (f n) m ∧ ∀ i ≤ n, f i ≠ m} (f (n + 1))

abbrev shift (f : ℕ → ℕ) (n : ℕ) := f (n+1)

lemma next_least (L : List ℕ) (hx : 1 < L.headD 0) :
    IsLeast {m : ℕ | 1 < m ∧ Edge (L.headD 0) m ∧ m ∉ L} (next L) := by
  let x := L.headD 0
  let s : Set ℕ := {m : ℕ | m ∉ L ∧ Adm x m}
  have eq : s = {m : ℕ | 1 < m ∧ Edge x m ∧ m ∉ L} := by
    ext m
    change (m ∉ L ∧ Adm x m) ↔ (1 < m ∧ Edge x m ∧ m ∉ L)
    rw [edge_adm hx]
    tauto
  obtain ⟨p, hp⟩ := v_pos_of_gt_one hx
  have hP := prime_of_v hp
  let y := p ^ (v x p + 1)
  have hy : 1 < y := one_lt_pow₀ hP.one_lt (by omega)
  have he : Edge x y := edge_pow hP hp (by omega) (Or.inl rfl)
  obtain ⟨r, hr, hR⟩ := Nat.exists_infinite_primes (max (max x y) (L.toFinset.sup id) + 1)
  have hxR : x < r := by omega
  have hyR : y < r := by omega
  have hsR : L.toFinset.sup id < r := by omega
  have hprod : r ≤ y * r := by
    simpa using Nat.mul_le_mul_right r (show 1 ≤ y by omega)
  have H : s.Nonempty := by
    rw [eq]
    refine ⟨y*r, by have := hR.one_lt; omega,
      edge_append he (by omega) hR (v_large hxR) (v_large hyR), ?_⟩
    intro hs
    have hle : y * r ≤ L.toFinset.sup id := Finset.le_sup (f := id) (List.mem_toFinset.mpr hs)
    omega
  change IsLeast {m : ℕ | 1 < m ∧ Edge x m ∧ m ∉ L} (sInf s)
  rw [← eq]
  exact ⟨Nat.sInf_mem H, fun _ hm => Nat.sInf_le hm⟩

lemma head_b (k : ℕ) : (terms k).headD 0 = shift a (k+1) := by
  cases k with
  | zero => rfl
  | succ k =>
    unfold shift a
    rw [if_neg (by omega), show k.succ+1+1-2 = k.succ by omega]

lemma terms_mem (k m : ℕ) : m ∈ terms k ↔ ∃ i ≤ k+1, shift a i = m := by
  induction k with
  | zero =>
    change m ∈ [2, 1] ↔ ∃ i ≤ 1, shift a i = m
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨1, by omega, rfl⟩
      · exact ⟨0, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      interval_cases i <;> first | exact Or.inl rfl | exact Or.inr rfl
  | succ k ih =>
    have H : next (terms k) = shift a (k+1+1) := head_b (k+1)
    rw [terms, List.mem_cons, H, ih]
    constructor
    · rintro (hm | ⟨i, hi, h⟩)
      · exact ⟨_, le_rfl, hm.symm⟩
      · exact ⟨i, by omega, h⟩
    · rintro ⟨i, hi, h⟩
      by_cases E : i = k+1+1
      · exact Or.inl (E ▸ h.symm)
      · exact Or.inr ⟨i, by omega, h⟩

lemma greedy_b : Greedy (shift a) := by
  have hh (k : ℕ) : 1 < (terms k).headD 0 := by
    induction k with
    | zero => decide
    | succ k ih => exact (next_least (terms k) ih).1.1
  refine ⟨rfl, rfl, ?_⟩
  intro n hn
  cases n with
  | zero => omega
  | succ k =>
    have H := next_least (terms k) (hh k)
    have E : next (terms k) = shift a (k+1+1) := head_b (k+1)
    rw [head_b, E] at H
    simpa only [terms_mem, not_exists, not_and] using H

lemma Greedy.gt_one {f : ℕ → ℕ} (h : Greedy f) {n : ℕ} (hn : 1 ≤ n) : 1 < f n := by
  obtain _ | n := n
  · omega
  obtain _ | n := n
  · rw [h.2.1]; decide
  exact (h.2.2 (n+1) (by omega)).1.1

lemma Greedy.pos {f : ℕ → ℕ} (h : Greedy f) (n : ℕ) : 0 < f n := by
  cases n with
  | zero => rw [h.1]; decide
  | succ n => exact Nat.zero_lt_of_lt (h.gt_one (by omega))

lemma Greedy.inj {f : ℕ → ℕ} (h : Greedy f) : Function.Injective f := by
  have H (i j : ℕ) (hij : i < j) : f i ≠ f j := by
    cases j with
    | zero => omega
    | succ j =>
      by_cases hj : 1 ≤ j
      · exact (h.2.2 j hj).1.2.2 i (by omega)
      · have e : i = 0 := by omega
        subst i
        rw [show j = 0 by omega, h.1, h.2.1]
        decide
  intro i j hij
  rcases lt_trichotomy i j with hlt | he | hgt
  · exact (H i j hlt hij).elim
  · exact he
  · exact (H j i hgt hij.symm).elim

lemma Greedy.next_le {f : ℕ → ℕ} (h : Greedy f) {n m : ℕ} (hn : 1 ≤ n)
    (hm : 1 < m) (he : Edge (f n) m) (hf : ∀ i ≤ n, f i ≠ m) : f (n+1) ≤ m :=
  (h.2.2 n hn).2 ⟨hm, he, hf⟩

def Seen (f : ℕ → ℕ) (m : ℕ) := ∃ n, f n = m

def Often (f : ℕ → ℕ) (P : ℕ → Prop) := ∀ N, ∃ n, N ≤ n ∧ P (f n)

lemma often_of_large {f : ℕ → ℕ} {P : ℕ → Prop}
    (h : ∀ B, ∃ m, B < m ∧ Seen f m ∧ P m) : Often f P := by
  intro N
  let B := (Finset.range (N+1)).sup f
  obtain ⟨m, hm, ⟨n, hn⟩, hP⟩ := h B
  refine ⟨n, ?_, hn ▸ hP⟩
  by_contra H
  have hle : f n ≤ B := Finset.le_sup (f := f) (Finset.mem_range.mpr (by omega))
  omega

lemma often_choice {f : ℕ → ℕ} {ι : Type} (s : Finset ι) (P : ι → ℕ → Prop)
    (h : Often f (fun x => ∃ i ∈ s, P i x)) : ∃ i ∈ s, Often f (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => obtain ⟨_, _, i, hi, _⟩ := h 0; simp at hi
  | @insert i s hi ih =>
    by_cases H : Often f (P i)
    · exact ⟨i, Finset.mem_insert_self i s, H⟩
    unfold Often at H
    push Not at H
    obtain ⟨N, hN⟩ := H
    have hs : Often f (fun x => ∃ j ∈ s, P j x) := by
      intro M
      obtain ⟨n, hn, j, hj, hp⟩ := h (max M N)
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact (hN n (by omega) hp).elim
      · exact ⟨n, by omega, j, hj, hp⟩
    obtain ⟨j, hj, HJ⟩ := ih hs
    exact ⟨j, Finset.mem_insert_of_mem hj, HJ⟩

lemma Greedy.force {f : ℕ → ℕ} (h : Greedy f) {m : ℕ} (hm : 1 < m)
    (ho : Often f (fun x => Edge x m)) : Seen f m := by
  by_contra hs
  have hf : {n | f n ≤ m}.Finite := (Set.finite_le_nat m).preimage h.inj.injOn
  obtain ⟨N, hN⟩ := hf.bddAbove
  obtain ⟨n, hn, he⟩ := ho (N+1)
  have hle := h.next_le (by omega) hm he (fun i _ hi => hs ⟨i, hi⟩)
  have hnle : n+1 ≤ N := hN hle
  omega

lemma Greedy.first_power {f : ℕ → ℕ} (h : Greedy f) {p e : ℕ} (hp : p.Prime)
    (he : 2 ≤ e) (hex : ∃ n, e ≤ v (f n) p) :
    ∃ n, 2 ≤ n ∧ f n = p ^ e ∧ ∀ i < n, v (f i) p < e := by
  classical
  let j := Nat.find hex
  have hj : e ≤ v (f j) p := Nat.find_spec hex
  have hjmin (i : ℕ) (hi : i < j) : v (f i) p < e := by
    have hh : ¬ e ≤ v (f i) p := Nat.find_min hex hi
    omega
  have hj2 : 2 ≤ j := by
    by_contra H
    interval_cases j
    · simp [h.1, v] at hj
      omega
    · rw [h.2.1, v_prime Nat.prime_two] at hj
      split at hj <;> omega
  let i := j-1
  have hij : i+1 = j := by dsimp [i]; omega
  have hi : 1 ≤ i := by dsimp [i]; omega
  have heij : Edge (f i) (f j) := by rw [← hij]; exact (h.2.2 i hi).1.2.1
  have hvlt := hjmin i (by omega)
  have hd := heij.2 p (by omega)
  have hEq : v (f i) p + 1 = e := by omega
  have hAvail (k : ℕ) (hk : k ≤ i) : f k ≠ p^e := by
    intro hbad
    have hh := hjmin k (by omega)
    rw [hbad, v_pow hp, if_pos rfl] at hh
    omega
  have hle := h.next_le hi (one_lt_pow₀ hp.one_lt (by omega))
    (edge_pow hp (by omega) (by omega) (Or.inl hEq.symm)) hAvail
  rw [hij] at hle
  exact ⟨j, hj2, le_antisymm hle (pow_le_of_le_v (h.pos j).ne' hp hj), hjmin⟩

lemma Greedy.after_power {f : ℕ → ℕ} (h : Greedy f) {n p e : ℕ} (hn : 1 ≤ n)
    (hp : p.Prime) (hx : f n = p^e) :
    0 < v (f (n+1)) p ∧ (v (f (n+1)) p = e+1 ∨ e = v (f (n+1)) p + 1) := by
  have he := (h.2.2 n hn).1.2.1
  rw [hx] at he
  obtain ⟨q, hq, ht⟩ := he.1
  have hqp : p = q := by by_contra H; simp [v_pow hp, H] at hq
  subst q
  have H := he.2 p ht
  rw [v_pow hp, if_pos rfl] at H
  exact ⟨ht, H⟩

lemma Greedy.before_prime_v {f : ℕ → ℕ} (h : Greedy f) {i p : ℕ} (hp : p.Prime)
    (hp2 : 2 < p) (hap : f i = p) : 2 ≤ i ∧ v (f (i-1)) p = 2 := by
  have hi2 : 2 ≤ i := by
    by_contra H
    interval_cases i
    · rw [h.1] at hap; omega
    · rw [h.2.1] at hap; omega
  refine ⟨hi2, ?_⟩
  have he' : Edge (f (i-1)) (f i) := by
    have H := (h.2.2 (i-1) (by omega)).1.2.1
    rwa [show i-1+1 = i by omega] at H
  rw [hap] at he'
  obtain ⟨q, hq, hqp⟩ := he'.1
  have eq : p = q := by by_contra hh; simp [v_prime hp, hh] at hqp
  subst q
  have H := he'.2 p hqp
  rw [v_prime hp, if_pos rfl] at H
  omega

lemma Greedy.prime_block {f : ℕ → ℕ} (h : Greedy f) {p : ℕ}
    (hp : p.Prime) (hp2 : 2 < p) (hex : ∃ n, 2 ≤ v (f n) p) :
    ∃ n, f n = p^2 ∧ f (n+1) = p ∧ f (n+1+1) = p^2 * 2 := by
  obtain ⟨n, hn, he, hprev⟩ := h.first_power hp (by decide : 2 ≤ 2) hex
  have hnp (i : ℕ) (hi : i ≤ n) : f i ≠ p := by
    intro hap
    obtain ⟨hi2, hv⟩ := h.before_prime_v hp hp2 hap
    have hno := hprev (i-1) (by omega)
    omega
  have hep : Edge (f n) p := by
    rw [he, ← pow_one p]
    exact edge_pow hp (by simp [v_pow hp]) (by decide) (Or.inr (by simp [v_pow hp]))
  have hlp := h.next_le (by omega : 1 ≤ n) hp.one_lt hep hnp
  have hvp := (h.after_power (by omega : 1 ≤ n) hp he).1
  have hpn : f (n+1) = p := le_antisymm hlp (by
    simpa using pow_le_of_le_v (e := 1) (h.pos (n+1)).ne' hp hvp)
  have hD (q : ℕ) := v_mul (pow_ne_zero 2 hp.ne_zero) (by decide : (2:ℕ) ≠ 0) q
  have hC : v (p^2 * 2) p = 2 := by simp [hD, v_pow hp, v_prime Nat.prime_two, show 2 ≠ p by omega]
  have hu (i : ℕ) (hi : i ≤ n+1) : f i ≠ p^2 * 2 := by
    intro hi'
    by_cases hi0 : i < n
    · have hh := hprev i hi0
      rw [hi', hC] at hh
      omega
    · have pp : 1 < p^2 := one_lt_pow₀ hp.one_lt (by decide)
      have ple : p ≤ p^2 := by simpa [pow_succ] using Nat.le_mul_of_pos_right p hp.pos
      rcases (show i = n ∨ i = n+1 by omega) with rfl | rfl <;> omega
  have hef : Edge (f (n+1)) (p^2 * 2) := by
    rw [hpn]
    exact edge_append (edge_pow hp (by simp [v_prime hp]) (by decide)
      (Or.inl (by simp [v_prime hp]))) (pow_ne_zero 2 hp.ne_zero) Nat.prime_two
      (by simp [v_prime hp, show p ≠ 2 by omega]) (by simp [v_pow hp, show p ≠ 2 by omega])
  have hy := h.next_le (by omega : 1 ≤ n+1) (by have := one_lt_pow₀ hp.one_lt (show 2 ≠ 0 by decide); omega) hef hu
  have H := h.after_power (by omega : 1 ≤ n+1) hp (by simpa using hpn : f (n+1) = p^1)
  obtain ⟨k, hk⟩ := (hp.pow_dvd_iff_le_factorization (h.pos (n+1+1)).ne').2
    (show 2 ≤ v (f (n+1+1)) p by omega)
  have hk0 : k ≠ 0 := by intro e; have hh := h.pos (n+1+1); simp [e, hk] at hh
  have hk1 : k ≠ 1 := by
    intro e
    have hh := (h.2.2 (n+1) (by omega)).1.2.2 n (by omega)
    exact hh (by simp [hk, e, he])
  have hle : 2 ≤ k := by omega
  exact ⟨n, he, hpn, le_antisymm hy (hk ▸ Nat.mul_le_mul_left _ hle)⟩

lemma Greedy.lower_times_small {f : ℕ → ℕ} (h : Greedy f) {p e : ℕ} (hp : p.Prime)
    (he : 2 ≤ e) (hex : ∃ n, e+1 ≤ v (f n) p) :
    Seen f (p^e * (if p = 2 then 3 else 2)) := by
  classical
  let r : ℕ := if p = 2 then 3 else 2
  change Seen f (p^e * r)
  have hr : r.Prime := by dsimp [r]; split <;> decide
  have hpr : p ≠ r := by dsimp [r]; split <;> omega
  have hrlt : r < p^2 := by
    dsimp [r]
    split
    · simp_all
    · have := hp.two_le
      nlinarith
  by_contra hf
  obtain ⟨n, hn, hx, _⟩ := h.first_power hp (by omega) hex
  have hv : v (f n) p = e+1 := by simp [hx, v_pow hp]
  have ha : Edge (f n) (p^e * r) :=
    edge_append (edge_pow hp (by omega) (by omega) (Or.inr hv))
      (pow_ne_zero e hp.ne_zero) hr (by simp [hx, v_pow hp, hpr]) (by simp [v_pow hp, hpr])
  have pp : 1 < p^e := one_lt_pow₀ hp.one_lt (by omega)
  have hle := h.next_le (by omega : 1 ≤ n) (by nlinarith only [pp, hr.two_le]) ha
    (fun i _ hi => hf ⟨i, hi⟩)
  have hlt : p^e * r < p^(e+2) := by
    rw [pow_add]; exact Nat.mul_lt_mul_of_pos_left hrlt (pow_pos hp.pos _)
  have hN := h.after_power (by omega : 1 ≤ n) hp hx
  have hval : v (f (n+1)) p = e := by
    rcases hN.2 with H | H
    · have L := pow_le_of_le_v (h.pos (n+1)).ne' hp (show e+2 ≤ v (f (n+1)) p by omega)
      omega
    · omega
  obtain ⟨k, hk⟩ := (hp.pow_dvd_iff_le_factorization (h.pos (n+1)).ne').2 hval.ge
  have hk0 : k ≠ 0 := by intro h0; have hh := h.pos (n+1); simp [hk, h0] at hh
  have hk1 : k ≠ 1 := by
    obtain ⟨i, _, hi, hI⟩ := h.first_power hp he (by obtain ⟨j, hj⟩ := hex; exact ⟨j, by omega⟩)
    have hi' : i < n := by
      by_contra! H
      by_cases E : i = n
      · have HE : v (f i) p = e := by simp [hi, v_pow hp]
        rw [E] at HE
        omega
      · have HV := hI n (by omega)
        omega
    intro E
    have H := h.inj (hi.trans (by simp [hk, E] : f (n+1) = p^e).symm)
    omega
  have hrk : r ≤ k := by
    dsimp [r]
    split
    · rename_i hp2
      subst p
      by_contra! H
      have Ek : k = 2 := by omega
      have hv := v_mul (pow_ne_zero e hp.ne_zero) hk0 2
      rw [hk, hv, Ek, v_pow hp, if_pos rfl, v_prime hp, if_pos rfl] at hval
      omega
    · omega
  exact hf ⟨n+1, le_antisymm hle (hk ▸ Nat.mul_le_mul_left _ hrk)⟩

lemma often_force_profile {f : ℕ → ℕ} (h : Greedy f) {p q e d : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hd : p ≠ q) (he : 0 < e)
    (ho : Often f (fun x => v x p = e ∧ v x q = d)) : Seen f (p^(e+1) * q^(d+1)) := by
  have P : 1 < p^(e+1) := one_lt_pow₀ hp.one_lt (by omega)
  have Q : 0 < q^(d+1) := pow_pos hq.pos _
  apply h.force (by nlinarith only [P, Q])
  intro N
  obtain ⟨n, hn, h1, h2⟩ := ho N
  exact ⟨n, hn, edge_two_powers hp hq hd (by omega) (by omega) (Or.inl (by omega)) (by omega)⟩

def Spread (f : ℕ → ℕ) (x : ℕ) : Prop :=
  ∀ B, ∃ q, B < q ∧ q.Prime ∧ ∃ k, 0 < k ∧ Seen f (x * q^k)

lemma Spread.force {f : ℕ → ℕ} (h : Greedy f) {x y : ℕ} (hs : Spread f x) (hx : x ≠ 0)
    (hy : 1 < y) (he : Edge x y) : Seen f y := by
  apply h.force hy
  apply often_of_large
  intro B
  obtain ⟨q, hq, hQ, k, hk, hs⟩ := hs (max B y)
  have hpow : q ≤ q^k := by
    simpa using (Nat.pow_le_pow_right hQ.pos (show 1 ≤ k by omega))
  have hle : q ≤ x*q^k := hpow.trans (by simpa using Nat.mul_le_mul_right (q^k) (Nat.one_le_iff_ne_zero.mpr hx))
  refine ⟨_, by omega, hs, edge_congr he ?_⟩
  intro p hp
  rw [v_mul hx (pow_ne_zero k hQ.ne_zero), v_pow hQ, if_neg (by omega : q ≠ p), add_zero]

lemma Spread.step {f : ℕ → ℕ} (h : Greedy f) {x y : ℕ} (hs : Spread f x) (hx : x ≠ 0)
    (hy : 1 < y) (he : Edge x y) : Spread f y := by
  intro B
  obtain ⟨q, hq, hQ⟩ := Nat.exists_infinite_primes (max (max x y) B + 1)
  refine ⟨q, by omega, hQ, 1, by decide, ?_⟩
  rw [pow_one]
  exact hs.force h hx (by nlinarith only [hy, hQ.pos])
    (edge_append he (by omega) hQ (v_large (by omega)) (v_large (by omega)))

lemma Greedy.seed {f : ℕ → ℕ} (h : Greedy f) : ∃ x, 1 < x ∧ Spread f x := by
  classical
  by_cases H : ∃ p, p.Prime ∧ ∀ E, ∃ n, E ≤ v (f n) p
  · obtain ⟨p, hp, hU⟩ := H
    let r : ℕ := if p = 2 then 3 else 2
    have hr : r.Prime := by dsimp [r]; split <;> decide
    have hpr : p ≠ r := by dsimp [r]; split <;> omega
    refine ⟨r^2, one_lt_pow₀ hr.one_lt (by decide), ?_⟩
    intro B
    obtain ⟨q, hq, hQ⟩ := Nat.exists_infinite_primes (max (max p r) B + 1)
    have Hseen (e : ℕ) (he : 2 ≤ e) : Seen f (p^e * r) := h.lower_times_small hp he (hU (e+1))
    have ho : Often f (fun x => v x r = 1 ∧ v x q = 0) := by
      apply often_of_large
      intro D
      let e := D+2
      have hh : D+1 ≤ p^e := calc
        D+1 ≤ 2^e := by have := Nat.lt_two_pow_self (n := e); dsimp [e] at *; omega
        _ ≤ p^e := Nat.pow_le_pow_left hp.two_le _
      have hl : p^e ≤ p^e*r := by simpa using Nat.mul_le_mul_left (p^e) hr.pos
      refine ⟨_, by omega, Hseen e (by dsimp [e]; omega), ?_, ?_⟩ <;>
        simp [v_mul (pow_ne_zero e hp.ne_zero) hr.ne_zero, v_pow hp, v_prime hr,
          hpr, show p ≠ q by omega, show r ≠ q by omega]
    exact ⟨q, by omega, hQ, 1, by decide, often_force_profile h hr hQ (by omega) (by decide) ho⟩
  push Not at H
  have HB (p : ℕ) (hp : p.Prime) : ∃ K, ∀ n, v (f n) p ≤ K := by
    obtain ⟨K, hK⟩ := H p hp
    exact ⟨K, fun n => by have := hK n; omega⟩
  by_cases A : ∀ B, ∃ p, B < p ∧ p.Prime ∧ ∃ n, 2 ≤ v (f n) p
  · refine ⟨2, by decide, ?_⟩
    intro B
    obtain ⟨p, hp, hP, hA⟩ := A (max B 2)
    obtain ⟨n, _, _, hn⟩ := h.prime_block hP (by omega) hA
    exact ⟨p, by omega, hP, 2, by decide, n+1+1, hn.trans (Nat.mul_comm _ _)⟩
  push Not at A
  obtain ⟨B, hB⟩ := A
  have hO : Often f (fun x => ∃ p ∈ Finset.range (B+1), 0 < v x p) := by
    intro N
    let n := max 1 N
    have he := (h.2.2 n (by dsimp [n]; omega)).1.2.1
    obtain ⟨p, hp, hq⟩ := he.1
    have hv := he.2 p hq
    have hle : p ≤ B := by
      by_contra! HH
      have hh := hB p HH (prime_of_v hp)
      have HH1 := hh n
      have HH2 := hh (n+1)
      omega
    exact ⟨n, le_max_right .., p, Finset.mem_range.mpr (by omega), hp⟩
  obtain ⟨p, _, hP⟩ := often_choice _ _ hO
  have hp : p.Prime := by obtain ⟨n, _, hn⟩ := hP 0; exact prime_of_v hn
  obtain ⟨K, hK⟩ := HB p hp
  have hh : Often f (fun x => ∃ e ∈ Finset.range (K+1), 0 < e ∧ v x p = e) := by
    intro N
    obtain ⟨n, hn, hnp⟩ := hP N
    exact ⟨n, hn, v (f n) p, Finset.mem_range.mpr (by have := hK n; omega), hnp, rfl⟩
  obtain ⟨e, _, he⟩ := often_choice _ _ hh
  have he0 : 0 < e := by obtain ⟨_, _, he0, _⟩ := he 0; exact he0
  refine ⟨p^(e+1), one_lt_pow₀ hp.one_lt (by omega), ?_⟩
  intro D
  obtain ⟨q, hq, hQ⟩ := Nat.exists_infinite_primes (max D p + 1)
  obtain ⟨L, hL⟩ := HB q hQ
  have hh' : Often f (fun x => ∃ d ∈ Finset.range (L+1), v x p = e ∧ v x q = d) := by
    intro N
    obtain ⟨n, hn, _, hnp⟩ := he N
    exact ⟨n, hn, v (f n) q, Finset.mem_range.mpr (by have := hL n; omega), hnp, rfl⟩
  obtain ⟨d, _, hf⟩ := often_choice _ _ hh'
  exact ⟨q, by omega, hQ, d+1, by omega, often_force_profile h hp hQ (by omega) he0 hf⟩

lemma spread_powers {f : ℕ → ℕ} (h : Greedy f) {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hs : Spread f (p^k)) : ∀ e, 0 < e → Spread f (p^e) := by
  have up (e : ℕ) (he : 0 < e) (S : Spread f (p^e)) : Spread f (p^(e+1)) :=
    S.step h (pow_ne_zero _ hp.ne_zero) (one_lt_pow₀ hp.one_lt (by omega))
      (edge_pow hp (by simpa [v_pow hp] using he) (by omega) (Or.inl (by simp [v_pow hp])))
  have down (e : ℕ) (he : 0 < e) (S : Spread f (p^(e+1))) : Spread f (p^e) :=
    S.step h (pow_ne_zero _ hp.ne_zero) (one_lt_pow₀ hp.one_lt (by omega))
      (edge_pow hp (by simp [v_pow hp]) he (Or.inr (by simp [v_pow hp])))
  have H (n : ℕ) : Spread f (p^(n+1)) → Spread f (p^1) := by
    induction n with
    | zero => exact id
    | succ n ih => exact fun S => ih (down (n+1) (by omega) S)
  have S : Spread f (p^1) := H (k-1) (by rwa [show k-1+1 = k by omega])
  intro e he
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  induction n with
  | zero => exact S
  | succ n ih => exact up (n+1) (by omega) (ih (by omega))

lemma spread_all_powers {f : ℕ → ℕ} (h : Greedy f) {x : ℕ} (hx : 1 < x) (hs : Spread f x) :
    ∀ q, q.Prime → ∀ e, 0 < e → Spread f (q^e) := by
  obtain ⟨p, hp⟩ := v_pos_of_gt_one hx
  have hP := prime_of_v hp
  have S := hs.step h (by omega : x ≠ 0) (one_lt_pow₀ hP.one_lt (show v x p + 1 ≠ 0 by omega))
    (edge_pow hP hp (by omega) (Or.inl rfl))
  have HH := spread_powers h hP (by omega) S
  intro q hq e he
  by_cases eq : p = q
  · subst q; exact HH e he
  have hE : Edge p (p^2 * q) :=
    edge_append (edge_pow hP (by simp [v_prime hP]) (by decide) (Or.inl (by simp [v_prime hP])))
      (pow_ne_zero 2 hP.ne_zero) hq (by simp [v_prime hP, eq]) (by simp [v_pow hP, eq])
  have P : 1 < p^2 := one_lt_pow₀ hP.one_lt (by decide)
  have Sp : Spread f p := by simpa using HH 1 (by decide)
  have S1 := Sp.step h hP.ne_zero (by nlinarith only [P, hq.pos]) hE
  have hv : v (p^2*q) q = 1 := by
    simp [v_mul (pow_ne_zero 2 hP.ne_zero) hq.ne_zero, v_pow hP, v_prime hq, eq]
  have S2 := S1.step h (Nat.mul_ne_zero (pow_ne_zero 2 hP.ne_zero) hq.ne_zero)
    (one_lt_pow₀ hq.one_lt (by decide : (2:ℕ) ≠ 0))
    (edge_pow hq (by omega) (by decide) (Or.inl (by omega : 2 = v (p^2*q) q + 1)))
  exact spread_powers h hq (by decide) S2 e he

lemma spread_all {f : ℕ → ℕ} (h : Greedy f)
    (S : ∀ p, p.Prime → ∀ e, 0 < e → Spread f (p^e)) : ∀ y, 1 < y → Spread f y ∧ Seen f y := by
  classical
  intro y
  induction y using Nat.strong_induction_on with
  | h y ih =>
    intro hy
    let p := y.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpy : 0 < v y p := Nat.pos_of_ne_zero (Nat.factorization_minFac_ne_zero hy)
    by_cases H : ∀ q, q ≠ p → v y q = 0
    · let e := v y p
      have E : y = p^e := Nat.eq_of_factorization_eq (by omega) (pow_ne_zero _ hp.ne_zero) (by
        intro q
        change v y q = v (p^e) q
        rw [v_pow hp]
        split
        · rename_i he; rw [← he]
        · rename_i he; exact H q (Ne.symm he))
      have hed : Edge (p^(e+1)) y := by
        rw [E]
        exact edge_pow hp (by simp [v_pow hp]) hpy (Or.inr (by simp [v_pow hp]))
      exact ⟨E ▸ S p hp e hpy, (S p hp (e+1) (by omega)).force h (pow_ne_zero _ hp.ne_zero) hy hed⟩
    push Not at H
    obtain ⟨q, hqp, hq⟩ := H
    let L := y.factorization.support.erase p
    let d := ∏ t ∈ L, t
    have Hprime (t : ℕ) (ht : t ∈ L) : t.Prime :=
      prime_of_v (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Finset.mem_of_mem_erase ht)))
    have hvd (t : ℕ) : v d t = if t ∈ L then 1 else 0 := by
      change (∏ i ∈ L, i).factorization t = _
      rw [Nat.factorization_prod (fun i hi => (Hprime i hi).ne_zero), Finsupp.finsetSum_apply]
      calc
        _ = ∑ i ∈ L, if i = t then 1 else 0 := Finset.sum_congr rfl (fun i hi => v_prime (Hprime i hi) t)
        _ = _ := by simp
    have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun t ht => (Hprime t ht).ne_zero)
    have hdy : d ∣ y := (Nat.factorization_le_iff_dvd hd (by omega : y ≠ 0)).1 (by
      intro t
      change v d t ≤ v y t
      rw [hvd]
      split
      · rename_i ht
        exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Finset.mem_of_mem_erase ht))
      · exact Nat.zero_le _)
    have hpq : p < q := by
      have hqq := prime_of_v (Nat.pos_of_ne_zero hq)
      have hdiv := (hqq.dvd_iff_one_le_factorization (by omega : y ≠ 0)).2 (Nat.pos_of_ne_zero hq)
      have := Nat.minFac_le_of_dvd hqq.two_le hdiv
      change p ≤ q at this
      omega
    have hqd : q ∈ L := Finset.mem_erase.mpr ⟨hqp, Finsupp.mem_support_iff.mpr hq⟩
    have hdlt : p < d := hpq.trans_le (by
      simpa using pow_le_of_le_v (e := 1) hd (prime_of_v (Nat.pos_of_ne_zero hq)) (by simp [hvd, hqd]))
    let k := y / d
    have hkEq : d * k = y := Nat.mul_div_cancel' hdy
    have hk : k ≠ 0 := by intro h0; rw [h0, mul_zero] at hkEq; omega
    let z := p * k
    have hzlt : z < y := hkEq ▸ Nat.mul_lt_mul_of_pos_right hdlt (Nat.pos_of_ne_zero hk)
    have hz1 : 1 < z := by have := hp.two_le; dsimp [z]; nlinarith only [this, Nat.pos_of_ne_zero hk]
    have hvals (t : ℕ) : v z t = v p t + (v y t - v d t) := by
      change v (p * k) t = _
      rw [v_mul hp.ne_zero hk]
      change v p t + (y/d).factorization t = _
      rw [Nat.factorization_div hdy, Finsupp.tsub_apply]
    have hzp : v z p = v y p + 1 := by
      simp [hvals, hvd, L, v_prime hp, add_comm]
    have hE : Edge z y := by
      refine ⟨⟨p, by omega, hpy⟩, ?_⟩
      intro t ht
      by_cases ht' : t = p
      · subst t; exact Or.inr hzp
      · have hh : t ∈ L := Finset.mem_erase.mpr ⟨ht', Finsupp.mem_support_iff.mpr ht.ne'⟩
        rw [hvals, hvd, if_pos hh, v_prime hp, if_neg (Ne.symm ht')]
        omega
    have HZ := (ih z hzlt hz1).1
    exact ⟨HZ.step h (by omega) hy hE, HZ.force h (by omega) hy hE⟩

lemma Greedy.surj_pos {f : ℕ → ℕ} (h : Greedy f) {y : ℕ} (hy : 0 < y) : Seen f y := by
  by_cases hh : y = 1
  · exact ⟨0, h.1.trans hh.symm⟩
  obtain ⟨x, hx, hs⟩ := h.seed
  exact (spread_all h (spread_all_powers h hx hs) y (by omega)).2

end OMA.S_oeis_a379440

open OMA.S_oeis_a379440

theorem OMA.solution : type_of% @OMA.S_oeis_a379440.main := by
  constructor
  · intro n hn hp hp2
    have E : n-1+1 = n := by omega
    have hp' : shift a (n-1) = a n := congrArg a E
    have hv := (greedy_b.before_prime_v hp hp2 hp').2
    obtain ⟨k, hk, hkp, hk'⟩ := greedy_b.prime_block hp hp2 ⟨_, hv.ge⟩
    have hki : k+1 = n-1 := greedy_b.inj (hkp.trans hp'.symm)
    change a (k+1) = a n ^ 2 at hk
    change a (k+1+1+1) = a n ^ 2 * 2 at hk'
    rw [hki] at hk hk'
    rw [E] at hk'
    exact ⟨hk, hk'.trans (Nat.mul_comm _ _)⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro n hn
      change 1 ≤ n at hn
      change 1 ≤ a n
      have H := greedy_b.pos (n-1)
      change 0 < a (n-1+1) at H
      rwa [show n-1+1 = n by omega] at H
    · intro n hn m hm heq
      change 1 ≤ n at hn
      change 1 ≤ m at hm
      have H : shift a (n-1) = shift a (m-1) := by
        change a (n-1+1) = a (m-1+1)
        rwa [show n-1+1 = n by omega, show m-1+1 = m by omega]
      have := greedy_b.inj H
      omega
    · intro m hm
      change 1 ≤ m at hm
      obtain ⟨i, hi⟩ := greedy_b.surj_pos (y := m) (by omega)
      exact ⟨i+1, Nat.succ_pos i, hi⟩
