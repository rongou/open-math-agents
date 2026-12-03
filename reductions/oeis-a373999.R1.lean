import OMAStatements.S_oeis_a373999

/-!
# A373999 R1

The greedy sequence is well defined and injective. Every positive prime
power occurs. The remaining cases are partitioned by the number of distinct
prime factors.

Source https://oeis.org/A373999 (Scott R. Shannon).
Credit to @SudharsanAnimations for the statement and N. J. A. Sloane for
the prime-introduction argument for the adjacent-only variant A373390.
-/

namespace A373999

open OMA.S_oeis_a373999

private lemma len (n : ℕ) : (terms n).length = n + 5 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms, ih]

private noncomputable def b (i : ℕ) : ℕ := (terms i).getD i 0

private lemma getD_stable (n j i : ℕ) (hi : i < n + 5) (h : n ≤ j) :
    (terms j).getD i 0 = (terms n).getD i 0 := by
  induction j, h using Nat.le_induction with
  | base => rfl
  | succ j h ih =>
    rw [terms, List.getD_append _ _ _ _ (by rw [len]; omega), ih]

private lemma getD_eq_b (n i : ℕ) (hi : i < n + 5) : (terms n).getD i 0 = b i := by
  unfold b
  rcases le_total n i with h | h
  · exact (getD_stable n i i hi h).symm
  · exact getD_stable i n i (by omega) h

private lemma get_eq_b (n i : ℕ) (hi : i < (terms n).length) : (terms n)[i] = b i := by
  rw [← List.getD_eq_getElem _ 0 hi]
  exact getD_eq_b _ _ (by simpa [len] using hi)

private lemma b_seed (i : ℕ) (hi : i < 5) :
    b i = ([1,2,3,5,7] : List ℕ).getD i 0 :=
  (getD_eq_b 0 i (by omega)).symm

private lemma a_eq_b (n : ℕ) : a (n + 1) = b n := by
  unfold a
  rw [Nat.add_sub_cancel]
  exact getD_eq_b _ _ (by omega)

private def admissible (n m : ℕ) : Prop :=
  0 < m ∧ (∀ i < n, b i ≠ m) ∧
    (∀ i, n - 3 ≤ i → i < n → m.Coprime (b i)) ∧
    ∃ i < n - 3, 1 < m.gcd (b i)

private lemma greedy (n : ℕ) :
    b (n + 5) = sInf {m : ℕ | admissible (n + 5) m} := by
  have hb : b (n + 5) = next (terms n) := by
    rw [← getD_eq_b (n + 1) (n + 5) (by omega), terms]
    simp [len]
  rw [hb, next]
  congr 1
  ext m
  let L := terms n
  have hlen : L.length = n + 5 := len n
  change (0 < m ∧ m ∉ L ∧ (∀ x ∈ L.drop (L.length - 3), m.Coprime x) ∧
    ∃ x ∈ L.take (L.length - 3), 1 < m.gcd x) ↔ admissible (n + 5) m
  simp only [admissible, hlen, List.mem_iff_getElem, List.length_drop, List.length_take,
    List.getElem_drop, List.getElem_take]
  constructor
  · rintro ⟨hpos, hnew, hcop, x, ⟨j, hj, rfl⟩, hg⟩
    refine ⟨hpos, ?_, ?_, j, by omega, ?_⟩
    · intro i hi he
      exact hnew ⟨i, by omega, (get_eq_b n i (by rw [len]; exact hi)).trans he⟩
    · intro i hi hi'
      have hji : n + 5 - 3 + (i - (n + 5 - 3)) = i := by omega
      apply hcop _ ⟨i - (n + 5 - 3), by omega, ?_⟩
      rw [show L[_] = b (n + 5 - 3 + (i - (n + 5 - 3))) from get_eq_b n _ _, hji]
    · simpa [get_eq_b, L] using hg
  · rintro ⟨hpos, hnew, hcop, j, hj, hg⟩
    refine ⟨hpos, ?_, ?_, (L[j]'(by rw [hlen]; omega)), ⟨j, by omega, rfl⟩, ?_⟩
    · rintro ⟨i, hi, he⟩
      apply hnew i (by omega)
      simpa [get_eq_b, L] using he
    · rintro x ⟨i, hi, rfl⟩
      change m.Coprime ((terms n)[n + 5 - 3 + i])
      rw [get_eq_b]
      exact hcop _ (by omega) (by omega)
    · simpa [get_eq_b, L] using hg

private lemma one_lt_of_share {m x : ℕ} (h : 1 < m.gcd x) (hm : 0 < m) : 1 < m :=
  h.trans_le (Nat.le_of_dvd hm (Nat.gcd_dvd_left _ _))

private lemma share_of_prime {p x y : ℕ} (hp : p.Prime) (hx : p ∣ x) (hy : p ∣ y)
    (hx0 : 0 < x) : 1 < x.gcd y := by
  exact hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hx0) (Nat.dvd_gcd hx hy))

private lemma core (n : ℕ) : (0 < n → 1 < b n) ∧
    (∀ i < n, b i ≠ b n) ∧ (∀ i < n, n ≤ i + 3 → (b n).Coprime (b i)) ∧
    (5 ≤ n → IsLeast {m : ℕ | admissible n m} (b n)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : n < 5
    · constructor
      · intro hn
        rw [b_seed n hs]
        interval_cases n <;> decide
      constructor
      · intro i hi
        rw [b_seed n hs, b_seed i (by omega)]
        interval_cases n <;> interval_cases i <;> decide
      constructor
      · intro i hi _
        rw [b_seed n hs, b_seed i (by omega)]
        interval_cases n <;> interval_cases i <;> decide
      · omega
    · have hn : n = n - 5 + 5 := by omega
      have hgreedy : b n = sInf {m : ℕ | admissible n m} := by
        have h := greedy (n - 5)
        rwa [← hn] at h
      have hb4 := (ih (n - 4) (by omega)).1 (by omega)
      obtain ⟨p, hp, hpD⟩ := Nat.exists_prime_and_dvd hb4.ne'
      let M := (terms (n - 5)).sum
      obtain ⟨q, hq, hqM⟩ := Nat.exists_infinite_primes (M + 2)
      have hqP : (0 : ℕ) < q := hqM.pos
      have hqbound (i : ℕ) (hi : i < n) : b i ≤ M := by
        rw [← get_eq_b (n - 5) i (by rw [len]; omega)]
        exact List.le_sum_of_mem (List.getElem_mem _)
      have hqcop (i : ℕ) (hi : i < n) : q.Coprime (b i) := by
        apply hqM.coprime_iff_not_dvd.mpr
        intro hd
        have hpos : 0 < b i := by
          by_cases hi0 : i = 0
          · subst i; rw [b_seed 0 (by decide)]; decide
          · exact (ih i hi).1 (by omega) |>.pos
        have := Nat.le_of_dvd hpos hd
        have := hqbound i hi
        omega
      have hpCop (i : ℕ) (hi : n - 3 ≤ i) (hi' : i < n) : p.Coprime (b i) := by
        exact ((ih i hi').2.2.1 (n - 4) (by omega) (by omega)).symm.coprime_dvd_left hpD
      have hpq : 0 < p * q := Nat.mul_pos hp.pos hqP
      have hw : admissible n (p * q) := by
        refine ⟨hpq, ?_, fun i h₁ h₂ ↦ (hpCop i h₁ h₂).mul_left (hqcop i h₂),
          n - 4, by omega, share_of_prime hp (dvd_mul_right _ _) hpD hpq⟩
        intro i hi he
        have hle := hqbound i hi
        have hd : q ∣ b i := he ▸ dvd_mul_left q p
        have := Nat.le_of_dvd (he ▸ hpq) hd
        omega
      have hmem : admissible n (b n) := by
        rw [hgreedy]
        exact (Nat.sInf_mem (s := {m | admissible n m}) ⟨p * q, hw⟩ : _)
      rcases hmem.2.2.2 with ⟨i, hi, hgi⟩
      exact ⟨fun _ ↦ one_lt_of_share hgi hmem.1, hmem.2.1,
        fun i hi ht ↦ hmem.2.2.1 i (by omega) hi,
        fun _ ↦ ⟨hmem, fun m h ↦ hgreedy.symm ▸ Nat.sInf_le h⟩⟩

private theorem injective_b : Function.Injective b := by
  intro i j h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact ((core j).2.1 i hij h).elim
  · exact hij
  · exact ((core i).2.1 j hij h.symm).elim

private theorem escapes (x : ℕ) : ∃ N : ℕ, ∀ n ≥ N, x < b n := by
  have hfin : {n : ℕ | b n ≤ x}.Finite :=
    (Set.finite_Iic x).preimage (fun _ _ _ _ h ↦ injective_b h)
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine ⟨N+1, fun n hn ↦ ?_⟩
  by_contra! h
  have hle := hN (show n ∈ {n : ℕ | b n ≤ x} from h)
  omega

private theorem every_prime_divides (p : ℕ) (hp : p.Prime) : ∃ i, p ∣ b i := by
  by_contra! hpnone
  have least_limit : ∀ n q, q.Prime → q ∣ b n → q < p := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro q hq hqD
      by_contra! hqge
      have hqp : p < q := by
        by_contra! h
        have : q = p := by omega
        subst q
        exact hpnone n hqD
      by_cases hn : n < 5
      · have hp7 : 7 < p := by
          by_contra! h
          interval_cases p <;> first
          | contradiction
          | exact hpnone 1 (by rw [b_seed 1 (by decide)]; decide)
          | exact hpnone 2 (by rw [b_seed 2 (by decide)]; decide)
          | exact hpnone 3 (by rw [b_seed 3 (by decide)]; decide)
          | exact hpnone 4 (by rw [b_seed 4 (by decide)]; decide)
        have hbn : 0 < b n ∧ b n ≤ 7 := by
          rw [b_seed n hn]
          interval_cases n <;> decide
        have := Nat.le_of_dvd hbn.1 hqD
        omega
      · have hg := (core n).2.2.2 (by omega)
        rcases hg.1.2.2.2 with ⟨i, hi, hsh⟩
        obtain ⟨r, hr, hrD⟩ := Nat.exists_prime_and_dvd hsh.ne'
        have hr_n : r ∣ b n := hrD.trans (Nat.gcd_dvd_left _ _)
        have hr_i : r ∣ b i := hrD.trans (Nat.gcd_dvd_right _ _)
        have hrp : r < p := ih i (by omega) r hr hr_i
        have hre : r ∣ b n / q := by
          have hd := hr_n
          rw [← Nat.div_mul_cancel hqD] at hd
          rcases hr.dvd_mul.mp hd with h | h
          · exact h
          · have := (hq.eq_one_or_self_of_dvd r h).resolve_left hr.ne_one
            omega
        have hqfact := Nat.div_mul_cancel hqD
        have hpos : 0 < b n / q := by
          by_contra h
          rw [Nat.eq_zero_of_not_pos h, zero_mul] at hqfact
          exact hg.1.1.ne' hqfact.symm
        have hcpos := Nat.mul_pos hpos hp.pos
        have hc : admissible n (b n / q * p) := by
          refine ⟨hcpos, ?_, ?_, i, hi, share_of_prime hr (hre.trans (dvd_mul_right _ _)) hr_i hcpos⟩
          · intro j hj he
            exact hpnone j (he ▸ dvd_mul_left p _)
          · intro j hj hj'
            have hqterm : b n / q ∣ b n := ⟨q, hqfact.symm⟩
            exact ((hg.1.2.2.1 j hj hj').coprime_dvd_left hqterm).mul_left
              (hp.coprime_iff_not_dvd.mpr (hpnone j))
        have hmin := hg.2 hc
        have hlt := Nat.mul_lt_mul_of_pos_left hqp hpos
        omega
  obtain ⟨N, hN⟩ := escapes (p*p)
  let n := N+5
  have hn : 5 ≤ n := by omega
  let i := n - 4
  have hbi := (core i).1 (by omega)
  obtain ⟨r, hr, hrD⟩ := Nat.exists_prime_and_dvd hbi.ne'
  have hrp := least_limit i r hr hrD
  have hcp (j : ℕ) (hj : n - 3 ≤ j) (hjn : j < n) : r.Coprime (b j) := by
    exact (((core j).2.2.1 i (by omega) (by omega)).symm).coprime_dvd_left hrD
  have hpos := Nat.mul_pos hr.pos hp.pos
  have hadm : admissible n (r*p) := by
    refine ⟨hpos, ?_, ?_, i, by omega, share_of_prime hr (dvd_mul_right _ _) hrD hpos⟩
    · intro j hj he
      exact hpnone j (he ▸ dvd_mul_left p r)
    · intro j hj hjn
      exact (hcp j hj hjn).mul_left (hp.coprime_iff_not_dvd.mpr (hpnone j))
  have hmin := ((core n).2.2.2 hn).2 hadm
  have hrp' := Nat.mul_le_mul_right p hrp.le
  have hlarge := hN n (by dsimp [n]; omega)
  omega

theorem prime_power_occurs (p e : ℕ) (hp : p.Prime) (he : 0 < e) :
    ∃ n : ℕ, 1 ≤ n ∧ a n = p ^ e := by
  by_contra! hn
  have hnew : ∀ j, b j ≠ p ^ e := by
    intro j hj
    exact hn (j+1) (by omega) ((a_eq_b j).trans hj)
  obtain ⟨i, hi⟩ := every_prime_divides p hp
  obtain ⟨N, hN⟩ := escapes (p^e)
  let j := max N (i+5)
  have hjN : N ≤ j := le_max_left _ _
  have hij : i+5 ≤ j := le_max_right _ _
  have hwin : ∃ k ≥ j, (∀ l, k - 3 ≤ l → l < k → ¬ p ∣ b l) ∧
       ∃ l < k - 3, p ∣ b l := by
    by_cases h : ∀ l, j - 3 ≤ l → l < j → ¬ p ∣ b l
    · exact ⟨j, le_rfl, h, i, by omega, hi⟩
    · push Not at h
      obtain ⟨l, hl, hlj, hld⟩ := h
      refine ⟨l+4, by omega, ?_, l, by omega, hld⟩
      intro v hv hv' hd
      have hc := (core v).2.2.1 l (by omega) (by omega)
      exact (hp.coprime_iff_not_dvd.mp (hc.symm.coprime_dvd_left hld)) hd
  obtain ⟨k, hk, hcop, l, hl, hld⟩ := hwin
  have hd : p ∣ p ^ e := by
    simpa using Nat.pow_dvd_pow p (show 1 ≤ e by omega)
  have hpos : 0 < p ^ e := pow_pos hp.pos e
  have hmem : admissible k (p ^ e) := by
    refine ⟨hpos, fun n _ ↦ hnew n, ?_, l, hl, share_of_prime hp hd hld hpos⟩
    intro n hnk hn'
    exact (hp.coprime_iff_not_dvd.mpr (hcop n hnk hn')).pow_left e
  have hsmall := ((core k).2.2.2 (by omega)).2 hmem
  have hlarge := hN k (by omega)
  omega

end A373999

namespace OMA.R_oeis_a373999_R1

open OMA.S_oeis_a373999

/-- Coverage of integers with exactly two distinct prime factors. -/
def H1 : Prop :=
  ∀ m : ℕ, m.primeFactors.card = 2 → ∃ n : ℕ, 1 ≤ n ∧ a n = m

/-- Coverage of integers with at least three distinct prime factors. -/
def H2 : Prop :=
  ∀ m : ℕ, 3 ≤ m.primeFactors.card → ∃ n : ℕ, 1 ≤ n ∧ a n = m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a373999.main := by
  intro h₁ h₂
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    change 1 ≤ n at hn
    change 1 ≤ a n
    obtain ⟨i, rfl⟩ : ∃ i, n = i+1 := ⟨n-1, by omega⟩
    rw [A373999.a_eq_b]
    cases i with
    | zero => rw [A373999.b_seed 0 (by decide)]; decide
    | succ i => exact ((A373999.core (i+1)).1 (by omega)).le
  · intro i hi j hj he
    change 1 ≤ i at hi
    change 1 ≤ j at hj
    obtain ⟨i, rfl⟩ : ∃ k, i = k+1 := ⟨i-1, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ k, j = k+1 := ⟨j-1, by omega⟩
    rw [A373999.a_eq_b, A373999.a_eq_b] at he
    exact congrArg (· + 1) (A373999.injective_b he)
  · intro m hm
    change 1 ≤ m at hm
    have res : ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
      rcases (show m.primeFactors.card = 0 ∨ m.primeFactors.card = 1 ∨
          m.primeFactors.card = 2 ∨ 3 ≤ m.primeFactors.card by omega) with h | h | h | h
      · have hm1 : m = 1 := by
          have hs := Finset.card_eq_zero.mp h
          have hh := Nat.primeFactors_eq_empty.mp hs
          omega
        subst m
        exact ⟨1, le_rfl, by rw [A373999.a_eq_b, A373999.b_seed 0 (by decide)]; decide⟩
      · obtain ⟨p,e,hp,he,rfl⟩ := (isPrimePow_nat_iff m).mp (isPrimePow_iff_card_primeFactors_eq_one.mpr h)
        exact A373999.prime_power_occurs p e hp he
      · exact h₁ m h
      · exact h₂ m h
    exact res

private theorem necessity (h : type_of% @OMA.S_oeis_a373999.main) : H1 ∧ H2 := by
  have aux (m : ℕ) (hk : 0 < m.primeFactors.card) : ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
    have hm : 1 ≤ m := by
      by_contra! hh
      have : m = 0 := by omega
      simp [this] at hk
    exact h.2.2 (show m ∈ {m : ℕ | 1 ≤ m} from hm)
  exact ⟨fun m hm ↦ aux m (by omega), fun m hm ↦ aux m (by omega)⟩

end OMA.R_oeis_a373999_R1
