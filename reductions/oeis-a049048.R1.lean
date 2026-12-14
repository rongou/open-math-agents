import OMAStatements.S_oeis_a049048

-- Credit: @YizhiJiao

/-!
David Wilson asked whether two different factorials can both be 1 modulo a
composite number. If the indices are i < j, divide the two congruences to
get a second test involving only the consecutive factors from i + 1 to j.
The two remaining obstructions use a prime square or two distinct primes.
-/

namespace OMA.R_oeis_a049048_R1

/-- A repeated root at a prime does not lift to a repeated root at its square. -/
def H1 : Prop :=
  ∀ p i j : ℕ, p.Prime → 251 < p → 2 ≤ i → i + 3 ≤ j → j < p →
    (j = i + 4 → p % 8 = 1 ∨ p % 8 = 7) →
    p ^ 2 ∣ i.factorial - 1 → ¬ p ^ 2 ∣ (i + 1).ascFactorial (j - i) - 1

/-- For two distinct primes, the first prime's pair of hits cannot occur at
the second prime. The product bound limits the possible second primes. -/
def H2 : Prop :=
  ∀ p q i j : ℕ, p.Prime → q.Prime → 251 < p → p < q →
    2 ≤ i → i + 3 ≤ j → j < p →
    (j = i + 4 → p % 8 = 1 ∨ p % 8 = 7) →
    (j = i + 4 → q % 8 = 1 ∨ q % 8 = 7) →
    p * q ≤ min (i.factorial - 1) ((i + 1).ascFactorial (j - i) - 1) →
    p ∣ i.factorial - 1 → p ∣ (i + 1).ascFactorial (j - i) - 1 →
    q ∣ i.factorial - 1 → ¬ q ∣ (i + 1).ascFactorial (j - i) - 1

lemma index_lt_prime {p c n : ℕ} (hp : p.Prime) (hd : p ∣ c)
    (h : n.factorial ≡ 1 [MOD c]) : n < p := by
  by_contra! hin
  have he := h.of_dvd hd
  change n.factorial % p = 1 % p at he
  rw [Nat.mod_eq_zero_of_dvd (Nat.dvd_factorial hp.pos hin),
    Nat.mod_eq_of_lt hp.one_lt] at he
  omega

lemma block_hit {c i j : ℕ} (hij : i ≤ j) (hi : i.factorial ≡ 1 [MOD c])
    (hj : j.factorial ≡ 1 [MOD c]) : (i + 1).ascFactorial (j - i) ≡ 1 [MOD c] := by
  have h := hi.mul_right ((i + 1).ascFactorial (j - i))
  rw [Nat.factorial_mul_ascFactorial, show i + (j - i) = j by omega, one_mul] at h
  exact h.symm.trans hj

lemma gap_three {c i j : ℕ} (hc : 1 < c) (hnp : ¬ c.Prime)
    (hi : 2 ≤ i) (hij : i < j) (hj : j < c.minFac)
    (hd : c ∣ (i + 1).ascFactorial (j - i) - 1) : i + 3 ≤ j := by
  have hs := Nat.minFac_sq_le_self (by omega : 0 < c) hnp
  have hb : j ^ 2 < c := lt_of_lt_of_le (Nat.pow_lt_pow_left hj (by decide)) hs
  by_contra! hgap
  have hcand : j = i + 1 ∨ j = i + 2 := by omega
  rcases hcand with rfl | rfl
  · simp [Nat.ascFactorial_succ] at hd
    have := Nat.le_of_dvd (by omega : 0 < i) hd
    nlinarith
  · have hd' : c ∣ (i + 2) * (i + 1) - 1 := by
      simpa [Nat.ascFactorial_succ, Nat.add_assoc] using hd
    have hx : 0 < (i + 2) * (i + 1) - 1 := by
      have : 1 < (i + 2) * (i + 1) := by nlinarith
      omega
    have := Nat.le_of_dvd hx hd'
    have : (i + 2) * (i + 1) - 1 ≤ (i + 2) ^ 2 := by
      exact (Nat.sub_le _ _).trans (by nlinarith)
    omega

/-- Four consecutive integers have product one less than a square. Hence a gap
of four between two hits requires 2 to be a square at every odd prime factor. -/
lemma four_gap_prime {p c i : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (hd : p ∣ c)
    (h : (i + 1).ascFactorial 4 ≡ 1 [MOD c]) : p % 8 = 1 ∨ p % 8 = 7 := by
  let _ : Fact p.Prime := ⟨hp⟩
  apply (ZMod.exists_sq_eq_two_iff (p := p) hodd).mp
  have hmod : (((i + 1).ascFactorial 4 : ℕ) : ZMod p) = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr (h.of_dvd hd)
  have hx : (i + 1).ascFactorial 4 + 1 = ((i + 1) * (i + 4) + 1) ^ 2 := by
    simp [Nat.ascFactorial_succ]
    ring
  refine ⟨(((i + 1) * (i + 4) + 1 : ℕ) : ZMod p), ?_⟩
  calc
    (2 : ZMod p) = (((i + 1).ascFactorial 4 : ℕ) : ZMod p) + 1 := by
      rw [hmod]
      norm_num
    _ = _ := by rw [← Nat.cast_one (R := ZMod p), ← Nat.cast_add, hx, Nat.cast_pow, pow_two]

/- The hit sets are small. Compute their entries modulo each prime, then
check the exact integer gcd only for pairs that survive this first test. -/
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
lemma small_prime_gcd : ∀ p : Fin 252, p.val.Prime →
    ∀ i ∈ (Finset.Ico 2 p.val).filter (fun k => k.factorial % p.val = 1),
    ∀ j ∈ (Finset.Ico 2 p.val).filter (fun k => k.factorial % p.val = 1),
    i < j → Nat.gcd (i.factorial - 1) (j.factorial - 1) = p.val := by
  decide

lemma ordered {c i j : ℕ} (square : H1) (distinct : H2) (hc : 1 < c)
    (hnp : ¬ c.Prime) (hi : 2 ≤ i) (hij : i < j)
    (hf : i.factorial ≡ 1 [MOD c]) (hg : j.factorial ≡ 1 [MOD c]) : False := by
  let p := c.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hd : p ∣ c := Nat.minFac_dvd c
  have hjp : j < p := index_lt_prime hp hd hg
  have hfi : c ∣ i.factorial - 1 := hf.symm.dvd'
  have hfj : c ∣ j.factorial - 1 := hg.symm.dvd'
  have hdblock := (block_hit hij.le hf hg).symm.dvd'
  have hgap := gap_three hc hnp hi hij hjp hdblock
  have hpbig : 251 < p := by
    by_contra! hsmall
    have mem {k : ℕ} (hk : 2 ≤ k) (hlt : k < p) (h : k.factorial ≡ 1 [MOD c]) :
        k ∈ (Finset.Ico 2 p).filter (fun k => k.factorial % p = 1) := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_Ico.mpr ⟨hk, hlt⟩, Eq.trans (h.of_dvd hd) (Nat.mod_eq_of_lt hp.one_lt)⟩
    have he := small_prime_gcd ⟨p, by omega⟩ hp i (mem hi (by omega) hf)
      j (mem (by omega) hjp hg) hij
    change Nat.gcd (i.factorial - 1) (j.factorial - 1) = p at he
    have hcp := Nat.dvd_gcd hfi hfj
    rw [he] at hcp
    exact hnp (((Nat.dvd_prime_two_le hp (by omega)).mp hcp) ▸ hp)
  have four {r : ℕ} (hr : r.Prime) (hrd : r ∣ c) (he : j = i + 4) :
      r % 8 = 1 ∨ r % 8 = 7 := by
    have hbound : p ≤ r := Nat.minFac_le_of_dvd hr.two_le hrd
    have hx := block_hit hij.le hf hg
    rw [show j - i = 4 by omega] at hx
    exact four_gap_prime hr (by omega) hrd hx
  have hfourp := four hp hd
  obtain ⟨s, hs⟩ := hd
  have hsne : s ≠ 1 := by
    intro he
    have hcp : c = p := by simpa [he] using hs
    exact hnp (hcp ▸ hp)
  obtain ⟨q, hq, hqs⟩ := Nat.exists_prime_and_dvd hsne
  have hpqc : p * q ∣ c := by
    calc
      p * q ∣ p * s := Nat.mul_dvd_mul_left _ hqs
      _ = c := hs.symm
  have hqc : q ∣ c := (dvd_mul_left q p).trans hpqc
  have hpq : p ≤ q := Nat.minFac_le_of_dvd hq.two_le hqc
  by_cases he : p = q
  · subst q
    rw [← pow_two] at hpqc
    exact square p i j hp hpbig hi hgap hjp hfourp (hpqc.trans hfi) (hpqc.trans hdblock)
  · have hfactor : 0 < i.factorial - 1 := by
      have htwo := Nat.factorial_le (n := i) (m := 2) hi
      norm_num at htwo
      omega
    have hblockpos : 0 < (i + 1).ascFactorial (j - i) - 1 := by
      obtain ⟨k, hk⟩ : ∃ k, j - i = k + 1 := ⟨j - i - 1, by omega⟩
      rw [hk, Nat.ascFactorial_succ]
      have hpos := Nat.ascFactorial_pos i k
      have : 1 < (i + 1 + k) * (i + 1).ascFactorial k := by nlinarith [Nat.mul_le_mul_left (i + 1 + k) hpos]
      omega
    exact distinct p q i j hp hq hpbig (lt_of_le_of_ne hpq he) hi hgap hjp
      hfourp (four hq hqc) (le_min (Nat.le_of_dvd hfactor (hpqc.trans hfi))
        (Nat.le_of_dvd hblockpos (hpqc.trans hdblock)))
      ((Nat.minFac_dvd c).trans hfi) ((Nat.minFac_dvd c).trans hdblock)
      (hqc.trans hfi) (hqc.trans hdblock)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a049048.main := by
  intro h1 h2 c hc hnp i j hi hj hfi hfj
  have hit {k : ℕ} (h : k.factorial % c = 1) : k.factorial ≡ 1 [MOD c] := by
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hc] using h
  rcases lt_trichotomy i j with hij | he | hji
  · exact (ordered h1 h2 hc hnp hi hij (hit hfi) (hit hfj)).elim
  · exact he
  · exact (ordered h1 h2 hc hnp hj hji (hit hfj) (hit hfi)).elim

end OMA.R_oeis_a049048_R1
