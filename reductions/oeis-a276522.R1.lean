import OMAStatements.S_oeis_a276522

-- Reduction oeis-a276522.R1 of A276522: Zero terms of A276520.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The 25 listed indices are checked in this file. For `n ≤ 2551` the predicate
`HasDecomposition n` is decided against the explicit list `AList` of the A274987 terms
below 2552, using a trial-division primality certificate `pr` and `Nat.log`.
The two hypotheses are the remaining tail, split by the parity of `n`, which is
exactly the coefficient `1` or `2` in the decomposition.
-/

namespace OMA.R_oeis_a276522_R1

open OMA.S_oeis_a276522

/-- The even part of the tail: every even `n > 2551` has a decomposition. -/
def H1 : Prop := ∀ n : ℕ, 2551 < n → n % 2 = 0 → HasDecomposition n

/-- The odd part of the tail: every odd `n > 2551` has a decomposition. -/
def H2 : Prop := ∀ n : ℕ, 2551 < n → n % 2 = 1 → HasDecomposition n

section

/-- The primes `p ≤ 2551` of A274987 (computed from the definition). -/
private def AList : List ℕ := [3, 5, 7, 11, 13, 17, 23, 31, 37, 53, 59, 61, 73, 79, 83, 89, 101, 103, 109, 127, 137, 139, 149, 173, 179, 193, 223, 229, 257, 263, 293, 307, 313, 337, 347, 349, 359, 367, 389, 397, 409, 419, 439, 449, 461, 467, 487, 491, 521, 547, 571, 577, 599, 601, 619, 631, 647, 661, 701, 719, 739, 757, 797, 811, 827, 839, 857, 859, 881, 887, 911, 937, 967, 971, 991, 997, 1009, 1019, 1039, 1049, 1061, 1069, 1091, 1103, 1117, 1123, 1153, 1171, 1187, 1193, 1237, 1291, 1307, 1373, 1447, 1471, 1487, 1523, 1531, 1571, 1583, 1597, 1607, 1621, 1663, 1667, 1697, 1741, 1753, 1783, 1823, 1831, 1871, 1901, 1907, 1933, 1951, 1993, 1997, 2003, 2017, 2027, 2063, 2081, 2087, 2131, 2137, 2153, 2161, 2213, 2221, 2237, 2243, 2287, 2293, 2311, 2347, 2357, 2371, 2377, 2381, 2423, 2441, 2467, 2473, 2503, 2543, 2551]

private def memA (p : ℕ) : Bool := AList.contains p

/-- Trial division up to the square root: `prAux n f d` tests `d, d+1, ...` with fuel `f`. -/
private def prAux (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if n < d * d then true else if n % d = 0 then false else prAux n f (d + 1)

private def pr (n : ℕ) : Bool := decide (2 ≤ n) && prAux n n 2

private theorem prAux_sound (n : ℕ) (hn : 2 ≤ n) : ∀ (f d : ℕ), prAux n f d = true →
    (∀ m, 2 ≤ m → m < d → ¬ m ∣ n) → n.Prime := by
  intro f
  induction f with
  | zero => intro d h; simp [prAux] at h
  | succ f ih =>
    intro d h hd
    unfold prAux at h
    split_ifs at h with h1 h2
    · by_contra hp
      have h3 := Nat.minFac_sq_le_self (by omega) hp
      have h4 : n.minFac < d := by
        by_contra hc
        have : d * d ≤ n.minFac * n.minFac := Nat.mul_le_mul (by omega) (by omega)
        nlinarith
      exact hd _ (Nat.minFac_prime (by omega)).two_le h4 (Nat.minFac_dvd n)
    · exact ih (d + 1) h (fun m hm hlt => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h5 | h5
        · exact hd m hm h5
        · subst h5; exact fun hdv => h2 (Nat.mod_eq_zero_of_dvd hdv))

private theorem pr_sound {n : ℕ} (h : pr n = true) : n.Prime := by
  unfold pr at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  exact prAux_sound n h.1 n 2 h.2 (fun m hm hlt => by omega)

private theorem prAux_complete (n : ℕ) (hn : 2 ≤ n) (hp : n.Prime) :
    ∀ (f d : ℕ), 2 ≤ d → d ≤ n → n + 1 ≤ f + d → prAux n f d = true := by
  intro f
  induction f with
  | zero => intro d hd hdn hfuel; omega
  | succ f ih =>
    intro d hd hdn hfuel
    unfold prAux
    split_ifs with h1 h2
    · rfl
    · exfalso
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero h2
      rcases (Nat.dvd_prime hp).mp hdvd with h | h
      · omega
      · have hle : n * n ≤ n := by rw [h] at h1; omega
        nlinarith [hn]
    · have hdd : d * d ≤ n := by omega
      have hlt : d < n := by nlinarith [hd, hdd]
      exact ih (d + 1) (by omega) (by omega) (by omega)

private theorem pr_complete {n : ℕ} (hp : n.Prime) : pr n = true := by
  unfold pr
  rw [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hp.two_le, prAux_complete n hp.two_le hp n 2 (by omega) hp.two_le (by omega)⟩

private def inAb (p : ℕ) : Bool :=
  decide (2 ≤ p) && pr p && pr (2 * 3 ^ Nat.log 3 (2 * p - 1) - p)

private theorem inAb_sound {p : ℕ} (h : inAb p = true) : inA274987 p := by
  have h' := h
  unfold inAb at h'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
  obtain ⟨⟨h2, hp⟩, hc⟩ := h'
  exact ⟨pr_sound hp, pr_sound hc⟩

private theorem inAb_complete {p : ℕ} (hp : inA274987 p) : inAb p = true := by
  obtain ⟨hpp, hpc⟩ := hp
  unfold inAb
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨hpp.two_le, pr_complete hpp⟩, pr_complete hpc⟩

private theorem AList_ok : AList.all inAb = true := by decide +kernel

private theorem AList_complete :
    ∀ p : ℕ, p < 2552 → inAb p = true → memA p = true := by
  intro p hp
  interval_cases p <;> decide +kernel

private theorem memA_iff {p : ℕ} (hp : p ≤ 2551) : memA p = true ↔ inA274987 p := by
  constructor
  · intro h
    have hmem : p ∈ AList := List.contains_iff_mem.mp h
    exact inAb_sound (List.all_eq_true.mp AList_ok p hmem)
  · intro h
    have hin : inAb p = true := inAb_complete h
    have hlt : p < 2552 := by omega
    exact AList_complete p hlt hin

private def hasDecB (n : ℕ) : Bool :=
  AList.any fun p =>
    decide (p < n) && decide ((n - p) % coefficient n = 0) && memA ((n - p) / coefficient n)

private theorem hasDecB_iff {n : ℕ} (hn : n ≤ 2551) : HasDecomposition n ↔ hasDecB n = true := by
  constructor
  · rintro ⟨p, q, hp, hq, heq⟩
    have hc : coefficient n = 1 ∨ coefficient n = 2 := by
      unfold coefficient; split <;> omega
    have hcpos : 0 < coefficient n := by rcases hc with h | h <;> omega
    have hq2 : 2 ≤ q := hq.1.two_le
    have hpn : p < n := by
      rcases hc with h | h
      · rw [h] at heq; omega
      · rw [h] at heq; omega
    have hqle : q ≤ 2551 := by
      rcases hc with h | h
      · rw [h] at heq; omega
      · rw [h] at heq; omega
    have hple : p ≤ 2551 := by omega
    have hmp : memA p = true := (memA_iff hple).mpr hp
    have hmq : memA q = true := (memA_iff hqle).mpr hq
    have hpAL : p ∈ AList := List.contains_iff_mem.mp hmp
    have hsub : n - p = coefficient n * q := by
      rcases hc with h | h <;> rw [h] at heq ⊢ <;> omega
    have hmod : (n - p) % coefficient n = 0 := by
      rw [hsub]; exact Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _)
    have hdiv : (n - p) / coefficient n = q := by
      rw [hsub]; exact Nat.mul_div_cancel_left q hcpos
    refine List.any_eq_true.mpr ⟨p, hpAL, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hpn, hmod⟩, by rw [hdiv]; exact hmq⟩
  · intro h
    rcases List.any_eq_true.mp h with ⟨p, hpAL, hpred⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
    obtain ⟨⟨hpn, hmod⟩, hmq⟩ := hpred
    have hc : coefficient n = 1 ∨ coefficient n = 2 := by
      unfold coefficient; split <;> omega
    have hcpos : 0 < coefficient n := by rcases hc with h | h <;> omega
    have hple : p ≤ 2551 := by omega
    have hqle : (n - p) / coefficient n ≤ 2551 := by
      have h1 : (n - p) / coefficient n ≤ n - p := Nat.div_le_self _ _
      omega
    have hpA : inA274987 p := (memA_iff hple).1 (List.contains_iff_mem.mpr hpAL)
    have hqA : inA274987 ((n - p) / coefficient n) := (memA_iff hqle).1 hmq
    have hdvd : coefficient n ∣ n - p := Nat.dvd_of_mod_eq_zero hmod
    have heq' : coefficient n * ((n - p) / coefficient n) = n - p := by
      rw [Nat.mul_comm]; exact Nat.div_mul_cancel hdvd
    refine ⟨p, (n - p) / coefficient n, hpA, hqA, ?_⟩
    have hpnle : p ≤ n := by omega
    rcases hc with h | h <;> rw [h] at heq' ⊢ <;> omega

set_option maxHeartbeats 4000000 in
private theorem charac :
    ∀ n : ℕ, 1 ≤ n → n ≤ 2551 →
      (n ∈ ({1, 2, 3, 4, 5, 7, 32, 52, 55, 61, 128, 194, 214, 244, 292, 334, 388, 782, 902, 992, 1414, 1571, 1712, 1916, 2551} : Set ℕ) → hasDecB n = false) ∧
      (n ∉ ({1, 2, 3, 4, 5, 7, 32, 52, 55, 61, 128, 194, 214, 244, 292, 334, 388, 782, 902, 992, 1414, 1571, 1712, 1916, 2551} : Set ℕ) → hasDecB n = true) := by
  intro n h1 h2
  interval_cases n <;> decide +kernel

private theorem finite_part {n : ℕ} (hpos : 0 < n) (hle : n ≤ 2551) :
    ¬ HasDecomposition n ↔ n ∈ ({1, 2, 3, 4, 5, 7, 32, 52, 55, 61, 128, 194, 214, 244, 292, 334, 388, 782, 902, 992, 1414, 1571, 1712, 1916, 2551} : Set ℕ) := by
  have hchar := charac n hpos hle
  constructor
  · intro hnd
    by_contra hnot
    exact hnd ((hasDecB_iff hle).2 (hchar.2 hnot))
  · intro hmem hdec
    have hfalse : hasDecB n = false := hchar.1 hmem
    rw [(hasDecB_iff hle).1 hdec] at hfalse
    exact Bool.noConfusion hfalse

private theorem Zfacts {n : ℕ} (h : n ∈ ({1, 2, 3, 4, 5, 7, 32, 52, 55, 61, 128, 194, 214, 244, 292, 334, 388, 782, 902, 992, 1414, 1571, 1712, 1916, 2551} : Set ℕ)) : 0 < n ∧ n ≤ 2551 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a276522.main := by
  intro h1 h2
  ext n
  constructor
  · rintro ⟨hpos, hnd⟩
    by_contra hnot
    by_cases hle : n ≤ 2551
    · exact hnot ((finite_part hpos hle).1 hnd)
    · have hgt : 2551 < n := by omega
      have hcases : n % 2 = 0 ∨ n % 2 = 1 := by omega
      rcases hcases with h0 | h1'
      · exact hnd (h1 n hgt h0)
      · exact hnd (h2 n hgt h1')
  · intro hmem
    have hf := Zfacts hmem
    exact ⟨hf.1, (finite_part hf.1 hf.2).2 hmem⟩

end

end OMA.R_oeis_a276522_R1
