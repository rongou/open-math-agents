-- Credit: @MBimrose
import OMAReductions.R_oeis_a308617_R1

/-!
# Reduction `oeis-a308617.R1.H1.R2`

Splits step `oeis-a308617.R1.H1` (of the merged reduction `reductions/oeis-a308617.R1.lean`) into two
strictly weaker statements.  `R1.H1` is a statement the lefttosolve closer tracker counts towards
solving A308617.

Setup: `p > 8` is a prime, `i` divides `lcm(1..p)`, has `p`-adic valuation exactly `1` and satisfies
`A088387(i) = p`.  `R1.H1` bounds the number of witnesses

  `{ x in [i/2, 2i] : p | x, A088387(x) = p, no prime lies between i and x }`

by two.  The split is by the multiplicative spread of three witnesses:

* `H1` -- any three distinct witnesses satisfy `max < 2 * min`.  **Proved below** from Bertrand plus
  the transitivity of "no prime between two witnesses": for witnesses `x < y` the intervals
  `[min i x, max i x]` and `[min i y, max i y]` cover `(x, y)`, so a prime strictly between `x` and
  `y` would be a prime inside one of them; and `y = 2 * x` is impossible because then a Bertrand
  prime `t` with `x < t <= 2 * x = y` must equal `y`, an even number above two.  Hence every pair of
  witnesses lies in a factor-two window, and so does every triple.
* `H2` -- three distinct witnesses inside a factor-two window cannot exist.  This is the surviving
  core: a prime-gap statement about `p`-smooth numbers (the merged R2 machinery already proves that a
  triple forces gap width above `49` and least winning power above `23`), of Cramér strength.
-/

namespace OMA.R_oeis_a308617_R1_H1_R2

open Nat Finset OMA.S_oeis_a308617

/-- A prime strictly between witnesses `x < y` would sit in one of the two prime-free intervals
`[min i x, max i x]` and `[min i y, max i y]`, which together cover `(x, y)`. -/
theorem no_prime_lt {i x y : ℕ}
    (hxfree : ∀ t ∈ Icc (min i x) (max i x), ¬ t.Prime)
    (hyfree : ∀ t ∈ Icc (min i y) (max i y), ¬ t.Prime) (_hlt : x < y) :
    ∀ t : ℕ, t.Prime → x < t → t < y → False := by
  intro t htp hxt hty
  by_cases hti : t ≤ i
  · refine hxfree t (mem_Icc.mpr ⟨?_, ?_⟩) htp
    · exact le_trans (min_le_right i x) hxt.le
    · exact le_trans hti (le_max_left i x)
  · refine hyfree t (mem_Icc.mpr ⟨?_, ?_⟩) htp
    · exact le_trans (min_le_left i y) (by omega)
    · exact le_trans hty.le (le_max_right i y)

/-- Two witnesses of one prime-free window: no prime lies strictly between them. -/
theorem no_prime_between {i x y : ℕ}
    (hxfree : ∀ t ∈ Icc (min i x) (max i x), ¬ t.Prime)
    (hyfree : ∀ t ∈ Icc (min i y) (max i y), ¬ t.Prime) (hne : x ≠ y) :
    ∀ t : ℕ, t.Prime → min x y < t → t < max x y → False := by
  intro t htp hlo hhi
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [min_eq_left hlt.le] at hlo
    rw [max_eq_right hlt.le] at hhi
    exact no_prime_lt hxfree hyfree hlt t htp hlo hhi
  · rw [min_eq_right hgt.le] at hlo
    rw [max_eq_left hgt.le] at hhi
    exact no_prime_lt hyfree hxfree hgt t htp hlo hhi

/-- Any two distinct witnesses lie in a factor-two window (Bertrand). -/
theorem pair_spread {i x y : ℕ} (hx2 : 2 ≤ x) (hy2 : 2 ≤ y)
    (hxfree : ∀ t ∈ Icc (min i x) (max i x), ¬ t.Prime)
    (hyfree : ∀ t ∈ Icc (min i y) (max i y), ¬ t.Prime) (hne : x ≠ y) :
    max x y < 2 * min x y := by
  by_contra! bad
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [min_eq_left hlt.le, max_eq_right hlt.le] at bad
    obtain ⟨t, htp, hxt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul x (by omega)
    rcases lt_or_eq_of_le (hle.trans bad) with hty | hty
    · exact no_prime_lt hxfree hyfree hlt t htp hxt hty
    · have htwo : t = 2 * x := by omega
      rcases htp.eq_two_or_odd with h2 | ho
      · omega
      · omega
  · rw [min_eq_right hgt.le, max_eq_left hgt.le] at bad
    obtain ⟨t, htp, hyt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul y (by omega)
    rcases lt_or_eq_of_le (hle.trans bad) with htx | htx
    · exact no_prime_lt hyfree hxfree hgt t htp hyt htx
    · have htwo : t = 2 * y := by omega
      rcases htp.eq_two_or_odd with h2 | ho
      · omega
      · omega

/-- Split off: three witnesses always fit in a factor-two window. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 8 < p → ∀ i ∈ ((Icc 1 p).lcm id).divisors,
    i.factorization p = 1 → a088387 i = p →
    ∀ x ∈ (Icc (i / 2) (2 * i)).filter (fun x => p ∣ x ∧ a088387 x = p ∧
        ∀ t ∈ Icc (min i x) (max i x), ¬ t.Prime),
    ∀ y ∈ (Icc (i / 2) (2 * i)).filter (fun x => p ∣ x ∧ a088387 x = p ∧
        ∀ t ∈ Icc (min i x) (max i x), ¬ t.Prime),
    ∀ z ∈ (Icc (i / 2) (2 * i)).filter (fun x => p ∣ x ∧ a088387 x = p ∧
        ∀ t ∈ Icc (min i x) (max i x), ¬ t.Prime),
    x ≠ y → x ≠ z → y ≠ z → max x (max y z) < 2 * min x (min y z)

/-- Surviving core: three distinct witnesses inside a factor-two window are impossible. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 8 < p → ∀ i ∈ ((Icc 1 p).lcm id).divisors,
    i.factorization p = 1 → a088387 i = p →
    ∀ x ∈ (Icc (i / 2) (2 * i)).filter (fun x => p ∣ x ∧ a088387 x = p ∧
        ∀ t ∈ Icc (min i x) (max i x), ¬ t.Prime),
    ∀ y ∈ (Icc (i / 2) (2 * i)).filter (fun x => p ∣ x ∧ a088387 x = p ∧
        ∀ t ∈ Icc (min i x) (max i x), ¬ t.Prime),
    ∀ z ∈ (Icc (i / 2) (2 * i)).filter (fun x => p ∣ x ∧ a088387 x = p ∧
        ∀ t ∈ Icc (min i x) (max i x), ¬ t.Prime),
    x ≠ y → x ≠ z → y ≠ z → ¬ (max x (max y z) < 2 * min x (min y z))

/-- `H1` holds: pairwise Bertrand windows, then a min/max substitution. -/
theorem h1_holds : H1 := by
  intro p hp hlarge i hi hival hlabel x hx y hy z hz hxy hxz hyz
  have hpi : p ∣ i := by
    have hdiv : p ^ i.factorization p ∣ i := Nat.ordProj_dvd i p
    rw [hival] at hdiv
    simpa using hdiv
  have hL0 : (Icc 1 p).lcm id ≠ 0 := by
    rw [Finset.lcm_ne_zero_iff]
    intro a ha
    have := (mem_Icc.mp ha).1
    simp only [id_eq]
    omega
  have hi0 : i ≠ 0 := by
    intro h
    subst h
    exact hL0 (zero_dvd_iff.mp (Nat.mem_divisors.mp hi).1)
  have hip : p ≤ i := Nat.le_of_dvd (Nat.pos_of_ne_zero hi0) hpi
  have hi5 : 5 ≤ i := by
    have := hp.two_le
    omega
  have hx2 : 2 ≤ x := by
    have := (mem_Icc.mp (mem_filter.mp hx).1).1
    omega
  have hy2 : 2 ≤ y := by
    have := (mem_Icc.mp (mem_filter.mp hy).1).1
    omega
  have hz2 : 2 ≤ z := by
    have := (mem_Icc.mp (mem_filter.mp hz).1).1
    omega
  have hxf := (mem_filter.mp hx).2.2.2
  have hyf := (mem_filter.mp hy).2.2.2
  have hzf := (mem_filter.mp hz).2.2.2
  have hxy' : max x y < 2 * min x y := pair_spread hx2 hy2 hxf hyf hxy
  have hxz' : max x z < 2 * min x z := pair_spread hx2 hz2 hxf hzf hxz
  have hyz' : max y z < 2 * min y z := pair_spread hy2 hz2 hyf hzf hyz
  have key : ∀ a b : ℕ, (a = x ∨ a = y ∨ a = z) → (b = x ∨ b = y ∨ b = z) → a ≠ b →
      max a b < 2 * min a b := by
    rintro a b (rfl | rfl | rfl) (rfl | rfl | rfl) hne
    · exact absurd rfl hne
    · exact hxy'
    · exact hxz'
    · rwa [max_comm, min_comm]
    · exact absurd rfl hne
    · exact hyz'
    · rwa [max_comm, min_comm]
    · rwa [max_comm, min_comm]
    · exact absurd rfl hne
  have hm_mem : min x (min y z) = x ∨ min x (min y z) = y ∨ min x (min y z) = z := by
    rcases min_choice x (min y z) with h | h
    · exact Or.inl h
    · rcases min_choice y z with h2 | h2
      · exact Or.inr (Or.inl (h.trans h2))
      · exact Or.inr (Or.inr (h.trans h2))
  have hM_mem : max x (max y z) = x ∨ max x (max y z) = y ∨ max x (max y z) = z := by
    rcases max_choice x (max y z) with h | h
    · exact Or.inl h
    · rcases max_choice y z with h2 | h2
      · exact Or.inr (Or.inl (h.trans h2))
      · exact Or.inr (Or.inr (h.trans h2))
  have hmleM : min x (min y z) ≤ max x (max y z) :=
    le_trans (min_le_left x (min y z)) (le_max_left x (max y z))
  have hmne : min x (min y z) ≠ max x (max y z) := by
    intro h
    have hxm : x ≤ min x (min y z) := by rw [h]; exact le_max_left x (max y z)
    have hym : y ≤ min x (min y z) := by
      rw [h]
      exact le_trans (le_max_left y z) (le_max_right x (max y z))
    have h1 : x = min x (min y z) := le_antisymm hxm (min_le_left x (min y z))
    have h2 : y = min x (min y z) :=
      le_antisymm hym (le_trans (min_le_right x (min y z)) (min_le_left y z))
    exact hxy (h1.trans h2.symm)
  have hstep := key _ _ hm_mem hM_mem hmne
  rwa [max_eq_right hmleM, min_eq_left hmleM] at hstep

theorem main : H1 → H2 → OMA.R_oeis_a308617_R1.H1 := by
  intro h1 h2 p hp hlarge i hi hival hlabel
  by_contra! bad
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card_iff.mp bad
  exact h2 p hp hlarge i hi hival hlabel x hx y hy z hz hxy hxz hyz
    (h1 p hp hlarge i hi hival hlabel x hx y hy z hz hxy hxz hyz)

end OMA.R_oeis_a308617_R1_H1_R2
