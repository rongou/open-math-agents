-- Credit: @MBimrose
import OMAStatements.S_oeis_a356751

-- Builds on statements/oeis-a356751.lean (lefttosolve main)

/-!
# Reduction oeis-a356751.R2 of A356751 (Ripà's polynomial-primality count)

`T m` says that more than half of the values `x ^ 2 - x + m`, `x = 1, …, m`, are prime; the pinned
target says that the set of such `m` is exactly the sixteen listed values `3, 5, …, 377`.

A numeric cutoff alone splits nothing, so this file **proves two structural eliminations** and then
reduces the target to one residual statement about a smaller class of integers:

* `even_not_term` (proved here): no even `m` is a term.  If `m` is even then `x ^ 2 - x + m` is even
  for every `x ≥ 1`, so a prime value must equal `2`, which forces `x * (x - 1) = 2 - m ≤ 0`, i.e.
  `x = 1`; the prime count is therefore at most `1`, while `T m` needs it to exceed `m / 2 ≥ 1`.
* `three_dvd_not_term` (proved here): no multiple of `3` with `m ≥ 6` is a term.  For `x ≡ 0, 1`
  `(mod 3)` the value `x ^ 2 - x + m` is divisible by `3`, so a prime value there must equal `3`,
  which forces `x * (x - 1) = 3 - m < 0`; only the class `x ≡ 2 (mod 3)`, at most `m / 3 + 1`
  members below `m`, can contribute, and `2 * (m / 3 + 1) ≤ m` for `m ≥ 6`.

What is left after these two proofs is `m` odd and coprime to `3` — one integer in three instead of
every integer — and the file splits that remainder into a finite certificate and a residual core:

* `H1` — the finite certificate: up to `377` the terms are exactly the sixteen listed values.
* `H2` — the residual core: an odd `m` coprime to `3` above `377` is not a term.  This is a statement
  about a different class of arguments than the target (two residue conditions), not a numeric
  cutoff of the same predicate, and it is where the remaining open content lives: by Bateman–Horn
  the density of primes among `x ^ 2 - x + m` for `x ≤ m` is about `1 / log m`, but no proof excludes
  a single large `m` from exceeding half.

`main` is not a glue job: it consumes `H1` and `H2` only after the two proved eliminations have
removed every even `m` and every multiple of `3` with `m ≥ 6`.
-/

namespace OMA.R_oeis_a356751_R2

open OMA.S_oeis_a356751

/-- The finite certificate: up to `377` the terms are exactly the sixteen listed values. -/
def H1 : Prop :=
  ∀ m : ℕ, m ≤ 377 →
    (T m ↔ m ∈ ({3, 5, 7, 11, 17, 41, 47, 59, 67, 101, 107, 161, 221, 227, 347, 377} : Set ℕ))

/-- Residual core: an odd `m` coprime to `3` above `377` is not a term. -/
def H2 : Prop := ∀ m : ℕ, Odd m → ¬ 3 ∣ m → 377 < m → ¬ T m

theorem even_not_term (m : ℕ) (hm : 0 < m) (he : Even m) : ¬ T m := by
  rintro ⟨-, hlt⟩
  have hm2 : 2 ≤ m := by
    obtain ⟨k, hk⟩ := he
    omega
  have hsub : (Finset.Icc 1 m).filter (fun x => (x ^ 2 - x + m).Prime) ⊆ {1} := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton] at hx ⊢
    obtain ⟨⟨h1x, -⟩, hpx⟩ := hx
    have hfac : x * (x - 1) = x ^ 2 - x := by
      rw [Nat.mul_sub_left_distrib, pow_two]
      simp
    have hmul : Even (x * (x - 1)) := by
      rcases Nat.even_or_odd x with hx | hx
      · exact Nat.even_mul.mpr (Or.inl hx)
      · rcases hx with ⟨k, hk⟩
        exact Nat.even_mul.mpr (Or.inr ⟨k, by omega⟩)
    have hev : Even (x ^ 2 - x + m) := by
      rw [← hfac]
      exact hmul.add he
    have h2v : x ^ 2 - x + m = 2 := by
      rcases Nat.Prime.eq_two_or_odd hpx with h | h
      · exact h
      · obtain ⟨k, hk⟩ := hev
        omega
    have hone : x * (x - 1) + m = 2 := by
      rw [hfac]
      exact h2v
    have hzero : x * (x - 1) = 0 := by omega
    rcases Nat.mul_eq_zero.mp hzero with h | h
    · omega
    · omega
  have hcard : ((Finset.Icc 1 m).filter (fun x => (x ^ 2 - x + m).Prime)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    have ha1 := hsub ha
    have hb1 := hsub hb
    simp only [Finset.mem_singleton] at ha1 hb1
    rw [ha1, hb1]
  omega

/-- A multiple of `3` that is at least `6` is never a term: for `x ≡ 0, 1 (mod 3)` the value
`x ^ 2 - x + m` is a multiple of `3`, so a prime value there would have to equal `3`, which forces
`x * (x - 1) = 3 - m < 0`; hence only the residue class `x ≡ 2 (mod 3)` can contribute, and that
class has at most `m / 3 + 1` members below `m`. -/
theorem three_dvd_not_term (m : ℕ) (hm : 6 ≤ m) (hd : 3 ∣ m) : ¬ T m := by
  rintro ⟨-, hlt⟩
  have hfac : ∀ x : ℕ, x * (x - 1) = x ^ 2 - x := by
    intro x
    rw [Nat.mul_sub_left_distrib, pow_two]
    simp
  have hsub : ((Finset.Icc 1 m).filter (fun x => (x ^ 2 - x + m).Prime))
      ⊆ (Finset.range (m / 3 + 1)).image (fun i => 3 * i + 2) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx
    obtain ⟨⟨h1x, hxm⟩, hpx⟩ := hx
    have step : ∀ y : ℕ, (y % 3 = 0 ∨ y % 3 = 1) → 3 ∣ y * (y - 1) := by
      rintro y (h | h)
      · exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) (y - 1)
      · have hy : (y - 1) % 3 = 0 := by omega
        exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hy) y
    have bad : x % 3 = 0 ∨ x % 3 = 1 → False := by
      rintro h
      have hxx := step x h
      have hval : 3 ∣ x ^ 2 - x + m := by
        rw [← hfac x]
        exact dvd_add hxx hd
      have heq : x ^ 2 - x + m = 3 := (Nat.Prime.dvd_iff_eq hpx (by norm_num)).mp hval
      rw [← hfac x] at heq
      omega
    have hmod : x % 3 = 2 := by
      by_contra h
      exact bad (by omega)
    have hxeq : x = 3 * (x / 3) + 2 := by
      have := Nat.div_add_mod x 3
      omega
    refine Finset.mem_image.mpr ⟨x / 3, ?_, ?_⟩
    · rw [Finset.mem_range]
      omega
    · omega
  have hcard : ((Finset.Icc 1 m).filter (fun x => (x ^ 2 - x + m).Prime)).card ≤ m / 3 + 1 := by
    have h1 := Finset.card_le_card hsub
    have h2 : ((Finset.range (m / 3 + 1)).image (fun i => 3 * i + 2)).card ≤ m / 3 + 1 := by
      have h := Finset.card_image_le (s := Finset.range (m / 3 + 1)) (f := fun i => 3 * i + 2)
      rwa [Finset.card_range] at h
    omega
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a356751.main := by
  intro h1 h2
  ext m
  constructor
  · intro hmT
    have hpos : 0 < m := hmT.1
    by_cases hle : m ≤ 377
    · exact (h1 m hle).mp hmT
    · have hgt : 377 < m := by omega
      have hodd : Odd m := by
        rcases Nat.even_or_odd m with he | ho
        · exact absurd hmT (even_not_term m hpos he)
        · exact ho
      have hnd : ¬ 3 ∣ m := by
        rintro hd
        rcases Nat.lt_or_ge m 6 with hlt6 | hge6
        · obtain ⟨k, hk⟩ := hd
          omega
        · exact three_dvd_not_term m hge6 hd hmT
      exact absurd hmT (h2 m hodd hnd hgt)
  · intro hL
    have hle : m ≤ 377 := by
      have hL' := hL
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hL'
      rcases hL' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    exact (h1 m hle).mpr hL


end OMA.R_oeis_a356751_R2
