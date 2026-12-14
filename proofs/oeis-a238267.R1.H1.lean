import OMAReductions.R_oeis_a238267_R1
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.IntervalCases

open OMA.S_oeis_a238267

private def form (x : ℕ) : Prop := x ≠ 0 ∧ (x.primeFactors.erase 2).card ≤ 1

private instance (x : ℕ) : Decidable (form x) := by unfold form; infer_instance

private theorem form_iff (x : ℕ) : IsForm x ↔ form x := by
  constructor
  · rintro ⟨a, c, p, hp, _, rfl⟩
    have nz : 2 ^ a * p ^ c ≠ 0 := mul_ne_zero (pow_ne_zero _ (by decide)) (pow_ne_zero _ hp.ne_zero)
    refine ⟨nz, Finset.card_le_one_iff.mpr ?_⟩
    have aux (z : ℕ) (hz : z ∈ (2 ^ a * p ^ c).primeFactors.erase 2) : z = p := by
      obtain ⟨hz2, hz⟩ := Finset.mem_erase.mp hz
      obtain ⟨hzp, hzd⟩ := (Nat.mem_primeFactors_of_ne_zero nz).mp hz
      rcases hzp.dvd_mul.mp hzd with h | h
      · exact (hz2 ((Nat.prime_two.dvd_iff_eq hzp.ne_one).mp (hzp.dvd_of_dvd_pow h)).symm).elim
      · exact ((hp.dvd_iff_eq hzp.ne_one).mp (hzp.dvd_of_dvd_pow h)).symm
    exact fun {a b} ha hb => (aux _ ha).trans (aux _ hb).symm
  · rintro ⟨hx, h⟩
    have hsub : ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ x.primeFactors ⊆ {2, p} := by
      by_cases hn : (x.primeFactors.erase 2).Nonempty
      · obtain ⟨p, hp⟩ := hn
        obtain ⟨hp2, hpF⟩ := Finset.mem_erase.mp hp
        refine ⟨p, ((Nat.mem_primeFactors_of_ne_zero hx).mp hpF).1, hp2, ?_⟩
        intro z hz
        by_cases h2 : z = 2
        · simp [h2]
        · have hzp := Finset.card_le_one_iff.mp h (Finset.mem_erase.mpr ⟨h2, hz⟩) hp
          simp [hzp]
      · refine ⟨3, by decide, by decide, ?_⟩
        intro z hz
        by_cases h2 : z = 2
        · simp [h2]
        · exact (hn ⟨z, Finset.mem_erase.mpr ⟨h2, hz⟩⟩).elim
    obtain ⟨p, hp, hp2, hs⟩ := hsub
    refine ⟨x.factorization 2, x.factorization p, p, hp, hp.odd_of_ne_two hp2, ?_⟩
    calc
      x = ∏ z ∈ x.primeFactors, z ^ x.factorization z :=
        Nat.prod_primeFactors_pow_factorization hx
      _ = ∏ z ∈ ({2, p} : Finset ℕ), z ^ x.factorization z := by
        apply Finset.prod_subset hs
        intro z _ hz
        have hz' : x.factorization z = 0 := by
          by_contra hn
          exact hz (by simpa using Finsupp.mem_support_iff.mpr hn)
        simp [hz']
      _ = 2 ^ x.factorization 2 * p ^ x.factorization p := by
        rw [Finset.prod_insert (by simpa [eq_comm] using hp2), Finset.prod_singleton]

private def waysComp (m : ℕ) : ℕ :=
  ((Finset.range (m + 1)).filter fun x => 2 * x ≤ m ∧ form x ∧ form (m - x)).card

private theorem ways_eq (m : ℕ) : ways m = waysComp m := by
  classical
  unfold ways waysComp
  congr 1
  ext x
  simp only [Finset.mem_filter, form_iff]

private def witnesses : List ℕ :=
  [2, 4, 6, 8, 10, 12, 14, 18, 20, 24, 26, 28, 30, 36, 42, 45, 48, 50, 56, 54, 60,
   80, 72, 81, 93, 84, 115, 90, 110, 105, 114, 108, 129, 120, 132, 144, 153, 205, 150,
   165, 186, 168, 189, 195, 204, 180, 231, 216, 234, 246, 210, 279, 276, 255, 240,
   252, 288, 270, 285, 342, 324, 348, 354, 300, 336, 315, 423, 447, 378, 408, 375,
   396, 560, 360, 489, 390, 486, 405, 435, 462, 564, 552, 450, 465, 420, 621, 504,
   495, 555, 480, 510, 627, 666, 540, 588, 525, 570, 585, 702, 732]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem table (i : ℕ) (hi : i < 100) :
    waysComp (witnesses[i]?.getD 0) = i + 1 := by
  interval_cases i <;> decide +kernel

theorem OMA.solution : OMA.R_oeis_a238267_R1.H1 := by
  intro n hmax hmin
  let i : Fin 100 := ⟨n - 1, by omega⟩
  refine ⟨witnesses[i.val]?.getD 0, ?_⟩
  rw [ways_eq, table i.val i.isLt]
  change n - 1 + 1 = n
  omega

