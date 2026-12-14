import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R4_H2_R2_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R1.H3.R4.H2.R2.H1.R1.H3: each r in S divides at most one 1+q, so every element is reached from a minimal one by iterating the unique successor fewer than D times
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R4_H2_R2_H1_R1.H3 := by
  intro S c k L D hc hS hdiv hL hD
  obtain ⟨Mn, hMn⟩ : ∃ Mn : Finset ℕ, Mn = S.filter (fun p => ∀ r ∈ S, ¬ r ∣ 1 + p) := ⟨_, rfl⟩
  rw [← hMn] at hL
  have key : ∀ r ∈ S, ∀ q1 ∈ S, ∀ q2 ∈ S, r ∣ 1 + q1 → r ∣ 1 + q2 → q1 = q2 := by
    intro r hr q1 hq1 q2 hq2 h1 h2
    by_contra hne
    obtain ⟨hrp, hr2, hrc⟩ := hS r hr
    have h3 : r * r ∣ ∏ q ∈ S, (1 + q) := by
      have h4 : ({q1, q2} : Finset ℕ) ⊆ S := by
        intro y hy
        rcases Finset.mem_insert.1 hy with hy | hy
        · rw [hy]; exact hq1
        · rw [Finset.mem_singleton.1 hy]; exact hq2
      have h5 := Finset.prod_dvd_prod_of_subset _ _ (fun q => 1 + q) h4
      rw [Finset.prod_pair hne] at h5
      exact dvd_trans (Nat.mul_dvd_mul h1 h2) h5
    have h6 : r * r ∣ 2 ^ k * c * ∏ q ∈ S, q := dvd_trans h3 hdiv
    have hrc' : Nat.Coprime r c := (Nat.Prime.coprime_iff_not_dvd hrp).2 hrc
    have hr2' : Nat.Coprime r 2 := (Nat.coprime_primes hrp Nat.prime_two).2 hr2
    have h7 : Nat.Coprime r (2 ^ k * c) := Nat.Coprime.mul_right (Nat.Coprime.pow_right k hr2') hrc'
    have hcop : Nat.Coprime (r * r) (2 ^ k * c) := Nat.coprime_mul_iff_left.2 ⟨h7, h7⟩
    have h8 : r * r ∣ ∏ q ∈ S, q := hcop.dvd_of_dvd_mul_left h6
    obtain ⟨q0, hq0, hrq0⟩ := (Prime.dvd_finsetProd_iff hrp.prime _).1 (dvd_trans (dvd_mul_right r r) h8)
    have hq0p := (hS q0 hq0).1
    have hrq : r = q0 := (Nat.prime_dvd_prime_iff_eq hrp hq0p).1 hrq0
    subst hrq
    have hsplit : r * ∏ q ∈ S.erase r, q = ∏ q ∈ S, q := Finset.mul_prod_erase S (fun q => q) hq0
    rw [← hsplit] at h8
    have h9 : r ∣ ∏ q ∈ S.erase r, q := Nat.dvd_of_mul_dvd_mul_left hrp.pos h8
    obtain ⟨q', hq', hrq'⟩ := (Prime.dvd_finsetProd_iff hrp.prime _).1 h9
    have hq'p := (hS q' (Finset.mem_of_mem_erase hq')).1
    have hrq2 : r = q' := (Nat.prime_dvd_prime_iff_eq hrp hq'p).1 hrq'
    exact (Finset.mem_erase.1 hq').1 hrq2.symm
  have hsuccex : ∀ r : ℕ, ∃ p : ℕ, (∃ q ∈ S, r ∣ 1 + q) → (p ∈ S ∧ r ∣ 1 + p) := by
    intro r
    by_cases h : ∃ q ∈ S, r ∣ 1 + q
    · obtain ⟨q, hq, hrq⟩ := h
      exact ⟨q, fun _ => ⟨hq, hrq⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose s hs using hsuccex
  have chainD : ∀ (m : ℕ) (j : ℕ), (∀ i ≤ j, s^[i] m ∈ S) → (∀ i < j, s^[i] m < s^[i+1] m ∧ s^[i] m ∣ 1 + s^[i+1] m) → j + 1 ≤ D := by
    intro m j hin hstep
    have hmono : ∀ i2 i1 : ℕ, i1 < i2 → i2 ≤ j → s^[i1] m < s^[i2] m := by
      intro i2
      induction i2 with
      | zero =>
        intro i1 h
        omega
      | succ n ih =>
        intro i1 h1 h2
        have h3 := (hstep n (by omega)).1
        rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h | h
        · exact lt_trans (ih i1 h (by omega)) h3
        · rw [h]
          exact h3
    apply hD (j + 1) (fun i : Fin (j + 1) => s^[i.val] m)
    · intro x y hxy
      exact hmono y.val x.val hxy (Nat.lt_succ_iff.1 y.isLt)
    · intro i
      exact hin i.val (Nat.lt_succ_iff.1 i.isLt)
    · intro i i' hii'
      have h0 := i'.isLt
      have h1 : i.val < j := by omega
      have h2 := (hstep i.val h1).2
      show s^[i.val] m ∣ 1 + s^[i'.val] m
      rw [hii']
      exact h2
  have main : ∀ p : ℕ, p ∈ S → ∃ m ∈ Mn, ∃ j, s^[j] m = p ∧ (∀ i ≤ j, s^[i] m ∈ S) ∧ (∀ i < j, s^[i] m < s^[i+1] m ∧ s^[i] m ∣ 1 + s^[i+1] m) := by
    intro p
    induction p using Nat.strong_induction_on with
    | _ p ih =>
      intro hp
      by_cases hmin : ∀ r ∈ S, ¬ r ∣ 1 + p
      · refine ⟨p, by rw [hMn]; exact Finset.mem_filter.2 ⟨hp, hmin⟩, 0, rfl, ?_, ?_⟩
        · intro i hi
          have hi0 : i = 0 := by omega
          rw [hi0]
          exact hp
        · intro i hi
          omega
      · push Not at hmin
        obtain ⟨r, hrS, hrp⟩ := hmin
        have hrlt : r < p := by
          obtain ⟨hrpr, hr2, _⟩ := hS r hrS
          obtain ⟨hppr, hp2, _⟩ := hS p hp
          obtain ⟨w, hw⟩ := hrp
          have hpodd : p % 2 = 1 := by
            rcases hppr.eq_two_or_odd with h | h <;> omega
          have hrodd : r % 2 = 1 := by
            rcases hrpr.eq_two_or_odd with h | h <;> omega
          have hr2le := hrpr.two_le
          rcases Nat.lt_or_ge w 2 with hw2 | hw2
          · have hw01 : w = 0 ∨ w = 1 := by omega
            rcases hw01 with h | h
            · rw [h] at hw
              omega
            · rw [h] at hw
              omega
          · have h5 : r * 2 ≤ r * w := Nat.mul_le_mul_left r hw2
            omega
        obtain ⟨m, hm, j, hj, hin, hstep⟩ := ih r hrlt hrS
        have hsr : s r = p := by
          have h1 := hs r ⟨p, hp, hrp⟩
          exact key r hrS (s r) h1.1 p hp h1.2 hrp
        refine ⟨m, hm, j + 1, ?_, ?_, ?_⟩
        · rw [Function.iterate_succ_apply', hj, hsr]
        · intro i hi
          rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hi) with h | h
          · exact hin i (by omega)
          · rw [h, Function.iterate_succ_apply', hj, hsr]
            exact hp
        · intro i hi
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
          · exact hstep i h
          · rw [h, Function.iterate_succ_apply', hj, hsr]
            exact ⟨hrlt, hrp⟩
  have hsubS : S ⊆ (Mn ×ˢ Finset.range D).image (fun x : ℕ × ℕ => s^[x.2] x.1) := by
    intro p hp
    obtain ⟨m, hm, j, hj, hin, hstep⟩ := main p hp
    have hjD := chainD m j hin hstep
    exact Finset.mem_image.2 ⟨(m, j), Finset.mem_product.2 ⟨hm, Finset.mem_range.2 (by omega)⟩, hj⟩
  calc S.card ≤ ((Mn ×ˢ Finset.range D).image (fun x : ℕ × ℕ => s^[x.2] x.1)).card := Finset.card_le_card hsubS
    _ ≤ (Mn ×ˢ Finset.range D).card := Finset.card_image_le
    _ = Mn.card * D := by rw [Finset.card_product, Finset.card_range]
    _ ≤ L * D := Nat.mul_le_mul_right D hL
