import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H3_R1_H1_R2_H1_R1
import Mathlib

open Erdos142

theorem apfree_key (k N q : ℕ) (hk : 3 ≤ k) (hq : 2 * N ≤ q) (S : Finset ℕ)
    (hS : S ⊆ Finset.Icc 1 N) (hfree : (S : Set ℕ).IsAPOfLengthFree k) (x y : ZMod q)
    (hxy : ∀ i : Fin k, x + (i.val : ZMod q) * y ∈ S.image (fun n : ℕ => (n : ZMod q))) :
    y = 0 := by
  by_contra hy
  have hex : ∀ i : ℕ, ∃ s : ℕ, i < k → (s ∈ S ∧ (s : ZMod q) = x + (i : ZMod q) * y) := by
    intro i
    by_cases h : i < k
    · obtain ⟨s, hs, hs2⟩ := Finset.mem_image.1 (hxy ⟨i, h⟩)
      exact ⟨s, fun _ => ⟨hs, hs2⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose s hs using hex
  have hb : ∀ i, i < k → 1 ≤ s i ∧ s i ≤ N := fun i hi => by
    have := Finset.mem_Icc.1 (hS (hs i hi).1)
    exact this
  have hrec : ∀ i, i + 2 < k → (s (i+2) : ℤ) + s i = 2 * s (i+1) := by
    intro i hi
    have h0 := hs i (by omega)
    have h1 := hs (i+1) (by omega)
    have h2 := hs (i+2) (by omega)
    have hz : (((s (i+2) : ℤ) + s i - 2 * s (i+1) : ℤ) : ZMod q) = 0 := by
      push_cast
      rw [h0.2, h1.2, h2.2]
      push_cast
      ring
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
    have b0 := hb i (by omega)
    have b1 := hb (i+1) (by omega)
    have b2 := hb (i+2) (by omega)
    have := Int.eq_zero_of_abs_lt_dvd hz (by
      rw [abs_lt]; constructor <;> omega)
    omega
  have hlin : ∀ i, i < k → (s i : ℤ) = s 0 + i * ((s 1 : ℤ) - s 0) := by
    have : ∀ i, i + 1 < k → ((s i : ℤ) = s 0 + i * ((s 1 : ℤ) - s 0) ∧
        (s (i+1) : ℤ) = s 0 + (i+1:ℕ) * ((s 1 : ℤ) - s 0)) := by
      intro i
      induction i with
      | zero => intro _; constructor <;> push_cast <;> ring
      | succ n ih =>
        intro hn
        obtain ⟨a, b⟩ := ih (by omega)
        refine ⟨b, ?_⟩
        have := hrec n (by omega)
        push_cast at *
        nlinarith
    intro i hi
    by_cases h : i + 1 < k
    · exact (this i h).1
    · obtain ⟨j, rfl⟩ : ∃ j, i = j+1 := ⟨i-1, by omega⟩
      have := (this j (by omega)).2
      exact_mod_cast this
  have hs0 := hs 0 (by omega)
  have hs1 := hs 1 (by omega)
  have he0 : (s 1 : ℤ) - s 0 ≠ 0 := by
    intro h0
    apply hy
    have h1 : s 1 = s 0 := by omega
    have h2 := hs1.2
    rw [h1, hs0.2] at h2
    simp at h2
    exact h2
  have hAP : ∀ a d : ℕ, 0 < d → (∀ n, n < k → a + n * d ∈ S) → False := by
    intro a d hd h
    have hset : {a + n • d | (n : ℕ) (_ : n < (k:ℕ∞))} =
        (((Finset.range k).image (fun n => a + n * d) : Finset ℕ) : Set ℕ) := by
      ext z
      simp only [Set.mem_setOf_eq, Finset.coe_image, Finset.coe_range, Set.mem_image,
        Set.mem_Iio, smul_eq_mul]
      constructor
      · rintro ⟨n, hn, rfl⟩
        exact ⟨n, by exact_mod_cast hn, rfl⟩
      · rintro ⟨n, hn, rfl⟩
        exact ⟨n, by exact_mod_cast hn, rfl⟩
    have hsub : {a + n • d | (n : ℕ) (_ : n < (k:ℕ∞))} ⊆ (S : Set ℕ) := by
      rintro _ ⟨n, hn, rfl⟩
      simpa using h n (by exact_mod_cast hn)
    have hcard : ENat.card {a + n • d | (n : ℕ) (_ : n < (k:ℕ∞))} = (k : ℕ∞) := by
      rw [hset]
      show Set.encard _ = _
      rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective, Finset.card_range]
      intro m n hmn
      simp only at hmn
      exact Nat.eq_of_mul_eq_mul_right hd (by omega)
    have := hfree _ hsub ⟨a, d, hcard, rfl⟩
    have h3 : (3 : ℕ∞) ≤ k := by exact_mod_cast hk
    have h4 : (k : ℕ∞) ≤ 1 := this
    have : (3 : ℕ∞) ≤ 1 := h3.trans h4
    exact absurd this (by decide)
  rcases lt_or_gt_of_ne he0 with hneg | hpos
  · refine hAP (s (k-1)) (-((s 1 : ℤ) - s 0)).toNat (by omega) (fun n hn => ?_)
    have h1 := hlin (k-1) (by omega)
    have h2 := hlin (k-1-n) (by omega)
    have h3 : ((k-1-n:ℕ):ℤ) = (k:ℤ)-1-n := by omega
    have h4 : (((k-1:ℕ)):ℤ) = (k:ℤ)-1 := by omega
    have h5 : (((-((s 1 : ℤ) - s 0)).toNat : ℕ) : ℤ) = -((s 1 : ℤ) - s 0) := Int.toNat_of_nonneg (by omega)
    have : s (k-1-n) = s (k-1) + n * (-((s 1 : ℤ) - s 0)).toNat := by
      zify
      rw [h2, h1, h5, h3, h4]; ring
    rw [← this]
    exact (hs _ (by omega)).1
  · refine hAP (s 0) ((s 1 : ℤ) - s 0).toNat (by omega) (fun n hn => ?_)
    have h2 := hlin n hn
    have h5 : ((((s 1 : ℤ) - s 0).toNat : ℕ) : ℤ) = ((s 1 : ℤ) - s 0) := Int.toNat_of_nonneg (by omega)
    have : s n = s 0 + n * ((s 1 : ℤ) - s 0).toNat := by
      zify
      rw [h2, h5]
    rw [← this]
    exact (hs _ hn).1

theorem main_H2_aux : ∀ k N : ℕ, 3 ≤ k → 0 < N → ∃ p : ℕ, (p + 1).Prime ∧ 2 * N ≤ p + 1 ∧ p + 1 ≤ 4 * N ∧
    ∃ A : Finset (ZMod (p + 1)), A.card = r k N ∧
      ((Finset.univ : Finset (ZMod (p + 1) × ZMod (p + 1))).filter
        (fun q => ∀ i : Fin k, q.1 + (i.val : ZMod (p + 1)) * q.2 ∈ A)).card ≤ p + 1 := by
  intro k N hk hN
  obtain ⟨P, hP, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (2*N) (by omega)
  obtain ⟨p, rfl⟩ : ∃ p, P = p+1 := ⟨P-1, by have := hP.pos; omega⟩
  have hne : {x | ∃ S : Finset ℕ, ∃ (_ : S ⊆ Finset.Icc 1 N),
      ∃ (_ : (S : Set ℕ).IsAPOfLengthFree k), S.card = x}.Nonempty := by
    refine ⟨0, ∅, Finset.empty_subset _, ?_, rfl⟩
    intro t ht hAP
    have : t = ∅ := Set.subset_empty_iff.1 (by simpa using ht)
    subst this
    exact absurd hAP (Set.not_isAPOfLength_empty (by exact_mod_cast (by omega : 0 < k)))
  have hbdd : BddAbove {x | ∃ S : Finset ℕ, ∃ (_ : S ⊆ Finset.Icc 1 N),
      ∃ (_ : (S : Set ℕ).IsAPOfLengthFree k), S.card = x} := by
    refine ⟨N, ?_⟩
    rintro x ⟨S, hS, _, rfl⟩
    simpa using Finset.card_le_card hS
  obtain ⟨S, hS, hf, hc⟩ := Nat.sSup_mem hne hbdd
  refine ⟨p, hP, by omega, by omega, S.image (fun n : ℕ => (n : ZMod (p+1))), ?_, ?_⟩
  · rw [Finset.card_image_of_injOn]
    · exact hc
    · intro a ha b hb hab
      have ha' := Finset.mem_Icc.1 (hS ha)
      have hb' := Finset.mem_Icc.1 (hS hb)
      have := (ZMod.natCast_eq_natCast_iff' a b (p+1)).1 hab
      rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  · calc _ ≤ ((Finset.univ : Finset (ZMod (p+1))).image (fun a => (a, (0 : ZMod (p+1))))).card := by
          apply Finset.card_le_card
          intro q hq
          rw [Finset.mem_filter] at hq
          have := apfree_key k N (p+1) hk (by omega) S hS hf q.1 q.2 hq.2
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨q.1, Prod.ext rfl this.symm⟩
      _ ≤ _ := by
          refine Finset.card_image_le.trans ?_
          simp [ZMod.card]

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R1_H1_R2_H1_R1.H2 := main_H2_aux
