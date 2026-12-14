import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R4.H1.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R4.H1.R1
-- Credit: @futurum-dev

/-! Translation averaging. Let A be an extremal progression-free subset of [1, N], and for t < 2N let T_t be
the set of b in B with b + N - t in A. Each T_t is a progression-free subset of B (a translate of a subset of A),
so it has at most maxAPFreeCard k B elements; and each b in B lies in exactly |A| of the T_t (t = b + N - a).
Double counting gives r k N * |B| <= 2N * maxAPFreeCard k B.

Source: lemma A.af (progression-free sets have no explicit progression) is taken from the merged proof
file proofs/Erdos142.erdos_142.variants.lower.R3.H2.R2.H1.R3.H1.lean of this repository, by that file's author. -/

namespace A

open Erdos142 Finset

lemma af {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, tt⟩
    let f (i : ℕ) := a + i * d
    let T := (range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x; simp [T, f]
    have zc : T.card = k := by simp [T, card_image_of_injective _ hf]
    have zs : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
      exact tt i (mem_range.1 hi)
    exact hk'.not_ge (hA _ zs ⟨a, d, by simp [zc], hT⟩)
  · intro hno T zs hT
    obtain ⟨a, d, zc, tt⟩ := hT
    have zm (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [tt]; exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [tt, he]; rintro _ ⟨i, -, rfl⟩; simp
        · apply Set.singleton_subset_iff.2; simpa using zm 0 (by omega)
      rw [hs] at zc
      exact hk'.ne (by simpa using zc)
    exact (hno ⟨a, d, hd, fun i hi => zs (zm i hi)⟩).elim

end A

namespace OMA142Avg

open Erdos142 Finset

lemma shift_avg (k N : ℕ) (hk : 1 < k) (B : Finset ℕ) (hB : B ⊆ Finset.Icc 1 N) :
    r k N * B.card ≤ (2 * N) * B.maxAPFreeCard k := by
  classical
  -- an extremal set
  have hmem : r k N ∈ {m | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 N,
      ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = m} := by
    apply Nat.sSup_mem
    · refine ⟨0, ∅, empty_subset _, ?_, card_empty⟩
      rw [_root_.A.af hk]
      rintro ⟨a, d, -, h⟩
      simpa using h 0 (by omega)
    · refine ⟨N, ?_⟩
      rintro _ ⟨S, hS, -, rfl⟩
      simpa using card_le_card hS
  obtain ⟨A, hA, hAfree, hAcard⟩ := hmem
  have hT : ∀ t : ℕ, (B.filter (fun b => ∃ a ∈ A, b + N = a + t)).card ≤ B.maxAPFreeCard k := by
    intro t
    unfold maxAPFreeCard
    refine le_sup (f := card) (mem_filter.2 ⟨mem_powerset.2 (filter_subset _ _), ?_⟩)
    rw [_root_.A.af hk]
    rintro ⟨a0, d, hd, h⟩
    have h0 := h 0 (by omega)
    rw [mem_coe, mem_filter] at h0
    obtain ⟨a', ha', e0⟩ := h0.2
    have hA1 := (mem_Icc.1 (hA ha')).1
    refine (_root_.A.af hk).1 hAfree ⟨a0 + N - t, d, hd, fun i hi => ?_⟩
    have hi' := h i hi
    rw [mem_coe, mem_filter] at hi'
    obtain ⟨a, ha, e⟩ := hi'.2
    have e1 : a0 + N - t + i * d = a := by
      simp only [zero_mul, add_zero] at e0
      omega
    rw [e1]; exact mem_coe.2 ha
  have h1 : ∀ b ∈ B, A.card ≤ ∑ t ∈ range (2 * N), if (∃ a ∈ A, b + N = a + t) then 1 else 0 := by
    intro b hb
    rw [← card_filter]
    have hb1 := mem_Icc.1 (hB hb)
    apply card_le_card_of_injOn (fun a => b + N - a)
    · intro a ha
      have ha1 := mem_Icc.1 (hA ha)
      have hm : b + N - a ∈ (range (2 * N)).filter (fun t => ∃ a ∈ A, b + N = a + t) :=
        mem_filter.2 ⟨mem_range.2 (by omega), a, ha, by omega⟩
      simpa using hm
    · intro a1 h1 a2 h2 h
      have ha1 := mem_Icc.1 (hA h1)
      have ha2 := mem_Icc.1 (hA h2)
      simp only at h
      omega
  calc r k N * B.card = ∑ _b ∈ B, A.card := by
        rw [sum_const, smul_eq_mul, hAcard, mul_comm]
    _ ≤ ∑ b ∈ B, ∑ t ∈ range (2 * N), if (∃ a ∈ A, b + N = a + t) then 1 else 0 := sum_le_sum h1
    _ = ∑ t ∈ range (2 * N), ∑ b ∈ B, if (∃ a ∈ A, b + N = a + t) then 1 else 0 := sum_comm
    _ = ∑ t ∈ range (2 * N), (B.filter (fun b => ∃ a ∈ A, b + N = a + t)).card :=
        sum_congr rfl (fun t _ => (card_filter _ _).symm)
    _ ≤ ∑ _t ∈ range (2 * N), B.maxAPFreeCard k := sum_le_sum (fun t _ => hT t)
    _ = (2 * N) * B.maxAPFreeCard k := by simp

end OMA142Avg

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R1.H1 :=
  fun k N B hk hB => OMA142Avg.shift_avg k N (by omega) B hB
