import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H2_R1_H1_R1

-- Step Erdos142.erdos_142.variants.lower.R41.H2.R1.H1.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R41.H2.R1.H1.R1
-- Credit: @dogaozden

namespace ODStep_Erdos142_erdos_142_variants_lower_R41_H2_R1_H1_R1_H2

open EuclideanGeometry 
open scoped BigOperators Classical

/-! Opus-D (@dogaozden): basic facts about `Erdos142.r` (max AP-free subset of `[1, N]`). -/

private lemma od_free_empty (k : ℕ) : ((∅ : Finset ℕ) : Set ℕ).IsAPOfLengthFree (k : ℕ∞) := by
  intro t ht hap
  have h0 : t = ∅ := Set.subset_empty_iff.mp (by simpa using ht)
  subst h0
  obtain ⟨a, d, hc, -⟩ := hap
  rw [← hc]
  change Set.encard (∅ : Set ℕ) ≤ 1
  simp

private lemma od_r_mem (k N : ℕ) : ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧
    (S : Set ℕ).IsAPOfLengthFree (k : ℕ∞) ∧ S.card = Erdos142.r k N := by
  have hne : Set.Nonempty {Finset.card S | (S : Finset ℕ) (_ : S ⊆ Finset.Icc 1 N)
      (_ : (S : Set ℕ).IsAPOfLengthFree (k : ℕ∞))} := ⟨0, ∅, Finset.empty_subset _, od_free_empty k, rfl⟩
  have hb : BddAbove {Finset.card S | (S : Finset ℕ) (_ : S ⊆ Finset.Icc 1 N)
      (_ : (S : Set ℕ).IsAPOfLengthFree (k : ℕ∞))} := by
    refine ⟨N, ?_⟩
    rintro x ⟨T, hT, -, rfl⟩
    simpa using Finset.card_le_card hT
  obtain ⟨S, hS, hf, h⟩ := Nat.sSup_mem hne hb
  exact ⟨S, hS, hf, h⟩

theorem leaf : OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R1_H1_R1.H2
  intro k j hk
  obtain ⟨S, hSsub, hSfree, hScard⟩ := od_r_mem k (2 ^ j)
  have hN0 : 0 < 2 ^ j := by positivity
  haveI : NeZero (2 * 2 ^ j) := ⟨by positivity⟩
  have hSb : ∀ s ∈ S, 1 ≤ s ∧ s ≤ 2 ^ j := fun s hs => Finset.mem_Icc.mp (hSsub hs)
  have hvalS : ∀ s ∈ S, ((s : ZMod (2 * 2 ^ j))).val = s := by
    intro s hs
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
    have := (hSb s hs).2
    omega
  have hinj : Set.InjOn (fun s : ℕ => (s : ZMod (2 * 2 ^ j))) (S : Set ℕ) := by
    intro s hs s' hs' h
    have h' := congrArg ZMod.val h
    simp only at h'
    rwa [hvalS s hs, hvalS s' hs'] at h'
  have helper : ∀ g0 E : ℕ, 0 < E → (∀ n < k, g0 + n * E ∈ S) → False := by
    intro g0 E hE hg
    have hu : {y : ℕ | ∃ n : ℕ, ∃ (_ : (n : ℕ∞) < (k : ℕ∞)), g0 + n • E = y} ⊆ (S : Set ℕ) := by
      rintro y ⟨n, hn, rfl⟩
      rw [smul_eq_mul]
      exact hg n (by exact_mod_cast hn)
    have himg : {y : ℕ | ∃ n : ℕ, ∃ (_ : (n : ℕ∞) < (k : ℕ∞)), g0 + n • E = y} =
        (fun n : ℕ => g0 + n • E) '' ((Finset.range k : Finset ℕ) : Set ℕ) := by
      ext y
      simp only [Set.mem_setOf_eq, Set.mem_image, Finset.coe_range, Set.mem_Iio, Nat.cast_lt, exists_prop]
    have hfinj : Set.InjOn (fun n : ℕ => g0 + n • E) ((Finset.range k : Finset ℕ) : Set ℕ) := by
      intro a _ b _ h
      simp only [smul_eq_mul] at h
      exact Nat.eq_of_mul_eq_mul_right hE (by omega)
    have hcardu : ({y : ℕ | ∃ n : ℕ, ∃ (_ : (n : ℕ∞) < (k : ℕ∞)), g0 + n • E = y}).encard = (k : ℕ∞) := by
      rw [himg, hfinj.encard_image, Set.encard_coe_eq_coe_finsetCard, Finset.card_range]
    have hk1 := hSfree _ hu ⟨g0, E, hcardu, rfl⟩
    have : k ≤ 1 := by exact_mod_cast hk1
    omega
  refine ⟨S.image (fun s : ℕ => (s : ZMod (2 * 2 ^ j))), ?_, ?_⟩
  · intro t ht hap
    obtain ⟨a, d, hcard, heq⟩ := hap
    by_contra hl
    have hmem : ∀ n < k, a + n • d ∈ t := by
      intro n hn
      rw [heq]
      exact ⟨n, by exact_mod_cast hn, rfl⟩
    obtain ⟨s, hs_def⟩ : ∃ s : ℕ → ℕ, ∀ n, s n = (a + n • d).val := ⟨_, fun _ => rfl⟩
    have hsS : ∀ n < k, s n ∈ S := by
      intro n hn
      obtain ⟨s', hs', he⟩ := Finset.mem_image.mp (ht (hmem n hn))
      rw [hs_def, ← he, hvalS s' hs']
      exact hs'
    have rel : ∀ n, n + 2 < k → s (n + 2) + s n = s (n + 1) + s (n + 1) := by
      intro n hn
      have hx : (a + (n + 2) • d) + (a + n • d) = (a + (n + 1) • d) + (a + (n + 1) • d) := by
        simp only [nsmul_eq_mul]
        push_cast
        ring
      have hv := congrArg ZMod.val hx
      rw [ZMod.val_add (a + (n + 2) • d) (a + n • d), ZMod.val_add (a + (n + 1) • d) (a + (n + 1) • d),
        ← hs_def, ← hs_def, ← hs_def] at hv
      have b2 := hSb _ (hsS (n + 2) hn)
      have b0 := hSb _ (hsS n (by omega))
      have b1 := hSb _ (hsS (n + 1) (by omega))
      set M := 2 * 2 ^ j with hM
      have hMN : M = 2 ^ j + 2 ^ j := by omega
      by_cases hu : s (n + 2) + s n < M <;> by_cases hw : s (n + 1) + s (n + 1) < M
      · rwa [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hw] at hv
      · have hw' : s (n + 1) + s (n + 1) = M := by omega
        rw [Nat.mod_eq_of_lt hu, hw', Nat.mod_self] at hv
        omega
      · have hu' : s (n + 2) + s n = M := by omega
        rw [Nat.mod_eq_of_lt hw, hu', Nat.mod_self] at hv
        omega
      · omega
    obtain ⟨D, hD⟩ : ∃ D : ℤ, D = (s 1 : ℤ) - s 0 := ⟨_, rfl⟩
    have lin : ∀ n, n + 1 < k → ((s n : ℤ) = s 0 + n * D) ∧ ((s (n + 1) : ℤ) = s 0 + (n + 1) * D) := by
      intro n
      induction n with
      | zero =>
        intro _
        constructor
        · simp
        · rw [hD]
          push_cast
          ring
      | succ m ih =>
        intro h
        obtain ⟨_, h2⟩ := ih (by omega)
        have hr := rel m (by omega)
        have hrZ : ((s (m + 2) : ℕ) : ℤ) + s m = s (m + 1) + s (m + 1) := by exact_mod_cast hr
        obtain ⟨h1', _⟩ := ih (by omega)
        refine ⟨by push_cast; linarith, ?_⟩
        push_cast
        have e : m + 1 + 1 = m + 2 := rfl
        rw [e]
        linarith
    have lin' : ∀ n < k, (s n : ℤ) = s 0 + n * D := by
      intro n hn
      rcases n with _ | n
      · simp
      · have := (lin n (by omega)).2
        push_cast at this ⊢
        linarith
    rcases lt_trichotomy D 0 with hneg | hzero | hpos
    · apply helper (s (k - 1)) (-D).toNat (by omega)
      intro n hn
      have hE : (((-D).toNat : ℕ) : ℤ) = -D := Int.toNat_of_nonneg (by omega)
      have e1 := lin' (k - 1 - n) (by omega)
      have e2 := lin' (k - 1) (by omega)
      have hc : ((k - 1 - n : ℕ) : ℤ) = ((k - 1 : ℕ) : ℤ) - n := by omega
      have key : s (k - 1) + n * (-D).toNat = s (k - 1 - n) := by
        have : ((s (k - 1) + n * (-D).toNat : ℕ) : ℤ) = ((s (k - 1 - n) : ℕ) : ℤ) := by
          push_cast
          rw [hE, e1, e2, hc]
          ring
        exact_mod_cast this
      rw [key]
      exact hsS _ (by omega)
    · have h10 : s 1 = s 0 := by omega
      have hx : a + 1 • d = a + 0 • d := by
        apply ZMod.val_injective
        rw [← hs_def, ← hs_def, h10]
      simp only [one_smul, zero_smul, add_zero] at hx
      have hd0 : d = 0 := by
        have := congrArg (fun z => z - a) hx
        simpa using this
      have hsub : t ⊆ {a} := by
        rw [heq]
        rintro y ⟨n, _, rfl⟩
        simp [hd0]
      have hle : t.encard ≤ ({a} : Set (ZMod (2 * 2 ^ j))).encard := Set.encard_le_encard hsub
      have hcard' : t.encard = (k : ℕ∞) := hcard
      rw [Set.encard_singleton, hcard'] at hle
      exact hl (by exact_mod_cast hle)
    · apply helper (s 0) D.toNat (by omega)
      intro n hn
      have hE : ((D.toNat : ℕ) : ℤ) = D := Int.toNat_of_nonneg (by omega)
      have e1 := lin' n hn
      have key : s 0 + n * D.toNat = s n := by
        have : ((s 0 + n * D.toNat : ℕ) : ℤ) = ((s n : ℕ) : ℤ) := by
          push_cast
          rw [hE, e1]
        exact_mod_cast this
      rw [key]
      exact hsS n hn
  · rw [Finset.card_image_of_injOn hinj, hScard]

end ODStep_Erdos142_erdos_142_variants_lower_R41_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R1_H1_R1.H2 := ODStep_Erdos142_erdos_142_variants_lower_R41_H2_R1_H1_R1_H2.leaf
