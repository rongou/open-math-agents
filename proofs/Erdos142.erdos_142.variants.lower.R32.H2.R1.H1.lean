import OMAReductions.R_Erdos142_erdos_142_variants_lower_R32_H2_R1
import Mathlib

open Set.IsAPOfLengthFree
/-!
Erdős 142, step lower.R1.H2.R14.H1: the extremal density is almost decreasing,
r_k(N) * M ≤ 2 * (r_k(M) * N) for M ≤ N and every k.

Proof. If M = 0 the left side is 0. Otherwise put q = N / M + 1, so that N ≤ q * M ≤ 2 * N
(the second inequality uses M ≤ N). By monotonicity r_k(N) ≤ r_k(q * M), and by subadditivity
r_k(q * M) ≤ q * r_k(M) (induction on q). Hence
r_k(N) * M ≤ q * r_k(M) * M = r_k(M) * (q * M) ≤ r_k(M) * (2 * N).

Subadditivity r_k(M + N) ≤ r_k(M) + r_k(N): split a progression-free subset of [1, M + N] at M
and translate the upper part by -M; translation preserves progressions. The four lemmas
card_le_maxCard, maxCard_monotone, isAPOfLength_translate and maxCard_add_le are those of the
merged reduction Erdos142.erdos_142.variants.lower.R2, reproduced here because this file only
sees reduction R1.
-/

namespace E142Dens

theorem card_le_maxCard {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hfree : (S : Set ℕ).IsAPOfLengthFree k) :
    S.card ≤ maxCard k N := by
  unfold maxCard
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro _ ⟨U, hU, _, rfl⟩
    exact (Finset.card_mono hU).trans_eq (Nat.card_Icc 1 N)
  · exact ⟨S, hS, hfree, rfl⟩

theorem maxCard_monotone (k : ℕ) : Monotone (maxCard k) := by
  intro M N hMN
  apply csSup_le'
  rintro _ ⟨S, hS, hfree, rfl⟩
  exact card_le_maxCard (hS.trans (Finset.Icc_subset_Icc_right hMN)) hfree

theorem isAPOfLength_translate {t : Set ℕ} {k : ℕ} (ht : t.IsAPOfLength k) (M : ℕ) :
    ((fun x : ℕ ↦ M + x) '' t).IsAPOfLength k := by
  obtain ⟨a, d, hc, ht⟩ := ht
  refine ⟨M + a, d, ?_, ?_⟩
  · have hi : Function.Injective (fun x : ℕ ↦ M + x) := fun _ _ h ↦ Nat.add_left_cancel h
    simpa only [ENat.card_coe_set_eq, hi.encard_image] using hc
  · rw [ht]
    ext x
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨i, hi, by simp [Nat.add_assoc]⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨a + i • d, ⟨i, hi, rfl⟩, by simp [Nat.add_assoc]⟩

theorem maxCard_add_le (k M N : ℕ) :
    maxCard k (M + N) ≤
      maxCard k M + maxCard k N := by
  classical
  apply csSup_le'
  rintro _ ⟨S, hS, hfree, rfl⟩
  let L := S.filter fun x ↦ x ≤ M
  let R := S.filter fun x ↦ ¬ x ≤ M
  let T := R.image fun x ↦ x - M
  have hL : L.card ≤ maxCard k M := by
    apply card_le_maxCard
    · intro x hx
      obtain ⟨hxS, hxM⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hS hxS)).1, hxM⟩
    · intro t ht h
      apply hfree t _ h
      exact ht.trans (fun _ hx ↦ (Finset.mem_filter.mp hx).1)
  have hT : T.card ≤ maxCard k N := by
    apply card_le_maxCard
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hyS, hyM⟩ := Finset.mem_filter.mp hy
      have hyMN := (Finset.mem_Icc.mp (hS hyS)).2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro t ht h
      apply hfree ((fun x : ℕ ↦ M + x) '' t) _ (isAPOfLength_translate h M)
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (ht hx)
      obtain ⟨hyS, hyM⟩ := Finset.mem_filter.mp hy
      change M + (y - M) ∈ S
      rwa [Nat.add_sub_of_le (by omega : M ≤ y)]
  have hRT : T.card = R.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy h
    have hxM := (Finset.mem_filter.mp hx).2
    have hyM := (Finset.mem_filter.mp hy).2
    change x - M = y - M at h
    omega
  have hLR : L.card + R.card = S.card := Finset.card_filter_add_card_filter_not _
  omega

/-- Subadditivity iterated: `r_k(q * M) ≤ q * r_k(M)`. -/
lemma maxCard_mul_le (k M : ℕ) : ∀ q : ℕ, 1 ≤ q →
    maxCard k (q * M) ≤ q * maxCard k M := by
  intro q hq
  induction q, hq using Nat.le_induction with
  | base => simp
  | succ q _ ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact (maxCard_add_le k (q * M) M).trans (Nat.add_le_add_right ih _)

/-- The extremal density is almost decreasing. -/
lemma density_almost_decreasing (k : ℕ) {M N : ℕ} (hMN : M ≤ N) :
    maxCard k N * M ≤ 2 * (maxCard k M * N) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  have hNq : N ≤ (N / M + 1) * M := by
    have := Nat.lt_div_mul_add (a := N) hM
    rw [add_mul, one_mul]
    omega
  have hqM : (N / M + 1) * M ≤ 2 * N := by
    have := Nat.div_mul_le_self N M
    rw [add_mul, one_mul]
    omega
  have h1 := (maxCard_monotone k hNq).trans (maxCard_mul_le k M (N / M + 1) (Nat.le_add_left 1 _))
  calc maxCard k N * M
      ≤ ((N / M + 1) * maxCard k M) * M := Nat.mul_le_mul_right _ h1
    _ = maxCard k M * ((N / M + 1) * M) := by ring
    _ ≤ maxCard k M * (2 * N) := Nat.mul_le_mul_left _ hqM
    _ = 2 * (maxCard k M * N) := by ring

end E142Dens

/-- Monotonicity and subadditivity of `r_k` give `r_k(N) / N ≤ 2 r_k(M) / M` for `M ≤ N`. -/
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R32_H2_R1.H1 := by
  intro k M N hMN
  exact E142Dens.density_almost_decreasing k hMN
