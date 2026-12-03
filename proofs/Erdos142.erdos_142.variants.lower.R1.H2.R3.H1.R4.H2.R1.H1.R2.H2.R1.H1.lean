import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R1_H1_R2_H2_R1
import Mathlib

namespace CyclicEmbed

open Finset

lemma wraparound_free_embed {k N p : ℕ} (hk : 2 ≤ k) (hp : p.Prime)
    (hpN : 2 * N < p) {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ N)
    (hfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) :
    (S.image (fun x : ℕ => (x : ZMod p))).card = S.card ∧
      ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k →
        a + (i : ZMod p) * d ∈ S.image (fun x : ℕ => (x : ZMod p)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hinj : Set.InjOn (fun x : ℕ => (x : ZMod p)) (S : Set ℕ) := by
    intro x hx y hy hxy
    have hxN : x ≤ N := hS x hx
    have hyN : y ≤ N := hS y hy
    have hval := congrArg ZMod.val hxy
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
  refine ⟨Finset.card_image_of_injOn hinj, ?_⟩
  rintro ⟨a, d, hd, hmem⟩
  have hmem_nat : ∀ i < k, ∃ x ∈ S, (x : ZMod p) = a + (i : ZMod p) * d := fun i hi =>
    Finset.mem_image.mp (hmem i hi)
  choose xs hxsS hxseq using hmem_nat
  have hxs_le : ∀ i (hi : i < k), xs i hi ≤ N := fun i hi => hS _ (hxsS i hi)
  have hstep : ∀ i (hi : i + 1 < k),
      xs (i + 1) hi + xs 0 (by omega) = xs i (by omega) + xs 1 (by omega) := by
    intro i hi
    have hEqZ : ((xs (i + 1) hi + xs 0 (by omega) : ℕ) : ZMod p) =
        ((xs i (by omega) + xs 1 (by omega) : ℕ) : ZMod p) := by
      push_cast
      rw [hxseq (i + 1) hi, hxseq 0 (by omega), hxseq i (by omega), hxseq 1 (by omega)]
      push_cast
      ring
    have hval := congrArg ZMod.val hEqZ
    have hlt1 : xs (i + 1) hi + xs 0 (by omega) < p := by
      have := hxs_le (i + 1) hi; have := hxs_le 0 (by omega); omega
    have hlt2 : xs i (by omega) + xs 1 (by omega) < p := by
      have := hxs_le i (by omega); have := hxs_le 1 (by omega); omega
    rwa [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval
  have hne01 : xs 0 (by omega) ≠ xs 1 (by omega) := by
    intro heq
    have h0 := hxseq 0 (by omega)
    have h1 := hxseq 1 (by omega)
    rw [heq] at h0
    have hd0 : d = 0 := by
      have : a + (0 : ℕ) * d = a + (1 : ℕ) * d := h0.symm.trans h1
      simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul] at this
      exact (add_left_cancel (this.symm.trans (add_zero a).symm))
    exact hd hd0
  rcases lt_or_gt_of_ne hne01 with hlt | hgt
  · let δ : ℕ := xs 1 (by omega) - xs 0 (by omega)
    have hδ : 0 < δ := by omega
    have hind : ∀ i (hi : i < k), xs i hi = xs 0 (by omega) + i * δ := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi
        have hp' := ih (by omega)
        have hs := hstep i hi
        have : xs (i + 1) hi = xs i (by omega) + δ := by omega
        rw [this, hp']; ring
    refine hfree ⟨xs 0 (by omega), δ, hδ, fun i hi => ?_⟩
    rw [← hind i hi]
    exact hxsS i hi
  · let δ : ℕ := xs 0 (by omega) - xs 1 (by omega)
    have hδ : 0 < δ := by omega
    have hstep_dec : ∀ i (hi : i + 1 < k), xs i (by omega) = xs (i + 1) hi + δ := by
      intro i hi
      have hs := hstep i hi
      omega
    have hrev : ∀ j (hj : j < k), xs (k - 1 - j) (by omega) = xs (k - 1) (by omega) + j * δ := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have hp' := ih (by omega)
        have hidx : k - 1 - (j + 1) + 1 = k - 1 - j := by omega
        have hs := hstep_dec (k - 1 - (j + 1)) (by omega)
        have hcongr : xs (k - 1 - (j + 1) + 1) (by omega) = xs (k - 1 - j) (by omega) := by
          congr 1
        rw [hcongr] at hs
        rw [hs, hp']; ring
    refine hfree ⟨xs (k - 1) (by omega), δ, hδ, fun j hj => ?_⟩
    rw [← hrev j hj]
    exact hxsS (k - 1 - j) (by omega)

lemma bertrand_embed {k N : ℕ} (hk : 2 ≤ k) (hN : 1 ≤ N) {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ N)
    (hfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) :
    ∃ (p : ℕ), p.Prime ∧ 2 * N < p ∧ p ≤ 4 * N ∧
      (S.image (fun x : ℕ => (x : ZMod p))).card = S.card ∧
      ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k →
        a + (i : ZMod p) * d ∈ S.image (fun x : ℕ => (x : ZMod p)) := by
  obtain ⟨p, hp, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  have h4 : p ≤ 4 * N := by omega
  obtain ⟨hcard, hfp⟩ := wraparound_free_embed hk hp hgt hS hfree
  exact ⟨p, hp, hgt, h4, hcard, hfp⟩

lemma apFree_iff_nat {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x; simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]; exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]; rintro _ ⟨i, -, rfl⟩; simp
        · apply Set.singleton_subset_iff.mpr; simpa using hmem 0 (by omega)
      rw [hs] at hcard; exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

end CyclicEmbed

namespace CombEngine

open Finset

lemma apFree_iff_nat {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x; simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]; exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]; rintro _ ⟨i, -, rfl⟩; simp
        · apply Set.singleton_subset_iff.mpr; simpa using hmem 0 (by omega)
      rw [hs] at hcard; exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

/-- Block-partition Erdős–Turán bound: any `k`-AP-free `S ⊆ Icc 1 N` (`k ≥ 2`) satisfies
`k * |S| ≤ (k - 1) * (N + k - 1)`. -/
lemma k_ap_free_block_bound (k N : ℕ) (hk : 2 ≤ k) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N)
    (hfree : (S : Set ℕ).IsAPOfLengthFree k) :
    k * S.card ≤ (k - 1) * (N + k - 1) := by
  have hno := (apFree_iff_nat (by omega : 1 < k)).mp hfree
  let m : ℕ := (N + k - 1) / k
  have hm_ge : N ≤ m * k := by
    have hdiv := Nat.div_add_mod (N + k - 1) k
    have hmul : k * ((N + k - 1) / k) = m * k := by dsimp only [m]; ring
    have hmod : (N + k - 1) % k < k := Nat.mod_lt _ (by omega)
    omega
  have hm_le : m * k ≤ N + k - 1 := by
    dsimp only [m]; exact Nat.div_mul_le_self (N + k - 1) k
  let B : ℕ → Finset ℕ := fun j => Finset.Icc (j * k + 1) ((j + 1) * k)
  have hcov : S ⊆ (Finset.range m).biUnion (fun j => S ∩ B j) := by
    intro x hx
    have hxI := Finset.mem_Icc.mp (hS hx)
    have hjlt : (x - 1) / k < m := by
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < k)]
      omega
    refine Finset.mem_biUnion.mpr ⟨(x - 1) / k, Finset.mem_range.mpr hjlt, Finset.mem_inter.mpr ⟨hx, ?_⟩⟩
    refine Finset.mem_Icc.mpr ?_
    have hdm := Nat.div_add_mod (x - 1) k
    have hmul : k * ((x - 1) / k) = ((x - 1) / k) * k := mul_comm _ _
    have hmul1 : ((x - 1) / k + 1) * k = ((x - 1) / k) * k + k := by ring
    have hmlt := Nat.mod_lt (x - 1) (by omega : 0 < k)
    constructor <;> omega
  have hblk : ∀ j ∈ Finset.range m, (S ∩ B j).card ≤ k - 1 := by
    intro j _
    by_contra hlt
    have hgt : k ≤ (S ∩ B j).card := by omega
    have hBk : (B j).card = k := by
      dsimp only [B]; rw [Nat.card_Icc]
      have hmul : (j + 1) * k = j * k + k := by ring
      omega
    have hsub : B j ⊆ S ∩ B j :=
      (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)).symm.subset
    have hBS : B j ⊆ S := hsub.trans Finset.inter_subset_left
    exact hno ⟨j * k + 1, 1, by omega, fun i hi =>
      hBS (Finset.mem_Icc.mpr ⟨by omega, by nlinarith⟩)⟩
  have hScard : S.card ≤ m * (k - 1) := by
    calc S.card ≤ ((Finset.range m).biUnion (fun j => S ∩ B j)).card := Finset.card_le_card hcov
      _ ≤ ∑ j ∈ Finset.range m, (S ∩ B j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ Finset.range m, (k - 1) := Finset.sum_le_sum hblk
      _ = m * (k - 1) := by simp
  nlinarith

end CombEngine

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R1_H1_R2_H2_R1.H1 := by
  intro N hN S hS hfree
  refine ⟨CombEngine.k_ap_free_block_bound 5 N (by omega) S hS hfree, ?_⟩
  exact CyclicEmbed.bertrand_embed (k := 5) (by omega) (by omega)
    (fun x hx => (Finset.mem_Icc.mp (hS hx)).2)
    ((CyclicEmbed.apFree_iff_nat (by omega : 1 < 5)).mp hfree)
