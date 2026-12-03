import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R2_H1_R1_H1_R1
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

/-- Tao–Vu Lemma 2.9: Cauchy–Schwarz lower bound on additive energy `|A|^4 ≤ |A + A| * E(A)`. -/
lemma additive_energy_cauchy_schwarz (A : Finset ℕ) :
    A.card ^ 4 ≤
      ((A ×ˢ A).image (fun p => p.1 + p.2)).card *
        (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card := by
  let S : Finset ℕ := (A ×ˢ A).image (fun p => p.1 + p.2)
  let r : ℕ → ℕ := fun s => ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).card
  have hsum1 : ∑ s ∈ S, r s = A.card ^ 2 := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := fun p : ℕ × ℕ => p.1 + p.2)
      (s := A ×ˢ A) (t := S) (fun p hp => Finset.mem_image_of_mem _ hp)
    rw [Finset.card_product, ← sq] at hfib
    exact hfib.symm
  have hsum2 : ∑ s ∈ S, (r s) ^ 2 =
      (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card := by
    let Q := ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)
    have hfib := Finset.card_eq_sum_card_fiberwise (f := fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 + q.1.2)
      (s := Q) (t := S) (fun q hq => by
        have hq' := Finset.mem_filter.mp hq
        exact Finset.mem_image_of_mem _ (Finset.mem_product.mp hq'.1).1)
    rw [hfib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hEq : Q.filter (fun q => q.1.1 + q.1.2 = s) =
        ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)) ×ˢ ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)) := by
      ext ⟨p1, p2⟩
      simp only [Q, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, heq⟩, hs⟩
        exact ⟨⟨h1, hs⟩, ⟨h2, heq.symm.trans hs⟩⟩
      · rintro ⟨⟨h1, hs1⟩, ⟨h2, hs2⟩⟩
        exact ⟨⟨⟨h1, h2⟩, hs1.trans hs2.symm⟩, hs1⟩
    rw [hEq, Finset.card_product, sq]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun s => (r s : ℝ))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have h1R : (∑ s ∈ S, (r s : ℝ)) = (A.card : ℝ) ^ 2 := by exact_mod_cast hsum1
  have h2R : (∑ s ∈ S, (r s : ℝ) ^ 2) =
      ((((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ) := by
    exact_mod_cast hsum2
  rw [h1R, h2R] at hcs
  have hR : (A.card : ℝ) ^ 4 ≤ (S.card : ℝ) *
      ((((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ) := by
    calc (A.card : ℝ) ^ 4 = ((A.card : ℝ) ^ 2) ^ 2 := by ring
      _ ≤ _ := hcs
  exact_mod_cast hR

end CombEngine

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R2_H1_R1_H1_R1.H1 := by
  intro N hN A hA hfree
  refine ⟨CombEngine.additive_energy_cauchy_schwarz A, ?_⟩
  have hfree' : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a + i * d ∈ A := by
    rintro ⟨a, d, hd, h⟩; exact hfree ⟨a, d, hd, fun i => h i.val i.isLt⟩
  exact CyclicEmbed.bertrand_embed (k := 4) (by omega) (by omega)
    (fun x hx => Nat.le_of_lt (Finset.mem_range.mp (hA hx))) hfree'
