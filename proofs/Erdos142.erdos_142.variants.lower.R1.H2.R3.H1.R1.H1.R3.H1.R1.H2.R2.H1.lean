import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R1_H2_R2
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

lemma exists_maximizer_r {k : ℕ} (hk : 2 ≤ k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) ∧
      Erdos142.r k N = S.card := by
  have hk1 : 1 < k := by omega
  let C : Set ℕ := {m | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 N,
    ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = m}
  have hz : 0 ∈ C := by
    refine ⟨∅, Finset.empty_subset _, (apFree_iff_nat hk1).mpr ?_, rfl⟩
    rintro ⟨a, d, -, h⟩; simpa using h 0 (by omega)
  have hb : BddAbove C := by
    refine ⟨N, ?_⟩; rintro _ ⟨S, hS, -, rfl⟩; simpa using Finset.card_le_card hS
  obtain ⟨S, hS, hf, he⟩ := Nat.sSup_mem ⟨0, hz⟩ hb
  exact ⟨S, hS, (apFree_iff_nat hk1).mp hf, he.symm⟩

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
lemma r_subadd (k m n : ℕ) (hk : 2 ≤ k) :
    Erdos142.r k (m + n) ≤ Erdos142.r k m + Erdos142.r k n := by
  have hk1 : 1 < k := by omega
  let C (N : ℕ) : Set ℕ := {c | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 N,
    ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = c}
  have hbdd : ∀ N, BddAbove (C N) := fun N => by
    refine ⟨N, ?_⟩; rintro _ ⟨S, hS, -, rfl⟩; simpa using Finset.card_le_card hS
  have hmem0 : ∀ N, 0 ∈ C N := fun N => by
    refine ⟨∅, Finset.empty_subset _, (apFree_iff_nat hk1).mpr ?_, rfl⟩
    rintro ⟨a, d, -, h⟩; simpa using h 0 (by omega)
  have hr_ge : ∀ (N : ℕ) (T : Finset ℕ), T ⊆ Finset.Icc 1 N →
      (T : Set ℕ).IsAPOfLengthFree k → T.card ≤ Erdos142.r k N := fun N T hT hf =>
    le_csSup (hbdd N) ⟨T, hT, hf, rfl⟩
  obtain ⟨S, hS, hfree, hScard⟩ := Nat.sSup_mem ⟨0, hmem0 (m + n)⟩ (hbdd (m + n))
  have hno := (apFree_iff_nat hk1).mp hfree
  let S₁ : Finset ℕ := S.filter (fun x => x ≤ m)
  let S₂ : Finset ℕ := (S.filter (fun x => ¬ x ≤ m)).image (fun x => x - m)
  have hS₁_sub : S₁ ⊆ Finset.Icc 1 m := fun x hx => by
    have ⟨hxS, hxm⟩ := Finset.mem_filter.mp hx
    have hxI := Finset.mem_Icc.mp (hS hxS)
    exact Finset.mem_Icc.mpr ⟨hxI.1, hxm⟩
  have hS₁_free : (S₁ : Set ℕ).IsAPOfLengthFree k := (apFree_iff_nat hk1).mpr <| by
    rintro ⟨a, d, hd, ht⟩
    exact hno ⟨a, d, hd, fun i hi => (Finset.mem_filter.mp (ht i hi)).1⟩
  have hS₂_sub : S₂ ⊆ Finset.Icc 1 n := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have ⟨hxS, hxm⟩ := Finset.mem_filter.mp hx
    have hxI := Finset.mem_Icc.mp (hS hxS)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hS₂_free : (S₂ : Set ℕ).IsAPOfLengthFree k := (apFree_iff_nat hk1).mpr <| by
    rintro ⟨a, d, hd, ht⟩
    refine hno ⟨a + m, d, hd, fun i hi => ?_⟩
    obtain ⟨x, hx, hxm⟩ := Finset.mem_image.mp (ht i hi)
    have ⟨hxS, hxgt⟩ := Finset.mem_filter.mp hx
    have hx_eq : x = a + m + i * d := by omega
    rwa [← hx_eq]
  have hinj : Set.InjOn (fun x => x - m) ((S.filter (fun x => ¬ x ≤ m) : Finset ℕ) : Set ℕ) := by
    intro x hx y hy hxy
    have hx' := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    have hy' := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
    dsimp only at hxy
    omega
  have hcard_split : S.card = S₁.card + S₂.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := S) (p := fun x => x ≤ m)
    have h2 : S₂.card = (S.filter (fun x => ¬ x ≤ m)).card := Finset.card_image_of_injOn hinj
    dsimp only [S₁]
    omega
  have hle1 : S₁.card ≤ Erdos142.r k m := hr_ge m S₁ hS₁_sub hS₁_free
  have hle2 : S₂.card ≤ Erdos142.r k n := hr_ge n S₂ hS₂_sub hS₂_free
  change sSup (C (m + n)) ≤ _
  omega

end CombEngine

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R1_H2_R2.H1 := by
  refine ⟨fun m n => CombEngine.r_subadd 5 m n (by omega), fun N hN => ?_⟩
  obtain ⟨S, hS, hfree, hr⟩ := CyclicEmbed.exists_maximizer_r (k := 5) (by omega) N
  obtain ⟨p, hp, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (3 * N) (by omega)
  have h6 : p ≤ 6 * N := by omega
  obtain ⟨hcard, hfp⟩ := CyclicEmbed.wraparound_free_embed (k := 5) (by omega) hp (by omega)
    (fun x hx => (Finset.mem_Icc.mp (hS hx)).2) hfree
  exact ⟨p, hp, hgt, h6, S.image (fun x : ℕ => (x : ZMod p)), hcard.trans hr.symm, hfp⟩
