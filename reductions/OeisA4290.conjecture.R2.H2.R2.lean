import OMAReductions.R_OeisA4290_conjecture_R2
import Mathlib.Data.ZMod.Basic

namespace OMA.R_OeisA4290_conjecture_R2_H2_R2

open Finset

private theorem overlap {c : ℕ} (hc : 0 < c) (X Y : Finset (ZMod c))
    (h : c < X.card + Y.card) : ∃ r ∈ X, r ∈ Y := by
  letI : NeZero c := ⟨hc.ne'⟩
  have hb : (X ∪ Y).card ≤ c := by
    simpa [ZMod.card] using card_le_univ (X ∪ Y)
  have he := card_union_add_card_inter X Y
  obtain ⟨r, hr⟩ := card_pos.mp (show 0 < (X ∩ Y).card by omega)
  exact ⟨r, mem_inter.mp hr⟩

/-- Sparse subset sums with a repeated power of ten. -/
def H1 : Prop := by
  classical
  exact ∀ k c e : ℕ, 0 < k → 0 < c → Nat.Coprime c 10 → e ≤ 3 →
    2 ^ e * c < 10 ^ k - 1 →
    (∀ t : ℕ, 0 < t → t + e ≤ 9 * k → (e = 0 → t < 9 * k) →
      ¬ 9 * c ∣ 10 ^ t - 1) →
    let D := range (9*k-e)
    let R := fun S : Finset ℕ => ((∑ i ∈ S, (10 : ℕ)^i : ℕ) : ZMod c)
    (∀ A B : Finset ℕ, A ⊆ D → B ⊆ D → Disjoint A B →
      (((A.powerset.filter fun S => S.Nonempty ∧ (e = 0 → S ⊂ A)).image R).card +
        (B.powerset.image fun T => -R T).card ≤ c)) →
    ¬ Set.InjOn (fun i : ℕ => (10 : ZMod c)^i) (D : Set ℕ) →
    ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ D ∧ (e = 0 → S ⊂ D) ∧ c ∣ ∑ i ∈ S, 10^i

/-- Sparse subset sums with all powers distinct. -/
def H2 : Prop := by
  classical
  exact ∀ k c e : ℕ, 0 < k → 0 < c → Nat.Coprime c 10 → e ≤ 3 →
    2 ^ e * c < 10 ^ k - 1 →
    (∀ t : ℕ, 0 < t → t + e ≤ 9 * k → (e = 0 → t < 9 * k) →
      ¬ 9 * c ∣ 10 ^ t - 1) →
    let D := range (9*k-e)
    let R := fun S : Finset ℕ => ((∑ i ∈ S, (10 : ℕ)^i : ℕ) : ZMod c)
    (∀ A B : Finset ℕ, A ⊆ D → B ⊆ D → Disjoint A B →
      (((A.powerset.filter fun S => S.Nonempty ∧ (e = 0 → S ⊂ A)).image R).card +
        (B.powerset.image fun T => -R T).card ≤ c)) →
    Set.InjOn (fun i : ℕ => (10 : ZMod c)^i) (D : Set ℕ) →
    ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ D ∧ (e = 0 → S ⊂ D) ∧ c ∣ ∑ i ∈ S, 10^i

theorem main : H1 → H2 → OMA.R_OeisA4290_conjecture_R2.H2 := by
  classical
  intro periodic distinct k c e hk hc cop he size norep
  let D := range (9*k-e)
  let R := fun S : Finset ℕ => ((∑ i ∈ S, (10 : ℕ)^i : ℕ) : ZMod c)
  by_cases sparse : ∀ A B : Finset ℕ, A ⊆ D → B ⊆ D → Disjoint A B →
      ((A.powerset.filter fun S => S.Nonempty ∧ (e = 0 → S ⊂ A)).image R).card +
        (B.powerset.image fun T => -R T).card ≤ c
  · by_cases hinj : Set.InjOn (fun i : ℕ => (10 : ZMod c)^i) (D : Set ℕ)
    · exact distinct k c e hk hc cop he size norep sparse hinj
    · exact periodic k c e hk hc cop he size norep sparse hinj
  push Not at sparse
  obtain ⟨A, B, hA, hB, hab, h⟩ := sparse
  obtain ⟨r, hx, hy⟩ := overlap hc _ _ h
  obtain ⟨S, hs, hs'⟩ := mem_image.mp hx
  obtain ⟨T, ht, ht'⟩ := mem_image.mp hy
  obtain ⟨hs, hne, hproper⟩ := mem_filter.mp hs
  have sa := mem_powerset.mp hs
  have tb := mem_powerset.mp ht
  have st : Disjoint S T := hab.mono sa tb
  have sub : S ∪ T ⊆ D := union_subset (sa.trans hA) (tb.trans hB)
  refine ⟨S ∪ T, hne.mono subset_union_left, sub, ?_, ?_⟩
  · intro h0
    obtain ⟨i, hi, hnot⟩ := exists_of_ssubset (hproper h0)
    refine ⟨sub, fun hfull => ?_⟩
    rcases mem_union.mp (hfull (hA hi)) with hiS | hiT
    · exact hnot hiS
    · exact disjoint_left.mp hab hi (tb hiT)
  · rw [← ZMod.natCast_eq_zero_iff, sum_union st, Nat.cast_add]
    change R S + R T = 0
    exact eq_neg_iff_add_eq_zero.mp (hs'.trans ht'.symm)

end OMA.R_OeisA4290_conjecture_R2_H2_R2
