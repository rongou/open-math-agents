import OMAReductions.R_oeis_a000041_R1_H2_R3

namespace OMA.R_oeis_a000041_R1_H2_R3_H2_R1
open Finset Classical

def H1 : Prop :=
  let weight := fun v : ℕ => ∃ k : ℕ, 0 < k ∧ v = OMA.S_oeis_a000041.a k + 2
  let allowed := fun v : ℕ => 2^128 ≤ v ∧ weight v ∧
    ∀ u, weight u → u < 2^128 → 1 < Nat.gcd u 4296227845 → ¬u ∣ v
  let minimal := fun v : ℕ => allowed v ∧ ∀ u, allowed u → u < v → ¬u ∣ v
  ∀ t ≤ (2*2^128 + 165697006517279534383882136122338605495749762), t ≤ 2*2^128 + ∑ v ∈ (range (t+1)).filter minimal,v

def H2 : Prop :=
  let weight := fun v : ℕ => ∃ k : ℕ, 0 < k ∧ v = OMA.S_oeis_a000041.a k + 2
  let allowed := fun v : ℕ => 2^128 ≤ v ∧ weight v ∧
    ∀ u, weight u → u < 2^128 → 1 < Nat.gcd u 4296227845 → ¬u ∣ v
  let C := fun t : ℕ => (range (t+1)).filter fun v =>
    allowed v ∧ t ≤ 2*v ∧ ∀ d, allowed d → d < v → d ∣ v → Nat.sqrt (Nat.log2 t)*d < v
  ∀ t > (2*2^128 + 165697006517279534383882136122338605495749762), 4 ≤ (C t).card

def H3 : Prop :=
  let weight := fun v : ℕ => ∃ k : ℕ, 0 < k ∧ v = OMA.S_oeis_a000041.a k + 2
  let allowed := fun v : ℕ => 2^128 ≤ v ∧ weight v ∧
    ∀ u, weight u → u < 2^128 → 1 < Nat.gcd u 4296227845 → ¬u ∣ v
  let C := fun t : ℕ => (range (t+1)).filter fun v =>
    allowed v ∧ t ≤ 2*v ∧ ∀ d, allowed d → d < v → d ∣ v → Nat.sqrt (Nat.log2 t)*d < v
  let hit := fun t : ℕ => (C t).filter fun v =>
    ∃ d, allowed d ∧ d < v ∧ Nat.sqrt (Nat.log2 t)*d < v ∧ d ∣ v
  ∀ t > (2*2^128 + 165697006517279534383882136122338605495749762), 2*(hit t).card ≤ (C t).card

theorem main : H1 → H2 → H3 → OMA.R_oeis_a000041_R1_H2_R3.H2 := by
  classical
  let weight := fun v : ℕ => ∃ k : ℕ, 0 < k ∧ v = OMA.S_oeis_a000041.a k + 2
  let allowed := fun v : ℕ => 2^128 ≤ v ∧ weight v ∧
    ∀ u, weight u → u < 2^128 → 1 < Nat.gcd u 4296227845 → ¬u ∣ v
  let minimal := fun v : ℕ => allowed v ∧ ∀ u, allowed u → u < v → ¬u ∣ v
  let C := fun t : ℕ => (range (t+1)).filter fun v =>
    allowed v ∧ t ≤ 2*v ∧ ∀ d, allowed d → d < v → d ∣ v → Nat.sqrt (Nat.log2 t)*d < v
  let hit := fun t : ℕ => (C t).filter fun v =>
    ∃ d, allowed d ∧ d < v ∧ Nat.sqrt (Nat.log2 t)*d < v ∧ d ∣ v
  intro initial supply hits t
  let S := (range (t+1)).filter minimal
  refine ⟨S,fun v hv => ⟨by have := mem_range.mp (mem_filter.mp hv).1; omega,
    (mem_filter.mp hv).2⟩,?_⟩
  by_cases small : t ≤ (2*2^128 + 165697006517279534383882136122338605495749762)
  · exact initial t small
  by_contra! gap
  let E := C t ∩ S
  have one : E.card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    by_contra ne
    obtain ⟨ac,ap⟩ := mem_inter.mp ha
    obtain ⟨bc,bp⟩ := mem_inter.mp hb
    have sub : ({a,b} : Finset ℕ) ⊆ S := insert_subset ap (singleton_subset_iff.mpr bp)
    have le := sum_le_sum_of_subset_of_nonneg (f := id) sub (fun _ _ _ => Nat.zero_le _)
    have pair : a+b ≤ ∑ u ∈ S,u := by simpa [ne] using le
    have ta := (mem_filter.mp (show a ∈ C t from ac)).2.2.1
    have tb := (mem_filter.mp (show b ∈ C t from bc)).2.2.1
    omega
  have sub : C t ⊆ E ∪ hit t := by
    intro v hv
    by_cases hm : minimal v
    · exact mem_union_left _ (mem_inter.mpr ⟨hv,mem_filter.mpr ⟨(mem_filter.mp hv).1,hm⟩⟩)
    · have data := (mem_filter.mp (show v ∈ C t from hv)).2
      have blocked : ∃ d, allowed d ∧ d < v ∧ d ∣ v := by
        by_contra! clean
        exact hm ⟨data.1,clean⟩
      obtain ⟨d,hd,lt,dvd⟩ := blocked
      exact mem_union_right _ (mem_filter.mpr ⟨hv,d,hd,lt,data.2.2 d hd lt dvd,dvd⟩)
  have upper := (card_le_card sub).trans (card_union_le ..)
  have lower : 4 ≤ (C t).card := supply t (by omega)
  have count : 2*(hit t).card ≤ (C t).card := hits t (by omega)
  omega

end OMA.R_oeis_a000041_R1_H2_R3_H2_R1
