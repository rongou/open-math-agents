import OMAReductions.R_Erdos711_erdos_711_parts_i_R2_H1_R1
import Mathlib.Algebra.GCDMonoid.Finset

/-!
# Periodic and divisibility-closed Hall conditions for smooth moduli

Credit: @pRizz

It suffices to consider one LCM period of interval starts and Hall subsets
closed under taking smooth multiples. A family with one modulus having
at least as many multiples as the family size already satisfies Hall.
-/

namespace OMA.R_Erdos711_erdos_711_parts_i_R2_H1_R1_H1_R1

open Filter Finset
open scoped Classical
open OMA.R_Erdos711_erdos_711_parts_i_R2_H1_R1

/-- Translate a neighborhood from the residue representative of its start. -/
theorem periodic_neighborhood {n m L Q : ℕ} (S : Finset (Fin n))
    (hDiv : ∀ i ∈ S, (i.val+1) ∣ Q) :
    (S.biUnion (fun i =>
      (Ioo (m%Q) (m%Q+L)).filter (fun a => (i.val+1) ∣ a))).card ≤
    (S.biUnion (fun i =>
      (Ioo m (m+L)).filter (fun a => (i.val+1) ∣ a))).card := by
  classical
  let off := Q*(m/Q)
  have hm : m%Q+off = m := Nat.mod_add_div m Q
  apply card_le_card_of_injOn (fun x => x+off)
  · intro a ha
    obtain ⟨i,hi,ha⟩ := mem_biUnion.mp ha
    obtain ⟨ha,hd⟩ := mem_filter.mp ha
    obtain ⟨hlo,hhi⟩ := mem_Ioo.mp ha
    have hoff : (i.val+1) ∣ off := (hDiv i hi).trans (dvd_mul_right _ _)
    have hlo' : m < a+off := hm ▸ Nat.add_lt_add_right hlo off
    have hhi' : a+off < m+L := by
      calc
        _ < (m%Q+L)+off := Nat.add_lt_add_right hhi off
        _ = m+L := by rw [Nat.add_right_comm, hm]
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr
      ⟨mem_Ioo.mpr ⟨hlo',hhi'⟩,dvd_add hd hoff⟩⟩
  · intro a _ b _ h
    exact Nat.add_right_cancel h

/-- Prerequisites for a Hall obstruction with a modulus at most sqrt n. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    let D := (univ : Finset (Fin n)).filter
      (fun i => ∀ p : ℕ, p.Prime → p ∣ (i.val+1) → p ≤ Nat.sqrt n)
    let Q := D.lcm (fun i => i.val+1)
    let L := ⌊(n:ℝ)^(1+ε)⌋₊
    ∀ m < Q, ∀ S : Finset (Fin n), S ⊆ D →
      (∀ i ∈ S, ∀ j ∈ D, (i.val+1) ∣ (j.val+1) → j ∈ S) →
      (∀ i ∈ S, (L-1)/(i.val+1) < S.card) →
      (∃ i ∈ S, i.val+1 ≤ Nat.sqrt n) →
      S.card ≤ (S.biUnion (fun i =>
        (Ioo m (m+L)).filter (fun a => (i.val+1) ∣ a))).card

/-- Hall estimates when all the retained smooth moduli exceed sqrt n. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    let D := (univ : Finset (Fin n)).filter
      (fun i => ∀ p : ℕ, p.Prime → p ∣ (i.val+1) → p ≤ Nat.sqrt n)
    let Q := D.lcm (fun i => i.val+1)
    let L := ⌊(n:ℝ)^(1+ε)⌋₊
    ∀ m < Q, ∀ S : Finset (Fin n), S ⊆ D →
      (∀ i ∈ S, ∀ j ∈ D, (i.val+1) ∣ (j.val+1) → j ∈ S) →
      (∀ i ∈ S, (L-1)/(i.val+1) < S.card) →
      (∀ i ∈ S, Nat.sqrt n < i.val+1) →
      S.card ≤ (S.biUnion (fun i =>
        (Ioo m (m+L)).filter (fun a => (i.val+1) ∣ a))).card

theorem main : H1 → H2 → OMA.R_Erdos711_erdos_711_parts_i_R2_H1_R1.H1 := by
  classical
  intro h₁ h₂ ε hε
  filter_upwards [h₁ ε hε,h₂ ε hε] with n hs hl
  dsimp only
  intro m S hSmooth _
  let D := (univ : Finset (Fin n)).filter
    (fun i => ∀ p : ℕ, p.Prime → p ∣ (i.val+1) → p ≤ Nat.sqrt n)
  let Q := D.lcm (fun i => i.val+1)
  let L := ⌊(n:ℝ)^(1+ε)⌋₊
  let C := D.filter (fun j => ∃ i ∈ S, (i.val+1) ∣ (j.val+1))
  let N (m : ℕ) (i : Fin n) := (Ioo m (m+L)).filter (fun a => (i.val+1) ∣ a)
  change S.card ≤ (S.biUnion (N m)).card
  have hSC : S ⊆ C := by
    intro i hi
    exact mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _, hSmooth i hi⟩,i,hi,dvd_refl _⟩
  have hCD : C ⊆ D := filter_subset _ _
  have hback : C.biUnion (N m) ⊆ S.biUnion (N m) := by
    intro a ha
    obtain ⟨j,hj,ha⟩ := mem_biUnion.mp ha
    obtain ⟨i,hi,hij⟩ := (mem_filter.mp hj).2
    obtain ⟨ha,hja⟩ := mem_filter.mp ha
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨ha,hij.trans hja⟩⟩
  have hup (i : Fin n) (hi : i ∈ C) (j : Fin n) (hj : j ∈ D)
      (hij : (i.val+1) ∣ (j.val+1)) : j ∈ C := by
    obtain ⟨k,hk,hki⟩ := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨hj,k,hk,hki.trans hij⟩
  suffices hC : C.card ≤ (C.biUnion (N m)).card from
    (card_le_card hSC).trans (hC.trans (card_le_card hback))
  by_cases hEasy : ∃ i ∈ C, C.card ≤ (L-1)/(i.val+1)
  · obtain ⟨i,hi,hbound⟩ := hEasy
    exact hbound.trans
      ((interval_multiples_card (i.val+1) (i.val+1) m L
        (by omega) (by omega) le_rfl).trans (card_le_card (by
          intro a ha
          exact mem_biUnion.mpr ⟨i,hi,ha⟩)))
  have hcrit (i : Fin n) (hi : i ∈ C) : (L-1)/(i.val+1) < C.card :=
    lt_of_not_ge (fun h => hEasy ⟨i,hi,h⟩)
  have hPos : 0 < Q := Nat.pos_of_ne_zero
    (lcm_ne_zero_iff.mpr (fun _ _ => by omega))
  have hRes : m%Q < Q := Nat.mod_lt _ hPos
  have hHall : C.card ≤ (C.biUnion (N (m%Q))).card := by
    by_cases hSmall : ∃ i ∈ C, i.val+1 ≤ Nat.sqrt n
    · exact hs (m%Q) hRes C hCD hup hcrit hSmall
    · exact hl (m%Q) hRes C hCD hup hcrit (fun i hi => lt_of_not_ge (fun h =>
        hSmall ⟨i,hi,h⟩))
  exact hHall.trans (periodic_neighborhood C (fun i hi => dvd_lcm (hCD hi)))

end OMA.R_Erdos711_erdos_711_parts_i_R2_H1_R1_H1_R1
