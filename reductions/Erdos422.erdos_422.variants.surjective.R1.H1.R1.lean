import OMAReductions.R_Erdos422_erdos_422_variants_surjective_R1

/-! Two short arguments force dips three steps apart. It remains open to
bound recoveries (including ties) and further drops separately. -/
-- Source: reductions/Erdos422.erdos_422.variants.surjective.R1.lean
namespace OMA.R_Erdos422_erdos_422_variants_surjective_R1_H1_R1
open Erdos422

def H1 : Prop :=
  ∀ f, IsHofstadterQ f → ∀ m, (∀ j, f j ≠ m) →
    ∀ k : ℕ+, ∃ c, ∀ n : ℕ+, f (n-1-2) ≤ f n → f n ≤ k → n ≤ c

def H2 : Prop :=
  ∀ f, IsHofstadterQ f → ∀ m, (∀ j, f j ≠ m) →
    ∀ k : ℕ+, ∃ c, ∀ n : ℕ+, f n < f (n-1-2) → f (n-1-2) ≤ k → n ≤ c

theorem main : H1 → H2 → OMA.R_Erdos422_erdos_422_variants_surjective_R1.H1 := by
  intro h g f q m e B
  obtain ⟨c,hc⟩ := h f q m e (B+B)
  obtain ⟨d,hd⟩ := g f q m e (B+B)
  refine ⟨max 3 (max c d), ?_⟩
  intro n hn a b
  by_cases w : n ≤ 3
  · exact w.trans (le_max_left _ _)
  refine le_trans ?_ (le_max_right _ _)
  have L (i : ℕ+) : f i ≤ i := by
    by_cases u : 1 < i
    · have v := (q.2.2 (i+1) (PNat.lt_add_one_iff.2 u)).1
      rw [PNat.add_sub] at v
      exact PNat.lt_add_one_iff.1 v
    · rw [le_antisymm (le_of_not_gt u) one_le, q.1]
  obtain ⟨p,r,s⟩ := q.2.2 n hn
  rcases le_or_gt (f (n-1-2)) (f n) with t|t
  · refine le_max_of_le_left (hc n t ?_)
    rw [s]
    exact add_le_add ((L _).trans a) ((L _).trans b)
  refine le_max_of_le_right (hd n t ?_)
  have x : 1 < n := lt_trans (by decide) hn
  have y : 2 < n-1 := by
    rw [← PNat.coe_lt_coe, PNat.sub_coe, if_pos x]
    have hw : (3 : ℕ+) < n := lt_of_not_ge w
    rw [← PNat.coe_lt_coe] at hw
    change 3 < (n : ℕ) at hw
    change 2 < (n : ℕ) - 1
    omega
  have z : n-1-1 = n-2 := by
    apply PNat.eq
    rw [PNat.sub_coe, if_pos (lt_trans (by decide : (1 : ℕ+) < 2) y), PNat.sub_coe, if_pos x,
      PNat.sub_coe, if_pos hn]
    change (n : ℕ) - 1 - 1 = (n : ℕ) - 2
    omega
  obtain ⟨u,v,l⟩ := q.2.2 (n-1) y
  rw [z] at u l
  have D := add_le_add (L (n-1-f (n-2))) (L (n-1-f (n-1-2)))
  have sub {i j : ℕ+} (hij : j < i) :
      ((i - j : ℕ+) : ℕ) = (i : ℕ) - (j : ℕ) := by
    rw [PNat.sub_coe, if_pos hij]
  rw [← l, ← PNat.coe_le_coe, PNat.add_coe, sub u, sub v, sub x] at D
  rw [← PNat.coe_le_coe, sub p] at a
  rw [← PNat.coe_le_coe, sub r] at b
  rw [← PNat.coe_le_coe, PNat.add_coe]
  have hu := u
  have hv := v
  rw [← PNat.coe_lt_coe, sub x] at hu hv
  omega

end OMA.R_Erdos422_erdos_422_variants_surjective_R1_H1_R1
