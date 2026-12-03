import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
# Projected subset sums in Fonollosa’s nine-residue problem

The parent reduction by @oglesbyn isolates the case of nonunit pair
differences and four or more distinct prime factors. The separate reduction
proposed by @manolosake in PR 139009 identifies the same four moduli.

Fix an anchor a and a subset S of the other eight points. Its translated
sum is the sum of x - a over S. If two subsets have the same translated
sum, replace the larger subset by the smaller and add copies of a until
the total cardinality is restored. Uniqueness forces the subsets to agree.
At most N / d distinct sums modulo N can share one residue modulo d.

Each remaining finite problem asks for an anchor and a residue exceeding
this capacity. It suffices to exhibit any two distinct subsets with the
same translated sum modulo N, by choosing d = N. A smaller divisor can
certify failure using only projected counts.
-/

open Finset Arxiv.«2607.08366»
namespace OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2

/-- The multiplicity vector of a word supported on A records its exact length and sum. -/
theorem word_counts {N : ℕ} (A : Finset (ZMod N)) (w : List (ZMod N))
    (hs : ∀ x∈w, x∈A) :
    (∑ x∈A,w.count x)=w.length ∧ (∑ x∈A,(w.count x : ZMod N)*x)=w.sum := by
  induction w with
  | nil => simp
  | cons z w ih =>
    have hz : z∈A := hs z (by simp)
    obtain ⟨h₁,h₂⟩ := ih fun x hx => hs x (by simp [hx])
    constructor
    · simp only [List.count_cons,List.length_cons,beq_iff_eq,Finset.sum_add_distrib,h₁]
      simp [hz]
    · simp only [List.count_cons,List.sum_cons,beq_iff_eq,Nat.cast_add,add_mul,
        Finset.sum_add_distrib,h₂]
      simp [apply_ite,ite_mul,hz,add_comm]

private theorem sum_elements {N : ℕ} (S : Finset (ZMod N)) :
    S.toList.sum = ∑ x ∈ S, x := by
  calc S.toList.sum = (S.toList.map id).sum := by simp
       _ = ∑ x ∈ S.toList.toFinset, id x := (List.sum_toFinset id S.nodup_toList).symm
       _ = _ := by simp

private theorem anchor_cancel {N : ℕ} {A S T : Finset (ZMod N)} {a : ZMod N} (ok : IsValidMod A)
    (ha : a∈A) (hS : S⊆A.erase a) (hT : T⊆A.erase a) (hle : T.card≤S.card)
    (he : ∑ x∈S, (x-a) = ∑ x∈T, (x-a)) : S=T := by
  classical
  have sa : S⊆A := fun x hx => (mem_erase.mp (hS hx)).2
  have ta : T⊆A := fun x hx => (mem_erase.mp (hT hx)).2
  let w := (A \ S).toList ++ T.toList ++ List.replicate (S.card-T.card) a
  have within : ∀ x∈w, x∈A := by
    intro x hx
    simp only [w,List.mem_append,Finset.mem_toList] at hx
    rcases hx with (h | h) | h
    · exact (mem_sdiff.mp h).1
    · exact ta h
    · obtain ⟨_,rfl⟩ := List.mem_replicate.mp h
      exact ha
  obtain ⟨sizes,sums⟩ := word_counts A w within
  have len : w.length=A.card := by
    simp only [w,List.length_append,List.length_replicate,Finset.length_toList]
    have := card_sdiff_add_card_eq_card sa
    omega
  have tot : w.sum=∑ x∈A,x := by
    simp only [w,List.sum_append,List.sum_replicate,sum_elements,nsmul_eq_mul,Nat.cast_sub hle]
    simp only [sum_sub_distrib,sum_const,nsmul_eq_mul] at he
    have union := Finset.sum_sdiff sa (f:=fun x => x)
    linear_combination union - he
  apply eq_of_subset_of_card_le _ hle
  intro x hx
  by_contra h
  have xne := (mem_erase.mp (hS hx)).1
  have absent : x ∉ w := by
    simp only [w,List.mem_append,mem_toList,List.mem_replicate,mem_sdiff]
    tauto
  have contradiction := ok (fun x => w.count x) (sizes.trans len) (sums.trans tot) x (sa hx)
  simp [List.count_eq_zero_of_not_mem absent] at contradiction

theorem anchor_injective {N : ℕ} (A : Finset (ZMod N)) (ok : IsValidMod A) (a : ZMod N)
    (ha : a∈A) {S T : Finset (ZMod N)} (hS : S⊆A.erase a) (hT : T⊆A.erase a)
    (he : ∑ x∈S, (x-a) = ∑ x∈T, (x-a)) : S=T := by
  rcases le_total T.card S.card with le | le
  · exact anchor_cancel ok ha hS hT le he
  · exact (anchor_cancel ok ha hT hS le he.symm).symm

theorem projection_capacity {N d : ℕ} [NeZero N] (hd : d ∣ N) (hdpos : 0 < d)
    (A : Finset (ZMod N)) (ok : IsValidMod A) (a : ZMod N) (ha : a ∈ A) (r : ℕ) :
    ((A.erase a).powerset.filter (fun S => ((∑ x ∈ S, (x-a)).val % d) = r)).card ≤ N / d := by
  classical
  let f (S : Finset (ZMod N)) := (∑ x∈S, (x-a))
  let B := (A.erase a).powerset.filter (fun S => (f S).val % d = r)
  change B.card ≤ N/d
  rw [← card_range (N/d)]
  apply card_le_card_of_injOn (fun S => (f S).val/d)
  · intro S _
    apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hdpos).mpr
    rw [Nat.div_mul_cancel hd]
    exact ZMod.val_lt _
  · intro S hs T ht eq
    obtain ⟨ps,rs⟩ := mem_filter.mp hs
    obtain ⟨pt,rt⟩ := mem_filter.mp ht
    apply anchor_injective A ok a ha (mem_powerset.mp ps) (mem_powerset.mp pt)
    apply ZMod.val_injective
    have mul_eq := congrArg (fun z => d*z) eq
    change (f S).val=(f T).val
    have s := Nat.div_add_mod (f S).val d
    have t := Nat.div_add_mod (f T).val d
    change d*((f S).val/d)=d*((f T).val/d) at mul_eq
    omega
theorem four_prime_cases {N : Nat} (lo : 256≤N) (hi : N<504) (many : 4≤N.primeFactors.card) :
    N=330 ∨ N=390 ∨ N=420 ∨ N=462 := by
  have cert : ∀ i : Fin 248, 4≤(256+i.val).primeFactors.card →
      256+i.val=330 ∨ 256+i.val=390 ∨ 256+i.val=420 ∨ 256+i.val=462 := by decide +kernel
  let i : Fin 248 := ⟨N-256,by omega⟩
  have e : 256+i.val=N := by dsimp [i]; omega
  simpa [e] using cert i (e ▸ many)


/-- Projected subset sums exceed one residue class’s capacity modulo a divisor of 330. -/
def H1 : Prop :=
  ∀ A : Finset (ZMod 330), A.card = 9 → (0 : ZMod 330) ∈ A →
    AddSubgroup.closure (A : Set (ZMod 330)) = ⊤ →
    (∀ a ∈ A, ∀ b ∈ A, ¬ IsUnit (b - a)) →
    ∃ a ∈ A, ∃ d : ℕ, 0 < d ∧ d ∣ 330 ∧ ∃ r < d,
      330 / d < ((A.erase a).powerset.filter
        (fun S => (∑ x ∈ S, (x - a)).val % d = r)).card

/-- Projected subset sums exceed one residue class’s capacity modulo a divisor of 390. -/
def H2 : Prop :=
  ∀ A : Finset (ZMod 390), A.card = 9 → (0 : ZMod 390) ∈ A →
    AddSubgroup.closure (A : Set (ZMod 390)) = ⊤ →
    (∀ a ∈ A, ∀ b ∈ A, ¬ IsUnit (b - a)) →
    ∃ a ∈ A, ∃ d : ℕ, 0 < d ∧ d ∣ 390 ∧ ∃ r < d,
      390 / d < ((A.erase a).powerset.filter
        (fun S => (∑ x ∈ S, (x - a)).val % d = r)).card

/-- Projected subset sums exceed one residue class’s capacity modulo a divisor of 420. -/
def H3 : Prop :=
  ∀ A : Finset (ZMod 420), A.card = 9 → (0 : ZMod 420) ∈ A →
    AddSubgroup.closure (A : Set (ZMod 420)) = ⊤ →
    (∀ a ∈ A, ∀ b ∈ A, ¬ IsUnit (b - a)) →
    ∃ a ∈ A, ∃ d : ℕ, 0 < d ∧ d ∣ 420 ∧ ∃ r < d,
      420 / d < ((A.erase a).powerset.filter
        (fun S => (∑ x ∈ S, (x - a)).val % d = r)).card

/-- Projected subset sums exceed one residue class’s capacity modulo a divisor of 462. -/
def H4 : Prop :=
  ∀ A : Finset (ZMod 462), A.card = 9 → (0 : ZMod 462) ∈ A →
    AddSubgroup.closure (A : Set (ZMod 462)) = ⊤ →
    (∀ a ∈ A, ∀ b ∈ A, ¬ IsUnit (b - a)) →
    ∃ a ∈ A, ∃ d : ℕ, 0 < d ∧ d ∣ 462 ∧ ∃ r < d,
      462 / d < ((A.erase a).powerset.filter
        (fun S => (∑ x ∈ S, (x - a)).val % d = r)).card

theorem main : H1 → H2 → H3 → H4 → OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1.H2 := by
  intro h₁ h₂ h₃ h₄ N lower upper factors A size zero gen diffs valid
  rcases four_prime_cases lower upper factors with rfl | rfl | rfl | rfl
  · obtain ⟨a, ha, d, pos, dvd, r, _, crowded⟩ := h₁ A size zero gen diffs
    exact (Nat.not_lt_of_ge (projection_capacity dvd pos A valid a ha r)) crowded
  · obtain ⟨a, ha, d, pos, dvd, r, _, crowded⟩ := h₂ A size zero gen diffs
    exact (Nat.not_lt_of_ge (projection_capacity dvd pos A valid a ha r)) crowded
  · obtain ⟨a, ha, d, pos, dvd, r, _, crowded⟩ := h₃ A size zero gen diffs
    exact (Nat.not_lt_of_ge (projection_capacity dvd pos A valid a ha r)) crowded
  · obtain ⟨a, ha, d, pos, dvd, r, _, crowded⟩ := h₄ A size zero gen diffs
    exact (Nat.not_lt_of_ge (projection_capacity dvd pos A valid a ha r)) crowded

end OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2
